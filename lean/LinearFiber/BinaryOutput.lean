module

public import LinearFiber.MultiTape
public import LinearFiber.InputEncoding
public import LinearFiber.ResetMany
import Mathlib.Tactic
import Mathlib.Data.List.TakeWhile

/-!
# Writing a sample in ordinary binary on an output tape

Independent heads (`MultiTape`). Besides the left and right stack of the bit machine there are two
work tapes `A`, `B` and an output tape `O`, all binary (`Bk`, five heads). The finite control `Ctl`
holds the register of the bit machine and six further bits.

* `emit sp` writes one value of a marked tape at rest: `x - y` or `x`, where `x`, `y` are the
  values of two tracks, a negative track value read as `0` (`val`). It finds the marked cell, reads
  the signs of the two tracks in a first pass, writes the difference least significant first on
  `A` in a second pass, reads its sign at the end of `A`, writes the absolute value on `B`
  (complement and carry when negative), erases the leading zeros from the end of `B`, and appends
  `1 s`, `1 x` for every magnitude bit `x`, and `0 0` to `O`. `emit_exec`: the frame
  `frame (ordBits (val sp cs))` is appended to `O`, the cells, the right stack and the register are
  kept, `A` and `B` are clear again, no random bit is read, in `emitTicks w n t` local steps
  (`n` cells of width `w`, `t` magnitude bits), at most `(4 w + 35) n` (`emitTicks_le`). The
  difference of two nonnegative `n`-bit values fits in `n` bits, so no sign extension is needed.
* `emitAll`, `outBits`, `allTicks`: several values in order. `outBits_ofFn`: for `List.ofFn g` the
  frames are `ordTuple` of the values.
* `liftC`: a compiled bit-machine program (`MultiTape.compile`) on the same heads, the other tapes
  and control bits kept (`liftC_exec`). `chain X κ sps`: the branch with restoration on rejection,
  then `emitAll sps`, then the restoration stage. `chain_exec`: on an accepting branch it runs from
  the prepared tape back to the prepared tape, appends the frames of the output tracks to `O`, and
  reads only the bits of the branch.
* `outT ps sel = withSucc (acceptT ps) (emitCost ps sel)`: the output is charged on the accepting
  attempt only, once per sample (`outT_cost_of_reject`). `outT_runs`: the result of the attempt and
  the run of `chain` with exactly the charged local steps. `outT_runs_main`: for `main` the frames
  appended are `ordTuple x` of the result `x`.
* `outMergedExec`, `outMainExec`, `outSignedExec`, `outQfExec`/`outPresExec`: as the executions of
  `ResetMany` with `outT`. Same decision, decision cost, output and bits; the sampling cost is that
  of `ResetMany` plus the measured output (`outMainExec_sampleCost` etc.), at most
  `emitConst A · L` (`mainEmit_le`, `signedEmit_le`, `qfEmit_le`), from the length of the tape of
  the accepted branch (`allTicks_prog_le`). `outMain_spec`, `outSigned_spec`, `outPres_spec`:
  the specifications carry over. `many_out_main`, `many_out_ineq`, `many_out_pres`: `n` samples
  cost `n` samples of `ResetMany` plus the measured outputs, within `n · emitConst · L`.

## Model and remaining assumptions

* A local step of `Bk` costs `rate Bk 1 = 101` bit operations (`rate_Bk`). A step of the bit
  machine is one local step of `liftC (compile p)`, so the charged costs of `ResetMany` and the
  output are counted in the same local steps.
* The program for a branch depends on the branch, like `FairBox.prog`: its track indices are
  fixed data of the box. The header, the padding, the restart loop and the loop over samples are
  as in `ResetMany` (`Execution.ofTrial`, `Many.manyRun`), not tape programs.
* `O` is only appended to; its head stays at the end and the output is never rewound. The work
  tapes are clear before and after every output.
* For `main` the value written is `toNat` of the output track, the result of the attempt.
-/

@[expose] public section

namespace LinearFiber.BinaryOutput

open LinearFiber.Cost LinearFiber.Arithmetic LinearFiber.InputEncoding LinearFiber.MultiTape
open LinearFiber.TrialCost LinearFiber.Fair LinearFiber.Fair.Tape LinearFiber.FairReset
open scoped ENNReal
open MeasureTheory

/-! ## 1. Tapes, control and basic runs -/

/-- Left and right stack of the bit machine, work tapes `A`, `B`, output tape `O`. -/
abbrev Bk : Bank := .pair stackBank (.pair .one (.pair .one .one))

/-- Finite control: the register of the bit machine, the signs and the current bits of the two
tracks, a carry, and the sign of the value. -/
structure Ctl where
  bit : Bool
  sp : Bool
  sq : Bool
  cp : Bool
  cq : Bool
  c : Bool
  s : Bool
  deriving DecidableEq

instance : Finite Ctl :=
  Finite.of_injective (fun q : Ctl => (q.bit, q.sp, q.sq, q.cp, q.cq, q.c, q.s)) fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl

abbrev Prg := Code Bk 1 Ctl
abbrev St := State Bk Ctl

def mk (q : Ctl) (L R A B O : Head) : St := (q, ((L, R), (A, (B, O))))

/-- A local step of the five heads costs `101` bit operations. -/
theorem rate_Bk : rate Bk 1 = 101 := rfl

def acts (aL aA aB aO : Act 1) : Bk.data (Act 1) := ((aL, .stay), (aA, (aB, aO)))

theorem update_mk (f : Ctl → Bk.data Window → Ctl × Bk.data (Act 1)) (q q' : Ctl)
    (L R A B O : Head) (aL aA aB aO : Act 1)
    (h : f q ((see L, see R), (see A, (see B, see O))) = (q', acts aL aA aB aO)) :
    update f (mk q L R A B O) = mk q' (act L aL) R (act A aA) (act B aB) (act O aO) := by
  simp only [update, mk, view, h, acts, move]
  rfl

theorem view_mk (q : Ctl) (L R A B O : Head) :
    view Bk (mk q L R A B O).2 = ((see L, see R), (see A, (see B, see O))) := rfl

variable {p p' : Prg} {s t u : St} {c d : ℕ}

theorem Pure.cast (h : Pure p s t c) (e : c = d) : Pure p s t d := e ▸ h

theorem Pure.skip : Pure (.skip : Prg) s s 0 := fun _ => .skip

theorem Pure.step {δ : Ctl → Bk.data Window → Ctl × Bk.data (Act 1)} (h : update δ s = t) :
    Pure (.step δ) s t 1 := fun _ => h ▸ .step

theorem Pure.done {f : Ctl → Bk.data Window → Bool} (h : f s.1 (view Bk s.2) = false) :
    Pure (.loop f p) s s 1 := fun _ => .done h

theorem Pure.seq' (a : Pure p s t c) (b : Pure p' t u d) : Pure (.seq p p') s u (c + d) :=
  MultiTape.Pure.seq a b

/-! ## 2. Bit lists -/

/-- Subtraction with borrow, least significant first. -/
def subRun : Bool → List Bool → List Bool → List Bool × Bool
  | b, x :: xs, y :: ys =>
    let r := subRun ((!x && y) || (!(x ^^ y) && b)) xs ys
    ((x ^^ y ^^ b) :: r.1, r.2)
  | b, _, _ => ([], b)

theorem length_subRun : ∀ (b : Bool) (xs ys : List Bool), xs.length = ys.length →
    (subRun b xs ys).1.length = xs.length
  | _, [], _, _ => rfl
  | _, _ :: _, [], h => by simp at h
  | b, x :: xs, y :: ys, h => by
    simp only [subRun, List.length_cons] at h ⊢
    rw [length_subRun _ xs ys (by omega)]

theorem subRun_val : ∀ (b : Bool) (xs ys : List Bool), xs.length = ys.length →
    (uval (subRun b xs ys).1 : ℤ) - 2 ^ xs.length * ((subRun b xs ys).2.toNat : ℤ) =
      uval xs - uval ys - b.toNat
  | b, [], [], _ => by simp [subRun]
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h
  | b, x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := subRun_val ((!x && y) || (!(x ^^ y) && b)) xs ys h
    simp only [subRun, uval_cons, List.length_cons, pow_succ] at ih ⊢
    push_cast
    cases x <;> cases y <;> cases b <;> simp at ih ⊢ <;> linarith

/-- Two's complement negation when `s`, the identity otherwise: complement, then add `c`. -/
def negRun (s : Bool) : Bool → List Bool → List Bool × Bool
  | c, [] => ([], c)
  | c, x :: xs =>
    let r := negRun s ((x ^^ s) && c) xs
    ((x ^^ s ^^ c) :: r.1, r.2)

theorem length_negRun (s : Bool) :
    ∀ (c : Bool) (xs : List Bool), (negRun s c xs).1.length = xs.length
  | _, [] => rfl
  | c, x :: xs => by simp [negRun, length_negRun s _ xs]

theorem negRun_val (s : Bool) : ∀ (c : Bool) (xs : List Bool),
    uval (negRun s c xs).1 + 2 ^ xs.length * (negRun s c xs).2.toNat =
      uval (xs.map (· ^^ s)) + c.toNat
  | c, [] => by simp [negRun]
  | c, x :: xs => by
    have ih := negRun_val s ((x ^^ s) && c) xs
    simp only [negRun, uval_cons, List.length_cons, List.map_cons, pow_succ] at ih ⊢
    cases x <;> cases s <;> cases c <;> simp at ih ⊢ <;> linarith

theorem uval_map_not (l : List Bool) : uval (l.map (· ^^ true)) + uval l + 1 = 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih => cases x <;> simp [pow_succ] at ih ⊢ <;> omega

theorem uval_map_false (l : List Bool) : uval (l.map (· ^^ false)) = uval l := by
  simp

theorem uval_append_false (l : List Bool) (z : ℕ) :
    uval (l ++ List.replicate z false) = uval l := by
  induction l with
  | nil =>
    induction z with
    | zero => rfl
    | succ z ih => simpa [List.replicate_succ] using ih
  | cons x l ih => simp [ih]

theorem tcBits_uval : ∀ l : List Bool, tcBits l.length (uval l : ℤ) = l
  | [] => rfl
  | x :: l => by
    rw [List.length_cons, tcBits, uval_cons]
    have h1 : decide ((((x.toNat + 2 * uval l : ℕ) : ℤ)) % 2 = 1) = x := by
      cases x <;> simp only [Bool.toNat_true, Bool.toNat_false, decide_eq_true_iff,
        decide_eq_false_iff_not] <;> omega
    have h2 : (((x.toNat + 2 * uval l : ℕ) : ℤ)) / 2 = (uval l : ℤ) := by
      cases x <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
    rw [h1, h2, tcBits_uval l]

/-- A bit list without a trailing zero is the magnitude encoding of its value. -/
theorem eq_magBits {l : List Bool} (h : l.getLast? ≠ some false) : l = magBits (uval l) := by
  rcases eq_or_ne l [] with rfl | hl
  · rfl
  obtain ⟨l', x, rfl⟩ := exists_append_singleton hl
  have hx : x = true := by simpa using h
  subst hx
  have hs : (uval (l' ++ [true])).size = (l' ++ [true]).length := by
    apply le_antisymm (Nat.size_le.2 (uval_lt _))
    rw [uval_append_singleton, List.length_append, List.length_singleton]
    exact Nat.lt_size.2 (by simp)
  rw [magBits, hs]
  exact (tcBits_uval _).symm

/-- Remove the trailing zeros. -/
def trimZ (l : List Bool) : List Bool := (l.reverse.dropWhile (· == false)).reverse

theorem trimZ_spec (l : List Bool) :
    l.reverse = List.replicate (l.length - (trimZ l).length) false ++ (trimZ l).reverse ∧
      (trimZ l).getLast? ≠ some false := by
  have e := List.takeWhile_append_dropWhile (p := (· == false)) (l := l.reverse)
  have hall : ∀ x ∈ l.reverse.takeWhile (· == false), x = false := fun x hx => by
    simpa using List.mem_takeWhile_imp hx
  have hrep : l.reverse.takeWhile (· == false) =
      List.replicate (l.reverse.takeWhile (· == false)).length false :=
    List.eq_replicate_iff.2 ⟨rfl, hall⟩
  have hlen := congrArg List.length e
  rw [List.length_append, List.length_reverse] at hlen
  refine ⟨?_, ?_⟩
  · rw [trimZ, List.reverse_reverse]
    conv_lhs => rw [← e, hrep]
    congr 2
    rw [List.length_reverse]
    omega
  · rw [trimZ, List.getLast?_reverse]
    intro h
    have := List.head?_dropWhile_not (p := (· == false)) (l := l.reverse)
    rw [h] at this
    simp at this

theorem uval_trimZ (l : List Bool) : uval (trimZ l) = uval l := by
  have h := congrArg List.reverse (trimZ_spec l).1
  rw [List.reverse_reverse, List.reverse_append, List.reverse_reverse,
    List.reverse_replicate] at h
  conv_rhs => rw [h]
  rw [uval_append_false]

theorem trimZ_eq (l : List Bool) : trimZ l = magBits (uval l) := by
  rw [← uval_trimZ]; exact eq_magBits (trimZ_spec l).2

/-! ## 3. Phases -/

/-- One step back on the left stack. -/
def backL : Prg := .step fun q _ => (q, acts .back .stay .stay .stay)

def backN : ℕ → Prg
  | 0 => .skip
  | n + 1 => .seq backL (backN n)

theorem backN_exec (q : Ctl) (R A B O : Head) (F E : List Bool) : ∀ ys : List Bool,
    Pure (backN ys.length) (mk q ⟨ys ++ E, F⟩ R A B O) (mk q ⟨E, ys.reverse ++ F⟩ R A B O)
      ys.length
  | [] => Pure.skip
  | y :: ys => by
    have h := backN_exec q R A B O (y :: F) E ys
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact Pure.cast (Pure.seq' (Pure.step (by rfl)) h) (by omega)

section cells
variable {w : ℕ}

theorem head?_enc_append [NeZero w] (c : Cell w) (F : List Bool) :
    (c.enc ++ F).head? = some (c 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne w)).symm⟩
  simp [Cell.enc, List.ofFn_succ]

theorem physR_append (cs cs' : List (Cell w)) : physR (cs ++ cs') = physR cs ++ physR cs' := by
  simp [physR]

/-- Back to the marked cell: one cell at a time until track `0` of the next cell is set. -/
def gotoStart (w : ℕ) : Prg := .loop (fun _ v => v.1.1.2.1 != some true) (backN w)

theorem gotoStart_exec [NeZero w] (q : Ctl) (R A B O : Head) (E : List Bool) (m : Cell w)
    (hm : m 0 = true) (u : List (Cell w)) (hu : ∀ c ∈ u, c 0 = false) (F : List Bool)
    (hF : F.head? ≠ some true) :
    Pure (gotoStart w) (mk q ⟨(physR (m :: u)).reverse ++ E, F⟩ R A B O)
      (mk q ⟨E, physR (m :: u) ++ F⟩ R A B O) ((u.length + 1) * (w + 1) + 1) := by
  induction u using List.reverseRecOn generalizing F with
  | nil =>
    have hb := backN_exec q R A B O F E m.enc.reverse
    rw [List.length_reverse, Cell.length_enc, List.reverse_reverse] at hb
    have e : (physR [m]).reverse ++ E = m.enc.reverse ++ E := by simp [physR]
    have e2 : physR [m] ++ F = m.enc ++ F := by simp [physR]
    rw [e, e2]
    refine Pure.cast (MultiTape.Pure.more ?_ hb (Pure.done ?_))
      (by simp only [List.length_nil]; ring)
    · show (F.head? != some true) = true
      simpa using hF
    · show ((m.enc ++ F).head? != some true) = false
      rw [head?_enc_append, hm]; rfl
  | append_singleton u c ih =>
    have hc : c 0 = false := hu c (by simp)
    have hu' : ∀ c ∈ u, c 0 = false := fun c' h => hu c' (by simp [h])
    have hb := backN_exec q R A B O F ((physR (m :: u)).reverse ++ E) c.enc.reverse
    rw [List.length_reverse, Cell.length_enc, List.reverse_reverse] at hb
    have e : (physR (m :: (u ++ [c]))).reverse ++ E =
        c.enc.reverse ++ ((physR (m :: u)).reverse ++ E) := by
      rw [← List.cons_append, physR_append]; simp [physR]
    have e2 : physR (m :: (u ++ [c])) ++ F = physR (m :: u) ++ (c.enc ++ F) := by
      rw [← List.cons_append, physR_append]; simp [physR]
    rw [e, e2]
    have hF' : (c.enc ++ F).head? ≠ some true := by rw [head?_enc_append, hc]; simp
    refine Pure.cast (MultiTape.Pure.more ?_ hb (ih hu' _ hF'))
      (by simp only [List.length_append, List.length_singleton]; ring)
    show (F.head? != some true) = true
    simpa using hF

end cells

/-- Which tracks are read: the value is `x - y` if `sub`, otherwise `x`, where `x`, `y` are the
values of tracks `p`, `q`, negative values read as `0`. -/
structure Spec (w : ℕ) where
  p : Fin w
  q : Fin w
  sub : Bool

section spec
variable {w : ℕ} (sp : Spec w)

/-- Read one bit forward, keeping it if it belongs to track `p` or `q`. -/
def rdStep (i : Fin w) : Prg := .step fun q v =>
  let x := v.1.1.2.1.getD false
  ({q with cp := if i = sp.p then x else q.cp, cq := if i = sp.q then x else q.cq},
    acts .next .stay .stay .stay)

def rdList : List (Fin w) → Prg
  | [] => .skip
  | i :: is => .seq (rdStep sp i) (rdList is)

def readCell : Prg := rdList sp (List.finRange w)

theorem ite_mem_cons {α β : Type*} [DecidableEq α] (a i : α) (is : List α) (x y z : β)
    (hx : i = a → z = x) :
    (if a ∈ is then x else if i = a then z else y) = (if a ∈ i :: is then x else y) := by
  by_cases h1 : a ∈ is
  · simp [h1]
  by_cases h2 : i = a
  · subst h2; simp [hx rfl]
  · have h3 : a ≠ i := fun h => h2 h.symm
    simp [h1, h2, h3]

theorem rdList_exec (c : Cell w) (R A B O : Head) (F : List Bool) :
    ∀ (is : List (Fin w)) (q : Ctl) (P : List Bool),
    Pure (rdList sp is) (mk q ⟨P, is.map c ++ F⟩ R A B O)
      (mk {q with cp := if sp.p ∈ is then c sp.p else q.cp,
                  cq := if sp.q ∈ is then c sp.q else q.cq}
        ⟨(is.map c).reverse ++ P, F⟩ R A B O) is.length
  | [], q, P => by
    simp only [List.not_mem_nil, ↓reduceIte, List.map_nil, List.nil_append, List.reverse_nil,
      List.length_nil]
    exact Pure.skip
  | i :: is, q, P => by
    have ih := rdList_exec c R A B O F is
      {q with cp := if i = sp.p then c i else q.cp, cq := if i = sp.q then c i else q.cq}
      (c i :: P)
    have hs : Pure (rdStep sp i) (mk q ⟨P, (i :: is).map c ++ F⟩ R A B O)
        (mk {q with cp := if i = sp.p then c i else q.cp, cq := if i = sp.q then c i else q.cq}
          ⟨c i :: P, is.map c ++ F⟩ R A B O) 1 := Pure.step (by rfl)
    have e1 := ite_mem_cons sp.p i is (c sp.p) q.cp (c i) (fun h => by rw [h])
    have e2 := ite_mem_cons sp.q i is (c sp.q) q.cq (c i) (fun h => by rw [h])
    have el : ((i :: is).map c).reverse ++ P = (is.map c).reverse ++ c i :: P := by simp
    rw [← e1, ← e2, el]
    exact Pure.cast (Pure.seq' hs ih) (by simp only [List.length_cons]; omega)

/-- The control after reading a cell. -/
def rdC (q : Ctl) (c : Cell w) : Ctl := {q with cp := c sp.p, cq := c sp.q}

theorem readCell_exec (c : Cell w) (R A B O : Head) (F : List Bool) (q : Ctl) (P : List Bool) :
    Pure (readCell sp) (mk q ⟨P, c.enc ++ F⟩ R A B O)
      (mk (rdC sp q c) ⟨c.enc.reverse ++ P, F⟩ R A B O) w := by
  have h := rdList_exec sp c R A B O F (List.finRange w) q P
  simp only [List.mem_finRange, ↓reduceIte, List.length_finRange, ← List.ofFn_eq_map] at h
  exact h

theorem isSome_enc [NeZero w] (c : Cell w) (F : List Bool) : (c.enc ++ F).head?.isSome = true := by
  rw [head?_enc_append]; rfl

/-- First pass: the bits of the last cell on tracks `p`, `q`. -/
def pass1 : Prg := .loop (fun _ v => v.1.1.2.1.isSome) (readCell sp)

theorem pass1_exec [NeZero w] (R A B O : Head) :
    ∀ (cs : List (Cell w)) (q : Ctl) (P : List Bool),
    Pure (pass1 sp) (mk q ⟨P, physR cs⟩ R A B O)
      (mk (cs.foldl (rdC sp) q) ⟨(physR cs).reverse ++ P, []⟩ R A B O) (cs.length * (w + 1) + 1)
  | [], q, P => by
    simp only [physR_nil, List.reverse_nil, List.nil_append, List.foldl_nil, List.length_nil,
      zero_mul, zero_add]
    exact Pure.done (by rfl)
  | c :: cs, q, P => by
    have ih := pass1_exec R A B O cs (rdC sp q c) (c.enc.reverse ++ P)
    have hr := readCell_exec sp c R A B O (physR cs) q P
    have e : (physR (c :: cs)).reverse ++ P = (physR cs).reverse ++ (c.enc.reverse ++ P) := by
      simp
    rw [e, physR_cons, List.foldl_cons]
    refine Pure.cast (MultiTape.Pure.more ?_ hr ih) (by simp only [List.length_cons]; ring)
    exact isSome_enc c _

/-- Keep the signs, clear the borrow. -/
def latch : Prg := .step fun q _ => ({q with sp := q.cp, sq := q.cq, c := false},
  acts .stay .stay .stay .stay)

/-- Write one bit of `x - y` on `A`, least significant first. -/
def diffStep : Prg := .step fun q _ =>
  let x := !q.sp && q.cp
  let y := sp.sub && !q.sq && q.cq
  ({q with c := (!x && y) || (!(x ^^ y) && q.c)}, acts .stay (.put (x ^^ y ^^ q.c)) .stay .stay)

/-- Second pass: the difference on `A`. -/
def pass2 : Prg := .loop (fun _ v => v.1.1.2.1.isSome) (.seq (readCell sp) (diffStep sp))

/-- The bits of track `p`, read as `0` when the sign `s` is set. -/
def xsOf (s : Bool) (cs : List (Cell w)) : List Bool := cs.map fun c => !s && c sp.p

def ysOf (s : Bool) (cs : List (Cell w)) : List Bool := cs.map fun c => sp.sub && !s && c sp.q

theorem pass2_exec [NeZero w] (R B O : Head) :
    ∀ (cs : List (Cell w)) (q : Ctl) (P acc : List Bool), ∃ q' : Ctl, q'.bit = q.bit ∧
    Pure (pass2 sp) (mk q ⟨P, physR cs⟩ R ⟨acc, []⟩ B O)
      (mk q' ⟨(physR cs).reverse ++ P, []⟩ R
        ⟨(subRun q.c (xsOf sp q.sp cs) (ysOf sp q.sq cs)).1.reverse ++ acc, []⟩ B O)
      (cs.length * (w + 2) + 1)
  | [], q, P, acc => by
    refine ⟨q, rfl, ?_⟩
    simp only [physR_nil, List.reverse_nil, List.nil_append, xsOf, ysOf, List.map_nil, subRun,
      List.length_nil, zero_mul, zero_add]
    exact Pure.done (by rfl)
  | c :: cs, q, P, acc => by
    obtain ⟨q', hq', ih⟩ := pass2_exec R B O cs
      {rdC sp q c with c := (!(!q.sp && c sp.p) && (sp.sub && !q.sq && c sp.q)) ||
        (!((!q.sp && c sp.p) ^^ (sp.sub && !q.sq && c sp.q)) && q.c)} (c.enc.reverse ++ P)
      (((!q.sp && c sp.p) ^^ (sp.sub && !q.sq && c sp.q) ^^ q.c) :: acc)
    refine ⟨q', hq', ?_⟩
    have hr := readCell_exec sp c R ⟨acc, []⟩ B O (physR cs) q P
    have hd : Pure (diffStep sp) (mk (rdC sp q c) ⟨c.enc.reverse ++ P, physR cs⟩ R ⟨acc, []⟩ B O)
        (mk {rdC sp q c with c := (!(!q.sp && c sp.p) && (sp.sub && !q.sq && c sp.q)) ||
          (!((!q.sp && c sp.p) ^^ (sp.sub && !q.sq && c sp.q)) && q.c)}
          ⟨c.enc.reverse ++ P, physR cs⟩ R
          ⟨((!q.sp && c sp.p) ^^ (sp.sub && !q.sq && c sp.q) ^^ q.c) :: acc, []⟩ B O) 1 :=
      Pure.step (by rfl)
    have e : (physR (c :: cs)).reverse ++ P = (physR cs).reverse ++ (c.enc.reverse ++ P) := by
      simp
    have e2 : (subRun q.c (xsOf sp q.sp (c :: cs)) (ysOf sp q.sq (c :: cs))).1.reverse ++ acc =
        (subRun ((!(!q.sp && c sp.p) && (sp.sub && !q.sq && c sp.q)) ||
          (!((!q.sp && c sp.p) ^^ (sp.sub && !q.sq && c sp.q)) && q.c))
          (xsOf sp q.sp cs) (ysOf sp q.sq cs)).1.reverse ++
          (((!q.sp && c sp.p) ^^ (sp.sub && !q.sq && c sp.q) ^^ q.c) :: acc) := by
      simp [xsOf, ysOf, subRun]
    rw [e, e2, physR_cons]
    refine Pure.cast (MultiTape.Pure.more ?_ (Pure.seq' hr hd) ih)
      (by simp only [List.length_cons]; ring)
    exact isSome_enc c _

/-- The sign of the difference is the last bit written on `A`; it is also the initial carry. -/
def signA : Prg := .step fun q v =>
  let t := v.2.1.1.getD false
  ({q with s := t, c := t}, acts .stay .stay .stay .stay)

def rewindA : Prg :=
  .loop (fun _ v => v.2.1.1.isSome) (.step fun q _ => (q, acts .stay .back .stay .stay))

theorem rewindA_exec (q : Ctl) (L R B O : Head) : ∀ (l r : List Bool),
    Pure rewindA (mk q L R ⟨l, r⟩ B O) (mk q L R ⟨[], l.reverse ++ r⟩ B O) (2 * l.length + 1)
  | [], r => Pure.done (by rfl)
  | x :: l, r => by
    have ih := rewindA_exec q L R B O l (x :: r)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact Pure.cast (MultiTape.Pure.more (by rfl) (Pure.step (by rfl)) ih)
      (by simp only [List.length_cons]; ring)

/-- Absolute value on `B`: complement and add one when the sign is set. -/
def negPass : Prg := .loop (fun _ v => v.2.1.2.1.isSome) (.step fun q v =>
  let y := v.2.1.2.1.getD false ^^ q.s
  ({q with c := y && q.c}, acts .stay .next (.put (y ^^ q.c)) .stay))

theorem negPass_exec (L R O : Head) : ∀ (ds : List Bool) (q : Ctl) (P bs : List Bool),
    ∃ q' : Ctl, q'.bit = q.bit ∧ q'.s = q.s ∧
    Pure negPass (mk q L R ⟨P, ds⟩ ⟨bs, []⟩ O)
      (mk q' L R ⟨ds.reverse ++ P, []⟩ ⟨(negRun q.s q.c ds).1.reverse ++ bs, []⟩ O)
      (2 * ds.length + 1)
  | [], q, P, bs => ⟨q, rfl, rfl, by
      simp only [List.reverse_nil, List.nil_append, negRun, List.length_nil, mul_zero, zero_add]
      exact Pure.done (by rfl)⟩
  | x :: ds, q, P, bs => by
    obtain ⟨q', hq', hs', ih⟩ := negPass_exec L R O ds {q with c := (x ^^ q.s) && q.c} (x :: P)
      ((x ^^ q.s ^^ q.c) :: bs)
    refine ⟨q', hq', hs', ?_⟩
    have e1 : (x :: ds).reverse ++ P = ds.reverse ++ x :: P := by simp
    have e2 : (negRun q.s q.c (x :: ds)).1.reverse ++ bs =
        (negRun q.s ((x ^^ q.s) && q.c) ds).1.reverse ++ (x ^^ q.s ^^ q.c) :: bs := by
      simp [negRun]
    rw [e1, e2]
    exact Pure.cast (MultiTape.Pure.more (by rfl) (Pure.step (by rfl)) ih)
      (by simp only [List.length_cons]; ring)

def eraseA : Prg :=
  .loop (fun _ v => v.2.1.1.isSome) (.step fun q _ => (q, acts .stay .erase .stay .stay))

theorem eraseA_exec (q : Ctl) (L R B O : Head) : ∀ l : List Bool,
    Pure eraseA (mk q L R ⟨l, []⟩ B O) (mk q L R ⟨[], []⟩ B O) (2 * l.length + 1)
  | [] => Pure.done (by rfl)
  | x :: l => Pure.cast
      (MultiTape.Pure.more (by rfl) (Pure.step (by rfl)) (eraseA_exec q L R B O l))
      (by simp only [List.length_cons]; ring)

/-- Erase the leading zeros of the magnitude, from the end of `B`. -/
def trimB : Prg := .loop (fun _ v => v.2.2.1.1 == some false)
  (.step fun q _ => (q, acts .stay .stay .erase .stay))

theorem trimB_exec (q : Ctl) (L R A O : Head) (l : List Bool) (hl : l.head? ≠ some false) :
    ∀ z : ℕ, Pure trimB (mk q L R A ⟨List.replicate z false ++ l, []⟩ O) (mk q L R A ⟨l, []⟩ O)
      (2 * z + 1)
  | 0 => Pure.done (by
      show (l.head? == some false) = false
      simpa using hl)
  | z + 1 => Pure.cast (MultiTape.Pure.more (by rfl) (Pure.step (by rfl))
      (trimB_exec q L R A O l hl z)) (by ring)

def rewindB : Prg :=
  .loop (fun _ v => v.2.2.1.1.isSome) (.step fun q _ => (q, acts .stay .stay .back .stay))

theorem rewindB_exec (q : Ctl) (L R A O : Head) : ∀ (l r : List Bool),
    Pure rewindB (mk q L R A ⟨l, r⟩ O) (mk q L R A ⟨[], l.reverse ++ r⟩ O) (2 * l.length + 1)
  | [], r => Pure.done (by rfl)
  | x :: l, r => by
    have ih := rewindB_exec q L R A O l (x :: r)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact Pure.cast (MultiTape.Pure.more (by rfl) (Pure.step (by rfl)) ih)
      (by simp only [List.length_cons]; ring)

def eraseB : Prg :=
  .loop (fun _ v => v.2.2.1.1.isSome) (.step fun q _ => (q, acts .stay .stay .erase .stay))

theorem eraseB_exec (q : Ctl) (L R A O : Head) : ∀ l : List Bool,
    Pure eraseB (mk q L R A ⟨l, []⟩ O) (mk q L R A ⟨[], []⟩ O) (2 * l.length + 1)
  | [] => Pure.done (by rfl)
  | x :: l => Pure.cast
      (MultiTape.Pure.more (by rfl) (Pure.step (by rfl)) (eraseB_exec q L R A O l))
      (by simp only [List.length_cons]; ring)

/-- Write `1 s`, the frame of the sign. -/
def header : Prg := .seq (.step fun q _ => (q, acts .stay .stay .stay (.put true)))
  (.step fun q _ => (q, acts .stay .stay .stay (.put q.s)))

def copyBody : Prg :=
  .seq (.step fun q v => ({q with c := v.2.2.1.2.1.getD false}, acts .stay .stay .next (.put true)))
    (.step fun q _ => (q, acts .stay .stay .stay (.put q.c)))

/-- Copy `B` framed to `O`: `1 x` for every bit `x`. -/
def copyB : Prg := .loop (fun _ v => v.2.2.1.2.1.isSome) copyBody

theorem copyB_exec (L R A : Head) : ∀ (ms : List Bool) (q : Ctl) (P o : List Bool),
    ∃ q' : Ctl, q'.bit = q.bit ∧
    Pure copyB (mk q L R A ⟨P, ms⟩ ⟨o, []⟩)
      (mk q' L R A ⟨ms.reverse ++ P, []⟩ ⟨(ms.flatMap fun x => [true, x]).reverse ++ o, []⟩)
      (3 * ms.length + 1)
  | [], q, P, o => ⟨q, rfl, by
      simp only [List.reverse_nil, List.nil_append, List.flatMap_nil, List.length_nil, mul_zero,
        zero_add]
      exact Pure.done (by rfl)⟩
  | x :: ms, q, P, o => by
    obtain ⟨q', h1, ih⟩ := copyB_exec L R A ms {q with c := x} (x :: P) (x :: true :: o)
    refine ⟨q', h1, ?_⟩
    have e1 : (x :: ms).reverse ++ P = ms.reverse ++ x :: P := by simp
    have e2 : ((x :: ms).flatMap fun x => [true, x]).reverse ++ o =
        (ms.flatMap fun x => [true, x]).reverse ++ x :: true :: o := by simp
    rw [e1, e2]
    exact Pure.cast (MultiTape.Pure.more (by rfl)
      (Pure.seq' (Pure.step (by rfl)) (Pure.step (by rfl))) ih)
      (by simp only [List.length_cons]; ring)

def trailer : Prg := .seq (.step fun q _ => (q, acts .stay .stay .stay (.put false)))
  (.step fun q _ => (q, acts .stay .stay .stay (.put false)))

end spec

/-! ## 4. The value and its bits -/

section value
variable {w : ℕ}

/-- The value written for `sp`: `x - y` or `x`, with negative track values read as `0`. -/
def val (sp : Spec w) (cs : List (Cell w)) : ℤ :=
  ((num sp.p cs).toNat : ℤ) - if sp.sub then ((num sp.q cs).toNat : ℤ) else 0

theorem clamp_bits (l : List Bool) (b : Bool) :
    (uval ((l ++ [b]).map fun x => !b && x) : ℤ) = (sval (l ++ [b])).toNat ∧
      uval ((l ++ [b]).map fun x => !b && x) < 2 ^ l.length := by
  have h := uval_lt l
  have h' : ((uval l : ℕ) : ℤ) < 2 ^ l.length := by exact_mod_cast h
  rw [sval_append_singleton]
  cases b
  · have e : (l ++ [false]).map (fun x => !false && x) = l ++ [false] := by simp
    rw [e, uval_append_singleton]
    refine ⟨?_, by simpa using h⟩
    simp
  · have hz : uval ((l ++ [true]).map fun x => !true && x) = 0 :=
      uval_eq_zero_iff.2 (by simp)
    rw [hz]
    refine ⟨?_, by positivity⟩
    simp only [Bool.toNat_true, Nat.cast_one, one_mul, Nat.cast_zero]
    rw [Int.toNat_of_nonpos (by linarith)]; rfl

theorem foldl_rdC_bit (sp : Spec w) : ∀ (q : Ctl) (cs : List (Cell w)),
    (cs.foldl (rdC sp) q).bit = q.bit
  | _, [] => rfl
  | q, c :: cs => foldl_rdC_bit sp (rdC sp q c) cs

theorem foldl_rdC (sp : Spec w) (q : Ctl) (cs : List (Cell w)) (c : Cell w) :
    ((cs ++ [c]).foldl (rdC sp) q).cp = c sp.p ∧ ((cs ++ [c]).foldl (rdC sp) q).cq = c sp.q := by
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]; exact ⟨rfl, rfl⟩

/-- The bits written by the program: the difference, its sign, its magnitude without leading
zeros. -/
theorem value_bits [NeZero w] (sp : Spec w) (cs : List (Cell w)) (c : Cell w) :
    let ds := (subRun false (xsOf sp (c sp.p) (cs ++ [c])) (ysOf sp (c sp.q) (cs ++ [c]))).1
    let t := ds.reverse.head?.getD false
    ds.length = cs.length + 1 ∧ t = decide (val sp (cs ++ [c]) < 0) ∧
      (negRun t t ds).1.length = cs.length + 1 ∧
      trimZ (negRun t t ds).1 = magBits (val sp (cs ++ [c])).natAbs := by
  intro ds t
  set n := cs.length
  have hx : xsOf sp (c sp.p) (cs ++ [c]) =
      (track sp.p cs ++ [c sp.p]).map fun x => !(c sp.p) && x := by
    simp [xsOf, track]
  have hy : ysOf sp (c sp.q) (cs ++ [c]) = if sp.sub then
      (track sp.q cs ++ [c sp.q]).map (fun x => !(c sp.q) && x)
      else List.replicate (n + 1) false := by
    cases h : sp.sub <;> simp [ysOf, track, h, n, List.replicate_succ']
  obtain ⟨cx, hxl⟩ := clamp_bits (track sp.p cs) (c sp.p)
  obtain ⟨cy, hyl⟩ := clamp_bits (track sp.q cs) (c sp.q)
  rw [← hx] at cx hxl
  have hlt : (track sp.p cs).length = n := by simp [track, n]
  have hlq : (track sp.q cs).length = n := by simp [track, n]
  set X := uval (xsOf sp (c sp.p) (cs ++ [c]))
  set Y := uval (ysOf sp (c sp.q) (cs ++ [c]))
  have hY : (Y : ℤ) = (if sp.sub then ((num sp.q (cs ++ [c])).toNat : ℤ) else 0) ∧ Y < 2 ^ n := by
    simp only [Y, hy]
    cases sp.sub
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [uval_eq_zero_iff.2 (by simp)]; exact ⟨rfl, by positivity⟩
    · simp only [↓reduceIte, num, track_append, track_cons, track_nil]
      exact ⟨cy, hlq ▸ hyl⟩
  have hX : (X : ℤ) = (num sp.p (cs ++ [c])).toNat := by
    simp only [X, num, track_append, track_cons, track_nil]; exact cx
  have hXl : X < 2 ^ n := hlt ▸ hxl
  have hv : val sp (cs ++ [c]) = X - Y := by rw [val, hX, hY.1]
  have hlen : (xsOf sp (c sp.p) (cs ++ [c])).length = (ysOf sp (c sp.q) (cs ++ [c])).length := by
    simp [xsOf, ysOf]
  have hdl : ds.length = n + 1 := by
    rw [length_subRun _ _ _ hlen]; simp [xsOf, n]
  have hsub := subRun_val false _ _ hlen
  have hxlen : (xsOf sp (c sp.p) (cs ++ [c])).length = n + 1 := by simp [xsOf, n]
  rw [hxlen] at hsub
  change (uval ds : ℤ) - _ = X - Y - _ at hsub
  have hP : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
  -- the difference in two's complement
  have hsv : sval ds = val sp (cs ++ [c]) := by
    have hne : ds ≠ [] := by rw [← List.length_pos_iff]; omega
    have hr := sval_mem_range hne
    rw [hdl, Nat.add_sub_cancel] at hr
    refine eq_of_modEq_of_range (n := n) ?_ hr ?_
    · have hm := sval_modEq ds
      rw [hdl] at hm
      refine hm.trans ?_
      rw [hv, Int.ModEq]
      have : (uval ds : ℤ) = X - Y + 2 ^ (n + 1) *
          ((subRun false (xsOf sp (c sp.p) (cs ++ [c]))
            (ysOf sp (c sp.q) (cs ++ [c]))).2.toNat : ℤ) :=
        by simp only [Bool.toNat_false, Nat.cast_zero, sub_zero] at hsub; linarith
      rw [this, Int.add_mul_emod_self_left]
    · rw [hv]
      have h1 : (X : ℤ) < 2 ^ n := by exact_mod_cast hXl
      have h2 : (Y : ℤ) < 2 ^ n := by exact_mod_cast hY.2
      constructor <;> linarith [Int.natCast_nonneg X, Int.natCast_nonneg Y]
  obtain ⟨ds0, t', hds⟩ := exists_append_singleton (show ds ≠ [] by
    rw [← List.length_pos_iff]; omega)
  have ht : t = t' := by simp [t, hds]
  have hl0 : ds0.length = n := by
    have := congrArg List.length hds; simp at this; omega
  have hneg := negRun_val t t ds
  have hu0 := uval_lt ds0
  rw [hl0] at hu0
  have hnl : (negRun t t ds).1.length = n + 1 := by rw [length_negRun, hdl]
  refine ⟨hdl, ?_, hnl, ?_⟩
  · have h := sval_append_singleton_neg_iff ds0 t'
    rw [← hds] at h
    rw [ht, ← hsv]
    cases t' <;> simp [h]
  rw [trimZ_eq]
  congr 1
  have hud : uval ds = uval ds0 + t'.toNat * 2 ^ n := by rw [hds, uval_append_singleton, hl0]
  have hsv' : sval ds = (uval ds0 : ℤ) - ((t'.toNat * 2 ^ n : ℕ) : ℤ) := by
    rw [hds, sval_append_singleton, hl0]; push_cast; ring
  rw [← hsv, hsv', ht]
  rw [hdl, pow_succ, ht] at hneg
  have hnot := uval_map_not ds
  rw [hdl, pow_succ, hud] at hnot
  generalize negRun t' t' ds = N at hneg ⊢
  generalize 2 ^ n = P at hneg hnot hu0 ⊢
  cases t'
  · have hm : uval (ds.map (· ^^ false)) = uval ds := by simp
    rw [hm, hud] at hneg
    simp only [Bool.toNat_false, zero_mul, add_zero, Nat.cast_zero, sub_zero, Int.natAbs_natCast]
      at hneg ⊢
    rcases Bool.eq_false_or_eq_true N.2 with h | h <;>
      simp only [h, Bool.toNat_true, Bool.toNat_false, mul_one, mul_zero, add_zero] at hneg <;>
      omega
  · simp only [Bool.toNat_true, one_mul] at hneg hnot ⊢
    have e : ((uval ds0 : ℤ) - (P : ℤ)).natAbs = P - uval ds0 := by omega
    rw [e]
    rcases Bool.eq_false_or_eq_true N.2 with h | h <;>
      simp only [h, Bool.toNat_true, Bool.toNat_false, mul_one, mul_zero, add_zero] at hneg <;>
      omega

end value

/-! ## 5. The whole program for one value -/

section emit
variable {w : ℕ}

/-- **Writing one value.** Find the marked cell, read the signs, write the difference on `A`,
its absolute value on `B`, trim, and append the frame to `O`; clear `A` and `B`. -/
def emit (sp : Spec w) : Prg :=
  .seq (gotoStart w) <| .seq (pass1 sp) <| .seq latch <| .seq (gotoStart w) <| .seq (pass2 sp) <|
  .seq signA <| .seq rewindA <| .seq negPass <| .seq eraseA <| .seq trimB <| .seq header <|
  .seq rewindB <| .seq copyB <| .seq trailer eraseB

/-- Local steps of `emit` on `n` cells of width `w` for a magnitude of `t` bits. -/
def emitTicks (w n t : ℕ) : ℕ := 4 * n * w + 11 * n + 2 * (n - t) + 7 * t + 17

theorem emitTicks_le (w n t : ℕ) (ht : t ≤ n) (hn : 1 ≤ n) :
    emitTicks w n t ≤ (4 * w + 35) * n := by
  unfold emitTicks
  have : 2 * (n - t) + 7 * t ≤ 7 * n := by omega
  nlinarith

theorem emit_exec [NeZero w] (sp : Spec w) {cs : List (Cell w)} (hcs : Marked cs) (E : List Bool)
    (q : Ctl) (R : Head) (o : List Bool) :
    ∃ q' : Ctl, q'.bit = q.bit ∧
    Pure (emit sp) (mk q ⟨rest cs E, []⟩ R ⟨[], []⟩ ⟨[], []⟩ ⟨o, []⟩)
      (mk q' ⟨rest cs E, []⟩ R ⟨[], []⟩ ⟨[], []⟩ ⟨(frame (ordBits (val sp cs))).reverse ++ o, []⟩)
      (emitTicks w cs.length (val sp cs).natAbs.size) := by
  obtain ⟨m, u, rfl, hm, hu⟩ := hcs
  obtain ⟨cs0, c, hc⟩ := exists_append_singleton (List.cons_ne_nil m u)
  rw [rest_eq]
  set L := (physR (m :: u)).reverse ++ E with hL
  set Z : Head := ⟨[], []⟩
  have g1 := gotoStart_exec q R Z Z ⟨o, []⟩ E m hm u hu [] (by simp)
  rw [List.append_nil] at g1
  have p1 := pass1_exec sp R Z Z ⟨o, []⟩ (m :: u) q E
  set q1 := (m :: u).foldl (rdC sp) q with hq1
  set q2 : Ctl := {q1 with sp := q1.cp, sq := q1.cq, c := false}
  have l1 : Pure latch (mk q1 ⟨L, []⟩ R Z Z ⟨o, []⟩) (mk q2 ⟨L, []⟩ R Z Z ⟨o, []⟩) 1 :=
    Pure.step (by rfl)
  have g2 := gotoStart_exec q2 R Z Z ⟨o, []⟩ E m hm u hu [] (by simp)
  rw [List.append_nil] at g2
  obtain ⟨q3, hq3, p2⟩ := pass2_exec sp R Z ⟨o, []⟩ (m :: u) q2 E []
  rw [List.append_nil] at p2
  set ds := (subRun false (xsOf sp q1.cp (m :: u)) (ysOf sp q1.cq (m :: u))).1 with hds
  have p2' : Pure (pass2 sp) (mk q2 ⟨E, physR (m :: u)⟩ R Z Z ⟨o, []⟩)
      (mk q3 ⟨L, []⟩ R ⟨ds.reverse, []⟩ Z ⟨o, []⟩) ((m :: u).length * (w + 2) + 1) := p2
  set t := ds.reverse.head?.getD false
  set q4 : Ctl := {q3 with s := t, c := t}
  have sa : Pure signA (mk q3 ⟨L, []⟩ R ⟨ds.reverse, []⟩ Z ⟨o, []⟩)
      (mk q4 ⟨L, []⟩ R ⟨ds.reverse, []⟩ Z ⟨o, []⟩) 1 := Pure.step (by rfl)
  have ra := rewindA_exec q4 ⟨L, []⟩ R Z ⟨o, []⟩ ds.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at ra
  obtain ⟨q5, hq5, hs5, np⟩ := negPass_exec ⟨L, []⟩ R ⟨o, []⟩ ds q4 [] []
  simp only [List.append_nil] at np
  set N := (negRun t t ds).1
  have np' : Pure negPass (mk q4 ⟨L, []⟩ R ⟨[], ds⟩ Z ⟨o, []⟩)
      (mk q5 ⟨L, []⟩ R ⟨ds.reverse, []⟩ ⟨N.reverse, []⟩ ⟨o, []⟩) (2 * ds.length + 1) := np
  have ea := eraseA_exec q5 ⟨L, []⟩ R ⟨N.reverse, []⟩ ⟨o, []⟩ ds.reverse
  rw [List.length_reverse] at ea
  obtain ⟨hsplit, hlast⟩ := trimZ_spec N
  have tb := trimB_exec q5 ⟨L, []⟩ R Z ⟨o, []⟩ (trimZ N).reverse (by rwa [List.head?_reverse])
    (N.length - (trimZ N).length)
  rw [← hsplit] at tb
  have hd : Pure header (mk q5 ⟨L, []⟩ R Z ⟨(trimZ N).reverse, []⟩ ⟨o, []⟩)
      (mk q5 ⟨L, []⟩ R Z ⟨(trimZ N).reverse, []⟩ ⟨q5.s :: true :: o, []⟩) 2 :=
    Pure.seq' (Pure.step (by rfl)) (Pure.step (by rfl))
  have rb := rewindB_exec q5 ⟨L, []⟩ R Z ⟨q5.s :: true :: o, []⟩ (trimZ N).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at rb
  obtain ⟨q6, hq6, cb⟩ := copyB_exec ⟨L, []⟩ R Z (trimZ N) q5 [] (q5.s :: true :: o)
  simp only [List.append_nil] at cb
  set X := ((trimZ N).flatMap fun x => [true, x]).reverse ++ q5.s :: true :: o
  have tr : Pure trailer (mk q6 ⟨L, []⟩ R Z ⟨(trimZ N).reverse, []⟩ ⟨X, []⟩)
      (mk q6 ⟨L, []⟩ R Z ⟨(trimZ N).reverse, []⟩ ⟨false :: false :: X, []⟩) 2 :=
    Pure.seq' (Pure.step (by rfl)) (Pure.step (by rfl))
  have eb := eraseB_exec q6 ⟨L, []⟩ R Z ⟨false :: false :: X, []⟩ (trimZ N).reverse
  rw [List.length_reverse] at eb
  have h := Pure.seq' g1 <| Pure.seq' p1 <| Pure.seq' l1 <| Pure.seq' g2 <| Pure.seq' p2' <|
    Pure.seq' sa <| Pure.seq' ra <| Pure.seq' np' <| Pure.seq' ea <| Pure.seq' tb <|
    Pure.seq' hd <| Pure.seq' rb <| Pure.seq' cb <| Pure.seq' tr eb
  -- the value
  have vb := value_bits sp cs0 c
  have hf := foldl_rdC sp q cs0 c
  rw [← hc] at vb hf
  rw [← hq1] at hf
  obtain ⟨hdl, hsign, hnl, htrim⟩ := vb
  rw [← hf.1, ← hf.2] at hdl hsign hnl htrim
  change t = _ at hsign
  change N.length = _ at hnl
  change trimZ N = _ at htrim
  have hO : false :: false :: X = (frame (ordBits (val sp (m :: u)))).reverse ++ o := by
    simp only [X, hs5, htrim, ordBits, frame, ← hsign]
    simp [q4]
  rw [hO] at h
  refine ⟨q6, ?_, Pure.cast h ?_⟩
  · rw [hq6, hq5]
    show q3.bit = q.bit
    rw [hq3]
    exact foldl_rdC_bit sp q _
  · have hlen : (m :: u).length = cs0.length + 1 := by rw [hc]; simp
    have hu' : u.length = cs0.length := by simpa using hlen
    rw [hdl, hnl, htrim, length_magBits, hlen, hu']
    unfold emitTicks
    generalize (val sp (m :: u)).natAbs.size = k
    generalize cs0.length = n
    ring_nf

end emit

/-! ## 6. Several values, and the bit machine on the same heads -/

section several
variable {w : ℕ}

/-- Write the values of `sps` in order. -/
def emitAll : List (Spec w) → Prg
  | [] => .skip
  | sp :: sps => .seq (emit sp) (emitAll sps)

/-- The frames written for `sps`. -/
def outBits (sps : List (Spec w)) (cs : List (Cell w)) : List Bool :=
  sps.flatMap fun sp => frame (ordBits (val sp cs))

/-- Local steps of `emitAll sps`. -/
def allTicks (sps : List (Spec w)) (cs : List (Cell w)) : ℕ :=
  (sps.map fun sp => emitTicks w cs.length (val sp cs).natAbs.size).sum

theorem emitAll_exec [NeZero w] {cs : List (Cell w)} (hcs : Marked cs) (E : List Bool) (R : Head) :
    ∀ (sps : List (Spec w)) (q : Ctl) (o : List Bool), ∃ q' : Ctl, q'.bit = q.bit ∧
    Pure (emitAll sps) (mk q ⟨rest cs E, []⟩ R ⟨[], []⟩ ⟨[], []⟩ ⟨o, []⟩)
      (mk q' ⟨rest cs E, []⟩ R ⟨[], []⟩ ⟨[], []⟩ ⟨(outBits sps cs).reverse ++ o, []⟩)
      (allTicks sps cs)
  | [], q, o => ⟨q, rfl, by
      simp only [outBits, allTicks, List.flatMap_nil, List.reverse_nil, List.nil_append,
        List.map_nil, List.sum_nil]
      exact Pure.skip⟩
  | sp :: sps, q, o => by
    obtain ⟨q₁, h₁, e₁⟩ := emit_exec sp hcs E q R o
    obtain ⟨q₂, h₂, e₂⟩ := emitAll_exec hcs E R sps q₁ ((frame (ordBits (val sp cs))).reverse ++ o)
    refine ⟨q₂, h₂.trans h₁, ?_⟩
    have e : (outBits (sp :: sps) cs).reverse ++ o =
        (outBits sps cs).reverse ++ ((frame (ordBits (val sp cs))).reverse ++ o) := by
      simp [outBits]
    rw [e]
    exact Pure.cast (Pure.seq' e₁ e₂) (by simp [allTicks])

theorem trimZ_length_le (l : List Bool) : (trimZ l).length ≤ l.length := by
  have h := congrArg List.length (trimZ_spec l).1
  simp only [List.length_reverse, List.length_append, List.length_replicate] at h
  omega

/-- The magnitude has at most as many bits as there are cells. -/
theorem size_le_length [NeZero w] (sp : Spec w) {cs : List (Cell w)} (hcs : cs ≠ []) :
    (val sp cs).natAbs.size ≤ cs.length := by
  obtain ⟨cs0, c, rfl⟩ := exists_append_singleton hcs
  obtain ⟨-, -, hn, ht⟩ := value_bits sp cs0 c
  have h2 : (magBits (val sp (cs0 ++ [c])).natAbs).length ≤ cs0.length + 1 := by
    rw [← ht, ← hn]; exact trimZ_length_le _
  rw [length_magBits] at h2
  simpa using h2

theorem allTicks_le [NeZero w] (sps : List (Spec w)) {cs : List (Cell w)} (hcs : cs ≠ []) :
    allTicks sps cs ≤ sps.length * ((4 * w + 35) * cs.length) := by
  have hn : 1 ≤ cs.length := List.length_pos_iff.2 hcs
  unfold allTicks
  induction sps with
  | nil => simp
  | cons sp sps ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := emitTicks_le w cs.length _ (size_le_length sp hcs) hn
    nlinarith

end several

section lift

/-- A program of the bit machine on the stacks, the other tapes and the control kept. -/
def liftC : Code stackBank 1 Bool → Prg
  | .skip => .skip
  | .step δ => .step fun q v =>
      ({q with bit := (δ q.bit v.1).1}, ((δ q.bit v.1).2, (.stay, (.stay, .stay))))
  | .draw δ => .draw fun q x => {q with bit := δ q.bit x}
  | .seq a b => .seq (liftC a) (liftC b)
  | .branch f a b => .branch (fun q v => f q.bit v.1) (liftC a) (liftC b)
  | .loop f a => .loop (fun q v => f q.bit v.1) (liftC a)

theorem liftC_exec {c : Code stackBank 1 Bool} {s t : State stackBank Bool} {ω : Stream} {n d : ℕ}
    (h : Exec c s ω t n d) (r : Ctl) (A B O : Head) :
    Exec (liftC c) (mk {r with bit := s.1} s.2.1 s.2.2 A B O) ω
      (mk {r with bit := t.1} t.2.1 t.2.2 A B O) n d := by
  induction h with
  | skip => exact .skip
  | step => exact .step
  | draw => exact .draw
  | seq _ _ a b => exact .seq a b
  | @branch s ω t n c p q f _ ih =>
    apply Exec.branch
    change Exec (if f s.1 (view stackBank s.2) then liftC p else liftC q) _ _ _ _ _
    by_cases hb : f s.1 (view stackBank s.2) = true <;> simp [hb] at ih ⊢ <;> exact ih
  | done e => exact .done e
  | more e _ _ a b => exact .more e a b

/-- The accepted branch of a box, the output, and the restoration, on one set of heads. -/
def chain {m : ℕ} (X : FairBox m) (κ : Normalize.Key X.affine) (sps : List (Spec X.w)) : Prg :=
  .seq (liftC (compile (FairBox.rewind X κ).prog))
    (.seq (emitAll sps) (liftC (compile (FairBox.restore X).prog)))

/-- **An accepted branch on independent heads.** From the prepared tape, the branch program with
restoration on rejection, then `emitAll`, then the restoration stage: the prepared tape is given
back, the work tapes are clear, `O` has the frames appended, and only the bits of the branch are
read. -/
theorem chain_exec {m : ℕ} (X : FairBox m) (hX : FairBox.Clean X) (κ : Normalize.Key X.affine)
    (v : Stream) (hacc : (X.prog κ).bit X.cs v = true) (sps : List (Spec X.w)) (E o : List Bool)
    (b : Bool) (r : Ctl) :
    ∃ r' : Ctl, Exec (chain X κ sps)
      (mk {r with bit := b} ⟨rest X.cs E, []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨o, []⟩) v
      (mk {r' with bit := false} ⟨rest X.cs E, []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩
        ⟨(outBits sps ((X.prog κ).out X.cs v)).reverse ++ o, []⟩)
      ((X.prog κ).used X.cs v + (0 + 0))
      ((FairBox.rewind X κ).time X.cs v +
        (allTicks sps ((X.prog κ).out X.cs v) +
          (FairBox.restore X).time ((X.prog κ).out X.cs v))) := by
  have r₁ := FairBox.rewind_runs_accept X κ v hacc E b
  have e₁ := liftC_exec (simulate r₁) r ⟨[], []⟩ ⟨[], []⟩ ⟨o, []⟩
  obtain ⟨q', hq', e₂⟩ := emitAll_exec (FairBox.marked_prog_out X κ v) E ⟨[], []⟩ sps
    {r with bit := true} o
  have r₃ := (RStage.ofStage (FairBox.restore X)).runs (FairBox.marked_prog_out X κ v) E true
    (shiftBits 0 (shiftBits ((X.prog κ).used X.cs v) v))
  simp only [RStage.ofStage] at r₃
  rw [FairBox.restore_prog X hX κ v] at r₃
  have e₃ : Exec (liftC (compile (FairBox.restore X).prog))
      (mk {q' with bit := true} ⟨rest ((X.prog κ).out X.cs v) E, []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩
        ⟨(outBits sps ((X.prog κ).out X.cs v)).reverse ++ o, []⟩)
      (shiftBits 0 (shiftBits ((X.prog κ).used X.cs v) v))
      (mk {q' with bit := false} ⟨rest X.cs E, []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩
        ⟨(outBits sps ((X.prog κ).out X.cs v)).reverse ++ o, []⟩)
      0 ((FairBox.restore X).time ((X.prog κ).out X.cs v)) :=
    liftC_exec (simulate r₃) q' ⟨[], []⟩ ⟨[], []⟩
      ⟨(outBits sps ((X.prog κ).out X.cs v)).reverse ++ o, []⟩
  have hq : ({q' with bit := true} : Ctl) = q' := by cases q'; simp_all
  rw [hq] at e₃
  exact ⟨q', Exec.seq e₁ (Exec.seq (e₂ _) e₃)⟩

end lift

/-! ## 7. The output on the accepted attempt only -/

section trial

open Padding Prefix Boundary FairIntegration ResetMany

variable {m : ℕ} (ps : List (Pair m)) (sel : (X : FairBox m) → List (Spec X.w))

/-- Local steps of the output, on the tape left by the branch of an accepting attempt. -/
def emitCost (ω : ℕ → Bool) : ℕ :=
  match ps[hdr (rowsOf ps) ω]? with
  | none => 0
  | some p => allTicks (sel p.1) ((FairBox.rewind p.1 p.2).out p.1.cs (bstream ps p ω))

/-- On an accepting attempt the output cost is determined by the bits the attempt reads. -/
theorem emitCost_determined (ω ω' : ℕ → Bool) (hn : (resetT ps).result ω ≠ none)
    (h : ∀ i < (resetT ps).used ω, ω i = ω' i) : emitCost ps sel ω' = emitCost ps sel ω := by
  obtain ⟨p, hp, ht, -⟩ := resetT_accepts ps hn
  have hu : (resetT ps).used ω = hdrLen (rowsOf ps) + padLen (rowsOf ps) p.row +
      (FairBox.rewind p.1 p.2).used p.1.cs (bstream ps p ω) := by
    simp [resetT, hp, ht]
  rw [hu] at h
  have hh : hdr (rowsOf ps) ω' = hdr (rowsOf ps) ω := hdr_congr _ fun i hi => h i (by omega)
  have hb : ∀ i < (FairBox.rewind p.1 p.2).used p.1.cs (bstream ps p ω),
      bstream ps p ω i = bstream ps p ω' i := fun i hi => h _ (by omega)
  obtain ⟨d₁, -, -, -⟩ := rstage_determined (FairBox.rewind p.1 p.2) p.1.enc.marked hb
  simp only [emitCost, hh, hp, d₁]

/-- **The trial with output and restoration after acceptance.** `ResetMany.acceptT`, and on an
accepting attempt, before the restoration, the output written by `emitAll (sel X)`. -/
def outT : Trial (Fin m → ℕ) :=
  withSucc (acceptT ps) (emitCost ps sel) (emitCost_determined ps sel)

theorem outT_result : (outT ps sel).result = (resetT ps).result := rfl

theorem outT_used : (outT ps sel).used = (resetT ps).used := rfl

theorem emitCost_of_accept {ω : ℕ → Bool} {p : Pair m} (hp : ps[hdr (rowsOf ps) ω]? = some p)
    (hb : (p.1.prog p.2).bit p.1.cs (bstream ps p ω) = true) :
    emitCost ps sel ω = allTicks (sel p.1) ((p.1.prog p.2).out p.1.cs (bstream ps p ω)) := by
  simp only [emitCost, hp, FairBox.rewind_out_of_accept _ _ _ hb]

/-- **An accepting attempt on independent heads.** The result is the value of the output tracks of
the tape left by the branch. The branch, the output and the restoration are one run from the
prepared tape back to the prepared tape; the frames `outBits (sel X)` of that tape are appended to
`O`; the local steps are those charged by `outT` for the branch, the output and the restoration. -/
theorem outT_runs {ω : ℕ → Bool} {p : Pair m} (hp : ps[hdr (rowsOf ps) ω]? = some p)
    (ht : padOne (rowsOf ps) p.row ω = none)
    (hb : (p.1.prog p.2).bit p.1.cs (bstream ps p ω) = true) (hX : FairBox.Clean p.1)
    (E o : List Bool) (bit : Bool) (r : Ctl) :
    (outT ps sel).result ω = some (fun i =>
        (num (p.1.Λ.idx (.out i)) ((p.1.prog p.2).out p.1.cs (bstream ps p ω))).toNat) ∧
      ∃ r' : Ctl, Exec (chain p.1 p.2 (sel p.1))
        (mk {r with bit := bit} ⟨rest p.1.cs E, []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨o, []⟩)
        (bstream ps p ω)
        (mk {r' with bit := false} ⟨rest p.1.cs E, []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩
          ⟨(outBits (sel p.1) ((p.1.prog p.2).out p.1.cs (bstream ps p ω))).reverse ++ o, []⟩)
        ((p.1.prog p.2).used p.1.cs (bstream ps p ω) + (0 + 0))
        ((FairBox.rewind p.1 p.2).time p.1.cs (bstream ps p ω) +
          (emitCost ps sel ω + postCost ps ω)) := by
  refine ⟨(acceptT_runs ps hp ht hb hX E bit).1, ?_⟩
  rw [emitCost_of_accept ps sel hp hb, postCost_of_accept ps hp hb]
  exact chain_exec p.1 hX p.2 _ hb (sel p.1) E o bit r

/-- The output of one box takes at most `6 · |sel X| · restoreConst · n` local steps. -/
theorem allTicks_prog_le (X : FairBox m) (κ : Normalize.Key X.affine) (v : Stream)
    (sps : List (Spec X.w)) :
    allTicks sps ((X.prog κ).out X.cs v) ≤
      sps.length * (6 * (restoreConst (w := X.w) (extCells X.F) * X.cs.length)) := by
  have hne : (X.prog κ).out X.cs v ≠ [] :=
    LinearFiber.Prepare.ne_nil_of_marked (FairBox.marked_prog_out X κ v)
  refine (allTicks_le sps hne).trans (Nat.mul_le_mul_left _ ?_)
  rw [FairBox.length_prog_out]
  have hn : 1 ≤ X.cs.length :=
    List.length_pos_of_ne_nil (LinearFiber.Prepare.ne_nil_of_marked X.enc.marked)
  have hw : 1 ≤ X.w := Nat.one_le_iff_ne_zero.2 (NeZero.ne X.w)
  unfold restoreConst
  set c := extCells X.F
  set n := X.cs.length
  have h1 : 1 ≤ X.w * n := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : c ≤ c * (X.w * n) := Nat.le_mul_of_pos_right c (by omega)
  have h3 : X.w * c ≤ X.w * c * n := Nat.le_mul_of_pos_right _ (by omega)
  nlinarith [h2, h3]

end trial

section merged

open FairIntegration ResetMany

variable {N : ℕ} {α : Type*}

/-- As `ResetMany.acceptMergedExec`, with the trial `outT`: on an accepting attempt the output is
written, then the prepared tape is restored. -/
noncomputable def outMergedExec (f : (Fin N → ℕ) → α) (inf : Bool) (cost : ℕ)
    (Xs : List (FairBox N)) (sel : (X : FairBox N) → List (Spec X.w)) : Execution α :=
  if inf then
    { decision := .infinite
      decideCost := cost
      sample := fun _ => none
      sampleCost := fun _ => 0
      bitsRead := fun _ => 0 }
  else if Xs.isEmpty then
    { decision := .empty
      decideCost := cost
      sample := fun _ => none
      sampleCost := fun _ => 0
      bitsRead := fun _ => 0 }
  else
    Execution.ofTrial .finite cost (Signed.mapTrial (outT (pairsOf Xs) sel) f)

/-- The measured output of one sample: `0` when nothing is sampled. -/
noncomputable def postEmit (inf : Bool) (Xs : List (FairBox N))
    (sel : (X : FairBox N) → List (Spec X.w)) (ω : ℕ → Bool) : ℝ≥0∞ :=
  if inf then 0 else if Xs.isEmpty then 0 else
    succExtra (acceptT (pairsOf Xs)) (emitCost (pairsOf Xs) sel) ω

variable (f : (Fin N → ℕ) → α) (inf : Bool) (cost : ℕ) (Xs : List (FairBox N))
  (sel : (X : FairBox N) → List (Spec X.w))

/-- Same decision, decision cost, output and bits read as `acceptMergedExec`. -/
theorem outMergedExec_eq :
    (outMergedExec f inf cost Xs sel).decision = (acceptMergedExec f inf cost Xs).decision ∧
      (outMergedExec f inf cost Xs sel).decideCost = (acceptMergedExec f inf cost Xs).decideCost ∧
      (outMergedExec f inf cost Xs sel).sample = (acceptMergedExec f inf cost Xs).sample ∧
      (outMergedExec f inf cost Xs sel).bitsRead = (acceptMergedExec f inf cost Xs).bitsRead := by
  unfold outMergedExec acceptMergedExec
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, output_congr rfl rfl, totalUsed_congr rfl rfl⟩

/-- **Measured sampling cost**: that of `acceptMergedExec` plus the output on the accepted
attempt. -/
theorem outMergedExec_sampleCost (ω : ℕ → Bool) :
    (outMergedExec f inf cost Xs sel).sampleCost ω =
      (acceptMergedExec f inf cost Xs).sampleCost ω + postEmit inf Xs sel ω := by
  unfold outMergedExec acceptMergedExec postEmit
  split_ifs
  · simp
  · simp
  · simp only [Execution.ofTrial, Signed.mapTrial_totalCost]
    exact withSucc_totalCost _ _ _ ω

/-- **Reservation**: one output is at most `R` local steps when `R` bounds it on every branch. -/
theorem postEmit_le {R : ℕ}
    (hR : ∀ X ∈ Xs, ∀ κ v, allTicks (sel X) ((X.prog κ).out X.cs v) ≤ R) (ω : ℕ → Bool) :
    postEmit inf Xs sel ω ≤ R := by
  unfold postEmit
  split_ifs
  · exact zero_le
  · exact zero_le
  · refine succExtra_le _ _ (fun ω hn => ?_) ω
    obtain ⟨p, hp, -, hb⟩ := resetT_accepts _ hn
    rw [emitCost_of_accept _ _ hp hb]
    exact hR p.1 (mem_pairsOf (List.mem_of_getElem? hp)) p.2 _

/-- No output is written on a stream where no sample is produced. -/
theorem postEmit_of_none {ω : ℕ → Bool} (h : (acceptMergedExec f inf cost Xs).sample ω = none) :
    postEmit inf Xs sel ω = 0 := by
  classical
  unfold postEmit
  unfold acceptMergedExec at h
  split_ifs at h ⊢ with h₁ h₂
  · rfl
  · rfl
  · simp only [Execution.ofTrial, Signed.mapTrial_output, Option.map_eq_none_iff] at h
    unfold succExtra
    refine dite_eq_right fun hj => ?_
    unfold Trial.output at h
    rw [dite_eq_left hj] at h
    exact absurd h (Nat.find_spec hj)

theorem hasStopSampler_outMergedExec : Many.HasStopSampler (outMergedExec f inf cost Xs sel) := by
  unfold outMergedExec
  split_ifs
  · exact Many.hasStopSampler_of_null (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · exact Many.hasStopSampler_of_null (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · exact Many.hasStopSampler_ofTrial _ _ _

end merged

/-! ## 8. Frames of a tuple -/

theorem flatten_ofFn_frame : ∀ {k : ℕ} (b : Fin k → ℤ),
    (List.ofFn fun i => frame (ordBits (b i))).flatten = ordTuple b
  | 0, _ => rfl
  | k + 1, b => by
    rw [List.ofFn_succ, List.flatten_cons, ordTuple, flatten_ofFn_frame]

theorem outBits_ofFn {w k : ℕ} (g : Fin k → Spec w) (cs : List (Cell w)) :
    outBits (List.ofFn g) cs = ordTuple fun i => val (g i) cs := by
  rw [outBits, List.flatMap_def, List.map_ofFn, ← flatten_ofFn_frame]
  rfl

/-! ## 9. Theorem `main` with the sample written in ordinary binary -/

section OutMain

open FairIntegration Bounded Main Many ResetMany

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)

/-- The output tracks of a box, in order, each written as a signed number. -/
def mainSel (X : FairBox m) : List (Spec X.w) :=
  List.ofFn fun i => ⟨X.Λ.idx (.out i), X.Λ.idx (.out i), false⟩

/-- The frames written for `mainSel` are the ordinary encoding of the nonnegative values of the
output tracks. -/
theorem outBits_mainSel (X : FairBox m) (cs : List (Cell X.w)) :
    outBits (mainSel X) cs = ordTuple fun i => ((num (X.Λ.idx (.out i)) cs).toNat : ℤ) := by
  rw [mainSel, outBits_ofFn]
  simp [val]

/-- **An accepted attempt writes its sample.** For the box families of `main`, the run of
`outT_runs` appends `ordTuple x` to `O`, where `x` is the result of the attempt. -/
theorem outT_runs_main (ps : List (Pair m)) {ω : ℕ → Bool} {p : Pair m}
    (hp : ps[hdr (rowsOf ps) ω]? = some p) (ht : padOne (rowsOf ps) p.row ω = none)
    (hb : (p.1.prog p.2).bit p.1.cs (bstream ps p ω) = true) (hX : FairBox.Clean p.1)
    (E o : List Bool) (bit : Bool) (r : Ctl) :
    ∃ x : Fin m → ℕ, (outT ps mainSel).result ω = some x ∧
      ∃ r' : Ctl, Exec (chain p.1 p.2 (mainSel p.1))
        (mk {r with bit := bit} ⟨rest p.1.cs E, []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨o, []⟩)
        (bstream ps p ω)
        (mk {r' with bit := false} ⟨rest p.1.cs E, []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩
          ⟨(ordTuple fun i => (x i : ℤ)).reverse ++ o, []⟩)
        ((p.1.prog p.2).used p.1.cs (bstream ps p ω) + (0 + 0))
        ((FairBox.rewind p.1 p.2).time p.1.cs (bstream ps p ω) +
          (emitCost ps mainSel ω + postCost ps ω)) := by
  obtain ⟨h₁, h₂⟩ := outT_runs ps mainSel hp ht hb hX E o bit r
  rw [outBits_mainSel] at h₂
  exact ⟨_, h₁, h₂⟩

/-- **The fair-bit algorithm for a fixed integer matrix, writing each sample.** As
`ResetMany.acceptMainExec`; on the accepted attempt the sample is written in ordinary binary on the
output tape before the restoration. -/
noncomputable def outMainExec (b : Fin k → ℤ) : Execution (Fin m → ℕ) :=
  if Cone.fiberTrivial A then
    outMergedExec id false (stdTime A b) (stdFairBoxes A b) mainSel
  else
    coneExec A b

/-- The measured output of one sample. -/
noncomputable def mainEmit (b : Fin k → ℤ) (ω : ℕ → Bool) : ℝ≥0∞ :=
  if Cone.fiberTrivial A then postEmit false (stdFairBoxes A b) mainSel ω else 0

/-- The constant of the output: `m · 6 · restoreBranchConst A`. -/
noncomputable def emitConst : ℕ := m * (6 * restoreBranchConst A)

variable {A}

/-- Same decision, decision cost, output and bits read as `acceptMainExec`. -/
theorem outMainExec_eq (b : Fin k → ℤ) :
    (outMainExec A b).decision = (acceptMainExec A b).decision ∧
      (outMainExec A b).decideCost = (acceptMainExec A b).decideCost ∧
      (outMainExec A b).sample = (acceptMainExec A b).sample ∧
      (outMainExec A b).bitsRead = (acceptMainExec A b).bitsRead := by
  cases hc : Cone.fiberTrivial A
  · simp [outMainExec, acceptMainExec, hc]
  · simp only [outMainExec, acceptMainExec, hc, ↓reduceIte]
    exact outMergedExec_eq _ _ _ _ _

theorem outMainExec_eq_fair (b : Fin k → ℤ) :
    (outMainExec A b).decision = (fairMainExec A b).decision ∧
      (outMainExec A b).decideCost = (fairMainExec A b).decideCost ∧
      (outMainExec A b).sample = (fairMainExec A b).sample ∧
      (outMainExec A b).bitsRead = (fairMainExec A b).bitsRead := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := outMainExec_eq (A := A) b
  obtain ⟨r₁, r₂, r₃, r₄⟩ := acceptMainExec_eq_fair (A := A) b
  exact ⟨a₁.trans r₁, a₂.trans r₂, a₃.trans r₃, a₄.trans r₄⟩

/-- **Measured sampling cost of one sample**: that of `acceptMainExec` plus the output. -/
theorem outMainExec_sampleCost (b : Fin k → ℤ) (ω : ℕ → Bool) :
    (outMainExec A b).sampleCost ω = (acceptMainExec A b).sampleCost ω + mainEmit A b ω := by
  cases hc : Cone.fiberTrivial A
  · simp [outMainExec, acceptMainExec, mainEmit, hc]
  · simp only [outMainExec, acceptMainExec, mainEmit, hc, ↓reduceIte]
    exact outMergedExec_sampleCost _ _ _ _ _ ω

/-- **Reservation for one sample**: the output takes at most `emitConst A · L` local steps. -/
theorem mainEmit_le (b : Fin k → ℤ) (ω : ℕ → Bool) :
    mainEmit A b ω ≤ ((emitConst A * inputLen b : ℕ) : ℝ≥0∞) := by
  unfold mainEmit
  split_ifs
  · refine postEmit_le _ _ _ (fun X hX κ v => ?_) ω
    have h₁ := allTicks_prog_le X κ v (mainSel X)
    have h₂ := stdFairBoxes_restore_le A b hX
    rw [mainSel, List.length_ofFn] at h₁
    have h₃ : restoreConst (w := X.w) (extCells X.F) * X.cs.length ≤
        restoreBranchConst A * inputLen b := by omega
    calc _ ≤ m * (6 * (restoreBranchConst A * inputLen b)) := h₁.trans (by gcongr)
      _ = emitConst A * inputLen b := by rw [emitConst]; ring
  · exact zero_le

/-- No output when the fiber is not classified finite. -/
theorem mainEmit_of_ne_finite {b : Fin k → ℤ} (h : (outMainExec A b).decision ≠ .finite)
    (ω : ℕ → Bool) : mainEmit A b ω = 0 := by
  rw [(outMainExec_eq b).1, (acceptMainExec_eq b).1] at h
  unfold mainEmit
  split_ifs with hc
  · rw [resetMainExec_of_trivial hc] at h
    refine postEmit_of_none id false (stdTime A b) _ _ ?_
    rw [(acceptMergedExec_eq _ _ _ _).2.2.1]
    exact (resetMergedExec_random_of_ne_finite _ _ _ _ h ω).1
  · rfl

theorem hasStopSampler_outMainExec (b : Fin k → ℤ) : HasStopSampler (outMainExec A b) := by
  unfold outMainExec
  split_ifs
  · exact hasStopSampler_outMergedExec _ _ _ _ _
  · exact hasStopSampler_of_null (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

variable (A) in
/-- **Theorem (fixed integer matrix, sample written).** `FiberStatement` and `FairBitSpec` for
`outMainExec A`: the expected sampling time counts every restoration and the output. -/
theorem outMain_spec :
    FiberStatement A (outMainExec A) ∧ FairBitSpec (fiber A) (outMainExec A) := by
  obtain ⟨h₁, h₂⟩ := acceptMain_spec A
  refine ⟨samplerSpec_of_le h₁ (fun b => (outMainExec_eq b).1)
    (fun b => (outMainExec_eq b).2.1) (fun b => (outMainExec_eq b).2.2.1)
    (emitConst A) (fun b ω => ?_),
    fairBitSpec_of_eq h₂ fun b => (outMainExec_eq b).2.2.2⟩
  rw [outMainExec_sampleCost]
  exact add_le_add le_rfl (mainEmit_le b ω)

variable (A) in
/-- The measured outputs over `n` samples drawn from one stream. -/
noncomputable def manyEmit (b : Fin k → ℤ) (n : ℕ) : (ℕ → Bool) → ℝ≥0∞ :=
  (samplerOf (acceptMainExec A b)).manySum (mainEmit A b) n

/-- **Measured cost of `n` samples**: that of `n` samples of `acceptMainExec` plus the outputs. -/
theorem manyOut_sampleCost (b : Fin k → ℤ) (n : ℕ) (ω : ℕ → Bool) :
    (manyRun (outMainExec A b) n).sampleCost ω =
      (manyRun (acceptMainExec A b) n).sampleCost ω + manyEmit A b n ω :=
  manyRun_sampleCost_eq (hasStopSampler_acceptMainExec b) (hasStopSampler_outMainExec b)
    (outMainExec_eq b).2.2.1 (outMainExec_eq b).2.2.2 (outMainExec_sampleCost b) n ω

/-- **Reservation for `n` samples**: at most `n · emitConst A · L` local steps of output. -/
theorem manyEmit_le (b : Fin k → ℤ) (n : ℕ) (ω : ℕ → Bool) :
    manyEmit A b n ω ≤ n * ((emitConst A * inputLen b : ℕ) : ℝ≥0∞) :=
  StopSamplerLemmas.manySum_le _ (mainEmit_le b) n ω

theorem manyEmit_of_ne_finite {b : Fin k → ℤ} (h : (outMainExec A b).decision ≠ .finite)
    (n : ℕ) (ω : ℕ → Bool) : manyEmit A b n ω = 0 := by
  have := StopSamplerLemmas.manySum_le (samplerOf (acceptMainExec A b)) (R := 0)
    (fun ω => (mainEmit_of_ne_finite h ω).le) n ω
  rw [mul_zero] at this
  exact le_antisymm this zero_le

variable (A) in
/-- **Corollary (independent outputs written in ordinary binary) for a fixed integer matrix.** As
`ResetMany.many_accept_main` for `outMainExec A`: the sampling cost is that of `acceptMainExec`
plus the measured outputs, which are within the reservation `n · emitConst A · L`. -/
theorem many_out_main :
    ∃ (C : ℕ) (D : ℝ), ∀ b : Fin k → ℤ,
      (∀ n ω, (manyRun (outMainExec A b) n).sampleCost ω =
        (manyRun (acceptMainExec A b) n).sampleCost ω + manyEmit A b n ω) ∧
      (∀ n ω, manyEmit A b n ω ≤ n * ((emitConst A * inputLen b : ℕ) : ℝ≥0∞)) ∧
      ((fiber A b).Finite → (fiber A b).Nonempty → ∀ n : ℕ,
        ClassifiesAs (fiber A b) (manyRun (outMainExec A b) n).decision ∧
        UniformOutput fairBits (manyRun (outMainExec A b) n).sample
          (Set.univ.pi fun _ => fiber A b) ∧
        fairBits {ω | (manyRun (outMainExec A b) n).sample ω = none} = 0 ∧
        ∫⁻ ω, totalTime (manyRun (outMainExec A b) n) ω ∂fairBits ≤
          ((C * ((n + 1) * inputLen b) : ℕ) : ℝ≥0∞) ∧
        ∫⁻ ω, (manyRun (outMainExec A b) n).bitsRead ω ∂fairBits ≤
          ENNReal.ofReal (n * Real.logb 2 (fiber A b).ncard + n * D)) := by
  obtain ⟨C, D, h⟩ := many_statement (hasStopSampler_outMainExec (A := A)) (outMain_spec A).1
    (outMain_spec A).2
  exact ⟨C, D, fun b => ⟨manyOut_sampleCost b, manyEmit_le b, h b⟩⟩

end OutMain

/-! ## 10. Fixed linear constraints -/

section OutSigned

open FairIntegration Bounded Signed Many ResetMany

variable {k l m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)

/-- `x⁺ i - x⁻ i` for each coordinate `i`, as in `Signed.conv`. -/
def signedSel (X : FairBox (m + m + m + l)) : List (Spec X.w) :=
  List.ofFn fun i => ⟨X.Λ.idx (.out (pIdx i)), X.Λ.idx (.out (nIdx i)), true⟩

theorem outBits_signedSel (X : FairBox (m + m + m + l)) (cs : List (Cell X.w)) :
    outBits (signedSel X) cs = ordTuple (conv fun j => (num (X.Λ.idx (.out j)) cs).toNat) := by
  rw [signedSel, outBits_ofFn]
  rfl

/-- As `ResetMany.acceptSignedExec`, writing each sample `conv z`. -/
noncomputable def outSignedExec (p : (Fin k → ℤ) × (Fin l → ℤ)) : Execution (Fin m → ℤ) :=
  outMergedExec conv ((ingredients A H).anyInfinite p.1 p.2)
    ((ingredients A H).decideTime p.1 p.2) (signedFairBoxes A H p.1 p.2) signedSel

noncomputable def signedEmit (p : (Fin k → ℤ) × (Fin l → ℤ)) : (ℕ → Bool) → ℝ≥0∞ :=
  postEmit ((ingredients A H).anyInfinite p.1 p.2) (signedFairBoxes A H p.1 p.2) signedSel

noncomputable def signedEmitConst : ℕ := m * (6 * ResetSigned.signedRestoreConst A H)

variable {A H}

theorem outSignedExec_eq (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    (outSignedExec A H p).decision = (acceptSignedExec A H p).decision ∧
      (outSignedExec A H p).decideCost = (acceptSignedExec A H p).decideCost ∧
      (outSignedExec A H p).sample = (acceptSignedExec A H p).sample ∧
      (outSignedExec A H p).bitsRead = (acceptSignedExec A H p).bitsRead :=
  outMergedExec_eq _ _ _ _ _

theorem outSignedExec_sampleCost (p : (Fin k → ℤ) × (Fin l → ℤ)) (ω : ℕ → Bool) :
    (outSignedExec A H p).sampleCost ω =
      (acceptSignedExec A H p).sampleCost ω + signedEmit A H p ω :=
  outMergedExec_sampleCost _ _ _ _ _ ω

theorem signedEmit_le (p : (Fin k → ℤ) × (Fin l → ℤ)) (ω : ℕ → Bool) :
    signedEmit A H p ω ≤ ((signedEmitConst A H * inputLen (Fin.append p.1 p.2) : ℕ) : ℝ≥0∞) := by
  refine postEmit_le _ _ _ (fun X hX κ v => ?_) ω
  have h₁ := allTicks_prog_le X κ v (signedSel X)
  have h₂ := ResetSigned.signedFairBoxes_restore_le p.1 p.2 hX
  rw [signedSel, List.length_ofFn] at h₁
  have h₃ : restoreConst (w := X.w) (extCells X.F) * X.cs.length ≤
      ResetSigned.signedRestoreConst A H * inputLen (Fin.append p.1 p.2) := by omega
  calc _ ≤ m * (6 * (ResetSigned.signedRestoreConst A H * inputLen (Fin.append p.1 p.2))) :=
        h₁.trans (by gcongr)
    _ = signedEmitConst A H * inputLen (Fin.append p.1 p.2) := by rw [signedEmitConst]; ring

theorem hasStopSampler_outSignedExec (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    HasStopSampler (outSignedExec A H p) :=
  hasStopSampler_outMergedExec _ _ _ _ _

variable (A H) in
/-- `IneqStatement` and `FairBitSpec` for `outSignedExec A H`, every restoration and the output
charged. -/
theorem outSigned_spec :
    IneqStatement A H (outSignedExec A H) ∧
      FairBitSpec (fun p => ineqSet A H p.1 p.2) (outSignedExec A H) := by
  obtain ⟨h₁, h₂⟩ := acceptSigned_spec A H
  refine ⟨samplerSpec_of_le h₁ (fun p => (outSignedExec_eq p).1)
    (fun p => (outSignedExec_eq p).2.1) (fun p => (outSignedExec_eq p).2.2.1)
    (signedEmitConst A H) (fun p ω => ?_),
    fairBitSpec_of_eq h₂ fun p => (outSignedExec_eq p).2.2.2⟩
  rw [outSignedExec_sampleCost]
  exact add_le_add le_rfl (signedEmit_le p ω)

variable (A H) in
/-- **Corollary for fixed linear constraints, samples written.** As `many_out_main`, with
`L = inputLen (Fin.append b h)`. -/
theorem many_out_ineq :
    ∃ (C : ℕ) (D : ℝ), ∀ p : (Fin k → ℤ) × (Fin l → ℤ),
      (∀ n ω, (manyRun (outSignedExec A H p) n).sampleCost ω =
        (manyRun (acceptSignedExec A H p) n).sampleCost ω +
          (samplerOf (acceptSignedExec A H p)).manySum (signedEmit A H p) n ω) ∧
      (∀ n ω, (samplerOf (acceptSignedExec A H p)).manySum (signedEmit A H p) n ω ≤
        n * ((signedEmitConst A H * inputLen (Fin.append p.1 p.2) : ℕ) : ℝ≥0∞)) ∧
      ((ineqSet A H p.1 p.2).Finite → (ineqSet A H p.1 p.2).Nonempty → ∀ n : ℕ,
        ClassifiesAs (ineqSet A H p.1 p.2) (manyRun (outSignedExec A H p) n).decision ∧
        UniformOutput fairBits (manyRun (outSignedExec A H p) n).sample
          (Set.univ.pi fun _ => ineqSet A H p.1 p.2) ∧
        fairBits {ω | (manyRun (outSignedExec A H p) n).sample ω = none} = 0 ∧
        ∫⁻ ω, totalTime (manyRun (outSignedExec A H p) n) ω ∂fairBits ≤
          ((C * ((n + 1) * inputLen (Fin.append p.1 p.2)) : ℕ) : ℝ≥0∞) ∧
        ∫⁻ ω, (manyRun (outSignedExec A H p) n).bitsRead ω ∂fairBits ≤
          ENNReal.ofReal (n * Real.logb 2 (ineqSet A H p.1 p.2).ncard + n * D)) := by
  obtain ⟨C, D, h⟩ := many_statement (hasStopSampler_outSignedExec (A := A) (H := H))
    (outSigned_spec A H).1 (outSigned_spec A H).2
  refine ⟨C, D, fun p => ⟨fun n ω => ?_, fun n ω => ?_, h p⟩⟩
  · exact manyRun_sampleCost_eq (hasStopSampler_acceptSignedExec p)
      (hasStopSampler_outSignedExec p) (outSignedExec_eq p).2.2.1
      (outSignedExec_eq p).2.2.2 (outSignedExec_sampleCost p) n ω
  · exact StopSamplerLemmas.manySum_le _ (signedEmit_le p) n ω

end OutSigned

/-! ## 11. Fixed Presburger formulas -/

section OutPres

open FairIntegration Elimination Presburger Signed Many ResetMany

variable (n p : ℕ) {q : QF}

/-- The coordinates `x` of `conv z`, as in `Presburger.presOut`. -/
def presSel (q : QF) (X : FairBox (nz n p q)) : List (Spec X.w) :=
  List.ofFn fun i : Fin n =>
    let j : Fin (nv n p q) := Fin.castAdd (ndvd q) (Fin.castAdd (ndvd q) (Fin.castAdd p i))
    ⟨X.Λ.idx (.out (pIdx (l := nrow q) j)), X.Λ.idx (.out (nIdx (l := nrow q) j)), true⟩

theorem outBits_presSel (X : FairBox (nz n p q)) (cs : List (Cell X.w)) :
    outBits (presSel n p q X) cs =
      ordTuple (presOut n p q fun j => (num (X.Λ.idx (.out j)) cs).toNat) := by
  rw [presSel, outBits_ofFn]
  rfl

/-- As `ResetMany.acceptQfExec`, writing each sample. -/
noncomputable def outQfExec (q : QF) (t : Fin p → ℤ) : Execution (Fin n → ℤ) :=
  outMergedExec (presOut n p q) (presInf n p q t) (presTime n p q t) (presFairBoxes n p q t)
    (presSel n p q)

/-- Eliminate the quantifiers (fixed syntax), then `outQfExec`. -/
noncomputable def outPresExec (φ : Formula) : (Fin p → ℤ) → Execution (Fin n → ℤ) :=
  outQfExec n p φ.qe

noncomputable def qfEmit (q : QF) (t : Fin p → ℤ) : (ℕ → Bool) → ℝ≥0∞ :=
  postEmit (presInf n p q t) (presFairBoxes n p q t) (presSel n p q)

noncomputable def presEmitConst (q : QF) : ℕ := n * (6 * ResetPres.presRestoreConst n p q)

variable {n p}

theorem outQfExec_eq (t : Fin p → ℤ) :
    (outQfExec n p q t).decision = (acceptQfExec n p q t).decision ∧
      (outQfExec n p q t).decideCost = (acceptQfExec n p q t).decideCost ∧
      (outQfExec n p q t).sample = (acceptQfExec n p q t).sample ∧
      (outQfExec n p q t).bitsRead = (acceptQfExec n p q t).bitsRead :=
  outMergedExec_eq _ _ _ _ _

theorem outQfExec_sampleCost (t : Fin p → ℤ) (ω : ℕ → Bool) :
    (outQfExec n p q t).sampleCost ω = (acceptQfExec n p q t).sampleCost ω + qfEmit n p q t ω :=
  outMergedExec_sampleCost _ _ _ _ _ ω

theorem qfEmit_le (t : Fin p → ℤ) (ω : ℕ → Bool) :
    qfEmit n p q t ω ≤ ((presEmitConst n p q * inputLen t : ℕ) : ℝ≥0∞) := by
  refine postEmit_le _ _ _ (fun X hX κ v => ?_) ω
  have h₁ := allTicks_prog_le X κ v (presSel n p q X)
  have h₂ := ResetPres.presFairBoxes_restore_le t hX
  rw [presSel, List.length_ofFn] at h₁
  have h₃ : restoreConst (w := X.w) (extCells X.F) * X.cs.length ≤
      ResetPres.presRestoreConst n p q * inputLen t := by omega
  calc _ ≤ n * (6 * (ResetPres.presRestoreConst n p q * inputLen t)) := h₁.trans (by gcongr)
    _ = presEmitConst n p q * inputLen t := by rw [presEmitConst]; ring

theorem hasStopSampler_outQfExec (t : Fin p → ℤ) : HasStopSampler (outQfExec n p q t) :=
  hasStopSampler_outMergedExec _ _ _ _ _

/-- `SamplerSpec` and `FairBitSpec` for `outPresExec n p φ`, every restoration and the output
charged. -/
theorem outPres_spec (φ : Formula) :
    SamplerSpec (solSet n φ) inputLen (outPresExec n p φ) ∧
      FairBitSpec (solSet n φ) (outPresExec n p φ) := by
  obtain ⟨h₁, h₂⟩ := acceptPres_spec (n := n) (p := p) φ
  refine ⟨samplerSpec_of_le h₁ (fun t => (outQfExec_eq t).1)
    (fun t => (outQfExec_eq t).2.1) (fun t => (outQfExec_eq t).2.2.1)
    (presEmitConst n p φ.qe) (fun t ω => ?_),
    fairBitSpec_of_eq h₂ fun t => (outQfExec_eq t).2.2.2⟩
  change (outQfExec n p φ.qe t).sampleCost ω ≤ _
  rw [outQfExec_sampleCost]
  exact add_le_add le_rfl (qfEmit_le t ω)

/-- **Corollary for a fixed Presburger formula, samples written.** As `many_out_main`, with
`L = inputLen t`. -/
theorem many_out_pres (φ : Formula) :
    ∃ (C : ℕ) (D : ℝ), ∀ t : Fin p → ℤ,
      (∀ k ω, (manyRun (outPresExec n p φ t) k).sampleCost ω =
        (manyRun (acceptPresExec n p φ t) k).sampleCost ω +
          (samplerOf (acceptPresExec n p φ t)).manySum (qfEmit n p φ.qe t) k ω) ∧
      (∀ k ω, (samplerOf (acceptPresExec n p φ t)).manySum (qfEmit n p φ.qe t) k ω ≤
        k * ((presEmitConst n p φ.qe * inputLen t : ℕ) : ℝ≥0∞)) ∧
      ((solSet n φ t).Finite → (solSet n φ t).Nonempty → ∀ k : ℕ,
        ClassifiesAs (solSet n φ t) (manyRun (outPresExec n p φ t) k).decision ∧
        UniformOutput fairBits (manyRun (outPresExec n p φ t) k).sample
          (Set.univ.pi fun _ => solSet n φ t) ∧
        fairBits {ω | (manyRun (outPresExec n p φ t) k).sample ω = none} = 0 ∧
        ∫⁻ ω, Bounded.totalTime (manyRun (outPresExec n p φ t) k) ω ∂fairBits ≤
          ((C * ((k + 1) * inputLen t) : ℕ) : ℝ≥0∞) ∧
        ∫⁻ ω, (manyRun (outPresExec n p φ t) k).bitsRead ω ∂fairBits ≤
          ENNReal.ofReal (k * Real.logb 2 (solSet n φ t).ncard + k * D)) := by
  obtain ⟨C, D, h⟩ := many_statement (hasStopSampler_outQfExec (n := n) (p := p) (q := φ.qe))
    (outPres_spec φ).1 (outPres_spec φ).2
  refine ⟨C, D, fun t => ⟨fun k ω => ?_, fun k ω => ?_, h t⟩⟩
  · exact manyRun_sampleCost_eq (hasStopSampler_acceptQfExec t)
      (hasStopSampler_outQfExec t) (outQfExec_eq t).2.2.1
      (outQfExec_eq t).2.2.2 (outQfExec_sampleCost t) k ω
  · exact StopSamplerLemmas.manySum_le _ (qfEmit_le t) k ω

end OutPres

/-! ## Boundary examples -/

section Examples

open FairIntegration Many ResetMany

/-- Three cells of width `2`: the mark on track `0`, the value `3 = 011₂` on track `1`. -/
abbrev cs3 : List (Cell 2) := [![true, true], ![false, true], ![false, false]]

theorem marked_cs3 : Marked cs3 := ⟨_, _, rfl, rfl, by decide⟩

example : val (⟨1, 1, false⟩ : Spec 2) cs3 = 3 := by decide

/-- The frame of `3`: `1 0` (sign), `1 1`, `1 1` (magnitude `11₂`), `0 0`. -/
example : outBits [(⟨1, 1, false⟩ : Spec 2)] cs3 =
    [true, false, true, true, true, true, false, false] := by
  have hv : val (⟨1, 1, false⟩ : Spec 2) cs3 = 3 := by decide
  have hm : magBits 3 = [true, true] := (eq_magBits (l := [true, true]) (by simp)).symm
  simp only [outBits, List.flatMap_cons, List.flatMap_nil, List.append_nil, hv, ordBits]
  rw [show (3 : ℤ).natAbs = 3 from rfl, hm]
  rfl

/-- The program on this tape: the frame is appended, the tape and the work tapes come back. -/
example (E o : List Bool) (q : Ctl) :
    ∃ q' : Ctl, q'.bit = q.bit ∧
    Pure (emit (⟨1, 1, false⟩ : Spec 2)) (mk q ⟨rest cs3 E, []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨o, []⟩)
      (mk q' ⟨rest cs3 E, []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩
        ⟨(frame (ordBits (val (⟨1, 1, false⟩ : Spec 2) cs3))).reverse ++ o, []⟩)
      (emitTicks 2 3 (val (⟨1, 1, false⟩ : Spec 2) cs3).natAbs.size) :=
  emit_exec _ marked_cs3 E q ⟨[], []⟩ o

/-- A negative track value is read as `0`: track `1` holds `11₂ = -1` on two cells. -/
example : val (⟨1, 1, false⟩ : Spec 2) [![true, true], ![false, true]] = 0 := by decide

/-- A negative difference: `x = 1` on track `1`, `y = 2` on track `2`, written as `-1`. -/
example : val (⟨1, 2, true⟩ : Spec 3)
    [![true, true, false], ![false, false, true], ![false, false, false]] = -1 := by decide

/-- One cell (the marked one only): every value is `0`, written `1 0 0 0`. -/
example : val (⟨1, 1, false⟩ : Spec 2) [![true, true]] = 0 := by decide

/-- Nothing to write. -/
example {w : ℕ} (cs : List (Cell w)) : outBits ([] : List (Spec w)) cs = [] ∧
    allTicks ([] : List (Spec w)) cs = 0 := ⟨rfl, rfl⟩

/-- A rejecting attempt is not charged for the output. -/
theorem outT_cost_of_reject {m : ℕ} (ps : List (Pair m)) (sel : (X : FairBox m) → List (Spec X.w))
    {ω : ℕ → Bool} (h : (outT ps sel).result ω = none) :
    (outT ps sel).cost ω = (acceptT ps).cost ω := by
  change (acceptT ps).cost ω + (if (acceptT ps).result ω = none then 0 else _) = _
  have h' : (acceptT ps).result ω = none := h
  rw [ite_eq_left h', Nat.add_zero]

/-- Over the restarts, the output is charged once, on the successful attempt. -/
example {m : ℕ} (ps : List (Pair m)) (sel : (X : FairBox m) → List (Spec X.w)) (ω : ℕ → Bool) :
    (outT ps sel).totalCost ω =
      (acceptT ps).totalCost ω + succExtra (acceptT ps) (emitCost ps sel) ω :=
  withSucc_totalCost _ _ _ ω

/-- No prepared box: `empty`, no sampling cost and nothing written. -/
example (ω : ℕ → Bool) :
    (outMergedExec (id : (Fin 1 → ℕ) → Fin 1 → ℕ) false 0 [] mainSel).decision = .empty ∧
      (outMergedExec (id : (Fin 1 → ℕ) → Fin 1 → ℕ) false 0 [] mainSel).sampleCost ω = 0 ∧
      postEmit false ([] : List (FairBox 1)) mainSel ω = 0 :=
  ⟨rfl, rfl, rfl⟩

section counts

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) (ω : ℕ → Bool)

/-- `n = 0`: the empty tuple, nothing written. -/
example : (manyRun (outMainExec A b) 0).sample ω = some Fin.elim0 ∧
    (manyRun (outMainExec A b) 0).sampleCost ω = 0 ∧ manyEmit A b 0 ω = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- `n = 1`: one output, within `emitConst A · L`. -/
example : manyEmit A b 1 ω = mainEmit A b ω ∧
    manyEmit A b 1 ω ≤ ((emitConst A * inputLen b : ℕ) : ℝ≥0∞) := by
  have h1 : manyEmit A b 1 ω = mainEmit A b ω := by
    simp [manyEmit, StopSampler.manySum]
  exact ⟨h1, h1 ▸ mainEmit_le b ω⟩

end counts

/-- Trivial cone, finite nonempty fiber (`x₁ + x₂ = 2`): `finite`. -/
example : (outMainExec !![(1 : ℤ), 1] ![2]).decision = .finite := by
  rw [(outMainExec_eq_fair ![2]).1, fairMainExec_decision_eq]
  have hc : Cone.fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
  exact (Main.mainExec_classify (A := !![(1 : ℤ), 1]) ![2]).unique (c' := .finite)
    ⟨Cone.fiber_finite hc, ⟨![1, 1], by rw [mem_fiber]; decide⟩⟩

/-- Nontrivial cone, empty fiber (`2 x₁ - 2 x₂ = 1`): `empty`, nothing written for any `n`. -/
example (n : ℕ) (ω : ℕ → Bool) :
    (outMainExec !![(2 : ℤ), -2] ![1]).decision = .empty ∧
      manyEmit !![(2 : ℤ), -2] ![1] n ω = 0 := by
  have hd : (outMainExec !![(2 : ℤ), -2] ![1]).decision = .empty := by
    rw [(outMainExec_eq ![1]).1, (acceptMainExec_eq ![1]).1]
    exact (resetMainExec_classify (A := !![(2 : ℤ), -2]) ![1]).unique (c' := .empty)
      Main.fiber_two_neg_two_one
  exact ⟨hd, manyEmit_of_ne_finite (by rw [hd]; decide) n ω⟩

end Examples

end LinearFiber.BinaryOutput
