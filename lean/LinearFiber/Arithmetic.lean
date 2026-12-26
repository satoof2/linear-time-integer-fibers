module

public import LinearFiber.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Fixed-coefficient arithmetic on bit tapes

Programs of the bit machine of `LinearFiber.Cost` for the operations of a fixed rational affine
computation: signed addition and subtraction, multiplication by fixed integers, comparisons and
zero tests, division with nonnegative remainder by a fixed positive integer, and floors and
ceilings with a fixed denominator. Every operation is proved correct, keeps the length of the
tape, and runs in at most `C * n` bit steps on a tape of `n` cells, where `C` depends only on the
number of tracks and the fixed coefficients.

## Tape layout

The bit machine has a single tape, so two numbers written one after the other cannot even be
compared in linear time (a crossing-sequence argument). Numbers are therefore stored on parallel
tracks: a tape is a list of cells, each a `Cell w = Fin w → Bool`, and track `j` of the tape is
the little-endian two's complement numeral `track j cs` with value `num j cs`. Track `0` marks
the first cell (`Marked`). A tape of `n` cells holds `w * n` bits. At rest the head is after the
last cell: the left stack is `rest cs E`, the bit string of the cells reversed (`rest_eq`) above
any fixed contents `E`, and the right stack is empty. `runs_toRest` brings an encoded input there
in one scan. `layout n v` writes integers on tracks; `num_layout` reads them back.

## Programs

* `Machine` is a machine with finite control over cells. `Machine.body` keeps the control state
  as bits just left of the head, so a single `scan` loop runs the machine; `Machine.reach_scan`
  charges `cost + 1` bit steps per machine step and one final test.
* A `Transducer` rewrites each cell in a finite state. `Transducer.rightStage` rewinds to the
  marked cell and rewrites left to right; `Transducer.leftStage` rewrites right to left and
  returns. Both take `stageTime w k n` bit steps on `n` cells (`k` state bits), at most
  `(18 * k + 11 * w + 6) * n` (`stageTime_le`).
* A `Stage` is a program with its effect on marked tapes at rest, the bit left in the register and
  its exact time; `Stage.seq` composes them and `Stage.runs` states the run in the semantics of
  `Runs`.

## Operations

* `affineStage coef d t`: track `t` receives `d + ∑ j, coef j * num j cs`, exactly modulo `2 ^ n`
  (`affineStage_modEq`) and exactly when the value fits in `n` bits (`affineStage_num`).
* `divideStage a src t`: track `t` receives `num src cs / a` (floor division) and the register
  tells whether `a` divides `num src cs` (`divideStage_num`). The quotient always fits.
* `floorStage`, `ceilStage`: `⌊(d + ∑ coef j * num j) / a⌋` and `⌈…⌉` as rationals.
  `modStage`: quotient and nonnegative remainder on two tracks.
* `signStage`, `zeroStage`, `negStage`, `eqZeroStage`, `ltStage`: the register receives the sign
  of a track, whether it is zero, the sign of a fixed affine map, or the comparison of two tracks.
* `extendStage`: one more cell repeating every sign bit, in constant time; it widens the tape
  without changing any number.

Fixed data (coefficients, the divisor, the track indices) enter only the program text and the
constants. Intermediate states are bounded integers kept in a thermometer code. No operation
multiplies two input-dependent numbers.
-/

@[expose] public section
namespace LinearFiber.Arithmetic
open LinearFiber.Cost

/-! ## Binary values -/

/-- Unsigned value of a little-endian bit list. -/
def uval : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * uval l

/-- Two's complement value of a little-endian bit list: the last bit weighs `-2 ^ (n - 1)`. -/
def sval (l : List Bool) : ℤ := uval l - 2 ^ l.length * ((l.getLast?.getD false).toNat : ℤ)

@[simp] theorem uval_nil : uval [] = 0 := rfl
@[simp] theorem uval_cons (b : Bool) (l : List Bool) : uval (b :: l) = b.toNat + 2 * uval l := rfl

theorem exists_append_singleton {α : Type*} {l : List α} (hl : l ≠ []) :
    ∃ l' x, l = l' ++ [x] :=
  ⟨l.dropLast, l.getLast hl, (List.dropLast_append_getLast hl).symm⟩

theorem uval_lt (l : List Bool) : uval l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp [pow_succ] <;> omega

theorem uval_append_singleton (l : List Bool) (b : Bool) :
    uval (l ++ [b]) = uval l + b.toNat * 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, pow_succ]; ring

theorem uval_eq_zero_iff {l : List Bool} : uval l = 0 ↔ ∀ b ∈ l, b = false := by
  induction l with
  | nil => simp
  | cons x l ih => cases x <;> simp [ih]

theorem sval_append_singleton (l : List Bool) (b : Bool) :
    sval (l ++ [b]) = uval l - b.toNat * 2 ^ l.length := by
  simp only [sval, uval_append_singleton, List.getLast?_concat, Option.getD_some,
    List.length_append, List.length_singleton]
  push_cast
  ring

theorem sval_cons {l : List Bool} (hl : l ≠ []) (b : Bool) :
    sval (b :: l) = b.toNat + 2 * sval l := by
  obtain ⟨l, x, rfl⟩ := exists_append_singleton hl
  rw [← List.cons_append, sval_append_singleton, sval_append_singleton]
  simp [pow_succ]
  ring

@[simp] theorem sval_singleton (b : Bool) : sval [b] = -(b.toNat : ℤ) := by
  simpa using sval_append_singleton [] b

/-- Values of `n` bits in two's complement fill `[-2 ^ (n - 1), 2 ^ (n - 1))`. -/
theorem sval_mem_range {l : List Bool} (hl : l ≠ []) :
    -2 ^ (l.length - 1) ≤ sval l ∧ sval l < 2 ^ (l.length - 1) := by
  obtain ⟨l, x, rfl⟩ := exists_append_singleton hl
  rw [sval_append_singleton]
  have h := uval_lt l
  have h' : ((uval l : ℕ) : ℤ) < 2 ^ l.length := by exact_mod_cast h
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  have h0 : (0 : ℤ) ≤ uval l := Int.natCast_nonneg _
  refine ⟨?_, ?_⟩ <;> cases x <;> simp <;> linarith

theorem sval_modEq (l : List Bool) : sval l ≡ uval l [ZMOD 2 ^ l.length] := by
  simp only [sval, Int.ModEq]
  rw [sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left]

/-- Two integers of the representable range that agree modulo `2 ^ n` are equal. -/
theorem eq_of_modEq_of_range {n : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD 2 ^ (n + 1)])
    (hx : -2 ^ n ≤ x ∧ x < 2 ^ n) (hy : -2 ^ n ≤ y ∧ y < 2 ^ n) : x = y := by
  have hd : (2 : ℤ) ^ (n + 1) ∣ y - x := (Int.ModEq.dvd h)
  have : y - x = 0 := Int.eq_zero_of_abs_lt_dvd hd (by
    rw [abs_lt, pow_succ]; constructor <;> linarith)
  linarith

theorem sval_eq_zero_iff {l : List Bool} : sval l = 0 ↔ ∀ b ∈ l, b = false := by
  rcases eq_or_ne l [] with rfl | hl
  · simp [sval]
  obtain ⟨l, x, rfl⟩ := exists_append_singleton hl
  rw [sval_append_singleton]
  have h := uval_lt l
  have h' : ((uval l : ℕ) : ℤ) < 2 ^ l.length := by exact_mod_cast h
  cases x
  · simp [uval_eq_zero_iff]
  · simp only [Bool.toNat_true, Nat.cast_one, one_mul, List.mem_append, List.mem_singleton]
    constructor
    · intro e; linarith
    · intro e; exact absurd (e true (Or.inr rfl)) (by decide)

theorem sval_append_singleton_neg_iff (l : List Bool) (b : Bool) :
    sval (l ++ [b]) < 0 ↔ b = true := by
  rw [sval_append_singleton]
  have h := uval_lt l
  have h' : ((uval l : ℕ) : ℤ) < 2 ^ l.length := by exact_mod_cast h
  have h0 : (0 : ℤ) ≤ uval l := Int.natCast_nonneg _
  cases b
  · simp only [Bool.toNat_false, Nat.cast_zero, zero_mul, sub_zero, Bool.false_eq_true, iff_false,
      not_lt]
    exact h0
  · simp only [Bool.toNat_true, Nat.cast_one, one_mul, iff_true]
    linarith

/-- Repeating the sign bit keeps the value. -/
theorem sval_sign_extend (l : List Bool) (b : Bool) : sval (l ++ [b] ++ [b]) = sval (l ++ [b]) := by
  rw [sval_append_singleton, sval_append_singleton, uval_append_singleton]
  simp [pow_succ]
  ring

/-! ## Deterministic runs

`Reach p L R P c`: from left stack `L` and right stack `R`, with any register and any stream,
`p` terminates after `c` steps without drawing bits, in a tape satisfying `P`. -/

def Reach (p : Prog) (L R : List Bool) (P : Tape → Prop) (c : ℕ) : Prop :=
  ∀ b ω, ∃ t, P t ∧ Runs p ⟨L, R, b⟩ ω t 0 c

/-- The tape has the given stacks; the register is arbitrary. -/
def At (L R : List Bool) (t : Tape) : Prop := t.left = L ∧ t.right = R

theorem runs_congr {p : Prog} {s t : Tape} {ω : Stream} {n c n' c' : ℕ} (h : Runs p s ω t n c)
    (hn : n = n') (hc : c = c') : Runs p s ω t n' c' := by
  subst hn hc; exact h

theorem Reach.mono {p : Prog} {L R : List Bool} {P Q : Tape → Prop} {c c' : ℕ}
    (h : Reach p L R P c) (hPQ : ∀ t, P t → Q t) (hc : c = c') : Reach p L R Q c' := by
  intro b ω
  obtain ⟨t, ht, r⟩ := h b ω
  exact ⟨t, hPQ t ht, hc ▸ r⟩

theorem Reach.seq {p q : Prog} {L R L' R' : List Bool} {P : Tape → Prop} {c₁ c₂ : ℕ}
    (h₁ : Reach p L R (At L' R') c₁) (h₂ : Reach q L' R' P c₂) :
    Reach (.seq p q) L R P (c₁ + c₂) := by
  intro b ω
  obtain ⟨⟨L₁, R₁, v⟩, ⟨e₁, e₂⟩, r₁⟩ := h₁ b ω
  simp only at e₁ e₂
  subst e₁ e₂
  obtain ⟨t, ht, r₂⟩ := h₂ v (shiftBits 0 ω)
  exact ⟨t, ht, runs_congr (Runs.seq r₁ r₂) rfl rfl⟩

theorem Reach.skip (L R : List Bool) : Reach .skip L R (At L R) 0 :=
  fun b _ => ⟨⟨L, R, b⟩, ⟨rfl, rfl⟩, .skip⟩

theorem Reach.step (op : Op) {L R L' R' : List Bool}
    (h : ∀ b, (op.apply ⟨L, R, b⟩).left = L' ∧ (op.apply ⟨L, R, b⟩).right = R') :
    Reach (.step op) L R (At L' R') 1 :=
  fun b _ => ⟨_, h b, .step⟩

/-! ## Straight-line programs -/

/-- Move right over `n` cells. -/
def moveR : ℕ → Prog
  | 0 => .skip
  | n + 1 => .seq (.step .right) (moveR n)

/-- Move left over `n` cells. -/
def moveL : ℕ → Prog
  | 0 => .skip
  | n + 1 => .seq (.step .left) (moveL n)

/-- Insert `l` in front of the right stack. -/
def pushs : List Bool → Prog
  | [] => .skip
  | x :: l => .seq (pushs l) (.step (.push x))

/-- Insert `l` on top of the left stack, its first element nearest to the head. -/
def pushL : List Bool → Prog
  | [] => .skip
  | x :: l => .seq (pushL l) (.seq (.step (.push x)) (.step .right))

/-- Set the register to `v`. -/
def setBit (v : Bool) : Prog := .seq (.step (.push v)) (.seq (.step .read) (.step .pop))

theorem reach_moveR (l : List Bool) (L R : List Bool) :
    Reach (moveR l.length) L (l ++ R) (At (l.reverse ++ L) R) l.length := by
  induction l generalizing L with
  | nil => exact Reach.skip L R
  | cons x l ih =>
    have := (Reach.step .right (L := L) (R := x :: (l ++ R)) (L' := x :: L) (R' := l ++ R)
      (fun _ => ⟨rfl, rfl⟩)).seq (ih (x :: L))
    exact this.mono (fun t h => by simpa using h) (by simp; omega)

theorem reach_moveL (l : List Bool) (L R : List Bool) :
    Reach (moveL l.length) (l ++ L) R (At L (l.reverse ++ R)) l.length := by
  induction l generalizing R with
  | nil => exact Reach.skip L R
  | cons x l ih =>
    have := (Reach.step .left (L := x :: (l ++ L)) (R := R) (L' := l ++ L) (R' := x :: R)
      (fun _ => ⟨rfl, rfl⟩)).seq (ih (x :: R))
    exact this.mono (fun t h => by simpa using h) (by simp; omega)

theorem reach_pushs (l : List Bool) (L R : List Bool) :
    Reach (pushs l) L R (At L (l ++ R)) l.length := by
  induction l with
  | nil => exact Reach.skip L R
  | cons x l ih =>
    exact (ih.seq (Reach.step (.push x) (fun _ => ⟨rfl, rfl⟩))).mono (fun _ h => h) (by simp)

theorem reach_pushL (l : List Bool) (L R : List Bool) :
    Reach (pushL l) L R (At (l ++ L) R) (2 * l.length) := by
  induction l with
  | nil => exact Reach.skip L R
  | cons x l ih =>
    exact (ih.seq ((Reach.step (.push x) (fun _ => ⟨rfl, rfl⟩)).seq
      (Reach.step .right (R := x :: R) (L' := x :: (l ++ L)) (R' := R)
        (fun _ => ⟨rfl, rfl⟩)))).mono
      (fun _ h => h) (by simp; omega)

theorem reach_setBit (v : Bool) (L R : List Bool) :
    Reach (setBit v) L R (· = ⟨L, R, v⟩) 3 :=
  fun _ _ => ⟨_, rfl, .seq .step (.seq .step .step)⟩

/-! ## Reading bits into the control -/

/-- Read and delete `k` bits from the top of the left stack, then continue with `f` applied to
them, nearest first. -/
def decodeL : ℕ → (List Bool → Prog) → Prog
  | 0, f => f []
  | k + 1, f => .seq (.seq (.step .left) (.seq (.step .read) (.step .pop)))
      (.branch (decodeL k fun l => f (true :: l)) (decodeL k fun l => f (false :: l)))

/-- Read and delete `k` bits from the front of the right stack, then continue with `f` applied to
them, in order. -/
def decodeR : ℕ → (List Bool → Prog) → Prog
  | 0, f => f []
  | k + 1, f => .seq (.seq (.step .read) (.step .pop))
      (.branch (decodeR k fun l => f (true :: l)) (decodeR k fun l => f (false :: l)))

theorem reach_decodeL {f : List Bool → Prog} {L R : List Bool} {P : Tape → Prop} {c : ℕ}
    (l : List Bool) (h : Reach (f l) L R P c) :
    Reach (decodeL l.length f) (l ++ L) R P (4 * l.length + c) := by
  induction l generalizing f with
  | nil => simpa [decodeL] using h
  | cons x l ih =>
    intro b ω
    obtain ⟨t, ht, r⟩ := ih (f := fun l => f (x :: l)) h x (shiftBits 0 ω)
    have rb : Runs (.branch (decodeL l.length fun l => f (true :: l))
        (decodeL l.length fun l => f (false :: l))) ⟨l ++ L, R, x⟩ (shiftBits 0 ω) t 0
        (4 * l.length + c + 1) := by
      apply Runs.branch; cases x <;> exact r
    exact ⟨t, ht, runs_congr (Runs.seq (Runs.seq .step (.seq .step .step)) rb) rfl (by simp; omega)⟩

theorem reach_decodeR {f : List Bool → Prog} {L R : List Bool} {P : Tape → Prop} {c : ℕ}
    (l : List Bool) (h : Reach (f l) L R P c) :
    Reach (decodeR l.length f) L (l ++ R) P (3 * l.length + c) := by
  induction l generalizing f with
  | nil => simpa [decodeR] using h
  | cons x l ih =>
    intro b ω
    obtain ⟨t, ht, r⟩ := ih (f := fun l => f (x :: l)) h x (shiftBits 0 ω)
    have rb : Runs (.branch (decodeR l.length fun l => f (true :: l))
        (decodeR l.length fun l => f (false :: l))) ⟨L, l ++ R, x⟩ (shiftBits 0 ω) t 0
        (3 * l.length + c + 1) := by
      apply Runs.branch; cases x <;> exact r
    exact ⟨t, ht, runs_congr (Runs.seq (Runs.seq .step .step) rb) rfl (by simp; omega)⟩

theorem reach_moveR' {l : List Bool} {n : ℕ} (hl : l.length = n) (L R : List Bool) :
    Reach (moveR n) L (l ++ R) (At (l.reverse ++ L) R) n := hl ▸ reach_moveR l L R

theorem reach_moveL' {l : List Bool} {n : ℕ} (hl : l.length = n) (L R : List Bool) :
    Reach (moveL n) (l ++ L) R (At L (l.reverse ++ R)) n := hl ▸ reach_moveL l L R

theorem reach_decodeL' {f : List Bool → Prog} {L R : List Bool} {P : Tape → Prop} {c k : ℕ}
    {l : List Bool} (hl : l.length = k) (h : Reach (f l) L R P c) :
    Reach (decodeL k f) (l ++ L) R P (4 * k + c) := hl ▸ reach_decodeL l h

theorem reach_decodeR' {f : List Bool → Prog} {L R : List Bool} {P : Tape → Prop} {c k : ℕ}
    {l : List Bool} (hl : l.length = k) (h : Reach (f l) L R P c) :
    Reach (decodeR k f) L (l ++ R) P (3 * k + c) := hl ▸ reach_decodeR l h

theorem Reach.scan_more {body : Prog} {L R L₁ R₁ : List Bool} {P : Tape → Prop} {c d : ℕ}
    (hne : R ≠ []) (hb : Reach body L R (At L₁ R₁) c) (hs : Reach (.scan body) L₁ R₁ P d) :
    Reach (.scan body) L R P (c + d + 1) := by
  intro b ω
  obtain ⟨⟨L₂, R₂, v⟩, ⟨e₁, e₂⟩, r₁⟩ := hb b ω
  simp only at e₁ e₂
  subst e₁ e₂
  obtain ⟨t, ht, r₂⟩ := hs v (shiftBits 0 ω)
  exact ⟨t, ht, runs_congr (Runs.more hne r₁ r₂) rfl rfl⟩

theorem Reach.scan_done (body : Prog) (L : List Bool) : Reach (.scan body) L [] (At L []) 1 :=
  fun b _ => ⟨⟨L, [], b⟩, ⟨rfl, rfl⟩, .done rfl⟩

/-! ## Cells and codes

A tape with `w` tracks is a list of cells. Cell `i` holds bit `i` of every track, so the bits of
a track are read in parallel with the other tracks: this is how one pass handles several
operands on a single tape. -/

/-- A cell of a tape with `w` tracks. -/
abbrev Cell (w : ℕ) := Fin w → Bool

namespace Cell
variable {w : ℕ}

def enc (c : Cell w) : List Bool := List.ofFn c

def dec (w : ℕ) (l : List Bool) : Cell w := fun i => l.getD i false

@[simp] theorem length_enc (c : Cell w) : c.enc.length = w := List.length_ofFn

@[simp] theorem dec_enc (c : Cell w) : dec w c.enc = c := by
  funext i
  simp [enc, dec]

end Cell

/-- The bits of a list of cells, in order. -/
def physR {w : ℕ} (R : List (Cell w)) : List Bool := R.flatMap Cell.enc

/-- The bits of the cells left of the head, nearest cell first, each cell reversed. -/
def physL {w : ℕ} (L : List (Cell w)) : List Bool := L.flatMap fun c => c.enc.reverse

section phys
variable {w : ℕ}
@[simp] theorem physR_nil : physR ([] : List (Cell w)) = [] := rfl
@[simp] theorem physR_cons (c : Cell w) (R : List (Cell w)) :
    physR (c :: R) = c.enc ++ physR R := rfl
@[simp] theorem physL_nil : physL ([] : List (Cell w)) = [] := rfl
@[simp] theorem physL_cons (c : Cell w) (L : List (Cell w)) :
    physL (c :: L) = c.enc.reverse ++ physL L := rfl
theorem physR_append (R R' : List (Cell w)) : physR (R ++ R') = physR R ++ physR R' :=
  List.flatMap_append
theorem physL_append (L L' : List (Cell w)) : physL (L ++ L') = physL L ++ physL L' :=
  List.flatMap_append

/-- The cells left of the head form the reversed bit string. -/
theorem physL_reverse (cs : List (Cell w)) : physL cs.reverse = (physR cs).reverse := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [physL_append, ih]

@[simp] theorem length_physR (cs : List (Cell w)) : (physR cs).length = w * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [ih, Nat.mul_succ]; ring
end phys

/-- Fixed-length binary codes of control states. Decoding need not be injective, but decoding
and encoding again changes nothing. -/
structure Code (α : Type) where
  len : ℕ
  enc : α → List Bool
  dec : List Bool → α
  length_enc : ∀ a, (enc a).length = len
  enc_dec_enc : ∀ a, enc (dec (enc a)) = enc a

/-- A flag bit in front of a code. -/
def Code.flag {α : Type} (C : Code α) : Code (Bool × α) where
  len := C.len + 1
  enc p := p.1 :: C.enc p.2
  dec l := (l.headD false, C.dec l.tail)
  length_enc p := by simp [C.length_enc]
  enc_dec_enc p := by simp [C.enc_dec_enc]

@[simp] theorem Code.flag_dec_enc {α : Type} (C : Code α) (p : Bool × α) :
    C.flag.dec (C.flag.enc p) = (p.1, C.dec (C.enc p.2)) := rfl

/-! ## Machines with a finite control

A machine reads the cell under the head, writes a cell and moves one cell. Its control state is
kept on the tape, just left of the head, as `code.len` bits, so it can be carried along by a
single loop body. The loop stops when the head leaves the last cell to the right. -/

inductive Move
  | left
  | right

def Move.prog (w : ℕ) : Move → Prog
  | .left => moveL w
  | .right => moveR w

structure Machine (w : ℕ) where
  Q : Type
  code : Code Q
  δ : Q → Cell w → Q × Cell w × Move
  δ_dec : ∀ q c, code.enc (δ (code.dec (code.enc q)) c).1 = code.enc (δ q c).1 ∧
    (δ (code.dec (code.enc q)) c).2 = (δ q c).2

namespace Machine
variable {w : ℕ} (M : Machine w)

/-- `Halts q L R q' L' n`: from state `q` with cells `L` left of the head (nearest first) and
`R` from the head on, the machine leaves the tape to the right after `n` steps in state `q'`
with cells `L'`. Moving left from the first cell is not allowed. -/
inductive Halts : M.Q → List (Cell w) → List (Cell w) → M.Q → List (Cell w) → ℕ → Prop
  | halt {q : M.Q} {L : List (Cell w)} : Halts q L [] q L 0
  | right {q q₁ q' : M.Q} {L R L' : List (Cell w)} {c c' : Cell w} {n : ℕ} :
      M.δ q c = (q₁, c', .right) → Halts q₁ (c' :: L) R q' L' n → Halts q L (c :: R) q' L' (n + 1)
  | left {q q₁ q' : M.Q} {L R L' : List (Cell w)} {c c' d : Cell w} {n : ℕ} :
      M.δ q c = (q₁, c', .left) → Halts q₁ L (d :: c' :: R) q' L' n →
      Halts q (d :: L) (c :: R) q' L' (n + 1)

theorem Halts.congr_steps {M : Machine w} {q q' : M.Q} {L R L' : List (Cell w)} {n n' : ℕ}
    (h : M.Halts q L R q' L' n) (e : n = n') : M.Halts q L R q' L' n' := e ▸ h

/-- One step after decoding the state and the cell. -/
def act (q : M.Q) (c : Cell w) : Prog :=
  .seq (pushs (M.δ q c).2.1.enc) (.seq ((M.δ q c).2.2.prog w) (pushL (M.code.enc (M.δ q c).1)))

def body : Prog :=
  decodeL M.code.len fun qs => decodeR w fun cs => M.act (M.code.dec qs) (Cell.dec w cs)

/-- Bit steps of one loop body, test excluded. -/
def cost : ℕ := 6 * M.code.len + 5 * w

theorem reach_body_right {q q₁ : M.Q} {c c' : Cell w} (h : M.δ q c = (q₁, c', .right))
    (L R : List (Cell w)) (E : List Bool) :
    Reach M.body (M.code.enc q ++ (physL L ++ E)) (physR (c :: R))
      (At (M.code.enc q₁ ++ (physL (c' :: L) ++ E)) (physR R)) M.cost := by
  obtain ⟨h₁, h₂⟩ := M.δ_dec q c
  rw [h] at h₁ h₂
  have ha : Reach (M.act (M.code.dec (M.code.enc q)) (Cell.dec w c.enc)) (physL L ++ E) (physR R)
      (At (M.code.enc q₁ ++ (physL (c' :: L) ++ E)) (physR R)) (w + (w + 2 * M.code.len)) := by
    rw [Cell.dec_enc]
    simp only [act, h₁, h₂, Move.prog]
    refine (reach_pushs _ _ _).mono (fun _ h => h) (by simp) |>.seq
      ((reach_moveR' (Cell.length_enc c') _ _).seq ?_)
    exact (reach_pushL _ _ _).mono (fun t h => by simpa [List.append_assoc] using h)
      (by rw [M.code.length_enc])
  exact (reach_decodeL' (M.code.length_enc q)
    (reach_decodeR' (L := physL L ++ E) (Cell.length_enc c) ha)).mono (fun _ h => h)
    (by simp [cost]; ring)

theorem reach_body_left {q q₁ : M.Q} {c c' d : Cell w} (h : M.δ q c = (q₁, c', .left))
    (L R : List (Cell w)) (E : List Bool) :
    Reach M.body (M.code.enc q ++ (physL (d :: L) ++ E)) (physR (c :: R))
      (At (M.code.enc q₁ ++ (physL L ++ E)) (physR (d :: c' :: R))) M.cost := by
  obtain ⟨h₁, h₂⟩ := M.δ_dec q c
  rw [h] at h₁ h₂
  have ha : Reach (M.act (M.code.dec (M.code.enc q)) (Cell.dec w c.enc))
      (physL (d :: L) ++ E) (physR R)
      (At (M.code.enc q₁ ++ (physL L ++ E)) (physR (d :: c' :: R))) (w + (w + 2 * M.code.len)) := by
    rw [Cell.dec_enc]
    simp only [act, h₁, h₂, Move.prog, physL_cons, List.append_assoc]
    refine (reach_pushs _ _ _).mono (fun _ h => h) (by simp) |>.seq
      ((reach_moveL' (l := d.enc.reverse) (by simp) _ _).seq ?_)
    exact (reach_pushL _ _ _).mono (fun t h => by simpa [List.append_assoc] using h)
      (by rw [M.code.length_enc])
  exact (reach_decodeL' (M.code.length_enc q)
    (reach_decodeR' (L := physL (d :: L) ++ E) (Cell.length_enc c) ha)).mono (fun _ h => h)
    (by simp [cost]; ring)

/-- Simulation: `n` machine steps take `n * (cost + 1) + 1` bit steps, below any fixed
contents `E` of the left stack. -/
theorem reach_scan (hw : 0 < w) (E : List Bool) {q q' : M.Q} {L R L' : List (Cell w)} {n : ℕ}
    (h : M.Halts q L R q' L' n) :
    Reach (.scan M.body) (M.code.enc q ++ (physL L ++ E)) (physR R)
      (At (M.code.enc q' ++ (physL L' ++ E)) []) (n * (M.cost + 1) + 1) := by
  have hne : ∀ (c : Cell w) R, physR (c :: R) ≠ [] := fun c R => by
    simp only [physR_cons, ne_eq, List.append_eq_nil_iff, not_and]
    intro hc; have := congrArg List.length hc; simp at this; omega
  induction h with
  | halt => exact (Reach.scan_done _ _).mono (fun _ h => h) (by simp)
  | right hδ _ ih =>
    exact (Reach.scan_more (hne _ _) (M.reach_body_right hδ _ _ E) ih).mono (fun _ h => h)
      (by ring)
  | left hδ _ ih =>
    exact (Reach.scan_more (hne _ _) (M.reach_body_left hδ _ _ E) ih).mono (fun _ h => h)
      (by ring)

/-- A complete run from the rest position: bring the last cell under the head, write the
initial state, loop, then read the final state into the register. -/
def prog (q₀ : M.Q) (post : M.Q → Bool) : Prog :=
  .seq (moveL w) (.seq (pushL (M.code.enc q₀))
    (.seq (.scan M.body) (decodeL M.code.len fun qs => setBit (post (M.code.dec qs)))))

/-- Bit steps of `prog` for `n` machine steps. -/
def progTime (n : ℕ) : ℕ := w + 2 * M.code.len + (n * (M.cost + 1) + 1) + (4 * M.code.len + 3)

theorem reach_prog (hw : 0 < w) (E : List Bool) {q₀ q' : M.Q} {post : M.Q → Bool}
    (hpost : ∀ q, post (M.code.dec (M.code.enc q)) = post q)
    {xs L' : List (Cell w)} {z : Cell w} {n : ℕ} (h : M.Halts q₀ xs.reverse [z] q' L' n) :
    Reach (M.prog q₀ post) (physL (xs ++ [z]).reverse ++ E) []
      (· = ⟨physL L' ++ E, [], post q'⟩) (M.progTime n) := by
  have h₁ : Reach (moveL w) (physL (xs ++ [z]).reverse ++ E) []
      (At (physL xs.reverse ++ E) (physR [z])) w := by
    have := reach_moveL' (l := z.enc.reverse) (n := w) (by simp) (physL xs.reverse ++ E) []
    simpa [List.append_assoc] using this
  have h₂ := reach_pushL (M.code.enc q₀) (physL xs.reverse ++ E) (physR [z])
  have h₃ := M.reach_scan hw E h
  have h₄ : Reach (decodeL M.code.len fun qs => setBit (post (M.code.dec qs)))
      (M.code.enc q' ++ (physL L' ++ E)) [] (· = ⟨physL L' ++ E, [], post q'⟩)
      (4 * M.code.len + 3) := by
    have := reach_decodeL' (f := fun qs => setBit (post (M.code.dec qs))) (M.code.length_enc q')
      (reach_setBit (post (M.code.dec (M.code.enc q'))) (physL L' ++ E) [])
    simpa [hpost] using this
  exact (h₁.seq ((h₂.mono (fun _ h => h) (by rw [M.code.length_enc])).seq (h₃.seq h₄))).mono
    (fun _ h => h) (by simp [progTime]; ring)

end Machine

/-! ## One-pass transducers

A transducer rewrites each cell in turn, in a finite state. A stage runs it over the whole tape,
from the first cell (rightward) or from the last cell (leftward), and returns to the rest
position. Track `0` marks the first cell; it is the only cell with this bit set. -/

structure Transducer (w : ℕ) (S : Type) where
  code : Code S
  init : S
  step : S → Cell w → S × Cell w
  step_dec : ∀ s c, step (code.dec (code.enc s)) c = step s c

/-- The tape has at least one cell, and only the first cell is marked on track `0`. -/
def Marked {w : ℕ} [NeZero w] (cs : List (Cell w)) : Prop :=
  ∃ m u, cs = m :: u ∧ m 0 = true ∧ ∀ c ∈ u, c 0 = false

namespace Transducer
variable {w : ℕ} {S : Type} (T : Transducer w S)

/-- Run over a list of cells: final state and rewritten cells. -/
def run : S → List (Cell w) → S × List (Cell w)
  | s, [] => (s, [])
  | s, c :: cs => ((run (T.step s c).1 cs).1, (T.step s c).2 :: (run (T.step s c).1 cs).2)

@[simp] theorem run_nil (s : S) : T.run s [] = (s, []) := rfl
@[simp] theorem run_cons (s : S) (c : Cell w) (cs : List (Cell w)) :
    T.run s (c :: cs) = ((T.run (T.step s c).1 cs).1, (T.step s c).2 :: (T.run (T.step s c).1 cs).2) :=
  rfl

@[simp] theorem length_run (s : S) (cs : List (Cell w)) : (T.run s cs).2.length = cs.length := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simp [ih]

variable [NeZero w]

/-- Rewind to the marked cell, then rewrite every cell from left to right. -/
def rightward : Machine w where
  Q := Bool × S
  code := T.code.flag
  δ q c :=
    if q.1 then ((true, (T.step q.2 c).1), (T.step q.2 c).2, .right)
    else if c 0 then ((true, (T.step T.init c).1), (T.step T.init c).2, .right)
    else ((false, T.init), c, .left)
  δ_dec q c := by
    obtain ⟨f, s⟩ := q
    cases f <;> simp [T.step_dec]

/-- Rewrite every cell from right to left up to the marked cell, then return to the end. -/
def leftward : Machine w where
  Q := Bool × S
  code := T.code.flag
  δ q c :=
    if q.1 then (q, c, .right)
    else if c 0 then ((true, (T.step q.2 c).1), (T.step q.2 c).2, .right)
    else ((false, (T.step q.2 c).1), (T.step q.2 c).2, .left)
  δ_dec q c := by
    obtain ⟨f, s⟩ := q
    cases f
    · simp [T.step_dec]
    · simp [Code.flag, T.code.enc_dec_enc]

theorem rightward_pass (s : S) (L R : List (Cell w)) :
    T.rightward.Halts (true, s) L R (true, (T.run s R).1) ((T.run s R).2.reverse ++ L) R.length := by
  induction R generalizing s L with
  | nil => exact .halt
  | cons c R ih =>
    have := Machine.Halts.right (M := T.rightward) (q := (true, s)) (c := c) (L := L)
      (by simp [rightward]) (ih (T.step s c).1 ((T.step s c).2 :: L))
    simpa using this

theorem rightward_mark {m : Cell w} (hm : m 0 = true) (R : List (Cell w)) :
    T.rightward.Halts (false, T.init) [] (m :: R) (true, (T.run T.init (m :: R)).1)
      (T.run T.init (m :: R)).2.reverse (R.length + 1) := by
  have := Machine.Halts.right (M := T.rightward) (q := (false, T.init)) (c := m) (L := [])
    (by simp [rightward, hm]) (T.rightward_pass (T.step T.init m).1 [(T.step T.init m).2] R)
  simpa using this

theorem rightward_rewind {m : Cell w} (L : List (Cell w)) (hL : ∀ c ∈ L, c 0 = false)
    {c : Cell w} (hc : c 0 = false) (R : List (Cell w)) {q' : Bool × S} {L' : List (Cell w)}
    {n : ℕ} (h : T.rightward.Halts (false, T.init) [] (m :: (L.reverse ++ c :: R)) q' L' n) :
    T.rightward.Halts (false, T.init) (L ++ [m]) (c :: R) q' L' (n + L.length + 1) := by
  induction L generalizing c R with
  | nil =>
    exact Machine.Halts.left (M := T.rightward) (q₁ := (false, T.init)) (c' := c)
      (by simp [rightward, hc]) (by simpa using h)
  | cons d L ih =>
    have hd : d 0 = false := hL d (by simp)
    have := ih (fun x hx => hL x (by simp [hx])) hd (c :: R) (by simpa using h)
    exact Machine.Halts.left (M := T.rightward) (by simp [rightward, hc]) this |>.congr_steps
      (by simp; omega)

theorem rightward_halts {cs xs : List (Cell w)} {z : Cell w} (hcs : Marked cs)
    (e : cs = xs ++ [z]) :
    T.rightward.Halts (false, T.init) xs.reverse [z] (true, (T.run T.init cs).1)
      (T.run T.init cs).2.reverse (2 * cs.length - 1) := by
  obtain ⟨m, u, rfl, hm, hu⟩ := hcs
  rcases eq_or_ne u [] with rfl | hne
  · obtain ⟨rfl, rfl⟩ : xs = [] ∧ z = m := by
      cases xs with
      | nil => simp at e; exact ⟨rfl, e.symm⟩
      | cons a xs => simp at e
    simpa using T.rightward_mark hm []
  · obtain ⟨u', z', rfl⟩ := exists_append_singleton hne
    obtain ⟨rfl, rfl⟩ : xs = m :: u' ∧ z = z' := by
      rw [← List.cons_append] at e
      obtain ⟨h₁, h₂⟩ := List.append_inj' e rfl
      simp at h₂
      exact ⟨h₁.symm, h₂.symm⟩
    have := T.rightward_rewind (m := m) u'.reverse (fun c hc => hu c (by simp_all))
      (hu z (by simp)) []
      (by simpa using T.rightward_mark hm (u' ++ [z]))
    simpa using this.congr_steps (by simp; omega)

theorem leftward_return (s : S) (L R : List (Cell w)) :
    T.leftward.Halts (true, s) L R (true, s) (R.reverse ++ L) R.length := by
  induction R generalizing L with
  | nil => exact .halt
  | cons c R ih =>
    have := Machine.Halts.right (M := T.leftward) (q := (true, s)) (c := c) (L := L)
      (by simp [leftward]) (ih (c :: L))
    simpa using this

theorem leftward_pass (L : List (Cell w)) (c : Cell w) (R : List (Cell w)) (s : S)
    (hm : ∀ x ∈ (c :: L).getLast?, x 0 = true) (hu : ∀ x ∈ (c :: L).dropLast, x 0 = false) :
    T.leftward.Halts (false, s) L (c :: R) (true, (T.run s (c :: L)).1)
      (R.reverse ++ (T.run s (c :: L)).2) (2 * L.length + 1 + R.length) := by
  induction L generalizing c R s with
  | nil =>
    have hc : c 0 = true := hm c (by simp)
    have := Machine.Halts.right (M := T.leftward) (q := (false, s)) (c := c) (L := [])
      (by simp [leftward, hc]) (T.leftward_return (T.step s c).1 [(T.step s c).2] R)
    simpa [Nat.add_comm] using this
  | cons d L ih =>
    have hc : c 0 = false := hu c (by simp)
    have := ih d ((T.step s c).2 :: R) (T.step s c).1 (by simpa using hm)
      (fun x hx => hu x (by simp_all))
    have := Machine.Halts.left (M := T.leftward) (q := (false, s)) (c := c) (L := L) (d := d)
      (by simp [leftward, hc]) this
    have h2 : T.leftward.Halts (false, s) (d :: L) (c :: R) (true, (T.run s (c :: d :: L)).1)
        (R.reverse ++ (T.run s (c :: d :: L)).2) (2 * L.length + 1 + (R.length + 1) + 1) := by
      simpa using this
    exact h2.congr_steps (by simp; omega)

theorem leftward_halts {cs xs : List (Cell w)} {z : Cell w} (hcs : Marked cs)
    (e : cs = xs ++ [z]) :
    T.leftward.Halts (false, T.init) xs.reverse [z] (true, (T.run T.init cs.reverse).1)
      (T.run T.init cs.reverse).2 (2 * cs.length - 1) := by
  obtain ⟨m, u, rfl, hm, hu⟩ := hcs
  have hr : z :: xs.reverse = u.reverse ++ [m] := by
    have : (xs ++ [z]).reverse = (m :: u).reverse := by rw [e]
    simpa using this
  have := T.leftward_pass xs.reverse z [] T.init (by rw [hr]; simpa using hm)
    (by rw [hr]; simpa using hu)
  rw [hr] at this
  have hl : u.length = xs.length := by simpa using congrArg List.length e
  simpa [List.reverse_cons] using this.congr_steps (by simp; omega)

end Transducer

/-! ## Stages

A stage maps a marked tape at rest (head after the last cell) to another one, and leaves a bit in
the register. The left stack may hold any fixed contents `E` below the tape. -/

/-- The left stack of a tape at rest with cells `cs` above `E`. -/
def rest {w : ℕ} (cs : List (Cell w)) (E : List Bool) : List Bool := physL cs.reverse ++ E

theorem rest_eq {w : ℕ} (cs : List (Cell w)) (E : List Bool) :
    rest cs E = (physR cs).reverse ++ E := by
  rw [rest, physL_reverse]

structure Stage (w : ℕ) [NeZero w] where
  prog : Prog
  out : List (Cell w) → List (Cell w)
  bit : List (Cell w) → Bool
  time : List (Cell w) → ℕ
  marked : ∀ cs, Marked cs → Marked (out cs)
  reach : ∀ cs E, Marked cs →
    Reach prog (rest cs E) [] (· = ⟨rest (out cs) E, [], bit cs⟩) (time cs)

namespace Stage
variable {w : ℕ} [NeZero w]

/-- Run `A`, then `B`. -/
def seq (A B : Stage w) : Stage w where
  prog := .seq A.prog B.prog
  out cs := B.out (A.out cs)
  bit cs := B.bit (A.out cs)
  time cs := A.time cs + B.time (A.out cs)
  marked cs h := B.marked _ (A.marked cs h)
  reach cs E h :=
    ((A.reach cs E h).mono (fun t ht => by subst ht; exact ⟨rfl, rfl⟩) rfl).seq
      (B.reach _ E (A.marked cs h))

/-- The bit steps of a stage as a run of the bit machine, from any register and stream. -/
theorem runs (S : Stage w) {cs : List (Cell w)} (h : Marked cs) (E : List Bool) (b : Bool)
    (ω : Stream) : Runs S.prog ⟨rest cs E, [], b⟩ ω ⟨rest (S.out cs) E, [], S.bit cs⟩ 0 (S.time cs) := by
  obtain ⟨t, rfl, r⟩ := S.reach cs E h b ω
  exact r

end Stage

theorem marked_of_map {w : ℕ} [NeZero w] {cs cs' : List (Cell w)} (h : Marked cs)
    (e : cs'.map (· 0) = cs.map (· 0)) : Marked cs' := by
  obtain ⟨m, u, rfl, hm, hu⟩ := h
  cases cs' with
  | nil => simp at e
  | cons m' u' =>
    simp only [List.map_cons, List.cons.injEq] at e
    refine ⟨m', u', rfl, e.1 ▸ hm, fun c hc => ?_⟩
    have : c 0 ∈ u.map (· 0) := e.2 ▸ List.mem_map_of_mem hc
    obtain ⟨x, hx, hx'⟩ := List.mem_map.1 this
    rw [← hx']; exact hu x hx

namespace Transducer
variable {w : ℕ} [NeZero w] {S : Type} (T : Transducer w S)

theorem map_run (hmark : ∀ s c, (T.step s c).2 0 = c 0) (s : S) (cs : List (Cell w)) :
    (T.run s cs).2.map (· 0) = cs.map (· 0) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simp [ih, hmark]

/-- Bit steps of a stage on `n` cells, for a machine whose state code has `k` bits. -/
def stageTime (w k n : ℕ) : ℕ := w + 2 * k + ((2 * n - 1) * (6 * k + 5 * w + 1) + 1) + (4 * k + 3)

theorem stageTime_le {w k n : ℕ} (hn : 1 ≤ n) :
    stageTime w k n ≤ (18 * k + 11 * w + 6) * n := by
  unfold stageTime
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 * (1 + n) - 1 = 2 * n + 1 by omega]
  nlinarith

/-- The rightward stage of a transducer that keeps track `0`; the register receives `post` of the
final state. -/
def rightStage (post : S → Bool) (hpost : ∀ s, post (T.code.dec (T.code.enc s)) = post s)
    (hmark : ∀ s c, (T.step s c).2 0 = c 0) : Stage w where
  prog := T.rightward.prog (false, T.init) fun q => post q.2
  out cs := (T.run T.init cs).2
  bit cs := post (T.run T.init cs).1
  time cs := stageTime w (T.code.len + 1) cs.length
  marked cs h := marked_of_map h (T.map_run hmark _ _)
  reach cs E h := by
    obtain ⟨m, u, e, -⟩ := id h
    obtain ⟨xs, z, e'⟩ := exists_append_singleton (l := cs) (by simp [e])
    have := T.rightward.reach_prog (Nat.pos_of_neZero w) E (post := fun q => post q.2)
      (fun q => hpost q.2) (T.rightward_halts h e')
    rw [← e'] at this
    exact this.mono (fun t ht => by simpa [rest] using ht) rfl

/-- The leftward stage of a transducer that keeps track `0`. -/
def leftStage (post : S → Bool) (hpost : ∀ s, post (T.code.dec (T.code.enc s)) = post s)
    (hmark : ∀ s c, (T.step s c).2 0 = c 0) : Stage w where
  prog := T.leftward.prog (false, T.init) fun q => post q.2
  out cs := (T.run T.init cs.reverse).2.reverse
  bit cs := post (T.run T.init cs.reverse).1
  time cs := stageTime w (T.code.len + 1) cs.length
  marked cs h := marked_of_map h (by rw [List.map_reverse, T.map_run hmark, List.map_reverse,
    List.reverse_reverse])
  reach cs E h := by
    obtain ⟨m, u, e, -⟩ := id h
    obtain ⟨xs, z, e'⟩ := exists_append_singleton (l := cs) (by simp [e])
    have := T.leftward.reach_prog (Nat.pos_of_neZero w) E (post := fun q => post q.2)
      (fun q => hpost q.2) (T.leftward_halts h e')
    rw [← e'] at this
    exact this.mono (fun t ht => by simpa [rest] using ht) rfl

end Transducer

/-! ## Codes for bounded integers -/

def Code.bool : Code Bool where
  len := 1
  enc b := [b]
  dec l := l.headD false
  length_enc _ := rfl
  enc_dec_enc _ := rfl

/-- `s` clamped to `[-B, B]`. -/
def clampInt (B : ℕ) (s : ℤ) : ℤ := max (-(B : ℤ)) (min (B : ℤ) s)

theorem clampInt_idem (B : ℕ) (s : ℤ) : clampInt B (clampInt B s) = clampInt B s := by
  simp only [clampInt]; omega

theorem clampInt_of_abs_le {B : ℕ} {s : ℤ} (h : |s| ≤ B) : clampInt B s = s := by
  rw [abs_le] at h; simp only [clampInt]; omega

/-- Thermometer code of `[-B, B]`: `s + B` ones, then zeroes. -/
def thermo (B : ℕ) (s : ℤ) : List Bool :=
  List.replicate (clampInt B s + B).toNat true ++ List.replicate (2 * B - (clampInt B s + B).toNat) false

def unthermo (B : ℕ) (l : List Bool) : ℤ := (l.count true : ℤ) - B

theorem length_thermo (B : ℕ) (s : ℤ) : (thermo B s).length = 2 * B := by
  simp only [thermo, List.length_append, List.length_replicate, clampInt]; omega

theorem unthermo_thermo (B : ℕ) (s : ℤ) : unthermo B (thermo B s) = clampInt B s := by
  simp only [unthermo, thermo, List.count_append, List.count_replicate_self, List.count_replicate]
  simp only [clampInt]
  split <;> simp_all; omega

theorem thermo_clampInt (B : ℕ) (s : ℤ) : thermo B (clampInt B s) = thermo B s := by
  simp only [thermo, clampInt_idem]

/-- Bounded integers in `2 * B` bits. -/
def Code.int (B : ℕ) : Code ℤ where
  len := 2 * B
  enc := thermo B
  dec := unthermo B
  length_enc := length_thermo B
  enc_dec_enc s := by rw [unthermo_thermo, thermo_clampInt]

/-! ## Tracks -/

/-- The bits of track `j`, least significant (first cell) first. -/
def track {w : ℕ} (j : Fin w) (cs : List (Cell w)) : List Bool := cs.map (· j)

section track
variable {w : ℕ} (j : Fin w)
@[simp] theorem track_nil : track j [] = [] := rfl
@[simp] theorem track_cons (c : Cell w) (cs : List (Cell w)) : track j (c :: cs) = c j :: track j cs := rfl
@[simp] theorem track_append (cs cs' : List (Cell w)) : track j (cs ++ cs') = track j cs ++ track j cs' :=
  List.map_append
@[simp] theorem track_reverse (cs : List (Cell w)) : track j cs.reverse = (track j cs).reverse :=
  List.map_reverse
@[simp] theorem length_track (cs : List (Cell w)) : (track j cs).length = cs.length := List.length_map _
end track

/-! ## Fixed affine maps

`affine coef d t` writes `d + ∑ j, coef j * x j` on track `t`, where `x j` is the number on track
`j`. One pass from the least significant cell, with a carry in `[-B, B]`. -/

section affine
variable {w : ℕ}

def affStep (coef : Fin w → ℤ) (t : Fin w) (s : ℤ) (c : Cell w) : ℤ × Cell w :=
  ((s + ∑ j, coef j * ((c j).toNat : ℤ)) / 2,
    Function.update c t (decide ((s + ∑ j, coef j * ((c j).toNat : ℤ)) % 2 = 1)))

/-- Sum of the absolute values of the coefficients. -/
def coefNorm (coef : Fin w → ℤ) : ℕ := ∑ j, (coef j).natAbs

/-- Carry bound of the affine pass. -/
def affBound (coef : Fin w → ℤ) (d : ℤ) : ℕ := d.natAbs + coefNorm coef

def affine (coef : Fin w → ℤ) (d : ℤ) (t : Fin w) : Transducer w ℤ where
  code := Code.int (affBound coef d)
  init := d
  step s c := affStep coef t (clampInt (affBound coef d) s) c
  step_dec s c := by
    show affStep coef t (clampInt _ (unthermo _ (thermo _ s))) c = _
    rw [unthermo_thermo, clampInt_idem]

theorem abs_sum_coef_le (coef : Fin w → ℤ) (c : Cell w) :
    |∑ j, coef j * ((c j).toNat : ℤ)| ≤ coefNorm coef := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [coefNorm, Nat.cast_sum, Int.natCast_natAbs]
  refine Finset.sum_le_sum fun j _ => ?_
  cases c j <;> simp

theorem toNat_decide_emod_two (v : ℤ) : ((decide (v % 2 = 1)).toNat : ℤ) = v % 2 := by
  rcases Int.emod_two_eq_zero_or_one v with h | h <;> simp [h]

theorem affine_run (coef : Fin w → ℤ) (d : ℤ) (t : Fin w) (cs : List (Cell w)) (s : ℤ)
    (hs : |s| ≤ affBound coef d) :
    (∀ j, j ≠ t → track j ((affine coef d t).run s cs).2 = track j cs) ∧
    (uval (track t ((affine coef d t).run s cs).2) : ℤ) + 2 ^ cs.length * ((affine coef d t).run s cs).1 =
      s + ∑ j, coef j * (uval (track j cs) : ℤ) := by
  induction cs generalizing s with
  | nil => simp
  | cons c cs ih =>
    set v := s + ∑ j, coef j * ((c j).toNat : ℤ) with hv
    have hstep : (affine coef d t).step s c =
        (v / 2, Function.update c t (decide (v % 2 = 1))) := by
      simp only [affine, clampInt_of_abs_le hs, affStep, hv]
    have hsum := abs_sum_coef_le coef c
    have hB : (coefNorm coef : ℤ) ≤ affBound coef d := by simp [affBound]
    have hs' : |v / 2| ≤ affBound coef d := by
      rw [abs_le] at hs hsum ⊢; constructor <;> omega
    obtain ⟨ih₁, ih₂⟩ := ih (v / 2) hs'
    simp only [Transducer.run_cons, hstep]
    refine ⟨fun j hj => ?_, ?_⟩
    · simp [Function.update_of_ne hj, ih₁ j hj]
    · simp only [track_cons, Function.update_self, uval_cons, List.length_cons]
      push_cast
      rw [toNat_decide_emod_two]
      have e₁ := Int.emod_add_mul_ediv v 2
      have e₂ : ∑ j, coef j * (((c j).toNat : ℤ) + 2 * (uval (track j cs) : ℤ)) =
          ∑ j, coef j * ((c j).toNat : ℤ) + 2 * ∑ j, coef j * (uval (track j cs) : ℤ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e₂, pow_succ]
      linear_combination 2 * ih₂ + e₁ - hv

theorem affine_modEq (coef : Fin w → ℤ) (d : ℤ) (t : Fin w) (cs : List (Cell w)) :
    sval (track t ((affine coef d t).run d cs).2) ≡
      d + ∑ j, coef j * sval (track j cs) [ZMOD 2 ^ cs.length] := by
  obtain ⟨-, h⟩ := affine_run coef d t cs d (by simp [affBound])
  have h₁ := sval_modEq (track t ((affine coef d t).run d cs).2)
  simp only [length_track, Transducer.length_run] at h₁
  refine h₁.trans ?_
  rw [Int.modEq_iff_dvd]
  have : d + ∑ j, coef j * sval (track j cs) - (uval (track t ((affine coef d t).run d cs).2) : ℤ) =
      ∑ j, coef j * (sval (track j cs) - uval (track j cs)) +
        2 ^ cs.length * ((affine coef d t).run d cs).1 := by
    simp only [mul_sub, Finset.sum_sub_distrib]; linear_combination -h
  rw [this]
  refine dvd_add (Finset.dvd_sum fun j _ => Dvd.dvd.mul_left ?_ _) (dvd_mul_right _ _)
  have := (sval_modEq (track j cs)).dvd
  simp only [length_track] at this
  rw [← dvd_neg, neg_sub]; exact this

end affine

/-! ## Division by a fixed positive integer

`divide a src t` writes `⌊x / a⌋` on track `t`, where `x` is the number on track `src`. One pass
from the most significant cell; the state is the partial remainder in `[0, a)`. The first step
reads the sign bit, of weight `-1` at that point. -/

section divide
variable {w : ℕ}

def clampRem (a : ℕ) (r : ℤ) : ℤ := max 0 (min ((a : ℤ) - 1) r)

theorem clampRem_clampInt (a : ℕ) (r : ℤ) : clampRem a (clampInt a r) = clampRem a r := by
  simp only [clampRem, clampInt]; omega

def divStep (a : ℕ) (src t : Fin w) (p : Bool × ℤ) (c : Cell w) : (Bool × ℤ) × Cell w :=
  if p.1 then
    if (a : ℤ) ≤ 2 * clampRem a p.2 + (c src).toNat then
      ((true, 2 * clampRem a p.2 + (c src).toNat - a), Function.update c t true)
    else ((true, 2 * clampRem a p.2 + (c src).toNat), Function.update c t false)
  else ((true, if c src then (a : ℤ) - 1 else 0), Function.update c t (c src))

def divide (a : ℕ) (src t : Fin w) : Transducer w (Bool × ℤ) where
  code := (Code.int a).flag
  init := (false, 0)
  step := divStep a src t
  step_dec p c := by
    obtain ⟨f, r⟩ := p
    show divStep a src t (f, unthermo a (thermo a r)) c = _
    rw [unthermo_thermo]
    simp only [divStep, clampRem_clampInt]

theorem divide_run {a : ℕ} (src t : Fin w) (rest : List (Cell w)) (r : ℤ) (hr₀ : 0 ≤ r)
    (hr : r < a) :
    (∀ j, j ≠ t → track j ((divide a src t).run (true, r) rest).2 = track j rest) ∧
    ((divide a src t).run (true, r) rest).1.1 = true ∧
    0 ≤ ((divide a src t).run (true, r) rest).1.2 ∧ ((divide a src t).run (true, r) rest).1.2 < a ∧
    r * 2 ^ rest.length + uval (track src rest).reverse =
      a * uval (track t ((divide a src t).run (true, r) rest).2).reverse +
        ((divide a src t).run (true, r) rest).1.2 := by
  induction rest generalizing r with
  | nil => simp [hr₀, hr]
  | cons c rest ih =>
    have hc : clampRem a r = r := by simp only [clampRem]; omega
    have hb : ((c src).toNat : ℤ) ≤ 1 := by cases c src <;> simp
    have hb₀ : (0 : ℤ) ≤ (c src).toNat := Int.natCast_nonneg _
    by_cases hv : (a : ℤ) ≤ 2 * r + (c src).toNat
    · have hstep : (divide a src t).step (true, r) c =
          ((true, 2 * r + (c src).toNat - a), Function.update c t true) := by
        simp [divide, divStep, hc, hv]
      obtain ⟨ih₁, ih₂, ih₃, ih₄, ih₅⟩ := ih (2 * r + (c src).toNat - a) (by omega) (by omega)
      simp only [Transducer.run_cons, hstep]
      refine ⟨fun j hj => by simp [Function.update_of_ne hj, ih₁ j hj], ih₂, ih₃, ih₄, ?_⟩
      simp only [track_cons, List.reverse_cons, uval_append_singleton, Function.update_self,
        List.length_reverse, length_track, Transducer.length_run, List.length_cons,
        Bool.toNat_true]
      push_cast
      rw [pow_succ]
      linear_combination ih₅
    · have hstep : (divide a src t).step (true, r) c =
          ((true, 2 * r + (c src).toNat), Function.update c t false) := by
        simp [divide, divStep, hc, hv]
      obtain ⟨ih₁, ih₂, ih₃, ih₄, ih₅⟩ := ih (2 * r + (c src).toNat) (by omega) (by omega)
      simp only [Transducer.run_cons, hstep]
      refine ⟨fun j hj => by simp [Function.update_of_ne hj, ih₁ j hj], ih₂, ih₃, ih₄, ?_⟩
      simp only [track_cons, List.reverse_cons, uval_append_singleton, Function.update_self,
        List.length_reverse, length_track, Transducer.length_run, List.length_cons,
        Bool.toNat_false]
      push_cast
      rw [pow_succ]
      linear_combination ih₅

theorem divide_spec {a : ℕ} (ha : 0 < a) (src t : Fin w) {cs : List (Cell w)} (hcs : cs ≠ []) :
    (∀ j, j ≠ t → track j ((divide a src t).run (false, 0) cs.reverse).2.reverse = track j cs) ∧
    sval (track src cs) =
      a * sval (track t ((divide a src t).run (false, 0) cs.reverse).2.reverse) +
        ((divide a src t).run (false, 0) cs.reverse).1.2 ∧
    0 ≤ ((divide a src t).run (false, 0) cs.reverse).1.2 ∧
    ((divide a src t).run (false, 0) cs.reverse).1.2 < a := by
  obtain ⟨xs, z, rfl⟩ := exists_append_singleton hcs
  have hrun : (divide a src t).run (false, 0) (xs ++ [z]).reverse =
      (((divide a src t).run (true, if z src then (a : ℤ) - 1 else 0) xs.reverse).1,
        Function.update z t (z src) ::
          ((divide a src t).run (true, if z src then (a : ℤ) - 1 else 0) xs.reverse).2) := by
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]; rfl
  rw [hrun]
  simp only [List.reverse_cons]
  obtain ⟨ih₁, -, ih₃, ih₄, ih₅⟩ := divide_run (a := a) src t xs.reverse
    (if z src then (a : ℤ) - 1 else 0) (by split <;> omega) (by split <;> omega)
  refine ⟨fun j hj => ?_, ?_, ih₃, ih₄⟩
  · simp [Function.update_of_ne hj, ih₁ j hj]
  · simp only [track_append, track_cons, track_nil, Function.update_self,
      sval_append_singleton, track_reverse, List.reverse_reverse] at ih₅ ⊢
    simp only [List.length_reverse, length_track, Transducer.length_run] at ih₅ ⊢
    cases hz : z src <;> simp [hz] at ih₅ ⊢ <;> linear_combination ih₅

end divide

/-! ## Tests and sign extension -/

section tests
variable {w : ℕ}

/-- Remembers the last bit of track `t`. -/
def lastBit (t : Fin w) : Transducer w Bool where
  code := Code.bool
  init := false
  step _ c := (c t, c)
  step_dec _ _ := rfl

/-- Remembers whether track `t` has a nonzero bit. -/
def anyBit (t : Fin w) : Transducer w Bool where
  code := Code.bool
  init := false
  step s c := (s || c t, c)
  step_dec _ _ := rfl

theorem lastBit_run (t : Fin w) (s : Bool) (cs : List (Cell w)) :
    ((lastBit t).run s cs).2 = cs ∧ ((lastBit t).run s cs).1 = (cs.getLast?.map (· t)).getD s := by
  induction cs generalizing s with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨h₁, h₂⟩ := ih (c t)
    refine ⟨by simp [lastBit] at h₁ ⊢; exact h₁, ?_⟩
    simp only [Transducer.run_cons]
    rw [show ((lastBit t).step s c).1 = c t from rfl, h₂]
    cases cs <;> simp [List.getLast?_cons]

theorem anyBit_run (t : Fin w) (s : Bool) (cs : List (Cell w)) :
    ((anyBit t).run s cs).2 = cs ∧ ((anyBit t).run s cs).1 = (s || (track t cs).any id) := by
  induction cs generalizing s with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨h₁, h₂⟩ := ih (s || c t)
    refine ⟨by simp [anyBit] at h₁ ⊢; exact h₁, ?_⟩
    simp only [Transducer.run_cons]
    rw [show ((anyBit t).step s c).1 = (s || c t) from rfl, h₂]
    simp [Bool.or_assoc]

end tests

/-! ## Operations as stages

`num j cs` is the number on track `j`, in two's complement over all `cs.length` cells. Each
stage below is a program of the bit machine whose run from the rest position is given by
`Stage.reach`. Results are exact when they fit in the tape; the affine stage is exact modulo
`2 ^ n` in any case. -/

/-- The number on track `j`. -/
def num {w : ℕ} (j : Fin w) (cs : List (Cell w)) : ℤ := sval (track j cs)

section ops
variable {w : ℕ} [NeZero w]

theorem update_zero {t : Fin w} (ht : t ≠ 0) (c : Cell w) (x : Bool) :
    Function.update c t x 0 = c 0 :=
  Function.update_of_ne (Ne.symm ht) _ _

omit [NeZero w] in
theorem num_mem_range {j : Fin w} {cs : List (Cell w)} (hcs : cs ≠ []) :
    -2 ^ (cs.length - 1) ≤ num j cs ∧ num j cs < 2 ^ (cs.length - 1) := by
  have := sval_mem_range (l := track j cs) (by simpa [track] using hcs)
  simpa [num] using this

omit [NeZero w] in
theorem num_eq_of_modEq {j : Fin w} {cs : List (Cell w)} (hcs : cs ≠ []) {R : ℤ}
    (h : num j cs ≡ R [ZMOD 2 ^ cs.length])
    (hR : -2 ^ (cs.length - 1) ≤ R ∧ R < 2 ^ (cs.length - 1)) : num j cs = R := by
  have hn : cs.length = cs.length - 1 + 1 := by
    have := List.length_pos_of_ne_nil hcs; omega
  rw [hn] at h
  exact eq_of_modEq_of_range h (num_mem_range hcs) hR

/-- Track `t` receives `d + ∑ j, coef j * num j`. -/
def affineStage (coef : Fin w → ℤ) (d : ℤ) (t : Fin w) (ht : t ≠ 0) : Stage w :=
  (affine coef d t).rightStage (fun _ => false) (fun _ => rfl) (fun _ c => update_zero ht c _)

section affineStage
variable (coef : Fin w → ℤ) (d : ℤ) {t : Fin w} (ht : t ≠ 0) (cs : List (Cell w))

theorem affineStage_length : ((affineStage coef d t ht).out cs).length = cs.length :=
  Transducer.length_run _ _ _

theorem affineStage_track {j : Fin w} (hj : j ≠ t) :
    track j ((affineStage coef d t ht).out cs) = track j cs :=
  (affine_run coef d t cs d (by simp [affBound])).1 j hj

theorem affineStage_modEq :
    num t ((affineStage coef d t ht).out cs) ≡ d + ∑ j, coef j * num j cs [ZMOD 2 ^ cs.length] :=
  affine_modEq coef d t cs

theorem affineStage_num (hcs : cs ≠ [])
    (hR : -2 ^ (cs.length - 1) ≤ d + ∑ j, coef j * num j cs ∧
      d + ∑ j, coef j * num j cs < 2 ^ (cs.length - 1)) :
    num t ((affineStage coef d t ht).out cs) = d + ∑ j, coef j * num j cs := by
  have hl := affineStage_length coef d ht cs
  have hne : (affineStage coef d t ht).out cs ≠ [] := by
    intro h; rw [h] at hl; simp at hl; exact hcs (List.eq_nil_of_length_eq_zero hl.symm)
  refine num_eq_of_modEq hne (by rw [hl]; exact affineStage_modEq coef d ht cs) (by rw [hl]; exact hR)

theorem affineStage_time :
    (affineStage coef d t ht).time cs = Transducer.stageTime w (2 * affBound coef d + 1) cs.length := rfl

end affineStage

/-- Track `t` receives `⌊num src / a⌋`; the register tells whether `a` divides `num src`. -/
def divideStage (a : ℕ) (src t : Fin w) (ht : t ≠ 0) : Stage w :=
  (divide a src t).leftStage (fun p => decide (clampRem a p.2 = 0))
    (fun p => by
      show decide (clampRem a (unthermo a (thermo a p.2)) = 0) = _
      rw [unthermo_thermo, clampRem_clampInt])
    (fun p c => by unfold divide divStep; dsimp only; split_ifs <;> exact update_zero ht _ _)

section divideStage
variable {a : ℕ} (ha : 0 < a) (src : Fin w) {t : Fin w} (ht : t ≠ 0) {cs : List (Cell w)}
include ha


theorem divideStage_track (hcs : cs ≠ []) {j : Fin w} (hj : j ≠ t) :
    track j ((divideStage a src t ht).out cs) = track j cs :=
  (divide_spec ha src t hcs).1 j hj

theorem divideStage_num (hcs : cs ≠ []) :
    num t ((divideStage a src t ht).out cs) = num src cs / a ∧
      (divideStage a src t ht).bit cs = decide (num src cs % a = 0) := by
  obtain ⟨-, h₁, h₂, h₃⟩ := divide_spec ha src t hcs
  have hu := (Int.ediv_emod_unique (a := num src cs) (b := a)
    (q := num t ((divideStage a src t ht).out cs))
    (r := ((divide a src t).run (false, 0) cs.reverse).1.2) (by exact_mod_cast ha)).2
    ⟨by simp only [num]; rw [h₁]; simp only [divideStage, Transducer.leftStage]; rw [add_comm]; rfl,
      h₂, h₃⟩
  refine ⟨hu.1.symm, ?_⟩
  show decide (clampRem a ((divide a src t).run (false, 0) cs.reverse).1.2 = 0) = _
  rw [show clampRem a ((divide a src t).run (false, 0) cs.reverse).1.2 =
    ((divide a src t).run (false, 0) cs.reverse).1.2 by simp only [clampRem]; omega, hu.2]

end divideStage

theorem divideStage_length (a : ℕ) (src : Fin w) {t : Fin w} (ht : t ≠ 0) (cs : List (Cell w)) :
    ((divideStage a src t ht).out cs).length = cs.length := by
  simp [divideStage, Transducer.leftStage]

theorem divideStage_time (a : ℕ) (src : Fin w) {t : Fin w} (ht : t ≠ 0) (cs : List (Cell w)) :
    (divideStage a src t ht).time cs = Transducer.stageTime w (2 * a + 2) cs.length := rfl

/-- The register receives the sign of `num t`; the tape is unchanged. -/
def signStage (t : Fin w) : Stage w :=
  (lastBit t).rightStage id (fun _ => rfl) (fun _ _ => rfl)

theorem signStage_out (t : Fin w) (cs : List (Cell w)) : (signStage t).out cs = cs :=
  (lastBit_run t false cs).1

theorem signStage_bit (t : Fin w) {cs : List (Cell w)} (hcs : cs ≠ []) :
    (signStage t).bit cs = decide (num t cs < 0) := by
  obtain ⟨xs, z, rfl⟩ := exists_append_singleton hcs
  show ((lastBit t).run false (xs ++ [z])).1 = _
  rw [(lastBit_run t false _).2, num, track_append]
  simp [sval_append_singleton_neg_iff]

theorem signStage_time (t : Fin w) (cs : List (Cell w)) :
    (signStage t).time cs = Transducer.stageTime w 2 cs.length := rfl

/-- The register tells whether `num t = 0`; the tape is unchanged. -/
def zeroStage (t : Fin w) : Stage w :=
  (anyBit t).rightStage (fun s => !s) (fun _ => rfl) (fun _ _ => rfl)

theorem zeroStage_out (t : Fin w) (cs : List (Cell w)) : (zeroStage t).out cs = cs :=
  (anyBit_run t false cs).1

theorem zeroStage_bit (t : Fin w) (cs : List (Cell w)) :
    (zeroStage t).bit cs = decide (num t cs = 0) := by
  show (!((anyBit t).run false cs).1) = _
  have key : (track t cs).any id = false ↔ sval (track t cs) = 0 := by
    rw [sval_eq_zero_iff, List.any_eq_false]; simp
  rw [(anyBit_run t false cs).2, num]
  cases hb : (track t cs).any id
  · simp [key.1 hb]
  · have : sval (track t cs) ≠ 0 := fun h => by simp [key.2 h] at hb
    simp [this]

theorem zeroStage_time (t : Fin w) (cs : List (Cell w)) :
    (zeroStage t).time cs = Transducer.stageTime w 2 cs.length := rfl

/-- The last cell repeated, unmarked: every track keeps its value with one more cell. -/
def signExtend (c : Cell w) : Cell w := Function.update c 0 false

def extendProg (w : ℕ) [NeZero w] : Prog :=
  .seq (moveL w) (.seq (decodeR w fun bs =>
    .seq (pushs (Cell.dec w bs).enc) (.seq (moveR w)
      (.seq (pushs (signExtend (Cell.dec w bs)).enc) (moveR w)))) (setBit false))

/-- Append one cell that extends the sign of every track. Constant time. -/
def extendStage : Stage w where
  prog := extendProg w
  out cs := cs ++ (cs.getLast?.map signExtend).toList
  bit _ := false
  time _ := 8 * w + 3
  marked cs := by
    rintro ⟨m, u, rfl, hm, hu⟩
    refine ⟨m, u ++ (((m :: u).getLast?).map signExtend).toList, rfl, hm, fun c hc => ?_⟩
    simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hc
    rcases hc with hc | ⟨x, -, rfl⟩
    · exact hu c hc
    · simp [signExtend]
  reach cs E := by
    rintro ⟨m, u, e, -⟩
    obtain ⟨xs, z, rfl⟩ := exists_append_singleton (l := cs) (by simp [e])
    simp only [List.getLast?_concat, Option.map_some, Option.toList_some]
    have h₁ : Reach (moveL w) (rest (xs ++ [z]) E) [] (At (rest xs E) (z.enc ++ [])) w := by
      have := reach_moveL' (l := z.enc.reverse) (n := w) (by simp) (rest xs E) []
      simpa [rest, List.append_assoc] using this
    have h₂ : Reach (pushs (signExtend z).enc) (z.enc.reverse ++ rest xs E) []
        (At (z.enc.reverse ++ rest xs E) ((signExtend z).enc ++ [])) w := by
      simpa using reach_pushs (signExtend z).enc (z.enc.reverse ++ rest xs E) []
    have h₃ : Reach (decodeR w fun bs =>
        .seq (pushs (Cell.dec w bs).enc) (.seq (moveR w)
          (.seq (pushs (signExtend (Cell.dec w bs)).enc) (moveR w))))
        (rest xs E) (z.enc ++ []) (At (rest (xs ++ [z] ++ [signExtend z]) E) []) (3 * w + 4 * w) := by
      refine reach_decodeR' (Cell.length_enc z) ?_
      rw [Cell.dec_enc]
      refine (Reach.mono (c' := w) (reach_pushs z.enc (rest xs E) []) (fun _ h => h) (by simp)).seq
        ((reach_moveR' (Cell.length_enc z) _ _).seq (h₂.seq ?_)) |>.mono (fun _ h => h) (by ring)
      have := reach_moveR' (Cell.length_enc (signExtend z)) (z.enc.reverse ++ rest xs E) []
      exact this.mono (fun t h => by simpa [rest, List.append_assoc] using h) rfl
    exact (h₁.seq (h₃.seq (reach_setBit false _ []))).mono (fun _ h => h) (by ring)

theorem extendStage_num {cs : List (Cell w)} (hcs : cs ≠ []) {j : Fin w} (hj : j ≠ 0) :
    num j ((extendStage : Stage w).out cs) = num j cs := by
  obtain ⟨xs, z, rfl⟩ := exists_append_singleton hcs
  show num j (xs ++ [z] ++ ((xs ++ [z]).getLast?.map signExtend).toList) = _
  simp only [List.getLast?_concat, Option.map_some, Option.toList_some, num, track_append,
    track_cons, track_nil, signExtend, Function.update_of_ne hj]
  exact sval_sign_extend _ _

theorem extendStage_length (cs : List (Cell w)) (hcs : cs ≠ []) :
    ((extendStage : Stage w).out cs).length = cs.length + 1 := by
  obtain ⟨xs, z, rfl⟩ := exists_append_singleton hcs
  show (xs ++ [z] ++ ((xs ++ [z]).getLast?.map signExtend).toList).length = _
  simp

end ops

/-! ## Composite operations -/

theorem ceil_div_eq (R : ℤ) {a : ℕ} (ha : 0 < a) : ⌈(R : ℚ) / a⌉ = (R + (a - 1)) / a := by
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have e := Int.mul_ediv_add_emod (R + (a - 1)) a
  have h₀ := Int.emod_nonneg (R + (a - 1)) ha'.ne'
  have h₁ := Int.emod_lt_of_pos (R + (a - 1)) ha'
  set z := (R + (a - 1)) / a
  have k₁ : (a : ℤ) * z - a < R := by linarith
  have k₂ : R ≤ (a : ℤ) * z := by linarith
  rw [Int.ceil_eq_iff, lt_div_iff₀ haq, div_le_iff₀ haq]
  constructor
  · have : (((a : ℤ) * z - a : ℤ) : ℚ) < R := by exact_mod_cast k₁
    push_cast at this; linarith
  · have : (R : ℚ) ≤ ((a * z : ℤ) : ℚ) := by exact_mod_cast k₂
    push_cast at this; linarith

theorem sum_two {w : ℕ} {i j : Fin w} (h : i ≠ j) (α β : ℤ) (v : Fin w → ℤ) :
    ∑ k, (if k = i then α else if k = j then β else 0) * v k = α * v i + β * v j := by
  rw [Fintype.sum_eq_add i j h (fun k hk => by simp [hk.1, hk.2])]
  simp [h.symm]

section composite
variable {w : ℕ} [NeZero w]

/-- The value of a fixed affine map at the numbers on the tape. -/
def affVal (coef : Fin w → ℤ) (d : ℤ) (cs : List (Cell w)) : ℤ := d + ∑ j, coef j * num j cs

/-- `x` is representable in two's complement with `n` bits. -/
def InRange (n : ℕ) (x : ℤ) : Prop := -2 ^ (n - 1) ≤ x ∧ x < 2 ^ (n - 1)

theorem affineStage_affVal (coef : Fin w → ℤ) (d : ℤ) {t : Fin w} (ht : t ≠ 0)
    {cs : List (Cell w)} (hcs : cs ≠ []) (hR : InRange cs.length (affVal coef d cs)) :
    num t ((affineStage coef d t ht).out cs) = affVal coef d cs :=
  affineStage_num coef d ht cs hcs hR

theorem ne_nil_of_length_eq {α β : Type*} {l : List α} {l' : List β} (h : l'.length = l.length)
    (hl : l ≠ []) : l' ≠ [] := by
  rintro rfl; exact hl (List.eq_nil_of_length_eq_zero (by simpa using h.symm))

/-- `t := ⌊(d + ∑ coef j * num j) / a⌋`; the register tells whether the division is exact. -/
def floorStage (coef : Fin w → ℤ) (d : ℤ) (a : ℕ) (t : Fin w) (ht : t ≠ 0) : Stage w :=
  (affineStage coef d t ht).seq (divideStage a t t ht)

theorem floorStage_spec (coef : Fin w → ℤ) (d : ℤ) {a : ℕ} (ha : 0 < a) {t : Fin w} (ht : t ≠ 0)
    {cs : List (Cell w)} (hcs : cs ≠ []) (hR : InRange cs.length (affVal coef d cs)) :
    num t ((floorStage coef d a t ht).out cs) = ⌊(affVal coef d cs : ℚ) / a⌋ ∧
    (floorStage coef d a t ht).bit cs = decide (affVal coef d cs % a = 0) ∧
    (∀ j, j ≠ t → track j ((floorStage coef d a t ht).out cs) = track j cs) ∧
    ((floorStage coef d a t ht).out cs).length = cs.length := by
  have hl := affineStage_length coef d ht cs
  have hne := ne_nil_of_length_eq hl hcs
  have hv := affineStage_affVal coef d ht hcs hR
  obtain ⟨h₁, h₂⟩ := divideStage_num ha t ht hne
  refine ⟨?_, ?_, fun j hj => ?_, ?_⟩
  · show num t ((divideStage a t t ht).out _) = _
    rw [h₁, hv, Rat.floor_intCast_div_natCast]
  · show (divideStage a t t ht).bit _ = _
    rw [h₂, hv]
  · show track j ((divideStage a t t ht).out _) = _
    rw [divideStage_track ha t ht hne hj, affineStage_track coef d ht cs hj]
  · show ((divideStage a t t ht).out _).length = _
    rw [divideStage_length, hl]

/-- `t := ⌈(d + ∑ coef j * num j) / a⌉`. -/
def ceilStage (coef : Fin w → ℤ) (d : ℤ) (a : ℕ) (t : Fin w) (ht : t ≠ 0) : Stage w :=
  floorStage coef (d + (a - 1)) a t ht

theorem ceilStage_spec (coef : Fin w → ℤ) (d : ℤ) {a : ℕ} (ha : 0 < a) {t : Fin w} (ht : t ≠ 0)
    {cs : List (Cell w)} (hcs : cs ≠ []) (hR : InRange cs.length (affVal coef d cs + (a - 1))) :
    num t ((ceilStage coef d a t ht).out cs) = ⌈(affVal coef d cs : ℚ) / a⌉ ∧
    (∀ j, j ≠ t → track j ((ceilStage coef d a t ht).out cs) = track j cs) ∧
    ((ceilStage coef d a t ht).out cs).length = cs.length := by
  have e : affVal coef (d + (a - 1)) cs = affVal coef d cs + (a - 1) := by simp only [affVal]; ring
  obtain ⟨h₁, -, h₃, h₄⟩ := floorStage_spec coef (d + (a - 1)) ha ht hcs (e ▸ hR)
  refine ⟨?_, h₃, h₄⟩
  rw [show ceilStage coef d a t ht = floorStage coef (d + (a - 1)) a t ht from rfl, h₁, e,
    Rat.floor_intCast_div_natCast, ceil_div_eq _ ha]

/-- Coefficients of `num i - a * num j`. -/
def subMul (i j : Fin w) (a : ℕ) : Fin w → ℤ := fun k => if k = i then 1 else if k = j then -(a : ℤ) else 0

/-- `q := ⌊num src / a⌋` and `r := num src mod a` (nonnegative remainder). -/
def modStage (a : ℕ) (src q r : Fin w) (hq : q ≠ 0) (hr : r ≠ 0) : Stage w :=
  (divideStage a src q hq).seq (affineStage (subMul src q a) 0 r hr)

theorem modStage_spec {a : ℕ} (ha : 0 < a) {src q r : Fin w} (hq : q ≠ 0) (hr : r ≠ 0)
    (hsq : src ≠ q) {cs : List (Cell w)} (hcs : cs ≠ []) (hA : a ≤ 2 ^ (cs.length - 1)) :
    num r ((modStage a src q r hq hr).out cs) = num src cs % a ∧
    (r ≠ q → num q ((modStage a src q r hq hr).out cs) = num src cs / a) ∧
    (∀ j, j ≠ q → j ≠ r → track j ((modStage a src q r hq hr).out cs) = track j cs) ∧
    ((modStage a src q r hq hr).out cs).length = cs.length := by
  obtain ⟨hquo, -⟩ := divideStage_num ha src hq hcs
  have hsrc : num src ((divideStage a src q hq).out cs) = num src cs := by
    simp only [num, divideStage_track ha src hq hcs hsq]
  set cs₁ := (divideStage a src q hq).out cs
  have hl : cs₁.length = cs.length := divideStage_length a src hq cs
  have hne := ne_nil_of_length_eq hl hcs
  have hv : affVal (subMul src q a) 0 cs₁ = num src cs % a := by
    simp only [affVal, subMul, sum_two hsq, hsrc, hquo, Int.emod_def]; ring
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hR : InRange cs₁.length (affVal (subMul src q a) 0 cs₁) := by
    rw [hv, hl]
    have := Int.emod_nonneg (num src cs) ha'.ne'
    have := Int.emod_lt_of_pos (num src cs) ha'
    have : (a : ℤ) ≤ 2 ^ (cs.length - 1) := by exact_mod_cast hA
    constructor <;> linarith [pow_pos (two_pos (α := ℤ)) (cs.length - 1)]
  refine ⟨?_, fun hrq => ?_, fun j hjq hjr => ?_, ?_⟩
  · show num r ((affineStage _ 0 r hr).out cs₁) = _
    rw [affineStage_affVal _ 0 hr hne hR, hv]
  · show num q ((affineStage _ 0 r hr).out cs₁) = _
    rw [num, affineStage_track _ 0 hr cs₁ (Ne.symm hrq)]; exact hquo
  · show track j ((affineStage _ 0 r hr).out cs₁) = _
    rw [affineStage_track _ 0 hr cs₁ hjr, divideStage_track ha src hq hcs hjq]
  · show ((affineStage _ 0 r hr).out cs₁).length = _
    rw [affineStage_length, hl]

/-- The register receives `decide (d + ∑ coef j * num j < 0)`, through the scratch track `u`. -/
def negStage (coef : Fin w → ℤ) (d : ℤ) (u : Fin w) (hu : u ≠ 0) : Stage w :=
  (affineStage coef d u hu).seq (signStage u)

theorem negStage_bit (coef : Fin w → ℤ) (d : ℤ) {u : Fin w} (hu : u ≠ 0) {cs : List (Cell w)}
    (hcs : cs ≠ []) (hR : InRange cs.length (affVal coef d cs)) :
    (negStage coef d u hu).bit cs = decide (affVal coef d cs < 0) := by
  have hne := ne_nil_of_length_eq (affineStage_length coef d hu cs) hcs
  show (signStage u).bit _ = _
  rw [signStage_bit u hne, affineStage_affVal coef d hu hcs hR]

/-- The register receives `decide (d + ∑ coef j * num j = 0)`, through the scratch track `u`. -/
def eqZeroStage (coef : Fin w → ℤ) (d : ℤ) (u : Fin w) (hu : u ≠ 0) : Stage w :=
  (affineStage coef d u hu).seq (zeroStage u)

theorem eqZeroStage_bit (coef : Fin w → ℤ) (d : ℤ) {u : Fin w} (hu : u ≠ 0) {cs : List (Cell w)}
    (hcs : cs ≠ []) (hR : InRange cs.length (affVal coef d cs)) :
    (eqZeroStage coef d u hu).bit cs = decide (affVal coef d cs = 0) := by
  show (zeroStage u).bit _ = _
  rw [zeroStage_bit u, affineStage_affVal coef d hu hcs hR]

/-- Comparison: the register receives `decide (num y < num x)`. -/
def ltStage (x y u : Fin w) (hu : u ≠ 0) : Stage w := negStage (subMul y x 1) 0 u hu

theorem ltStage_bit {x y u : Fin w} (hxy : x ≠ y) (hu : u ≠ 0) {cs : List (Cell w)} (hcs : cs ≠ [])
    (hR : InRange cs.length (num y cs - num x cs)) :
    (ltStage x y u hu).bit cs = decide (num y cs < num x cs) := by
  have e : affVal (subMul y x 1) 0 cs = num y cs - num x cs := by
    simp only [affVal, subMul, sum_two (Ne.symm hxy)]; push_cast; ring
  rw [ltStage, negStage_bit _ 0 hu hcs (e ▸ hR), e]
  simp only [sub_neg]

end composite

/-! ## Linear time

Every stage on `n ≥ 1` cells takes at most `C * n` bit steps, with `C` determined by the number of
tracks and the fixed coefficients. -/

section time
variable {w : ℕ} [NeZero w] {cs : List (Cell w)}

omit [NeZero w] in
theorem one_le_length (hcs : cs ≠ []) : 1 ≤ cs.length := List.length_pos_of_ne_nil hcs

theorem affineStage_time_le (coef : Fin w → ℤ) (d : ℤ) {t : Fin w} (ht : t ≠ 0) (hcs : cs ≠ []) :
    (affineStage coef d t ht).time cs ≤ (36 * affBound coef d + 11 * w + 24) * cs.length := by
  rw [affineStage_time]
  refine (Transducer.stageTime_le (one_le_length hcs)).trans (Nat.mul_le_mul_right _ ?_)
  omega

theorem divideStage_time_le (a : ℕ) (src : Fin w) {t : Fin w} (ht : t ≠ 0) (hcs : cs ≠ []) :
    (divideStage a src t ht).time cs ≤ (36 * a + 11 * w + 42) * cs.length := by
  rw [divideStage_time]
  refine (Transducer.stageTime_le (one_le_length hcs)).trans (Nat.mul_le_mul_right _ ?_)
  omega

theorem signStage_time_le (t : Fin w) (hcs : cs ≠ []) :
    (signStage t).time cs ≤ (11 * w + 42) * cs.length := by
  rw [signStage_time]
  exact (Transducer.stageTime_le (one_le_length hcs)).trans (le_of_eq (by ring))

theorem zeroStage_time_le (t : Fin w) (hcs : cs ≠ []) :
    (zeroStage t).time cs ≤ (11 * w + 42) * cs.length := by
  rw [zeroStage_time]
  exact (Transducer.stageTime_le (one_le_length hcs)).trans (le_of_eq (by ring))

theorem floorStage_time_le (coef : Fin w → ℤ) (d : ℤ) (a : ℕ) {t : Fin w} (ht : t ≠ 0)
    (hcs : cs ≠ []) :
    (floorStage coef d a t ht).time cs ≤
      (36 * affBound coef d + 36 * a + 22 * w + 66) * cs.length := by
  have hl := affineStage_length coef d ht cs
  have h₁ := affineStage_time_le coef d ht hcs
  have h₂ := divideStage_time_le a t ht (ne_nil_of_length_eq hl hcs)
  rw [hl] at h₂
  show (affineStage coef d t ht).time cs + (divideStage a t t ht).time _ ≤ _
  nlinarith

theorem modStage_time_le (a : ℕ) (src : Fin w) {q r : Fin w} (hq : q ≠ 0) (hr : r ≠ 0)
    (hcs : cs ≠ []) :
    (modStage a src q r hq hr).time cs ≤
      (36 * affBound (subMul src q a) 0 + 36 * a + 22 * w + 66) * cs.length := by
  have hl := divideStage_length a src hq cs
  have h₁ := divideStage_time_le a src hq hcs
  have h₂ := affineStage_time_le (subMul src q a) 0 hr (ne_nil_of_length_eq hl hcs)
  rw [hl] at h₂
  show (divideStage a src q hq).time cs + (affineStage _ 0 r hr).time _ ≤ _
  nlinarith

theorem negStage_time_le (coef : Fin w → ℤ) (d : ℤ) {u : Fin w} (hu : u ≠ 0) (hcs : cs ≠ []) :
    (negStage coef d u hu).time cs ≤ (36 * affBound coef d + 22 * w + 66) * cs.length := by
  have hl := affineStage_length coef d hu cs
  have h₁ := affineStage_time_le coef d hu hcs
  have h₂ := signStage_time_le u (ne_nil_of_length_eq hl hcs)
  rw [hl] at h₂
  show (affineStage coef d u hu).time cs + (signStage u).time _ ≤ _
  nlinarith

theorem eqZeroStage_time_le (coef : Fin w → ℤ) (d : ℤ) {u : Fin w} (hu : u ≠ 0) (hcs : cs ≠ []) :
    (eqZeroStage coef d u hu).time cs ≤ (36 * affBound coef d + 22 * w + 66) * cs.length := by
  have hl := affineStage_length coef d hu cs
  have h₁ := affineStage_time_le coef d hu hcs
  have h₂ := zeroStage_time_le u (ne_nil_of_length_eq hl hcs)
  rw [hl] at h₂
  show (affineStage coef d u hu).time cs + (zeroStage u).time _ ≤ _
  nlinarith

omit [NeZero w] in
/-- The tape at rest holds `w` bits per cell. -/
theorem length_rest (cs : List (Cell w)) (E : List Bool) :
    (rest cs E).length = w * cs.length + E.length := by
  simp [rest_eq]

end time

/-! ## Writing numbers on tracks -/

/-- The `n` low bits of `v` in two's complement, least significant first. -/
def tcBits : ℕ → ℤ → List Bool
  | 0, _ => []
  | n + 1, v => decide (v % 2 = 1) :: tcBits n (v / 2)

@[simp] theorem length_tcBits (n : ℕ) (v : ℤ) : (tcBits n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [tcBits, ih]

theorem uval_tcBits (n : ℕ) (v : ℤ) : (uval (tcBits n v) : ℤ) + 2 ^ n * (v / 2 ^ n) = v := by
  induction n generalizing v with
  | zero => simp [tcBits]
  | succ n ih =>
    have h := ih (v / 2)
    rw [Int.ediv_ediv_of_nonneg (by norm_num), show (2 : ℤ) * 2 ^ n = 2 ^ (n + 1) by ring] at h
    simp only [tcBits, uval_cons]
    push_cast
    rw [toNat_decide_emod_two]
    have e := Int.emod_add_mul_ediv v 2
    linear_combination 2 * h + e

theorem sval_tcBits {n : ℕ} (hn : 0 < n) {v : ℤ} (h : InRange n v) : sval (tcBits n v) = v := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm := sval_modEq (tcBits (n + 1) v)
  rw [length_tcBits] at hm
  refine eq_of_modEq_of_range (hm.trans ?_) ?_ (by simpa [InRange] using h)
  · rw [Int.modEq_iff_dvd]
    have := uval_tcBits (n + 1) v
    exact ⟨v / 2 ^ (n + 1), by linarith⟩
  · have := sval_mem_range (l := tcBits (n + 1) v) (by cases n <;> simp [tcBits])
    simpa using this

/-- A tape of `n` cells with track `0` marking the first cell and track `j + 1` holding `v j`. -/
def layout {k : ℕ} (n : ℕ) (v : Fin k → ℤ) : List (Cell (k + 1)) :=
  List.ofFn fun i : Fin n => Fin.cases (decide (i.val = 0)) fun j => (tcBits n (v j)).getD i false

section layout
variable {k : ℕ} (n : ℕ) (v : Fin k → ℤ)

@[simp] theorem length_layout : (layout n v).length = n := List.length_ofFn

theorem track_layout (j : Fin k) : track j.succ (layout n v) = tcBits n (v j) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [layout, track, List.getD_eq_getElem?_getD]

theorem marked_layout (hn : 0 < n) : Marked (layout n v) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨_, _, List.ofFn_succ, by simp, fun c hc => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
  simp

theorem num_layout (hn : 0 < n) (j : Fin k) (h : InRange n (v j)) : num j.succ (layout n v) = v j := by
  rw [num, track_layout, sval_tcBits hn h]

end layout

/-! ## Entry and examples -/

/-- An input written as the bits of `cs`, with the head on its first bit, reaches the rest
position in one forward scan. -/
theorem runs_toRest {w : ℕ} (cs : List (Cell w)) (E : List Bool) (b : Bool) (ω : Stream) :
    Runs (.scan (.step .right)) ⟨E, physR cs, b⟩ ω ⟨rest cs E, [], b⟩ 0
      (2 * (w * cs.length) + 1) := by
  rw [rest_eq, ← length_physR]
  exact scan_right _ _ _ _

-- Tracks: `0` marker, `1` and `2` inputs, `3` result.
example : num 3 ((affineStage ![0, 1, 1, 0] 0 3 (by decide)).out (layout 4 ![3, -5, 0])) = -2 := by
  decide
-- `5 + 5` does not fit in four bits and is only correct modulo `16`.
example : num 3 ((affineStage ![0, 1, 1, 0] 0 3 (by decide)).out (layout 4 ![5, 5, 0])) = -6 := by
  decide
example : num 3 ((affineStage ![0, 2, -3, 0] 1 3 (by decide)).out (layout 6 ![4, 5, 0])) = -6 := by
  decide
example : num 3 ((floorStage ![0, 1, 0, 0] 0 3 3 (by decide)).out (layout 5 ![-7, 0, 0])) = -3 := by
  decide
example : (floorStage ![0, 1, 0, 0] 0 3 3 (by decide)).bit (layout 5 ![-7, 0, 0]) = false := by
  decide
example : num 3 ((ceilStage ![0, 1, 0, 0] 0 3 3 (by decide)).out (layout 5 ![-7, 0, 0])) = -2 := by
  decide
example : num 3 ((modStage 3 1 2 3 (by decide) (by decide)).out (layout 5 ![-7, 0, 0])) = 2 := by
  decide
-- One cell holds only `-1` and `0`.
example : num 1 ((divideStage 1 1 1 (by decide)).out (layout 1 ![-1, 0, 0])) = -1 := by decide
example : (ltStage 1 2 3 (by decide)).bit (layout 4 ![2, -3, 0]) = true := by decide
example : (ltStage 1 2 3 (by decide)).bit (layout 4 ![2, 2, 0]) = false := by decide
example : (eqZeroStage ![0, 1, -1, 0] 0 3 (by decide)).bit (layout 4 ![-3, -3, 0]) = true := by
  decide
example : num 1 (extendStage.out (layout 2 ![-1, 1, 0])) = -1 := by decide
example : (extendStage.out (layout 2 ![-1, 1, 0])).length = 3 := by decide

end LinearFiber.Arithmetic
