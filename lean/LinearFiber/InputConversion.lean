module

public import LinearFiber.InputEncoding

/-!
# Converting ordinary binary input to the internal track layout

This module analyzes the cost of converting the ordinary signed binary tuple encoding
`InputEncoding.ordTuple b` (placed on the right stack at `ordInput b = ⟨[], ordTuple b, false⟩`)
into the parallel-track layouts `Bounded.prepInput A b` and `Main.mainInput A b` within the
existing single-tape bit machine `LinearFiber.Cost.Prog`.

## Summary of proved results

1. **Decoding of the ordinary encoding.** `decodeFrame` and `decodeTuple` explicitly decode
   `ordTuple b` back to `b` for every `k` and `b : Fin k → ℤ`, including empty tuples, zero and
   negative integers (`decodeTuple_ordTuple`).
2. **Head-position obstruction for `prepInput` and `mainInput` (`k ≥ 1`).** In `Cost.Prog`, the
   only loop constructor `.scan` terminates solely when the right stack is empty
   (`runs_scan_right_nil`). Consequently, every fixed program `p` either finishes in at most
   `progSize p` steps or ends with `t.right.length ≤ progSize p` (`runs_size_or_right_le`).
   For `k ≥ 1`, this rules out any fixed `Cost.Prog` that transforms `ordInput b` into
   `Bounded.prepInput A b` or `Main.mainInput A b` in any time bound (`no_prog_to_prepInput`,
   `no_prog_to_mainInput`). For `k = 0`, `inputLen b = 1` is constant and direct conversion runs
   in constant time (`prepZeroProg_runs`, `mainZeroProg_runs`).
3. **At-rest conversion for preparation.** `prepRestProg_runs` produces the sign-extended
   input cells with cleared work tracks and an empty right stack in quadratic time.
   `ordinaryPrepare_quadratic` includes the subsequent preparation stage.
   `ordinaryPrepare_linear` gives a linear bound for one row.
4. **Auxiliary input.** `mainRestProg_runs` builds the full padded layout with the length
   marker. It uses a spare track initialized to `2^L` to count the extensions by halving.
   `ordinaryAux_quadratic` includes the auxiliary stage. Both bounds are quadratic.
   General linear bounds for the at-rest layouts remain open.
-/

@[expose] public section

open Matrix

namespace LinearFiber.InputConversion

open Cost Arithmetic InputEncoding

/-! ## Section 1: Explicit decoding of the ordinary tuple encoding -/

/-- The initial machine tape holding the ordinary binary encoding of `b` on the right stack. -/
def ordInput {k : ℕ} (b : Fin k → ℤ) : Tape := ⟨[], ordTuple b, false⟩

/-- Decode one self-delimiting frame, returning the payload and the remaining suffix. -/
def decodeFrame : List Bool → Option (List Bool × List Bool)
  | false :: false :: rest => some ([], rest)
  | true :: x :: rest =>
    match decodeFrame rest with
    | some (xs, rem) => some (x :: xs, rem)
    | none => none
  | _ => none

theorem decodeFrame_frame (l r : List Bool) :
    decodeFrame (frame l ++ r) = some (l, r) := by
  induction l with
  | nil => simp [frame_nil, decodeFrame]
  | cons x l ih => simp [frame_cons, decodeFrame, ih]

/-- Decode `k` framed signed binary integers and return the remaining suffix. -/
def decodeTupleAux : (k : ℕ) → List Bool → Option ((Fin k → ℤ) × List Bool)
  | 0, r => some (fun i => i.elim0, r)
  | k + 1, r =>
    match decodeFrame r with
    | none => none
    | some (bits, rem) =>
      match decodeTupleAux k rem with
      | none => none
      | some (tail, rem') => some (Fin.cons (ordVal bits) tail, rem')

/-- Decode a complete ordinary tuple encoding of `k` integers. -/
def decodeTuple (k : ℕ) (r : List Bool) : Option (Fin k → ℤ) :=
  match decodeTupleAux k r with
  | some (b, []) => some b
  | _ => none

theorem decodeTupleAux_ordTuple : ∀ {k : ℕ} (b : Fin k → ℤ) (r : List Bool),
    decodeTupleAux k (ordTuple b ++ r) = some (b, r)
  | 0, b, r => by
    simp only [ordTuple_zero, List.nil_append, decodeTupleAux, Option.some.injEq, Prod.mk.injEq,
      and_true]
    funext i
    exact i.elim0
  | k + 1, b, r => by
    simp only [ordTuple, List.append_assoc, decodeTupleAux, decodeFrame_frame,
      decodeTupleAux_ordTuple, ordVal_ordBits, Option.some.injEq, Prod.mk.injEq, and_true]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem decodeTuple_ordTuple {k : ℕ} (b : Fin k → ℤ) :
    decodeTuple k (ordTuple b) = some b := by
  unfold decodeTuple
  have h := decodeTupleAux_ordTuple b []
  rw [List.append_nil] at h
  rw [h]

/-! ## Section 2: Head-position obstruction in `Cost.Prog` -/

/-- Upper bound on the number of steps of any scan-free execution path of `p`. -/
def progSize : Prog → ℕ
  | .skip => 0
  | .step _ => 1
  | .draw => 1
  | .seq p q => progSize p + progSize q
  | .branch p q => max (progSize p) (progSize q) + 1
  | .scan _ => 1

theorem Op.right_length_le (op : Op) (s : Tape) :
    (op.apply s).right.length ≤ s.right.length + 1 := by
  obtain ⟨l, r, b⟩ := s
  cases op <;> cases l <;> cases r <;> simp [Op.apply] <;> omega

theorem runs_right_length_le_add {p : Prog} {s t : Tape} {ω : Stream} {n c : ℕ}
    (h : Runs p s ω t n c) : t.right.length ≤ s.right.length + c := by
  induction h with
  | skip => omega
  | step => exact Op.right_length_le _ _
  | draw => simp
  | seq _ _ ih₁ ih₂ => omega
  | branch _ ih => omega
  | done => omega
  | more _ _ _ ih₁ ih₂ => omega

/-- Every terminating `.scan` loop leaves the right stack empty. -/
theorem runs_scan_right_nil {body : Prog} {s t : Tape} {ω : Stream} {n c : ℕ}
    (h : Runs (.scan body) s ω t n c) : t.right = [] := by
  generalize hp : Prog.scan body = p at h
  induction h with
  | skip | step | draw | seq | branch => cases hp
  | done hr => exact hr
  | more _ _ _ _ ih => exact ih hp

/-- Scan-end dichotomy: every terminating run of a fixed program `p` either finishes in at most
`progSize p` steps or ends with at most `progSize p` bits on the right stack. -/
theorem runs_size_or_right_le {p : Prog} {s t : Tape} {ω : Stream} {n c : ℕ}
    (h : Runs p s ω t n c) : c ≤ progSize p ∨ t.right.length ≤ progSize p := by
  induction h with
  | skip => left; simp [progSize]
  | step => left; simp [progSize]
  | draw => left; simp [progSize]
  | branch _ ih =>
    rcases ih with h | h
    · left; split_ifs at h <;> simp [progSize] <;> omega
    · right; split_ifs at h <;> simp [progSize] <;> omega
  | seq _ hq ih₁ ih₂ =>
    rcases ih₂ with h₂ | h₂
    · rcases ih₁ with h₁ | h₁
      · left; simp [progSize]; omega
      · right
        have hr := runs_right_length_le_add hq
        simp [progSize]; omega
    · right; simp [progSize]; omega
  | done hr =>
    right; simp [hr, progSize]
  | more _ _ htail _ _ =>
    right
    rw [runs_scan_right_nil htail]
    simp [progSize]

/-- A tuple whose `inputLen` is at least `n`, provided `k ≥ 1`. -/
def largeTuple (k n : ℕ) : Fin k → ℤ :=
  fun i => if i.val = 0 then (2 : ℤ) ^ n else 0

theorem n_le_inputLen_largeTuple {k : ℕ} (hk : 0 < k) (n : ℕ) :
    n ≤ inputLen (largeTuple k n) := by
  have h1 : intLen (largeTuple k n ⟨0, hk⟩) ≤ inputLen (largeTuple k n) :=
    intLen_le_inputLen _ _
  have h2 : largeTuple k n ⟨0, hk⟩ = (2 : ℤ) ^ n := by simp [largeTuple]
  rw [h2] at h1
  have h3 : (2 ^ n : ℕ).size = n + 1 := Nat.size_pow
  have h4 : ((2 : ℤ) ^ n).natAbs = 2 ^ n := by simp
  unfold intLen at h1
  rw [h4, h3] at h1
  omega

/-- No fixed `Cost.Prog` can transform `ordInput b` into `Bounded.prepInput A b` for all `b`
when `k ≥ 1`, in any time bound (even with arbitrary random bits). -/
theorem no_prog_to_prepInput {k m : ℕ} (hk : 0 < k) (A : Matrix (Fin k) (Fin m) ℤ) :
    ¬ ∃ p : Prog, ∀ (b : Fin k → ℤ) (ω : Stream), ∃ n c,
      Runs p (ordInput b) ω (Bounded.prepInput A b) n c := by
  rintro ⟨p, hp⟩
  let b := largeTuple k (progSize p + 1)
  obtain ⟨n, c, hr⟩ := hp b (fun _ => false)
  have hL : progSize p + 1 ≤ inputLen b := n_le_inputLen_largeTuple hk (progSize p + 1)
  have hW : 7 ≤ Prepare.W A := by have := le_W A; omega
  have hlen : (Bounded.prepInput A b).right.length = Prepare.W A * inputLen b :=
    length_prepInput A b
  have hord : (ordTuple b).length ≤ 4 * (inputLen b - 1) := (length_ordTuple_bounds b).2
  rcases runs_size_or_right_le hr with hc | hrt
  · have hadd := runs_right_length_le_add hr
    simp only [ordInput] at hadd
    rw [hlen] at hadd
    have hmul : 7 * inputLen b ≤ Prepare.W A * inputLen b := Nat.mul_le_mul_right _ hW
    omega
  · rw [hlen] at hrt
    have hmul : 7 * inputLen b ≤ Prepare.W A * inputLen b := Nat.mul_le_mul_right _ hW
    omega

/-- No fixed `Cost.Prog` can transform `ordInput b` into `Main.mainInput A b` for all `b`
when `k ≥ 1`, in any time bound. -/
theorem no_prog_to_mainInput {k m : ℕ} (hk : 0 < k) (A : Matrix (Fin k) (Fin m) ℤ) :
    ¬ ∃ p : Prog, ∀ (b : Fin k → ℤ) (ω : Stream), ∃ n c,
      Runs p (ordInput b) ω (Main.mainInput A b) n c := by
  rintro ⟨p, hp⟩
  let b := largeTuple k (progSize p + 1)
  obtain ⟨n, c, hr⟩ := hp b (fun _ => false)
  have hL : progSize p + 1 ≤ inputLen b := n_le_inputLen_largeTuple hk (progSize p + 1)
  have hW : 7 ≤ Prepare.W (Main.auxMat A) := by have := le_W_auxMat A; omega
  have hP : 1 ≤ Main.padConst A := one_le_padConst A
  have hlen : (Main.mainInput A b).right.length =
      Prepare.W (Main.auxMat A) * (Main.padConst A * inputLen b) := length_mainInput A b
  have hord : (ordTuple b).length ≤ 4 * (inputLen b - 1) := (length_ordTuple_bounds b).2
  have hmul : 7 * inputLen b ≤ Prepare.W (Main.auxMat A) * (Main.padConst A * inputLen b) :=
    calc 7 * inputLen b ≤ 7 * (Main.padConst A * inputLen b) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hP)
      _ ≤ Prepare.W (Main.auxMat A) * (Main.padConst A * inputLen b) :=
          Nat.mul_le_mul_right _ hW
  rcases runs_size_or_right_le hr with hc | hrt
  · have hadd := runs_right_length_le_add hr
    simp only [ordInput] at hadd
    rw [hlen] at hadd
    omega
  · rw [hlen] at hrt
    omega

/-- No fixed `Cost.Prog` can transform `ordInput b` into `InputEncoding.mainTape A b` for all `b`
when `k ≥ 1`. -/
theorem no_prog_to_mainTape {k m : ℕ} (hk : 0 < k) (A : Matrix (Fin k) (Fin m) ℤ) :
    ¬ ∃ p : Prog, ∀ (b : Fin k → ℤ) (ω : Stream), ∃ n c,
      Runs p (ordInput b) ω (mainTape A b) n c := by
  cases hc : Cone.fiberTrivial A
  · simpa [mainTape, hc] using no_prog_to_mainInput hk A
  · simpa [mainTape, hc] using no_prog_to_prepInput hk A

/-! ## Section 3: The `k = 0` case (direct constant-time conversion) -/

section ZeroRows

variable {m : ℕ} (A : Matrix (Fin 0) (Fin m) ℤ)

/-- For `k = 0`, `ordInput b = ⟨[], [], false⟩` and `Bounded.prepInput A b` is constant, so a
fixed `pushs` program produces it directly with the head at the left end. -/
noncomputable def prepZeroProg : Prog :=
  .seq (pushs (physR (inputCells A (fun i => i.elim0)))) (setBit false)

theorem prepZeroProg_runs (b : Fin 0 → ℤ) (ω : Stream) :
    Runs (prepZeroProg A) (ordInput b) ω (Bounded.prepInput A b) 0 (Prepare.W A + 3) := by
  have hb : b = fun i => i.elim0 := funext fun i => i.elim0
  subst hb
  have h1 := reach_pushs (physR (inputCells A (fun i => i.elim0))) [] []
  rw [List.append_nil] at h1
  have h2 := reach_setBit false [] (physR (inputCells A (fun i => i.elim0)))
  have h3 := h1.seq h2
  obtain ⟨t, ht, hr⟩ := h3 false ω
  rw [ht] at hr
  have hlen : (physR (inputCells A (fun i => i.elim0))).length = Prepare.W A := by
    simp [inputCells, length_physR, Prepare.length_initTape, inputLen]
  rw [hlen] at hr
  exact hr

/-- For `k = 0`, a fixed `pushs` program also produces `Main.mainInput A b` directly. -/
noncomputable def mainZeroProg : Prog :=
  .seq (pushs (physR (Main.inputTape A (fun i => i.elim0)))) (setBit false)

theorem mainZeroProg_runs (b : Fin 0 → ℤ) (ω : Stream) :
    Runs (mainZeroProg A) (ordInput b) ω (Main.mainInput A b) 0
      (Prepare.W (Main.auxMat A) * Main.padConst A + 3) := by
  have hb : b = fun i => i.elim0 := funext fun i => i.elim0
  subst hb
  have h1 := reach_pushs (physR (Main.inputTape A (fun i => i.elim0))) [] []
  rw [List.append_nil] at h1
  have h2 := reach_setBit false [] (physR (Main.inputTape A (fun i => i.elim0)))
  have h3 := h1.seq h2
  obtain ⟨t, ht, hr⟩ := h3 false ω
  rw [ht] at hr
  have hlen : (physR (Main.inputTape A (fun i => i.elim0))).length =
      Prepare.W (Main.auxMat A) * Main.padConst A := by
    simp [length_physR, Main.length_inputTape, Main.padLen, inputLen]
  rw [hlen] at hr
  exact hr

end ZeroRows

/-! ## Section 4: Two's complement streaming and linear-time parsing -/

/-- Convert little-endian magnitude bits to little-endian two's complement bits using a 2-bit
state `(sign, carry)`: for `sign = false` it is the identity; for `sign = true` with initial
`carry = true` it computes bitwise complement plus one. -/
def tcStream (sign carry : Bool) : List Bool → List Bool
  | [] => []
  | x :: xs => (if sign && !carry then !x else x) :: tcStream sign (carry && !x) xs

theorem length_tcStream (sign carry : Bool) (l : List Bool) :
    (tcStream sign carry l).length = l.length := by
  induction l generalizing carry with
  | nil => rfl
  | cons x xs ih => simp [tcStream, ih]

theorem tcStream_false (l : List Bool) : tcStream false false l = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [tcStream, ih]

theorem uval_tcStream_true_false (l : List Bool) :
    uval (tcStream true false l) + uval l + 1 = 2 ^ l.length := by
  induction l with
  | nil => simp [tcStream]
  | cons x xs ih =>
    cases x <;> simp [tcStream, pow_succ] <;> omega

theorem uval_tcStream_true_true (l : List Bool) :
    uval (tcStream true true l) + uval l = if uval l = 0 then 0 else 2 ^ l.length := by
  induction l with
  | nil => simp [tcStream]
  | cons x xs ih =>
    cases x
    · simp only [tcStream, Bool.not_false, Bool.and_true, uval_cons,
        Bool.toNat_false, zero_add, List.length_cons, pow_succ]
      split_ifs at ih with h0
      · simp [h0] at ih ⊢; omega
      · have hne : 2 * uval xs ≠ 0 := by omega
        simp [hne]; omega
    · have h := uval_tcStream_true_false xs
      simp only [tcStream, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
        uval_cons, Bool.toNat_true, List.length_cons, pow_succ]
      simp; omega

theorem tcBits_eq_of_sval {n : ℕ} {l : List Bool} (hl : l.length = n) (hn : 0 < n) {z : ℤ}
    (hs : sval l = z) : tcBits n z = l := by
  have h1 : sval (tcBits n z) = z := by
    apply sval_tcBits hn
    rw [← hs, ← hl]
    have hm := sval_mem_range (l := l) (by intro h; simp [h] at hl; omega)
    exact hm
  have h2 : uval (tcBits n z) = uval l := by
    have hm1 := sval_modEq (tcBits n z)
    have hm2 := sval_modEq l
    rw [h1] at hm1
    rw [hs] at hm2
    rw [length_tcBits] at hm1
    rw [hl] at hm2
    have hm3 : (uval (tcBits n z) : ℤ) ≡ (uval l : ℤ) [ZMOD 2 ^ n] := hm1.symm.trans hm2
    have hlt1 : ((uval (tcBits n z) : ℕ) : ℤ) < 2 ^ n := by
      exact_mod_cast (by simpa [length_tcBits] using uval_lt (tcBits n z) : uval (tcBits n z) < 2 ^ n)
    have hlt2 : ((uval l : ℕ) : ℤ) < 2 ^ n := by
      exact_mod_cast (by simpa [hl] using uval_lt l : uval l < 2 ^ n)
    have hd : (2 : ℤ) ^ n ∣ (uval l : ℤ) - (uval (tcBits n z) : ℤ) := hm3.dvd
    have heq : (uval l : ℤ) - (uval (tcBits n z) : ℤ) = 0 :=
      Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  -- Equal `uval` and equal length imply equal bit lists.
  clear h1 hs hn
  induction n generalizing l z with
  | zero =>
    cases l with
    | nil => rfl
    | cons _ _ => simp at hl
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons x xs =>
      simp only [tcBits, uval_cons] at h2 ⊢
      have hbit : decide (z % 2 = 1) = x := by
        cases x <;> cases h : decide (z % 2 = 1) <;> simp_all <;> omega
      rw [hbit]
      congr 1
      apply ih (by simp at hl; exact hl)
      rw [hbit] at h2
      omega

/-- Exact bit-stream formula for `tcBits n z` from `magBits z.natAbs` and `decide (z < 0)`. -/
theorem tcBits_eq_tcStream_append {n : ℕ} {z : ℤ} (hn : intLen z ≤ n) :
    tcBits n z =
      tcStream (decide (z < 0)) (decide (z < 0)) (magBits z.natAbs) ++
        List.replicate (n - z.natAbs.size) (decide (z < 0)) := by
  have h1 : 1 ≤ intLen z := one_le_intLen z
  obtain ⟨t, rfl⟩ : ∃ t, n = intLen z + t := ⟨n - intLen z, by omega⟩
  rw [tcBits_signExtend h1 (inRange_intLen z) t]
  have hsub : intLen z + t - z.natAbs.size = 1 + t := by unfold intLen; omega
  rw [hsub, List.replicate_add, List.replicate_one, ← List.append_assoc]
  congr 1
  by_cases hz : z < 0
  · simp only [hz, decide_true]
    apply tcBits_eq_of_sval
    · simp [length_tcStream, length_magBits, intLen, Nat.add_comm]
    · omega
    · rw [sval_append_singleton, length_tcStream, length_magBits]
      have hu := uval_tcStream_true_true (magBits z.natAbs)
      rw [uval_magBits, length_magBits] at hu
      have hne : z.natAbs ≠ 0 := by omega
      simp only [hne, ite_false] at hu
      have hcast : ((uval (tcStream true true (magBits z.natAbs)) : ℕ) : ℤ) +
          ((z.natAbs : ℕ) : ℤ) = (2 : ℤ) ^ z.natAbs.size := by exact_mod_cast hu
      have hneg : ((z.natAbs : ℕ) : ℤ) = -z := Int.ofNat_natAbs_of_nonpos (by omega)
      simp only [Bool.toNat_true, Nat.cast_one, one_mul]
      linarith
  · have hnn : 0 ≤ z := by omega
    simp only [hz, decide_false, tcStream_false]
    exact tcBits_intLen_of_nonneg hnn

section Parse

variable (w : ℕ) (tData tSep : Fin w)

/-- Cell `0` with only the marker bit set. -/
def initCell [NeZero w] : Cell w := fun tr => decide (tr = 0)

/-- Cell created during parsing: holds `bit` on `tData` and `isSep` on `tSep`. -/
def parseCell (isSep bit : Bool) : Cell w :=
  fun tr => if tr = tData then bit else if tr = tSep then isSep else false

/-- Cells produced from one framed component's bits. -/
def parseFrame (isStart : Bool) : List Bool → List (Cell w)
  | [] => []
  | x :: xs => parseCell w tData tSep isStart x :: parseFrame false xs

theorem length_parseFrame (isStart : Bool) (l : List Bool) :
    (parseFrame w tData tSep isStart l).length = l.length := by
  induction l generalizing isStart with
  | nil => rfl
  | cons x xs ih => simp [parseFrame, ih]

/-- Cells produced from all components of `b` (excluding cell `0`). -/
def parseTuple : {k : ℕ} → (Fin k → ℤ) → List (Cell w)
  | 0, _ => []
  | _ + 1, b => parseFrame w tData tSep true (ordBits (b 0)) ++ parseTuple (fun i => b i.succ)

theorem length_parseTuple : ∀ {k : ℕ} (b : Fin k → ℤ),
    (parseTuple w tData tSep b).length = ∑ i, intLen (b i)
  | 0, _ => rfl
  | _ + 1, b => by
    rw [parseTuple, List.length_append, length_parseFrame, length_ordBits, length_parseTuple,
      Fin.sum_univ_succ]

/-- The `inputLen b`-cell tape produced by linear-time parsing of `ordTuple b`. -/
def parsedTape [NeZero w] {k : ℕ} (b : Fin k → ℤ) : List (Cell w) :=
  initCell w :: parseTuple w tData tSep b

theorem length_parsedTape [NeZero w] {k : ℕ} (b : Fin k → ℤ) :
    (parsedTape w tData tSep b).length = inputLen b := by
  simp [parsedTape, length_parseTuple, inputLen, Nat.add_comm]

theorem marked_parsedTape [NeZero w] (hd : tData ≠ 0) (hs : tSep ≠ 0) {k : ℕ} (b : Fin k → ℤ) :
    Marked (parsedTape w tData tSep b) := by
  refine ⟨initCell w, parseTuple w tData tSep b, rfl, by simp [initCell], ?_⟩
  have hframe : ∀ (s : Bool) (l : List Bool) (c : Cell w),
      c ∈ parseFrame w tData tSep s l → c 0 = false := by
    intro s l c hc
    induction l generalizing s with
    | nil => cases hc
    | cons x xs ih =>
      simp only [parseFrame, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [parseCell, hd.symm, hs.symm]
      · exact ih false hc
  intro c hc
  induction k with
  | zero => cases hc
  | succ k ih =>
    simp only [parseTuple, List.mem_append] at hc
    rcases hc with h | h
    · exact hframe true _ c h
    · exact ih _ h

/-- Loop body of the linear-time parser: reads 1 flag bit from `left` and 2 bits from `right`. -/
def parseBody : Prog :=
  decodeL 1 fun st =>
    decodeR 2 fun pair =>
      if pair.headD false then
        .seq (pushL (parseCell w tData tSep (st.headD false) (pair.tail.headD false)).enc.reverse)
          (pushL [false])
      else
        pushL [true]

/-- Complete linear-time parser: transforms `ordInput b` into `⟨rest (parsedTape ...) [], [], false⟩`. -/
def parseProg [NeZero w] : Prog :=
  .seq (pushL (initCell w).enc.reverse)
    (.seq (pushL [true])
      (.seq (.scan (parseBody w tData tSep))
        (decodeL 1 fun _ => setBit false)))

theorem reach_parseBody_bit (atStart x : Bool) (L : List (Cell w)) (E R : List Bool) :
    Reach (parseBody w tData tSep)
      (atStart :: (physL L ++ E)) (true :: x :: R)
      (At (false :: (physL (parseCell w tData tSep atStart x :: L) ++ E)) R)
      (2 * w + 12) := by
  have h1 := reach_pushL (parseCell w tData tSep atStart x).enc.reverse (physL L ++ E) R
  have h2 := reach_pushL [false]
    ((parseCell w tData tSep atStart x).enc.reverse ++ (physL L ++ E)) R
  have hseq := h1.seq h2
  have hdecR := reach_decodeR' (l := [true, x]) (k := 2) rfl
    (L := physL L ++ E) (R := R)
    (f := fun pair =>
      if pair.headD false then
        .seq (pushL (parseCell w tData tSep atStart (pair.tail.headD false)).enc.reverse)
          (pushL [false])
      else pushL [true])
    (by simpa [List.append_assoc] using hseq)
  have hdecL := reach_decodeL' (l := [atStart]) (k := 1) rfl
    (L := physL L ++ E) (R := true :: x :: R)
    (f := fun st => decodeR 2 fun pair =>
      if pair.headD false then
        .seq (pushL (parseCell w tData tSep (st.headD false) (pair.tail.headD false)).enc.reverse)
          (pushL [false])
      else pushL [true])
    hdecR
  exact hdecL.mono (fun t ht => by simpa [physL_cons, List.append_assoc] using ht)
    (by simp; ring)

theorem reach_parseBody_end (atStart : Bool) (L : List (Cell w)) (E R : List Bool) :
    Reach (parseBody w tData tSep)
      (atStart :: (physL L ++ E)) (false :: false :: R)
      (At (true :: (physL L ++ E)) R) 12 := by
  have h1 := reach_pushL [true] (physL L ++ E) R
  have hdecR := reach_decodeR' (l := [false, false]) (k := 2) rfl
    (L := physL L ++ E) (R := R)
    (f := fun pair =>
      if pair.headD false then
        .seq (pushL (parseCell w tData tSep atStart (pair.tail.headD false)).enc.reverse)
          (pushL [false])
      else pushL [true])
    (by simpa using h1)
  have hdecL := reach_decodeL' (l := [atStart]) (k := 1) rfl
    (L := physL L ++ E) (R := false :: false :: R)
    (f := fun st => decodeR 2 fun pair =>
      if pair.headD false then
        .seq (pushL (parseCell w tData tSep (st.headD false) (pair.tail.headD false)).enc.reverse)
          (pushL [false])
      else pushL [true])
    hdecR
  exact hdecL.mono (fun t ht => ht) (by simp)

theorem reach_parseLoop_frame {l rem : List Bool} {atStart : Bool} {L : List (Cell w)}
    {E : List Bool} {P : Tape → Prop} {d : ℕ}
    (htail : Reach (.scan (parseBody w tData tSep))
      (true :: (physL ((parseFrame w tData tSep atStart l).reverse ++ L) ++ E)) rem P d) :
    Reach (.scan (parseBody w tData tSep))
      (atStart :: (physL L ++ E)) (frame l ++ rem) P
      ((2 * w + 13) * l.length + 13 + d) := by
  induction l generalizing atStart L with
  | nil =>
    simp only [frame_nil, List.cons_append, List.nil_append, List.length_nil, mul_zero, zero_add]
    simp only [parseFrame, List.reverse_nil, List.nil_append] at htail
    exact (Reach.scan_more (by simp) (reach_parseBody_end w tData tSep atStart L E rem)
      htail).mono (fun _ h => h) (by ring)
  | cons x xs ih =>
    simp only [frame_cons, List.cons_append, List.length_cons]
    simp only [parseFrame, List.reverse_cons, List.append_assoc, List.singleton_append] at htail
    have hstep := reach_parseBody_bit w tData tSep atStart x L E (frame xs ++ rem)
    exact (Reach.scan_more (by simp) hstep (ih htail)).mono (fun _ h => h) (by ring)

theorem reach_parseLoop_tuple : ∀ {k : ℕ} (b : Fin k → ℤ) {L : List (Cell w)} {E : List Bool}
    {P : Tape → Prop} {d : ℕ},
    Reach (.scan (parseBody w tData tSep))
      (true :: (physL ((parseTuple w tData tSep b).reverse ++ L) ++ E)) [] P d →
    Reach (.scan (parseBody w tData tSep))
      (true :: (physL L ++ E)) (ordTuple b) P
      ((2 * w + 13) * (∑ i, intLen (b i)) + 13 * k + d)
  | 0, b, L, E, P, d, htail => by
    simpa [ordTuple_zero, parseTuple] using htail
  | k + 1, b, L, E, P, d, htail => by
    rw [ordTuple]
    simp only [parseTuple, List.reverse_append, List.append_assoc] at htail
    have h1 := reach_parseLoop_tuple (fun i => b i.succ) htail
    have h2 := reach_parseLoop_frame w tData tSep h1
    rw [length_ordBits] at h2
    exact h2.mono (fun _ h => h) (by rw [Fin.sum_univ_succ]; ring)

/-- Exact bit time of `parseProg`. -/
def parseTime {k : ℕ} (b : Fin k → ℤ) : ℕ :=
  2 * w + 2 + ((2 * w + 13) * (∑ i, intLen (b i)) + 13 * k + 1) + 7

theorem parseTime_le {k : ℕ} (b : Fin k → ℤ) :
    parseTime w b ≤ (2 * w + 26) * inputLen b + 10 := by
  have hk : k ≤ ∑ i : Fin k, intLen (b i) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => one_le_intLen (b i)
    simpa using this
  unfold parseTime inputLen
  nlinarith

theorem parseProg_runs [NeZero w] {k : ℕ} (b : Fin k → ℤ) (ω : Stream) :
    Runs (parseProg w tData tSep) (ordInput b) ω
      ⟨rest (parsedTape w tData tSep b) [], [], false⟩ 0 (parseTime w b) := by
  have h1 : Reach (pushL (initCell w).enc.reverse) [] (ordTuple b)
      (At (physL [initCell w] ++ []) (ordTuple b)) (2 * w) := by
    have := reach_pushL (initCell w).enc.reverse [] (ordTuple b)
    exact this.mono (fun t ht => by simpa [physL_cons] using ht) (by simp)
  have h2 := reach_pushL [true] (physL [initCell w] ++ []) (ordTuple b)
  have hdone := Reach.scan_done (parseBody w tData tSep)
    (true :: (physL ((parseTuple w tData tSep b).reverse ++ [initCell w]) ++ []))
  have hloop := reach_parseLoop_tuple w tData tSep b hdone
  have hpop : Reach (decodeL 1 fun _ => setBit false)
      (true :: (physL ((parseTuple w tData tSep b).reverse ++ [initCell w]) ++ [])) []
      (· = ⟨rest (parsedTape w tData tSep b) [], [], false⟩) 7 := by
    have := reach_decodeL' (l := [true]) (k := 1) rfl
      (f := fun _ => setBit false)
      (reach_setBit false (physL ((parseTuple w tData tSep b).reverse ++ [initCell w]) ++ []) [])
    exact this.mono (fun t ht => by
      simpa [rest, parsedTape, List.reverse_cons] using ht) (by simp)
  have hall := h1.seq (h2.seq (hloop.seq hpop))
  obtain ⟨t, ht, hr⟩ := hall false ω
  rw [ht] at hr
  exact runs_congr hr rfl (by simp [parseTime]; ring)

end Parse

/-! ## Section 4b: Linear-time at-rest conversion for `k = 1` (trivial cone) -/

section OneRow

variable {m : ℕ} (A : Matrix (Fin 1) (Fin m) ℤ)

/-- Cell of `inputCells A b` with marker `mk` on track 0 and bit `v` on track 1 (the sole rhs). -/
noncomputable def oneCell (mk v : Bool) : Cell (Prepare.W A) :=
  fun tr => if tr = 0 then mk else if tr.val = 1 then v else false

/-- State of the 1-row streaming converter: `(isFirst, sign, carry)`. -/
def oneStateCode : Code (Bool × Bool × Bool) where
  len := 3
  enc s := [s.1, s.2.1, s.2.2]
  dec l := (l.headD false, l.tail.headD false, l.tail.tail.headD false)
  length_enc _ := rfl
  enc_dec_enc _ := rfl

/-- Loop body for `k = 1`: reads `(isFirst, sign, carry)` from `left` and 2 bits from `right`.
On `[true, x]`, emits the two's complement bit cell; on `[false, false]`, emits the two
sign-extension cells (`intLen` sign bit + the extra cell for `inputLen = 1 + intLen`). -/
noncomputable def oneRowBody : Prog :=
  decodeL 3 fun st =>
    let isFirst := st.headD false
    let sign := st.tail.headD false
    let carry := st.tail.tail.headD false
    decodeR 2 fun pair =>
      if pair.headD false then
        let x := pair.tail.headD false
        let outBit := if sign && !carry then !x else x
        let carry' := carry && !x
        .seq (pushL (oneCell A isFirst outBit).enc.reverse)
          (pushL [false, sign, carry'])
      else
        .seq (pushL (oneCell A isFirst sign).enc.reverse)
          (.seq (pushL (oneCell A false sign).enc.reverse)
            (pushL [false, sign, carry]))

/-- Complete linear-time program for `k = 1`: converts `ordInput b` directly to
`⟨rest (inputCells A b) [], [], false⟩`. -/
noncomputable def prepRestOneProg : Prog :=
  decodeR 2 fun pair =>
    let sign := pair.tail.headD false
    .seq (pushL [true, sign, sign])
      (.seq (.scan (oneRowBody A))
        (decodeL 3 fun _ => setBit false))

/-- Cells emitted by the `k = 1` loop on a list of magnitude bits. -/
noncomputable def oneCells (isFirst sign carry : Bool) : List Bool → List (Cell (Prepare.W A))
  | [] => [oneCell A isFirst sign, oneCell A false sign]
  | x :: xs =>
    oneCell A isFirst (if sign && !carry then !x else x) ::
      oneCells false sign (carry && !x) xs

theorem oneCells_eq_inputCells (b : Fin 1 → ℤ) :
    oneCells A true (decide (b 0 < 0)) (decide (b 0 < 0)) (magBits (b 0).natAbs) =
      inputCells A b := by
  have htc : tcBits (inputLen b) (b 0) =
      tcStream (decide (b 0 < 0)) (decide (b 0 < 0)) (magBits (b 0).natAbs) ++
        [decide (b 0 < 0), decide (b 0 < 0)] := by
    have h := tcBits_eq_tcStream_append (n := inputLen b) (z := b 0) (intLen_le_inputLen b 0)
    have hsub : inputLen b - (b 0).natAbs.size = 2 := by
      unfold inputLen intLen
      simp
      omega
    rw [hsub] at h
    simpa [List.replicate_succ] using h
  have hlen_cells : ∀ (f s c : Bool) (l : List Bool),
      (oneCells A f s c l).length = l.length + 2 := by
    intro f s c l
    induction l generalizing f c with
    | nil => rfl
    | cons x xs ih => simp [oneCells, ih]
  have hlen : (oneCells A true (decide (b 0 < 0)) (decide (b 0 < 0))
      (magBits (b 0).natAbs)).length = inputLen b := by
    rw [hlen_cells, length_magBits]
    unfold inputLen intLen
    simp
    omega
  apply List.ext_getElem
  · rw [hlen]; simp [inputCells, Prepare.length_initTape]
  · intro i h1 h2
    have hget : ∀ (f s c : Bool) (l : List Bool) (j : ℕ) (hj : j < (oneCells A f s c l).length),
        (oneCells A f s c l)[j] =
          oneCell A (if j = 0 then f else false)
            ((tcStream s c l ++ [s, s]).getD j false) := by
      intro f s c l
      induction l generalizing f c with
      | nil =>
        intro j hj
        rcases j with _ | j
        · simp [oneCells, tcStream]
        · rcases j with _ | j
          · simp [oneCells, tcStream]
          · simp [oneCells] at hj
      | cons x xs ih =>
        intro j hj
        rcases j with _ | j
        · simp [oneCells, tcStream]
        · simp only [oneCells, tcStream, List.cons_append, List.getElem_cons_succ,
            List.getD_cons_succ]
          simpa using ih false (c && !x) j (by simpa [oneCells] using hj)
    rw [hget]
    simp only [inputCells, Prepare.initTape, List.getElem_ofFn]
    funext tr
    simp only [oneCell]
    by_cases h0 : tr = 0
    · subst h0
      by_cases hi : i = 0 <;> simp [hi]
    · simp only [h0, ite_false]
      by_cases h1tr : tr.val = 1
      · simp [h1tr, htc]
      · have hlt : ¬ tr.val - 1 < 1 := by
          have : tr.val ≠ 0 := fun hz => h0 (Fin.ext hz)
          omega
        simp [h1tr, hlt]

theorem reach_oneRowBody_bit (isFirst sign carry x : Bool) (L : List (Cell (Prepare.W A)))
    (R : List Bool) :
    Reach (oneRowBody A)
      ([isFirst, sign, carry] ++ physL L) (true :: x :: R)
      (At ([false, sign, carry && !x] ++
        physL (oneCell A isFirst (if sign && !carry then !x else x) :: L)) R)
      (2 * Prepare.W A + 24) := by
  have h1 := reach_pushL (oneCell A isFirst (if sign && !carry then !x else x)).enc.reverse
    (physL L) R
  have h2 := reach_pushL [false, sign, carry && !x]
    ((oneCell A isFirst (if sign && !carry then !x else x)).enc.reverse ++ physL L) R
  have hseq := h1.seq h2
  have hdecR := reach_decodeR' (l := [true, x]) (k := 2) rfl (L := physL L) (R := R)
    (f := fun pair =>
      if pair.headD false then
        let x := pair.tail.headD false
        let outBit := if sign && !carry then !x else x
        let carry' := carry && !x
        .seq (pushL (oneCell A isFirst outBit).enc.reverse)
          (pushL [false, sign, carry'])
      else
        .seq (pushL (oneCell A isFirst sign).enc.reverse)
          (.seq (pushL (oneCell A false sign).enc.reverse)
            (pushL [false, sign, carry])))
    (by simpa [List.append_assoc] using hseq)
  have hdecL := reach_decodeL' (l := [isFirst, sign, carry]) (k := 3) rfl
    (L := physL L) (R := true :: x :: R)
    (f := fun st =>
      let isFirst := st.headD false
      let sign := st.tail.headD false
      let carry := st.tail.tail.headD false
      decodeR 2 fun pair =>
        if pair.headD false then
          let x := pair.tail.headD false
          let outBit := if sign && !carry then !x else x
          let carry' := carry && !x
          .seq (pushL (oneCell A isFirst outBit).enc.reverse)
            (pushL [false, sign, carry'])
        else
          .seq (pushL (oneCell A isFirst sign).enc.reverse)
            (.seq (pushL (oneCell A false sign).enc.reverse)
              (pushL [false, sign, carry])))
    hdecR
  exact hdecL.mono (fun t ht => by simpa [physL_cons, List.append_assoc] using ht)
    (by simp; ring)

theorem reach_oneRowBody_end (isFirst sign carry : Bool) (L : List (Cell (Prepare.W A))) :
    Reach (oneRowBody A)
      ([isFirst, sign, carry] ++ physL L) [false, false]
      (At ([false, sign, carry] ++
        physL (oneCell A false sign :: oneCell A isFirst sign :: L)) [])
      (4 * Prepare.W A + 24) := by
  have h1 := reach_pushL (oneCell A isFirst sign).enc.reverse (physL L) []
  have h2 := reach_pushL (oneCell A false sign).enc.reverse
    ((oneCell A isFirst sign).enc.reverse ++ physL L) []
  have h3 := reach_pushL [false, sign, carry]
    ((oneCell A false sign).enc.reverse ++ ((oneCell A isFirst sign).enc.reverse ++ physL L)) []
  have hseq := h1.seq (h2.seq h3)
  have hdecR := reach_decodeR' (l := [false, false]) (k := 2) rfl (L := physL L) (R := [])
    (f := fun pair =>
      if pair.headD false then
        let x := pair.tail.headD false
        let outBit := if sign && !carry then !x else x
        let carry' := carry && !x
        .seq (pushL (oneCell A isFirst outBit).enc.reverse)
          (pushL [false, sign, carry'])
      else
        .seq (pushL (oneCell A isFirst sign).enc.reverse)
          (.seq (pushL (oneCell A false sign).enc.reverse)
            (pushL [false, sign, carry])))
    (by simpa [List.append_assoc] using hseq)
  have hdecL := reach_decodeL' (l := [isFirst, sign, carry]) (k := 3) rfl
    (L := physL L) (R := [false, false])
    (f := fun st =>
      let isFirst := st.headD false
      let sign := st.tail.headD false
      let carry := st.tail.tail.headD false
      decodeR 2 fun pair =>
        if pair.headD false then
          let x := pair.tail.headD false
          let outBit := if sign && !carry then !x else x
          let carry' := carry && !x
          .seq (pushL (oneCell A isFirst outBit).enc.reverse)
            (pushL [false, sign, carry'])
        else
          .seq (pushL (oneCell A isFirst sign).enc.reverse)
            (.seq (pushL (oneCell A false sign).enc.reverse)
              (pushL [false, sign, carry])))
    hdecR
  exact hdecL.mono (fun t ht => by simpa [physL_cons, List.append_assoc] using ht)
    (by simp; ring)

theorem reach_oneRowLoop (isFirst sign carry : Bool) (l : List Bool)
    (L : List (Cell (Prepare.W A))) :
    ∃ carry', Reach (.scan (oneRowBody A))
      ([isFirst, sign, carry] ++ physL L) (frame l)
      (At ([false, sign, carry'] ++ physL ((oneCells A isFirst sign carry l).reverse ++ L)) [])
      ((2 * Prepare.W A + 25) * l.length + (4 * Prepare.W A + 26)) := by
  induction l generalizing isFirst carry L with
  | nil =>
    refine ⟨carry, ?_⟩
    have hstep := reach_oneRowBody_end A isFirst sign carry L
    have hdone := Reach.scan_done (oneRowBody A)
      ([false, sign, carry] ++ physL (oneCell A false sign :: oneCell A isFirst sign :: L))
    exact (Reach.scan_more (by simp) hstep hdone).mono
      (fun t ht => by simpa [oneCells] using ht) (by simp)
  | cons x xs ih =>
    obtain ⟨carry', htail⟩ := ih false (carry && !x)
      (oneCell A isFirst (if sign && !carry then !x else x) :: L)
    refine ⟨carry', ?_⟩
    have hstep := reach_oneRowBody_bit A isFirst sign carry x L (frame xs)
    exact (Reach.scan_more (by simp) hstep htail).mono
      (fun t ht => by simpa [oneCells, List.append_assoc] using ht) (by simp; ring)

/-- Exact linear bit time of `prepRestOneProg A` on `b : Fin 1 → ℤ`. -/
noncomputable def prepRestOneTime (b : Fin 1 → ℤ) : ℕ :=
  6 + 6 + ((2 * Prepare.W A + 25) * (b 0).natAbs.size + (4 * Prepare.W A + 26)) + 15

theorem prepRestOneTime_le (b : Fin 1 → ℤ) :
    prepRestOneTime A b ≤ (2 * Prepare.W A + 26) * inputLen b + 53 := by
  have hL : inputLen b = (b 0).natAbs.size + 2 := by
    unfold inputLen intLen; simp; omega
  unfold prepRestOneTime
  rw [hL]
  ring_nf
  omega

/-- For `k = 1`, a fixed `Cost.Prog` converts `ordInput b` to `⟨rest (inputCells A b) [], [], false⟩`
in linear time `O_A(L)` using zero random bits. -/
theorem prepRestOneProg_runs (b : Fin 1 → ℤ) (ω : Stream) :
    Runs (prepRestOneProg A) (ordInput b) ω
      ⟨rest (inputCells A b) [], [], false⟩ 0 (prepRestOneTime A b) := by
  have hord : ordTuple b = true :: decide (b 0 < 0) :: frame (magBits (b 0).natAbs) := by
    simp [ordTuple, ordBits, frame_cons]
  obtain ⟨carry', hloop⟩ :=
    reach_oneRowLoop A true (decide (b 0 < 0)) (decide (b 0 < 0)) (magBits (b 0).natAbs) []
  have h1 : Reach (pushL [true, decide (b 0 < 0), decide (b 0 < 0)]) []
      (frame (magBits (b 0).natAbs))
      (At ([true, decide (b 0 < 0), decide (b 0 < 0)] ++ physL ([] : List (Cell (Prepare.W A))))
        (frame (magBits (b 0).natAbs))) 6 := by
    have := reach_pushL [true, decide (b 0 < 0), decide (b 0 < 0)] []
      (frame (magBits (b 0).natAbs))
    exact this.mono (fun t ht => by simpa using ht) (by simp)
  have hpop : Reach (decodeL 3 fun _ => setBit false)
      ([false, decide (b 0 < 0), carry'] ++
        physL ((oneCells A true (decide (b 0 < 0)) (decide (b 0 < 0))
          (magBits (b 0).natAbs)).reverse ++ [])) []
      (· = ⟨rest (inputCells A b) [], [], false⟩) 15 := by
    have := reach_decodeL' (l := [false, decide (b 0 < 0), carry']) (k := 3) rfl
      (f := fun _ => setBit false)
      (reach_setBit false
        (physL ((oneCells A true (decide (b 0 < 0)) (decide (b 0 < 0))
          (magBits (b 0).natAbs)).reverse ++ [])) [])
    exact this.mono (fun t ht => by
      simpa [rest, oneCells_eq_inputCells] using ht) (by simp)
  have hbody := h1.seq (hloop.seq hpop)
  have hdecR := reach_decodeR' (l := [true, decide (b 0 < 0)]) (k := 2) rfl
    (L := []) (R := frame (magBits (b 0).natAbs))
    (f := fun pair =>
      let sign := pair.tail.headD false
      .seq (pushL [true, sign, sign])
        (.seq (.scan (oneRowBody A))
          (decodeL 3 fun _ => setBit false)))
    hbody
  obtain ⟨t, ht, hr⟩ := hdecR false ω
  rw [ht] at hr
  simp only [ordInput, hord]
  exact runs_congr hr rfl (by simp [prepRestOneTime, length_magBits]; ring)

end OneRow

/-! ## Section 5: General `O_A(L^2)` at-rest conversion for `prepInput` -/

section Unpack

variable {w : ℕ} [NeZero w]

/-- Set a single track of a cell. -/
def setTrack (c : Cell w) (tr : Fin w) (v : Bool) : Cell w :=
  fun i => if i = tr then v else c i

@[simp] theorem setTrack_same (c : Cell w) (tr : Fin w) (v : Bool) :
    setTrack c tr v tr = v := by simp [setTrack]

@[simp] theorem setTrack_ne (c : Cell w) (tr i : Fin w) (v : Bool) (h : i ≠ tr) :
    setTrack c tr v i = c i := by simp [setTrack, h]

/-- 3-bit code for `Bool × Bool × Bool`. -/
def codeBool3 : Code (Bool × Bool × Bool) where
  len := 3
  enc s := [s.1, s.2.1, s.2.2]
  dec l := (l.headD false, l.tail.headD false, l.tail.tail.headD false)
  length_enc _ := rfl
  enc_dec_enc _ := rfl

@[simp] theorem codeBool3_dec_enc (s : Bool × Bool × Bool) :
    codeBool3.dec (codeBool3.enc s) = s := rfl

/-- Stage 1 of unpacking one component:
sets `tCur = true` on cell 0, finds the first `tSep = true`, clears it, records its `tData` bit as
`sign`, and marks all subsequent cells up to the next `tSep = true` with `tSrc = true`. -/
def markCompTransducer (tData tSep tCur tSrc : Fin w) :
    Transducer w (Bool × Bool × Bool) where
  code := codeBool3
  init := (false, false, false)
  step s c :=
    let c0 := if c 0 then setTrack c tCur true else c
    if !s.1 then
      if c tSep then ((true, true, c tData), setTrack c0 tSep false)
      else ((false, false, s.2.2), c0)
    else if s.2.1 then
      if c tSep then ((true, false, s.2.2), c0)
      else ((true, true, s.2.2), setTrack c0 tSrc true)
    else
      ((true, false, s.2.2), c0)
  step_dec _ _ := rfl

def markCompStage (tData tSep tCur tSrc : Fin w)
    (hSep0 : tSep ≠ 0) (hCur0 : tCur ≠ 0) (hSrc0 : tSrc ≠ 0) : Stage w :=
  (markCompTransducer tData tSep tCur tSrc).rightStage (fun s => s.2.2) (fun _ => rfl)
    (fun s c => by
      simp only [markCompTransducer]
      split_ifs <;> simp [hSep0.symm, hCur0.symm, hSrc0.symm])

/-- Stage 3 of unpacking one component: sign-extends `tDst` with `sign` from the unique cell with
`tCur = true` through the end of the tape, clearing `tCur`. -/
def signExtTransducer (tCur tDst : Fin w) (sign : Bool) : Transducer w Bool where
  code := Code.bool
  init := false
  step seen c :=
    if c tCur then (true, setTrack (setTrack c tCur false) tDst sign)
    else if seen then (true, setTrack c tDst sign)
    else (false, c)
  step_dec s c := by cases s <;> rfl

def signExtStage (tCur tDst : Fin w) (sign : Bool) (hCur0 : tCur ≠ 0) (hDst0 : tDst ≠ 0) :
    Stage w :=
  (signExtTransducer tCur tDst sign).rightStage (fun _ => false) (fun _ => rfl)
    (fun s c => by
      simp only [signExtTransducer]
      split_ifs <;> simp [hCur0.symm, hDst0.symm])

/-- Final cleanup stage: clears `tData` to `false` on every cell. -/
def clearTrackTransducer (tr : Fin w) : Transducer w Bool where
  code := Code.bool
  init := false
  step _ c := (false, setTrack c tr false)
  step_dec _ _ := rfl

def clearTrackStage (tr : Fin w) (htr0 : tr ≠ 0) : Stage w :=
  (clearTrackTransducer tr).rightStage (fun _ => false) (fun _ => rfl)
    (fun _ c => by simp [clearTrackTransducer, htr0.symm])

/-- Control states of `copyMagMachine`. -/
inductive CopyQ
  | rewind (carry : Bool)
  | seekSrc (carry : Bool)
  | seekCur (outBit carry : Bool)
  | markNext (carry : Bool)

/-- 4-bit code for `CopyQ`. -/
def copyQCode : Code CopyQ where
  len := 4
  enc
    | .rewind c => [false, false, false, c]
    | .seekSrc c => [false, true, false, c]
    | .seekCur o c => [true, false, o, c]
    | .markNext c => [true, true, false, c]
  dec l :=
    let b0 := l.headD false
    let b1 := l.tail.headD false
    let b2 := l.tail.tail.headD false
    let b3 := l.tail.tail.tail.headD false
    match b0, b1 with
    | false, false => .rewind b3
    | false, true => .seekSrc b3
    | true, false => .seekCur b2 b3
    | true, true => .markNext b3
  length_enc q := by cases q <;> rfl
  enc_dec_enc q := by cases q <;> rfl

@[simp] theorem copyQCode_dec_enc (q : CopyQ) : copyQCode.dec (copyQCode.enc q) = q := by
  cases q <;> rfl

/-- Stage 2 of unpacking one component: copies each bit marked by `tSrc` from `tData` (applying
two's complement negation when `sign = true`) to the cell marked by `tCur` on track `tDst`,
advancing `tCur` by 1 each time. -/
def copyMagMachine (tData tCur tSrc tDst : Fin w) (sign : Bool) : Machine w where
  Q := CopyQ
  code := copyQCode
  δ q c :=
    match q with
    | .rewind carry =>
      if c 0 then (.seekSrc carry, c, .right)
      else (.rewind carry, c, .left)
    | .seekSrc carry =>
      if c tSrc then
        let x := c tData
        let outBit := if sign && !carry then !x else x
        let carry' := carry && !x
        (.seekCur outBit carry', setTrack c tSrc false, .left)
      else
        (.seekSrc carry, c, .right)
    | .seekCur outBit carry =>
      if c tCur then
        (.markNext carry, setTrack (setTrack c tCur false) tDst outBit, .right)
      else
        (.seekCur outBit carry, c, .left)
    | .markNext carry =>
      (.seekSrc carry, setTrack c tCur true, .right)
  δ_dec q c := by simp

/-- Program for unpacking one component into track `tDst`. -/
def unpackCompProg (tData tSep tCur tSrc tDst : Fin w)
    (hSep0 : tSep ≠ 0) (hCur0 : tCur ≠ 0) (hSrc0 : tSrc ≠ 0) (hDst0 : tDst ≠ 0) : Prog :=
  .seq (markCompStage tData tSep tCur tSrc hSep0 hCur0 hSrc0).prog
    (.branch
      (.seq ((copyMagMachine tData tCur tSrc tDst true).prog (.rewind true) fun _ => false)
        (signExtStage tCur tDst true hCur0 hDst0).prog)
      (.seq ((copyMagMachine tData tCur tSrc tDst false).prog (.rewind false) fun _ => false)
        (signExtStage tCur tDst false hCur0 hDst0).prog))

/-! ### Helper lemmas for `copyMagMachine` halting -/

section CopyMagProof

variable (tData tCur tSrc tDst : Fin w) (sign : Bool)

private theorem copyMag_rewind_halts (carry : Bool) (u R : List (Cell w))
    (m c : Cell w) (hm : m 0 = true) (hc : c 0 = false) (hu : ∀ x ∈ u, x 0 = false)
    {q' : CopyQ} {L' : List (Cell w)} {n : ℕ}
    (htail : (copyMagMachine tData tCur tSrc tDst sign).Halts
      (.seekSrc carry) [m] (u.reverse ++ c :: R) q' L' n) :
    (copyMagMachine tData tCur tSrc tDst sign).Halts
      (.rewind carry) (u ++ [m]) (c :: R) q' L' (u.length + 2 + n) := by
  induction u generalizing c R with
  | nil =>
    simp only [List.nil_append, List.reverse_nil, List.length_nil, zero_add] at htail ⊢
    have h1 : (copyMagMachine tData tCur tSrc tDst sign).δ (.rewind carry) c =
        (.rewind carry, c, .left) := by simp [copyMagMachine, hc]
    have h2 : (copyMagMachine tData tCur tSrc tDst sign).δ (.rewind carry) m =
        (.seekSrc carry, m, .right) := by simp [copyMagMachine, hm]
    exact (Machine.Halts.left h1 (Machine.Halts.right h2 htail)).congr_steps (by omega)
  | cons d u ih =>
    simp only [List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons] at htail ⊢
    have h1 : (copyMagMachine tData tCur tSrc tDst sign).δ (.rewind carry) c =
        (.rewind carry, c, .left) := by simp [copyMagMachine, hc]
    have hd : d 0 = false := hu d List.mem_cons_self
    have hu' : ∀ x ∈ u, x 0 = false := fun x hx => hu x (List.mem_cons_of_mem d hx)
    exact (Machine.Halts.left h1 (ih (c :: R) d hd hu' htail)).congr_steps (by omega)

private theorem copyMag_seekSrc_skip (carry : Bool) (A L B : List (Cell w))
    (hA : ∀ x ∈ A, x tSrc = false) {q' : CopyQ} {L' : List (Cell w)} {n : ℕ}
    (htail : (copyMagMachine tData tCur tSrc tDst sign).Halts
      (.seekSrc carry) (A.reverse ++ L) B q' L' n) :
    (copyMagMachine tData tCur tSrc tDst sign).Halts
      (.seekSrc carry) L (A ++ B) q' L' (A.length + n) := by
  induction A generalizing L with
  | nil => simpa using htail
  | cons x A ih =>
    simp only [List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons] at htail ⊢
    have hx : x tSrc = false := hA x List.mem_cons_self
    have hA' : ∀ y ∈ A, y tSrc = false := fun y hy => hA y (List.mem_cons_of_mem x hy)
    have hδ : (copyMagMachine tData tCur tSrc tDst sign).δ (.seekSrc carry) x =
        (.seekSrc carry, x, .right) := by simp [copyMagMachine, hx]
    exact (Machine.Halts.right hδ (ih (x :: L) hA' htail)).congr_steps (by omega)

private theorem copyMag_seekCur_skip (outBit carry : Bool) (A L R : List (Cell w))
    (c : Cell w) (hc : c tCur = false) (hA : ∀ x ∈ A, x tCur = false)
    {q' : CopyQ} {L' : List (Cell w)} {n : ℕ}
    (htail : (copyMagMachine tData tCur tSrc tDst sign).Halts
      (.seekCur outBit carry) L (A.reverse ++ c :: R) q' L' n) :
    (copyMagMachine tData tCur tSrc tDst sign).Halts
      (.seekCur outBit carry) (A ++ L) (c :: R) q' L' (A.length + n) := by
  induction A generalizing c R with
  | nil => simpa using htail
  | cons d A ih =>
    simp only [List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons] at htail ⊢
    have hδ : (copyMagMachine tData tCur tSrc tDst sign).δ (.seekCur outBit carry) c =
        (.seekCur outBit carry, c, .left) := by simp [copyMagMachine, hc]
    have hd : d tCur = false := hA d List.mem_cons_self
    have hA' : ∀ y ∈ A, y tCur = false := fun y hy => hA y (List.mem_cons_of_mem d hy)
    exact (Machine.Halts.left hδ (ih (c :: R) d hd hA' htail)).congr_steps (by omega)

/-- Core induction for `copyMagMachine`: starting in `seekSrc carry` just after `cur` (with
`pre` cells before `cur`, `cur` having `tCur = true`, a nonempty `mid` with `tCur = tSrc = false`,
`src` with `tSrc = true` and `tCur = false`, and `suf` with `tCur = tSrc = false`), the machine
copies all `src` bits through `tcStream` onto `tDst` starting at `cur`, clears all `tSrc`, and
moves `tCur` forward by `src.length` cells. -/
private theorem copyMag_loop (hCurSrc : tCur ≠ tSrc) (hDstCur : tDst ≠ tCur)
    (hDstSrc : tDst ≠ tSrc)
    (carry : Bool) (pre : List (Cell w)) (cur : Cell w) (mid src suf : List (Cell w))
    (hmidNe : mid ≠ [])
    (hpreC : ∀ x ∈ pre, x tCur = false) (hpreS : ∀ x ∈ pre, x tSrc = false)
    (hcurC : cur tCur = true) (hcurS : cur tSrc = false)
    (hmidC : ∀ x ∈ mid, x tCur = false) (hmidS : ∀ x ∈ mid, x tSrc = false)
    (hsrcC : ∀ x ∈ src, x tCur = false) (hsrcS : ∀ x ∈ src, x tSrc = true)
    (hsufC : ∀ x ∈ suf, x tCur = false) (hsufS : ∀ x ∈ suf, x tSrc = false) :
    ∃ (q' : CopyQ) (outCells : List (Cell w)) (steps : ℕ)
      (hlen : outCells.length = (pre ++ cur :: mid ++ src ++ suf).length),
      (∀ i (hi : i < outCells.length),
        outCells[i] =
          let orig := (pre ++ cur :: mid ++ src ++ suf)[i]'(hlen ▸ hi)
          let c1 := if pre.length ≤ i ∧ i < pre.length + src.length then
            setTrack orig tDst
              ((tcStream sign carry (src.map (· tData))).getD (i - pre.length) false)
            else orig
          let c2 := setTrack c1 tSrc false
          setTrack c2 tCur (decide (i = pre.length + src.length))) ∧
      (copyMagMachine tData tCur tSrc tDst sign).Halts
        (.seekSrc carry) (cur :: pre.reverse) (mid ++ src ++ suf) q' outCells.reverse steps ∧
      steps ≤ (2 * src.length + 1) * (pre ++ cur :: mid ++ src ++ suf).length := by
  induction src generalizing carry pre cur mid with
  | nil =>
    refine ⟨.seekSrc carry, pre ++ cur :: mid ++ suf, (mid ++ suf).length,
      by simp, ?_, ?_, ?_⟩
    · intro i hi
      simp only [List.length_nil, add_zero]
      have hnot : ¬ (pre.length ≤ i ∧ i < pre.length) := by omega
      simp only [hnot, ite_false]
      have heqList : pre ++ cur :: mid ++ [] ++ suf = pre ++ cur :: mid ++ suf := by
        simp [List.append_assoc]
      have hgetEq : (pre ++ cur :: mid ++ [] ++ suf)[i]'(by simp at hi ⊢; omega) =
          (pre ++ cur :: mid ++ suf)[i]'hi := by
        simp [List.append_assoc]
      rw [hgetEq]
      funext tr
      by_cases htrC : tr = tCur
      · rw [htrC]
        simp only [setTrack_same]
        by_cases hi' : i = pre.length
        · subst hi'
          have hget : (pre ++ cur :: mid ++ suf)[pre.length]'hi = cur := by simp
          simp [hget, hcurC]
        · simp only [hi', decide_false]
          by_cases hlt : i < pre.length
          · rw [show (pre ++ cur :: mid ++ suf)[i]'hi = pre[i]'hlt by
              simp only [List.append_assoc]; rw [List.getElem_append_left hlt]]
            exact hpreC _ (List.getElem_mem _)
          · have hgt : pre.length < i := by omega
            have hget : (pre ++ cur :: mid ++ suf)[i]'hi =
                (mid ++ suf)[i - pre.length - 1]'(by simp at hi ⊢; omega) := by
              have h1 : (pre ++ cur :: mid ++ suf)[i]'hi =
                  (pre ++ (cur :: (mid ++ suf)))[i]'(by simpa [List.append_assoc] using hi) := by
                simp [List.append_assoc]
              rw [h1, List.getElem_append_right (by omega)]
              obtain ⟨d, hd⟩ : ∃ d, i - pre.length = d + 1 := ⟨i - pre.length - 1, by omega⟩
              simp [hd]
            rw [hget]
            have hms : ∀ x ∈ mid ++ suf, x tCur = false := by
              intro x hx; rcases List.mem_append.1 hx with h | h
              · exact hmidC x h
              · exact hsufC x h
            exact hms _ (List.getElem_mem _)
      · simp only [setTrack_ne _ _ _ _ htrC]
        by_cases htrS : tr = tSrc
        · rw [htrS]
          simp only [setTrack_same]
          have hall : ∀ x ∈ pre ++ cur :: mid ++ suf, x tSrc = false := by
            intro x hx
            simp only [List.mem_append, List.mem_cons] at hx
            rcases hx with (hx | rfl | hx) | hx
            · exact hpreS x hx
            · exact hcurS
            · exact hmidS x hx
            · exact hsufS x hx
          exact hall _ (List.getElem_mem _)
        · simp only [setTrack_ne _ _ _ _ htrS]
    · have hms : ∀ x ∈ mid ++ suf, x tSrc = false := by
        intro x hx; rcases List.mem_append.1 hx with h | h
        · exact hmidS x h
        · exact hsufS x h
      have hrevEq : (mid ++ suf).reverse ++ cur :: pre.reverse =
          (pre ++ cur :: mid ++ suf).reverse := by
        simp [List.append_assoc]
      have hhalt : (copyMagMachine tData tCur tSrc tDst sign).Halts (.seekSrc carry)
          ((mid ++ suf).reverse ++ cur :: pre.reverse) [] (.seekSrc carry)
          (pre ++ cur :: mid ++ suf).reverse 0 := by
        rw [hrevEq]
        exact Machine.Halts.halt
      simpa using copyMag_seekSrc_skip tData tCur tSrc tDst sign carry (mid ++ suf)
        (cur :: pre.reverse) [] hms hhalt
    · simp; omega
  | cons s src ih =>
    obtain ⟨nxt, mid0, rfl⟩ := List.exists_cons_of_ne_nil hmidNe
    have hnxtC : nxt tCur = false := hmidC nxt List.mem_cons_self
    have hnxtS : nxt tSrc = false := hmidS nxt List.mem_cons_self
    have hmid0C : ∀ x ∈ mid0, x tCur = false := fun x hx => hmidC x (List.mem_cons_of_mem nxt hx)
    have hmid0S : ∀ x ∈ mid0, x tSrc = false := fun x hx => hmidS x (List.mem_cons_of_mem nxt hx)
    have hsC : s tCur = false := hsrcC s List.mem_cons_self
    have hsS : s tSrc = true := hsrcS s List.mem_cons_self
    have hsrc'C : ∀ x ∈ src, x tCur = false := fun x hx => hsrcC x (List.mem_cons_of_mem s hx)
    have hsrc'S : ∀ x ∈ src, x tSrc = true := fun x hx => hsrcS x (List.mem_cons_of_mem s hx)
    let x := s tData
    let outBit := if sign && !carry then !x else x
    let carry' := carry && !x
    let cur' := setTrack (setTrack cur tCur false) tDst outBit
    let nxt' := setTrack nxt tCur true
    let s' := setTrack s tSrc false
    have hcur'C : cur' tCur = false := by simp [cur', hDstCur.symm]
    have hcur'S : cur' tSrc = false := by simp [cur', hDstSrc.symm, hCurSrc.symm, hcurS]
    have hnxt'C : nxt' tCur = true := by simp [nxt']
    have hnxt'S : nxt' tSrc = false := by simp [nxt', hCurSrc.symm, hnxtS]
    have hs'C : s' tCur = false := by simp [s', hCurSrc, hsC]
    have hs'S : s' tSrc = false := by simp [s']
    have hpre'C : ∀ y ∈ pre ++ [cur'], y tCur = false := by
      intro y hy; rcases List.mem_append.1 hy with h | h
      · exact hpreC y h
      · simp only [List.mem_singleton] at h; subst h; exact hcur'C
    have hpre'S : ∀ y ∈ pre ++ [cur'], y tSrc = false := by
      intro y hy; rcases List.mem_append.1 hy with h | h
      · exact hpreS y h
      · simp only [List.mem_singleton] at h; subst h; exact hcur'S
    have hmid'C : ∀ y ∈ mid0 ++ [s'], y tCur = false := by
      intro y hy; rcases List.mem_append.1 hy with h | h
      · exact hmid0C y h
      · simp only [List.mem_singleton] at h; subst h; exact hs'C
    have hmid'S : ∀ y ∈ mid0 ++ [s'], y tSrc = false := by
      intro y hy; rcases List.mem_append.1 hy with h | h
      · exact hmid0S y h
      · simp only [List.mem_singleton] at h; subst h; exact hs'S
    obtain ⟨q', outCells, steps', hlen', hout', hhalts', hsteps'⟩ :=
      ih carry' (pre ++ [cur']) nxt' (mid0 ++ [s']) (by simp)
        hpre'C hpre'S hnxt'C hnxt'S hmid'C hmid'S hsrc'C hsrc'S
    have hlenEq : (pre ++ [cur'] ++ nxt' :: (mid0 ++ [s']) ++ src ++ suf).length =
        (pre ++ cur :: (nxt :: mid0) ++ (s :: src) ++ suf).length := by
      simp
    -- Assemble the machine steps for this iteration:
    -- 1. `seekSrc` skips `nxt :: mid0` (`mid0.length + 1` steps)
    -- 2. At `s`, clears `tSrc` and moves left (`1` step)
    -- 3. `seekCur` skips `mid0.reverse` and `nxt` (`mid0.length + 1` steps)
    -- 4. At `cur`, writes `cur'` and moves right (`1` step)
    -- 5. At `nxt`, writes `nxt'` and moves right (`1` step)
    -- 6. Continuation `hhalts'` (`steps'` steps)
    have hstep5 : (copyMagMachine tData tCur tSrc tDst sign).Halts
        (.markNext carry') (cur' :: pre.reverse) (nxt :: mid0 ++ s' :: src ++ suf)
        q' outCells.reverse (steps' + 1) := by
      have hδ : (copyMagMachine tData tCur tSrc tDst sign).δ (.markNext carry') nxt =
          (.seekSrc carry', nxt', .right) := by simp [copyMagMachine, nxt']
      refine Machine.Halts.right hδ ?_
      simpa [List.append_assoc] using hhalts'
    have hstep4 : (copyMagMachine tData tCur tSrc tDst sign).Halts
        (.seekCur outBit carry') pre.reverse (cur :: nxt :: mid0 ++ s' :: src ++ suf)
        q' outCells.reverse (steps' + 2) := by
      have hδ : (copyMagMachine tData tCur tSrc tDst sign).δ (.seekCur outBit carry') cur =
          (.markNext carry', cur', .right) := by simp [copyMagMachine, hcurC, cur']
      exact Machine.Halts.right hδ hstep5
    have hstep23 : (copyMagMachine tData tCur tSrc tDst sign).Halts
        (.seekSrc carry) ((nxt :: mid0).reverse ++ cur :: pre.reverse) (s :: src ++ suf)
        q' outCells.reverse (mid0.length + 2 + (steps' + 2)) := by
      -- `(nxt :: mid0).reverse` is non-empty; split its head `d` and tail `A`:
      obtain ⟨d, A, hdA⟩ : ∃ d A, (nxt :: mid0).reverse = d :: A :=
        ⟨(nxt :: mid0).reverse.head (by simp), (nxt :: mid0).reverse.tail,
          (List.cons_head_tail (by simp)).symm⟩
      have hmemAll : ∀ y ∈ d :: A, y tCur = false := by
        intro y hy; rw [← hdA] at hy
        have hy' := List.mem_reverse.1 hy
        rcases List.mem_cons.1 hy' with rfl | h
        · exact hnxtC
        · exact hmid0C y h
      have hdC : d tCur = false := hmemAll d List.mem_cons_self
      have hAC : ∀ y ∈ A, y tCur = false := fun y hy => hmemAll y (List.mem_cons_of_mem d hy)
      have hlenA : A.length = mid0.length := by
        have := congrArg List.length hdA
        simp at this; omega
      have hrev : A.reverse ++ [d] = nxt :: mid0 := by
        have := congrArg List.reverse hdA
        simpa using this.symm
      have hδs : (copyMagMachine tData tCur tSrc tDst sign).δ (.seekSrc carry) s =
          (.seekCur outBit carry', s', .left) := by
        simp [copyMagMachine, hsS, x, outBit, carry', s']
      have hafter : (copyMagMachine tData tCur tSrc tDst sign).Halts
          (.seekCur outBit carry') (cur :: pre.reverse)
          (A.reverse ++ d :: s' :: (src ++ suf)) q' outCells.reverse (steps' + 2 + 1) := by
        have heq : A.reverse ++ d :: s' :: (src ++ suf) = nxt :: mid0 ++ s' :: src ++ suf := by
          rw [← hrev]; simp [List.append_assoc]
        rw [heq]
        have hδn : (copyMagMachine tData tCur tSrc tDst sign).δ (.seekCur outBit carry') nxt =
            (.seekCur outBit carry', nxt, .left) := by simp [copyMagMachine, hnxtC]
        exact Machine.Halts.left hδn hstep4
      have hskip := copyMag_seekCur_skip tData tCur tSrc tDst sign outBit carry'
        A (cur :: pre.reverse) (s' :: (src ++ suf)) d hdC hAC hafter
      rw [hdA]
      exact (Machine.Halts.left hδs (by simpa [List.append_assoc] using hskip)).congr_steps
        (by omega)
    have hstep1 : (copyMagMachine tData tCur tSrc tDst sign).Halts
        (.seekSrc carry) (cur :: pre.reverse) ((nxt :: mid0) ++ (s :: src ++ suf))
        q' outCells.reverse ((nxt :: mid0).length + (mid0.length + 2 + (steps' + 2))) :=
      copyMag_seekSrc_skip tData tCur tSrc tDst sign carry (nxt :: mid0) (cur :: pre.reverse)
        (s :: src ++ suf) (fun y hy => by
          rcases List.mem_cons.1 hy with rfl | h
          · exact hnxtS
          · exact hmid0S y h) hstep23
    refine ⟨q', outCells, (nxt :: mid0).length + (mid0.length + 2 + (steps' + 2)),
      by rw [hlen', hlenEq], ?_, ?_, ?_⟩
    · intro i hi
      rw [hout' i hi]
      have hsrcMap : (s :: src).map (· tData) = x :: src.map (· tData) := rfl
      have hlenPre' : (pre ++ [cur']).length = pre.length + 1 := by simp
      funext tr
      by_cases htrC : tr = tCur
      · rw [htrC]
        simp only [setTrack_same, hlenPre', List.length_cons]
        rw [show pre.length + 1 + src.length = pre.length + (src.length + 1) by omega]
      · simp only [setTrack_ne _ _ _ _ htrC]
        by_cases htrS : tr = tSrc
        · rw [htrS]; simp [setTrack_same]
        · simp only [setTrack_ne _ _ _ _ htrS]
          have hn' : nxt' tr = nxt tr := by simp [nxt', htrC]
          have hs' : s' tr = s tr := by simp [s', htrS]
          have hc' : cur' tr = if tr = tDst then outBit else cur tr := by
            by_cases hd : tr = tDst
            · rw [hd]; simp [cur']
            · simp [cur', hd, htrC]
          have hL1_tr :
              ((pre ++ [cur'] ++ nxt' :: (mid0 ++ [s']) ++ src ++ suf)[i]'(hlen' ▸ hi)) tr =
                if i = pre.length ∧ tr = tDst then outBit
                else ((pre ++ cur :: (nxt :: mid0) ++ (s :: src) ++ suf)[i]'(hlenEq ▸ hlen' ▸ hi)) tr := by
            have hmap1 : ((pre ++ [cur'] ++ nxt' :: (mid0 ++ [s']) ++ src ++ suf).map (· tr))[i]'(by
                simp only [List.length_map]; exact hlen' ▸ hi) =
                ((pre ++ [cur'] ++ nxt' :: (mid0 ++ [s']) ++ src ++ suf)[i]'(hlen' ▸ hi)) tr :=
              List.getElem_map _
            have hmap0 : ((pre ++ cur :: (nxt :: mid0) ++ (s :: src) ++ suf).map (· tr))[i]'(by
                simp only [List.length_map]; exact hlenEq ▸ hlen' ▸ hi) =
                ((pre ++ cur :: (nxt :: mid0) ++ (s :: src) ++ suf)[i]'(hlenEq ▸ hlen' ▸ hi)) tr :=
              List.getElem_map _
            rw [← hmap1, ← hmap0]
            have hrest : (nxt' :: (mid0 ++ [s']) ++ src ++ suf).map (· tr) =
                (nxt :: mid0 ++ s :: src ++ suf).map (· tr) := by
              simp [List.map_append, hn', hs', List.append_assoc]
            have hm1 : (pre ++ [cur'] ++ nxt' :: (mid0 ++ [s']) ++ src ++ suf).map (· tr) =
                pre.map (· tr) ++ cur' tr :: (nxt :: mid0 ++ s :: src ++ suf).map (· tr) := by
              simp [List.map_append, List.append_assoc, hn', hs']
            have hm0 : (pre ++ cur :: (nxt :: mid0) ++ (s :: src) ++ suf).map (· tr) =
                pre.map (· tr) ++ cur tr :: (nxt :: mid0 ++ s :: src ++ suf).map (· tr) := by
              simp [List.map_append, List.append_assoc]
            simp only [hm1, hm0]
            by_cases hlt : i < pre.length
            · have hne : ¬ (i = pre.length ∧ tr = tDst) := by omega
              simp only [hne, ite_false]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega)]
            · by_cases heq : i = pre.length
              · subst heq
                rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
                simp [hc']
              · have hne : ¬ (i = pre.length ∧ tr = tDst) := by omega
                simp only [hne, ite_false]
                rw [List.getElem_append_right (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                obtain ⟨d, hd⟩ : ∃ d, i - (pre.map (· tr)).length = d + 1 :=
                  ⟨i - pre.length - 1, by simp; omega⟩
                simp only [hd, List.getElem_cons_succ]
          simp only [hlenPre', List.length_cons, hsrcMap, tcStream]
          by_cases hd : tr = tDst
          · rw [hd] at hL1_tr ⊢
            by_cases hi_eq : i = pre.length
            · subst hi_eq
              have hnot1 : ¬ (pre.length + 1 ≤ pre.length ∧
                  pre.length < pre.length + 1 + src.length) := by omega
              have hyes0 : pre.length ≤ pre.length ∧
                  pre.length < pre.length + (src.length + 1) := by omega
              simp only [hnot1, hyes0, ite_false, ite_true, setTrack_same, Nat.sub_self,
                List.getD_cons_zero]
              simpa [outBit] using hL1_tr
            · by_cases hi_in : pre.length + 1 ≤ i ∧ i < pre.length + 1 + src.length
              · have hyes0 : pre.length ≤ i ∧ i < pre.length + (src.length + 1) := by omega
                have hsub : i - pre.length = (i - (pre.length + 1)) + 1 := by omega
                simp only [hi_in, hyes0, and_self, ite_true, setTrack_same, carry']
                rw [hsub]; rfl
              · have hnot0 : ¬ (pre.length ≤ i ∧ i < pre.length + (src.length + 1)) := by omega
                simp only [hi_in, hnot0, ite_false]
                simpa [hi_eq, List.append_assoc, List.cons_append] using hL1_tr
          · have hne : ¬ (i = pre.length ∧ tr = tDst) := fun h => hd h.2
            split_ifs <;>
              simp only [setTrack_ne _ _ _ _ hd, hL1_tr, hne, ite_false]
    · simpa [List.append_assoc] using hstep1
    · have hmid_le : mid0.length + 3 ≤ (pre ++ cur :: (nxt :: mid0) ++ (s :: src) ++ suf).length := by
        simp; omega
      rw [hlenEq] at hsteps'
      simp only [List.length_cons] at hsteps' ⊢
      nlinarith

/-- Complete `copyMagMachine.prog` run on a marked tape of length `≥ 2` where `tCur` is set only at
index `0` and `tSrc` is set only on `[pos + 1, pos + 1 + len)` with `1 ≤ pos`. -/
private theorem copyMag_prog_reach (hCurSrc : tCur ≠ tSrc) (hDstCur : tDst ≠ tCur)
    (hDstSrc : tDst ≠ tSrc)
    (cs : List (Cell w)) (pos len : ℕ) (hpos : 1 ≤ pos) (hbound : pos + 1 + len ≤ cs.length)
    (hm : Marked cs)
    (hcur : ∀ i (hi : i < cs.length), cs[i] tCur = decide (i = 0))
    (hsrc : ∀ i (hi : i < cs.length), cs[i] tSrc = decide (pos + 1 ≤ i ∧ i < pos + 1 + len)) :
    ∃ (outCells : List (Cell w)) (steps : ℕ) (hlen : outCells.length = cs.length),
      (∀ i (hi : i < outCells.length),
        outCells[i] =
          let orig := cs[i]'(hlen ▸ hi)
          let c1 := if i < len then
            setTrack orig tDst
              ((tcStream sign sign ((cs.drop (pos + 1)).take len |>.map (· tData))).getD i false)
            else orig
          let c2 := setTrack c1 tSrc false
          setTrack c2 tCur (decide (i = len))) ∧
      Reach ((copyMagMachine tData tCur tSrc tDst sign).prog (.rewind sign) fun _ => false)
        (rest cs []) [] (· = ⟨rest outCells [], [], false⟩)
        ((copyMagMachine tData tCur tSrc tDst sign).progTime steps) ∧
      steps ≤ (2 * len + 2) * cs.length := by
  obtain ⟨m, u, rfl, hm0, hu0⟩ := hm
  have huNe : u ≠ [] := by
    intro h; subst h; simp at hbound; omega
  -- Split `m :: u = m :: mid ++ src ++ suf` where `mid` has length `pos`, `src` has length `len`.
  let mid := u.take pos
  let src := (u.drop pos).take len
  let suf := (u.drop pos).drop len
  have hmidLen : mid.length = pos := by
    simp only [List.length_cons] at hbound
    simp [mid]; omega
  have hsrcLen : src.length = len := by
    simp only [List.length_cons] at hbound
    simp [src]; omega
  have huSplit : u = mid ++ src ++ suf := by
    simp only [mid, src, suf, List.append_assoc, List.take_append_drop]
  have hcsSplit : m :: u = [] ++ m :: mid ++ src ++ suf := by
    simp [huSplit, List.append_assoc]
  have hmidNe : mid ≠ [] := by intro h; simp [h] at hmidLen; omega
  have hmC : m tCur = true := hcur 0 (by simp)
  have hmS : m tSrc = false := by
    have h0 := hsrc 0 (by simp)
    have hnot : ¬ (pos + 1 ≤ 0 ∧ 0 < pos + 1 + len) := by omega
    simpa [hnot] using h0
  have hmidC : ∀ x ∈ mid, x tCur = false := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have hj' : j + 1 < (m :: u).length := by simp [mid] at hj; simp; omega
    have hget : (m :: u)[j + 1]'hj' = mid[j]'hj := by simp [mid, List.getElem_take]
    rw [← hget, hcur (j + 1) hj']; simp
  have hmidS : ∀ x ∈ mid, x tSrc = false := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have hj' : j + 1 < (m :: u).length := by simp [mid] at hj; simp; omega
    have hget : (m :: u)[j + 1]'hj' = mid[j]'hj := by simp [mid, List.getElem_take]
    rw [← hget, hsrc (j + 1) hj']
    have hnot : ¬ (pos + 1 ≤ j + 1 ∧ j + 1 < pos + 1 + len) := by simp [mid] at hj; omega
    exact decide_eq_false hnot
  have hsrcC : ∀ x ∈ src, x tCur = false := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have hj' : pos + 1 + j < (m :: u).length := by omega
    have hget : (m :: u)[pos + 1 + j]'hj' = src[j]'hj := by
      simp only [src, List.getElem_take, List.getElem_drop]
      have hsub : pos + 1 + j = (pos + j) + 1 := by omega
      simp [hsub]
    rw [← hget, hcur (pos + 1 + j) hj']
    have : pos + 1 + j ≠ 0 := by omega
    simp [this]
  have hsrcS : ∀ x ∈ src, x tSrc = true := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have hj' : pos + 1 + j < (m :: u).length := by omega
    have hget : (m :: u)[pos + 1 + j]'hj' = src[j]'hj := by
      simp only [src, List.getElem_take, List.getElem_drop]
      have hsub : pos + 1 + j = (pos + j) + 1 := by omega
      simp [hsub]
    rw [← hget, hsrc (pos + 1 + j) hj']
    have : pos + 1 ≤ pos + 1 + j ∧ pos + 1 + j < pos + 1 + len := by omega
    simp [this]
  have hsufC : ∀ x ∈ suf, x tCur = false := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have hj' : pos + 1 + len + j < (m :: u).length := by simp [suf] at hj; simp; omega
    have hget : (m :: u)[pos + 1 + len + j]'hj' = suf[j]'hj := by
      simp only [suf, List.getElem_drop]
      have hsub : pos + 1 + len + j = (pos + (len + j)) + 1 := by omega
      simp [hsub]
    rw [← hget, hcur (pos + 1 + len + j) hj']
    have : pos + 1 + len + j ≠ 0 := by omega
    simp [this]
  have hsufS : ∀ x ∈ suf, x tSrc = false := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have hj' : pos + 1 + len + j < (m :: u).length := by simp [suf] at hj; simp; omega
    have hget : (m :: u)[pos + 1 + len + j]'hj' = suf[j]'hj := by
      simp only [suf, List.getElem_drop]
      have hsub : pos + 1 + len + j = (pos + (len + j)) + 1 := by omega
      simp [hsub]
    rw [← hget, hsrc (pos + 1 + len + j) hj']
    have : ¬ (pos + 1 ≤ pos + 1 + len + j ∧ pos + 1 + len + j < pos + 1 + len) := by omega
    simp [this]
  obtain ⟨q', outCells, steps₁, hlen₁, hout₁, hhalts₁, hsteps₁⟩ :=
    copyMag_loop tData tCur tSrc tDst sign hCurSrc hDstCur hDstSrc
      sign [] m mid src suf hmidNe (by simp) (by simp) hmC hmS hmidC hmidS hsrcC hsrcS hsufC hsufS
  -- Now prepend the rewind from the last cell of `m :: u`:
  obtain ⟨u', z, hu_last⟩ := exists_append_singleton huNe
  have hcs_last : m :: u = (m :: u') ++ [z] := by simp [hu_last]
  have hz0 : z 0 = false := hu0 z (by rw [hu_last]; simp)
  have hu'0 : ∀ x ∈ u'.reverse, x 0 = false := fun x hx =>
    hu0 x (by rw [hu_last]; exact List.mem_append_left _ (List.mem_reverse.1 hx))
  have hrev_eq : u'.reverse.reverse ++ z :: [] = mid ++ src ++ suf := by
    simp [← hu_last, huSplit]
  have hrewind := copyMag_rewind_halts tData tCur tSrc tDst sign sign u'.reverse [] m z hm0 hz0 hu'0
    (by rw [hrev_eq]; exact hhalts₁)
  have hprog := (copyMagMachine tData tCur tSrc tDst sign).reach_prog (Nat.pos_of_neZero w) []
    (post := fun _ => false) (fun _ => rfl)
    (xs := m :: u') (z := z) (by simpa [List.reverse_cons] using hrewind)
  have hprog' : Reach ((copyMagMachine tData tCur tSrc tDst sign).prog (.rewind sign) fun _ => false)
      (rest (m :: u) []) [] (· = ⟨rest outCells [], [], false⟩)
      ((copyMagMachine tData tCur tSrc tDst sign).progTime (u'.reverse.length + 2 + steps₁)) := by
    rw [hcs_last]
    exact hprog.mono (fun t ht => by simpa [rest] using ht) (by simp)
  have hlenOut : outCells.length = (m :: u).length := by rw [hlen₁, ← hcsSplit]
  have hsrcEq : src = ((m :: u).drop (pos + 1)).take len := by
    simp [src, List.drop_succ_cons]
  refine ⟨outCells, u'.reverse.length + 2 + steps₁, hlenOut, ?_, hprog', ?_⟩
  · intro i hi
    have h := hout₁ i hi
    simp only [List.length_nil, Nat.zero_le, true_and, zero_add, Nat.sub_zero, hsrcLen] at h
    rw [h]
    have hgetEq : ([] ++ m :: mid ++ src ++ suf)[i]'(hlen₁ ▸ hi) = (m :: u)[i]'(hlenOut ▸ hi) :=
      List.getElem_of_eq hcsSplit.symm _
    rw [hgetEq, hsrcEq]
  · have hlen_u' : u'.reverse.length + 2 = (m :: u).length := by
      rw [hcs_last]; simp
    rw [← hcsSplit, hsrcLen] at hsteps₁
    nlinarith

end CopyMagProof

/-! ### Specifications of the three unpacking transducers -/

/-- Index-wise specification of `markCompStage` when the first `tSep = true` is at `pos ≥ 1`
followed by `len` cells with `tSep = false` and then either the end of tape or `tSep = true`. -/
private theorem markComp_spec (tData tSep tCur tSrc : Fin w)
    (hSep0 : tSep ≠ 0) (hCur0 : tCur ≠ 0) (hSrc0 : tSrc ≠ 0)
    (cs : List (Cell w)) (pos len : ℕ) (hpos : 1 ≤ pos) (hbound : pos + 1 + len ≤ cs.length)
    (hm : Marked cs)
    (hsepBefore : ∀ i (hi : i < cs.length), i < pos → cs[i] tSep = false)
    (hsepAt : (cs[pos]'(by omega)) tSep = true)
    (hsepMag : ∀ i (hi : i < cs.length), pos + 1 ≤ i → i < pos + 1 + len → cs[i] tSep = false)
    (hsepAfter : ∀ (h : pos + 1 + len < cs.length), (cs[pos + 1 + len]'h) tSep = true) :
    let st := markCompStage tData tSep tCur tSrc hSep0 hCur0 hSrc0
    (st.out cs).length = cs.length ∧
    st.bit cs = (cs[pos]'(by omega)) tData ∧
    ∀ i (hi : i < cs.length),
      (st.out cs)[i]'(by simp [st, markCompStage, Transducer.rightStage, hi]) =
        let c0 := if i = 0 then setTrack (cs[i]'hi) tCur true else cs[i]'hi
        if i = pos then setTrack c0 tSep false
        else if pos + 1 ≤ i ∧ i < pos + 1 + len then setTrack c0 tSrc true
        else c0 := by
  intro st
  -- Prove a general invariant for `Transducer.run` over any suffix `cs.drop j`.
  let T := markCompTransducer tData tSep tCur tSrc
  let sign := (cs[pos]'(by omega)) tData
  have hcs0 : ∀ i (hi : i < cs.length), cs[i] 0 = decide (i = 0) := by
    obtain ⟨m, u, rfl, hm0, hu0⟩ := hm
    intro i hi
    rcases i with _ | i
    · simp [hm0]
    · simp [hu0 _ (List.getElem_mem _)]
  -- Compute state after prefix of length `j`
  let stAt (j : ℕ) : Bool × Bool × Bool :=
    if j ≤ pos then (false, false, false)
    else if j ≤ pos + 1 + len then (true, true, sign)
    else (true, false, sign)
  have hrun : ∀ (j : ℕ) (hj : j ≤ cs.length),
      (T.run (stAt j) (cs.drop j)).1.2.2 = sign ∧
      (∀ d (hd : j + d < cs.length),
        (T.run (stAt j) (cs.drop j)).2[d]'(by simp; omega) =
          let i := j + d
          let c0 := if i = 0 then setTrack (cs[i]'hd) tCur true else cs[i]'hd
          if i = pos then setTrack c0 tSep false
          else if pos + 1 ≤ i ∧ i < pos + 1 + len then setTrack c0 tSrc true
          else c0) := by
    intro j hj
    -- Induction on `cs.length - j`
    obtain ⟨rem, hrem⟩ : ∃ rem, cs.length - j = rem := ⟨cs.length - j, rfl⟩
    induction rem generalizing j with
    | zero =>
      have hj_eq : j = cs.length := by omega
      subst hj_eq
      refine ⟨?_, fun d hd => by omega⟩
      rw [List.drop_length]
      have hgt : ¬ cs.length ≤ pos := by omega
      by_cases hle : cs.length ≤ pos + 1 + len
      · simp [stAt, hgt, hle, T]
      · simp [stAt, hgt, hle, T]
    | succ rem ih =>
      have hj_lt : j < cs.length := by omega
      have hdrop : cs.drop j = cs[j]'hj_lt :: cs.drop (j + 1) := List.drop_eq_getElem_cons hj_lt
      have hstep : T.step (stAt j) (cs[j]'hj_lt) =
          (stAt (j + 1),
            let c0 := if j = 0 then setTrack (cs[j]'hj_lt) tCur true else cs[j]'hj_lt
            if j = pos then setTrack c0 tSep false
            else if pos + 1 ≤ j ∧ j < pos + 1 + len then setTrack c0 tSrc true
            else c0) := by
        simp only [T, markCompTransducer, hcs0 j hj_lt, decide_eq_true_eq]
        by_cases hlt : j < pos
        · have hle1 : j ≤ pos := by omega
          have hle2 : j + 1 ≤ pos := by omega
          have hne : j ≠ pos := by omega
          have hnot : ¬ (pos + 1 ≤ j ∧ j < pos + 1 + len) := by omega
          simp [stAt, hle1, hle2, hne, hnot, hsepBefore j hj_lt hlt]
        · by_cases heq : j = pos
          · subst j
            have hle1 : pos ≤ pos := le_rfl
            have hgt2 : ¬ pos + 1 ≤ pos := by omega
            have hle3 : pos + 1 ≤ pos + 1 + len := by omega
            simp [stAt, hle1, hgt2, hle3, hsepAt, sign]
          · by_cases hmag : j < pos + 1 + len
            · have hgt1 : ¬ j ≤ pos := by omega
              have hle1 : j ≤ pos + 1 + len := by omega
              have hgt2 : ¬ j + 1 ≤ pos := by omega
              have hle2 : j + 1 ≤ pos + 1 + len := by omega
              have hge : pos + 1 ≤ j := by omega
              simp [stAt, hgt1, hle1, hgt2, hle2, hge, hmag, heq, hsepMag j hj_lt hge hmag]
            · by_cases hafter : j = pos + 1 + len
              · subst j
                have hgt1 : ¬ pos + 1 + len ≤ pos := by omega
                have hle1 : pos + 1 + len ≤ pos + 1 + len := le_rfl
                have hgt2 : ¬ pos + 1 + len + 1 ≤ pos := by omega
                have hgt3 : ¬ pos + 1 + len + 1 ≤ pos + 1 + len := by omega
                have hnot : ¬ (pos + 1 ≤ pos + 1 + len ∧ pos + 1 + len < pos + 1 + len) := by omega
                simp [stAt, hgt1, hle1, hgt2, hgt3, heq, hnot, hsepAfter hj_lt]
              · have hgt1 : ¬ j ≤ pos := by omega
                have hgt2 : ¬ j ≤ pos + 1 + len := by omega
                have hgt3 : ¬ j + 1 ≤ pos := by omega
                have hgt4 : ¬ j + 1 ≤ pos + 1 + len := by omega
                simp [stAt, hgt1, hgt2, hgt3, hgt4, heq]
                intro _ h; exact absurd h hmag
      have hrun_eq : T.run (stAt j) (cs.drop j) =
          ((T.run (stAt (j + 1)) (cs.drop (j + 1))).1,
            (let c0 := if j = 0 then setTrack (cs[j]'hj_lt) tCur true else cs[j]'hj_lt
             if j = pos then setTrack c0 tSep false
             else if pos + 1 ≤ j ∧ j < pos + 1 + len then setTrack c0 tSrc true
             else c0) :: (T.run (stAt (j + 1)) (cs.drop (j + 1))).2) := by
        rw [hdrop, Transducer.run_cons, hstep]
      obtain ⟨hsign', hcells'⟩ := ih (j + 1) (by omega) (by omega)
      refine ⟨by rw [hrun_eq]; exact hsign', fun d hd => ?_⟩
      have hrun2 : (T.run (stAt j) (cs.drop j)).2 =
          (let c0 := if j = 0 then setTrack (cs[j]'hj_lt) tCur true else cs[j]'hj_lt
           if j = pos then setTrack c0 tSep false
           else if pos + 1 ≤ j ∧ j < pos + 1 + len then setTrack c0 tSrc true
           else c0) :: (T.run (stAt (j + 1)) (cs.drop (j + 1))).2 := by
        rw [hrun_eq]
      simp only [hrun2]
      rcases d with _ | d
      · simp
      · simp only [List.getElem_cons_succ]
        have h := hcells' d (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 d] using h
  obtain ⟨hsign, hcells⟩ := hrun 0 (Nat.zero_le _)
  have hst0 : stAt 0 = T.init := by simp [stAt, T, markCompTransducer]
  refine ⟨by simp [st, markCompStage, Transducer.rightStage],
    by simpa [st, markCompStage, Transducer.rightStage, hst0] using hsign, fun i hi => ?_⟩
  simpa [st, markCompStage, Transducer.rightStage, hst0] using hcells i (by omega)

/-- Index-wise specification of `signExtStage` when `tCur` is set only at `len`. -/
private theorem signExt_spec (tCur tDst : Fin w) (sign : Bool)
    (hCur0 : tCur ≠ 0) (hDst0 : tDst ≠ 0)
    (cs : List (Cell w)) (len : ℕ) (hlen : len ≤ cs.length)
    (hcur : ∀ i (hi : i < cs.length), cs[i] tCur = decide (i = len)) :
    let st := signExtStage tCur tDst sign hCur0 hDst0
    (st.out cs).length = cs.length ∧
    ∀ i (hi : i < cs.length),
      (st.out cs)[i]'(by simp [st, signExtStage, Transducer.rightStage, hi]) =
        if len ≤ i then setTrack (setTrack (cs[i]'hi) tCur false) tDst sign
        else cs[i]'hi := by
  intro st
  let T := signExtTransducer tCur tDst sign
  have hrun : ∀ (j : ℕ) (hj : j ≤ cs.length),
      ∀ d (hd : j + d < cs.length),
        (T.run (decide (len < j)) (cs.drop j)).2[d]'(by simp; omega) =
          let i := j + d
          if len ≤ i then setTrack (setTrack (cs[i]'hd) tCur false) tDst sign
          else cs[i]'hd := by
    intro j hj
    obtain ⟨rem, hrem⟩ : ∃ rem, cs.length - j = rem := ⟨cs.length - j, rfl⟩
    induction rem generalizing j with
    | zero => intro d hd; omega
    | succ rem ih =>
      have hj_lt : j < cs.length := by omega
      have hdrop : cs.drop j = cs[j]'hj_lt :: cs.drop (j + 1) := List.drop_eq_getElem_cons hj_lt
      have hstep : T.step (decide (len < j)) (cs[j]'hj_lt) =
          (decide (len < j + 1),
            if len ≤ j then setTrack (setTrack (cs[j]'hj_lt) tCur false) tDst sign
            else cs[j]'hj_lt) := by
        simp only [T, signExtTransducer, hcur j hj_lt]
        by_cases hlt : j < len
        · have h1 : ¬ len < j := by omega
          have h2 : ¬ len < j + 1 := by omega
          have h3 : ¬ len ≤ j := by omega
          have h4 : j ≠ len := by omega
          simp [h1, h2, h3, h4]
        · by_cases heq : j = len
          · subst heq
            simp
          · have h1 : len < j := by omega
            have h2 : len < j + 1 := by omega
            have h3 : len ≤ j := by omega
            have h4 : j ≠ len := by omega
            simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.false_eq_true, ite_true,
              ite_false]
            exact Prod.ext rfl (by
              funext tr
              by_cases htrD : tr = tDst
              · rw [htrD]; simp
              · by_cases htrC : tr = tCur
                · rw [htrC] at htrD ⊢; simp [htrD, hcur j hj_lt, h4]
                · simp [htrD, htrC])
      intro d hd
      have hrun_eq : (T.run (decide (len < j)) (cs.drop j)).2 =
          (if len ≤ j then setTrack (setTrack (cs[j]'hj_lt) tCur false) tDst sign else cs[j]'hj_lt) ::
          (T.run (decide (len < j + 1)) (cs.drop (j + 1))).2 := by
        rw [hdrop, Transducer.run_cons, hstep]
      simp only [hrun_eq]
      rcases d with _ | d
      · simp
      · simp only [List.getElem_cons_succ]
        have h := ih (j + 1) (by omega) (by omega) d (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 d] using h
  refine ⟨by simp [st, signExtStage, Transducer.rightStage], fun i hi => ?_⟩
  have h := hrun 0 (Nat.zero_le _) i (by omega)
  simpa [st, signExtStage, Transducer.rightStage, T, signExtTransducer] using h

/-- Index-wise specification of `clearTrackStage`. -/
private theorem clearTrack_spec (tr : Fin w) (htr0 : tr ≠ 0) (cs : List (Cell w)) :
    let st := clearTrackStage tr htr0
    (st.out cs).length = cs.length ∧
    ∀ i (hi : i < cs.length),
      (st.out cs)[i]'(by simp [st, clearTrackStage, Transducer.rightStage, hi]) =
        setTrack (cs[i]'hi) tr false := by
  intro st
  let T := clearTrackTransducer tr
  have hrun : ∀ (s : Bool) (l : List (Cell w)),
      (T.run s l).2 = l.map (fun c => setTrack c tr false) := by
    intro s l
    induction l generalizing s with
    | nil => rfl
    | cons c l ih =>
      rw [Transducer.run_cons]
      exact congrArg (setTrack c tr false :: ·) (ih false)
  refine ⟨by simp [st, clearTrackStage, Transducer.rightStage], fun i hi => ?_⟩
  have hout : st.out cs = cs.map (fun c => setTrack c tr false) := hrun false cs
  rw [List.getElem_of_eq hout, List.getElem_map]

/-! ### Component unpacking invariant and full `prepRestProg` -/

/-- Exact position of component `r`'s sign bit in `parsedTape`. -/
def compPos {k : ℕ} (b : Fin k → ℤ) (r : ℕ) : ℕ :=
  1 + ∑ i : Fin k, if i.val < r then intLen (b i) else 0

theorem compPos_zero {k : ℕ} (b : Fin k → ℤ) : compPos b 0 = 1 := by
  simp [compPos]

theorem compPos_succ {k : ℕ} (b : Fin k → ℤ) {r : ℕ} (hr : r < k) :
    compPos b (r + 1) = compPos b r + intLen (b ⟨r, hr⟩) := by
  unfold compPos
  have hsplit : (∑ i : Fin k, if i.val < r + 1 then intLen (b i) else 0) =
      (∑ i : Fin k, if i.val < r then intLen (b i) else 0) + intLen (b ⟨r, hr⟩) := by
    have hsingle : intLen (b ⟨r, hr⟩) =
        ∑ i : Fin k, if i = ⟨r, hr⟩ then intLen (b i) else 0 := by simp
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hlt : i.val < r
    · have hne : i ≠ ⟨r, hr⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
      have hlt' : i.val < r + 1 := by omega
      simp [hlt, hlt', hne]
    · by_cases heq : i.val = r
      · have hi : i = ⟨r, hr⟩ := Fin.ext heq
        have hlt' : i.val < r + 1 := by omega
        simp [hlt, hlt', hi]
      · have hne : i ≠ ⟨r, hr⟩ := fun h => heq (congrArg Fin.val h)
        have hlt' : ¬ i.val < r + 1 := by omega
        simp [hlt, hlt', hne]
  omega

theorem compPos_k {k : ℕ} (b : Fin k → ℤ) : compPos b k = inputLen b := by
  unfold compPos inputLen
  have : ∀ i : Fin k, i.val < k := fun i => i.isLt
  simp [this]

theorem compPos_le_inputLen {k : ℕ} (b : Fin k → ℤ) (r : ℕ) :
    compPos b r ≤ inputLen b := by
  unfold compPos inputLen
  have h : (∑ i : Fin k, if i.val < r then intLen (b i) else 0) ≤ ∑ i : Fin k, intLen (b i) :=
    Finset.sum_le_sum fun i _ => by split_ifs <;> omega
  omega

/-- Properties of `parsedTape` on `tData` and `tSep` for component `r`. -/
private theorem parsedTape_comp_spec (tData tSep : Fin w) (hDS : tData ≠ tSep)
    {k : ℕ} (b : Fin k → ℤ) (r : Fin k) :
    let pt := parsedTape w tData tSep b
    (pt[compPos b r.val]'(by
        rw [length_parsedTape]
        have h1 := compPos_succ b r.isLt
        have h2 := compPos_le_inputLen b (r.val + 1)
        have h3 := one_le_intLen (b r)
        simp only [Fin.eta] at h1
        omega)) tSep = true ∧
    (pt[compPos b r.val]'(by
        rw [length_parsedTape]
        have h1 := compPos_succ b r.isLt
        have h2 := compPos_le_inputLen b (r.val + 1)
        have h3 := one_le_intLen (b r)
        simp only [Fin.eta] at h1
        omega)) tData = decide (b r < 0) ∧
    (∀ j (hj : j < (b r).natAbs.size),
      (pt[compPos b r.val + 1 + j]'(by
          rw [length_parsedTape]
          have h1 := compPos_succ b r.isLt
          have h2 := compPos_le_inputLen b (r.val + 1)
          simp only [Fin.eta, intLen] at h1
          omega)) tSep = false ∧
      (pt[compPos b r.val + 1 + j]'(by
          rw [length_parsedTape]
          have h1 := compPos_succ b r.isLt
          have h2 := compPos_le_inputLen b (r.val + 1)
          simp only [Fin.eta, intLen] at h1
          omega)) tData = (magBits (b r).natAbs)[j]'(by
            rw [length_magBits]; exact hj)) := by
  -- Prove the corresponding fact on `parseTuple` by induction on `k`.
  have reindex (xs : List (Cell w)) {i j : ℕ} (e : i = j) (h : i < xs.length) :
      xs[i] = xs[j]'(e ▸ h) := by subst j; rfl
  have htuple : ∀ {k : ℕ} (b : Fin k → ℤ) (r : Fin k),
      let pt := parseTuple w tData tSep b
      let p := ∑ i : Fin k, if i.val < r.val then intLen (b i) else 0
      (pt[p]'(by
          rw [length_parseTuple]
          have h1 := compPos_succ b r.isLt
          have h2 := compPos_le_inputLen b (r.val + 1)
          have h3 := one_le_intLen (b r)
          simp only [compPos, inputLen, Fin.eta] at h1 h2; omega)) tSep = true ∧
      (pt[p]'(by
          rw [length_parseTuple]
          have h1 := compPos_succ b r.isLt
          have h2 := compPos_le_inputLen b (r.val + 1)
          have h3 := one_le_intLen (b r)
          simp only [compPos, inputLen, Fin.eta] at h1 h2; omega)) tData = decide (b r < 0) ∧
      (∀ j (hj : j < (b r).natAbs.size),
        (pt[p + 1 + j]'(by
            rw [length_parseTuple]
            have h1 := compPos_succ b r.isLt
            have h2 := compPos_le_inputLen b (r.val + 1)
            simp only [compPos, inputLen, Fin.eta] at h1 h2
            have hint : intLen (b r) = (b r).natAbs.size + 1 := by unfold intLen; omega
            omega)) tSep = false ∧
        (pt[p + 1 + j]'(by
            rw [length_parseTuple]
            have h1 := compPos_succ b r.isLt
            have h2 := compPos_le_inputLen b (r.val + 1)
            simp only [compPos, inputLen, Fin.eta] at h1 h2
            have hint : intLen (b r) = (b r).natAbs.size + 1 := by unfold intLen; omega
            omega)) tData =
          (magBits (b r).natAbs)[j]'(by rw [length_magBits]; exact hj)) := by
    intro k b
    induction k with
    | zero => intro r; exact r.elim0
    | succ k ih =>
      intro r
      refine Fin.cases ?_ (fun r' => ?_) r
      · -- `r = 0`: the first frame in `parseTuple`
        have hp0 : (∑ i : Fin (k + 1), if i.val < (0 : Fin (k + 1)).val then intLen (b i) else 0) = 0 := by
          simp
        have hpf : ∀ (s : Bool) (l : List Bool) (j : ℕ) (hj : j < l.length),
            (parseFrame w tData tSep s l)[j]'(by rw [length_parseFrame]; exact hj) =
              parseCell w tData tSep (if j = 0 then s else false) (l[j]'hj) := by
          intro s l
          induction l generalizing s with
          | nil => intro j hj; simp at hj
          | cons x xs ihl =>
            intro j hj
            rcases j with _ | j
            · simp [parseFrame]
            · simp [parseFrame, ihl false j (by simp at hj; omega)]
        dsimp only
        erw [reindex (parseTuple w tData tSep b) hp0]
        simp only [parseTuple, ordBits]
        refine ⟨?_, ?_, fun j hj => ?_⟩
        · have h0lt : 0 < (parseFrame w tData tSep true
              (decide (b 0 < 0) :: magBits (b 0).natAbs)).length := by
            rw [length_parseFrame]; simp
          erw [List.getElem_append_left h0lt]
          change parseCell w tData tSep true (decide (b 0 < 0)) tSep = true
          simp [parseCell, hDS.symm]
        · have h0lt : 0 < (parseFrame w tData tSep true
              (decide (b 0 < 0) :: magBits (b 0).natAbs)).length := by
            rw [length_parseFrame]; simp
          erw [List.getElem_append_left h0lt]
          change parseCell w tData tSep true (decide (b 0 < 0)) tData = decide (b 0 < 0)
          simp [parseCell]
        · have hj' : 1 + j < (parseFrame w tData tSep true
              (decide (b 0 < 0) :: magBits (b 0).natAbs)).length := by
            rw [length_parseFrame]; simp [length_magBits]; omega
          erw [reindex (parseFrame w tData tSep true (decide (b 0 < 0) :: magBits (b 0).natAbs) ++ parseTuple w tData tSep (fun i => b i.succ)) (congrArg (fun n => n + 1 + j) hp0), List.getElem_append_left hj', hpf true (decide (b 0 < 0) :: magBits (b 0).natAbs) (1 + j) (by simp [length_magBits]; omega)]
          have h1j : 1 + j = j + 1 := by omega
          simp [parseCell, hDS.symm, h1j]
      · -- `r = r'.succ`: shift by `intLen (b 0)`
        have hsum : (∑ i : Fin (k + 1), if i.val < r'.succ.val then intLen (b i) else 0) =
            intLen (b 0) + ∑ i : Fin k, if i.val < r'.val then intLen (b i.succ) else 0 := by
          rw [Fin.sum_univ_succ]
          simp
        have hlen0 : (parseFrame w tData tSep true (ordBits (b 0))).length = intLen (b 0) := by
          rw [length_parseFrame, length_ordBits]
        obtain ⟨hs, hd, hmag⟩ := ih (fun i => b i.succ) r'
        simp only [parseTuple]
        refine ⟨?_, ?_, fun j hj => ?_⟩
        · have hge : (parseFrame w tData tSep true (ordBits (b 0))).length ≤
              ∑ i : Fin (k + 1), if i.val < r'.succ.val then intLen (b i) else 0 := by
            rw [hlen0, hsum]; omega
          have hsub : (∑ i : Fin (k + 1), if i.val < r'.succ.val then intLen (b i) else 0) -
              (parseFrame w tData tSep true (ordBits (b 0))).length =
              ∑ i : Fin k, if i.val < r'.val then intLen (b i.succ) else 0 := by
            rw [hlen0, hsum]; omega
          erw [List.getElem_append_right hge]
          erw [reindex (parseTuple w tData tSep (fun i => b i.succ)) hsub]
          exact hs
        · have hge : (parseFrame w tData tSep true (ordBits (b 0))).length ≤
              ∑ i : Fin (k + 1), if i.val < r'.succ.val then intLen (b i) else 0 := by
            rw [hlen0, hsum]; omega
          have hsub : (∑ i : Fin (k + 1), if i.val < r'.succ.val then intLen (b i) else 0) -
              (parseFrame w tData tSep true (ordBits (b 0))).length =
              ∑ i : Fin k, if i.val < r'.val then intLen (b i.succ) else 0 := by
            rw [hlen0, hsum]; omega
          erw [List.getElem_append_right hge]
          erw [reindex (parseTuple w tData tSep (fun i => b i.succ)) hsub]
          exact hd
        · have hge : (parseFrame w tData tSep true (ordBits (b 0))).length ≤
              (∑ i : Fin (k + 1), if i.val < r'.succ.val then intLen (b i) else 0) + 1 + j := by
            rw [hlen0, hsum]; omega
          have hsub : (∑ i : Fin (k + 1), if i.val < r'.succ.val then intLen (b i) else 0) + 1 + j -
              (parseFrame w tData tSep true (ordBits (b 0))).length =
              (∑ i : Fin k, if i.val < r'.val then intLen (b i.succ) else 0) + 1 + j := by
            rw [hlen0, hsum]; omega
          erw [List.getElem_append_right hge]
          erw [reindex (parseTuple w tData tSep (fun i => b i.succ)) hsub]
          exact hmag j hj
  obtain ⟨hs, hd, hmag⟩ := htuple b r
  dsimp only
  simp only [parsedTape, compPos]
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · have h1 : 1 + ∑ i : Fin k, (if i.val < r.val then intLen (b i) else 0) =
        (∑ i : Fin k, if i.val < r.val then intLen (b i) else 0) + 1 := by omega
    have h2 : (initCell w :: parseTuple w tData tSep b)[
        1 + ∑ i : Fin k, if i.val < r.val then intLen (b i) else 0]'(by
          rw [List.length_cons, length_parseTuple]
          have h1 := compPos_succ b r.isLt; have h2 := compPos_le_inputLen b (r.val + 1)
          have h3 := one_le_intLen (b r); simp only [compPos, inputLen, Fin.eta] at h1 h2; omega) =
        (initCell w :: parseTuple w tData tSep b)[
        (∑ i : Fin k, if i.val < r.val then intLen (b i) else 0) + 1]'(by
          rw [List.length_cons, length_parseTuple]
          have h1 := compPos_succ b r.isLt; have h2 := compPos_le_inputLen b (r.val + 1)
          have h3 := one_le_intLen (b r); simp only [compPos, inputLen, Fin.eta] at h1 h2; omega) := by
      congr 1
    erw [h2]; exact hs
  · have h1 : 1 + ∑ i : Fin k, (if i.val < r.val then intLen (b i) else 0) =
        (∑ i : Fin k, if i.val < r.val then intLen (b i) else 0) + 1 := by omega
    have h2 : (initCell w :: parseTuple w tData tSep b)[
        1 + ∑ i : Fin k, if i.val < r.val then intLen (b i) else 0]'(by
          rw [List.length_cons, length_parseTuple]
          have h1 := compPos_succ b r.isLt; have h2 := compPos_le_inputLen b (r.val + 1)
          have h3 := one_le_intLen (b r); simp only [compPos, inputLen, Fin.eta] at h1 h2; omega) =
        (initCell w :: parseTuple w tData tSep b)[
        (∑ i : Fin k, if i.val < r.val then intLen (b i) else 0) + 1]'(by
          rw [List.length_cons, length_parseTuple]
          have h1 := compPos_succ b r.isLt; have h2 := compPos_le_inputLen b (r.val + 1)
          have h3 := one_le_intLen (b r); simp only [compPos, inputLen, Fin.eta] at h1 h2; omega) := by
      congr 1
    erw [h2]; exact hd
  · have h1 : 1 + (∑ i : Fin k, if i.val < r.val then intLen (b i) else 0) + 1 + j =
        ((∑ i : Fin k, if i.val < r.val then intLen (b i) else 0) + 1 + j) + 1 := by omega
    have h2 : (initCell w :: parseTuple w tData tSep b)[
        1 + (∑ i : Fin k, if i.val < r.val then intLen (b i) else 0) + 1 + j]'(by
          rw [List.length_cons, length_parseTuple]
          have h1 := compPos_succ b r.isLt; have h2 := compPos_le_inputLen b (r.val + 1)
          simp only [compPos, inputLen, Fin.eta] at h1 h2
          have hint : intLen (b r) = (b r).natAbs.size + 1 := by unfold intLen; omega
          omega) =
        (initCell w :: parseTuple w tData tSep b)[
        ((∑ i : Fin k, if i.val < r.val then intLen (b i) else 0) + 1 + j) + 1]'(by
          rw [List.length_cons, length_parseTuple]
          have h1 := compPos_succ b r.isLt; have h2 := compPos_le_inputLen b (r.val + 1)
          simp only [compPos, inputLen, Fin.eta] at h1 h2
          have hint : intLen (b r) = (b r).natAbs.size + 1 := by unfold intLen; omega
          omega) := by
      congr 1
    erw [h2]; exact hmag j hj

/-- Track index `1 + r.val` for `r : Fin k` when `k + 1 ≤ w`. -/
def rhsTrackOf {k : ℕ} (hk : k + 1 ≤ w) (r : Fin k) : Fin w :=
  ⟨1 + r.val, by omega⟩

theorem rhsTrackOf_ne_zero {k : ℕ} (hk : k + 1 ≤ w) (r : Fin k) :
    rhsTrackOf hk r ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [rhsTrackOf] at this

/-- Invariant after unpacking the first `r` components of `b : Fin k → ℤ`. -/
structure UnpackInv {k : ℕ} (hk : k + 1 ≤ w) (tData tSep tCur tSrc : Fin w)
    (b : Fin k → ℤ) (r : ℕ) (cs : List (Cell w)) : Prop where
  len : cs.length = inputLen b
  mark : ∀ i (hi : i < cs.length), cs[i] 0 = decide (i = 0)
  cur : ∀ i (hi : i < cs.length), cs[i] tCur = false
  src : ∀ i (hi : i < cs.length), cs[i] tSrc = false
  data : ∀ i (hi : i < cs.length),
    cs[i] tData = ((parsedTape w tData tSep b)[i]'(by rw [length_parsedTape, ← len]; exact hi)) tData
  sep : ∀ i (hi : i < cs.length),
    cs[i] tSep = if i < compPos b r then false
      else ((parsedTape w tData tSep b)[i]'(by rw [length_parsedTape, ← len]; exact hi)) tSep
  rhs : ∀ (j : Fin k) (i : ℕ) (hi : i < cs.length),
    cs[i] (rhsTrackOf hk j) =
      if j.val < r then (tcBits (inputLen b) (b j)).getD i false else false
  other : ∀ (tr : Fin w), tr ≠ 0 → tr ≠ tData → tr ≠ tSep → tr ≠ tCur → tr ≠ tSrc →
    (∀ j : Fin k, tr ≠ rhsTrackOf hk j) → ∀ i (hi : i < cs.length), cs[i] tr = false

/-- Base case `r = 0`: `parsedTape` satisfies `UnpackInv` at `r = 0`. -/
private theorem unpackInv_zero {k : ℕ} (hk : k + 1 ≤ w) (tData tSep tCur tSrc : Fin w)
    (hD0 : tData ≠ 0) (hS0 : tSep ≠ 0) (hC0 : tCur ≠ 0) (hR0 : tSrc ≠ 0)
    (hDC : tData ≠ tCur) (hSC : tSep ≠ tCur) (hDR : tData ≠ tSrc) (hSR : tSep ≠ tSrc)
    (hDgt : k < tData.val) (hSgt : k < tSep.val)
    (b : Fin k → ℤ) :
    UnpackInv hk tData tSep tCur tSrc b 0 (parsedTape w tData tSep b) := by
  have hcell : ∀ (tr : Fin w) (h0 : tr ≠ 0) (hD : tr ≠ tData) (hS : tr ≠ tSep)
      (i : ℕ) (hi : i < (parsedTape w tData tSep b).length),
      (parsedTape w tData tSep b)[i] tr = false := by
    intro tr h0 hD hS i hi
    rcases i with _ | i
    · change initCell w tr = false
      simp [initCell, h0]
    · have hmem : (parsedTape w tData tSep b)[i + 1]'hi ∈ parseTuple w tData tSep b := by
        simp [parsedTape]
      have hpt : ∀ {k' : ℕ} (b' : Fin k' → ℤ) (c : Cell w),
          c ∈ parseTuple w tData tSep b' → c tr = false := by
        intro k' b' c hc
        induction k' with
        | zero => cases hc
        | succ k' ih =>
          rcases List.mem_append.1 hc with h | h
          · have hf : ∀ (s : Bool) (l : List Bool), c ∈ parseFrame w tData tSep s l → c tr = false := by
              intro s l; induction l generalizing s with
              | nil => intro h; cases h
              | cons x xs ihl =>
                intro hc; rcases List.mem_cons.1 hc with rfl | hc
                · simp [parseCell, hD, hS]
                · exact ihl false hc
            exact hf true _ h
          · exact ih _ h
      exact hpt b _ hmem
  refine ⟨length_parsedTape w tData tSep b, ?_, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro i hi
    rcases i with _ | i
    · change initCell w 0 = decide (0 = 0)
      simp [initCell]
    · have hm := marked_parsedTape w tData tSep hD0 hS0 b
      obtain ⟨m, u, heq, _, hu⟩ := hm
      simp only [parsedTape, List.cons.injEq] at heq
      have hget : (parsedTape w tData tSep b)[i + 1]'hi = u[i]'(by
          simp [parsedTape] at hi; rw [← heq.2]; omega) := by
        simp only [parsedTape, List.getElem_cons_succ, ← heq.2]
      rw [hget]
      simpa using hu _ (List.getElem_mem _)
  · exact hcell tCur hC0 hDC.symm hSC.symm
  · exact hcell tSrc hR0 hDR.symm hSR.symm
  · intro i hi
    rw [compPos_zero]
    rcases i with _ | i
    · change initCell w tSep = if 0 < 1 then false else _
      simp [initCell, hS0]
    · simp
  · intro j i hi
    simp only [Nat.not_lt_zero, ite_false]
    refine hcell (rhsTrackOf hk j) (rhsTrackOf_ne_zero hk j) ?_ ?_ i hi
    · intro h; have := congrArg Fin.val h; simp [rhsTrackOf] at this; omega
    · intro h; have := congrArg Fin.val h; simp [rhsTrackOf] at this; omega
  · intro tr h0 hD hS _ _ _ i hi
    exact hcell tr h0 hD hS i hi

/-- Inductive step `r → r + 1` of `unpackCompProg`: preserves `UnpackInv` and runs in
`O(w * (intLen (b r) + 1) * inputLen b)` bit steps. -/
private theorem unpackComp_step {k : ℕ} (hk : k + 1 ≤ w)
    (tData tSep tCur tSrc : Fin w)
    (hD0 : tData ≠ 0) (hS0 : tSep ≠ 0) (hC0 : tCur ≠ 0) (hR0 : tSrc ≠ 0)
    (hDS : tData ≠ tSep) (hDC : tData ≠ tCur) (hDR : tData ≠ tSrc)
    (hSC : tSep ≠ tCur) (hSR : tSep ≠ tSrc) (hCR : tCur ≠ tSrc)
    (hDgt : k < tData.val) (hSgt : k < tSep.val) (hCgt : k < tCur.val) (hRgt : k < tSrc.val)
    (b : Fin k → ℤ) (r : Fin k) (cs : List (Cell w))
    (hinv : UnpackInv hk tData tSep tCur tSrc b r.val cs) :
    ∃ cs' time,
      UnpackInv hk tData tSep tCur tSrc b (r.val + 1) cs' ∧
      Reach (unpackCompProg tData tSep tCur tSrc (rhsTrackOf hk r) hS0 hC0 hR0
          (rhsTrackOf_ne_zero hk r))
        (rest cs []) [] (· = ⟨rest cs' [], [], false⟩) time ∧
      time ≤ (200 * w + 800) * (intLen (b r) + 1) * inputLen b := by
  let tDst := rhsTrackOf hk r
  have hDst0 : tDst ≠ 0 := rhsTrackOf_ne_zero hk r
  have hDstD : tDst ≠ tData := fun h => by
    have := congrArg Fin.val h; simp [tDst, rhsTrackOf] at this; omega
  have hDstS : tDst ≠ tSep := fun h => by
    have := congrArg Fin.val h; simp [tDst, rhsTrackOf] at this; omega
  have hDstC : tDst ≠ tCur := fun h => by
    have := congrArg Fin.val h; simp [tDst, rhsTrackOf] at this; omega
  have hDstR : tDst ≠ tSrc := fun h => by
    have := congrArg Fin.val h; simp [tDst, rhsTrackOf] at this; omega
  let pos := compPos b r.val
  let len := (b r).natAbs.size
  let sign := decide (b r < 0)
  have hL : cs.length = inputLen b := hinv.len
  have hpos1 : 1 ≤ pos := by simp [pos, compPos]
  have hpos_succ : compPos b (r.val + 1) = pos + 1 + len := by
    have h1 := compPos_succ b r.isLt
    simp only [Fin.eta] at h1
    have hint : intLen (b r) = len + 1 := by unfold intLen; omega
    omega
  have hbound : pos + 1 + len ≤ cs.length := by
    rw [hL, ← hpos_succ]; exact compPos_le_inputLen b (r.val + 1)
  have hm : Marked cs := by
    have hne : cs ≠ [] := by intro h; rw [h] at hL; have := one_le_inputLen b; simp at hL; omega
    obtain ⟨m, u, hcs⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨m, u, hcs, ?_, fun c hc => ?_⟩
    · have h0 := hinv.mark 0 (by simp [hcs])
      have heq : cs[0]'(by simp [hcs]) = m := by rw [List.getElem_of_eq hcs]; rfl
      simpa [heq] using h0
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
      have h1 := hinv.mark (j + 1) (by simp [hcs]; omega)
      have heq : cs[j + 1]'(by simp [hcs]; omega) = u[j]'hj := by rw [List.getElem_of_eq hcs]; rfl
      simpa [heq] using h1
  obtain ⟨hptSep, hptData, hptMag⟩ := parsedTape_comp_spec tData tSep hDS b r
  have hsepBefore : ∀ i (hi : i < cs.length), i < pos → cs[i] tSep = false := by
    intro i hi hlt; rw [hinv.sep i hi]; dsimp only [pos] at hlt; simp [hlt]
  have hsepAt : (cs[pos]'(by omega)) tSep = true := by
    rw [hinv.sep pos (by omega)]
    have hnot : ¬ pos < compPos b r.val := Nat.lt_irrefl _
    simp only [hnot, ite_false]
    exact hptSep
  have hsepMag : ∀ i (hi : i < cs.length), pos + 1 ≤ i → i < pos + 1 + len → cs[i] tSep = false := by
    intro i hi hge hlt
    rw [hinv.sep i hi]
    have hnot : ¬ i < compPos b r.val := by dsimp only [pos] at hge; omega
    simp only [hnot, ite_false]
    have hj : i - (pos + 1) < len := by omega
    have hidx : compPos b r.val + 1 + (i - (pos + 1)) = i := by dsimp only [pos]; omega
    have h := (hptMag (i - (pos + 1)) hj).1
    have hget : (parsedTape w tData tSep b)[i]'(by rw [length_parsedTape, ← hL]; exact hi) =
        (parsedTape w tData tSep b)[compPos b r.val + 1 + (i - (pos + 1))]'(by
          rw [length_parsedTape, ← hL]; omega) := by congr 1; exact hidx.symm
    rw [hget]; exact h
  have hsepAfter : ∀ (h : pos + 1 + len < cs.length), (cs[pos + 1 + len]'h) tSep = true := by
    intro h
    rw [hinv.sep (pos + 1 + len) h]
    have hnot : ¬ pos + 1 + len < compPos b r.val := by dsimp only [pos]; omega
    simp only [hnot, ite_false]
    have hr1 : r.val + 1 < k := by
      by_contra hge
      have heq : r.val + 1 = k := by omega
      rw [← hpos_succ, heq, compPos_k, ← hL] at h
      omega
    have hnext := (parsedTape_comp_spec tData tSep hDS b ⟨r.val + 1, hr1⟩).1
    have hget : (parsedTape w tData tSep b)[pos + 1 + len]'(by rw [length_parsedTape, ← hL]; exact h) =
        (parsedTape w tData tSep b)[compPos b (r.val + 1)]'(by
          rw [length_parsedTape, ← hL, hpos_succ]; exact h) := by congr 1; exact hpos_succ.symm
    rw [hget]; exact hnext
  -- Stage 1: `markCompStage`
  let st1 := markCompStage tData tSep tCur tSrc hS0 hC0 hR0
  let cs1 := st1.out cs
  obtain ⟨hlen1, hbit1, hcells1⟩ :=
    markComp_spec tData tSep tCur tSrc hS0 hC0 hR0 cs pos len hpos1 hbound hm
      hsepBefore hsepAt hsepMag hsepAfter
  change cs1.length = cs.length at hlen1
  have hbit1_eq : st1.bit cs = sign := by
    rw [hbit1, hinv.data pos (by omega)]; exact hptData
  have hm1 : Marked cs1 := st1.marked cs hm
  have hcur1 : ∀ i (hi : i < cs1.length), cs1[i] tCur = decide (i = 0) := by
    intro i hi
    have hi' : i < cs.length := hlen1 ▸ hi
    dsimp only [cs1]
    rw [hcells1 i hi']
    by_cases hi0 : i = 0
    · subst hi0
      have hne1 : (0 : ℕ) ≠ pos := by omega
      have hne2 : ¬ (pos + 1 ≤ 0 ∧ 0 < pos + 1 + len) := by omega
      simp [hne1, hne2]
    · simp only [hi0, ite_false, decide_false]
      split_ifs
      · simp [hSC.symm, hinv.cur i hi']
      · simp [hCR, hinv.cur i hi']
      · exact hinv.cur i hi'
  have hsrc1 : ∀ i (hi : i < cs1.length), cs1[i] tSrc = decide (pos + 1 ≤ i ∧ i < pos + 1 + len) := by
    intro i hi
    have hi' : i < cs.length := hlen1 ▸ hi
    dsimp only [cs1]
    rw [hcells1 i hi']
    by_cases hmag : pos + 1 ≤ i ∧ i < pos + 1 + len
    · have hne : i ≠ pos := by omega
      simp [hne, hmag]
    · simp only [hmag, ite_false]
      split_ifs <;> simp [hSR.symm, hCR.symm, hinv.src i hi']
  -- Stage 2: `copyMagMachine`
  obtain ⟨cs2, steps2, hlen2, hcells2, hreach2, hsteps2⟩ :=
    copyMag_prog_reach tData tCur tSrc tDst sign hCR hDstC hDstR cs1 pos len hpos1
      (hlen1.symm ▸ hbound) hm1 hcur1 hsrc1
  have hcur2 : ∀ i (hi : i < cs2.length), cs2[i] tCur = decide (i = len) := by
    intro i hi; rw [hcells2 i hi]; simp
  have hm2 : Marked cs2 := by
    have hne : cs2 ≠ [] := by intro h; rw [h] at hlen2; simp at hlen2; omega
    obtain ⟨m, u, hcs2⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨m, u, hcs2, ?_, fun c hc => ?_⟩
    · have h0 := hcells2 0 (by simp [hcs2])
      have hc0 := hcells1 0 (by omega)
      have hmark0 := hinv.mark 0 (by omega)
      have hne1 : (0 : ℕ) ≠ pos := by omega
      have hne2 : ¬ (pos + 1 ≤ 0 ∧ 0 < pos + 1 + len) := by omega
      have hget0 : cs2[0]'(by simp [hcs2]) = m := by rw [List.getElem_of_eq hcs2]; rfl
      have htrue : (cs2[0]'(by simp [hcs2])) 0 = true := by
        rw [h0]
        have hcs1_0 : (cs1[0]'(by rw [hlen1]; omega)) 0 = true := by
          dsimp only [cs1]; rw [hc0]; simp [hne1, hne2, hC0.symm, hmark0]
        split_ifs <;> simp [hC0.symm, hR0.symm, hDst0.symm, hcs1_0]
      simpa [hget0] using htrue
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
      have hj2 : j + 1 < cs2.length := by simp [hcs2]; omega
      have hj1 : j + 1 < cs.length := by omega
      have h0 := hcells2 (j + 1) hj2
      have hc0 := hcells1 (j + 1) hj1
      have hmark := hinv.mark (j + 1) hj1
      have hgetj : cs2[j + 1]'hj2 = u[j]'hj := by rw [List.getElem_of_eq hcs2]; rfl
      have hfalse : (cs2[j + 1]'hj2) 0 = false := by
        rw [h0]
        have hcs1_j : (cs1[j + 1]'(by rw [hlen1]; omega)) 0 = false := by
          dsimp only [cs1]; rw [hc0]
          split_ifs <;> simp [hS0.symm, hR0.symm, hC0.symm, hmark]
        split_ifs <;> simp [hC0.symm, hR0.symm, hDst0.symm, hcs1_j]
      simpa [hgetj] using hfalse
  -- Stage 3: `signExtStage`
  let st3 := signExtStage tCur tDst sign hC0 hDst0
  let cs3 := st3.out cs2
  obtain ⟨hlen3, hcells3⟩ := signExt_spec tCur tDst sign hC0 hDst0 cs2 len (by omega) hcur2
  -- Verify `UnpackInv` at `r.val + 1` for `cs3`:
  have hlen3_eq : cs3.length = inputLen b := by rw [hlen3, hlen2, hlen1, hL]
  have hcs1_data : ∀ i (hi : i < cs1.length),
      cs1[i] tData = (cs[i]'(hlen1 ▸ hi)) tData := by
    intro i hi
    dsimp only [cs1]
    rw [hcells1 i (hlen1 ▸ hi)]
    split_ifs <;> simp [hDC, hDS, hDR]
  have hmagMap : ((cs1.drop (pos + 1)).take len).map (· tData) = magBits (b r).natAbs := by
    apply List.ext_getElem
    · simp [length_magBits, hlen1]; omega
    · intro j hj1 hj2
      rw [List.getElem_map, List.getElem_take, List.getElem_drop, hcs1_data, hinv.data]
      exact (hptMag j (by rw [length_magBits] at hj2; exact hj2)).2
  have hinv3 : UnpackInv hk tData tSep tCur tSrc b (r.val + 1) cs3 := by
    refine ⟨hlen3_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hi2 : i < cs2.length := hlen3 ▸ hi
      have hi1 : i < cs.length := by omega
      dsimp only [cs3]
      rw [hcells3 i hi2, hcells2 i hi2]
      dsimp only [cs1]
      rw [hcells1 i hi1]
      split_ifs <;> simp [hC0.symm, hR0.symm, hDst0.symm, hS0.symm, hinv.mark i hi1]
    · intro i hi
      have hi2 : i < cs2.length := hlen3 ▸ hi
      dsimp only [cs3]
      rw [hcells3 i hi2]
      by_cases hge : len ≤ i
      · simp [hge, hDstC.symm]
      · simp [hge, hcur2 i hi2, show i ≠ len by omega]
    · intro i hi
      have hi2 : i < cs2.length := hlen3 ▸ hi
      dsimp only [cs3]
      rw [hcells3 i hi2, hcells2 i hi2]
      split_ifs <;> simp [hDstR.symm, hCR.symm]
    · intro i hi
      have hi2 : i < cs2.length := hlen3 ▸ hi
      have hi1 : i < cs.length := by omega
      dsimp only [cs3]
      rw [hcells3 i hi2, hcells2 i hi2]
      split_ifs <;> simp [hDstD.symm, hDC, hDR, hcs1_data i (hlen2 ▸ hi2), hinv.data i hi1]
    · intro i hi
      have hi2 : i < cs2.length := hlen3 ▸ hi
      have hi1 : i < cs.length := by omega
      dsimp only [cs3]
      rw [hcells3 i hi2, hcells2 i hi2]
      have htr : ∀ (c : Cell w), (if len ≤ i then setTrack (setTrack c tCur false) tDst sign else c) tSep =
          c tSep := by intro c; split_ifs <;> simp [hDstS.symm, hSC]
      rw [htr]
      simp only [setTrack_ne _ _ _ _ hSC, setTrack_ne _ _ _ _ hSR]
      have htr2 : ∀ (c : Cell w) (v : Bool), (if i < len then setTrack c tDst v else c) tSep =
          c tSep := by intro c v; split_ifs <;> simp [hDstS.symm]
      rw [htr2]
      dsimp only [cs1]
      rw [hcells1 i hi1]
      by_cases hlt : i < pos
      · have hlt' : i < compPos b (r.val + 1) := by rw [hpos_succ]; omega
        have hne : i ≠ pos := by omega
        have hnot : ¬ (pos + 1 ≤ i ∧ i < pos + 1 + len) := by omega
        simp [hlt', hne, hnot, hSC, hsepBefore i hi1 hlt] <;> split_ifs <;> simp [hSC, hSR, hsepBefore, hinv.sep] <;> omega
      · by_cases heq : i = pos
        · subst heq
          have hlt' : pos < compPos b (r.val + 1) := by rw [hpos_succ]; omega
          simp [hlt']
        · by_cases hmag : i < pos + 1 + len
          · have hlt' : i < compPos b (r.val + 1) := by rw [hpos_succ]; omega
            have hge : pos + 1 ≤ i := by omega
            have hn : i ≠ 0 := by omega
            simp [hlt', heq, hn, show pos < i by omega, hmag, hSR, hSC, hsepMag i hi1 hge hmag]
          · have hge' : ¬ i < compPos b (r.val + 1) := by rw [hpos_succ]; omega
            have hge : ¬ i < compPos b r.val := by dsimp only [pos] at hlt; omega
            have hnot : ¬ (pos + 1 ≤ i ∧ i < pos + 1 + len) := by omega
            simp [hge', heq, hnot, hSC, hinv.sep i hi1, hge] <;> split_ifs <;> simp [hSC, hSR, hsepBefore, hinv.sep] <;> omega
    · intro j i hi
      have hi2 : i < cs2.length := hlen3 ▸ hi
      have hi1 : i < cs.length := by omega
      dsimp only [cs3]
      rw [hcells3 i hi2, hcells2 i hi2]
      by_cases hjr : j = r
      · subst hjr
        have hlt_r : j.val < j.val + 1 := Nat.lt_succ_self _
        simp only [hlt_r, ite_true]
        have htc := tcBits_eq_tcStream_append (n := inputLen b) (z := b j) (intLen_le_inputLen b j)
        rw [htc, hmagMap]
        by_cases hge : len ≤ i
        · simp only [hge, ite_true]
          have hsame : setTrack (setTrack (setTrack (setTrack (if i < len then setTrack (cs1[i]'(hlen2 ▸ hi2)) tDst
              ((tcStream sign sign (magBits (b j).natAbs)).getD i false) else cs1[i]'(hlen2 ▸ hi2))
              tSrc false) tCur (decide (i = len))) tCur false) tDst sign (rhsTrackOf hk j) = sign :=
            setTrack_same _ _ _
          rw [hsame]
          have hi_lt : i < inputLen b := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
              rw [List.length_append, length_tcStream, length_magBits, List.length_replicate]; omega)]
          rw [Option.getD_some, List.getElem_append_right (by
              rw [length_tcStream, length_magBits]; exact hge)]
          simp [sign]
        · have hlt_i : i < len := by omega
          simp only [hge, ite_false, hlt_i, ite_true]
          have h1 : setTrack (setTrack (setTrack (cs1[i]'(hlen2 ▸ hi2)) tDst
              ((tcStream sign sign (magBits (b j).natAbs)).getD i false))
              tSrc false) tCur (decide (i = len)) (rhsTrackOf hk j) =
              (tcStream sign sign (magBits (b j).natAbs)).getD i false := by
            change setTrack (setTrack (setTrack (cs1[i]'(hlen2 ▸ hi2)) tDst
              ((tcStream sign sign (magBits (b j).natAbs)).getD i false))
              tSrc false) tCur (decide (i = len)) tDst = _
            rw [setTrack_ne _ _ _ _ hDstC, setTrack_ne _ _ _ _ hDstR, setTrack_same]
          rw [h1]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by rw [length_tcStream, length_magBits]; exact hlt_i)]
      · have hneTr : rhsTrackOf hk j ≠ tDst := fun h => by
          have := congrArg Fin.val h; simp [tDst, rhsTrackOf] at this; exact hjr (Fin.ext this)
        have hneC : rhsTrackOf hk j ≠ tCur := fun h => by
          have := congrArg Fin.val h; simp [rhsTrackOf] at this; omega
        have hneR : rhsTrackOf hk j ≠ tSrc := fun h => by
          have := congrArg Fin.val h; simp [rhsTrackOf] at this; omega
        have hneS : rhsTrackOf hk j ≠ tSep := fun h => by
          have := congrArg Fin.val h; simp [rhsTrackOf] at this; omega
        have hlt_iff : j.val < r.val + 1 ↔ j.val < r.val := by
          have : j.val ≠ r.val := fun h => hjr (Fin.ext h)
          omega
        simp only [hlt_iff]
        rw [← hinv.rhs j i hi1]
        dsimp only [cs1]
        rw [hcells1 i hi1]
        split_ifs <;> simp [hneTr, hneC, hneR, hneS]
    · intro tr h0 hD hS hC hR hnotRhs i hi
      have hi2 : i < cs2.length := hlen3 ▸ hi
      have hi1 : i < cs.length := by omega
      have hneDst : tr ≠ tDst := hnotRhs r
      dsimp only [cs3]
      rw [hcells3 i hi2, hcells2 i hi2]
      dsimp only [cs1]
      rw [hcells1 i hi1]
      split_ifs <;> simp [hC, hR, hS, hneDst, hinv.other tr h0 hD hS hC hR hnotRhs i hi1]
  -- Compose `h1` and `branch` directly in `Runs` (since `h1` sets `bit = sign`!):
  have h1 := st1.reach cs [] hm
  have h3 := st3.reach cs2 [] hm2
  have h23 : Reach (.seq ((copyMagMachine tData tCur tSrc tDst sign).prog (.rewind sign) fun _ => false)
      st3.prog) (rest cs1 []) [] (· = ⟨rest cs3 [], [], false⟩)
      ((copyMagMachine tData tCur tSrc tDst sign).progTime steps2 + st3.time cs2) :=
    (hreach2.mono (fun t ht => by subst ht; exact ⟨rfl, rfl⟩) rfl).seq h3
  have hall : Reach (unpackCompProg tData tSep tCur tSrc tDst hS0 hC0 hR0 hDst0)
      (rest cs []) [] (· = ⟨rest cs3 [], [], false⟩)
      (st1.time cs + ((copyMagMachine tData tCur tSrc tDst sign).progTime steps2 + st3.time cs2 + 1)) := by
    intro breg ω
    obtain ⟨t1, ht1, hr1⟩ := h1 breg ω
    rw [ht1, hbit1_eq] at hr1
    obtain ⟨t3, ht3, hr23⟩ := h23 sign (shiftBits 0 ω)
    have hrb : Runs (.branch
        (.seq ((copyMagMachine tData tCur tSrc tDst true).prog (.rewind true) fun _ => false)
          (signExtStage tCur tDst true hC0 hDst0).prog)
        (.seq ((copyMagMachine tData tCur tSrc tDst false).prog (.rewind false) fun _ => false)
          (signExtStage tCur tDst false hC0 hDst0).prog))
        ⟨rest cs1 [], [], sign⟩ (shiftBits 0 ω) t3 0
      ((copyMagMachine tData tCur tSrc tDst sign).progTime steps2 + st3.time cs2 + 1) := by
      apply Runs.branch
      unfold st3 at hr23 ⊢
      generalize sign = s at hr23 ⊢
      cases s <;> exact hr23
    exact ⟨t3, ht3, runs_congr (Runs.seq hr1 hrb) rfl rfl⟩
  refine ⟨cs3, st1.time cs +
      ((copyMagMachine tData tCur tSrc tDst sign).progTime steps2 + st3.time cs2 + 1),
      hinv3, hall, ?_⟩
  have hL1 : 1 ≤ inputLen b := one_le_inputLen b
  have ht1 : st1.time cs ≤ (18 * 4 + 11 * w + 6) * inputLen b := by
    simpa [st1, markCompStage, markCompTransducer, Transducer.rightStage, codeBool3, hL] using
      Transducer.stageTime_le (w := w) (k := 4) (n := inputLen b) hL1
  have ht3 : st3.time cs2 ≤ (18 * 2 + 11 * w + 6) * inputLen b := by
    simpa [st3, signExtStage, signExtTransducer, Transducer.rightStage, Code.bool, hlen2, hlen1,
      hL] using Transducer.stageTime_le (w := w) (k := 2) (n := inputLen b) hL1
  have ht2 : (copyMagMachine tData tCur tSrc tDst sign).progTime steps2 ≤
      (5 * w + 25) * ((2 * len + 2) * inputLen b) + w + 28 := by
    simp only [Machine.progTime, Machine.cost, copyMagMachine, copyQCode]
    rw [hlen1, hL] at hsteps2
    have hmul := Nat.mul_le_mul_right (6 * 4 + 5 * w + 1) hsteps2
    nlinarith
  have hint : intLen (b r) = len + 1 := by unfold intLen; omega
  rw [hint]
  nlinarith

/-- Unpack components `0, 1, ..., r - 1` into tracks `1 .. r`. -/
def unpackPrefixProg {k : ℕ} (hk : k + 1 ≤ w) (tData tSep tCur tSrc : Fin w)
    (hS0 : tSep ≠ 0) (hC0 : tCur ≠ 0) (hR0 : tSrc ≠ 0) : (r : ℕ) → r ≤ k → Prog
  | 0, _ => .skip
  | r + 1, hr =>
    .seq (unpackPrefixProg hk tData tSep tCur tSrc hS0 hC0 hR0 r (by omega))
      (unpackCompProg tData tSep tCur tSrc (rhsTrackOf hk ⟨r, hr⟩) hS0 hC0 hR0
        (rhsTrackOf_ne_zero hk ⟨r, hr⟩))

private theorem unpackPrefix_reach {k : ℕ} (hk : k + 1 ≤ w)
    (tData tSep tCur tSrc : Fin w)
    (hD0 : tData ≠ 0) (hS0 : tSep ≠ 0) (hC0 : tCur ≠ 0) (hR0 : tSrc ≠ 0)
    (hDS : tData ≠ tSep) (hDC : tData ≠ tCur) (hDR : tData ≠ tSrc)
    (hSC : tSep ≠ tCur) (hSR : tSep ≠ tSrc) (hCR : tCur ≠ tSrc)
    (hDgt : k < tData.val) (hSgt : k < tSep.val) (hCgt : k < tCur.val) (hRgt : k < tSrc.val)
    (b : Fin k → ℤ) (r : ℕ) (hr : r ≤ k) :
    ∃ cs time,
      UnpackInv hk tData tSep tCur tSrc b r cs ∧
      Reach (unpackPrefixProg hk tData tSep tCur tSrc hS0 hC0 hR0 r hr)
        (rest (parsedTape w tData tSep b) []) [] (At (rest cs []) []) time ∧
      time ≤ (200 * w + 800) * (∑ i : Fin k, if i.val < r then intLen (b i) + 1 else 0) *
        inputLen b := by
  induction r with
  | zero =>
    refine ⟨parsedTape w tData tSep b, 0,
      unpackInv_zero hk tData tSep tCur tSrc hD0 hS0 hC0 hR0 hDC hSC hDR hSR hDgt hSgt b,
      Reach.skip _ _, by simp⟩
  | succ r ih =>
    obtain ⟨cs₁, t₁, hinv₁, hreach₁, htime₁⟩ := ih (by omega)
    obtain ⟨cs₂, t₂, hinv₂, hreach₂, htime₂⟩ :=
      unpackComp_step hk tData tSep tCur tSrc hD0 hS0 hC0 hR0 hDS hDC hDR hSC hSR hCR
        hDgt hSgt hCgt hRgt b ⟨r, hr⟩ cs₁ hinv₁
    refine ⟨cs₂, t₁ + t₂, hinv₂,
      hreach₁.seq (hreach₂.mono (fun t ht => by subst ht; exact ⟨rfl, rfl⟩) rfl), ?_⟩
    have hsum : (∑ i : Fin k, if i.val < r + 1 then intLen (b i) + 1 else 0) =
        (∑ i : Fin k, if i.val < r then intLen (b i) + 1 else 0) + (intLen (b ⟨r, hr⟩) + 1) := by
      have hsingle : intLen (b ⟨r, hr⟩) + 1 =
          ∑ i : Fin k, if i = ⟨r, hr⟩ then intLen (b i) + 1 else 0 := by simp
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hlt : i.val < r
      · have hne : i ≠ ⟨r, hr⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
        have hlt' : i.val < r + 1 := by omega
        simp [hlt, hlt', hne]
      · by_cases heq : i.val = r
        · have hi : i = ⟨r, hr⟩ := Fin.ext heq
          have hlt' : i.val < r + 1 := by omega
          simp [hlt', hi]
        · have hne : i ≠ ⟨r, hr⟩ := fun h => heq (congrArg Fin.val h)
          have hlt' : ¬ i.val < r + 1 := by omega
          simp [hlt, hlt', hne]
    rw [hsum]
    nlinarith

/-- Target `L`-cell layout with `k` rhs tracks on a tape of width `w ≥ k + 1`. -/
def rhsLayout (w : ℕ) [NeZero w] {k : ℕ} (n : ℕ) (b : Fin k → ℤ) : List (Cell w) :=
  List.ofFn fun i : Fin n => fun tr =>
    if tr = 0 then decide (i.val = 0)
    else if hlt : tr.val - 1 < k then (tcBits n (b ⟨tr.val - 1, hlt⟩)).getD i false
    else false

/-- Fixed program (requiring `k + 5 ≤ w`) that converts `ordInput b` into
`⟨rest (rhsLayout w (inputLen b) b) [], [], false⟩` in `O(w * L^2)` bit steps. -/
def buildRhsLayoutProg (w k : ℕ) (hw : k + 5 ≤ w) : Prog :=
  letI : NeZero w := ⟨by omega⟩
  let tData : Fin w := ⟨w - 1, by omega⟩
  let tSep : Fin w := ⟨w - 2, by omega⟩
  let tCur : Fin w := ⟨w - 3, by omega⟩
  let tSrc : Fin w := ⟨w - 4, by omega⟩
  .seq (parseProg w tData tSep)
    (.seq (unpackPrefixProg (by omega) tData tSep tCur tSrc
        (by intro h; have := congrArg Fin.val h; simp [tSep] at this; omega)
        (by intro h; have := congrArg Fin.val h; simp [tCur] at this; omega)
        (by intro h; have := congrArg Fin.val h; simp [tSrc] at this; omega)
        k le_rfl)
      (clearTrackStage tData
        (by intro h; have := congrArg Fin.val h; simp [tData] at this; omega)).prog)

theorem buildRhsLayoutProg_runs (w k : ℕ) (hw : k + 5 ≤ w) (b : Fin k → ℤ) (ω : Stream) :
    letI : NeZero w := ⟨by omega⟩
    ∃ time,
      Runs (buildRhsLayoutProg w k hw) (ordInput b) ω
        ⟨rest (rhsLayout w (inputLen b) b) [], [], false⟩ 0 time ∧
      time ≤ (415 * w + 1680) * (inputLen b) ^ 2 := by
  letI : NeZero w := ⟨by omega⟩
  let tData : Fin w := ⟨w - 1, by omega⟩
  let tSep : Fin w := ⟨w - 2, by omega⟩
  let tCur : Fin w := ⟨w - 3, by omega⟩
  let tSrc : Fin w := ⟨w - 4, by omega⟩
  have hD0 : tData ≠ 0 := by intro h; have := congrArg Fin.val h; simp [tData] at this; omega
  have hS0 : tSep ≠ 0 := by intro h; have := congrArg Fin.val h; simp [tSep] at this; omega
  have hC0 : tCur ≠ 0 := by intro h; have := congrArg Fin.val h; simp [tCur] at this; omega
  have hR0 : tSrc ≠ 0 := by intro h; have := congrArg Fin.val h; simp [tSrc] at this; omega
  have hDS : tData ≠ tSep := by intro h; have := congrArg Fin.val h; simp [tData, tSep] at this; omega
  have hDC : tData ≠ tCur := by intro h; have := congrArg Fin.val h; simp [tData, tCur] at this; omega
  have hDR : tData ≠ tSrc := by intro h; have := congrArg Fin.val h; simp [tData, tSrc] at this; omega
  have hSC : tSep ≠ tCur := by intro h; have := congrArg Fin.val h; simp [tSep, tCur] at this; omega
  have hSR : tSep ≠ tSrc := by intro h; have := congrArg Fin.val h; simp [tSep, tSrc] at this; omega
  have hCR : tCur ≠ tSrc := by intro h; have := congrArg Fin.val h; simp [tCur, tSrc] at this; omega
  have hDgt : k < tData.val := by simp [tData]; omega
  have hSgt : k < tSep.val := by simp [tSep]; omega
  have hCgt : k < tCur.val := by simp [tCur]; omega
  have hRgt : k < tSrc.val := by simp [tSrc]; omega
  have hparse := parseProg_runs w tData tSep b ω
  obtain ⟨cs, tUnpack, hinv, hreachU, htimeU⟩ :=
    unpackPrefix_reach (by omega) tData tSep tCur tSrc hD0 hS0 hC0 hR0
      hDS hDC hDR hSC hSR hCR hDgt hSgt hCgt hRgt b k le_rfl
  have hm : Marked cs := by
    have hne : cs ≠ [] := by
      intro h; rw [h] at hinv; have := one_le_inputLen b; have := hinv.len; simp at this; omega
    obtain ⟨m, u, hcs⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨m, u, hcs, ?_, fun c hc => ?_⟩
    · have h0 := hinv.mark 0 (by simp [hcs])
      have heq : cs[0]'(by simp [hcs]) = m := by rw [List.getElem_of_eq hcs]; rfl
      simpa [heq] using h0
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
      have h1 := hinv.mark (j + 1) (by simp [hcs]; omega)
      have heq : cs[j + 1]'(by simp [hcs]; omega) = u[j]'hj := by rw [List.getElem_of_eq hcs]; rfl
      simpa [heq] using h1
  let stClear := clearTrackStage tData hD0
  obtain ⟨hlenC, hcellsC⟩ := clearTrack_spec tData hD0 cs
  have houtEq : stClear.out cs = rhsLayout w (inputLen b) b := by
    apply List.ext_getElem
    · rw [hlenC, hinv.len]; simp [rhsLayout]
    · intro i hi1 hi2
      have hi : i < cs.length := hlenC ▸ hi1
      rw [hcellsC i hi]
      simp only [rhsLayout, List.getElem_ofFn]
      funext tr
      by_cases h0 : tr = 0
      · rw [h0]; simp [hD0.symm, hinv.mark i hi]
      · simp only [h0, ite_false]
        by_cases hlt : tr.val - 1 < k
        · simp only [hlt, dite_true]
          let j : Fin k := ⟨tr.val - 1, hlt⟩
          have htrEq : tr = rhsTrackOf (by omega) j := by
            apply Fin.ext
            have htr0 : tr.val ≠ 0 := fun hz => h0 (Fin.ext hz)
            simp [rhsTrackOf, j]; omega
          have htrD : tr ≠ tData := by
            intro h; rw [h] at hlt; simp [tData] at hlt; omega
          rw [setTrack_ne _ _ _ _ htrD]
          have hrhs := hinv.rhs j i hi
          rw [← htrEq] at hrhs
          rw [hrhs]
          simp only [j.isLt, ite_true]
          rfl
        · simp only [hlt, dite_false]
          by_cases htrD : tr = tData
          · rw [htrD]; simp
          · rw [setTrack_ne _ _ _ _ htrD]
            by_cases htrS : tr = tSep
            · rw [htrS, hinv.sep i hi, compPos_k]
              have : i < inputLen b := hinv.len ▸ hi
              simp [this]
            · by_cases htrC : tr = tCur
              · rw [htrC]; exact hinv.cur i hi
              · by_cases htrR : tr = tSrc
                · rw [htrR]; exact hinv.src i hi
                · refine hinv.other tr h0 htrD htrS htrC htrR ?_ i hi
                  intro j heq
                  have := congrArg Fin.val heq
                  simp [rhsTrackOf] at this
                  omega
  have hclear := stClear.runs hm [] false (shiftBits 0 (shiftBits 0 ω))
  rw [houtEq] at hclear
  obtain ⟨tU, htU, hrU⟩ := hreachU false (shiftBits 0 ω)
  obtain ⟨tUL, tUR⟩ := htU
  cases tU with
  | mk lU rU bU =>
    simp only at tUL tUR
    subst tUL tUR
    have hclear' := stClear.runs hm [] bU (shiftBits 0 (shiftBits 0 ω))
    rw [houtEq] at hclear'
    have hrun : Runs (buildRhsLayoutProg w k hw) (ordInput b) ω
        ⟨rest (rhsLayout w (inputLen b) b) [], [], false⟩ 0
        (parseTime w b + (tUnpack + stClear.time cs)) :=
      runs_congr (Runs.seq hparse (Runs.seq hrU hclear')) rfl rfl
    refine ⟨parseTime w b + (tUnpack + stClear.time cs), hrun, ?_⟩
    have hL1 : 1 ≤ inputLen b := one_le_inputLen b
    have hp := parseTime_le w b
    have hc : stClear.time cs ≤ (18 * 2 + 11 * w + 6) * inputLen b := by
      simpa [stClear, clearTrackStage, clearTrackTransducer, Transducer.rightStage, Code.bool,
        hinv.len] using Transducer.stageTime_le (w := w) (k := 2) (n := inputLen b) hL1
    have hsumLe : (∑ i : Fin k, if i.val < k then intLen (b i) + 1 else 0) ≤ 2 * inputLen b := by
      have h1 : ∀ i : Fin k, (if i.val < k then intLen (b i) + 1 else 0) ≤ 2 * intLen (b i) := by
        intro i; simp [i.isLt]; have := one_le_intLen (b i); omega
      calc (∑ i : Fin k, if i.val < k then intLen (b i) + 1 else 0)
          ≤ ∑ i : Fin k, 2 * intLen (b i) := Finset.sum_le_sum fun i _ => h1 i
        _ = 2 * ∑ i : Fin k, intLen (b i) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * inputLen b := by unfold inputLen; omega
    have htu : tUnpack ≤ (200 * w + 800) * (2 * inputLen b) * inputLen b := by
      calc tUnpack
          ≤ (200 * w + 800) * (∑ i : Fin k, if i.val < k then intLen (b i) + 1 else 0) *
              inputLen b := htimeU
        _ ≤ (200 * w + 800) * (2 * inputLen b) * inputLen b :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsumLe)
    have hLsq : inputLen b ≤ (inputLen b) ^ 2 := by nlinarith
    nlinarith

end Unpack

/-! ### Instantiation to `Bounded.prepInput A b` at rest -/

section PrepRest

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)

/-- Fixed `Cost.Prog` (depending only on `A`) converting `ordInput b` into
`⟨rest (inputCells A b) [], [], false⟩` in `O_A(L^2)` bit steps with zero random draws. -/
noncomputable def prepRestProg : Prog :=
  buildRhsLayoutProg (Prepare.W A) k (by have := le_W A; omega)

/-- Quadratic-time at-rest conversion to `Bounded.prepInput A b` (for all `k`, `m`, `A`, `b`). -/
theorem prepRestProg_runs (b : Fin k → ℤ) (ω : Stream) :
    ∃ time,
      Runs (prepRestProg A) (ordInput b) ω ⟨rest (inputCells A b) [], [], false⟩ 0 time ∧
      time ≤ (415 * Prepare.W A + 1680) * (inputLen b) ^ 2 := by
  have hw : k + 5 ≤ Prepare.W A := by have := le_W A; omega
  obtain ⟨time, hr, hle⟩ := buildRhsLayoutProg_runs (Prepare.W A) k hw b ω
  exact ⟨time, hr, hle⟩

end PrepRest


/-- Replace an initial scan by a conversion reaching exactly the same configuration. -/
theorem replacePrefix {p q r : Prog} {s u v t : Tape} {ω : Stream} {a b c n : ℕ}
    (hp : Runs p s ω u 0 a) (hq : Runs q v ω u 0 b)
    (h : Runs (.seq p r) s ω t n c) :
    ∃ d, Runs (.seq q r) v ω t n d ∧ d ≤ b + c := by
  cases h with
  | seq h₁ h₂ =>
    obtain ⟨rfl, rfl, rfl⟩ := hp.unique h₁
    exact ⟨_, Runs.seq hq h₂, by omega⟩

section Integrated
open Prepare Partition
variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)

/-- Cost of preparation directly from ordinary input, including construction of all tracks. -/
theorem ordinaryPrepare_runs (p : Prog) (f : (Fin k → ℤ) → ℕ)
    (hp : ∀ b ω, ∃ d, Runs p (ordInput b) ω ⟨rest (inputCells A b) [], [], false⟩ 0 d ∧
      d ≤ f b) :
    ∃ C : ℕ, ∀ b ω, ∃ cs d,
      Runs (.seq p (fullPrepareStage A).prog) (ordInput b) ω
        ⟨rest cs [], [], decide (partitionBoxes A b ≠ [])⟩ 0 d ∧
      d ≤ f b + C * inputLen b ∧ decodeBoxes A cs = partitionAffineBoxes A b := by
  obtain ⟨C, hC⟩ := prepareProg_runs A
  refine ⟨C, fun b ω => ?_⟩
  obtain ⟨cs, t, h, ht, hd⟩ := hC b [] false ω
  obtain ⟨d, hr, hle⟩ := hp b ω
  obtain ⟨e, he, hb⟩ := replacePrefix (runs_toRest (inputCells A b) [] false ω) hr h
  exact ⟨cs, e, he, by omega, hd⟩

theorem ordinaryPrepare_quadratic :
    ∃ C : ℕ, ∀ b ω, ∃ cs d,
      Runs (.seq (prepRestProg A) (fullPrepareStage A).prog) (ordInput b) ω
        ⟨rest cs [], [], decide (partitionBoxes A b ≠ [])⟩ 0 d ∧
      d ≤ C * (inputLen b)^2 ∧ decodeBoxes A cs = partitionAffineBoxes A b := by
  obtain ⟨C, hC⟩ := ordinaryPrepare_runs A (prepRestProg A)
    (fun b => (415 * W A + 1680) * (inputLen b)^2) (prepRestProg_runs A)
  refine ⟨415 * W A + 1680 + C, fun b ω => ?_⟩
  obtain ⟨cs, d, h, ht, hd⟩ := hC b ω
  refine ⟨cs, d, h, ht.trans ?_, hd⟩
  rw [Nat.add_mul _ C]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left C (show inputLen b ≤ (inputLen b)^2 by nlinarith)) _

theorem ordinaryPrepare_linear (B : Matrix (Fin 1) (Fin m) ℤ) :
    ∃ C : ℕ, ∀ b ω, ∃ cs d,
      Runs (.seq (prepRestOneProg B) (fullPrepareStage B).prog) (ordInput b) ω
        ⟨rest cs [], [], decide (partitionBoxes B b ≠ [])⟩ 0 d ∧
      d ≤ C * inputLen b ∧ decodeBoxes B cs = partitionAffineBoxes B b := by
  obtain ⟨C, hC⟩ := ordinaryPrepare_runs B (prepRestOneProg B) (prepRestOneTime B)
    (fun b ω => ⟨_, prepRestOneProg_runs B b ω, le_rfl⟩)
  refine ⟨2 * W B + 26 + 53 + C, fun b ω => ?_⟩
  obtain ⟨cs, d, h, ht, hd⟩ := hC b ω
  refine ⟨cs, d, h, ?_, hd⟩
  nlinarith [prepRestOneTime_le B b, one_le_inputLen b]

theorem mainRestZero_runs (B : Matrix (Fin 0) (Fin m) ℤ) (b : Fin 0 → ℤ) (ω : Stream) :
    Runs (.seq (mainZeroProg B) (.scan (.step .right))) (ordInput b) ω
      ⟨rest (Main.inputTape B b) [], [], false⟩ 0
      (3 * (W (Main.auxMat B) * Main.padConst B) + 4) := by
  have h := runs_toRest (Main.inputTape B b) [] false (shiftBits 0 ω)
  rw [Main.length_inputTape] at h
  simp only [Main.padLen, inputLen, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero,
    Nat.mul_one] at h
  convert Runs.seq (mainZeroProg_runs B b ω) h using 1; omega

end Integrated

/-- Two consecutive copies with the head at their beginning cannot be produced uniformly. -/
theorem no_double_ordTuple {k : ℕ} (hk : 0 < k) :
    ¬ ∃ p : Prog, ∀ (b : Fin k → ℤ) (ω : Stream), ∃ n c,
      Runs p (ordInput b) ω ⟨[], ordTuple b ++ ordTuple b, false⟩ n c := by
  rintro ⟨p, hp⟩
  let b := largeTuple k (progSize p + 2)
  obtain ⟨n, c, h⟩ := hp b (fun _ => false)
  have hL : progSize p + 2 ≤ inputLen b := n_le_inputLen_largeTuple hk _
  have := inputLen_le_length_ordTuple b
  have h₁ := runs_right_length_le_add h
  have h₂ := runs_size_or_right_le h
  simp only [ordInput, List.length_append] at h₁ h₂
  omega

section Auxiliary
variable {w k m : ℕ} [NeZero w]

theorem track_rhsLayout (j : Fin w) (n : ℕ) (b : Fin k → ℤ) :
    track j (rhsLayout w n b) =
      if j = 0 then List.ofFn (fun i : Fin n => decide (i.val = 0))
      else if h : j.val - 1 < k then tcBits n (b ⟨j.val - 1, h⟩)
      else List.replicate n false := by
  split_ifs with h e
  · simp [track, rhsLayout, h, Function.comp_def]
  · apply List.ext_getElem (by simp [rhsLayout])
    intro i hi hi'
    simp [track, rhsLayout, h, e, List.getD_eq_getElem?_getD]
  · simp [track, rhsLayout, h, e, Function.comp_def, List.ofFn_const]

theorem tcBits_marker (n t : ℕ) :
    tcBits (n + 1 + t) ((2 : ℤ)^n) =
      List.replicate n false ++ [true] ++ List.replicate t false := by
  induction n with
  | zero => simp [tcBits_add 1, tcBits, tcBits_zero_right]
  | succ n ih =>
    rw [show n + 1 + 1 + t = (n + 1 + t) + 1 by omega, tcBits, pow_succ,
      List.replicate_succ]
    simp [ih]

/-- The first extra cell carries the marker. Later cells clear all slack bits. -/
def auxCell (k m : ℕ) (flag : Bool) (z : Cell w) : Cell w :=
  fun j => if j = 0 then false else if j.val - 1 < k then z j
    else if j.val - 1 < k + m then flag else false

theorem auxLayout_split (b : Fin k → ℤ) (xs : List (Cell w)) (z : Cell w)
    (hz : rhsLayout w (inputLen b) b = xs ++ [z]) (t : ℕ) :
    rhsLayout w (inputLen b + 1 + t) (Main.auxRhs (m := m) b (2 ^ inputLen b)) =
      xs ++ [z] ++ [auxCell k m true z] ++ List.replicate t (auxCell k m false z) := by
  have hL := one_le_inputLen b
  have he : ∀ j : Fin w,
      track j (rhsLayout w (inputLen b + 1 + t) (Main.auxRhs (m := m) b (2 ^ inputLen b))) =
      track j (xs ++ [z] ++ [auxCell k m true z] ++ List.replicate t (auxCell k m false z)) := by
    intro j
    have hr : track j (List.replicate t (auxCell k m false z)) =
        List.replicate t (auxCell k m false z j) := by simp [track]
    rw [track_append, hr, track_append, ← hz, track_rhsLayout, track_rhsLayout]
    by_cases h : j = 0
    · have mark (n : ℕ) (hn : 0 < n) :
          List.ofFn (fun i : Fin n => decide (i.val = 0)) = true :: List.replicate (n-1) false := by
        cases n with
        | zero => omega
        | succ n => simp [List.ofFn_succ, List.ofFn_const]
      simp only [h, ite_true, mark _ hL, mark (inputLen b + 1 + t) (by omega), track_cons,
        track_nil, auxCell]
      rw [show inputLen b + 1 + t - 1 = inputLen b - 1 + 1 + t by omega,
        List.replicate_add, List.replicate_add]
      simp
    simp only [h, ite_false, track_cons, track_nil, auxCell]
    by_cases a : j.val - 1 < k
    · have d : j.val - 1 < k + m := by omega
      let r : Fin k := ⟨j.val - 1, a⟩
      have hidx : (⟨j.val - 1, d⟩ : Fin (k+m)) = Fin.castAdd m r := rfl
      have hs := congrArg (track j) hz
      simp only [track_rhsLayout, h, ite_false, a, dite_true, track_append, track_cons, track_nil] at hs
      have hv := sval_tcBits hL (inRange_inputLen b r)
      rw [hs] at hv
      have hj : decide (b r < 0) = z j := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, ← hv, sval_append_singleton_neg_iff]
      simp only [a, d, dite_true, ite_true, hidx, Main.auxRhs, Fin.append_left]
      rw [Nat.add_assoc, tcBits_signExtend hL (inRange_inputLen b r), hj, List.replicate_add]
      simp [r]
    · simp only [a, dite_false, ite_false]
      by_cases d : j.val - 1 < k + m
      · let r : Fin m := ⟨j.val - 1 - k, by omega⟩
        have hidx : (⟨j.val - 1, d⟩ : Fin (k+m)) = Fin.natAdd k r := by
          ext; simp [r]; omega
        simp [d, hidx, Main.auxRhs, Fin.append_right, tcBits_marker]
      · simp [d, List.replicate_add]
  apply List.ext_getElem
  · simpa only [length_track] using congrArg List.length (he 0)
  · intro i hi hj
    funext j
    have hh := List.getElem_of_eq (he j) (show i < _ by rw [length_track]; exact hi)
    simpa only [track, List.getElem_map] using hh


def auxSuffix (k m t : ℕ) (z : Cell w) : List (Cell w) :=
  [z, auxCell k m true z] ++ List.replicate t (auxCell k m false z)

def writeAux (w k m t : ℕ) [NeZero w] : Prog :=
  decodeL w fun bs =>
    .seq (pushL (rest (auxSuffix k m t (Cell.dec w bs.reverse)) [])) (setBit false)

theorem writeAux_runs (xs : List (Cell w)) (z : Cell w) (t : ℕ) (ω : Stream) :
    Runs (writeAux w k m t) ⟨rest (xs ++ [z]) [], [], false⟩ ω
      ⟨rest (xs ++ auxSuffix k m t z) [], [], false⟩ 0
      (4 * w + (2 * (w * (2 + t)) + 3)) := by
  have h : Reach (writeAux w k m t) (z.enc.reverse ++ rest xs []) []
      (· = ⟨rest (xs ++ auxSuffix k m t z) [], [], false⟩)
      (4 * w + (2 * (w * (2 + t)) + 3)) := by
    unfold writeAux
    refine reach_decodeL' (l := z.enc.reverse) (by simp) ?_
    rw [List.reverse_reverse, Cell.dec_enc]
    have hp := reach_pushL (rest (auxSuffix k m t z) []) (rest xs []) []
    have he : rest (auxSuffix k m t z) [] ++ rest xs [] = rest (xs ++ auxSuffix k m t z) [] := by
      simp [rest, physL_append]
    rw [he, length_rest] at hp
    simpa [auxSuffix, show t + 1 + 1 = 2 + t by omega] using hp.seq (reach_setBit false _ [])
  obtain ⟨u, rfl, hr⟩ := h false ω
  simpa [rest] using hr


/-- Fixed extra length after the marker. The program does not depend on the tuple. -/
def auxPrefixProg (w k m t : ℕ) (hw : k + 5 ≤ w) : Prog :=
  letI : NeZero w := ⟨by omega⟩
  .seq (buildRhsLayoutProg w k hw) (writeAux w k m t)

theorem auxPrefixProg_runs (hw : k + 5 ≤ w) (b : Fin k → ℤ) (t : ℕ) (ω : Stream) :
    ∃ d, Runs (auxPrefixProg w k m t hw) (ordInput b) ω
      ⟨rest (rhsLayout w (inputLen b + 1 + t) (Main.auxRhs (m := m) b (2 ^ inputLen b))) [],
        [], false⟩ 0 d ∧
      d ≤ (415 * w + 1680) * (inputLen b)^2 + (4 * w + (2 * (w * (2 + t)) + 3)) := by
  obtain ⟨d, h, ht⟩ := buildRhsLayoutProg_runs w k hw b ω
  have hn : rhsLayout w (inputLen b) b ≠ [] := by
    intro e
    have hlen := congrArg List.length e
    simp [rhsLayout] at hlen
    have := one_le_inputLen b
    omega
  obtain ⟨xs, z, hz⟩ := exists_append_singleton hn
  rw [hz] at h
  have hr := Runs.seq h (writeAux_runs (k := k) (m := m) xs z t (shiftBits 0 ω))
  rw [auxLayout_split b xs z hz]
  refine ⟨_, ?_, Nat.add_le_add_right ht _⟩
  simpa only [auxPrefixProg, auxSuffix, List.append_assoc, List.cons_append, List.nil_append] using hr

end Auxiliary
section Padding
open Prepare
variable {w : ℕ} [NeZero w] {j : Fin w} (hj : j ≠ 0) (p : ℕ)

/-- A bit on the right stack requests one more division. An even dividend means that
another block must be appended. The last dividend is one, leaving the counter zero. -/
def padBody : Prog :=
  .seq (.step .pop) (.seq (divideStage 2 j j hj).prog
    (.branch (.seq (extendManyStage (w := w) p).prog (.step (.push false))) .skip))

def padCost (w p n : ℕ) := (114 + 11*w)*n + p*(8*w+3) + 8

theorem padLoop_runs (n : ℕ) (cs : List (Cell w)) (hm : Marked cs)
    (hv : num j cs = (2:ℤ)^n) (b : Bool) (ω : Stream) :
    ∃ ys d, Runs (.scan (padBody hj p)) ⟨rest cs [], [false], b⟩ ω
        ⟨rest ys [], [], false⟩ 0 d ∧
      Marked ys ∧ ys.length = cs.length + n*p ∧ num j ys = 0 ∧
      (∀ i : Fin w, i ≠ 0 → i ≠ j → num i ys = num i cs) ∧
      d ≤ (n+1) * padCost w p (cs.length + n*p) := by
  induction n generalizing cs b ω
  all_goals
    let S := divideStage 2 j j hj
    let u := S.out cs
    have hu : Marked u := S.marked cs hm
    have hl : u.length = cs.length := divideStage_length 2 j hj cs
    have hn := ne_nil_of_marked hm
    have ht : S.time cs ≤ (114 + 11*w)*cs.length := by
      have h := divideStage_time_le 2 j hj hn
      rw [show 36*2+11*w+42 = 114+11*w by omega] at h
      exact h
    have hdiv := divideStage_num (a := 2) (by decide) j hj hn
    rw [hv] at hdiv
    have keep (i : Fin w) (hi : i ≠ j) : num i u = num i cs :=
      congrArg sval (divideStage_track (a := 2) (by decide) j hj hn hi)
    have pop : Runs (.step .pop) ⟨rest cs [], [false], b⟩ ω ⟨rest cs [], [], b⟩ 0 1 := .step
    have hd := S.runs hm [] b (shiftBits 0 ω)
    change num j u = _ ∧ S.bit cs = _ at hdiv
  case zero =>
      have hv0 : num j u = 0 ∧ S.bit cs = false := by simpa using hdiv
      rw [hv0.2] at hd
      have hb : Runs (.branch (.seq (extendManyStage (w := w) p).prog (.step (.push false))) .skip)
          ⟨rest u [], [], false⟩ (shiftBits 0 (shiftBits 0 ω)) ⟨rest u [], [], false⟩ 0 (0+1) :=
        .branch .skip
      refine ⟨u, _, Runs.more (by simp) (pop.seq (hd.seq hb)) (.done rfl),
        hu, by simp [hl], hv0.1, fun i _ hi => keep i hi, ?_⟩
      simp [padCost]; omega
  case succ n ih =>
      have hv1 : num j u = (2:ℤ)^n ∧ S.bit cs = true := by simpa [pow_succ] using hdiv
      rw [hv1.2] at hd
      let E := extendManyStage (w := w) p
      let v := E.out u
      have hm' : Marked v := E.marked u hu
      have hl' : v.length = cs.length + p := (extendManyStage_length p hu).trans (by rw [hl])
      have hv' : num j v = (2:ℤ)^n := (extendManyStage_num p hu hj).trans hv1.1
      have he := E.runs hu [] true (shiftBits 0 (shiftBits 0 ω))
      have push : Runs (.step (.push false)) ⟨rest v [], [], E.bit u⟩
          (shiftBits 0 (shiftBits 0 (shiftBits 0 ω))) ⟨rest v [], [false], E.bit u⟩ 0 1 := .step
      have hb : Runs (.branch (.seq E.prog (.step (.push false))) .skip)
          ⟨rest u [], [], true⟩ (shiftBits 0 (shiftBits 0 ω)) ⟨rest v [], [false], E.bit u⟩
          0 (E.time u + 1 + 1) := .branch (he.seq push)
      obtain ⟨ys, d, hr, hy, ly, vy, ky, ty⟩ := ih v hm' hv' (E.bit u) (shiftBits 0 ω)
      have eq : v.length + n*p = cs.length + (n+1)*p := by rw [hl', Nat.succ_mul]; omega
      refine ⟨ys, _, Runs.more (by simp) (pop.seq (hd.seq hb)) hr, hy, ly.trans eq,
        vy, fun i hi hi' => (ky i hi hi').trans ((extendManyStage_num p hu hi).trans (keep i hi')), ?_⟩
      rw [eq] at ty
      have te : E.time u = p*(8*w+3)+3 := extendManyStage_time p u
      have le := Nat.mul_le_mul_left (114+11*w) (Nat.le_add_right cs.length ((n+1)*p))
      rw [Nat.succ_mul (n+1)]
      unfold padCost at *
      omega
end Padding

section PadSpec
open Prepare
variable {w k m : ℕ} [NeZero w]

theorem marked_eq_of_num {xs ys : List (Cell w)} (hx : Marked xs) (hy : Marked ys)
    (hl : xs.length = ys.length) (hn : ∀ i : Fin w, i ≠ 0 → num i xs = num i ys) : xs = ys := by
  have he (i : Fin w) : track i xs = track i ys := by
    by_cases hi : i = 0
    · subst i
      obtain ⟨x, u, rfl, h, hu⟩ := hx
      obtain ⟨y, v, rfl, g, gv⟩ := hy
      simp only [track_cons, h, g]
      congr 1
      apply List.ext_getElem (by simpa using hl)
      intro a ha hb
      rw [length_track] at ha hb
      simp only [track, List.getElem_map]
      rw [hu _ (List.getElem_mem ha), gv _ (List.getElem_mem hb)]
    · have hp : 0 < xs.length := List.length_pos_iff.mpr (ne_nil_of_marked hx)
      rw [← tcBits_eq_of_sval (length_track i xs) hp (rfl : sval (track i xs) = num i xs),
        ← tcBits_eq_of_sval ((length_track i ys).trans hl.symm) hp (rfl : sval (track i ys) = num i ys),
        show sval (track i xs) = sval (track i ys) from hn i hi]
  apply List.ext_getElem hl
  intro a ha hb
  funext i
  simpa only [track, List.getElem_map] using
    List.getElem_of_eq (he i) (show a < _ by rw [length_track]; exact ha)

def auxValue (m : ℕ) (b : Fin k → ℤ) (i : Fin w) : ℤ :=
  if h : i.val - 1 < k then b ⟨i.val - 1, h⟩
  else if i.val - 1 < k + m then (2:ℤ)^inputLen b else 0

theorem num_auxLayout (b : Fin k → ℤ) (i : Fin w) (hi : i ≠ 0) {n : ℕ}
    (hn : inputLen b + 2 ≤ n) :
    num i (rhsLayout w n (Main.auxRhs (m := m) b (2 ^ inputLen b))) = auxValue m b i := by
  rw [num, track_rhsLayout, ite_eq_right hi]
  unfold auxValue
  by_cases a : i.val - 1 < k
  · have d : i.val - 1 < k + m := by omega
    let r : Fin k := ⟨i.val - 1, a⟩
    have hidx : (⟨i.val - 1, d⟩ : Fin (k+m)) = Fin.castAdd m r := rfl
    simp only [a, d, dite_true, hidx, Main.auxRhs, Fin.append_left]
    apply sval_tcBits (by omega)
    apply inRange_of_natAbs_lt
    exact (natAbs_lt_two_pow_intLen (b r)).trans_le
      (Nat.pow_le_pow_right (by decide) (by have := intLen_le_inputLen b r; omega))
  · by_cases d : i.val - 1 < k + m
    · let r : Fin m := ⟨i.val - 1 - k, by omega⟩
      have hidx : (⟨i.val - 1, d⟩ : Fin (k+m)) = Fin.natAdd k r := by ext; simp [r]; omega
      simp only [a, d, dite_false, dite_true, ite_true, hidx, Main.auxRhs, Fin.append_right,
        Nat.cast_pow, Nat.cast_ofNat]
      apply sval_tcBits (by omega)
      apply inRange_of_natAbs_lt
      rw [Int.natAbs_pow]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    · simp only [a, d, dite_false, ite_false]
      rw [← tcBits_zero_right]
      exact sval_tcBits (by omega) (inRange_of_natAbs_lt (by simp))

theorem marked_rhsLayout {n : ℕ} (hn : 0 < n) (b : Fin k → ℤ) :
    Marked (rhsLayout w n b) := by
  cases n with
  | zero => omega
  | succ n =>
    unfold rhsLayout
    refine ⟨_, _, List.ofFn_succ, by simp, fun c hc => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    simp

def padIndex (k m w : ℕ) (hw : k + m + 2 ≤ w) : Fin w := ⟨k+m+1, by omega⟩

theorem padIndex_ne (hw : k + m + 2 ≤ w) : padIndex k m w hw ≠ 0 := by
  intro e
  have := congrArg Fin.val e
  simp [padIndex] at this

/-- Start with L + p + 2 cells. After one division the counter is 2^(L-1).
The loop extends by p + 2 cells exactly L - 1 times, reaching (p + 3)L cells. -/
def paddedProg (w k m p : ℕ) (hw : k + m + 5 ≤ w) : Prog :=
  letI : NeZero w := ⟨by omega⟩
  let j := padIndex k m w (by omega)
  .seq (auxPrefixProg w k (m+1) (p+1) (by omega))
    (.seq (divideStage 2 j j (padIndex_ne _)).prog
      (.seq (.step (.push false)) (.scan (padBody (j := j) (padIndex_ne _) (p+2)))))

def padBound (w p L : ℕ) :=
  (415*w+1680)*L^2 + (4*w + (2*(w*(2+(p+1)))+3)) +
    ((114+11*w)*(L+1+(p+1)) + (1 + L*padCost w (p+2) ((p+3)*L)))

theorem paddedProg_runs (p : ℕ) (hw : k + m + 5 ≤ w) (b : Fin k → ℤ) (ω : Stream) :
    ∃ d, Runs (paddedProg w k m p hw) (ordInput b) ω
      ⟨rest (rhsLayout w ((p+3)*inputLen b) (Main.auxRhs (m := m) b (2 ^ inputLen b))) [],
        [], false⟩ 0 d ∧ d ≤ padBound w p (inputLen b) := by
  let j := padIndex k m w (by omega)
  have hj : j ≠ 0 := padIndex_ne _
  let cs := rhsLayout w (inputLen b + 1 + (p+1)) (Main.auxRhs (m := m+1) b (2 ^ inputLen b))
  have hm : Marked cs := marked_rhsLayout (by omega) _
  have hl : cs.length = inputLen b + 1 + (p+1) := by simp [cs, rhsLayout, Nat.add_assoc]
  have hv : num j cs = (2:ℤ)^inputLen b := by
    unfold cs
    rw [num_auxLayout b j hj (by omega)]
    simp [auxValue, j, padIndex, Nat.add_assoc]
  obtain ⟨d, h, ht⟩ := auxPrefixProg_runs (w := w) (m := m+1) (by omega) b (p+1) ω
  let S := divideStage 2 j j hj
  let u := S.out cs
  have hu : Marked u := S.marked cs hm
  have hul : u.length = cs.length := divideStage_length 2 j hj cs
  have hL := one_le_inputLen b
  let n := inputLen b - 1
  have en : n + 1 = inputLen b := by unfold n; omega
  have huv : num j u = (2:ℤ)^n := by
    have e := (divideStage_num (a := 2) (by decide) j hj (ne_nil_of_marked hm)).1
    rw [hv, ← en, pow_succ] at e
    simpa using e
  have hd := S.runs hm [] false (shiftBits 0 ω)
  have push : Runs (.step (.push false)) ⟨rest u [], [], S.bit cs⟩
      (shiftBits 0 (shiftBits 0 ω)) ⟨rest u [], [false], S.bit cs⟩ 0 1 := .step
  obtain ⟨ys, e, he, hy, ly, vy, ky, ty⟩ :=
    padLoop_runs hj (p+2) n u hu huv (S.bit cs) (shiftBits 0 (shiftBits 0 (shiftBits 0 ω)))
  have len : u.length + n*(p+2) = (p+3)*inputLen b := by rw [hul, hl, ← en]; ring
  rw [len] at ly ty
  rw [en] at ty
  have hn : inputLen b + 2 ≤ (p+3)*inputLen b := by nlinarith
  have eq : ys = rhsLayout w ((p+3)*inputLen b) (Main.auxRhs (m := m) b (2 ^ inputLen b)) := by
    apply marked_eq_of_num hy (marked_rhsLayout (by omega) _) (by simp [rhsLayout, ly])
    intro i hi
    rw [num_auxLayout b i hi hn]
    by_cases hij : i = j
    · subst i
      rw [vy]
      simp [auxValue, j, padIndex]
    rw [ky i hi hij]
    have keep : num i u = num i cs :=
      congrArg sval (divideStage_track (a := 2) (by decide) j hj (ne_nil_of_marked hm) hij)
    rw [keep]
    unfold cs
    rw [num_auxLayout b i hi (by omega)]
    have ne : i.val ≠ k+m+1 := fun e => hij (Fin.ext e)
    have pos : i.val ≠ 0 := fun e => hi (Fin.ext e)
    unfold auxValue
    split_ifs <;> first | rfl | omega
  rw [eq] at he
  have td : S.time cs ≤ (114+11*w)*(inputLen b+1+(p+1)) := by
    have ht' := divideStage_time_le 2 j hj (ne_nil_of_marked hm)
    rw [hl, show 36*2+11*w+42 = 114+11*w by omega] at ht'
    exact ht'
  exact ⟨_, h.seq (hd.seq (push.seq he)), Nat.add_le_add ht (Nat.add_le_add td (Nat.add_le_add_left ty 1))⟩

end PadSpec


theorem padBound_le (w p L : ℕ) (h : 1 ≤ L) :
    padBound w p L ≤ padBound w p 1 * L^2 := by
  let a := 4*w + (2*(w*(2+(p+1)))+3) + (114+11*w)*(1+(p+1)) + 1
  let b := 114+11*w + (p+2)*(8*w+3) + 8
  have e : padBound w p L + a*(L^2-1) + b*(L^2-L) = padBound w p 1 * L^2 := by
    have ha : 1 ≤ L^2 := by nlinarith
    have hb : L ≤ L^2 := by nlinarith
    suffices padBound w p L + a*(L^2-1) + b*(L^2-L) + a*1 + b*L =
        padBound w p 1 * L^2 + a*1 + b*L by omega
    rw [show ∀ x y z u v : ℕ, x+y+z+u+v = x+(y+u)+(z+v) by intros; omega,
      ← Nat.mul_add, ← Nat.mul_add, Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]
    unfold padBound padCost a b
    ring
  omega

section MainRest
open Prepare Main
variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)

/-- Build the exact padded input at rest. The extra track counts down by division by two. -/
noncomputable def mainRestProg : Prog :=
  paddedProg (W (auxMat A)) k m (padConst A - 3) (by have := le_W_auxMat A; omega)

theorem mainRestProg_runs (b : Fin k → ℤ) (ω : Stream) :
    ∃ d, Runs (mainRestProg A) (ordInput b) ω ⟨rest (inputTape A b) [], [], false⟩ 0 d ∧
      d ≤ padBound (W (auxMat A)) (padConst A - 3) 1 * (inputLen b)^2 := by
  have hw : k + m + 5 ≤ W (auxMat A) := by have := le_W_auxMat A; omega
  obtain ⟨d, hr, ht⟩ := paddedProg_runs (padConst A - 3) hw b ω
  have h : padConst A - 3 + 3 = padConst A := Nat.sub_add_cancel (by unfold padConst; omega)
  rw [h] at hr
  exact ⟨d, hr, ht.trans (padBound_le _ _ _ (one_le_inputLen b))⟩

theorem ordinaryAux_quadratic :
    ∃ C : ℕ, ∀ b ω, ∃ d, Runs (.seq (mainRestProg A) (auxStage A).prog) (ordInput b) ω
      ⟨rest ((auxStage A).out (inputTape A b)) [], [], (auxStage A).bit (inputTape A b)⟩ 0 d ∧
      d ≤ C * (inputLen b)^2 := by
  obtain ⟨C, hC⟩ := auxTime_le A
  refine ⟨padBound (W (auxMat A)) (padConst A - 3) 1 + C, fun b ω => ?_⟩
  obtain ⟨d, hr, ht⟩ := mainRestProg_runs A b ω
  obtain ⟨e, he, hb⟩ := replacePrefix (runs_toRest (inputTape A b) [] false ω) hr
    (auxProg_runs A b ω)
  refine ⟨e, he, hb.trans ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ht ((hC b).trans (Nat.mul_le_mul_left C (by nlinarith)))

end MainRest

end LinearFiber.InputConversion
