module

public import LinearFiber.Presburger

/-!
# Input encodings of the fixed bit programs

The statements `FiberStatement`, `IneqStatement` and the sampler specifications take the
right-hand side as a mathematical tuple; the encoding of the input enters only through the
theorems stating runs of the fixed bit programs (`Main.mainExec_runs`, `Signed.branch_runs`,
`Presburger.presTime_eq`). This file records what those input tapes are and compares them with an
ordinary binary encoding of the tuple. It proves facts about encodings only: injectivity, the
contents of every track, and length bounds. It contains no conversion program and claims no
bound, upper or lower, on the time of converting one encoding into another; equal lengths up to
constant factors say nothing about that time.

## Ordinary encoding

* `ordBits z`: a sign bit, then the magnitude of `z` least significant bit first, without leading
  zeros (`length_ordBits`: exactly `intLen z` bits; `size_le_length_of_uval`: no shorter magnitude
  string exists). Zero is `[false]`. `ordVal` decodes it (`ordVal_ordBits`).
* `ordTuple b`: every component framed by doubling its bits and appending `00` (`frame`). It is
  injective (`ordTuple_injective`) and has length between `2 (L - 1)` and `4 (L - 1)` for
  `L = inputLen b` (`length_ordTuple_bounds`). The empty tuple is the empty string.

## Track layouts

* Two's complement on `n` cells is the shortest two's complement string followed by copies of the
  sign bit (`tcBits_signExtend`); for `z ≥ 0` it is `ordBits` with the sign bit moved to the end
  (`tcBits_intLen_of_nonneg`).
* `Prepare.initTape`: the marker track is `true` then `false`s (`track_initTape_zero`), every
  right-hand-side track is the sign extension of its value (`track_initTape_rhs_extend`), every
  other track is all `false` (`track_initTape_work`).
* **Trivial cone** (`Bounded.prepInput A b`): `W A` tracks, exactly `inputLen b` cells
  (`length_prepInput`), injective (`prepInput_injective`). `k + m + 6 ≤ W A` (`le_W`).
* **Nontrivial cone** (`Main.mainInput A b`): `W (auxMat A)` tracks, `padConst A * inputLen b`
  cells (`length_mainInput`), injective (`mainInput_injective`). The slack tracks hold `2 ^ L`,
  which is a function of the tape length alone (`num_slackTrack_inputTape`,
  `inputLen_eq_length_inputTape_div`). The fixed programs read this tape as given: forming it is
  not part of any charged run.
* `mainTape A b` is the tape of `Main.mainExec A` (`mainTape_runs`, `mainTape_injective`).
* Both layouts have length between fixed multiples of the ordinary length
  (`ordTuple_le_prepInput`, `prepInput_le_ordTuple`, `ordTuple_le_mainInput`,
  `mainInput_le_ordTuple`).

## Inequalities and formulas

* `branchTape A H b h σ` is the input tape of the fixed program of the sign pattern `σ`
  (`branchTape_runs`); the deterministic phase of `Signed.signedExec` is the sum of the times of the
  `2 ^ m` runs, each on its own tape (`signedExec_decideCost_runs`). Every branch tape determines
  `(b, h)` (`branchTape_injective`); the total length is between `2 ^ m * L` and a fixed multiple
  of `L` (`sum_length_branchTape`).
* For a quantifier-free formula the tapes are `pieceTape n p q t θ σ`, one per accepted piece and
  sign pattern (`presTime_eq_runs`); each determines `t` (`pieceTape_injective`) and has length
  between `inputLen t` and a fixed multiple of it (`length_pieceTape_ge`, `length_pieceTape_le`).
-/

@[expose] public section

open Matrix

namespace LinearFiber.InputEncoding

open Cost Arithmetic

/-! ## Ordinary signed binary encoding -/

/-- The magnitude bits of `n`, least significant first, without leading zeros. -/
def magBits (n : ℕ) : List Bool := tcBits n.size (n : ℤ)

theorem length_magBits (n : ℕ) : (magBits n).length = n.size := length_tcBits _ _

theorem uval_magBits (n : ℕ) : uval (magBits n) = n := by
  have h := uval_tcBits n.size (n : ℤ)
  have hd : (n : ℤ) / 2 ^ n.size = 0 :=
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast Nat.lt_size_self n)
  rw [hd, mul_zero, add_zero] at h
  exact_mod_cast h

/-- No bit string of a magnitude is shorter than `magBits`: it has no redundant leading zero. -/
theorem size_le_length_of_uval {l : List Bool} {n : ℕ} (h : uval l = n) : n.size ≤ l.length :=
  Nat.size_le.2 (h ▸ uval_lt l)

/-- Ordinary signed binary: the sign bit, then the magnitude bits. -/
def ordBits (z : ℤ) : List Bool := decide (z < 0) :: magBits z.natAbs

theorem length_ordBits (z : ℤ) : (ordBits z).length = intLen z := by
  simp [ordBits, length_magBits, intLen, Nat.add_comm]

/-- Decoding of `ordBits`. -/
def ordVal : List Bool → ℤ
  | [] => 0
  | s :: l => if s then -(uval l : ℤ) else uval l

theorem ordVal_ordBits (z : ℤ) : ordVal (ordBits z) = z := by
  by_cases h : z < 0
  · simp only [ordBits, h, decide_true, ordVal, ite_true, uval_magBits]
    omega
  · simp only [ordBits, h, decide_false, ordVal, Bool.false_eq_true, ite_false, uval_magBits]
    omega

theorem ordBits_injective : Function.Injective ordBits := fun a b h => by
  rw [← ordVal_ordBits a, h, ordVal_ordBits]

theorem ordBits_zero : ordBits 0 = [false] := by simp [ordBits, magBits, tcBits]

/-- A self-delimiting frame: every bit doubled as `1 x`, then `0 0`. -/
def frame (l : List Bool) : List Bool := l.flatMap (fun x => [true, x]) ++ [false, false]

theorem frame_nil : frame [] = [false, false] := rfl

theorem frame_cons (x : Bool) (l : List Bool) : frame (x :: l) = true :: x :: frame l := by
  simp [frame]

theorem length_frame (l : List Bool) : (frame l).length = 2 * l.length + 2 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [frame_cons, List.length_cons, List.length_cons, ih, List.length_cons]; ring

theorem frame_append_inj {l l' r r' : List Bool} (h : frame l ++ r = frame l' ++ r') :
    l = l' ∧ r = r' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => simpa [frame_nil] using h
    | cons x l' => simp [frame_nil, frame_cons] at h
  | cons x l ih =>
    cases l' with
    | nil => simp [frame_nil, frame_cons] at h
    | cons x' l' =>
      simp only [frame_cons, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

/-- A fixed unambiguous encoding of a tuple: the frames of its components in order. -/
def ordTuple : {k : ℕ} → (Fin k → ℤ) → List Bool
  | 0, _ => []
  | _ + 1, b => frame (ordBits (b 0)) ++ ordTuple (fun i => b i.succ)

theorem ordTuple_zero (b : Fin 0 → ℤ) : ordTuple b = [] := rfl

theorem length_ordTuple : ∀ {k : ℕ} (b : Fin k → ℤ),
    (ordTuple b).length = 2 * ∑ i, intLen (b i) + 2 * k
  | 0, _ => rfl
  | k + 1, b => by
    rw [ordTuple, List.length_append, length_frame, length_ordBits, length_ordTuple,
      Fin.sum_univ_succ]
    ring

theorem one_le_intLen (z : ℤ) : 1 ≤ intLen z := Nat.le_add_right _ _

/-- The ordinary length is comparable to `L = inputLen b`. -/
theorem length_ordTuple_bounds {k : ℕ} (b : Fin k → ℤ) :
    2 * (inputLen b - 1) ≤ (ordTuple b).length ∧
      (ordTuple b).length ≤ 4 * (inputLen b - 1) := by
  have hk : ∑ _i : Fin k, 1 ≤ ∑ i, intLen (b i) :=
    Finset.sum_le_sum fun i _ => one_le_intLen (b i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hk
  rw [length_ordTuple]
  unfold inputLen
  omega

theorem inputLen_le_length_ordTuple {k : ℕ} (b : Fin k → ℤ) :
    inputLen b ≤ (ordTuple b).length + 1 := by
  have := (length_ordTuple_bounds b).1
  omega

theorem ordTuple_injective : ∀ {k : ℕ}, Function.Injective (ordTuple (k := k))
  | 0 => fun _ _ _ => funext fun i => i.elim0
  | k + 1 => fun b b' h => by
    change frame _ ++ ordTuple _ = frame _ ++ ordTuple _ at h
    obtain ⟨h0, ht⟩ := frame_append_inj h
    have h0' := ordBits_injective h0
    have ht' := ordTuple_injective ht
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h0'
    · exact congrFun ht' j

/-! ## Two's complement, sign extension and the cells of `initTape` -/

theorem tcBits_add (j t : ℕ) (v : ℤ) :
    tcBits (j + t) v = tcBits j v ++ tcBits t (v / 2 ^ j) := by
  induction j generalizing v with
  | zero => simp [tcBits]
  | succ j ih =>
    rw [Nat.add_right_comm j 1 t]
    simp only [tcBits, ih, List.cons_append]
    rw [Int.ediv_ediv_of_nonneg (by norm_num), ← pow_succ']

theorem tcBits_zero_right (t : ℕ) : tcBits t 0 = List.replicate t false := by
  induction t with
  | zero => rfl
  | succ t ih => simp [tcBits, ih, List.replicate_succ]

theorem tcBits_neg_one (t : ℕ) : tcBits t (-1) = List.replicate t true := by
  induction t with
  | zero => rfl
  | succ t ih => simp [tcBits, ih, List.replicate_succ]

theorem ediv_two_pow_of_inRange {j : ℕ} (hj : 1 ≤ j) {v : ℤ} (h : InRange j v) :
    v / 2 ^ j = if v < 0 then -1 else 0 := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  unfold InRange at h
  simp only [Nat.add_sub_cancel] at h
  have hp : (2 : ℤ) ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
  have hpos : (0 : ℤ) < 2 ^ j := by positivity
  split_ifs with hv
  · exact ((Int.ediv_emod_unique (a := v) (r := v + 2 ^ (j + 1)) (q := -1) (by omega)).2
      ⟨by ring, by omega, by omega⟩).1
  · exact ((Int.ediv_emod_unique (a := v) (r := v) (q := 0) (by omega)).2
      ⟨by ring, by omega, by omega⟩).1

/-- **Sign extension.** On more cells, two's complement repeats the sign bit. -/
theorem tcBits_signExtend {j : ℕ} (hj : 1 ≤ j) {v : ℤ} (h : InRange j v) (t : ℕ) :
    tcBits (j + t) v = tcBits j v ++ List.replicate t (decide (v < 0)) := by
  rw [tcBits_add, ediv_two_pow_of_inRange hj h]
  by_cases hv : v < 0
  · simp [hv, tcBits_neg_one]
  · simp [hv, tcBits_zero_right]

theorem inRange_intLen (z : ℤ) : InRange (intLen z) z :=
  Prepare.inRange_of_natAbs_lt (natAbs_lt_two_pow_intLen z)

/-- For `z ≥ 0` the shortest two's complement string is the magnitude bits followed by the sign
bit `0`, i.e. `ordBits z` with its sign bit moved to the end. -/
theorem tcBits_intLen_of_nonneg {z : ℤ} (hz : 0 ≤ z) :
    tcBits (intLen z) z = magBits z.natAbs ++ [false] := by
  have hzn : ((z.natAbs : ℕ) : ℤ) = z := Int.natAbs_of_nonneg hz
  rw [intLen, Nat.add_comm, tcBits_add]
  have hd : z / 2 ^ z.natAbs.size = 0 := by
    refine Int.ediv_eq_zero_of_lt hz ?_
    rw [← hzn]
    exact_mod_cast Nat.lt_size_self _
  rw [hd, magBits, hzn]
  rfl

section InitTape

open Prepare

variable (k m d₀ s : ℕ)

theorem track_initTape (tr : Fin (numTracks k m d₀ s)) (n : ℕ) (h : Fin k → ℤ) :
    track tr (initTape k m d₀ s n h) = List.ofFn fun i : Fin n =>
      if tr = 0 then decide (i.val = 0)
      else if hlt : tr.val - 1 < k then (tcBits n (h ⟨tr.val - 1, hlt⟩)).getD i false
      else false := by
  simp [track, initTape, List.map_ofFn, Function.comp_def]

/-- The marker track: `true` on the first cell, `false` elsewhere. -/
theorem track_initTape_zero {n : ℕ} (hn : 0 < n) (h : Fin k → ℤ) :
    track 0 (initTape k m d₀ s n h) = true :: List.replicate (n - 1) false := by
  obtain ⟨n, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  rw [track_initTape, List.ofFn_succ]
  simp [List.ofFn_const]

/-- Every track other than the marker and the right-hand sides is zero: the work space is
allocated in the input. -/
theorem track_initTape_work {tr : Fin (numTracks k m d₀ s)} (h0 : tr ≠ 0)
    (hk : ¬ tr.val - 1 < k) (n : ℕ) (h : Fin k → ℤ) :
    track tr (initTape k m d₀ s n h) = List.replicate n false := by
  rw [track_initTape]
  simp [h0, hk, List.ofFn_const]

/-- A right-hand-side track is the shortest two's complement string of its value, followed by
`n - intLen (h r)` copies of the sign bit. -/
theorem track_initTape_rhs_extend {n : ℕ} (h : Fin k → ℤ) (r : Fin k)
    (hn : intLen (h r) ≤ n) :
    track (trackIdx (Track.rhs r : Track k m d₀ s)) (initTape k m d₀ s n h) =
      tcBits (intLen (h r)) (h r) ++ List.replicate (n - intLen (h r)) (decide (h r < 0)) := by
  rw [track_initTape_rhs]
  obtain ⟨t, rfl⟩ : ∃ t, n = intLen (h r) + t := ⟨n - intLen (h r), by omega⟩
  rw [tcBits_signExtend (one_le_intLen _) (inRange_intLen _), Nat.add_sub_cancel_left]

end InitTape

theorem physR_injective {w : ℕ} (hw : 0 < w) :
    Function.Injective (physR : List (Cell w) → List Bool) := by
  intro cs cs' h
  induction cs generalizing cs' with
  | nil =>
    cases cs' with
    | nil => rfl
    | cons c cs' =>
      have hl := congrArg List.length h
      rw [length_physR, length_physR, List.length_nil, List.length_cons, mul_zero] at hl
      exact absurd hl.symm (Nat.mul_pos hw (Nat.succ_pos _)).ne'
  | cons c cs ih =>
    cases cs' with
    | nil =>
      have hl := congrArg List.length h
      rw [length_physR, length_physR, List.length_nil, List.length_cons, mul_zero] at hl
      exact absurd hl (Nat.mul_pos hw (Nat.succ_pos _)).ne'
    | cons c' cs' =>
      rw [physR_cons, physR_cons] at h
      obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
      have hc : c = c' := by rw [← Cell.dec_enc c, h1, Cell.dec_enc]
      rw [hc, ih h2]

/-! ## The input of the bounded standard form (trivial cone) -/

section Trivial

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)

/-- The cells of `Bounded.prepInput A b`. -/
noncomputable def inputCells (b : Fin k → ℤ) : List (Cell (Prepare.W A)) :=
  Prepare.initTape k m (Branches.kernelDim A) (Partition.maxBoxCount A) (inputLen b) b

theorem prepInput_eq (b : Fin k → ℤ) :
    Bounded.prepInput A b = ⟨[], physR (inputCells A b), false⟩ := rfl

/-- The number of tracks depends on `A`: the marker, `k` right-hand sides, `m + 5` fixed work
tracks and `1 + kernelDim A + m` tracks per box slot. -/
theorem W_eq : Prepare.W A =
    6 + k + m + Partition.maxBoxCount A * (1 + Branches.kernelDim A + m) := by
  simp only [Prepare.W, Prepare.numTracks]
  omega

theorem le_W : k + m + 6 ≤ Prepare.W A := by rw [W_eq]; omega

theorem W_pos : 0 < Prepare.W A := by have := le_W A; omega

/-- Exactly `inputLen b` cells of `W A` bits. -/
theorem length_prepInput (b : Fin k → ℤ) :
    (Bounded.prepInput A b).right.length = Prepare.W A * inputLen b := by
  simp [prepInput_eq, inputCells, length_physR, Prepare.length_initTape]

/-- `L` is the length of the tape divided by the fixed number of tracks. -/
theorem inputLen_eq_length_prepInput_div (b : Fin k → ℤ) :
    inputLen b = (Bounded.prepInput A b).right.length / Prepare.W A := by
  rw [length_prepInput, Nat.mul_div_cancel_left _ (W_pos A)]

theorem inRange_inputLen (b : Fin k → ℤ) (r : Fin k) : InRange (inputLen b) (b r) :=
  Prepare.inRange_of_natAbs_lt ((natAbs_lt_two_pow_intLen (b r)).trans_le
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right (intLen_le_inputLen b r) 1)))

theorem num_inputCells (b : Fin k → ℤ) (r : Fin k) :
    num (Prepare.trackIdx (Prepare.Track.rhs r : Prepare.Track k m (Branches.kernelDim A)
      (Partition.maxBoxCount A))) (inputCells A b) = b r :=
  Prepare.num_initTape_rhs _ _ _ _ (one_le_inputLen b) b r (inRange_inputLen b r)

/-- The right-hand-side track `r` is `b r` sign-extended to `L` cells. -/
theorem track_inputCells_rhs (b : Fin k → ℤ) (r : Fin k) :
    track (Prepare.trackIdx (Prepare.Track.rhs r : Prepare.Track k m (Branches.kernelDim A)
      (Partition.maxBoxCount A))) (inputCells A b) =
      tcBits (intLen (b r)) (b r) ++
        List.replicate (inputLen b - intLen (b r)) (decide (b r < 0)) :=
  track_initTape_rhs_extend _ _ _ _ b r (intLen_le_inputLen b r)

theorem prepInput_injective : Function.Injective (Bounded.prepInput A) := by
  intro b b' h
  have h1 : physR (inputCells A b) = physR (inputCells A b') := congrArg Tape.right h
  have h2 := physR_injective (W_pos A) h1
  funext r
  rw [← num_inputCells A b r, h2, num_inputCells]

theorem ordTuple_le_prepInput (b : Fin k → ℤ) :
    (ordTuple b).length ≤ 4 * (Bounded.prepInput A b).right.length := by
  rw [length_prepInput]
  have h1 := (length_ordTuple_bounds b).2
  have h2 : inputLen b ≤ Prepare.W A * inputLen b := Nat.le_mul_of_pos_left _ (W_pos A)
  omega

theorem prepInput_le_ordTuple (b : Fin k → ℤ) :
    (Bounded.prepInput A b).right.length ≤ Prepare.W A * ((ordTuple b).length + 1) := by
  rw [length_prepInput]
  exact Nat.mul_le_mul_left _ (inputLen_le_length_ordTuple b)

end Trivial

/-! ## The input of the program on a nontrivial cone -/

section Nontrivial

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)

theorem one_le_padConst : 1 ≤ Main.padConst A := by unfold Main.padConst; omega

/-- `padConst A * L` cells of `W (auxMat A)` bits. -/
theorem length_mainInput (b : Fin k → ℤ) :
    (Main.mainInput A b).right.length =
      Prepare.W (Main.auxMat A) * (Main.padConst A * inputLen b) := by
  simp [Main.mainInput, length_physR, Main.length_inputTape, Main.padLen]

theorem le_W_auxMat : k + m + m + m + 6 ≤ Prepare.W (Main.auxMat A) := by
  have := le_W (Main.auxMat A)
  omega

theorem inputLen_eq_length_inputTape_div (b : Fin k → ℤ) :
    inputLen b = (Main.inputTape A b).length / Main.padConst A := by
  rw [Main.length_inputTape, Main.padLen,
    Nat.mul_div_cancel_left _ (by have := one_le_padConst A; omega)]

/-- The length marker on each slack track is `2 ^ L`, a function of the length of the tape. -/
theorem num_slackTrack_inputTape (b : Fin k → ℤ) (j : Fin m) :
    num (Main.slackTrack A j) (Main.inputTape A b) =
      2 ^ ((Main.inputTape A b).length / Main.padConst A) := by
  rw [Main.slackTrack, Main.num_inputTape, ← inputLen_eq_length_inputTape_div]
  simp [Main.auxRhs]

theorem num_inputTape_castAdd (b : Fin k → ℤ) (i : Fin k) :
    num (Main.rhsTrack A (Fin.castAdd m i)) (Main.inputTape A b) = b i := by
  rw [Main.num_inputTape]
  simp [Main.auxRhs]

theorem mainInput_injective : Function.Injective (Main.mainInput A) := by
  intro b b' h
  have h1 : physR (Main.inputTape A b) = physR (Main.inputTape A b') := congrArg Tape.right h
  have h2 := physR_injective (W_pos (Main.auxMat A)) h1
  funext i
  rw [← num_inputTape_castAdd A b i, h2, num_inputTape_castAdd]

theorem ordTuple_le_mainInput (b : Fin k → ℤ) :
    (ordTuple b).length ≤ 4 * (Main.mainInput A b).right.length := by
  rw [length_mainInput]
  have h1 := (length_ordTuple_bounds b).2
  have h2 : inputLen b ≤ Main.padConst A * inputLen b :=
    Nat.le_mul_of_pos_left _ (one_le_padConst A)
  have h3 : Main.padConst A * inputLen b ≤
      Prepare.W (Main.auxMat A) * (Main.padConst A * inputLen b) :=
    Nat.le_mul_of_pos_left _ (W_pos _)
  omega

theorem mainInput_le_ordTuple (b : Fin k → ℤ) :
    (Main.mainInput A b).right.length ≤
      Prepare.W (Main.auxMat A) * Main.padConst A * ((ordTuple b).length + 1) := by
  rw [length_mainInput, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (inputLen_le_length_ordTuple b)

end Nontrivial

/-! ## The input of the algorithm on a fixed matrix -/

section Fixed

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)

/-- The input tape read by the deterministic phase of `Main.mainExec A`: its layout depends on
whether the cone of `A` is trivial, a fixed property of `A`. -/
noncomputable def mainTape (b : Fin k → ℤ) : Tape :=
  if Cone.fiberTrivial A then Bounded.prepInput A b else Main.mainInput A b

theorem mainTape_injective : Function.Injective (mainTape A) := by
  intro b b' he
  unfold mainTape at he
  cases hc : Cone.fiberTrivial A
  · simp only [hc, Bool.false_eq_true, ite_false] at he
    exact mainInput_injective A he
  · simp only [hc, ite_true] at he
    exact prepInput_injective A he

/-- One program, fixed before the input, runs on `mainTape A b` for every `b` in exactly
`(Main.mainExec A b).decideCost` bit steps, reading no random bits. The cost of `mainTape A b`
itself is not part of this run. -/
theorem mainTape_runs :
    ∃ prog : Prog, ∀ (b : Fin k → ℤ) (ω : Stream), ∃ out,
      Runs prog (mainTape A b) ω out 0 (Main.mainExec A b).decideCost := by
  cases hc : Cone.fiberTrivial A
  · exact ⟨_, fun b ω => ⟨_, by
      simp only [mainTape, hc, Bool.false_eq_true, ite_false]
      exact (Main.mainExec_runs b ω).2 hc⟩⟩
  · exact ⟨_, fun b ω => ⟨_, by
      simp only [mainTape, hc, ite_true]
      exact (Main.mainExec_runs b ω).1 hc⟩⟩

end Fixed

/-! ## Fixed linear constraints: one tape per sign pattern -/

section Signed

open Signed

variable {k l m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)

/-- The input tape of the fixed program of the sign pattern `σ` in `Signed.branch_runs`. -/
noncomputable def branchTape (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) : Tape :=
  if trivialBranch A H σ then Bounded.prepInput (signMat A H σ) (signRhs b h σ)
  else Main.mainInput (signMat A H σ) (signRhs b h σ)

theorem branchTape_of_trivial {σ : Fin m → Bool} (hσ : trivialBranch A H σ = true)
    (b : Fin k → ℤ) (h : Fin l → ℤ) :
    branchTape A H b h σ = Bounded.prepInput (signMat A H σ) (signRhs b h σ) := by
  simp [branchTape, hσ]

theorem branchTape_of_nontrivial {σ : Fin m → Bool} (hσ : trivialBranch A H σ = false)
    (b : Fin k → ℤ) (h : Fin l → ℤ) :
    branchTape A H b h σ = Main.mainInput (signMat A H σ) (signRhs b h σ) := by
  simp [branchTape, hσ]

/-- For each sign pattern one program, fixed before the input, runs on `branchTape A H b h σ` for
every input in exactly the time charged for the branch, reading no random bits. -/
theorem branchTape_runs (σ : Fin m → Bool) :
    ∃ prog : Prog, ∀ (b : Fin k → ℤ) (h : Fin l → ℤ) (ω : Stream), ∃ out,
      Runs prog (branchTape A H b h σ) ω out 0 ((ingredients A H).branchTime b h σ) := by
  cases hσ : trivialBranch A H σ
  · exact ⟨_, fun b h ω => ⟨_, by
      rw [branchTape_of_nontrivial A H hσ]
      exact (branch_runs b h σ ω).2 hσ⟩⟩
  · exact ⟨_, fun b h ω => ⟨_, by
      rw [branchTape_of_trivial A H hσ]
      exact (branch_runs b h σ ω).1 hσ⟩⟩

/-- The deterministic phase is the sum of the times of `2 ^ m` runs of fixed programs, each on its
own input tape `branchTape A H b h σ`. -/
theorem signedExec_decideCost_runs :
    (∀ (b : Fin k → ℤ) (h : Fin l → ℤ),
      (signedExec A H (b, h)).decideCost = ∑ σ, (ingredients A H).branchTime b h σ) ∧
    ∀ σ, ∃ prog : Prog, ∀ (b : Fin k → ℤ) (h : Fin l → ℤ) (ω : Stream), ∃ out,
      Runs prog (branchTape A H b h σ) ω out 0 ((ingredients A H).branchTime b h σ) :=
  ⟨fun b h => signedExec_decideCost (b, h), branchTape_runs A H⟩

theorem signRhs_inj {b b' : Fin k → ℤ} {h h' : Fin l → ℤ} {σ : Fin m → Bool}
    (he : signRhs b h σ = signRhs b' h' σ) : b = b' ∧ h = h' := by
  unfold signRhs at he
  obtain ⟨he, -⟩ := Main.append_eq_append_iff.1 he
  obtain ⟨he, -⟩ := Main.append_eq_append_iff.1 he
  exact Main.append_eq_append_iff.1 he

theorem branchTape_injective {b b' : Fin k → ℤ} {h h' : Fin l → ℤ} {σ : Fin m → Bool}
    (he : branchTape A H b h σ = branchTape A H b' h' σ) : b = b' ∧ h = h' := by
  unfold branchTape at he
  cases hσ : trivialBranch A H σ
  · simp only [hσ, Bool.false_eq_true, ite_false] at he
    exact signRhs_inj (mainInput_injective _ he)
  · simp only [hσ, ite_true] at he
    exact signRhs_inj (prepInput_injective _ he)

theorem inputLen_le_signRhs (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) :
    inputLen (Fin.append b h) ≤ inputLen (signRhs b h σ) := by
  have h1 := inputLen_append (Fin.append (Fin.append b h) (0 : Fin m → ℤ)) (signInd σ)
  have h2 := inputLen_append (Fin.append b h) (0 : Fin m → ℤ)
  have h3 := one_le_inputLen (signInd σ)
  have h4 := one_le_inputLen (0 : Fin m → ℤ)
  unfold signRhs
  omega

theorem length_branchTape_ge (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) :
    inputLen (Fin.append b h) ≤ (branchTape A H b h σ).right.length := by
  refine (inputLen_le_signRhs b h σ).trans ?_
  unfold branchTape
  split_ifs
  · rw [length_prepInput]
    exact Nat.le_mul_of_pos_left _ (W_pos _)
  · rw [length_mainInput]
    exact (Nat.le_mul_of_pos_left _ (one_le_padConst _)).trans
      (Nat.le_mul_of_pos_left _ (W_pos _))

/-- The length factor of the tape of `σ`. -/
noncomputable def branchConst (σ : Fin m → Bool) : ℕ :=
  (Prepare.W (signMat A H σ) +
    Prepare.W (Main.auxMat (signMat A H σ)) * Main.padConst (signMat A H σ)) * (1 + 3 * m)

theorem length_branchTape_le (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) :
    (branchTape A H b h σ).right.length ≤ branchConst A H σ * inputLen (Fin.append b h) := by
  have hs := inputLen_signRhs_le b h σ
  set W₁ := Prepare.W (signMat A H σ)
  set W₂ := Prepare.W (Main.auxMat (signMat A H σ))
  set P := Main.padConst (signMat A H σ)
  set L := inputLen (Fin.append b h)
  have e : branchConst A H σ * L = W₁ * ((1 + 3 * m) * L) + W₂ * P * ((1 + 3 * m) * L) := by
    unfold branchConst; ring
  rw [e]
  unfold branchTape
  split_ifs
  · rw [length_prepInput]
    exact (Nat.mul_le_mul_left _ hs).trans (Nat.le_add_right _ _)
  · rw [length_mainInput, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hs).trans (Nat.le_add_left _ _)

/-- The `2 ^ m` tapes together have length between `2 ^ m * L` and a fixed multiple of `L`, where
`L = inputLen (Fin.append b h)` is the length of `IneqStatement`. -/
theorem sum_length_branchTape (b : Fin k → ℤ) (h : Fin l → ℤ) :
    2 ^ m * inputLen (Fin.append b h) ≤ ∑ σ, (branchTape A H b h σ).right.length ∧
      ∑ σ, (branchTape A H b h σ).right.length ≤
        (∑ σ, branchConst A H σ) * inputLen (Fin.append b h) := by
  constructor
  · have := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => length_branchTape_ge A H b h σ
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] using this
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun σ _ => length_branchTape_le A H b h σ

end Signed

/-! ## Formulas: one tape per accepted piece and sign pattern -/

section Formula

open Presburger Elimination

variable (n p : ℕ) (q : QF)

/-- The input tape of the branch `σ` of the piece `θ` on parameters `t`. -/
noncomputable def pieceTape (t : Fin p → ℤ) (θ : Truth q) (σ : Fin (nv n p q) → Bool) :
    Tape :=
  branchTape (wA n p q) (wH n p q θ.1) (wb q t) (wh q θ) σ

/-- The deterministic phase of the sampler of a quantifier-free formula is the sum, over the
accepted pieces and the sign patterns, of runs of fixed programs, each on its own tape. -/
theorem presTime_eq_runs :
    (∀ t : Fin p → ℤ, presTime n p q t = ∑ θ : Truth q, if accept q θ = true then
      ∑ σ, (pieceIngr n p q θ).branchTime (wb q t) (wh q θ) σ else 0) ∧
    ∀ θ σ, ∃ prog : Prog, ∀ (t : Fin p → ℤ) (ω : Stream), ∃ out,
      Runs prog (pieceTape n p q t θ σ) ω out 0
        ((pieceIngr n p q θ).branchTime (wb q t) (wh q θ) σ) :=
  ⟨presTime_eq, fun θ σ => by
    obtain ⟨prog, hp⟩ := branchTape_runs (wA n p q) (wH n p q θ.1) σ
    exact ⟨prog, fun t ω => hp (wb q t) (wh q θ) ω⟩⟩

theorem pieceTape_injective {t t' : Fin p → ℤ} {θ : Truth q} {σ : Fin (nv n p q) → Bool}
    (he : pieceTape n p q t θ σ = pieceTape n p q t' θ σ) : t = t' := by
  obtain ⟨hb, -⟩ := branchTape_injective _ _ he
  exact (Main.append_eq_append_iff.1 hb).1

theorem length_pieceTape_ge (t : Fin p → ℤ) (θ : Truth q) (σ : Fin (nv n p q) → Bool) :
    inputLen t ≤ (pieceTape n p q t θ σ).right.length := by
  refine le_trans ?_ (length_branchTape_ge _ _ _ _ σ)
  have h1 := inputLen_append (wb q t) (wh q θ)
  have h2 : inputLen (wb q t) + 1 = inputLen t + inputLen fun i => termCst (dterm q i) :=
    inputLen_append t fun i => termCst (dterm q i)
  have h3 := one_le_inputLen (wh q θ)
  have h4 := one_le_inputLen fun i => termCst (dterm q i)
  omega

theorem length_pieceTape_le (t : Fin p → ℤ) (θ : Truth q) (σ : Fin (nv n p q) → Bool) :
    (pieceTape n p q t θ σ).right.length ≤
      branchConst (wA n p q) (wH n p q θ.1) σ * wConst q * inputLen t := by
  refine (length_branchTape_le _ _ _ _ σ).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (inputLen_wInput_le q t θ)

end Formula

/-! ## Boundary examples -/

section Examples

-- The empty tuple: `L = 1`, the empty ordinary string, a layout of one cell holding the marker.
example : inputLen (fun _ : Fin 0 => (0 : ℤ)) = 1 := by simp [inputLen]
example : ordTuple (fun _ : Fin 0 => (0 : ℤ)) = [] := rfl
example : Prepare.initTape 0 0 0 0 1 (fun i => i.elim0) = [fun tr => decide (tr = 0)] := by
  decide

-- Zero is `[false]`; on three cells its track is all `false`.
example : ordBits 0 = [false] := ordBits_zero
example : track 1 (Prepare.initTape 1 0 0 0 3 ![0]) = [false, false, false] := by decide

-- `-2` on three cells: two's complement `0 1 1`, least significant bit first, the last bit being
-- the copy of the sign bit; the work tracks are zero and the marker is on the first cell.
example : track 1 (Prepare.initTape 1 0 0 0 3 ![-2]) = [false, true, true] := by decide
example : num 1 (Prepare.initTape 1 0 0 0 3 ![-2]) = -2 := by decide
example : track 2 (Prepare.initTape 1 0 0 0 3 ![-2]) = [false, false, false] := by decide
example : track 0 (Prepare.initTape 1 0 0 0 3 ![-2]) = [true, false, false] := by decide
example : tcBits 2 (-2) = [false, true] := by decide
example : tcBits 5 (-2) = tcBits 2 (-2) ++ [true, true, true] := by decide

-- Two components on parallel tracks: the bits of `3` and `-1` share cells.
example : (Prepare.initTape 2 0 0 0 4 ![3, -1]).map (fun c => (c 1, c 2)) =
    [(true, true), (true, true), (false, true), (false, true)] := by decide

-- The ordinary encoding of `(3, -1)`: frames of `0 1 1` and `1 1`.
example : ordTuple ![(3 : ℤ), -1] =
    frame [false, true, true] ++ frame [true, true] := by
  simp [ordTuple, ordBits, magBits, tcBits, Nat.size, Nat.binaryRec]

end Examples

end LinearFiber.InputEncoding
