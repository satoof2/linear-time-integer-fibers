module

public import LinearFiber.FairReset

/-!
# Tape restoration for the fair-bit sampler of fixed linear constraints

`FairIntegration.fairSignedExec A H` restarts `Fair.Tape.machT` over the prepared boxes
`signedFairBoxes A H b h` of all trivial-cone sign branches, with outputs relabelled by
`Signed.conv`. Its cost counts the branch programs only: nothing brings a tape back for the next
attempt. This module replaces the trial by `FairReset.resetT`, which restores the prepared tape
after every rejecting branch, and charges the restoration.

* `resetSignedExec A H`: `fairSignedExec` with `FairReset.resetMergedExec` in place of
  `FairIntegration.fairMergedExec`; the relabelling `conv`, the flag `anyInfinite`, the decision
  time `decideTime` and the box list `signedFairBoxes` are unchanged.
* `resetSignedExec_decision_eq`, `resetSignedExec_decideCost_eq`, `resetSignedExec_sample_eq`,
  `resetSignedExec_bitsRead_eq`: same decision, decision cost, output and bits read as
  `fairSignedExec` on every input and stream. Only the sampling cost differs.
* `signedFairBoxes_clean`, `signedFairBoxes_restore_le`: every branch, whatever its sign pattern,
  starts from a tape with clear work tracks, and its restoration takes at most
  `signedRestoreConst A H · L` steps, with `L` the length of the original input `(b, h)`.
* `signedFairBoxes_rewind_reject`, `signedFairBoxes_two_rejects`: a rejecting branch of sign
  pattern `σ` gives back the prepared tape of `σ`, the one every branch of `σ` starts from.
* `resetSigned_spec`: `IneqStatement` and `FairBitSpec` for the same execution;
  `totalTime_resetSignedExec_linear`: expected total time `O_{A,H}(L)`, classification and
  restorations included.

Each sign pattern `σ` has its own prepared tape `Bounded.stdOut (signMat A H σ) (signRhs b h σ)`,
already laid out when sampling starts. Building these tapes from the ordinary input and switching
between them are not charged here.
-/

@[expose] public section

open Matrix Set MeasureTheory
open scoped ENNReal

namespace LinearFiber.ResetSigned

open LinearFiber.Fair LinearFiber.Fair.Tape LinearFiber.TrialCost
open LinearFiber.FairIntegration LinearFiber.FairReset
open Signed Bounded

variable {k l m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)

/-! ## 1. The execution -/

/-- **The fair-bit algorithm with restoration for `{x ∈ ℤ^m : A x = b, H x ≤ h}`.** As
`FairIntegration.fairSignedExec`, with the trial `FairReset.resetT` that restores the prepared tape
after every rejecting branch. -/
noncomputable def resetSignedExec (p : (Fin k → ℤ) × (Fin l → ℤ)) : Execution (Fin m → ℤ) :=
  resetMergedExec conv ((ingredients A H).anyInfinite p.1 p.2)
    ((ingredients A H).decideTime p.1 p.2) (signedFairBoxes A H p.1 p.2)

/-- Per-input-bit constant of the restoration, uniform over all `2^m` sign branches. -/
noncomputable def signedRestoreConst : ℕ :=
  (∑ σ : Fin m → Bool, restoreBranchConst (signMat A H σ)) * (1 + 3 * m)

variable {A H}

theorem resetSignedExec_eq (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    (resetSignedExec A H p).decision = (fairSignedExec A H p).decision ∧
      (resetSignedExec A H p).decideCost = (fairSignedExec A H p).decideCost ∧
      (resetSignedExec A H p).sample = (fairSignedExec A H p).sample ∧
      (resetSignedExec A H p).bitsRead = (fairSignedExec A H p).bitsRead :=
  resetMergedExec_eq conv _ _ _

theorem resetSignedExec_decision_eq (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    (resetSignedExec A H p).decision = (fairSignedExec A H p).decision :=
  (resetSignedExec_eq p).1

theorem resetSignedExec_decideCost_eq (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    (resetSignedExec A H p).decideCost = (fairSignedExec A H p).decideCost :=
  (resetSignedExec_eq p).2.1

theorem resetSignedExec_sample_eq (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    (resetSignedExec A H p).sample = (fairSignedExec A H p).sample :=
  (resetSignedExec_eq p).2.2.1

theorem resetSignedExec_bitsRead_eq (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    (resetSignedExec A H p).bitsRead = (fairSignedExec A H p).bitsRead :=
  (resetSignedExec_eq p).2.2.2

/-- The decision time is the sum of the branch program runs of `Signed.branch_runs`. -/
theorem resetSignedExec_decideCost (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    (resetSignedExec A H p).decideCost = ∑ σ, (ingredients A H).branchTime p.1 p.2 σ := by
  rw [resetSignedExec_decideCost_eq, fairSignedExec_decideCost]

theorem resetSignedExec_classify (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    ClassifiesAs (ineqSet A H p.1 p.2) (resetSignedExec A H p).decision := by
  rw [resetSignedExec_decision_eq]; exact fairSignedExec_classify p

theorem resetSignedExec_decision (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    (resetSignedExec A H p).decision = classOf (ineqSet A H p.1 p.2) :=
  (resetSignedExec_classify p).eq_classOf

theorem resetSignedExec_random_of_ne_finite {p : (Fin k → ℤ) × (Fin l → ℤ)}
    (hd : (resetSignedExec A H p).decision ≠ .finite) (ω : ℕ → Bool) :
    (resetSignedExec A H p).sample ω = none ∧ (resetSignedExec A H p).sampleCost ω = 0 ∧
      (resetSignedExec A H p).bitsRead ω = 0 :=
  resetMergedExec_random_of_ne_finite _ _ _ _ hd ω

/-! ## 2. Branches: clear work tracks, restoration time, restoration across branches -/

/-- Every branch, whatever its sign pattern, reads a prepared tape with clear work tracks. -/
theorem signedFairBoxes_clean {b : Fin k → ℤ} {h : Fin l → ℤ} {X : FairBox (m + m + m + l)}
    (hX : X ∈ signedFairBoxes A H b h) : FairBox.Clean X := by
  obtain ⟨σ, -, hX⟩ := mem_signedFairBoxes hX
  exact stdFairBoxes_clean _ hX

/-- The restoration time of a branch, in terms of the length of the original input `(b, h)`. -/
theorem signedFairBoxes_restore_le (b : Fin k → ℤ) (h : Fin l → ℤ)
    {X : FairBox (m + m + m + l)} (hX : X ∈ signedFairBoxes A H b h) :
    restoreConst (w := X.w) (extCells X.F) * X.cs.length + 4 ≤
      signedRestoreConst A H * inputLen (Fin.append b h) := by
  obtain ⟨σ, -, hX⟩ := mem_signedFairBoxes hX
  calc restoreConst (w := X.w) (extCells X.F) * X.cs.length + 4
      ≤ restoreBranchConst (signMat A H σ) * inputLen (signRhs b h σ) :=
        stdFairBoxes_restore_le _ _ hX
    _ ≤ (∑ τ, restoreBranchConst (signMat A H τ)) * ((1 + 3 * m) * inputLen (Fin.append b h)) :=
        Nat.mul_le_mul (Ingredients.le_sum_univ (fun τ => restoreBranchConst (signMat A H τ)) σ)
          (inputLen_signRhs_le b h σ)
    _ = signedRestoreConst A H * inputLen (Fin.append b h) := by
        unfold signedRestoreConst; ring

/-- Branch time plus restoration time, in terms of the length of the original input `(b, h)`. -/
theorem signedFairBoxes_step_le (b : Fin k → ℤ) (h : Fin l → ℤ)
    {X : FairBox (m + m + m + l)} (hX : X ∈ signedFairBoxes A H b h)
    (κ : Normalize.Key X.affine) :
    X.K κ * (X.cs.length + extCells X.F) +
        (restoreConst (w := X.w) (extCells X.F) * X.cs.length + 4) ≤
      (signedBranchConst A H + signedRestoreConst A H) * inputLen (Fin.append b h) := by
  have h1 := signedFairBoxes_branch_le b h hX κ
  have h2 := signedFairBoxes_restore_le b h hX
  rw [Nat.add_mul]; omega

/-- **Restoration within a sign branch.** A rejecting branch of sign pattern `σ` gives back the
prepared tape `stdOut (signMat A H σ) (signRhs b h σ)` of `σ`, the tape every branch of `σ`
starts from. -/
theorem signedFairBoxes_rewind_reject {b : Fin k → ℤ} {h : Fin l → ℤ} {σ : Fin m → Bool}
    {X : FairBox (m + m + m + l)} (hX : X ∈ stdFairBoxes (signMat A H σ) (signRhs b h σ))
    (κ : Normalize.Key X.affine) (v : ℕ → Bool) (hr : (X.prog κ).bit X.cs v = false) :
    HEq ((FairBox.rewind X κ).out X.cs v) (stdOut (signMat A H σ) (signRhs b h σ)) ∧
      ∀ Y ∈ stdFairBoxes (signMat A H σ) (signRhs b h σ),
        HEq ((FairBox.rewind X κ).out X.cs v) Y.cs :=
  stdFairBoxes_rewind_reject _ hX κ v hr

/-- Every branch of `signedFairBoxes` lies in the branch list of a trivial-cone sign pattern, and
after a rejection its tape is the prepared tape of that pattern again. -/
theorem signedFairBoxes_rewind_out {b : Fin k → ℤ} {h : Fin l → ℤ}
    {X : FairBox (m + m + m + l)} (hX : X ∈ signedFairBoxes A H b h)
    (κ : Normalize.Key X.affine) (v : ℕ → Bool) (hr : (X.prog κ).bit X.cs v = false) :
    ∃ σ, trivialBranch A H σ = true ∧ X ∈ stdFairBoxes (signMat A H σ) (signRhs b h σ) ∧
      HEq ((FairBox.rewind X κ).out X.cs v) (stdOut (signMat A H σ) (signRhs b h σ)) := by
  obtain ⟨σ, hσ, hX⟩ := mem_signedFairBoxes hX
  exact ⟨σ, hσ, hX, (signedFairBoxes_rewind_reject hX κ v hr).1⟩

/-- The run of a rejecting attempt of any branch: one `Cost.Runs` from its prepared tape back to
its prepared tape, reading the bits of the branch program. -/
theorem signedFairBoxes_runs_reject {b : Fin k → ℤ} {h : Fin l → ℤ}
    {X : FairBox (m + m + m + l)} (hX : X ∈ signedFairBoxes A H b h)
    (κ : Normalize.Key X.affine) (v : ℕ → Bool) (hr : (X.prog κ).bit X.cs v = false)
    (E : List Bool) (bit : Bool) :
    Cost.Runs (FairBox.rewind X κ).prog ⟨Arithmetic.rest X.cs E, [], bit⟩ v
      ⟨Arithmetic.rest X.cs E, [], false⟩
      ((X.prog κ).used X.cs v) ((FairBox.rewind X κ).time X.cs v) :=
  FairBox.rewind_runs_reject X κ v (signedFairBoxes_clean hX) hr E bit

/-- **Two rejections in a row within a sign branch**, on the same or two different boxes: one
`Cost.Runs` from the prepared tape of `σ` back to itself. -/
theorem signedFairBoxes_two_rejects {b : Fin k → ℤ} {h : Fin l → ℤ} {σ : Fin m → Bool}
    {X Y : FairBox (m + m + m + l)} (hX : X ∈ stdFairBoxes (signMat A H σ) (signRhs b h σ))
    (hY : Y ∈ stdFairBoxes (signMat A H σ) (signRhs b h σ))
    (κ : Normalize.Key X.affine) (μ : Normalize.Key Y.affine)
    (v : ℕ → Bool) (hx : (X.prog κ).bit X.cs v = false)
    (hy : (Y.prog μ).bit Y.cs (shiftBits ((X.prog κ).used X.cs v) v) = false)
    (E : List Bool) (bit : Bool) :
    Cost.Runs (.seq (FairBox.rewind X κ).prog (FairBox.rewind Y μ).prog)
      ⟨Arithmetic.rest (stdOut (signMat A H σ) (signRhs b h σ)) E, [], bit⟩ v
      ⟨Arithmetic.rest (stdOut (signMat A H σ) (signRhs b h σ)) E, [], false⟩
      ((X.prog κ).used X.cs v + (Y.prog μ).used Y.cs (shiftBits ((X.prog κ).used X.cs v) v))
      ((FairBox.rewind X κ).time X.cs v +
        (FairBox.rewind Y μ).time Y.cs (shiftBits ((X.prog κ).used X.cs v) v)) :=
  stdFairBoxes_two_rejects _ hX hY κ μ v hx hy E bit

/-! ## 3. The theorem -/

variable (A H) in
/-- **Theorem (fixed linear constraints, fair bits, restoration charged).** On the same execution
`resetSignedExec A H`: deterministic classification in `O_{A,H}(L)` (the sum of the branch program
runs of `Signed.branch_runs`); on every finite nonempty `ineqSet A H b h` an exactly uniform
output, almost sure stopping, expected bit time `O_{A,H}(L)` counting the restoration of the
prepared tape after every rejecting branch, and `log₂ |ineqSet A H b h| + O_{A,H}(1)` expected fair
bits. -/
theorem resetSigned_spec :
    IneqStatement A H (resetSignedExec A H) ∧
      FairBitSpec (fun p => ineqSet A H p.1 p.2) (resetSignedExec A H) := by
  set N := m + m + m + l
  set s := 2 ^ m * Ingredients.boxCountAll A H
  set K := signedMaxDen A H
  set d₀ := N
  set M := signedMaxCoef A H
  set C₀ := (Ingredients.minDensityAll A H)⁻¹
  set C_row : ℝ := (d₀ + N) * (2 * d₀ + M)
  set B := signedBranchConst A H + signedRestoreConst A H
  obtain ⟨c, hc_pow⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ (d₀ + 1) * (s * K : ℕ) * C₀)
    (by norm_num : (1 : ℝ) < 2)
  have hkey : ∀ p : (Fin k → ℤ) × (Fin l → ℤ),
      (ineqSet A H p.1 p.2).Finite → (ineqSet A H p.1 p.2).Nonempty →
      UniformOutput fairBits (resetSignedExec A H p).sample (ineqSet A H p.1 p.2) ∧
      fairBits {ω | (resetSignedExec A H p).sample ω = none} = 0 ∧
      ∫⁻ ω, (resetSignedExec A H p).bitsRead ω ∂fairBits ≤
        ENNReal.ofReal (Real.logb 2 (ineqSet A H p.1 p.2).ncard +
          (c + 1 + ((s * K : ℕ) + 2 + 2 * d₀ * C_row) * 2 ^ c)) ∧
      ∫⁻ ω, (resetSignedExec A H p).sampleCost ω ∂fairBits ≤
        (((s * K + d₀ * signedTapeConst A H + 2 + B) *
          (Nat.ceil (2 * C_row) + 2) * 2 ^ c * inputLen (Fin.append p.1 p.2) : ℕ) : ℝ≥0∞) := by
    intro p hf hne
    have hinf := Ingredients.not_anyInfinite_of_finite (I := ingredients A H) hf
    unfold resetSignedExec
    rw [hinf, ← image_conv_iUnion]
    obtain ⟨r₁, r₂, r₃, r₄⟩ := resetMergedExec_refinement (f := conv)
      (cost := (ingredients A H).decideTime p.1 p.2) injOn_conv
      (signedFairBoxes_represents hinf).1 (Ingredients.iUnion_nonempty_of_nonempty hne)
      (signedFairBoxes_sizeBound hinf) (signedFairBoxes_length_le p.1 p.2)
      (fun X hX => signedFairBoxes_den_le hX) (fun X hX => signedFairBoxes_dim_le hX)
      (fun X hX => signedFairBoxes_coefBound_le hX) hc_pow.le
      (fun X hX => signedFairBoxes_cs_length_le p.1 p.2 hX)
      (fun X hX κ => signedFairBoxes_step_le p.1 p.2 hX κ)
    refine ⟨r₁, r₂, r₃, r₄.trans ?_⟩
    have hL := one_le_inputLen (Fin.append p.1 p.2)
    set L := inputLen (Fin.append p.1 p.2)
    have hlin : s * K + d₀ * (signedTapeConst A H * L) + 2 + B * L ≤
        (s * K + d₀ * signedTapeConst A H + 2 + B) * L := by
      have h1 : s * K ≤ s * K * L := Nat.le_mul_of_pos_right _ hL
      have h2 : 2 ≤ 2 * L := Nat.le_mul_of_pos_right _ hL
      nlinarith
    have hmul : (s * K + d₀ * (signedTapeConst A H * L) + 2 + B * L) *
        (Nat.ceil (2 * C_row) + 2) * 2 ^ c ≤
        (s * K + d₀ * signedTapeConst A H + 2 + B) * (Nat.ceil (2 * C_row) + 2) * 2 ^ c * L := by
      calc (s * K + d₀ * (signedTapeConst A H * L) + 2 + B * L) *
              (Nat.ceil (2 * C_row) + 2) * 2 ^ c
          ≤ ((s * K + d₀ * signedTapeConst A H + 2 + B) * L) *
              (Nat.ceil (2 * C_row) + 2) * 2 ^ c :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlin)
        _ = (s * K + d₀ * signedTapeConst A H + 2 + B) * (Nat.ceil (2 * C_row) + 2) * 2 ^ c *
              L := by ring
    exact Nat.cast_le.2 hmul
  refine ⟨⟨resetSignedExec_classify,
    ⟨(ingredients A H).decideConst, fun p => by
      rw [resetSignedExec_decideCost_eq]
      simp only [fairSignedExec, fairMergedExec_decideCost]
      exact Ingredients.decideTime_le p.1 p.2⟩,
    fun p hf hne => (hkey p hf hne).1,
    fun p hf hne => (hkey p hf hne).2.1,
    ⟨(s * K + d₀ * signedTapeConst A H + 2 + B) * (Nat.ceil (2 * C_row) + 2) * 2 ^ c,
      fun p hf hne => (hkey p hf hne).2.2.2⟩⟩,
    ⟨c + 1 + ((s * K : ℕ) + 2 + 2 * d₀ * C_row) * 2 ^ c,
      fun p hf hne => (hkey p hf hne).2.2.1⟩⟩

variable (A H) in
/-- Expected total time of `resetSignedExec A H`, classification and restorations included, is
`O_{A,H}(L)` for every input. -/
theorem totalTime_resetSignedExec_linear :
    ∃ C : ℕ, ∀ p : (Fin k → ℤ) × (Fin l → ℤ),
      ∫⁻ ω, totalTime (resetSignedExec A H p) ω ∂fairBits ≤
        ((C * inputLen (Fin.append p.1 p.2) : ℕ) : ℝ≥0∞) := by
  obtain ⟨hspec, -⟩ := resetSigned_spec A H
  obtain ⟨Cd, hCd⟩ := hspec.decide_linear
  obtain ⟨Cs, hCs⟩ := hspec.sample_linear
  refine ⟨Cd + Cs, fun p => ?_⟩
  by_cases hfin : (resetSignedExec A H p).decision = .finite
  · have hc := resetSignedExec_classify (A := A) (H := H) p
    rw [hfin] at hc
    refine (lintegral_totalTime_le _ (hCs p hc.1 hc.2)).trans ?_
    rw [Nat.add_mul, Nat.cast_add]
    exact add_le_add_left (by exact_mod_cast hCd p) _
  · have h0 : ∀ ω, totalTime (resetSignedExec A H p) ω =
        ((resetSignedExec A H p).decideCost : ℝ≥0∞) :=
      fun ω => by simp [totalTime, (resetSignedExec_random_of_ne_finite hfin ω).2.1]
    simp_rw [h0]
    rw [lintegral_const, measure_univ, mul_one]
    exact_mod_cast (hCd p).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

/-! ## Boundary examples -/

section Examples

/-- No prepared box and no infinite branch: `empty`, no random bits, no sampling cost. -/
example (ω : ℕ → Bool) :
    (resetMergedExec (conv (m := 1) (l := 1)) false 0 []).decision = .empty ∧
      (resetMergedExec (conv (m := 1) (l := 1)) false 0 []).bitsRead ω = 0 ∧
      (resetMergedExec (conv (m := 1) (l := 1)) false 0 []).sampleCost ω = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- Some branch infinite: `infinite`, no random bits, no sampling cost. -/
example (cost : ℕ) (Xs : List (FairBox (1 + 1 + 1 + 1))) (ω : ℕ → Bool) :
    (resetMergedExec (conv (m := 1) (l := 1)) true cost Xs).decision = .infinite ∧
      (resetMergedExec (conv (m := 1) (l := 1)) true cost Xs).bitsRead ω = 0 ∧
      (resetMergedExec (conv (m := 1) (l := 1)) true cost Xs).sampleCost ω = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- `x ≤ 5` (one variable, no equation): the negative branch has a nontrivial cone, so the set is
`infinite`; no random bits and no sampling cost. -/
example (ω : ℕ → Bool) :
    (resetSignedExec (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] (0, ![5])).decision =
      .infinite ∧
    (resetSignedExec (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] (0, ![5])).bitsRead ω = 0 ∧
    (resetSignedExec (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] (0, ![5])).sampleCost ω = 0 := by
  have hne : (ineqSet (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] 0 ![5]).Nonempty :=
    ⟨![0], by simp [ineqSet]⟩
  have hinf := (Cone.ineqSet_infinite_iff hne).2 (by decide +kernel)
  have hd : (resetSignedExec (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] (0, ![5])).decision =
      .infinite := by
    rw [resetSignedExec_decision]
    exact (ClassifiesAs.eq_classOf (c := .infinite) hinf).symm
  have hd' : (resetSignedExec (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] (0, ![5])).decision ≠
      .finite := fun h' => by rw [hd] at h'; cases h'
  have h := resetSignedExec_random_of_ne_finite hd' ω
  exact ⟨hd, h.2.2, h.2.1⟩

/-- `-2 ≤ x ≤ 3`: both sign branches have a trivial cone (several sign patterns contribute
boxes); `finite`. -/
example : (resetSignedExec (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] (0, ![3, 2])).decision =
    .finite := by
  rw [resetSignedExec_decision]
  have hf : (ineqSet (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] 0 ![3, 2]).Finite := by
    rw [Signed.ineqSet_interval]
    exact (Set.finite_Icc (-2 : ℤ) 3).image _
  have hne : (ineqSet (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] 0 ![3, 2]).Nonempty := by
    rw [Signed.ineqSet_interval]; exact ⟨![0], 0, by norm_num, rfl⟩
  exact (ClassifiesAs.eq_classOf (c := .finite) ⟨hf, hne⟩).symm

example : ∀ σ, trivialBranch (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] σ = true := by
  decide +kernel

/-- `3 ≤ x ≤ 2`: `empty`, no random bits, no sampling cost. -/
example (ω : ℕ → Bool) :
    (resetSignedExec (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] (0, ![2, -3])).decision =
      .empty ∧
    (resetSignedExec (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] (0, ![2, -3])).bitsRead ω =
      0 ∧
    (resetSignedExec (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] (0, ![2, -3])).sampleCost ω =
      0 := by
  have hd : (resetSignedExec (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1]
      (0, ![2, -3])).decision = .empty := by
    rw [resetSignedExec_decision]
    exact (ClassifiesAs.eq_classOf (c := .empty) Signed.ineqSet_reversed).symm
  have hd' : (resetSignedExec (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1]
      (0, ![2, -3])).decision ≠ .finite := fun h' => by rw [hd] at h'; cases h'
  have h := resetSignedExec_random_of_ne_finite hd' ω
  exact ⟨hd, h.2.2, h.2.1⟩

end Examples

end LinearFiber.ResetSigned
