module

public import LinearFiber.FairReset

/-!
# Tape restoration for the fixed Presburger formula

`FairIntegration.fairQfExec` runs one early-rejecting fair-bit trial `Fair.Tape.machT` over the
concatenated prepared boxes `presFairBoxes n p q t` of all accepted truth-value pieces and all
trivial-cone sign branches. Its cost does not include bringing the prepared tape back after a
rejecting branch. This module replaces the trial by `FairReset.resetT`, which restores the tape
after every rejection, and proves the theorem on fixed Presburger formulas again on that
execution.

* `resetQfExec n p q`: the same decision `presInf`, the same deterministic time `presTime`, the
  same boxes `presFairBoxes` and the same output map `presOut` as `fairQfExec`, through
  `FairReset.resetMergedExec`. `resetPresExec n p φ = resetQfExec n p φ.qe`.
* `resetQfExec_eq`: decision, deterministic cost, output and bits read agree with `fairQfExec`
  on every stream; only the sampling cost differs.
* `mem_presFairBoxes`: every box belongs to an accepted piece `θ` and a trivial-cone sign branch
  `σ` of the piece, as a box of `Bounded.stdFairBoxes` of the branch matrix.
* `presFairBoxes_clean`, `presFairBoxes_restore_le`: the work tracks of every prepared tape are
  clear, and one restoration costs at most `presRestoreConst n p q · L(t)`. The constant is a sum
  over all truth vectors and all signs, so it needs no largest element and is the same whether the
  accepted pieces have boxes or not.
* `resetQf_spec`, `resetPres_spec`: `SamplerSpec` and `FairBitSpec` on the same execution, the
  expected sampling time counting every restoration. `totalTime_resetPresExec_linear`: expected
  total time `O_φ(L)`.

## Model and remaining assumptions

* Quantifier elimination `Formula.qe` runs on the fixed syntax of `φ` and is not charged, as in
  `Presburger.presExec`.
* As in `Presburger.qfExec`, the input is the family of laid-out tapes of the accepted pieces and
  sign branches. Each box of `presFairBoxes` reads the prepared tape `stdOut` of its branch matrix;
  the tapes of distinct pieces or signs are distinct tapes, all present at once. A rejecting branch
  leaves its own tape exactly as it found it (`presFairBoxes_rewind_reject`), and touches no other
  tape. Producing these tapes from an ordinary binary input is outside this module.
* The header and the padding are read as in `machT`, one step per bit, without a tape program; the
  restart loop is `Execution.ofTrial`.
-/

@[expose] public section

open Matrix Set MeasureTheory
open scoped ENNReal

namespace LinearFiber.ResetPres

open LinearFiber.Fair LinearFiber.Fair.Tape LinearFiber.FairIntegration LinearFiber.FairReset
open LinearFiber.Elimination LinearFiber.Presburger LinearFiber.Signed LinearFiber.Bounded

/-! ## Restoration on the branches of a signed system -/

section SignedBranches

variable {k l m : ℕ} {A : Matrix (Fin k) (Fin m) ℤ} {H : Matrix (Fin l) (Fin m) ℤ}

variable (A H) in
/-- Per-input-bit constant of one restoration on the boxes of `signedFairBoxes A H b h`: the sum
over all signs of the constants of `FairReset.stdFairBoxes_restore_le`, times the length factor of
`Signed.inputLen_signRhs_le`. -/
noncomputable def signedRestoreConst : ℕ :=
  (∑ σ : Fin m → Bool, restoreBranchConst (signMat A H σ)) * (1 + 3 * m)

/-- Every box of a signed system reads a prepared tape with clear work tracks. -/
theorem signedFairBoxes_clean {b : Fin k → ℤ} {h : Fin l → ℤ} {X : FairBox (m + m + m + l)}
    (hX : X ∈ signedFairBoxes A H b h) : FairBox.Clean X := by
  obtain ⟨σ, -, hX⟩ := mem_signedFairBoxes hX
  exact stdFairBoxes_clean _ hX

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

end SignedBranches

/-! ## The execution -/

section Exec

variable (n p : ℕ) (q : QF)

/-- **The fair-bit algorithm with restoration for a quantifier-free formula.** As
`FairIntegration.fairQfExec`, with the trial `FairReset.resetT`, which restores the prepared tape
after every rejecting branch. -/
noncomputable def resetQfExec (t : Fin p → ℤ) : Execution (Fin n → ℤ) :=
  resetMergedExec (presOut n p q) (presInf n p q t) (presTime n p q t) (presFairBoxes n p q t)

/-- **The fair-bit algorithm with restoration for a fixed Presburger formula**: eliminate the
quantifiers (fixed syntax), then run `resetQfExec`. -/
noncomputable def resetPresExec (n p : ℕ) (φ : Formula) : (Fin p → ℤ) → Execution (Fin n → ℤ) :=
  resetQfExec n p φ.qe

/-- Per-input-bit constant of one restoration on the boxes of `presFairBoxes n p q t`: a sum over
all truth vectors, accepted or not. -/
noncomputable def presRestoreConst : ℕ :=
  (∑ θ : Truth q, signedRestoreConst (wA n p q) (wH n p q θ.1)) * wConst q

variable {n p q}

/-- Same decision, deterministic cost, output and bits read as `fairQfExec`. -/
theorem resetQfExec_eq (t : Fin p → ℤ) :
    (resetQfExec n p q t).decision = (fairQfExec n p q t).decision ∧
      (resetQfExec n p q t).decideCost = (fairQfExec n p q t).decideCost ∧
      (resetQfExec n p q t).sample = (fairQfExec n p q t).sample ∧
      (resetQfExec n p q t).bitsRead = (fairQfExec n p q t).bitsRead :=
  resetMergedExec_eq _ _ _ _

theorem resetQfExec_decideCost (t : Fin p → ℤ) :
    (resetQfExec n p q t).decideCost = presTime n p q t := by
  rw [(resetQfExec_eq t).2.1]
  exact fairMergedExec_decideCost _ _ _ _

/-- The deterministic phase is the sum, over the accepted pieces and their signs, of the run times
of the branch programs of `Signed.branch_runs` (`Presburger.presTime_eq`). -/
theorem resetQfExec_decideCost_eq (t : Fin p → ℤ) :
    (resetQfExec n p q t).decideCost = ∑ θ : Truth q, if accept q θ = true then
      ∑ σ, (pieceIngr n p q θ).branchTime (wb q t) (wh q θ) σ else 0 := by
  rw [resetQfExec_decideCost, presTime_eq]

theorem resetQfExec_classify (t : Fin p → ℤ) :
    ClassifiesAs (qfSet n q t) (resetQfExec n p q t).decision := by
  rw [(resetQfExec_eq t).1]
  exact fairQfExec_classify t

theorem resetQfExec_decision (t : Fin p → ℤ) :
    (resetQfExec n p q t).decision = classOf (qfSet n q t) :=
  (resetQfExec_classify t).eq_classOf

theorem resetQfExec_random_of_ne_finite {t : Fin p → ℤ}
    (hd : (resetQfExec n p q t).decision ≠ .finite) (ω : ℕ → Bool) :
    (resetQfExec n p q t).sample ω = none ∧ (resetQfExec n p q t).sampleCost ω = 0 ∧
      (resetQfExec n p q t).bitsRead ω = 0 :=
  resetMergedExec_random_of_ne_finite _ _ _ _ hd ω

end Exec

/-! ## The boxes of the accepted pieces -/

section Boxes

variable {n p : ℕ} {q : QF}

/-- **Membership decomposition.** Every box of `presFairBoxes n p q t` is a box of
`Bounded.stdFairBoxes` for one accepted piece `θ` and one trivial-cone sign branch `σ` of it, read
from the prepared tape of that branch. -/
theorem mem_presFairBoxes {t : Fin p → ℤ} {X : FairBox (nz n p q)}
    (hX : X ∈ presFairBoxes n p q t) :
    ∃ θ : Truth q, accept q θ = true ∧ ∃ σ : Fin (nv n p q) → Bool,
      trivialBranch (wA n p q) (wH n p q θ.1) σ = true ∧
      X ∈ stdFairBoxes (signMat (wA n p q) (wH n p q θ.1) σ)
        (signRhs (wb q t) (wh q θ) σ) := by
  obtain ⟨θ, hθ, hX⟩ := List.mem_flatMap.1 hX
  obtain ⟨σ, hσ, hX⟩ := mem_signedFairBoxes hX
  exact ⟨θ, mem_acceptList.1 hθ, σ, hσ, hX⟩

/-- Every prepared tape has clear work tracks. -/
theorem presFairBoxes_clean {t : Fin p → ℤ} {X : FairBox (nz n p q)}
    (hX : X ∈ presFairBoxes n p q t) : FairBox.Clean X := by
  obtain ⟨θ, -, hX⟩ := List.mem_flatMap.1 hX
  exact signedFairBoxes_clean hX

/-- **Restoration time.** One restoration on any box of any accepted piece costs at most
`presRestoreConst n p q · L(t)`: the piece input `(wb q t, wh q θ)` is `t` followed by fixed
constants (`Presburger.inputLen_wInput_le`). -/
theorem presFairBoxes_restore_le (t : Fin p → ℤ) {X : FairBox (nz n p q)}
    (hX : X ∈ presFairBoxes n p q t) :
    restoreConst (w := X.w) (extCells X.F) * X.cs.length + 4 ≤
      presRestoreConst n p q * inputLen t := by
  obtain ⟨θ, -, hX⟩ := List.mem_flatMap.1 hX
  calc restoreConst (w := X.w) (extCells X.F) * X.cs.length + 4
      ≤ signedRestoreConst (wA n p q) (wH n p q θ.1) *
          inputLen (Fin.append (wb q t) (wh q θ)) :=
        signedFairBoxes_restore_le (wb q t) (wh q θ) hX
    _ ≤ (∑ θ' : Truth q, signedRestoreConst (wA n p q) (wH n p q θ'.1)) *
          (wConst q * inputLen t) :=
        Nat.mul_le_mul
          (Ingredients.le_sum_univ
            (fun θ' : Truth q => signedRestoreConst (wA n p q) (wH n p q θ'.1)) θ)
          (inputLen_wInput_le q t θ)
    _ = presRestoreConst n p q * inputLen t := by unfold presRestoreConst; ring

/-- Branch time plus restoration time, per box, is at most
`(presBranchConst + presRestoreConst) · L(t)`: the bound passed as `A_step`. -/
theorem presFairBoxes_step_le (t : Fin p → ℤ) {X : FairBox (nz n p q)}
    (hX : X ∈ presFairBoxes n p q t) (κ : Normalize.Key X.affine) :
    X.K κ * (X.cs.length + extCells X.F) +
        (restoreConst (w := X.w) (extCells X.F) * X.cs.length + 4) ≤
      (presBranchConst n p q + presRestoreConst n p q) * inputLen t := by
  have h1 := presFairBoxes_branch_le t hX κ
  have h2 := presFairBoxes_restore_le t hX
  rw [Nat.add_mul]
  omega

/-- **A rejecting branch leaves its prepared tape.** Whatever the piece and the sign, after a
rejection the branch with restoration gives back exactly the tape it read. -/
theorem presFairBoxes_rewind_reject {t : Fin p → ℤ} {X : FairBox (nz n p q)}
    (hX : X ∈ presFairBoxes n p q t) (κ : Normalize.Key X.affine) (v : ℕ → Bool)
    (h : (X.prog κ).bit X.cs v = false) : (FairBox.rewind X κ).out X.cs v = X.cs :=
  FairBox.rewind_out_of_reject X κ v (presFairBoxes_clean hX) h

/-- The run of a rejecting branch, as a `Cost.Runs` from the prepared tape back to it, with no
extra random bit. -/
theorem presFairBoxes_rewind_runs_reject {t : Fin p → ℤ} {X : FairBox (nz n p q)}
    (hX : X ∈ presFairBoxes n p q t) (κ : Normalize.Key X.affine) (v : ℕ → Bool)
    (h : (X.prog κ).bit X.cs v = false) (E : List Bool) (b : Bool) :
    Cost.Runs (FairBox.rewind X κ).prog ⟨Arithmetic.rest X.cs E, [], b⟩ v
      ⟨Arithmetic.rest X.cs E, [], false⟩
      ((X.prog κ).used X.cs v) ((FairBox.rewind X κ).time X.cs v) :=
  FairBox.rewind_runs_reject X κ v (presFairBoxes_clean hX) h E b

/-- **Two rejections in a row within one piece and one sign.** Both boxes read the same prepared
tape; the two runs compose into one `Cost.Runs` from that tape back to it. Boxes of distinct pieces
or signs read distinct tapes, each left as found by `presFairBoxes_rewind_runs_reject`. The box
dimension is written out (it is `nz n p q`): unifying the abbreviation with the column count of
`signMat` is slow. -/
theorem presFairBoxes_two_rejects {t : Fin p → ℤ} {θ : Truth q} {σ : Fin (nv n p q) → Bool}
    {X Y : FairBox (nv n p q + nv n p q + nv n p q + (nle q + (ndvd q + ndvd q)))}
    (hX : X ∈ stdFairBoxes (signMat (wA n p q) (wH n p q θ.1) σ) (signRhs (wb q t) (wh q θ) σ))
    (hY : Y ∈ stdFairBoxes (signMat (wA n p q) (wH n p q θ.1) σ) (signRhs (wb q t) (wh q θ) σ))
    (κ : Normalize.Key X.affine) (μ : Normalize.Key Y.affine)
    (v : ℕ → Bool) (hx : (X.prog κ).bit X.cs v = false)
    (hy : (Y.prog μ).bit Y.cs (shiftBits ((X.prog κ).used X.cs v) v) = false)
    (E : List Bool) (bit : Bool) :
    Cost.Runs (.seq (FairBox.rewind X κ).prog (FairBox.rewind Y μ).prog)
      ⟨Arithmetic.rest (stdOut (signMat (wA n p q) (wH n p q θ.1) σ)
        (signRhs (wb q t) (wh q θ) σ)) E, [], bit⟩ v
      ⟨Arithmetic.rest (stdOut (signMat (wA n p q) (wH n p q θ.1) σ)
        (signRhs (wb q t) (wh q θ) σ)) E, [], false⟩
      ((X.prog κ).used X.cs v + (Y.prog μ).used Y.cs (shiftBits ((X.prog κ).used X.cs v) v))
      ((FairBox.rewind X κ).time X.cs v +
        (FairBox.rewind Y μ).time Y.cs (shiftBits ((X.prog κ).used X.cs v) v)) :=
  stdFairBoxes_two_rejects _ hX hY κ μ v hx hy E bit

end Boxes

/-! ## The theorem with restoration charged -/

section Spec

variable {n p : ℕ} {q : QF}

/-- **Theorem (fixed quantifier-free formula, fair bits, restoration charged).** On the same
execution `resetQfExec n p q`: deterministic classification in `O_q(L)`; on every finite nonempty
`qfSet n q t` an exactly uniform output, almost sure stopping, expected bit time `O_q(L)` counting
the restoration of the prepared tape after every rejecting branch, and
`log₂ |qfSet n q t| + O_q(1)` expected fair bits. -/
theorem resetQf_spec :
    SamplerSpec (qfSet n q) inputLen (resetQfExec n p q) ∧
      FairBitSpec (qfSet n q) (resetQfExec n p q) := by
  set N := nz n p q
  set s := presListLen n p q
  set K := presMaxDen n p q
  set d₀ := N
  set M := presMaxCoef n p q
  set C₀ := (presDensity n p q)⁻¹
  set C_row : ℝ := (d₀ + N) * (2 * d₀ + M)
  set B := presBranchConst n p q + presRestoreConst n p q
  obtain ⟨c, hc_pow⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ (d₀ + 1) * (s * K : ℕ) * C₀)
    (by norm_num : (1 : ℝ) < 2)
  have hkey : ∀ t : Fin p → ℤ, (qfSet n q t).Finite → (qfSet n q t).Nonempty →
      UniformOutput fairBits (resetQfExec n p q t).sample (qfSet n q t) ∧
      fairBits {ω | (resetQfExec n p q t).sample ω = none} = 0 ∧
      ∫⁻ ω, (resetQfExec n p q t).bitsRead ω ∂fairBits ≤
        ENNReal.ofReal (Real.logb 2 (qfSet n q t).ncard +
          (c + 1 + ((s * K : ℕ) + 2 + 2 * d₀ * C_row) * 2 ^ c)) ∧
      ∫⁻ ω, (resetQfExec n p q t).sampleCost ω ∂fairBits ≤
        (((s * K + d₀ * presTapeConst n p q + 2 + B) *
          (Nat.ceil (2 * C_row) + 2) * 2 ^ c * inputLen t : ℕ) : ℝ≥0∞) := by
    intro t hf hne
    have hinf := presInf_false hf
    unfold resetQfExec
    rw [hinf, ← image_presOut]
    obtain ⟨r₁, r₂, r₃, r₄⟩ := resetMergedExec_refinement (f := presOut n p q)
      (cost := presTime n p q t) (injOn_presOut t)
      (presFairBoxes_represents hinf).1 (presU_nonempty hne)
      (presFairBoxes_sizeBound hinf) (presFairBoxes_length_le t)
      (fun X hX => presFairBoxes_den_le hX) (fun X hX => presFairBoxes_dim_le hX)
      (fun X hX => presFairBoxes_coefBound_le hX) hc_pow.le
      (fun X hX => presFairBoxes_cs_length_le t hX)
      (fun X hX κ => presFairBoxes_step_le t hX κ)
    refine ⟨r₁, r₂, r₃, r₄.trans ?_⟩
    have hL := one_le_inputLen t
    have hlin : s * K + d₀ * (presTapeConst n p q * inputLen t) + 2 + B * inputLen t ≤
        (s * K + d₀ * presTapeConst n p q + 2 + B) * inputLen t := by
      have h1 : s * K ≤ s * K * inputLen t := Nat.le_mul_of_pos_right _ hL
      have h2 : 2 ≤ 2 * inputLen t := Nat.le_mul_of_pos_right _ hL
      nlinarith
    have hmul : (s * K + d₀ * (presTapeConst n p q * inputLen t) + 2 + B * inputLen t) *
        (Nat.ceil (2 * C_row) + 2) * 2 ^ c ≤
        (s * K + d₀ * presTapeConst n p q + 2 + B) * (Nat.ceil (2 * C_row) + 2) * 2 ^ c *
          inputLen t := by
      calc (s * K + d₀ * (presTapeConst n p q * inputLen t) + 2 + B * inputLen t) *
              (Nat.ceil (2 * C_row) + 2) * 2 ^ c
          ≤ ((s * K + d₀ * presTapeConst n p q + 2 + B) * inputLen t) *
              (Nat.ceil (2 * C_row) + 2) * 2 ^ c :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlin)
        _ = (s * K + d₀ * presTapeConst n p q + 2 + B) * (Nat.ceil (2 * C_row) + 2) * 2 ^ c *
              inputLen t := by ring
    exact Nat.cast_le.2 hmul
  refine ⟨⟨resetQfExec_classify,
    ⟨presDecideConst n p q, fun t => by
      rw [resetQfExec_decideCost]
      exact presTime_le t⟩,
    fun t hf hne => (hkey t hf hne).1,
    fun t hf hne => (hkey t hf hne).2.1,
    ⟨(s * K + d₀ * presTapeConst n p q + 2 + B) * (Nat.ceil (2 * C_row) + 2) * 2 ^ c,
      fun t hf hne => (hkey t hf hne).2.2.2⟩⟩,
    ⟨c + 1 + ((s * K : ℕ) + 2 + 2 * d₀ * C_row) * 2 ^ c,
      fun t hf hne => (hkey t hf hne).2.2.1⟩⟩

/-- Expected total time of `resetQfExec n p q`, classification and restorations included, is
`O_q(L)`. -/
theorem totalTime_resetQfExec_linear :
    ∃ C : ℕ, ∀ t : Fin p → ℤ,
      ∫⁻ ω, totalTime (resetQfExec n p q t) ω ∂fairBits ≤ ((C * inputLen t : ℕ) : ℝ≥0∞) := by
  obtain ⟨hspec, -⟩ := resetQf_spec (n := n) (p := p) (q := q)
  obtain ⟨Cd, hCd⟩ := hspec.decide_linear
  obtain ⟨Cs, hCs⟩ := hspec.sample_linear
  refine ⟨Cd + Cs, fun t => ?_⟩
  by_cases hfin : (resetQfExec n p q t).decision = .finite
  · have hc := resetQfExec_classify (n := n) (q := q) t
    rw [hfin] at hc
    refine (lintegral_totalTime_le _ (hCs t hc.1 hc.2)).trans ?_
    rw [Nat.add_mul, Nat.cast_add]
    exact add_le_add_left (by exact_mod_cast hCd t) _
  · have h0 : ∀ ω, totalTime (resetQfExec n p q t) ω =
        ((resetQfExec n p q t).decideCost : ℝ≥0∞) :=
      fun ω => by simp [totalTime, (resetQfExec_random_of_ne_finite hfin ω).2.1]
    simp_rw [h0]
    rw [lintegral_const, measure_univ, mul_one]
    exact_mod_cast (hCd t).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

/-- **Theorem (fixed Presburger formula, fair bits, restoration charged)** (`results:pres` +
`results:fair`). On the same execution `resetPresExec n p φ`: quantifier elimination on the fixed
syntax, deterministic classification in `O_φ(L)` (the branch programs of every accepted piece,
`resetQfExec_decideCost_eq`); on every finite nonempty `solSet n φ t` an exactly uniform output,
almost sure stopping, expected bit time `O_φ(L)` with every restoration charged, and
`log₂ |solSet n φ t| + O_φ(1)` expected fair bits. -/
theorem resetPres_spec (φ : Formula) :
    SamplerSpec (solSet n φ) inputLen (resetPresExec n p φ) ∧
      FairBitSpec (solSet n φ) (resetPresExec n p φ) := by
  have h : solSet n φ = qfSet (p := p) n φ.qe := funext fun t => solSet_eq_qfSet φ t
  rw [h]
  exact resetQf_spec

/-- Same decision, deterministic cost, output and bits read as `fairPresExec`. -/
theorem resetPresExec_eq (φ : Formula) (t : Fin p → ℤ) :
    (resetPresExec n p φ t).decision = (fairPresExec n p φ t).decision ∧
      (resetPresExec n p φ t).decideCost = (fairPresExec n p φ t).decideCost ∧
      (resetPresExec n p φ t).sample = (fairPresExec n p φ t).sample ∧
      (resetPresExec n p φ t).bitsRead = (fairPresExec n p φ t).bitsRead :=
  resetQfExec_eq (q := φ.qe) t

theorem resetPresExec_decision (φ : Formula) (t : Fin p → ℤ) :
    (resetPresExec n p φ t).decision = classOf (solSet n φ t) :=
  ((resetPres_spec (n := n) (p := p) φ).1.classify t).eq_classOf

theorem resetPresExec_random_of_ne_finite (φ : Formula) {t : Fin p → ℤ}
    (hd : (resetPresExec n p φ t).decision ≠ .finite) (ω : ℕ → Bool) :
    (resetPresExec n p φ t).sample ω = none ∧ (resetPresExec n p φ t).sampleCost ω = 0 ∧
      (resetPresExec n p φ t).bitsRead ω = 0 :=
  resetQfExec_random_of_ne_finite hd ω

/-- Expected total time of `resetPresExec n p φ`, classification and restorations included, is
`O_φ(L)`. -/
theorem totalTime_resetPresExec_linear (φ : Formula) :
    ∃ C : ℕ, ∀ t : Fin p → ℤ,
      ∫⁻ ω, totalTime (resetPresExec n p φ t) ω ∂fairBits ≤ ((C * inputLen t : ℕ) : ℝ≥0∞) :=
  totalTime_resetQfExec_linear (q := φ.qe)

end Spec

/-! ## Boundary examples -/

section Examples

/-- `0 ≤ x ≤ t` at `t = -1` after eliminating the witness `y` of `0 ≤ y ≤ x`: `empty`, no random
bits, no sampling cost. -/
example (ω : ℕ → Bool) :
    (resetPresExec 1 1 witnessInput ![-1]).decision = .empty ∧
      (resetPresExec 1 1 witnessInput ![-1]).bitsRead ω = 0 ∧
      (resetPresExec 1 1 witnessInput ![-1]).sampleCost ω = 0 := by
  have hd : (resetPresExec 1 1 witnessInput ![-1]).decision = .empty := by
    rw [resetPresExec_decision]
    exact (ClassifiesAs.eq_classOf (c := .empty) solSet_witness_neg).symm
  have h := resetPresExec_random_of_ne_finite witnessInput (by rw [hd]; decide) ω
  exact ⟨hd, h.2.2, h.2.1⟩

/-- `0 ≤ x` alone: `infinite` for every `t`, no random bits, no sampling cost. -/
example (t : Fin 1 → ℤ) (ω : ℕ → Bool) :
    (resetPresExec 1 1 posAtom t).decision = .infinite ∧
      (resetPresExec 1 1 posAtom t).bitsRead ω = 0 ∧
      (resetPresExec 1 1 posAtom t).sampleCost ω = 0 := by
  have hd : (resetPresExec 1 1 posAtom t).decision = .infinite := by
    rw [(resetPresExec_eq posAtom t).1]
    rw [fairPresExec_decision]
    refine (ClassifiesAs.eq_classOf (c := .infinite) ?_).symm
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ![(k : ℤ)]) ?_ fun k => ?_
    · intro a b h
      simpa using congrFun h 0
    · show -1 * envOf ![(k : ℤ)] t 0 ≤ 0
      have : envOf ![(k : ℤ)] t 0 = k := rfl
      rw [this]
      omega
  have h := resetPresExec_random_of_ne_finite posAtom (by rw [hd]; decide) ω
  exact ⟨hd, h.2.2, h.2.1⟩

/-- Disjunction `a ∨ b` written with the connectives of `QF`. -/
def qfOr (a b : QF) : QF := .neg (.conj (.neg a) (.neg b))

/-- `0 ≤ x ≤ t ∧ (x ≤ 0 ∨ 1 ≤ x)`: four inequality atoms, several accepted pieces. -/
def splitInput : QF :=
  .conj (.conj (.le (.mul (-1) (.var 0))) (.le (.add (.var 0) (.mul (-1) (.var 1)))))
    (qfOr (.le (.var 0)) (.le (.add (.const 1) (.mul (-1) (.var 0)))))

/-- Three truth vectors are accepted: `(x ≤ 0, 1 ≤ x)` is (true, false), (false, true) or
(true, true). The last one has no point, so it adds no point to the union; the constants are sums
over all truth vectors, so an accepted piece without points needs no special case. -/
theorem length_acceptList_splitInput : (acceptList splitInput).length = 3 := by
  rw [acceptList, Finset.length_toList]
  decide

example : accept splitInput (![true, true, true, false], ![]) = true := by decide
example : accept splitInput (![true, true, false, true], ![]) = true := by decide
example : accept splitInput (![true, true, true, true], ![]) = true := by decide
example : accept splitInput (![true, true, false, false], ![]) = false := by decide
example : accept splitInput (![true, false, true, false], ![]) = false := by decide

theorem qfSet_splitInput (t : ℤ) :
    qfSet 1 splitInput ![t] = {x | 0 ≤ x 0 ∧ x 0 ≤ t} := by
  ext x
  have e0 : envOf x ![t] 0 = x 0 := rfl
  have e1 : envOf x ![t] 1 = t := rfl
  simp only [qfSet, splitInput, qfOr, QF.Holds, Term.eval, Set.mem_ofPred_eq, e0, e1]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    intro ⟨h3, h4⟩
    omega

/-- At `t = 2` the points `0, 1, 2` lie in two distinct accepted pieces; the execution with
restoration answers `finite`. -/
example : (resetQfExec 1 1 splitInput ![2]).decision = .finite := by
  rw [resetQfExec_decision]
  refine (ClassifiesAs.eq_classOf (c := .finite) ⟨?_, ⟨![0], ?_⟩⟩).symm
  · rw [qfSet_splitInput]
    refine ((Set.finite_Icc (0 : ℤ) 2).image fun a => ![a]).subset fun x hx => ⟨x 0, hx, ?_⟩
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  · rw [qfSet_splitInput]
    decide

/-- `x ≤ 0 ∧ ¬ x ≤ 0`. The two occurrences are distinct atoms, so exactly one truth vector,
(true, false), is accepted, and it has no point: an accepted piece without boxes. The execution
answers `empty` for every `t`, with no random bit and no sampling cost. -/
def contraInput : QF := .conj (.le (.var 0)) (.neg (.le (.var 0)))

theorem length_acceptList_contraInput : (acceptList contraInput).length = 1 := by
  rw [acceptList, Finset.length_toList]
  decide

theorem qfSet_contraInput (t : Fin 1 → ℤ) : qfSet 1 contraInput t = ∅ := by
  ext x
  simp [qfSet, contraInput, QF.Holds]

example (t : Fin 1 → ℤ) (ω : ℕ → Bool) :
    (resetQfExec 1 1 contraInput t).decision = .empty ∧
      (resetQfExec 1 1 contraInput t).bitsRead ω = 0 ∧
      (resetQfExec 1 1 contraInput t).sampleCost ω = 0 := by
  have hd : (resetQfExec 1 1 contraInput t).decision = .empty := by
    rw [resetQfExec_decision]
    exact (ClassifiesAs.eq_classOf (c := .empty) (qfSet_contraInput t)).symm
  have h := resetQfExec_random_of_ne_finite (by rw [hd]; decide) ω
  exact ⟨hd, h.2.2, h.2.1⟩

end Examples

end LinearFiber.ResetPres
