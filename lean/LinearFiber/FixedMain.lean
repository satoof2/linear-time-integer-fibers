module

public import LinearFiber.Main
public import LinearFiber.TrialTape

/-!
# Fixed-header main theorem on a fixed integer matrix

Connects the fixed-header all-slots bounded standard form (`Bounded.fixedStandardExec`,
`Bounded.bounded_fixed_standard_form`, `TrialTape.fixed_slot_runs`) with the main theorem for an
arbitrary fixed integer matrix `A`, while preserving `Main.mainExec` untouched:

* **Trivial cone** (`Cone.fiberTrivial A = true`): runs `Bounded.fixedStandardExec A b`. Its
  deterministic phase is `Bounded.stdProg A` on `Bounded.prepInput A b`, leaving `Bounded.stdOut A b`
  and the emptiness register bit. When nonempty, sampling restarts
  `TrialCost.Family.sampler (Bounded.stdSlots A b)`, whose slot count `Partition.maxBoxCount A`,
  branch code list `Bounded.stdSlotCodes A`, and header bit-length
  `Padding.fieldLen (Partition.maxBoxCount A)` depend only on `A` (never on `b`). Every slot
  `idx` runs its fixed programs `(Bounded.slotPrep A idx).prog` and
  `(Bounded.slotTrial A idx).prog` directly on `Bounded.stdOut A b` (`TrialTape.fixed_slot_runs`);
  inactive slots and out-of-range header codes reject (`none`), while preserving exact uniformity,
  the positive success-probability lower bound `Uniform.minSuccProb A`, and expected linear time.
* **Nontrivial cone** (`Cone.fiberTrivial A = false`): reuses `Main.coneExec A b` without
  duplication. Its deterministic phase is `Main.auxProg A` on `Main.mainInput A b`, answering
  `.infinite` or `.empty` with zero random bits.

## Scope and model conventions

* **Input encoding**: follows the pre-arranged track layout of the library (`Bounded.prepInput A b`
  on a trivial cone; `Main.mainInput A b` with the length marker `2^L` and `padConst A * L` cells
  on a nontrivial cone). A linear-time conversion from standard binary input is not proved here.
* **Cost model**: as in `Bounded` and `Main`, the deterministic phases (`Bounded.stdProg A`,
  `Main.auxProg A`) and per-slot programs (`Bounded.slotPrep A idx`, `Bounded.slotTrial A idx`)
  are witnessed by `Cost.Runs`, while the per-trial unary padding, header dispatch, and restart
  accounting use `TrialCost.Family.sampler`. Physical tape copying/rewinding of `Bounded.stdOut A b`
  across restarts and improved randomness efficiency are outside this module's scope.
* **Distinct executions**: `fixedMainExec A` is distinct from `Main.mainExec A` (which uses the
  active-branch position header `Bounded.standardFamily A`). All theorems here refer to the single
  execution `fixedMainExec A`.
-/

@[expose] public section

open Matrix Set MeasureTheory
open scoped ENNReal

namespace LinearFiber.FixedMain

open LinearFiber.TrialCost LinearFiber.TrialCost.Family

variable {k m : ℕ}

/-! ## The fixed-header main execution -/

variable (A : Matrix (Fin k) (Fin m) ℤ)

/-- **The fixed-header algorithm for the fixed matrix `A`.** The branch depends only on `A`: on a
trivial cone it runs the fixed-header all-slots procedure `Bounded.fixedStandardExec A` (input
`Bounded.prepInput A b`), and on a nontrivial cone it runs `Main.coneExec A` (input
`Main.mainInput A b`). -/
noncomputable def fixedMainExec (b : Fin k → ℤ) : Execution (Fin m → ℕ) :=
  if Cone.fiberTrivial A then Bounded.fixedStandardExec A b else Main.coneExec A b

theorem fixedMainExec_of_trivial {A : Matrix (Fin k) (Fin m) ℤ}
    (hc : Cone.fiberTrivial A = true) (b : Fin k → ℤ) :
    fixedMainExec A b = Bounded.fixedStandardExec A b := by
  simp [fixedMainExec, hc]

theorem fixedMainExec_of_nontrivial {A : Matrix (Fin k) (Fin m) ℤ}
    (hc : Cone.fiberTrivial A = false) (b : Fin k → ℤ) :
    fixedMainExec A b = Main.coneExec A b := by
  simp [fixedMainExec, hc]

/-! ## Classification and deterministic phase -/

/-- Correct three-way deterministic classification of every fiber `fiber A b`. -/
theorem fixedMainExec_classify (b : Fin k → ℤ) :
    ClassifiesAs (fiber A b) (fixedMainExec A b).decision := by
  cases hc : Cone.fiberTrivial A
  · rw [fixedMainExec_of_nontrivial hc]
    exact Main.coneExec_classify hc b
  · rw [fixedMainExec_of_trivial hc]
    exact Bounded.fixedStandardExec_classify A (Cone.isBounded_relax hc)

/-- The deterministic phase of `fixedMainExec A` is the run of one fixed bit program, determined
by `A` alone, whose register bit encodes the decision. -/
theorem fixedMainExec_runs (b : Fin k → ℤ) (ω : Cost.Stream) :
    (Cone.fiberTrivial A = true →
      Cost.Runs (Bounded.stdProg A) (Bounded.prepInput A b) ω
        ⟨Arithmetic.rest (Bounded.stdOut A b) [], [],
          decide ((fixedMainExec A b).decision ≠ .empty)⟩
        0 (fixedMainExec A b).decideCost) ∧
    (Cone.fiberTrivial A = false →
      Cost.Runs (Main.auxProg A) (Main.mainInput A b) ω
        ⟨Arithmetic.rest ((Main.auxStage A).out (Main.inputTape A b)) [], [],
          decide ((fixedMainExec A b).decision = .infinite)⟩
        0 (fixedMainExec A b).decideCost) := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨_, _, _, h⟩ := Bounded.bounded_fixed_standard_form A
    rw [fixedMainExec_of_trivial hc]
    exact (h b (Cone.isBounded_relax hc)).1 ω
  · rw [fixedMainExec_of_nontrivial hc, Main.decide_coneExec_decision]
    exact Main.auxProg_runs A b ω

/-- The deterministic decision phase of `fixedMainExec A` runs in linear bit time `O_A(L)`. -/
theorem fixedMainExec_decideCost_le :
    ∃ C : ℕ, ∀ b : Fin k → ℤ, (fixedMainExec A b).decideCost ≤ C * inputLen b := by
  cases hc : Cone.fiberTrivial A
  · obtain ⟨C, hC⟩ := Main.auxTime_le A
    exact ⟨C, fun b => by rw [fixedMainExec_of_nontrivial hc]; exact hC b⟩
  · exact ⟨Bounded.stdConst A, fun b => by
      rw [fixedMainExec_of_trivial hc, Bounded.fixedStandardExec_decideCost]
      exact Bounded.stdTime_le_stdConst A b⟩

/-! ## Fixed header, fixed control, per-slot runs, and empty-slot rejection -/

/-- On a trivial cone, the slot count, branch code list, and header bit-length of the sampling
stage are completely independent of the right-hand side `b`, and every slot reads `stdOut A b`. -/
theorem fixedMainExec_header_and_control (b : Fin k → ℤ) :
    (Bounded.stdSlots A b).length = Partition.maxBoxCount A ∧
    (Bounded.stdSlots A b).map Ready.code = Bounded.stdSlotCodes A ∧
    header (Bounded.stdSlots A b) = Padding.fieldLen (Partition.maxBoxCount A) ∧
    ∀ r ∈ Bounded.stdSlots A b, r.code.w = Bounded.WW A ∧ HEq r.cs (Bounded.stdOut A b) :=
  ⟨Bounded.stdSlots_length A b, Bounded.stdSlots_map_code A b, Bounded.stdSlots_header A b,
    fun _ hr => Bounded.stdSlots_cs A hr⟩

/-- Every slot (active or inactive) runs its fixed mask-preparation and trial programs directly
on `Bounded.stdOut A b`, with inactive slots reading zero bits and rejecting. -/
theorem fixedMainExec_slot_runs (b : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount A))
    (reg : Bool) (ω : Cost.Stream) :
    let r := Bounded.slotReadyFull A b idx
    r.code = Bounded.slotCode A idx ∧
    Cost.Runs (Bounded.slotPrep A idx).prog ⟨Arithmetic.rest (Bounded.stdOut A b) [], [], reg⟩ ω
      ⟨Arithmetic.rest ((Bounded.slotPrep A idx).out (Bounded.stdOut A b)) [], [],
        (Bounded.slotPrep A idx).bit (Bounded.stdOut A b)⟩
      0 ((Bounded.slotPrep A idx).time (Bounded.stdOut A b)) ∧
    Cost.Runs (Bounded.slotTrial A idx).prog ⟨Arithmetic.rest (Bounded.stdOut A b) [], [], reg⟩ ω
      ⟨Arithmetic.rest ((Bounded.slotTrial A idx).out (Bounded.stdOut A b) ω) [], [],
        (Bounded.slotTrial A idx).bit (Bounded.stdOut A b) ω⟩
      (r.sample.used ω) ((Bounded.slotTrial A idx).time (Bounded.stdOut A b) ω) ∧
    (Bounded.slotReady A b idx = none → r.sample.result ω = none ∧ r.sample.used ω = 0) :=
  TrialTape.fixed_slot_runs A b idx reg ω

/-- When the fixed header selects an inactive slot (`slotReady A b idx = none`), the fixed-header
sampler rejects (`result ω = none`). -/
theorem fixedMainExec_empty_slot_rejects (b : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount A))
    (hnone : Bounded.slotReady A b idx = none) (ω : Cost.Stream)
    (hpick : Padding.ofBits (takeBits ω (Padding.fieldLen (Partition.maxBoxCount A))) = idx.val) :
    (sampler (Bounded.stdSlots A b)).result ω = none := by
  have hp : pick (Bounded.stdSlots A b) ω = some (Bounded.slotReadyFull A b idx) := by
    unfold pick
    rw [Bounded.stdSlots_header, hpick]
    simp [Bounded.stdSlots]
  change body (longest (Bounded.stdSlots A b)) (pick (Bounded.stdSlots A b) ω)
    (shiftBits (header (Bounded.stdSlots A b)) ω) = none
  rw [hp]
  dsimp only [body]
  split_ifs
  · exact ((TrialTape.fixed_slot_runs A b idx false _).2.2.2 hnone).1
  · rfl

/-- When the fixed header decodes to an out-of-range index (`≥ Partition.maxBoxCount A`), the
fixed-header sampler rejects (`result ω = none`). -/
theorem fixedMainExec_out_of_range_rejects (b : Fin k → ℤ) (ω : Cost.Stream)
    (hge : Partition.maxBoxCount A ≤
      Padding.ofBits (takeBits ω (Padding.fieldLen (Partition.maxBoxCount A)))) :
    (sampler (Bounded.stdSlots A b)).result ω = none := by
  have hp : pick (Bounded.stdSlots A b) ω = none := by
    unfold pick
    rw [Bounded.stdSlots_header]
    exact List.getElem?_eq_none (by rw [Bounded.stdSlots_length]; exact hge)
  change body (longest (Bounded.stdSlots A b)) (pick (Bounded.stdSlots A b) ω)
    (shiftBits (header (Bounded.stdSlots A b)) ω) = none
  rw [hp]
  rfl

/-- On a trivial cone with nonempty fiber, the fixed-header all-slots trial retains the uniform
positive success-probability lower bound `Uniform.minSuccProb A` despite empty slots and
out-of-range header codes. -/
theorem fixedMainExec_succProb_ge {A : Matrix (Fin k) (Fin m) ℤ}
    (hc : Cone.fiberTrivial A = true) {b : Fin k → ℤ} (hne : (fiber A b).Nonempty) :
    ENNReal.ofReal (Uniform.minSuccProb A) ≤ (sampler (Bounded.stdSlots A b)).succProb := by
  have hb := Cone.isBounded_relax hc (b := b)
  have h1 := Uniform.succProb_ge_of_sizeBound_le (Bounded.stdSlots_represents A hb) hne
    (inv_pos.2 (Partition.minDensity_pos A)) (Bounded.stdSlots_sizeBound A hb hne)
    (Bounded.stdSlots_maxDim_le A b) (by rw [List.length_map, Bounded.stdSlots_length])
    (fun ω => (sampler_spec (Bounded.stdSlots A b) ω).2)
  have heq : ((2 : ℝ) ^ (Branches.kernelDim A + 1) * (Partition.maxBoxCount A : ℝ) *
      (Partition.minDensity A)⁻¹)⁻¹ = Uniform.minSuccProb A := by
    unfold Uniform.minSuccProb
    rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  rwa [heq] at h1

/-! ## Main theorem for the fixed-header execution -/

/-- **Theorem (fixed integer matrix, fixed-header all-slots version).**
For every right-hand side `b`, `fixedMainExec A` classifies `fiber A b` as empty, finite nonempty,
or infinite in deterministic `O_A(L)` bit time (`fixedMainExec_runs`); on a finite nonempty fiber
it outputs an exactly uniform member, terminates almost surely, and has expected sampling time
`O_A(L)`. -/
theorem fiberStatement_fixedMainExec : FiberStatement A (fixedMainExec A) := by
  unfold FiberStatement
  cases hc : Cone.fiberTrivial A
  · exact
      { classify := fixedMainExec_classify A
        decide_linear := fixedMainExec_decideCost_le A
        uniform := fun b hf hne => absurd hf ((Cone.fiber_infinite_iff hne).2 hc)
        halts := fun b hf hne => absurd hf ((Cone.fiber_infinite_iff hne).2 hc)
        sample_linear := ⟨0, fun b hf hne => absurd hf ((Cone.fiber_infinite_iff hne).2 hc)⟩ }
  · obtain ⟨C, hC⟩ := Bounded.fixedStandardExec_sample_linear A
    exact
      { classify := fixedMainExec_classify A
        decide_linear := fixedMainExec_decideCost_le A
        uniform := fun b _ hne => by
          rw [fixedMainExec_of_trivial hc]
          exact Bounded.fixedStandardExec_uniform A (Cone.isBounded_relax hc) hne
        halts := fun b _ hne => by
          rw [fixedMainExec_of_trivial hc]
          exact Bounded.fixedStandardExec_halts A (Cone.isBounded_relax hc) hne
        sample_linear := ⟨C, fun b _ hne => by
          rw [fixedMainExec_of_trivial hc]
          exact hC b (Cone.isBounded_relax hc) hne⟩ }

/-- Expected total time of `fixedMainExec A`, deterministic preparation included, is `O_A(L)` for
every right-hand side (empty, finite, or infinite fiber). -/
theorem totalTime_fixedMainExec_linear :
    ∃ C : ℕ, ∀ b : Fin k → ℤ,
      ∫⁻ ω, Bounded.totalTime (fixedMainExec A b) ω ∂fairBits ≤
        ((C * inputLen b : ℕ) : ℝ≥0∞) := by
  cases hc : Cone.fiberTrivial A
  · obtain ⟨C, hC⟩ := Main.auxTime_le A
    refine ⟨C, fun b => ?_⟩
    rw [fixedMainExec_of_nontrivial hc]
    have h : ∀ ω, Bounded.totalTime (Main.coneExec A b) ω = (Main.auxTime A b : ℝ≥0∞) :=
      fun ω => by simp [Bounded.totalTime, Main.coneExec]
    simp_rw [h]
    rw [lintegral_const, measure_univ, mul_one]
    exact_mod_cast hC b
  · obtain ⟨C, hC⟩ := Bounded.fixedStandardExec_totalTime_linear A
    exact ⟨C, fun b => by
      rw [fixedMainExec_of_trivial hc]
      exact hC b (Cone.isBounded_relax hc)⟩

/-- On an infinite answer the fixed nonzero integer direction generates distinct points from any
point of the fiber. -/
theorem fixedMainExec_infinite_direction {A : Matrix (Fin k) (Fin m) ℤ} {b : Fin k → ℤ}
    (h : (fixedMainExec A b).decision = .infinite) :
    Cone.fiberDirection A ≠ 0 ∧
      ∀ x ∈ fiber A b, ∀ t : ℕ, x + t • Cone.fiberDirection A ∈ fiber A b := by
  have hinf : (fiber A b).Infinite := by
    have := fixedMainExec_classify A b
    rw [h] at this
    exact this
  have hc := (Cone.fiber_infinite_iff hinf.nonempty).1 hinf
  exact ⟨Cone.fiberDirection_ne_zero_iff.2 hc, fun x hx t => Cone.add_smul_mem_fiber hx t⟩

/-- Empty and infinite answers read no random bits and incur zero sampling cost after the
deterministic phase. -/
theorem fixedMainExec_random_of_ne_finite {A : Matrix (Fin k) (Fin m) ℤ} {b : Fin k → ℤ}
    (h : (fixedMainExec A b).decision ≠ .finite) :
    ∀ ω, (fixedMainExec A b).sample ω = none ∧ (fixedMainExec A b).sampleCost ω = 0 ∧
      (fixedMainExec A b).bitsRead ω = 0 := by
  intro ω
  cases hc : Cone.fiberTrivial A
  · rw [fixedMainExec_of_nontrivial hc]
    exact ⟨rfl, rfl, rfl⟩
  · rw [fixedMainExec_of_trivial hc] at h ⊢
    unfold Bounded.fixedStandardExec at h ⊢
    split_ifs at h ⊢ with h0
    · exact ⟨rfl, rfl, rfl⟩
    · exact absurd rfl h

/-- **Bundled fixed-header main theorem for a single execution `fixedMainExec A`.**
Collects in one statement, for the same execution `e := fixedMainExec A b`:
1. deterministic `Cost.Runs` (fixed program `Bounded.stdProg A` or `Main.auxProg A`, zero random
   bits) and linear decision time `≤ C_dec * inputLen b`;
2. three-way classification `ClassifiesAs (fiber A b) e.decision`;
3. on a trivial cone: fixed code list `Bounded.stdSlotCodes A`, fixed header length
   `Padding.fieldLen (Partition.maxBoxCount A)`, per-slot `Cost.Runs` on `Bounded.stdOut A b`
   with empty-slot rejection, and linear workspace `≤ C_space * inputLen b`;
4. on a finite nonempty fiber: exact uniformity and almost-sure termination;
5. expected total time (preparation included) `≤ C_time * inputLen b`;
6. zero random bits and zero sampling cost whenever `e.decision ≠ .finite`. -/
theorem fixed_main_theorem :
    ∃ C_dec C_time C_space : ℕ, ∀ b : Fin k → ℤ,
      let e := fixedMainExec A b
      (∀ ω,
        (Cone.fiberTrivial A = true →
          Cost.Runs (Bounded.stdProg A) (Bounded.prepInput A b) ω
            ⟨Arithmetic.rest (Bounded.stdOut A b) [], [], decide (e.decision ≠ .empty)⟩
            0 e.decideCost) ∧
        (Cone.fiberTrivial A = false →
          Cost.Runs (Main.auxProg A) (Main.mainInput A b) ω
            ⟨Arithmetic.rest ((Main.auxStage A).out (Main.inputTape A b)) [], [],
              decide (e.decision = .infinite)⟩
            0 e.decideCost)) ∧
      e.decideCost ≤ C_dec * inputLen b ∧
      ClassifiesAs (fiber A b) e.decision ∧
      (Cone.fiberTrivial A = true →
        (Bounded.stdSlots A b).map Ready.code = Bounded.stdSlotCodes A ∧
        header (Bounded.stdSlots A b) = Padding.fieldLen (Partition.maxBoxCount A) ∧
        (∀ (idx : Fin (Partition.maxBoxCount A)) (reg : Bool) (ω : Cost.Stream),
          let r := Bounded.slotReadyFull A b idx
          r.code = Bounded.slotCode A idx ∧
          Cost.Runs (Bounded.slotPrep A idx).prog
            ⟨Arithmetic.rest (Bounded.stdOut A b) [], [], reg⟩ ω
            ⟨Arithmetic.rest ((Bounded.slotPrep A idx).out (Bounded.stdOut A b)) [], [],
              (Bounded.slotPrep A idx).bit (Bounded.stdOut A b)⟩
            0 ((Bounded.slotPrep A idx).time (Bounded.stdOut A b)) ∧
          Cost.Runs (Bounded.slotTrial A idx).prog
            ⟨Arithmetic.rest (Bounded.stdOut A b) [], [], reg⟩ ω
            ⟨Arithmetic.rest ((Bounded.slotTrial A idx).out (Bounded.stdOut A b) ω) [], [],
              (Bounded.slotTrial A idx).bit (Bounded.stdOut A b) ω⟩
            (r.sample.used ω) ((Bounded.slotTrial A idx).time (Bounded.stdOut A b) ω) ∧
          (Bounded.slotReady A b idx = none → r.sample.result ω = none ∧ r.sample.used ω = 0)) ∧
        (∀ ω, spaceBudget (Bounded.stdSlots A b) ω ≤ C_space * inputLen b)) ∧
      ((fiber A b).Finite → (fiber A b).Nonempty →
        UniformOutput fairBits e.sample (fiber A b) ∧
          fairBits {ω | e.sample ω = none} = 0) ∧
      ∫⁻ ω, Bounded.totalTime e ω ∂fairBits ≤ ((C_time * inputLen b : ℕ) : ℝ≥0∞) ∧
      (e.decision ≠ .finite → ∀ ω, e.sample ω = none ∧ e.sampleCost ω = 0 ∧ e.bitsRead ω = 0) := by
  obtain ⟨C_dec, hD⟩ := fixedMainExec_decideCost_le A
  obtain ⟨C_time, hT⟩ := totalTime_fixedMainExec_linear A
  obtain ⟨C_space, hS⟩ := Bounded.stdSlots_space_le A
  have hF := fiberStatement_fixedMainExec A
  refine ⟨C_dec, C_time, C_space, fun b => ?_⟩
  intro e
  refine ⟨fun ω => fixedMainExec_runs A b ω, hD b, fixedMainExec_classify A b, fun _ => ?_,
    fun hf hne => ⟨hF.uniform b hf hne, hF.halts b hf hne⟩, hT b,
    fun hne => fixedMainExec_random_of_ne_finite hne⟩
  exact ⟨Bounded.stdSlots_map_code A b, Bounded.stdSlots_header A b,
    fun idx reg ω => fixedMainExec_slot_runs A b idx reg ω, hS b⟩

/-! ## Boundary examples -/

section Examples

/-- Nontrivial cone, nonempty (`x₁ - x₂ = 0`): delegates to `Main.coneExec` and answers
`.infinite`. -/
example :
    fixedMainExec !![(1 : ℤ), -1] ![0] = Main.coneExec !![(1 : ℤ), -1] ![0] ∧
      (fixedMainExec !![(1 : ℤ), -1] ![0]).decision = .infinite := by
  have hc : Cone.fiberTrivial !![(1 : ℤ), -1] = false := by decide +kernel
  have hinf : (fiber !![(1 : ℤ), -1] ![0]).Infinite :=
    (Cone.fiber_infinite_iff ⟨0, by simp [mem_fiber]⟩).2 hc
  exact ⟨fixedMainExec_of_nontrivial hc _,
    (fixedMainExec_classify !![(1 : ℤ), -1] ![0]).unique hinf⟩

/-- Nontrivial cone, empty (`2 x₁ - 2 x₂ = 1`): answers `.empty` without reading random bits. -/
example :
    (fixedMainExec !![(2 : ℤ), -2] ![1]).decision = .empty ∧
      ∀ ω, (fixedMainExec !![(2 : ℤ), -2] ![1]).bitsRead ω = 0 := by
  have hd : (fixedMainExec !![(2 : ℤ), -2] ![1]).decision = .empty :=
    (fixedMainExec_classify !![(2 : ℤ), -2] ![1]).unique (c' := .empty)
      Main.fiber_two_neg_two_one
  exact ⟨hd, fun ω =>
    (fixedMainExec_random_of_ne_finite (A := !![(2 : ℤ), -2]) (by rw [hd]; decide) ω).2.2⟩

/-- Trivial cone, empty (`x₁ + x₂ = -1`): uses `Bounded.fixedStandardExec` and answers `.empty`
with zero sampling cost. -/
example :
    fixedMainExec !![(1 : ℤ), 1] ![-1] = Bounded.fixedStandardExec !![(1 : ℤ), 1] ![-1] ∧
      (fixedMainExec !![(1 : ℤ), 1] ![-1]).decision = .empty ∧
      ∀ ω, (fixedMainExec !![(1 : ℤ), 1] ![-1]).sampleCost ω = 0 := by
  have hc : Cone.fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
  have hemp : fiber !![(1 : ℤ), 1] ![-1] = ∅ := by
    ext x
    simp only [mem_fiber, Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 := congrFun h 0
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h0
    omega
  have hd : (fixedMainExec !![(1 : ℤ), 1] ![-1]).decision = .empty :=
    (fixedMainExec_classify !![(1 : ℤ), 1] ![-1]).unique (c' := .empty) hemp
  exact ⟨fixedMainExec_of_trivial hc _, hd, fun ω =>
    (fixedMainExec_random_of_ne_finite (A := !![(1 : ℤ), 1]) (by rw [hd]; decide) ω).2.1⟩

/-- Trivial cone, finite nonempty (`x₁ + x₂ = 2`): answers `.finite`, outputs uniformly on the
fiber, and halts almost surely. -/
example :
    let e := fixedMainExec !![(1 : ℤ), 1] ![2]
    e.decision = .finite ∧
      UniformOutput fairBits e.sample (fiber !![(1 : ℤ), 1] ![2]) ∧
      fairBits {ω | e.sample ω = none} = 0 := by
  intro e
  have hc : Cone.fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
  have hf : (fiber !![(1 : ℤ), 1] ![2]).Finite := Cone.fiber_finite hc
  have hne : (fiber !![(1 : ℤ), 1] ![2]).Nonempty := ⟨![1, 1], by rw [mem_fiber]; decide⟩
  have hF := fiberStatement_fixedMainExec !![(1 : ℤ), 1]
  exact ⟨(fixedMainExec_classify !![(1 : ℤ), 1] ![2]).unique (c' := .finite) ⟨hf, hne⟩,
    hF.uniform ![2] hf hne, hF.halts ![2] hf hne⟩

/-- No columns (`0 : Matrix (Fin 1) (Fin 0) ℤ`): trivial cone; `b = 0` gives `.finite`, `b = 1`
gives `.empty`. -/
example :
    (fixedMainExec (0 : Matrix (Fin 1) (Fin 0) ℤ) ![0]).decision = .finite ∧
      (fixedMainExec (0 : Matrix (Fin 1) (Fin 0) ℤ) ![1]).decision = .empty := by
  have hc : Cone.fiberTrivial (0 : Matrix (Fin 1) (Fin 0) ℤ) = true := rfl
  refine ⟨(fixedMainExec_classify (0 : Matrix (Fin 1) (Fin 0) ℤ) ![0]).unique (c' := .finite)
    ⟨Cone.fiber_finite hc, ⟨![], by rw [mem_fiber]; decide⟩⟩,
    (fixedMainExec_classify (0 : Matrix (Fin 1) (Fin 0) ℤ) ![1]).unique (c' := .empty) ?_⟩
  ext x
  simp only [mem_fiber, Set.mem_empty_iff_false, iff_false]
  intro h
  have h0 := congrFun h 0
  simp [mulVec] at h0

/-- No rows and one column (`0 : Matrix (Fin 0) (Fin 1) ℤ`): nontrivial cone; answers `.infinite`. -/
example :
    (fixedMainExec (0 : Matrix (Fin 0) (Fin 1) ℤ) ![]).decision = .infinite := by
  have hc : Cone.fiberTrivial (0 : Matrix (Fin 0) (Fin 1) ℤ) = false := by decide +kernel
  exact (fixedMainExec_classify (0 : Matrix (Fin 0) (Fin 1) ℤ) ![]).unique (c' := .infinite)
    ((Cone.fiber_infinite_iff ⟨0, by simp [mem_fiber]⟩).2 hc)

end Examples

end LinearFiber.FixedMain
