module

public import LinearFiber.OrdinaryMain
public import LinearFiber.AuxInput

/-!
# One row from ordinary input: both cones in one execution

For a fixed one-row matrix `B : Matrix (Fin 1) (Fin m) ℤ`, the branch is selected once by
`Cone.fiberTrivial B`, which depends on `B` only.

* **Trivial cone.** `OrdinaryMain.ordOneExec B` with its fixed program
  `OrdinaryMain.ordOneCleanPrepProg B` (linear converter, preparation, restartable trial).
* **Nontrivial cone.** `AuxInput.oneConeExec B` with the fixed automaton program
  `AuxInput.oneProg B`, which decides nonemptiness directly from the ordinary input in linear time.
  On a nonempty fiber the fiber is infinite, so no sample is drawn.

`oneRowExec B` and `oneRowProg B` combine these. The main results:

* `oneRowProg_runs`: for every `b` and stream, the fixed program reads `ordInput b`, draws no
  random bit, takes exactly `(oneRowExec B b).decideCost` steps and halts with register
  `decide (fiber B b).Nonempty`.
* `fiberStatement_oneRowExec`: the full `FiberStatement` without any hypothesis on `B`.
* `oneRowExec_totalTime_linear`: expected total time `O_B(L)`.
* `oneRowExec_random_of_ne_finite`: on empty or infinite fibers, no sample, zero sampling cost
  and zero random bits.

## Scope

The sampling phase on a trivial cone is that of `ordOneExec` (per-slot runs and restarts in the
combined model); it is not compiled into the same `Cost.Prog` as the deterministic phase. The
sample is the decoded output track; writing it in ordinary binary is not charged here. The
constants of the automaton on a nontrivial cone come from an existence proof (period and
threshold chosen classically).
-/

@[expose] public section

open Matrix Set MeasureTheory
open scoped ENNReal

namespace LinearFiber.OneRowMain

open LinearFiber.Cost LinearFiber.Arithmetic LinearFiber.Arithmetic.Transducer
open LinearFiber.TrialRewind LinearFiber.RewindMain
open LinearFiber.InputConversion (ordInput)
open LinearFiber.OrdinaryMain (ordOneExec ordOneCleanPrepProg ordOneExec_runs
  ordOneExec_decideCost_le fiberStatement_ordOneExec ordOneExec_totalTime_linear)
open LinearFiber.AuxInput (oneProg oneTime oneConst oneConeExec oneProg_runs oneTime_le
  oneConeExec_classify coneExec_decision_eq)

open Classical

variable {m : ℕ} (B : Matrix (Fin 1) (Fin m) ℤ)

/-! ## 1. The execution and the program -/

/-- The one-row execution from ordinary input, branching once on the cone of `B`. -/
noncomputable def oneRowExec (b : Fin 1 → ℤ) : Execution (Fin m → ℕ) :=
  if Cone.fiberTrivial B then ordOneExec B b else oneConeExec B b

/-- The fixed deterministic program (depends on `B` only). -/
noncomputable def oneRowProg : Prog :=
  if Cone.fiberTrivial B then ordOneCleanPrepProg B else oneProg B

/-- The final configuration of the deterministic phase. -/
noncomputable def oneRowFinal (b : Fin 1 → ℤ) : Tape :=
  if Cone.fiberTrivial B then
    ⟨rest (if Partition.partitionBoxes B b ≠ [] then cleanOut B b else Bounded.stdOut B b) [],
      [], decide (fiber B b).Nonempty⟩
  else ⟨[], [], decide (fiber B b).Nonempty⟩

theorem oneRowExec_of_trivial (hc : Cone.fiberTrivial B = true) (b : Fin 1 → ℤ) :
    oneRowExec B b = ordOneExec B b := by
  simp [oneRowExec, hc]

theorem oneRowExec_of_nontrivial (hc : Cone.fiberTrivial B = false) (b : Fin 1 → ℤ) :
    oneRowExec B b = oneConeExec B b := by
  simp [oneRowExec, hc]

/-! ## 2. Classification -/

theorem oneRowExec_classify (b : Fin 1 → ℤ) :
    ClassifiesAs (fiber B b) (oneRowExec B b).decision := by
  cases hc : Cone.fiberTrivial B
  · rw [oneRowExec_of_nontrivial B hc]
    exact oneConeExec_classify B hc b
  · rw [oneRowExec_of_trivial B hc]
    exact (fiberStatement_ordOneExec B hc).classify b

/-- The register bit `decision ≠ empty` is the nonemptiness of the fiber. -/
theorem decide_decision_ne_empty (b : Fin 1 → ℤ) :
    decide ((oneRowExec B b).decision ≠ .empty) = decide (fiber B b).Nonempty := by
  have h := oneRowExec_classify B b
  generalize (oneRowExec B b).decision = d at h
  cases d with
  | empty =>
    have : ¬ (fiber B b).Nonempty := by
      rw [show fiber B b = ∅ from h]; exact Set.not_nonempty_empty
    simp [this]
  | finite => simp [h.2]
  | infinite => simp [h.nonempty]

/-! ## 3. The deterministic run of the fixed program -/

/-- **Deterministic phase.** For every `b` and stream, the fixed program `oneRowProg B` reads the
ordinary input `ordInput b`, draws no random bit and halts after exactly
`(oneRowExec B b).decideCost` steps in `oneRowFinal B b`, whose register is
`decide (fiber B b).Nonempty`. -/
theorem oneRowProg_runs (b : Fin 1 → ℤ) (ω : Stream) :
    Runs (oneRowProg B) (ordInput b) ω (oneRowFinal B b) 0 (oneRowExec B b).decideCost := by
  cases hc : Cone.fiberTrivial B
  · have h := oneProg_runs B b ω
    simpa [oneRowProg, oneRowFinal, oneRowExec, oneConeExec, hc] using h
  · have h := ordOneExec_runs B hc b ω
    have hbit := decide_decision_ne_empty B b
    rw [oneRowExec_of_trivial B hc] at hbit
    rw [hbit] at h
    simpa [oneRowProg, oneRowFinal, oneRowExec, hc] using h

/-- Any run of the fixed program from the ordinary input is this one. -/
theorem oneRowProg_unique {b : Fin 1 → ℤ} {ω : Stream} {t : Tape} {n c : ℕ}
    (h : Runs (oneRowProg B) (ordInput b) ω t n c) :
    t = oneRowFinal B b ∧ n = 0 ∧ c = (oneRowExec B b).decideCost :=
  (oneRowProg_runs B b ω).unique h

theorem oneRowFinal_bit (b : Fin 1 → ℤ) :
    (oneRowFinal B b).bit = decide (fiber B b).Nonempty := by
  unfold oneRowFinal; split_ifs <;> rfl

/-- The constant of the linear decision time. -/
noncomputable def oneRowConst : ℕ :=
  max (2 * Prepare.W B + 26 + 53 + cleanPrepConst B) (oneConst B)

theorem oneRowExec_decideCost_le (b : Fin 1 → ℤ) :
    (oneRowExec B b).decideCost ≤ oneRowConst B * inputLen b := by
  cases hc : Cone.fiberTrivial B
  · rw [oneRowExec_of_nontrivial B hc]
    exact (oneTime_le B b).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  · rw [oneRowExec_of_trivial B hc]
    exact (ordOneExec_decideCost_le B hc b).trans (Nat.mul_le_mul_right _ (le_max_left _ _))

/-! ## 4. The random phase off finite fibers -/

/-- On empty or infinite fibers no sample is produced, and the sampling cost and the number of
random bits are actually `0`. -/
theorem oneRowExec_random_of_ne_finite {b : Fin 1 → ℤ}
    (h : (oneRowExec B b).decision ≠ .finite) :
    ∀ ω, (oneRowExec B b).sample ω = none ∧ (oneRowExec B b).sampleCost ω = 0 ∧
      (oneRowExec B b).bitsRead ω = 0 := by
  cases hc : Cone.fiberTrivial B
  · intro ω
    rw [oneRowExec_of_nontrivial B hc]
    exact ⟨rfl, rfl, rfl⟩
  · rw [oneRowExec_of_trivial B hc] at h ⊢
    exact rewindMainExec_random_of_ne_finite (A := B) h

/-- On a nontrivial cone, the random phase is identically trivial. -/
theorem oneRowExec_random_of_nontrivial (hc : Cone.fiberTrivial B = false) (b : Fin 1 → ℤ)
    (ω : Stream) :
    (oneRowExec B b).sample ω = none ∧ (oneRowExec B b).sampleCost ω = 0 ∧
      (oneRowExec B b).bitsRead ω = 0 := by
  rw [oneRowExec_of_nontrivial B hc]; exact ⟨rfl, rfl, rfl⟩

/-- On a nontrivial cone a finite nonempty fiber is impossible. -/
theorem not_finite_nonempty_of_nontrivial (hc : Cone.fiberTrivial B = false) {b : Fin 1 → ℤ}
    (hf : (fiber B b).Finite) (hne : (fiber B b).Nonempty) : False :=
  ((Cone.fiber_infinite_iff hne).2 hc) hf

/-! ## 5. The full statement -/

/-- **One row from ordinary input, unconditionally.** For every one-row integer matrix `B`, the
execution `oneRowExec B` satisfies the full `FiberStatement`: correct classification, linear
decision time, exact uniformity and almost-sure halting on finite nonempty fibers, and linear
expected sampling cost. -/
theorem fiberStatement_oneRowExec : FiberStatement B (oneRowExec B) := by
  cases hc : Cone.fiberTrivial B
  · exact
      { classify := oneRowExec_classify B
        decide_linear := ⟨_, oneRowExec_decideCost_le B⟩
        uniform := fun b hf hne => (not_finite_nonempty_of_nontrivial B hc hf hne).elim
        halts := fun b hf hne => (not_finite_nonempty_of_nontrivial B hc hf hne).elim
        sample_linear := ⟨0, fun b hf hne =>
          (not_finite_nonempty_of_nontrivial B hc hf hne).elim⟩ }
  · have hF := fiberStatement_ordOneExec B hc
    have he : oneRowExec B = ordOneExec B := funext (oneRowExec_of_trivial B hc)
    rw [FiberStatement, he]
    exact hF

/-- Expected total time `O_B(L)` from ordinary input. -/
theorem oneRowExec_totalTime_linear :
    ∃ C : ℕ, ∀ b : Fin 1 → ℤ,
      ∫⁻ ω, Bounded.totalTime (oneRowExec B b) ω ∂fairBits ≤ ((C * inputLen b : ℕ) : ℝ≥0∞) := by
  cases hc : Cone.fiberTrivial B
  · refine ⟨oneConst B, fun b => ?_⟩
    have ht : ∀ ω, Bounded.totalTime (oneRowExec B b) ω = (oneTime B b : ℝ≥0∞) := by
      intro ω
      rw [oneRowExec_of_nontrivial B hc]
      simp [Bounded.totalTime, oneConeExec, Main.coneExec]
    simp only [ht, lintegral_const, measure_univ, mul_one]
    exact_mod_cast oneTime_le B b
  · obtain ⟨C, hC⟩ := ordOneExec_totalTime_linear B hc
    refine ⟨C, fun b => ?_⟩
    rw [oneRowExec_of_trivial B hc]
    exact hC b

/-- Bundled one-row main theorem from ordinary input. -/
theorem one_row_main_theorem :
    FiberStatement B (oneRowExec B) ∧
      (∀ b ω, Runs (oneRowProg B) (ordInput b) ω (oneRowFinal B b) 0
        (oneRowExec B b).decideCost) ∧
      (∀ b, (oneRowFinal B b).bit = decide (fiber B b).Nonempty) ∧
      (∃ C : ℕ, ∀ b : Fin 1 → ℤ,
        ∫⁻ ω, Bounded.totalTime (oneRowExec B b) ω ∂fairBits ≤ ((C * inputLen b : ℕ) : ℝ≥0∞)) ∧
      (∀ b, (oneRowExec B b).decision ≠ .finite → ∀ ω, (oneRowExec B b).sample ω = none ∧
        (oneRowExec B b).sampleCost ω = 0 ∧ (oneRowExec B b).bitsRead ω = 0) :=
  ⟨fiberStatement_oneRowExec B, oneRowProg_runs B, oneRowFinal_bit B,
    oneRowExec_totalTime_linear B, fun _ h => oneRowExec_random_of_ne_finite B h⟩

/-! ## 6. Boundary examples -/

section Examples

/-- Row `(1, 1)`: trivial cone; `x₁ + x₂ = 2` is finite and sampled uniformly. -/
example :
    Cone.fiberTrivial !![(1 : ℤ), 1] = true ∧
      (oneRowExec !![(1 : ℤ), 1] ![2]).decision = .finite ∧
      UniformOutput fairBits (oneRowExec !![(1 : ℤ), 1] ![2]).sample
        (fiber !![(1 : ℤ), 1] ![2]) := by
  have hc : Cone.fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
  have hF := fiberStatement_oneRowExec !![(1 : ℤ), 1]
  have hfin : (fiber !![(1 : ℤ), 1] ![2]).Finite ∧ (fiber !![(1 : ℤ), 1] ![2]).Nonempty := by
    exact ⟨Cone.fiber_finite hc, ⟨![1, 1], by rw [mem_fiber]; decide⟩⟩
  have hd := (hF.classify ![2]).unique (c' := .finite) hfin
  exact ⟨hc, hd, hF.uniform _ hfin.1 hfin.2⟩

/-- Row `(1, 0)`: nontrivial cone; `b = -1` is empty, `b = 3` infinite, both without random bits. -/
example :
    (oneRowExec !![(1 : ℤ), 0] ![-1]).decision = .empty ∧
      (oneRowExec !![(1 : ℤ), 0] ![3]).decision = .infinite ∧
      ∀ ω, (oneRowExec !![(1 : ℤ), 0] ![3]).bitsRead ω = 0 := by
  have hc := AuxInput.row10_nontrivial
  have hF := fiberStatement_oneRowExec !![(1 : ℤ), 0]
  have he : fiber !![(1 : ℤ), 0] ![-1] = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty, AuxInput.row10_feasible_iff]; simp
  have hne : (fiber !![(1 : ℤ), 0] ![3]).Nonempty := (AuxInput.row10_feasible_iff _).2 (by simp)
  have hinf := (Cone.fiber_infinite_iff hne).2 hc
  refine ⟨(hF.classify ![-1]).unique (c' := .empty) he,
    (hF.classify ![3]).unique (c' := .infinite) hinf, fun ω => ?_⟩
  exact (oneRowExec_random_of_nontrivial _ hc _ ω).2.2

/-- The zero row (`m = 2`): nontrivial cone; `b = 0` is infinite, `b = 1` empty. -/
example :
    Cone.fiberTrivial (0 : Matrix (Fin 1) (Fin 2) ℤ) = false ∧
      (oneRowExec (0 : Matrix (Fin 1) (Fin 2) ℤ) ![0]).decision = .infinite ∧
      (oneRowExec (0 : Matrix (Fin 1) (Fin 2) ℤ) ![1]).decision = .empty := by
  have hc : Cone.fiberTrivial (0 : Matrix (Fin 1) (Fin 2) ℤ) = false := by decide +kernel
  have hF := fiberStatement_oneRowExec (0 : Matrix (Fin 1) (Fin 2) ℤ)
  have hne : (fiber (0 : Matrix (Fin 1) (Fin 2) ℤ) ![0]).Nonempty :=
    (AuxInput.zeroRow_feasible_iff _).2 rfl
  have he : fiber (0 : Matrix (Fin 1) (Fin 2) ℤ) ![1] = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty, AuxInput.zeroRow_feasible_iff]; simp
  exact ⟨hc, (hF.classify ![0]).unique (c' := .infinite) ((Cone.fiber_infinite_iff hne).2 hc),
    (hF.classify ![1]).unique (c' := .empty) he⟩

end Examples

end LinearFiber.OneRowMain
