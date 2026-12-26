module

public import LinearFiber.RewindMain
public import LinearFiber.InputConversion

/-!
# The main theorem from ordinary signed binary input

`LinearFiber.RewindMain.rewindMainExec` reads the parallel-track layouts `Bounded.prepInput A b`
(trivial cone) and `Main.mainInput A b` (nontrivial cone), both placed on the right stack.
`LinearFiber.InputConversion` builds the corresponding at-rest configurations from the ordinary
signed binary tuple encoding `InputConversion.ordInput b` with fixed programs and zero random bits
(`prepRestProg_runs`, `mainRestProg_runs`, and the one-row `prepRestOneProg_runs`). This module
composes the two, for a fixed integer matrix `A`.

## Composition

* **Trivial cone.** `TrialRewind.cleanPrepProg A` unfolds to
  `seq (seq (seq scan full) stdTail) reset?` where `scan` is the initial forward scan of
  `Prepare.prepareProg`. Only that scan is replaced by a converter `q`
  (`ordCleanPrepWith A q`). The original `Cost.Runs` of `cleanPrepProg A` is reused, so the
  tape after the conversion coincides with the tape after the scan, and the deterministic phase
  ends in exactly the configuration `⟨rest (cleanOut A b) [], [], true⟩` (nonempty) or
  `⟨rest (stdOut A b) [], [], false⟩` (empty) of `RewindMain.rewind_main_theorem`. The slots of the
  restartable trial start from this very configuration (`ordMainExec_handoff`).
* **Nontrivial cone.** `Main.auxProg A = seq scan (auxStage A).prog`; the scan is replaced by
  `InputConversion.mainRestProg A` (`ordAuxProg A`), giving the decision bit of the cone test.
* **Execution.** `ordMainExec A b` is `rewindMainExec A b` with `decideCost` replaced by the
  exact bit time of the new deterministic program. Decision, output law, sampling cost and random
  bits are literally those of `rewindMainExec A b` (`ordMainExec_sample` etc.); since the
  deterministic phase consumes `0` random bits, the stream handed to the trial is unchanged.
  The conversion is charged once, inside `decideCost`.
* **Cost witnesses.** The converter times are chosen on a fixed stream and transferred to all
  streams by `Runs.replay` (no random bits are read), so `decideCost` does not depend on `ω`.

## Bounds

* `ordMainExec_decideCost_quadratic`: deterministic phase `O_A(L²)`; expected sampling cost
  `O_A(L)` on finite nonempty fibers (`ordMainExec_sample_linear`); expected total time
  `O_A(L²)` (`ordMainExec_totalTime_quadratic`). These are upper bounds only.
* `ordMainExec_decideCost_eq_add`: the decision cost equals the old placed-input decision cost
  plus the conversion time minus the replaced scan time (an exact charge, not only a bound).
* One row (`k = 1`) on a trivial cone: `ordOneExec` uses `prepRestOneProg` and satisfies the full
  `FiberStatement` (linear decision time and linear expected sampling time), see
  `fiberStatement_ordOneExec`.

## Scope

The deterministic phase is one fixed `Cost.Prog` per branch. The sampling phase is that of
`rewindMainExec` (the `Cost.Unary` combined model of `TrialRewind`: per-slot `Cost.Runs`, restarts
via `Execution.ofTrial`); it is not compiled into a single `Cost.Prog` together with the
deterministic phase. The sample is the decoded output track (`TrialCost.stageTrial`); no cost for
writing it in ordinary binary is charged.
-/

@[expose] public section

open Matrix Set MeasureTheory
open scoped ENNReal

namespace LinearFiber.OrdinaryMain

open LinearFiber.Cost LinearFiber.Arithmetic LinearFiber.Arithmetic.Transducer
open LinearFiber.TrialRewind LinearFiber.RewindMain
open LinearFiber.InputConversion (ordInput prepRestProg mainRestProg prepRestProg_runs
  mainRestProg_runs prepRestOneProg prepRestOneTime prepRestOneProg_runs prepRestOneTime_le)

/-! ## 1. General replacement lemmas (exact time) -/

/-- Replacing the first program of a sequence by one reaching the same configuration, with
the exact new time. -/
theorem replaceScan_exact {p q r : Prog} {s u v t : Tape} {ω : Stream} {a b n c : ℕ}
    (hp : Runs p s ω u 0 a) (hq : Runs q v ω u 0 b) (h : Runs (.seq p r) s ω t n c) :
    Runs (.seq q r) v ω t n (b + (c - a)) ∧ a ≤ c := by
  cases h with
  | seq h₁ h₂ =>
    obtain ⟨rfl, rfl, rfl⟩ := hp.unique h₁
    refine ⟨?_, by omega⟩
    convert Runs.seq hq h₂ using 1
    omega

/-- The same replacement three sequences deep, as in `TrialRewind.cleanPrepProg`. -/
theorem replaceScan_exact₃ {p q r t₂ br : Prog} {s u v tf : Tape} {ω : Stream} {a b n c : ℕ}
    (hp : Runs p s ω u 0 a) (hq : Runs q v ω u 0 b)
    (h : Runs (.seq (.seq (.seq p r) t₂) br) s ω tf n c) :
    Runs (.seq (.seq (.seq q r) t₂) br) v ω tf n (b + (c - a)) ∧ a ≤ c := by
  cases h with
  | seq h₁ h₂ =>
    cases h₁ with
    | seq h₁₁ h₁₂ =>
      obtain ⟨hr, hle⟩ := replaceScan_exact hp hq h₁₁
      refine ⟨?_, by omega⟩
      have := Runs.seq (Runs.seq hr h₁₂) h₂
      convert this using 1
      omega

/-- A run that reads no random bits can be replayed on any stream. -/
theorem runs_anyStream {p : Prog} {s t : Tape} {ω : Stream} {c : ℕ} (h : Runs p s ω t 0 c)
    (v : Stream) : Runs p s v t 0 c :=
  h.replay fun _ hi => absurd hi (Nat.not_lt_zero _)

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)

/-! ## 2. Programs -/

/-- The part of `Bounded.stdProg A` after `Prepare.prepareProg A`. -/
noncomputable def stdTail : Prog :=
  .seq (Bounded.postStage A).prog
    (.seq (Bounded.widenProg (w := Prepare.W A) (Bounded.trialExtra A)) (Bounded.regStage A).prog)

theorem cleanPrepProg_eq :
    cleanPrepProg A = .seq (.seq (.seq (.scan (.step .right)) (Prepare.fullPrepareStage A).prog)
      (stdTail A)) (.branch (resetWorkStageWith A true).prog .skip) := rfl

/-- `cleanPrepProg A` with its initial forward scan replaced by the converter `q`. -/
noncomputable def ordCleanPrepWith (q : Prog) : Prog :=
  .seq (.seq (.seq q (Prepare.fullPrepareStage A).prog) (stdTail A))
    (.branch (resetWorkStageWith A true).prog .skip)

/-- Trivial cone: ordinary input → at-rest layout (quadratic) → `cleanPrepProg` without its scan. -/
noncomputable def ordCleanPrepProg : Prog := ordCleanPrepWith A (prepRestProg A)

/-- Nontrivial cone: ordinary input → padded layout at rest → auxiliary stage. -/
noncomputable def ordAuxProg : Prog := .seq (mainRestProg A) (Main.auxStage A).prog

/-- Bit time of the initial scan of `prepareProg A` on `prepInput A b`. -/
noncomputable def prepScanTime (b : Fin k → ℤ) : ℕ :=
  2 * (Prepare.W A * (InputEncoding.inputCells A b).length) + 1

/-- Bit time of the initial scan of `Main.auxProg A` on `Main.mainInput A b`. -/
noncomputable def auxScanTime (b : Fin k → ℤ) : ℕ :=
  2 * (Prepare.W (Main.auxMat A) * (Main.inputTape A b).length) + 1

/-! ## 3. The general trivial-cone composition -/

/-- **General composition.** Any converter `q` reaching the at-rest configuration
`⟨rest (inputCells A b) [], [], false⟩` from `ordInput b` with zero random bits yields a run of
`ordCleanPrepWith A q` ending in exactly the configuration of `cleanPrepProg_runs`, with exact
time `tq + (cleanPrepTime A b - prepScanTime A b)`. -/
theorem ordCleanPrepWith_runs {q : Prog} {b : Fin k → ℤ} {ω : Stream} {tq : ℕ}
    (hq : Runs q (ordInput b) ω ⟨rest (InputEncoding.inputCells A b) [], [], false⟩ 0 tq) :
    Runs (ordCleanPrepWith A q) (ordInput b) ω
      ⟨rest (if Partition.partitionBoxes A b ≠ [] then cleanOut A b else Bounded.stdOut A b) [],
        [], decide (Partition.partitionBoxes A b ≠ [])⟩ 0
      (tq + (cleanPrepTime A b - prepScanTime A b)) ∧
    prepScanTime A b ≤ cleanPrepTime A b := by
  have h := cleanPrepProg_runs A b ω
  rw [cleanPrepProg_eq] at h
  exact replaceScan_exact₃ (runs_toRest (InputEncoding.inputCells A b) [] false ω) hq h

/-! ## 4. Converter times independent of the stream -/

/-- Exact time of `prepRestProg A` (witness chosen on a fixed stream). -/
noncomputable def prepRestTime (b : Fin k → ℤ) : ℕ :=
  Classical.choose (prepRestProg_runs A b Bounded.zeroStream)

theorem prepRestTime_spec (b : Fin k → ℤ) (ω : Stream) :
    Runs (prepRestProg A) (ordInput b) ω ⟨rest (InputEncoding.inputCells A b) [], [], false⟩ 0
      (prepRestTime A b) ∧
    prepRestTime A b ≤ (415 * Prepare.W A + 1680) * inputLen b ^ 2 := by
  have h := Classical.choose_spec (prepRestProg_runs A b Bounded.zeroStream)
  exact ⟨runs_anyStream h.1 ω, h.2⟩

/-- Exact time of `mainRestProg A` (witness chosen on a fixed stream). -/
noncomputable def mainRestTime (b : Fin k → ℤ) : ℕ :=
  Classical.choose (mainRestProg_runs A b Bounded.zeroStream)

/-- Constant of the quadratic bound of `mainRestProg A`. -/
noncomputable def mainRestConst : ℕ :=
  InputConversion.padBound (Prepare.W (Main.auxMat A)) (Main.padConst A - 3) 1

theorem mainRestTime_spec (b : Fin k → ℤ) (ω : Stream) :
    Runs (mainRestProg A) (ordInput b) ω ⟨rest (Main.inputTape A b) [], [], false⟩ 0
      (mainRestTime A b) ∧
    mainRestTime A b ≤ mainRestConst A * inputLen b ^ 2 := by
  have h := Classical.choose_spec (mainRestProg_runs A b Bounded.zeroStream)
  exact ⟨runs_anyStream h.1 ω, h.2⟩

/-! ## 5. Deterministic phase from ordinary input -/

/-- Exact bit time of the deterministic phase from ordinary input. -/
noncomputable def ordDecideCost (b : Fin k → ℤ) : ℕ :=
  if Cone.fiberTrivial A then prepRestTime A b + (cleanPrepTime A b - prepScanTime A b)
  else mainRestTime A b + (Main.auxTime A b - auxScanTime A b)

theorem ordCleanPrepProg_runs (b : Fin k → ℤ) (ω : Stream) :
    Runs (ordCleanPrepProg A) (ordInput b) ω
      ⟨rest (if Partition.partitionBoxes A b ≠ [] then cleanOut A b else Bounded.stdOut A b) [],
        [], decide (Partition.partitionBoxes A b ≠ [])⟩ 0
      (prepRestTime A b + (cleanPrepTime A b - prepScanTime A b)) :=
  (ordCleanPrepWith_runs A (prepRestTime_spec A b ω).1).1

theorem prepScanTime_le (b : Fin k → ℤ) : prepScanTime A b ≤ cleanPrepTime A b :=
  (ordCleanPrepWith_runs A (prepRestTime_spec A b Bounded.zeroStream).1).2

theorem ordAuxProg_runs (b : Fin k → ℤ) (ω : Stream) :
    Runs (ordAuxProg A) (ordInput b) ω
      ⟨rest ((Main.auxStage A).out (Main.inputTape A b)) [], [],
        (Main.auxStage A).bit (Main.inputTape A b)⟩ 0
      (mainRestTime A b + (Main.auxTime A b - auxScanTime A b)) :=
  (replaceScan_exact (runs_toRest (Main.inputTape A b) [] false ω) (mainRestTime_spec A b ω).1
    (Main.auxProg_runs A b ω)).1

theorem auxScanTime_le (b : Fin k → ℤ) : auxScanTime A b ≤ Main.auxTime A b :=
  (replaceScan_exact (runs_toRest (Main.inputTape A b) [] false Bounded.zeroStream)
    (mainRestTime_spec A b Bounded.zeroStream).1 (Main.auxProg_runs A b Bounded.zeroStream)).2

/-! ## 6. The execution -/

/-- **The execution from ordinary input.** Identical to `rewindMainExec A b` except that the
deterministic cost is the exact time of the program reading `ordInput b`. -/
noncomputable def ordMainExec (b : Fin k → ℤ) : Execution (Fin m → ℕ) :=
  { rewindMainExec A b with decideCost := ordDecideCost A b }

@[simp] theorem ordMainExec_decision (b : Fin k → ℤ) :
    (ordMainExec A b).decision = (rewindMainExec A b).decision := rfl

@[simp] theorem ordMainExec_sample (b : Fin k → ℤ) :
    (ordMainExec A b).sample = (rewindMainExec A b).sample := rfl

@[simp] theorem ordMainExec_sampleCost (b : Fin k → ℤ) :
    (ordMainExec A b).sampleCost = (rewindMainExec A b).sampleCost := rfl

@[simp] theorem ordMainExec_bitsRead (b : Fin k → ℤ) :
    (ordMainExec A b).bitsRead = (rewindMainExec A b).bitsRead := rfl

@[simp] theorem ordMainExec_decideCost (b : Fin k → ℤ) :
    (ordMainExec A b).decideCost = ordDecideCost A b := rfl

/-- The conversion is charged exactly once: the new decision cost is the old placed-input
decision cost plus the conversion time minus the replaced scan. -/
theorem ordMainExec_decideCost_eq_add (b : Fin k → ℤ) :
    (ordMainExec A b).decideCost + (if Cone.fiberTrivial A then prepScanTime A b
      else auxScanTime A b) =
    (rewindMainExec A b).decideCost +
      (if Cone.fiberTrivial A then prepRestTime A b else mainRestTime A b) := by
  cases hc : Cone.fiberTrivial A
  · have := auxScanTime_le A b
    simp only [ordMainExec_decideCost, ordDecideCost, hc, rewindMainExec_of_nontrivial hc,
      Bool.false_eq_true, ite_false]
    show _ = Main.auxTime A b + _
    omega
  · have := prepScanTime_le A b
    simp only [ordMainExec_decideCost, ordDecideCost, hc, rewindMainExec_of_trivial hc,
      rewindFixedExec_decideCost, ite_true]
    omega

/-- Evaluation bound: decision cost ≤ old decision cost + conversion time. -/
theorem ordMainExec_decideCost_le_add (b : Fin k → ℤ) :
    (ordMainExec A b).decideCost ≤ (rewindMainExec A b).decideCost +
      (if Cone.fiberTrivial A then prepRestTime A b else mainRestTime A b) := by
  have := ordMainExec_decideCost_eq_add A b
  omega

/-- **Deterministic phase from ordinary input.** For every stream, one fixed program determined by
`A` reads `ordInput b`, consumes zero random bits, takes exactly `(ordMainExec A b).decideCost`
bit steps, and ends in the configuration of `rewindMainExec_runs`, with the decision bit. -/
theorem ordMainExec_runs (b : Fin k → ℤ) (ω : Stream) :
    (Cone.fiberTrivial A = true →
      Runs (ordCleanPrepProg A) (ordInput b) ω
        ⟨rest (if Partition.partitionBoxes A b ≠ [] then cleanOut A b else Bounded.stdOut A b) [],
          [], decide ((ordMainExec A b).decision ≠ .empty)⟩
        0 (ordMainExec A b).decideCost) ∧
    (Cone.fiberTrivial A = false →
      Runs (ordAuxProg A) (ordInput b) ω
        ⟨rest ((Main.auxStage A).out (Main.inputTape A b)) [], [],
          decide ((ordMainExec A b).decision = .infinite)⟩
        0 (ordMainExec A b).decideCost) := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have h := ordCleanPrepProg_runs A b ω
    rw [ordMainExec_decision, rewindMainExec_of_trivial hc, rewindFixedExec_bit,
      ordMainExec_decideCost, ordDecideCost, ite_eq_left hc]
    exact h
  · rw [ordMainExec_decision, rewindMainExec_of_nontrivial hc, Main.decide_coneExec_decision,
      ordMainExec_decideCost, ordDecideCost, hc]
    exact ordAuxProg_runs A b ω

/-- Hand-off: on a trivial cone with a nonempty fiber, the deterministic phase from ordinary input
ends in `⟨rest (cleanOut A b) [], [], true⟩`, which is the configuration every slot preparation of
`rewindMainExec` starts from (the register bit is overwritten). -/
theorem ordMainExec_handoff (hc : Cone.fiberTrivial A = true) (b : Fin k → ℤ)
    (hne : Partition.partitionBoxes A b ≠ []) (ω : Stream) :
    Runs (ordCleanPrepProg A) (ordInput b) ω ⟨rest (cleanOut A b) [], [], true⟩ 0
        (ordMainExec A b).decideCost ∧
      ∀ (idx : Fin (Partition.maxBoxCount A)) (ω' : Stream),
        Runs (slotPrepReset A idx).prog ⟨rest (cleanOut A b) [], [], true⟩ ω'
          ⟨rest (cleanOut A b) [], [], false⟩ 0
          ((Bounded.slotPrep A idx).time (cleanOut A b) +
            stageTime (Bounded.WW A) 1 (Bounded.stdOut A b).length) := by
  refine ⟨?_, fun idx ω' => slotPrepReset_runs A b idx true ω'⟩
  have h := ordCleanPrepProg_runs A b ω
  rw [ite_eq_left hne, decide_eq_true hne] at h
  rw [ordMainExec_decideCost, ordDecideCost, ite_eq_left hc]
  exact h

/-! ## 7. Classification, law and halting are those of `rewindMainExec` -/

theorem ordMainExec_classify (b : Fin k → ℤ) :
    ClassifiesAs (fiber A b) (ordMainExec A b).decision :=
  rewindMainExec_classify A b

theorem ordMainExec_uniform (b : Fin k → ℤ) (hf : (fiber A b).Finite)
    (hne : (fiber A b).Nonempty) :
    UniformOutput fairBits (ordMainExec A b).sample (fiber A b) :=
  (fiberStatement_rewindMainExec A).uniform b hf hne

theorem ordMainExec_halts (b : Fin k → ℤ) (hf : (fiber A b).Finite)
    (hne : (fiber A b).Nonempty) :
    fairBits {ω | (ordMainExec A b).sample ω = none} = 0 :=
  (fiberStatement_rewindMainExec A).halts b hf hne

theorem ordMainExec_random_of_ne_finite {b : Fin k → ℤ}
    (h : (ordMainExec A b).decision ≠ .finite) :
    ∀ ω, (ordMainExec A b).sample ω = none ∧ (ordMainExec A b).sampleCost ω = 0 ∧
      (ordMainExec A b).bitsRead ω = 0 :=
  rewindMainExec_random_of_ne_finite h

/-! ## 8. Cost bounds -/

/-- Deterministic phase from ordinary input: `O_A(L²)`. -/
theorem ordMainExec_decideCost_quadratic :
    ∃ C : ℕ, ∀ b : Fin k → ℤ, (ordMainExec A b).decideCost ≤ C * inputLen b ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := rewindMainExec_decideCost_le A
  refine ⟨C₀ + (415 * Prepare.W A + 1680 + mainRestConst A), fun b => ?_⟩
  have h1 := ordMainExec_decideCost_le_add A b
  have h2 := hC₀ b
  have hL := one_le_inputLen b
  have hLL : inputLen b ≤ inputLen b ^ 2 := by nlinarith
  have h3 : (if Cone.fiberTrivial A then prepRestTime A b else mainRestTime A b) ≤
      (415 * Prepare.W A + 1680 + mainRestConst A) * inputLen b ^ 2 := by
    have := (prepRestTime_spec A b Bounded.zeroStream).2
    have := (mainRestTime_spec A b Bounded.zeroStream).2
    split_ifs <;> nlinarith
  nlinarith

/-- Expected sampling cost after the deterministic phase: `O_A(L)` on finite nonempty fibers. -/
theorem ordMainExec_sample_linear :
    ∃ C : ℕ, ∀ b : Fin k → ℤ, (fiber A b).Finite → (fiber A b).Nonempty →
      ∫⁻ ω, (ordMainExec A b).sampleCost ω ∂fairBits ≤ ((C * inputLen b : ℕ) : ℝ≥0∞) :=
  (fiberStatement_rewindMainExec A).sample_linear

/-- Transfer of the expected total time: same sampling cost, decision cost larger by at most `c`. -/
theorem lintegral_totalTime_le_add {α : Type*} {e e' : Execution α} {c : ℕ}
    (hs : e'.sampleCost = e.sampleCost) (hd : e'.decideCost ≤ e.decideCost + c) :
    ∫⁻ ω, Bounded.totalTime e' ω ∂fairBits ≤
      ∫⁻ ω, Bounded.totalTime e ω ∂fairBits + (c : ℝ≥0∞) := by
  have hpt : ∀ ω, Bounded.totalTime e' ω ≤ Bounded.totalTime e ω + (c : ℝ≥0∞) := by
    intro ω
    simp only [Bounded.totalTime, hs]
    have : ((e'.decideCost : ℕ) : ℝ≥0∞) ≤ (e.decideCost : ℝ≥0∞) + (c : ℝ≥0∞) := by
      exact_mod_cast hd
    rw [add_right_comm]
    exact add_le_add_left this _
  calc ∫⁻ ω, Bounded.totalTime e' ω ∂fairBits
      ≤ ∫⁻ ω, (Bounded.totalTime e ω + (c : ℝ≥0∞)) ∂fairBits := lintegral_mono hpt
    _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- Expected total time from ordinary input (conversion, preparation and restoration included):
`O_A(L²)`. -/
theorem ordMainExec_totalTime_quadratic :
    ∃ C : ℕ, ∀ b : Fin k → ℤ,
      ∫⁻ ω, Bounded.totalTime (ordMainExec A b) ω ∂fairBits ≤
        ((C * inputLen b ^ 2 : ℕ) : ℝ≥0∞) := by
  obtain ⟨C₀, hC₀⟩ := totalTime_rewindMainExec_linear A
  let K := 415 * Prepare.W A + 1680 + mainRestConst A
  have hK : K = 415 * Prepare.W A + 1680 + mainRestConst A := rfl
  refine ⟨C₀ + K, fun b => ?_⟩
  set conv := (if Cone.fiberTrivial A then prepRestTime A b else mainRestTime A b) with hconv
  have hL := one_le_inputLen b
  have hLL : inputLen b ≤ inputLen b ^ 2 := by nlinarith
  have h3 : conv ≤ K * inputLen b ^ 2 := by
    have := (prepRestTime_spec A b Bounded.zeroStream).2
    have := (mainRestTime_spec A b Bounded.zeroStream).2
    rw [hconv, hK]
    split_ifs <;> nlinarith
  refine (lintegral_totalTime_le_add (e := rewindMainExec A b) (e' := ordMainExec A b) rfl (ordMainExec_decideCost_le_add A b)).trans ?_
  refine (add_le_add_left (hC₀ b) _).trans ?_
  rw [← Nat.cast_add]
  exact_mod_cast (show C₀ * inputLen b + conv ≤ (C₀ + K) * inputLen b ^ 2 by nlinarith)

/-! ## 9. Bundled statement -/

/-- **Main theorem from ordinary binary input (fixed integer matrix).** For the single execution
`e := ordMainExec A b`:
1. the deterministic phase is one fixed program (`ordCleanPrepProg A` or `ordAuxProg A`) on
   `ordInput b`, consuming zero random bits, taking exactly `e.decideCost` steps, ending in the
   configuration of `RewindMain.rewind_main_theorem`; `e.decideCost ≤ C_dec · L²`, and it equals the
   placed-input decision cost plus the conversion time minus the replaced scan;
2. correct three-way classification;
3. on a finite nonempty fiber: exact uniformity, almost-sure halting and expected sampling cost
   `≤ C_samp · L`;
4. expected total time `≤ C_time · L²`;
5. no random bits and no sampling cost when the answer is not finite;
6. output, sampling cost and random bits are those of `rewindMainExec A b`. -/
theorem ordinary_main_theorem :
    ∃ C_dec C_samp C_time : ℕ, ∀ b : Fin k → ℤ,
      let e := ordMainExec A b
      (∀ ω,
        (Cone.fiberTrivial A = true →
          Runs (ordCleanPrepProg A) (ordInput b) ω
            ⟨rest (if Partition.partitionBoxes A b ≠ [] then cleanOut A b else Bounded.stdOut A b)
              [], [], decide (e.decision ≠ .empty)⟩ 0 e.decideCost) ∧
        (Cone.fiberTrivial A = false →
          Runs (ordAuxProg A) (ordInput b) ω
            ⟨rest ((Main.auxStage A).out (Main.inputTape A b)) [], [],
              decide (e.decision = .infinite)⟩ 0 e.decideCost)) ∧
      e.decideCost ≤ C_dec * inputLen b ^ 2 ∧
      e.decideCost + (if Cone.fiberTrivial A then prepScanTime A b else auxScanTime A b) =
        (rewindMainExec A b).decideCost +
          (if Cone.fiberTrivial A then prepRestTime A b else mainRestTime A b) ∧
      ClassifiesAs (fiber A b) e.decision ∧
      ((fiber A b).Finite → (fiber A b).Nonempty →
        UniformOutput fairBits e.sample (fiber A b) ∧
          fairBits {ω | e.sample ω = none} = 0 ∧
          ∫⁻ ω, e.sampleCost ω ∂fairBits ≤ ((C_samp * inputLen b : ℕ) : ℝ≥0∞)) ∧
      ∫⁻ ω, Bounded.totalTime e ω ∂fairBits ≤ ((C_time * inputLen b ^ 2 : ℕ) : ℝ≥0∞) ∧
      (e.decision ≠ .finite → ∀ ω, e.sample ω = none ∧ e.sampleCost ω = 0 ∧ e.bitsRead ω = 0) ∧
      e.decision = (rewindMainExec A b).decision ∧ e.sample = (rewindMainExec A b).sample ∧
      e.sampleCost = (rewindMainExec A b).sampleCost ∧
      e.bitsRead = (rewindMainExec A b).bitsRead := by
  obtain ⟨C_dec, hD⟩ := ordMainExec_decideCost_quadratic A
  obtain ⟨C_samp, hS⟩ := ordMainExec_sample_linear A
  obtain ⟨C_time, hT⟩ := ordMainExec_totalTime_quadratic A
  refine ⟨C_dec, C_samp, C_time, fun b => ?_⟩
  exact ⟨fun ω => ordMainExec_runs A b ω, hD b, ordMainExec_decideCost_eq_add A b,
    ordMainExec_classify A b,
    fun hf hne => ⟨ordMainExec_uniform A b hf hne, ordMainExec_halts A b hf hne, hS b hf hne⟩,
    hT b, fun h => ordMainExec_random_of_ne_finite A h, rfl, rfl, rfl, rfl⟩

/-! ## 10. One row: linear time from ordinary input on a trivial cone -/

section OneRow

variable {m : ℕ} (B : Matrix (Fin 1) (Fin m) ℤ)

/-- Trivial cone, one row: the linear converter `prepRestOneProg B` in place of the scan. -/
noncomputable def ordOneCleanPrepProg : Prog := ordCleanPrepWith B (prepRestOneProg B)

/-- Decision cost for one row: linear converter on a trivial cone, padded converter otherwise. -/
noncomputable def ordOneDecideCost (b : Fin 1 → ℤ) : ℕ :=
  if Cone.fiberTrivial B then prepRestOneTime B b + (cleanPrepTime B b - prepScanTime B b)
  else ordDecideCost B b

/-- The one-row execution from ordinary input. -/
noncomputable def ordOneExec (b : Fin 1 → ℤ) : Execution (Fin m → ℕ) :=
  { rewindMainExec B b with decideCost := ordOneDecideCost B b }

theorem ordOneExec_runs (hc : Cone.fiberTrivial B = true) (b : Fin 1 → ℤ) (ω : Stream) :
    Runs (ordOneCleanPrepProg B) (ordInput b) ω
      ⟨rest (if Partition.partitionBoxes B b ≠ [] then cleanOut B b else Bounded.stdOut B b) [],
        [], decide ((ordOneExec B b).decision ≠ .empty)⟩ 0 (ordOneExec B b).decideCost := by
  have h := (ordCleanPrepWith_runs B (prepRestOneProg_runs B b ω)).1
  show Runs _ _ _ ⟨_, _, decide ((rewindMainExec B b).decision ≠ .empty)⟩ 0 (ordOneDecideCost B b)
  rw [rewindMainExec_of_trivial hc, rewindFixedExec_bit, ordOneDecideCost, ite_eq_left hc]
  exact h

/-- On a non-trivial cone the one-row execution runs `ordAuxProg B` (quadratic bound only). -/
theorem ordOneExec_runs_aux (hc : Cone.fiberTrivial B = false) (b : Fin 1 → ℤ) (ω : Stream) :
    Runs (ordAuxProg B) (ordInput b) ω
      ⟨rest ((Main.auxStage B).out (Main.inputTape B b)) [], [],
        decide ((ordOneExec B b).decision = .infinite)⟩ 0 (ordOneExec B b).decideCost := by
  have h := (ordMainExec_runs B b ω).2 hc
  show Runs _ _ _ ⟨_, _, decide ((rewindMainExec B b).decision = .infinite)⟩ 0
    (ordOneDecideCost B b)
  rw [ordOneDecideCost, hc]
  exact h

/-- Linear decision time for one row on a trivial cone. -/
theorem ordOneExec_decideCost_le (hc : Cone.fiberTrivial B = true) (b : Fin 1 → ℤ) :
    (ordOneExec B b).decideCost ≤
      (2 * Prepare.W B + 26 + 53 + cleanPrepConst B) * inputLen b := by
  show ordOneDecideCost B b ≤ _
  rw [ordOneDecideCost, ite_eq_left hc]
  have h1 := prepRestOneTime_le B b
  have h2 := cleanPrepTime_le B b
  have hL := one_le_inputLen b
  have : cleanPrepTime B b - prepScanTime B b ≤ cleanPrepTime B b := Nat.sub_le _ _
  nlinarith

/-- **Linear-time corollary (one row, trivial cone).** From ordinary binary input, the full
statement holds: linear decision time and linear expected sampling time. -/
theorem fiberStatement_ordOneExec (hc : Cone.fiberTrivial B = true) :
    FiberStatement B (ordOneExec B) := by
  have hF := fiberStatement_rewindMainExec B
  exact
    { classify := hF.classify
      decide_linear := ⟨_, ordOneExec_decideCost_le B hc⟩
      uniform := hF.uniform
      halts := hF.halts
      sample_linear := hF.sample_linear }

/-- Expected total time `O_B(L)` from ordinary input for one row on a trivial cone. -/
theorem ordOneExec_totalTime_linear (hc : Cone.fiberTrivial B = true) :
    ∃ C : ℕ, ∀ b : Fin 1 → ℤ,
      ∫⁻ ω, Bounded.totalTime (ordOneExec B b) ω ∂fairBits ≤ ((C * inputLen b : ℕ) : ℝ≥0∞) := by
  obtain ⟨C₀, hC₀⟩ := totalTime_rewindMainExec_linear B
  let K := 2 * Prepare.W B + 26 + 53 + cleanPrepConst B
  refine ⟨K + C₀ + K, fun b => ?_⟩
  have hd : (ordOneExec B b).decideCost ≤ (rewindMainExec B b).decideCost + K * inputLen b :=
    (ordOneExec_decideCost_le B hc b).trans (Nat.le_add_left _ _)
  refine (lintegral_totalTime_le_add (e := rewindMainExec B b) (e' := ordOneExec B b) rfl hd).trans ?_
  refine (add_le_add_left (hC₀ b) _).trans ?_
  rw [← Nat.cast_add]
  exact_mod_cast (show C₀ * inputLen b + K * inputLen b ≤ (K + C₀ + K) * inputLen b by nlinarith)

end OneRow

/-! ## 11. Boundary examples -/

section Examples

/-- Nontrivial cone (`x₁ - x₂ = 0`): from ordinary input the answer is `.infinite`, through
`ordAuxProg`, with no random bits. -/
example :
    (ordMainExec !![(1 : ℤ), -1] ![0]).decision = .infinite ∧
      ∀ ω, (ordMainExec !![(1 : ℤ), -1] ![0]).bitsRead ω = 0 := by
  have hc : Cone.fiberTrivial !![(1 : ℤ), -1] = false := by decide +kernel
  have hinf : (fiber !![(1 : ℤ), -1] ![0]).Infinite :=
    (Cone.fiber_infinite_iff ⟨0, by simp [mem_fiber]⟩).2 hc
  have hd := (ordMainExec_classify !![(1 : ℤ), -1] ![0]).unique (c' := .infinite) hinf
  exact ⟨hd, fun ω =>
    (ordMainExec_random_of_ne_finite (A := !![(1 : ℤ), -1]) (by rw [hd]; decide) ω).2.2⟩

/-- Trivial cone, empty (`x₁ + x₂ = -1`): `.empty`, the deterministic phase ends in `stdOut`
with register `false`, and nothing is sampled. -/
example (ω : Stream) :
    (ordMainExec !![(1 : ℤ), 1] ![-1]).decision = .empty ∧
      Runs (ordCleanPrepProg !![(1 : ℤ), 1]) (ordInput ![-1]) ω
        ⟨rest (Bounded.stdOut !![(1 : ℤ), 1] ![-1]) [], [], false⟩ 0
        (ordMainExec !![(1 : ℤ), 1] ![-1]).decideCost ∧
      (ordMainExec !![(1 : ℤ), 1] ![-1]).sampleCost ω = 0 := by
  have hc : Cone.fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
  have hemp : fiber !![(1 : ℤ), 1] ![-1] = ∅ := by
    ext x
    simp only [mem_fiber, Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 := congrFun h 0
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h0
    omega
  have hd : (ordMainExec !![(1 : ℤ), 1] ![-1]).decision = .empty :=
    (ordMainExec_classify !![(1 : ℤ), 1] ![-1]).unique (c' := .empty) hemp
  have hb : Bornology.IsBounded (relax !![(1 : ℤ), 1] ![-1]) := Cone.isBounded_relax hc
  have hnil : Partition.partitionBoxes !![(1 : ℤ), 1] ![-1] = [] :=
    (Partition.partitionBoxes_eq_nil_iff hb).1 hemp
  have h := (ordMainExec_runs !![(1 : ℤ), 1] ![-1] ω).1 hc
  rw [hd, hnil] at h
  simp only [ne_eq, not_true_eq_false, ite_false, decide_false] at h
  exact ⟨hd, by simpa using h,
    (ordMainExec_random_of_ne_finite (A := !![(1 : ℤ), 1]) (by rw [hd]; decide) ω).2.1⟩

/-- One row, trivial cone, finite nonempty (`x₁ + x₂ = 2`): from ordinary input the one-row
execution is uniform, halts almost surely, and the whole statement holds in linear time. -/
example :
    (ordOneExec !![(1 : ℤ), 1] ![2]).decision = .finite ∧
      UniformOutput fairBits (ordOneExec !![(1 : ℤ), 1] ![2]).sample (fiber !![(1 : ℤ), 1] ![2]) ∧
      FiberStatement !![(1 : ℤ), 1] (ordOneExec !![(1 : ℤ), 1]) := by
  have hc : Cone.fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
  have hF := fiberStatement_ordOneExec !![(1 : ℤ), 1] hc
  have hf : (fiber !![(1 : ℤ), 1] ![2]).Finite := Cone.fiber_finite hc
  have hne : (fiber !![(1 : ℤ), 1] ![2]).Nonempty := ⟨![1, 1], by rw [mem_fiber]; decide⟩
  exact ⟨(hF.classify ![2]).unique (c' := .finite) ⟨hf, hne⟩, hF.uniform ![2] hf hne, hF⟩

end Examples

end LinearFiber.OrdinaryMain
