module

public import LinearFiber.EffectivePreprocessing
public import LinearFiber.EffectiveTables
public import LinearFiber.EffectiveDecision
public import LinearFiber.EffectiveCost
public import LinearFiber.EffectiveOutput
public import LinearFiber.SerialTracks
public import LinearFiber.BinaryOutput
import Mathlib.Tactic

/-!
# Integrating the generated main machine for a fixed integer matrix (one sample)

This module connects the generated decision (`EffectiveDecision`), the generated sampler and its
uniformity / computable complexity bounds (`EffectiveTables`), the measurable expected-cost bound
(`EffectiveCost`), and the cone/auxiliary facts (`EffectivePreprocessing`) into a single
fixed-matrix, one-sample machine on independent binary tapes (`MultiTape`).

* **Part 1 (Determinism & prepared-tape three-way classification).** `Exec.unique` and
  `Runs.unique` establish determinism of `MultiTape.Exec` / `MultiTape.Runs`. Using
  `EffectiveDecision.trivial_decision` and `EffectiveDecision.cone_decision`, `prepared_classify`
  proves three-way classification from the prepared tape in deterministic time
  `prefixTime A b ≤ prefixFactor A * inputLen b` with zero random draws and no sample output on
  empty or infinite fibers; on a nontrivial cone, the auxiliary nonempty bit is read as `infinite`
  and no auxiliary sampler is run.
* **Part 2 (Unified sampler guarantees on the same run).** `sampler_unified` combines
  `EffectiveTables.Execution.sampler_spec`, `EffectiveCost.expected_cost`, and
  `EffectiveTables.Execution.generated_complexity` for the same `Execution.sampler G`,
  `Execution.initial G b`, and stream `ω`, identifying their existential witnesses by
  `Cost.Runs.unique`. `handoff_unified` lifts this through `EffectiveDecision.handoff_sample` /
  `handoff_empty` on the prepared tape without running decision or sampling twice.
* **Part 3 (Compositional end-to-end machine).** `mainBank k` shares the two stack heads `(L, R)`
  directly between `SerialTracks.bank k` and `BinaryOutput.Bk`, so input preparation, decision,
  sampling, and ordinary binary output compose without copying or double execution.
  `InputStage A` and `OutputStage A` state the explicit contracts for ordinary-input preparation
  and ordinary-binary output writing. `expected_total_time_le` proves the linear
  expectation bound `(a + d * (1 + K)) * L` from prefix `≤ a L`, sample+write `≤ d (L + c)`, and
  `E c ≤ K L`. `main_composed` proves:
  1. deterministic classification prefix (local ticks and converted `MultiTape.Runs` time),
  2. empty / infinite: zero draws, existing output `o` preserved, deterministic linear time,
  3. finite nonempty: uniform law of the appended binary word `ordTuple x`, existing output `o`
     preserved, zero additional random bits, expected random bits `≤ log₂ |fiber| + bitAllowance A`,
     expected local ticks `≤ (a + d * (1 + stepFactor A)) * L`, expected converted time
     `≤ rate * (a + d * (1 + stepFactor A)) * L`, and a measurable upper bound from
     `EffectiveCost.expected_cost`.
* **Part 4 (Connecting `EffectiveOutput`).** `effectiveOutputStage A` instantiates `OutputStage A`
  with `EffectiveOutput.sample A` and `EffectiveOutput.outFactor A`, so `main_with_output` leaves
  only `InputStage A` as an explicit parameter.

All fixed data of the machine (`Cone.fiberTrivial A`, `Main.auxMat A`, `decideProg`, `sampler`,
`prefixFactor`, `stepFactor`, `bitAllowance`, `mainCode`, `mainLocalFactor`, `mainTimeFactor`) are
ordinary computable definitions depending on `A` (and the input/output stage codes), never on `b`.
-/

@[expose] public section

namespace LinearFiber.EffectiveMain

open Cost Arithmetic MultiTape BinaryOutput InputEncoding MeasureTheory
open EffectivePreprocessing EffectiveTables EffectiveTables.Selection EffectiveTables.Generation
open EffectiveTables.Execution EffectiveDecision EffectiveCost
open scoped ENNReal

/-! ## 1. Determinism of `MultiTape.Exec` and `MultiTape.Runs` -/

section Determinism

variable {B : Bank} {w : ℕ} {Q : Type} [Finite Q]

theorem exec_unique {p : Code B w Q} {s t : State B Q} {ω : Cost.Stream} {n c : ℕ}
    (h : Exec p s ω t n c) {t' : State B Q} {n' c' : ℕ} (g : Exec p s ω t' n' c') :
    t' = t ∧ n' = n ∧ c' = c := by
  induction h generalizing t' n' c' with
  | skip => cases g; exact ⟨rfl, rfl, rfl⟩
  | step => cases g; exact ⟨rfl, rfl, rfl⟩
  | draw => cases g; exact ⟨rfl, rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases g with
    | seq g₁ g₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := ih₁ g₁
      obtain ⟨rfl, rfl, rfl⟩ := ih₂ g₂
      exact ⟨rfl, rfl, rfl⟩
  | branch _ ih =>
    cases g with
    | branch g =>
      obtain ⟨rfl, rfl, rfl⟩ := ih g
      exact ⟨rfl, rfl, rfl⟩
  | done e =>
    cases g with
    | done => exact ⟨rfl, rfl, rfl⟩
    | more e' => rw [e] at e'; cases e'
  | more e _ _ ih₁ ih₂ =>
    cases g with
    | done e' => rw [e] at e'; cases e'
    | more _ g₁ g₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := ih₁ g₁
      obtain ⟨rfl, rfl, rfl⟩ := ih₂ g₂
      exact ⟨rfl, rfl, rfl⟩

theorem runs_unique {p : Code B w Q} {s t : State B Q} {ω : Cost.Stream} {n c : ℕ}
    (h : MultiTape.Runs p s ω t n c) {t' : State B Q} {n' c' : ℕ}
    (g : MultiTape.Runs p s ω t' n' c') : t' = t ∧ n' = n ∧ c' = c := by
  obtain ⟨d, hd, rfl⟩ := h
  obtain ⟨d', hd', rfl⟩ := g
  obtain ⟨rfl, rfl, rfl⟩ := exec_unique hd hd'
  exact ⟨rfl, rfl, rfl⟩

theorem rate_pos (B : Bank) (w : ℕ) : 0 < MultiTape.rate B w := by
  unfold MultiTape.rate
  omega

end Determinism

/-! ## 2. Prepared-tape three-way classification and deterministic prefix -/

section PreparedDecision

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)

/-- Linear time factor (in `inputLen b`) of the deterministic classification prefix from the
prepared tape. Computed from `A` alone. -/
def prefixFactor : ℕ :=
  if Cone.fiberTrivial A then Generation.linearFactor A + 3 else coneFactor A

/-- Deterministic step count of the classification prefix from the prepared tape. -/
def prefixTime (b : Fin k → ℤ) : ℕ :=
  if Cone.fiberTrivial A then decideTime A b else decideTime (Main.auxMat A) (auxInput A b)

theorem prefixTime_le (b : Fin k → ℤ) : prefixTime A b ≤ prefixFactor A * inputLen b := by
  unfold prefixTime prefixFactor
  cases hc : Cone.fiberTrivial A with
  | true =>
    simp only [↓reduceIte]
    exact (trivial_decision A hc).2.1 b
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (cone_decision A hc).2.1 b

/-- On a trivial cone, the fiber is empty iff `hasRow A b = false`. -/
theorem hasRow_false_iff_empty (hc : Cone.fiberTrivial A = true) (b : Fin k → ℤ) :
    hasRow A b = false ↔ fiber A b = ∅ := by
  have h := hasRow_iff A b (Cone.isBounded_relax hc)
  constructor
  · intro hf
    exact Set.not_nonempty_iff_eq_empty.1 fun hn => Bool.false_ne_true (hf ▸ h.2 hn)
  · intro he
    cases hr : hasRow A b with
    | false => rfl
    | true => exact absurd (h.1 hr) (by rw [he]; simp)

/-- On a trivial cone, the fiber is finite and nonempty iff `hasRow A b = true`. -/
theorem hasRow_true_iff_finite_nonempty (hc : Cone.fiberTrivial A = true) (b : Fin k → ℤ) :
    hasRow A b = true ↔ (fiber A b).Finite ∧ (fiber A b).Nonempty := by
  have h := hasRow_iff A b (Cone.isBounded_relax hc)
  exact ⟨fun hr => ⟨Cone.fiber_finite hc, h.1 hr⟩, fun ⟨_, hn⟩ => h.2 hn⟩

/-- On a nontrivial cone, the auxiliary nonempty bit is `true` iff the original fiber is
infinite, and `false` iff the original fiber is empty. -/
theorem cone_bit_meaning (hc : Cone.fiberTrivial A = false) (b : Fin k → ℤ) :
    (hasRow (Main.auxMat A) (auxInput A b) = true ↔ (fiber A b).Infinite) ∧
    (hasRow (Main.auxMat A) (auxInput A b) = false ↔ fiber A b = ∅) := by
  have haux : hasRow (Main.auxMat A) (auxInput A b) = true ↔ (fiber A b).Nonempty := by
    unfold auxInput
    rw [hasRow_iff _ _ (Main.isBounded_relax_auxMat A b _)]
    exact aux_nonempty_iff A b
  constructor
  · exact ⟨fun hr => infinite_of_nontrivial A hc (haux.1 hr),
      fun hinf => haux.2 hinf.nonempty⟩
  · constructor
    · intro hf
      exact Set.not_nonempty_iff_eq_empty.1 fun hn => Bool.false_ne_true (hf ▸ haux.2 hn)
    · intro he
      cases hr : hasRow (Main.auxMat A) (auxInput A b) with
      | false => rfl
      | true => exact absurd (haux.1 hr) (by rw [he]; simp)

/-- **Three-way classification from the prepared tape** (`EffectiveDecision.trivial_decision` /
`EffectiveDecision.cone_decision`).
The deterministic classification prefix runs with zero random bits in at most
`prefixFactor A * inputLen b` bit-machine steps; on a nontrivial cone only `decideProg (auxMat A)`
runs (no auxiliary sampler is invoked), and its bit is read as `infinite` when `true` and `empty`
when `false`. -/
theorem prepared_classify (b : Fin k → ℤ) :
    prefixTime A b ≤ prefixFactor A * inputLen b ∧
    (Cone.fiberTrivial A = true →
      (∀ ω, Cost.Runs (decideProg A) (Execution.initial A b) ω
        ⟨Execution.left A b, [], hasRow A b⟩ 0 (prefixTime A b)) ∧
      ClassifiesAs (fiber A b) (classOfBit true (hasRow A b)) ∧
      classify A b = classOfBit true (hasRow A b) ∧
      (fiber A b = ∅ → ∀ ω, Cost.Runs (handoff A) (Execution.initial A b) ω
        ⟨Execution.left A b, [], false⟩ 0 (prefixTime A b + 1))) ∧
    (Cone.fiberTrivial A = false →
      (∀ ω, Cost.Runs (decideProg (Main.auxMat A))
        (Execution.initial (Main.auxMat A) (auxInput A b)) ω
        ⟨Execution.left (Main.auxMat A) (auxInput A b), [],
          hasRow (Main.auxMat A) (auxInput A b)⟩ 0 (prefixTime A b)) ∧
      ClassifiesAs (fiber A b) (classOfBit false (hasRow (Main.auxMat A) (auxInput A b))) ∧
      classify A b = classOfBit false (hasRow (Main.auxMat A) (auxInput A b))) := by
  refine ⟨prefixTime_le A b, fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨hpd, _, hcl⟩ := trivial_decision A hc
    have ht : prefixTime A b = decideTime A b := by simp [prefixTime, hc]
    refine ⟨fun ω => ht ▸ hpd b [] false ω, (hcl b).1, (hcl b).2, fun he ω => ?_⟩
    rw [ht]
    exact handoff_empty A b ((hasRow_false_iff_empty A hc b).2 he) false ω
  · obtain ⟨hpd, _, hcl⟩ := cone_decision A hc
    have ht : prefixTime A b = decideTime (Main.auxMat A) (auxInput A b) := by
      simp [prefixTime, hc]
    exact ⟨fun ω => ht ▸ hpd (auxInput A b) [] false ω, (hcl b).1, (hcl b).2⟩

end PreparedDecision

/-! ## 3. Combining `sampler_spec`, `EffectiveCost.expected_cost`, and `generated_complexity` -/

section UnifiedSampler

variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ)

/-- Almost every stream produces a halting run whose decoded result lies in the fiber. -/
theorem ae_sampler_mem (b : Fin k → ℤ) (hf : (fiber G b).Finite) (hn : (fiber G b).Nonempty) :
    ∀ᵐ ω ∂fairBits, ∀ t n c,
      Cost.Runs (Execution.sampler G) (Execution.initial G b) ω t n c →
      Execution.result G t ∈ fiber G b := by
  have hall : ∀ᵐ ω ∂fairBits, ∀ x : Fin m → ℕ,
      (∃ t n c, Cost.Runs (Execution.sampler G) (Execution.initial G b) ω t n c ∧
        Execution.result G t = x) → x ∈ fiber G b := by
    rw [ae_all_iff]
    intro x
    by_cases hmem : x ∈ fiber G b
    · exact Filter.Eventually.of_forall fun _ _ => hmem
    · have h0 := (Execution.sampler_spec G b hf hn).1 x
      rw [ite_eq_right hmem] at h0
      refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) h0)
      simp only [Set.mem_ofPred_eq, Classical.not_imp] at hω
      exact hω.1
  filter_upwards [hall] with ω hω t n c hr
  exact hω (Execution.result G t) ⟨t, n, c, hr, rfl⟩

open Classical in
/-- **Unified finite-nonempty sampler theorem** combining `Execution.sampler_spec`,
`EffectiveCost.expected_cost`, and `Execution.generated_complexity` on the same
`Execution.sampler G`, `Execution.initial G b`, and stream `ω`.
Existential witnesses from the three theorems are identified by `Cost.Runs.unique`. -/
theorem sampler_unified :
    ∃ (K : ℕ) (D : ℝ), ∀ b : Fin k → ℤ, (fiber G b).Finite → (fiber G b).Nonempty →
      -- Uniformity on `fiber G b` (`Execution.sampler_spec`)
      (∀ x, fairBits {ω | ∃ t n c,
          Cost.Runs (Execution.sampler G) (Execution.initial G b) ω t n c ∧
          Execution.result G t = x} =
        if x ∈ fiber G b then ((fiber G b).ncard : ℝ≥0∞)⁻¹ else 0) ∧
      -- Same almost-sure run satisfies both computable bounds (`generated_complexity`) and the
      -- measurable budget (`EffectiveCost.expected_cost`)
      ∃ (bits time Z N : (ℕ → Bool) → ℝ≥0∞), Measurable Z ∧
        (∀ᵐ ω ∂fairBits, ∃ t n c,
          Cost.Runs (Execution.sampler G) (Execution.initial G b) ω t n c ∧
          Execution.result G t ∈ fiber G b ∧
          bits ω = n ∧ time ω = c ∧ (c : ℝ≥0∞) ≤ Z ω ∧ (n : ℝ≥0∞) = N ω) ∧
        (∫⁻ ω, bits ω ∂fairBits ≤
          ENNReal.ofReal (Real.logb 2 (fiber G b).ncard + Execution.bitAllowance G)) ∧
        (∫⁻ ω, time ω ∂fairBits ≤ ((Execution.stepFactor G * inputLen b : ℕ) : ℝ≥0∞)) ∧
        (∫⁻ ω, Z ω ∂fairBits ≤ (K : ℝ≥0∞) * inputLen b) ∧
        (∫⁻ ω, N ω ∂fairBits ≤ ENNReal.ofReal (Real.logb 2 (fiber G b).ncard + D)) := by
  obtain ⟨K, D, hEC⟩ := EffectiveCost.expected_cost G
  refine ⟨K, D, fun b hf hn => ?_⟩
  obtain ⟨hUnif, _⟩ := Execution.sampler_spec G b hf hn
  obtain ⟨Z, N, hZm, hECae, hZint, hNint⟩ := hEC b hf hn
  obtain ⟨bits, time, hGCae, hBint, hTint⟩ := Execution.generated_complexity G b hf hn
  refine ⟨hUnif, bits, time, Z, N, hZm, ?_, hBint, hTint, hZint, hNint⟩
  filter_upwards [hGCae, hECae, ae_sampler_mem G b hf hn] with ω h1 h2 hmem
  obtain ⟨t₁, n₁, c₁, hr₁, hbits, htime⟩ := h1
  obtain ⟨t₂, n₂, c₂, hr₂, hcZ, hnN⟩ := h2
  obtain ⟨rfl, rfl, rfl⟩ := hr₂.unique hr₁
  exact ⟨t₁, n₁, c₁, hr₁, hmem t₁ n₁ c₁ hr₁, hbits, htime, hcZ, hnN⟩

/-- Exact characterization of runs of `EffectiveDecision.handoff G` when `hasRow G b = true`:
the decision prefix runs once, resets the register to `false`, and runs `Execution.sampler G` once.
No double execution of decision or sampling occurs. -/
theorem handoff_sample_iff (b : Fin k → ℤ) (hrow : hasRow G b = true)
    (bit : Bool) (ω : Cost.Stream) (t : Tape) (n c' : ℕ) :
    Cost.Runs (handoff G) ⟨Execution.left G b, [], bit⟩ ω t n c' ↔
      ∃ c, Cost.Runs (Execution.sampler G) (Execution.initial G b) ω t n c ∧
        c' = decideTime G b + (3 + c + 1) := by
  constructor
  · intro hr
    unfold handoff at hr
    cases hr with
    | seq hd hb =>
      have hd0 := decideProg_runs G b [] bit ω
      rw [hrow] at hd0
      obtain ⟨rfl, rfl, rfl⟩ := hd0.unique hd
      rw [TrialCost.shiftBits_zero_eq] at hb
      cases hb with
      | branch hbr =>
        dsimp only at hbr
        cases hbr with
        | seq hset hsamp =>
          obtain ⟨s, hs, hrset⟩ := reach_setBit false (Execution.left G b) [] true ω
          subst hs
          obtain ⟨rfl, rfl, rfl⟩ := hrset.unique hset
          rw [TrialCost.shiftBits_zero_eq] at hsamp
          rw [Nat.zero_add, Nat.zero_add]
          exact ⟨_, hsamp, by omega⟩
  · rintro ⟨c, hsamp, rfl⟩
    exact handoff_sample G b hrow bit hsamp

open Classical in
/-- **Prepared-tape intermediate theorem (`handoff`)**: on a trivial cone, `handoff A` runs
decision once and (when nonempty) `Execution.sampler A` once, giving uniformity, expected bits
`≤ log₂ |F| + bitAllowance A`, expected total steps `≤ (linearFactor A + 7 + stepFactor A) * L`,
and a measurable budget from `EffectiveCost.expected_cost`. -/
theorem handoff_unified (A : Matrix (Fin k) (Fin m) ℤ) (hc : Cone.fiberTrivial A = true) :
    ∃ K : ℕ, ∀ b : Fin k → ℤ,
      (fiber A b = ∅ → ∀ ω,
        Cost.Runs (handoff A) (Execution.initial A b) ω
          ⟨Execution.left A b, [], false⟩ 0 (decideTime A b + 1) ∧
        decideTime A b + 1 ≤ (Generation.linearFactor A + 4) * inputLen b) ∧
      ((fiber A b).Nonempty →
        (∀ x, fairBits {ω | ∃ t n c,
            Cost.Runs (handoff A) (Execution.initial A b) ω t n c ∧
            Execution.result A t = x} =
          if x ∈ fiber A b then ((fiber A b).ncard : ℝ≥0∞)⁻¹ else 0) ∧
        ∃ (bits time Z : (ℕ → Bool) → ℝ≥0∞), Measurable Z ∧
          (∀ᵐ ω ∂fairBits, ∃ t n c,
            Cost.Runs (handoff A) (Execution.initial A b) ω t n c ∧
            Execution.result A t ∈ fiber A b ∧
            bits ω = n ∧ time ω = c ∧ (c : ℝ≥0∞) ≤ Z ω) ∧
          (∫⁻ ω, bits ω ∂fairBits ≤
            ENNReal.ofReal (Real.logb 2 (fiber A b).ncard + Execution.bitAllowance A)) ∧
          (∫⁻ ω, time ω ∂fairBits ≤
            (((Generation.linearFactor A + 7 + Execution.stepFactor A) * inputLen b : ℕ) : ℝ≥0∞)) ∧
          (∫⁻ ω, Z ω ∂fairBits ≤
            (((Generation.linearFactor A + 7 + K) * inputLen b : ℕ) : ℝ≥0∞))) := by
  obtain ⟨K, _, hU⟩ := sampler_unified A
  refine ⟨K, fun b => ⟨fun he ω => ?_, fun hn => ?_⟩⟩
  · have hrow := (hasRow_false_iff_empty A hc b).2 he
    refine ⟨handoff_empty A b hrow false ω, ?_⟩
    have h1 := decideTime_le A b
    have hL := one_le_inputLen b
    rw [Nat.add_mul] at h1 ⊢
    omega
  · have hf : (fiber A b).Finite := Cone.fiber_finite hc
    have hrow : hasRow A b = true := (hasRow_true_iff_finite_nonempty A hc b).2 ⟨hf, hn⟩
    obtain ⟨hUnif, bits, time, Z, _, hZm, hae, hBint, hTint, hZint, _⟩ := hU b hf hn
    have hpref : decideTime A b + 4 ≤ (Generation.linearFactor A + 7) * inputLen b := by
      have h1 := decideTime_le A b
      have hL := one_le_inputLen b
      nlinarith
    refine ⟨fun x => ?_, bits, fun ω => ((decideTime A b + 4 : ℕ) : ℝ≥0∞) + time ω,
      fun ω => ((decideTime A b + 4 : ℕ) : ℝ≥0∞) + Z ω, measurable_const.add hZm, ?_,
      hBint, ?_, ?_⟩
    · rw [← hUnif x]
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, n, c', hr, hx⟩
        obtain ⟨c, hs, _⟩ := (handoff_sample_iff A b hrow false ω t n c').1 hr
        exact ⟨t, n, c, hs, hx⟩
      · rintro ⟨t, n, c, hs, hx⟩
        exact ⟨t, n, _, (handoff_sample_iff A b hrow false ω t n _).2 ⟨c, hs, rfl⟩, hx⟩
    · filter_upwards [hae] with ω ⟨t, n, c, hs, hmem, hbits, htime, hcZ, _⟩
      have heq : decideTime A b + (3 + c + 1) = (decideTime A b + 4) + c := by omega
      refine ⟨t, n, decideTime A b + (3 + c + 1),
        handoff_sample A b hrow false hs, hmem, hbits, ?_, ?_⟩
      · rw [heq, Nat.cast_add, htime]
        norm_cast
      · rw [heq, Nat.cast_add]
        exact add_le_add le_rfl hcZ
    · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      have h1 : ((decideTime A b + 4 : ℕ) : ℝ≥0∞) ≤
          (((Generation.linearFactor A + 7) * inputLen b : ℕ) : ℝ≥0∞) := by
        exact_mod_cast hpref
      refine (add_le_add h1 hTint).trans ?_
      rw [← Nat.cast_add, ← Nat.add_mul]
    · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      have h1 : ((decideTime A b + 4 : ℕ) : ℝ≥0∞) ≤
          (((Generation.linearFactor A + 7) * inputLen b : ℕ) : ℝ≥0∞) := by
        exact_mod_cast hpref
      have h2 : ∫⁻ ω, Z ω ∂fairBits ≤ ((K * inputLen b : ℕ) : ℝ≥0∞) := by
        simpa [Nat.cast_mul] using hZint
      refine (add_le_add h1 h2).trans ?_
      rw [← Nat.cast_add, ← Nat.add_mul]

end UnifiedSampler

/-! ## 4. Expectation composition arithmetic -/

section TimeArithmetic

/-- **Expectation composition lemma.** If the deterministic prefix takes `tPref ≤ a * L` local
ticks, the sample+write phase takes almost surely `tSW ω ≤ d * (L + c ω)` local ticks, and
`E[c] ≤ K * L`, then total expected local ticks are at most `(a + d * (1 + K)) * L`. -/
theorem expected_total_time_le {a d K L : ℕ} {tPref : ℕ}
    {tSW c : (ℕ → Bool) → ℝ≥0∞}
    (hPref : tPref ≤ a * L)
    (hSW : ∀ᵐ ω ∂fairBits, tSW ω ≤ (d : ℝ≥0∞) * ((L : ℝ≥0∞) + c ω))
    (hExp : ∫⁻ ω, c ω ∂fairBits ≤ ((K * L : ℕ) : ℝ≥0∞)) :
    ∫⁻ ω, (tPref : ℝ≥0∞) + tSW ω ∂fairBits ≤ (((a + d * (1 + K)) * L : ℕ) : ℝ≥0∞) := by
  have hmono : ∀ᵐ ω ∂fairBits,
      (tPref : ℝ≥0∞) + tSW ω ≤ (a * L : ℕ) + (d : ℝ≥0∞) * ((L : ℝ≥0∞) + c ω) := by
    filter_upwards [hSW] with ω hω
    exact add_le_add (by exact_mod_cast hPref) hω
  refine (lintegral_mono_ae hmono).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ (ENNReal.natCast_ne_top d),
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hExp) bot_le)).trans ?_
  norm_cast
  ring_nf
  exact le_rfl

/-- Converted (charged) time version: multiplying local ticks by `R = MultiTape.rate B w` scales
the expected bound by `R`. -/
theorem expected_converted_time_le {R a d K L : ℕ} {tPref : ℕ}
    {tSW c : (ℕ → Bool) → ℝ≥0∞}
    (hPref : tPref ≤ a * L)
    (hSW : ∀ᵐ ω ∂fairBits, tSW ω ≤ (d : ℝ≥0∞) * ((L : ℝ≥0∞) + c ω))
    (hExp : ∫⁻ ω, c ω ∂fairBits ≤ ((K * L : ℕ) : ℝ≥0∞)) :
    ∫⁻ ω, (R : ℝ≥0∞) * ((tPref : ℝ≥0∞) + tSW ω) ∂fairBits ≤
      ((R * ((a + d * (1 + K)) * L) : ℕ) : ℝ≥0∞) := by
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top R), Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (expected_total_time_le hPref hSW hExp) bot_le

end TimeArithmetic

/-! ## 5. Combined multi-tape bank and lifting -/

section CombinedBank

/-- Combined independent-head bank: `SerialTracks.bank k` (input, counter, `k` row heads, and the
shared stack heads `(L, R)`) paired with the output work tapes `A`, `B` and output tape `O`.
The stack heads `(L, R)` are shared directly across input preparation, decision, sampling, and
binary output writing. -/
abbrev mainBank (k : ℕ) : Bank :=
  .pair (SerialTracks.bank k) (.pair .one (.pair .one .one))

/-- Control state: row signs from `SerialTracks` and `BinaryOutput.Ctl` (whose `.bit` field is
shared as the bit-machine / `SerialTracks` flag bit). -/
abbrev MainCtrl (k : ℕ) := (Fin k → Bool) × Ctl

abbrev MainCode (k w : ℕ) := Code (mainBank k) w (MainCtrl k)
abbrev MainState (k : ℕ) := State (mainBank k) (MainCtrl k)

variable {k w : ℕ}

/-- Assemble a combined state from a `SerialTracks` state, `Ctl` work bits, and `(A, B, O)`. -/
def mkMain (s : SerialTracks.S k) (q : Ctl) (A B O : Head) : MainState k :=
  ((s.1.1, {q with bit := s.1.2}), (s.2, (A, (B, O))))

/-- Initial state on ordinary binary input `b` with existing output `o` on `O`. -/
def startState (b : Fin k → ℤ) (q : Ctl) (o : List Bool) : MainState k :=
  mkMain (SerialTracks.initial b) q ⟨[], []⟩ ⟨[], []⟩ ⟨o, []⟩

/-- Projection to the `SerialTracks` bank and control. -/
def projSerial (st : MainState k) : SerialTracks.S k :=
  ((st.1.1, st.1.2.bit), st.2.1)

/-- Projection to the `BinaryOutput` bank (`(L, R)` shared with `SerialTracks`, plus `A, B, O`). -/
def projOut (st : MainState k) : BinaryOutput.St :=
  (st.1.2, (st.2.1.2.2.2, st.2.2))

/-- The output head `O` of the combined machine. -/
def outHead (st : MainState k) : Head := st.2.2.2.2

/-- The decision bit in the control state. -/
def decisionBitOf (st : MainState k) : Bool := st.1.2.bit

/-- Decoded three-way classification from the fixed cone flag and the decision bit. -/
def decodeClass {m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (st : MainState k) : FiberClass :=
  classOfBit (Cone.fiberTrivial A) (decisionBitOf st)

theorem projSerial_startState (b : Fin k → ℤ) (q : Ctl) (o : List Bool) :
    projSerial (startState b q o) = SerialTracks.initial b := rfl

theorem outHead_mkMain (s : SerialTracks.S k) (q : Ctl) (A B O : Head) :
    outHead (mkMain s q A B O) = O := rfl

/-- Replace the `SerialTracks` part of a combined state, preserving `(A, B, O)` and non-bit fields
of `Ctl`. -/
def setSerial (st : MainState k) (u : SerialTracks.S k) : MainState k :=
  ((u.1.1, {st.1.2 with bit := u.1.2}), (u.2, st.2.2))

/-- Replace the `BinaryOutput` part of a combined state, preserving input/counter/row heads and
row signs. -/
def setOut (st : MainState k) (t : BinaryOutput.St) : MainState k :=
  ((st.1.1, t.1), ((st.2.1.1, st.2.1.2.1, st.2.1.2.2.1, t.2.1), t.2.2))

theorem setSerial_projSerial (st : MainState k) : setSerial st (projSerial st) = st := by
  rcases st with ⟨⟨sg, ⟨bit, sp, sq, cp, cq, c', s'⟩⟩, ⟨h1, h2⟩⟩
  rfl

theorem setOut_projOut (st : MainState k) : setOut st (projOut st) = st := by
  rcases st with ⟨⟨sg, q⟩, ⟨⟨hi, hl, hr, ⟨hL, hR⟩⟩, ⟨hA, ⟨hB, hO⟩⟩⟩⟩
  rfl

/-- Lift a `SerialTracks` program onto `mainBank k`, leaving `(A, B, O)` untouched. -/
def liftInput : SerialTracks.P k w → MainCode k w
  | .skip => .skip
  | .step δ => .step fun q v =>
      let d := δ (q.1, q.2.bit) v.1
      ((d.1.1, {q.2 with bit := d.1.2}), (d.2, (.stay, (.stay, .stay))))
  | .draw δ => .draw fun q x =>
      let d := δ (q.1, q.2.bit) x
      (d.1, {q.2 with bit := d.2})
  | .seq p r => .seq (liftInput p) (liftInput r)
  | .branch f p r => .branch (fun q v => f (q.1, q.2.bit) v.1) (liftInput p) (liftInput r)
  | .loop f p => .loop (fun q v => f (q.1, q.2.bit) v.1) (liftInput p)

theorem liftInput_exec {p : SerialTracks.P k w} {s u : SerialTracks.S k} {ω : Cost.Stream}
    {n c : ℕ} (h : Exec p s ω u n c) (st : MainState k) (hs : projSerial st = s) :
    Exec (liftInput p) st ω (setSerial st u) n c := by
  induction h generalizing st with
  | skip =>
    rw [← hs, setSerial_projSerial]
    exact .skip
  | @step s ω δ =>
    subst hs
    rw [liftInput]
    convert Exec.step using 1
    rcases st with ⟨⟨sg, q⟩, ⟨h1, ⟨hA, ⟨hB, hO⟩⟩⟩⟩
    rfl
  | @draw s ω δ =>
    subst hs
    rw [liftInput]
    convert Exec.draw using 1
    rcases st with ⟨⟨sg, q⟩, ⟨h1, h2⟩⟩
    rfl
  | seq _ _ ih₁ ih₂ =>
    refine Exec.seq (ih₁ st hs) (ih₂ (setSerial st _) rfl)
  | @branch s ω t n c p r f _ ih =>
    apply Exec.branch
    change Exec (if f (projSerial st).1 (view (SerialTracks.bank k) (projSerial st).2)
      then liftInput p else liftInput r) _ _ _ _ _
    rw [hs]
    split <;> rename_i e <;> simpa [e] using ih st hs
  | @done s ω p f e =>
    rw [← hs, setSerial_projSerial]
    apply Exec.done
    change f (projSerial st).1 (view (SerialTracks.bank k) (projSerial st).2) = false
    rw [hs]; exact e
  | @more s ω t u n m c d p f e _ _ ih₁ ih₂ =>
    refine Exec.more (by
      change f (projSerial st).1 (view (SerialTracks.bank k) (projSerial st).2) = true
      rw [hs]; exact e) (ih₁ st hs) (ih₂ (setSerial st t) rfl)

/-- Lift a `BinaryOutput.Bk` action of width 1 to `mainBank k` of width `w`. -/
def liftOutAct (k w : ℕ) (a : Bk.data (Act 1)) : (mainBank k).data (Act w) :=
  ((.stay, .stay, (fun _ => .stay), (EndToEndBank.widen w a.1.1, EndToEndBank.widen w a.1.2)),
    (EndToEndBank.widen w a.2.1, (EndToEndBank.widen w a.2.2.1, EndToEndBank.widen w a.2.2.2)))

/-- Lift a `BinaryOutput.Prg` program onto `mainBank k`, sharing `(L, R)` and `(A, B, O)` and
leaving input/counter/row heads untouched. -/
def liftOutput (k w : ℕ) : BinaryOutput.Prg → MainCode k w
  | .skip => .skip
  | .step δ => .step fun q v =>
      let d := δ q.2 (v.1.2.2.2, v.2)
      ((q.1, d.1), liftOutAct k w d.2)
  | .draw δ => .draw fun q x => (q.1, δ q.2 x)
  | .seq p r => .seq (liftOutput k w p) (liftOutput k w r)
  | .branch f p r =>
      .branch (fun q v => f q.2 (v.1.2.2.2, v.2)) (liftOutput k w p) (liftOutput k w r)
  | .loop f p =>
      .loop (fun q v => f q.2 (v.1.2.2.2, v.2)) (liftOutput k w p)

theorem liftOutput_exec {p : BinaryOutput.Prg} {s t : BinaryOutput.St} {ω : Cost.Stream}
    {n c : ℕ} (h : Exec p s ω t n c) (st : MainState k) (hs : projOut st = s) :
    Exec (liftOutput k w p) st ω (setOut st t) n c := by
  induction h generalizing st with
  | skip =>
    rw [← hs, setOut_projOut]
    exact .skip
  | @step s ω δ =>
    subst hs
    rw [liftOutput]
    convert Exec.step using 1
    rcases st with ⟨⟨sg, q⟩, ⟨⟨hi, hl, hr, ⟨hL, hR⟩⟩, ⟨hA, ⟨hB, hO⟩⟩⟩⟩
    let d := δ q ((see hL, see hR), (see hA, (see hB, see hO)))
    suffices ∀ z : Ctl × Bk.data (Act 1),
        setOut ((sg, q), ((hi, hl, hr, (hL, hR)), (hA, (hB, hO))))
          (z.1, move Bk ((hL, hR), (hA, (hB, hO))) z.2) =
        ((sg, z.1), move (mainBank k) ((hi, hl, hr, (hL, hR)), (hA, (hB, hO)))
          (liftOutAct k w z.2)) from this d
    rintro ⟨q', ⟨aL, aR⟩, ⟨aA, ⟨aB, aO⟩⟩⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · funext i; rfl
      · exact Prod.ext (EndToEndBank.widen_act hL aL).symm (EndToEndBank.widen_act hR aR).symm
    · exact Prod.ext (EndToEndBank.widen_act hA aA).symm
        (Prod.ext (EndToEndBank.widen_act hB aB).symm (EndToEndBank.widen_act hO aO).symm)
  | @draw s ω δ =>
    subst hs
    rw [liftOutput]
    convert Exec.draw using 1
    rcases st with ⟨⟨sg, q⟩, ⟨⟨hi, hl, hr, ⟨hL, hR⟩⟩, ⟨hA, ⟨hB, hO⟩⟩⟩⟩
    rfl
  | seq _ _ ih₁ ih₂ =>
    refine Exec.seq (ih₁ st hs) (ih₂ (setOut st _) rfl)
  | @branch s ω t n c p r f _ ih =>
    apply Exec.branch
    change Exec (if f (projOut st).1 (view Bk (projOut st).2)
      then liftOutput k w p else liftOutput k w r) _ _ _ _ _
    rw [hs]
    split <;> rename_i e <;> simpa [e] using ih st hs
  | @done s ω p f e =>
    rw [← hs, setOut_projOut]
    apply Exec.done
    change f (projOut st).1 (view Bk (projOut st).2) = false
    rw [hs]; exact e
  | @more s ω t u n m c d p f e _ _ ih₁ ih₂ =>
    refine Exec.more (by
      change f (projOut st).1 (view Bk (projOut st).2) = true
      rw [hs]; exact e) (ih₁ st hs) (ih₂ (setOut st t) rfl)

/-- Lift a bit-machine `Cost.Prog` onto `mainBank k` via `MultiTape.compile` and
`BinaryOutput.liftC`. Keeps input/counter/row heads and `(A, B, O)` untouched. -/
def liftProg (k w : ℕ) (p : Cost.Prog) : MainCode k w :=
  liftOutput k w (liftC (compile p))

theorem liftProg_exec {p : Cost.Prog} {s t : Tape} {ω : Cost.Stream} {n c : ℕ}
    (h : Cost.Runs p s ω t n c) (st : MainState k)
    (hbit : st.1.2.bit = s.bit)
    (hst : st.2.1.2.2.2 = (⟨s.left, []⟩, ⟨s.right, []⟩)) :
    Exec (liftProg k w p) st ω
      (setOut st (BinaryOutput.mk {st.1.2 with bit := t.bit}
        ⟨t.left, []⟩ ⟨t.right, []⟩ st.2.2.1 st.2.2.2.1 st.2.2.2.2)) n c := by
  have he := liftC_exec (simulate h) st.1.2 st.2.2.1 st.2.2.2.1 st.2.2.2.2
  have hproj : projOut st =
      BinaryOutput.mk {st.1.2 with bit := s.bit}
        ⟨s.left, []⟩ ⟨s.right, []⟩ st.2.2.1 st.2.2.2.1 st.2.2.2.2 := by
    rcases st with ⟨⟨sg, ⟨bit, sp, sq, cp, cq, c', s'⟩⟩, ⟨⟨hi, hl, hr, hst'⟩, ⟨hA, ⟨hB, hO⟩⟩⟩⟩
    dsimp only at hbit hst
    subst hbit hst
    rfl
  exact liftOutput_exec he st hproj

/-- Clear only the register bit (`q.2.bit := false`) in one local tick, leaving every head
(including `L, R, A, B, O`) unchanged. -/
def clearBit (k w : ℕ) : MainCode k w :=
  .step fun q _ => ((q.1, {q.2 with bit := false}),
    ((.stay, .stay, (fun _ => .stay), (.stay, .stay)), (.stay, (.stay, .stay))))

theorem clearBit_exec (st : MainState k) (ω : Cost.Stream) :
    Exec (clearBit k w) st ω ((st.1.1, {st.1.2 with bit := false}), st.2) 0 1 := by
  rcases st with ⟨⟨sg, q⟩, ⟨⟨hi, hl, hr, ⟨hL, hR⟩⟩, ⟨hA, ⟨hB, hO⟩⟩⟩⟩
  rw [clearBit]
  convert Exec.step using 1
  refine Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))) rfl)
  funext i; rfl

/-- Ordinary binary encoding of a nonnegative integer tuple. -/
def word {m : ℕ} (x : Fin m → ℕ) : List Bool := ordTuple fun i => (x i : ℤ)

theorem word_injective {m : ℕ} : Function.Injective (word (m := m)) := by
  intro x y h
  have h' := ordTuple_injective h
  funext i
  exact_mod_cast congrFun h' i

theorem word_zero_cols (x : Fin 0 → ℕ) : word x = [] := by
  simp [word, InputEncoding.ordTuple_zero]

end CombinedBank

/-! ## 6. Explicit input/output contracts and the end-to-end machine -/

section ComposedMain

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)

/-- **Contract for ordinary binary input preparation.**
Deterministic `SerialTracks` programs determined by `A` alone that convert `SerialTracks.initial b`
into the prepared tape `Execution.initial A b` (when `fiberTrivial A = true`) or
`Execution.initial (Main.auxMat A) (auxInput A b)` (when `fiberTrivial A = false`), using zero
random bits and local ticks linear in `inputLen b`. -/
structure InputStage (A : Matrix (Fin k) (Fin m) ℤ) where
  wTriv : ℕ
  prepTriv : SerialTracks.P k wTriv
  trivFactor : ℕ
  triv_exec : Cone.fiberTrivial A = true → ∀ (b : Fin k → ℤ) (ω : Cost.Stream),
    ∃ (u : SerialTracks.S k) (d : ℕ),
      d ≤ trivFactor * inputLen b ∧
      SerialTracks.output u = encode (Execution.initial A b) ∧
      Exec prepTriv (SerialTracks.initial b) ω u 0 d
  wCone : ℕ
  prepCone : SerialTracks.P k wCone
  conePrepFactor : ℕ
  cone_exec : Cone.fiberTrivial A = false → ∀ (b : Fin k → ℤ) (ω : Cost.Stream),
    ∃ (u : SerialTracks.S k) (d : ℕ),
      d ≤ conePrepFactor * inputLen b ∧
      SerialTracks.output u = encode (Execution.initial (Main.auxMat A) (auxInput A b)) ∧
      Exec prepCone (SerialTracks.initial b) ω u 0 d

/-- Build an `InputStage` from `MultiTape.Runs` (converted-time) bounds, since `1 ≤ rate`. -/
def InputStage.ofRuns {wTriv wCone : ℕ}
    (prepTriv : SerialTracks.P k wTriv) (trivTimeFactor : ℕ)
    (htriv : Cone.fiberTrivial A = true → ∀ (b : Fin k → ℤ) (ω : Cost.Stream),
      ∃ (u : SerialTracks.S k) (t : ℕ),
        t ≤ trivTimeFactor * inputLen b ∧
        SerialTracks.output u = encode (Execution.initial A b) ∧
        MultiTape.Runs prepTriv (SerialTracks.initial b) ω u 0 t)
    (prepCone : SerialTracks.P k wCone) (coneTimeFactor : ℕ)
    (hcone : Cone.fiberTrivial A = false → ∀ (b : Fin k → ℤ) (ω : Cost.Stream),
      ∃ (u : SerialTracks.S k) (t : ℕ),
        t ≤ coneTimeFactor * inputLen b ∧
        SerialTracks.output u = encode (Execution.initial (Main.auxMat A) (auxInput A b)) ∧
        MultiTape.Runs prepCone (SerialTracks.initial b) ω u 0 t) :
    InputStage A where
  wTriv := wTriv
  prepTriv := prepTriv
  trivFactor := trivTimeFactor
  triv_exec := fun hc b ω => by
    obtain ⟨u, t, ht, hout, d, hd, rfl⟩ := htriv hc b ω
    exact ⟨u, d, (Nat.le_mul_of_pos_left d (rate_pos _ _)).trans ht, hout, hd⟩
  wCone := wCone
  prepCone := prepCone
  conePrepFactor := coneTimeFactor
  cone_exec := fun hc b ω => by
    obtain ⟨u, t, ht, hout, d, hd, rfl⟩ := hcone hc b ω
    exact ⟨u, d, (Nat.le_mul_of_pos_left d (rate_pos _ _)).trans ht, hout, hd⟩

/-- **Contract for sampling + ordinary binary output writing.**
A `BinaryOutput.Prg` program determined by `A` alone (e.g. `EffectiveOutput.sample A`) that, on
any halting run of `Execution.sampler A` from `Execution.initial A b` taking `n` random bits and
`c` bit-machine steps, runs from the prepared state with existing output `o`, preserves `o`,
appends `(word (Execution.result A t)).reverse`, leaves `r.bit = true`, draws the exact same `n`
random bits (0 extra draws), and takes at most `outFactor * (inputLen b + c)` local ticks. -/
structure OutputStage (A : Matrix (Fin k) (Fin m) ℤ) where
  prog : BinaryOutput.Prg
  outFactor : ℕ
  sample_time : ∀ (b : Fin k → ℤ), (fiber A b).Finite → (fiber A b).Nonempty →
    ∀ {ω : Cost.Stream} {t : Tape} {n c : ℕ},
      Cost.Runs (Execution.sampler A) (Execution.initial A b) ω t n c →
      ∀ (q : Ctl) (o : List Bool),
        ∃ (r : Ctl) (d : ℕ), r.bit = true ∧ d ≤ outFactor * (inputLen b + c) ∧
          Exec prog
            (BinaryOutput.mk {q with bit := false} ⟨Execution.left A b, []⟩ ⟨[], []⟩
              ⟨[], []⟩ ⟨[], []⟩ ⟨o, []⟩) ω
            (BinaryOutput.mk r ⟨t.left, []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩
              ⟨(word (Execution.result A t)).reverse ++ o, []⟩) n d

/-- Tape word width of the combined machine, determined by `A` and `I`. -/
def mainWidth (I : InputStage A) : ℕ :=
  if Cone.fiberTrivial A then I.wTriv else I.wCone

/-- Trivial-cone deterministic prefix: input preparation followed by `decideProg A`. -/
def trivialPrefix (I : InputStage A) : MainCode k I.wTriv :=
  .seq (liftInput I.prepTriv) (liftProg k I.wTriv (decideProg A))

/-- Nontrivial-cone program (deterministic prefix = whole machine; no auxiliary sampler). -/
def coneProgram (I : InputStage A) : MainCode k I.wCone :=
  .seq (liftInput I.prepCone) (liftProg k I.wCone (decideProg (Main.auxMat A)))

/-- Trivial-cone full program: prefix once, then branch on the decision bit; on `true` clear the
register bit and run `O.prog` once; on `false` stop immediately. -/
def trivialProgram (I : InputStage A) (O : OutputStage A) : MainCode k I.wTriv :=
  .seq (trivialPrefix A I)
    (.branch (fun q _ => q.2.bit) (.seq (clearBit k I.wTriv) (liftOutput k I.wTriv O.prog)) .skip)

/-- **The single fixed-matrix, one-sample machine**, branching at preprocessing time on
`Cone.fiberTrivial A`. Depends only on `A`, `I`, `O` (never on `b`). -/
def mainCode (I : InputStage A) (O : OutputStage A) : Σ w, MainCode k w :=
  if Cone.fiberTrivial A then
    ⟨I.wTriv, trivialProgram A I O⟩
  else
    ⟨I.wCone, coneProgram A I⟩

/-- Deterministic prefix local-tick factor (includes the 2 branch/clearBit ticks on the trivial
branch so `prefix + 2 ≤ prefLocalFactor * L`). Computed from `A` and `I` alone. -/
def prefLocalFactor (I : InputStage A) : ℕ :=
  if Cone.fiberTrivial A then I.trivFactor + Generation.linearFactor A + 5
  else I.conePrepFactor + coneFactor A

/-- Total expected local-tick factor `(a + d * (1 + K))` using the generated constant
`Execution.stepFactor A`. Computed from `A`, `I`, `O` alone. -/
def mainLocalFactor (I : InputStage A) (O : OutputStage A) : ℕ :=
  prefLocalFactor A I + O.outFactor * (1 + Execution.stepFactor A)

/-- Total expected converted-time factor `rate * (a + d * (1 + K))`. Computed from `A`, `I`, `O`
alone. -/
def mainTimeFactor (I : InputStage A) (O : OutputStage A) : ℕ :=
  MultiTape.rate (mainBank k) (mainCode A I O).1 * mainLocalFactor A I O

/-- Local-tick count of the unique halting run of `p` from `s` on `ω` (`⊤` if non-halting). -/
noncomputable def runTicks {w : ℕ} (p : MainCode k w) (s : MainState k) (ω : Cost.Stream) :
    ℝ≥0∞ :=
  ⨅ (t : MainState k) (n : ℕ) (ticks : ℕ) (_ : Exec p s ω t n ticks), (ticks : ℝ≥0∞)

/-- Converted (bit-operation) time of the unique halting run of `p` from `s` on `ω`. -/
noncomputable def runTime {w : ℕ} (p : MainCode k w) (s : MainState k) (ω : Cost.Stream) :
    ℝ≥0∞ :=
  ⨅ (t : MainState k) (n : ℕ) (time : ℕ) (_ : MultiTape.Runs p s ω t n time), (time : ℝ≥0∞)

/-- Random bits consumed by the unique halting run of `p` from `s` on `ω`. -/
noncomputable def runBits {w : ℕ} (p : MainCode k w) (s : MainState k) (ω : Cost.Stream) :
    ℝ≥0∞ :=
  ⨅ (t : MainState k) (n : ℕ) (time : ℕ) (_ : MultiTape.Runs p s ω t n time), (n : ℝ≥0∞)

theorem runTicks_eq {w : ℕ} {p : MainCode k w} {s t : MainState k} {ω : Cost.Stream}
    {n ticks : ℕ} (h : Exec p s ω t n ticks) : runTicks p s ω = ticks := by
  refine le_antisymm (iInf₂_le_of_le t n (iInf₂_le_of_le ticks h le_rfl)) ?_
  refine le_iInf₂ fun t' n' => le_iInf₂ fun ticks' g => ?_
  rw [(exec_unique h g).2.2]

theorem runTime_eq {w : ℕ} {p : MainCode k w} {s t : MainState k} {ω : Cost.Stream}
    {n time : ℕ} (h : MultiTape.Runs p s ω t n time) : runTime p s ω = time := by
  refine le_antisymm (iInf₂_le_of_le t n (iInf₂_le_of_le time h le_rfl)) ?_
  refine le_iInf₂ fun t' n' => le_iInf₂ fun time' g => ?_
  rw [(runs_unique h g).2.2]

theorem runBits_eq {w : ℕ} {p : MainCode k w} {s t : MainState k} {ω : Cost.Stream}
    {n time : ℕ} (h : MultiTape.Runs p s ω t n time) : runBits p s ω = n := by
  refine le_antisymm (iInf₂_le_of_le t n (iInf₂_le_of_le time h le_rfl)) ?_
  refine le_iInf₂ fun t' n' => le_iInf₂ fun time' g => ?_
  rw [(runs_unique h g).2.1]

theorem output_eq_encode {u : SerialTracks.S k} {t : Tape}
    (h : SerialTracks.output u = encode t) :
    u.1.2 = t.bit ∧ u.2.2.2.2 = (⟨t.left, []⟩, ⟨t.right, []⟩) :=
  Prod.mk.inj h

/-- **Deterministic classification prefix** on ordinary binary input `b`.
Draws zero random bits, preserves existing output `o`, sets the decision bit so `decodeClass`
gives `classify A b` (`ClassifiesAs`), and runs in `≤ prefLocalFactor * inputLen b` local ticks
(and `≤ rate * prefLocalFactor * inputLen b` converted bit-operation time). -/
theorem main_prefix_exec (I : InputStage A) (O : OutputStage A) (b : Fin k → ℤ)
    (q : Ctl) (o : List Bool) (ω : Cost.Stream) :
    (Cone.fiberTrivial A = true →
      ∃ (st : MainState k) (ticks : ℕ),
        ticks ≤ (I.trivFactor + Generation.linearFactor A + 3) * inputLen b ∧
        outHead st = ⟨o, []⟩ ∧
        st.2.2 = (⟨[], []⟩, (⟨[], []⟩, ⟨o, []⟩)) ∧
        st.2.1.2.2.2 = (⟨Execution.left A b, []⟩, ⟨[], []⟩) ∧
        st.1.2 = {q with bit := hasRow A b} ∧
        ClassifiesAs (fiber A b) (decodeClass A st) ∧
        Exec (trivialPrefix A I) (startState b q o) ω st 0 ticks ∧
        MultiTape.Runs (trivialPrefix A I) (startState b q o) ω st 0
          (MultiTape.rate (mainBank k) I.wTriv * ticks)) ∧
    (Cone.fiberTrivial A = false →
      ∃ (st : MainState k) (ticks : ℕ),
        ticks ≤ prefLocalFactor A I * inputLen b ∧
        outHead st = ⟨o, []⟩ ∧
        ClassifiesAs (fiber A b) (decodeClass A st) ∧
        Exec (mainCode A I O).2 (startState b q o) ω st 0 ticks ∧
        MultiTape.Runs (mainCode A I O).2 (startState b q o) ω st 0
          (MultiTape.rate (mainBank k) (mainCode A I O).1 * ticks)) := by
  constructor
  · intro hc
    obtain ⟨u, d₁, hd₁, hout, hprep⟩ := I.triv_exec hc b ω
    obtain ⟨hbit_u, hst_u⟩ := output_eq_encode hout
    have hp1 := liftInput_exec hprep (startState b q o) (projSerial_startState b q o)
    set st₁ := setSerial (startState b q o) u
    have hdec : Cost.Runs (decideProg A) (Execution.initial A b) (shiftBits 0 ω)
        ⟨Execution.left A b, [], hasRow A b⟩ 0 (decideTime A b) :=
      decideProg_runs A b [] false (shiftBits 0 ω)
    set st₂ : MainState k := setOut st₁
      (BinaryOutput.mk {st₁.1.2 with bit := hasRow A b}
        ⟨Execution.left A b, []⟩ ⟨[], []⟩ st₁.2.2.1 st₁.2.2.2.1 st₁.2.2.2.2)
    have hp2 : Exec (liftProg k I.wTriv (decideProg A)) st₁ (shiftBits 0 ω) st₂ 0
        (decideTime A b) :=
      liftProg_exec (k := k) (w := I.wTriv) hdec st₁ hbit_u hst_u
    have hseq : Exec (trivialPrefix A I) (startState b q o) ω st₂ 0 (d₁ + decideTime A b) :=
      Exec.seq hp1 hp2
    have hctl : st₂.1.2 = {q with bit := hasRow A b} := by
      cases q; rfl
    refine ⟨st₂, d₁ + decideTime A b, ?_, rfl, rfl, rfl, hctl, ?_, hseq, ⟨_, hseq, rfl⟩⟩
    · have h2 := decideTime_le A b
      have := Nat.add_le_add hd₁ h2
      rw [← Nat.add_mul] at this
      exact this
    · change ClassifiesAs (fiber A b) (classOfBit (Cone.fiberTrivial A) (hasRow A b))
      rw [hc]
      exact (trivial_decision A hc).2.2 b |>.1
  · intro hc
    obtain ⟨u, d₁, hd₁, hout, hprep⟩ := I.cone_exec hc b ω
    obtain ⟨hbit_u, hst_u⟩ := output_eq_encode hout
    have hp1 := liftInput_exec hprep (startState b q o) (projSerial_startState b q o)
    set st₁ := setSerial (startState b q o) u
    have hdec : Cost.Runs (decideProg (Main.auxMat A))
        (Execution.initial (Main.auxMat A) (auxInput A b)) (shiftBits 0 ω)
        ⟨Execution.left (Main.auxMat A) (auxInput A b), [],
          hasRow (Main.auxMat A) (auxInput A b)⟩ 0
        (decideTime (Main.auxMat A) (auxInput A b)) :=
      decideProg_runs (Main.auxMat A) (auxInput A b) [] false (shiftBits 0 ω)
    set st₂ : MainState k := setOut st₁
      (BinaryOutput.mk {st₁.1.2 with bit := hasRow (Main.auxMat A) (auxInput A b)}
        ⟨Execution.left (Main.auxMat A) (auxInput A b), []⟩ ⟨[], []⟩
        st₁.2.2.1 st₁.2.2.2.1 st₁.2.2.2.2)
    have hp2 : Exec (liftProg k I.wCone (decideProg (Main.auxMat A))) st₁ (shiftBits 0 ω) st₂ 0
        (decideTime (Main.auxMat A) (auxInput A b)) :=
      liftProg_exec (k := k) (w := I.wCone) hdec st₁ hbit_u hst_u
    have hseq : Exec (coneProgram A I) (startState b q o) ω st₂ 0
        (d₁ + decideTime (Main.auxMat A) (auxInput A b)) :=
      Exec.seq hp1 hp2
    have hle : d₁ + decideTime (Main.auxMat A) (auxInput A b) ≤
        prefLocalFactor A I * inputLen b := by
      have h2 := (cone_decision A hc).2.1 b
      have := Nat.add_le_add hd₁ h2
      rw [← Nat.add_mul] at this
      simpa [prefLocalFactor, hc] using this
    have hcl : ClassifiesAs (fiber A b) (decodeClass A st₂) := by
      change ClassifiesAs (fiber A b)
        (classOfBit (Cone.fiberTrivial A) (hasRow (Main.auxMat A) (auxInput A b)))
      rw [hc]
      exact (cone_decision A hc).2.2 b |>.1
    have hcode : mainCode A I O = ⟨I.wCone, coneProgram A I⟩ := by
      simp [mainCode, hc]
    refine ⟨st₂, d₁ + decideTime (Main.auxMat A) (auxInput A b), hle, rfl, hcl, ?_, ?_⟩
    · rw [hcode]; exact hseq
    · rw [hcode]; exact ⟨_, hseq, rfl⟩

/-- **Empty or infinite fiber**: zero random bits, existing output `o` preserved, deterministic
linear time (both local ticks and converted bit-operation time), and final decision bit decodes
to `empty` or `infinite`. -/
theorem main_no_sample (I : InputStage A) (O : OutputStage A) (b : Fin k → ℤ)
    (hb : fiber A b = ∅ ∨ (fiber A b).Infinite) (q : Ctl) (o : List Bool) (ω : Cost.Stream) :
    ∃ (st : MainState k) (ticks : ℕ),
      ticks ≤ prefLocalFactor A I * inputLen b ∧
      outHead st = ⟨o, []⟩ ∧
      ClassifiesAs (fiber A b) (decodeClass A st) ∧
      Exec (mainCode A I O).2 (startState b q o) ω st 0 ticks ∧
      MultiTape.Runs (mainCode A I O).2 (startState b q o) ω st 0
        (MultiTape.rate (mainBank k) (mainCode A I O).1 * ticks) := by
  cases hc : Cone.fiberTrivial A with
  | false =>
    exact (main_prefix_exec A I O b q o ω).2 hc
  | true =>
    have he : fiber A b = ∅ := by
      rcases hb with he | hinf
      · exact he
      · exact absurd (Cone.fiber_finite hc) hinf
    have hrow : hasRow A b = false := (hasRow_false_iff_empty A hc b).2 he
    obtain ⟨st, ticks, hle, hout, -, -, hctl, hcl, hpref, -⟩ :=
      (main_prefix_exec A I O b q o ω).1 hc
    have hbit : st.1.2.bit = false := by rw [hctl, hrow]
    have hbr : Exec (.branch (fun q _ => q.2.bit)
        (.seq (clearBit k I.wTriv) (liftOutput k I.wTriv O.prog)) .skip)
        st (shiftBits 0 ω) st 0 1 := by
      apply Exec.branch
      rw [hbit]
      exact .skip
    have hfull : Exec (trivialProgram A I O) (startState b q o) ω st 0 (ticks + 1) :=
      Exec.seq hpref hbr
    have hle' : ticks + 1 ≤ prefLocalFactor A I * inputLen b := by
      have hL := one_le_inputLen b
      simp only [prefLocalFactor, hc, ↓reduceIte]
      nlinarith
    have hcode : mainCode A I O = ⟨I.wTriv, trivialProgram A I O⟩ := by
      simp [mainCode, hc]
    refine ⟨st, ticks + 1, hle', hout, hcl, ?_, ?_⟩
    · rw [hcode]; exact hfull
    · rw [hcode]; exact ⟨_, hfull, rfl⟩

/-- Pointwise execution on a finite nonempty fiber, given any halting run of `Execution.sampler A`
on stream `ω`: prefix runs once, `O.prog` runs once, random bits equal `n` (zero extra draws),
existing output `o` is preserved with `word (Execution.result A t)` appended, `decodeClass` is
`finite`, and local ticks are `ticksPref + 2 + d_sw` with `ticksPref + 2 ≤ a * L` and
`d_sw ≤ O.outFactor * (L + c)`. -/
theorem main_finite_exec (I : InputStage A) (O : OutputStage A) (b : Fin k → ℤ)
    (hf : (fiber A b).Finite) (hn : (fiber A b).Nonempty)
    {ω : Cost.Stream} {t : Tape} {n c : ℕ}
    (hsamp : Cost.Runs (Execution.sampler A) (Execution.initial A b) ω t n c)
    (q : Ctl) (o : List Bool) :
    ∃ (st : MainState k) (tPref tSW : ℕ),
      tPref ≤ prefLocalFactor A I * inputLen b ∧
      tSW ≤ O.outFactor * (inputLen b + c) ∧
      decodeClass A st = .finite ∧
      outHead st = ⟨(word (Execution.result A t)).reverse ++ o, []⟩ ∧
      Exec (mainCode A I O).2 (startState b q o) ω st n (tPref + tSW) ∧
      MultiTape.Runs (mainCode A I O).2 (startState b q o) ω st n
        (MultiTape.rate (mainBank k) (mainCode A I O).1 * (tPref + tSW)) := by
  have hc : Cone.fiberTrivial A = true := by
    cases h : Cone.fiberTrivial A
    · exact absurd hf (infinite_of_nontrivial A h hn)
    · rfl
  have hrow : hasRow A b = true := (hasRow_true_iff_finite_nonempty A hc b).2 ⟨hf, hn⟩
  obtain ⟨st₁, dPref, hdPref, -, hABO, hLR, hctl, -, hpref, -⟩ :=
    (main_prefix_exec A I O b q o ω).1 hc
  have hbit₁ : st₁.1.2.bit = true := by rw [hctl, hrow]
  have hclr := clearBit_exec (k := k) (w := I.wTriv) st₁ (shiftBits 0 ω)
  set st₂ : MainState k := ((st₁.1.1, {st₁.1.2 with bit := false}), st₁.2)
  have hproj₂ : projOut st₂ =
      BinaryOutput.mk {q with bit := false} ⟨Execution.left A b, []⟩ ⟨[], []⟩
        ⟨[], []⟩ ⟨[], []⟩ ⟨o, []⟩ := by
    unfold projOut st₂
    rw [hLR, hABO, hctl]
    cases q; rfl
  obtain ⟨r, dSW, hrbit, hdSW, hout⟩ := O.sample_time b hf hn hsamp q o
  set st₃ : MainState k := setOut st₂
    (BinaryOutput.mk r ⟨t.left, []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩
      ⟨(word (Execution.result A t)).reverse ++ o, []⟩)
  have hlout : Exec (liftOutput k I.wTriv O.prog) st₂ (shiftBits 0 ω) st₃ n dSW := by
    rw [TrialCost.shiftBits_zero_eq]
    exact liftOutput_exec (k := k) (w := I.wTriv) hout st₂ hproj₂
  have hclr_out : Exec (.seq (clearBit k I.wTriv) (liftOutput k I.wTriv O.prog))
      st₁ (shiftBits 0 ω) st₃ (0 + n) (1 + dSW) :=
    Exec.seq hclr (by rw [TrialCost.shiftBits_zero_eq]; exact hlout)
  have hbr : Exec (.branch (fun q _ => q.2.bit)
      (.seq (clearBit k I.wTriv) (liftOutput k I.wTriv O.prog)) .skip)
      st₁ (shiftBits 0 ω) st₃ n (1 + dSW + 1) := by
    apply Exec.branch
    rw [hbit₁]
    simpa only [ite_true, Nat.zero_add] using hclr_out
  have hfull : Exec (trivialProgram A I O) (startState b q o) ω st₃ n
      (dPref + (1 + dSW + 1)) := by
    unfold trivialProgram
    simpa only [Nat.zero_add] using Exec.seq hpref hbr
  have hticks_eq : dPref + (1 + dSW + 1) = (dPref + 2) + dSW := by omega
  rw [hticks_eq] at hfull
  have hdPref' : dPref + 2 ≤ prefLocalFactor A I * inputLen b := by
    have hL := one_le_inputLen b
    simp only [prefLocalFactor, hc, ↓reduceIte]
    nlinarith
  have hcode : mainCode A I O = ⟨I.wTriv, trivialProgram A I O⟩ := by
    simp [mainCode, hc]
  refine ⟨st₃, dPref + 2, dSW, hdPref', hdSW, ?_, rfl, ?_, ?_⟩
  · simp [decodeClass, decisionBitOf, st₃, setOut, BinaryOutput.mk, classOfBit, hc, hrbit]
  · rw [hcode]; exact hfull
  · rw [hcode]; exact ⟨_, hfull, rfl⟩

open Classical in
/-- **Uniform law of the appended binary word** on the full machine `mainCode A I O`. -/
theorem main_uniform_law (I : InputStage A) (O : OutputStage A) (b : Fin k → ℤ)
    (hf : (fiber A b).Finite) (hn : (fiber A b).Nonempty)
    (q : Ctl) (o : List Bool) (x : Fin m → ℕ) :
    fairBits {ω | ∃ st n time,
        MultiTape.Runs (mainCode A I O).2 (startState b q o) ω st n time ∧
        outHead st = ⟨(word x).reverse ++ o, []⟩} =
      if x ∈ fiber A b then ((fiber A b).ncard : ℝ≥0∞)⁻¹ else 0 := by
  rw [← (Execution.sampler_spec A b hf hn).1 x]
  have hae : ∀ᵐ ω ∂fairBits, ∃ t n c,
      Cost.Runs (Execution.sampler A) (Execution.initial A b) ω t n c := by
    obtain ⟨_, _, _, h⟩ := Execution.sampler_spec A b hf hn
    filter_upwards [h] with ω ⟨t, n, c, hr, _⟩
    exact ⟨t, n, c, hr⟩
  apply measure_congr
  filter_upwards [hae] with ω ⟨t, n, c, hr⟩
  constructor
  · rintro ⟨st, n', time, hrun, hout⟩
    obtain ⟨st₀, tPref, tSW, -, -, -, hout₀, -, hrun₀⟩ :=
      main_finite_exec A I O b hf hn hr q o
    obtain ⟨rfl, -, -⟩ := runs_unique hrun₀ hrun
    rw [hout₀] at hout
    have heq : (word (Execution.result A t)).reverse ++ o = (word x).reverse ++ o :=
      congrArg Head.past hout
    exact ⟨t, n, c, hr, word_injective (List.reverse_injective (List.append_cancel_right heq))⟩
  · rintro ⟨t', n', c', hr', hx⟩
    obtain ⟨rfl, rfl, rfl⟩ := hr'.unique hr
    obtain ⟨st, tPref, tSW, -, -, -, hout, -, hrun⟩ :=
      main_finite_exec A I O b hf hn hr q o
    exact ⟨st, n, _, hrun, by rw [hout, hx]⟩

open Classical in
/-- **Main compositional theorem for a fixed integer matrix, one sample.**
Given the input preparation stage `I` and the output writing stage `O`,
the single machine `mainCode A I O` (with fixed computable constants `prefLocalFactor A I`,
`mainLocalFactor A I O`, `mainTimeFactor A I O`, `Execution.bitAllowance A` depending only on
`A`, `I`, `O`, never on `b`) satisfies:
1. Deterministic three-way classification prefix in `O_A(L)` local ticks and converted time
   with zero random bits and preserved existing output `o`.
2. Empty or infinite fiber: zero random bits, `o` preserved, deterministic `O_A(L)` time,
   no sample output (and no auxiliary sampler on nontrivial cones).
3. Finite nonempty fiber:
   - uniform distribution of the appended binary word `ordTuple x` over `fiber A b`,
   - expected random bits `≤ log₂ |fiber A b| + Execution.bitAllowance A` (zero extra draws),
   - expected local ticks `≤ (a + d * (1 + Execution.stepFactor A)) * inputLen b`,
   - expected converted (`MultiTape.Runs`) time
     `≤ rate * (a + d * (1 + Execution.stepFactor A)) * inputLen b`,
   - measurable time budget `Z_full` from `EffectiveCost.expected_cost` bounding converted time
     almost surely with `∫⁻ Z_full ≤ rate * (a + d * (1 + K_ec)) * inputLen b`. -/
theorem main_composed (I : InputStage A) (O : OutputStage A) :
    ∃ K_ec : ℕ, ∀ b : Fin k → ℤ,
      -- (1) Deterministic classification prefix (separate from expected total time)
      (∀ q o ω,
        (Cone.fiberTrivial A = true →
          ∃ st ticks, ticks ≤ prefLocalFactor A I * inputLen b ∧
            outHead st = ⟨o, []⟩ ∧ ClassifiesAs (fiber A b) (decodeClass A st) ∧
            Exec (trivialPrefix A I) (startState b q o) ω st 0 ticks ∧
            MultiTape.Runs (trivialPrefix A I) (startState b q o) ω st 0
              (MultiTape.rate (mainBank k) I.wTriv * ticks)) ∧
        (Cone.fiberTrivial A = false →
          ∃ st ticks, ticks ≤ prefLocalFactor A I * inputLen b ∧
            outHead st = ⟨o, []⟩ ∧ ClassifiesAs (fiber A b) (decodeClass A st) ∧
            Exec (mainCode A I O).2 (startState b q o) ω st 0 ticks ∧
            MultiTape.Runs (mainCode A I O).2 (startState b q o) ω st 0
              (MultiTape.rate (mainBank k) (mainCode A I O).1 * ticks))) ∧
      -- (2) Empty or infinite: 0 draws, output unchanged, deterministic linear time
      ((fiber A b = ∅ ∨ (fiber A b).Infinite) → ∀ q o ω,
        ∃ st ticks, ticks ≤ prefLocalFactor A I * inputLen b ∧
          outHead st = ⟨o, []⟩ ∧ ClassifiesAs (fiber A b) (decodeClass A st) ∧
          Exec (mainCode A I O).2 (startState b q o) ω st 0 ticks ∧
          MultiTape.Runs (mainCode A I O).2 (startState b q o) ω st 0
            (MultiTape.rate (mainBank k) (mainCode A I O).1 * ticks)) ∧
      -- (3) Finite nonempty: uniform binary output, expected bits, local & converted expected time
      ((fiber A b).Finite → (fiber A b).Nonempty → ∀ q o,
        (∀ x, fairBits {ω | ∃ st n time,
            MultiTape.Runs (mainCode A I O).2 (startState b q o) ω st n time ∧
            outHead st = ⟨(word x).reverse ++ o, []⟩} =
          if x ∈ fiber A b then ((fiber A b).ncard : ℝ≥0∞)⁻¹ else 0) ∧
        (∀ᵐ ω ∂fairBits, ∃ x st n ticks,
          x ∈ fiber A b ∧
          decodeClass A st = .finite ∧
          outHead st = ⟨(word x).reverse ++ o, []⟩ ∧
          Exec (mainCode A I O).2 (startState b q o) ω st n ticks ∧
          MultiTape.Runs (mainCode A I O).2 (startState b q o) ω st n
            (MultiTape.rate (mainBank k) (mainCode A I O).1 * ticks)) ∧
        (∫⁻ ω, runBits (mainCode A I O).2 (startState b q o) ω ∂fairBits ≤
          ENNReal.ofReal (Real.logb 2 (fiber A b).ncard + Execution.bitAllowance A)) ∧
        (∫⁻ ω, runTicks (mainCode A I O).2 (startState b q o) ω ∂fairBits ≤
          ((mainLocalFactor A I O * inputLen b : ℕ) : ℝ≥0∞)) ∧
        (∫⁻ ω, runTime (mainCode A I O).2 (startState b q o) ω ∂fairBits ≤
          ((mainTimeFactor A I O * inputLen b : ℕ) : ℝ≥0∞)) ∧
        ∃ Zfull : (ℕ → Bool) → ℝ≥0∞, Measurable Zfull ∧
          (∀ᵐ ω ∂fairBits,
            runTime (mainCode A I O).2 (startState b q o) ω ≤ Zfull ω) ∧
          (∫⁻ ω, Zfull ω ∂fairBits ≤
            ((MultiTape.rate (mainBank k) (mainCode A I O).1 *
              ((prefLocalFactor A I + O.outFactor * (1 + K_ec)) * inputLen b) : ℕ) : ℝ≥0∞))) := by
  obtain ⟨K_ec, _, hU⟩ := sampler_unified A
  refine ⟨K_ec, fun b => ⟨fun q o ω => ?_, fun hb q o ω => main_no_sample A I O b hb q o ω,
    fun hf hn q o => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := main_prefix_exec A I O b q o ω
    refine ⟨fun hc => ?_, h2⟩
    obtain ⟨st, ticks, hle, hout, -, -, -, hcl, hex, hrun⟩ := h1 hc
    refine ⟨st, ticks, ?_, hout, hcl, hex, hrun⟩
    have hL := one_le_inputLen b
    simp only [prefLocalFactor, hc, ↓reduceIte]
    nlinarith
  · obtain ⟨_, bits, time, Z, N, hZm, hae, hBint, hTint, hZint, _⟩ := hU b hf hn
    set R := MultiTape.rate (mainBank k) (mainCode A I O).1
    set a := prefLocalFactor A I
    set d := O.outFactor
    set L := inputLen b
    refine ⟨main_uniform_law A I O b hf hn q o, ?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards [hae] with ω ⟨t, n, c, hsamp, hmem, _, _, _, _⟩
      obtain ⟨st, tPref, tSW, _, _, hdec, hout, hex, hrun⟩ :=
        main_finite_exec A I O b hf hn hsamp q o
      exact ⟨Execution.result A t, st, n, tPref + tSW, hmem, hdec, hout, hex, hrun⟩
    · refine (lintegral_mono_ae ?_).trans hBint
      filter_upwards [hae] with ω ⟨t, n, c, hsamp, _, hbits, _, _, _⟩
      obtain ⟨st, tPref, tSW, _, _, _, _, _, hrun⟩ :=
        main_finite_exec A I O b hf hn hsamp q o
      rw [runBits_eq hrun, hbits]
    · have hle_ticks : ∀ᵐ ω ∂fairBits,
          runTicks (mainCode A I O).2 (startState b q o) ω ≤
            ((a * L : ℕ) : ℝ≥0∞) + (d : ℝ≥0∞) * ((L : ℝ≥0∞) + time ω) := by
        filter_upwards [hae] with ω ⟨t, n, c, hsamp, _, _, htime, _, _⟩
        obtain ⟨st, tPref, tSW, htP, htS, _, _, hex, _⟩ :=
          main_finite_exec A I O b hf hn hsamp q o
        rw [runTicks_eq hex, Nat.cast_add]
        refine add_le_add (by exact_mod_cast htP) ?_
        rw [htime]
        exact_mod_cast htS
      have hbound := expected_total_time_le (a := a) (d := d) (K := Execution.stepFactor A)
        (L := L) (tPref := a * L)
        (tSW := fun ω => (d : ℝ≥0∞) * ((L : ℝ≥0∞) + time ω))
        (c := time) le_rfl (Filter.Eventually.of_forall fun _ => le_rfl) hTint
      exact (lintegral_mono_ae hle_ticks).trans (by simpa [mainLocalFactor, a, d, L] using hbound)
    · have hle_time : ∀ᵐ ω ∂fairBits,
          runTime (mainCode A I O).2 (startState b q o) ω ≤
            (R : ℝ≥0∞) * (((a * L : ℕ) : ℝ≥0∞) + (d : ℝ≥0∞) * ((L : ℝ≥0∞) + time ω)) := by
        filter_upwards [hae] with ω ⟨t, n, c, hsamp, _, _, htime, _, _⟩
        obtain ⟨st, tPref, tSW, htP, htS, _, _, _, hrun⟩ :=
          main_finite_exec A I O b hf hn hsamp q o
        rw [runTime_eq hrun, Nat.cast_mul, Nat.cast_add]
        refine mul_le_mul_of_nonneg_left (add_le_add (by exact_mod_cast htP) ?_) bot_le
        rw [htime]
        exact_mod_cast htS
      have hbound := expected_converted_time_le (R := R) (a := a) (d := d)
        (K := Execution.stepFactor A) (L := L) (tPref := a * L)
        (tSW := fun ω => (d : ℝ≥0∞) * ((L : ℝ≥0∞) + time ω))
        (c := time) le_rfl (Filter.Eventually.of_forall fun _ => le_rfl) hTint
      refine (lintegral_mono_ae hle_time).trans ?_
      simpa only [mainTimeFactor, mainLocalFactor, R, a, d, L, Nat.mul_assoc] using hbound
    · refine ⟨fun ω => (R : ℝ≥0∞) * (((a * L : ℕ) : ℝ≥0∞) + (d : ℝ≥0∞) * ((L : ℝ≥0∞) + Z ω)),
        (measurable_const.add ((measurable_const.add hZm).const_mul _)).const_mul _, ?_, ?_⟩
      · filter_upwards [hae] with ω ⟨t, n, c, hsamp, _, _, _, hcZ, _⟩
        obtain ⟨st, tPref, tSW, htP, htS, _, _, _, hrun⟩ :=
          main_finite_exec A I O b hf hn hsamp q o
        rw [runTime_eq hrun, Nat.cast_mul, Nat.cast_add]
        refine mul_le_mul_of_nonneg_left (add_le_add (by exact_mod_cast htP) ?_) bot_le
        calc (tSW : ℝ≥0∞) ≤ ((d * (L + c) : ℕ) : ℝ≥0∞) := by exact_mod_cast htS
          _ = (d : ℝ≥0∞) * ((L : ℝ≥0∞) + (c : ℝ≥0∞)) := by push_cast; rfl
          _ ≤ (d : ℝ≥0∞) * ((L : ℝ≥0∞) + Z ω) :=
              mul_le_mul_of_nonneg_left (add_le_add le_rfl hcZ) bot_le
      · exact expected_converted_time_le (R := R) (a := a) (d := d) (K := K_ec) (L := L)
          (tPref := a * L) (tSW := fun ω => (d : ℝ≥0∞) * ((L : ℝ≥0∞) + Z ω)) (c := Z)
          le_rfl (Filter.Eventually.of_forall fun _ => le_rfl)
          (by simpa [Nat.cast_mul] using hZint)

/-! ## 7. Discharging the output contract via `EffectiveOutput` -/

/-- The concrete output stage from `EffectiveOutput` (`EffectiveOutput.sample A`,
`EffectiveOutput.outFactor A`), determined computably from `A` alone. -/
def effectiveOutputStage : OutputStage A where
  prog := EffectiveOutput.sample A
  outFactor := EffectiveOutput.outFactor A
  sample_time := fun b hf hn _ _ _ _ hr q o =>
    EffectiveOutput.sample_time A b hf hn hr q o

/-- The fixed-matrix, one-sample machine with `EffectiveOutput` connected: only the input
preparation stage `I` remains as an explicit parameter. Computed from `A` and `I` alone. -/
def mainCodeWithOutput (I : InputStage A) : Σ w, MainCode k w :=
  mainCode A I (effectiveOutputStage A)

open Classical in
/-- **Main theorem with `EffectiveOutput` discharged** (only `InputStage A` remains). -/
theorem main_with_output (I : InputStage A) :
    ∃ K_ec : ℕ, ∀ b : Fin k → ℤ,
      (∀ q o ω,
        (Cone.fiberTrivial A = true →
          ∃ st ticks, ticks ≤ prefLocalFactor A I * inputLen b ∧
            outHead st = ⟨o, []⟩ ∧ ClassifiesAs (fiber A b) (decodeClass A st) ∧
            Exec (trivialPrefix A I) (startState b q o) ω st 0 ticks ∧
            MultiTape.Runs (trivialPrefix A I) (startState b q o) ω st 0
              (MultiTape.rate (mainBank k) I.wTriv * ticks)) ∧
        (Cone.fiberTrivial A = false →
          ∃ st ticks, ticks ≤ prefLocalFactor A I * inputLen b ∧
            outHead st = ⟨o, []⟩ ∧ ClassifiesAs (fiber A b) (decodeClass A st) ∧
            Exec (mainCodeWithOutput A I).2 (startState b q o) ω st 0 ticks ∧
            MultiTape.Runs (mainCodeWithOutput A I).2 (startState b q o) ω st 0
              (MultiTape.rate (mainBank k) (mainCodeWithOutput A I).1 * ticks))) ∧
      ((fiber A b = ∅ ∨ (fiber A b).Infinite) → ∀ q o ω,
        ∃ st ticks, ticks ≤ prefLocalFactor A I * inputLen b ∧
          outHead st = ⟨o, []⟩ ∧ ClassifiesAs (fiber A b) (decodeClass A st) ∧
          Exec (mainCodeWithOutput A I).2 (startState b q o) ω st 0 ticks ∧
          MultiTape.Runs (mainCodeWithOutput A I).2 (startState b q o) ω st 0
            (MultiTape.rate (mainBank k) (mainCodeWithOutput A I).1 * ticks)) ∧
      ((fiber A b).Finite → (fiber A b).Nonempty → ∀ q o,
        (∀ x, fairBits {ω | ∃ st n time,
            MultiTape.Runs (mainCodeWithOutput A I).2 (startState b q o) ω st n time ∧
            outHead st = ⟨(word x).reverse ++ o, []⟩} =
          if x ∈ fiber A b then ((fiber A b).ncard : ℝ≥0∞)⁻¹ else 0) ∧
        (∀ᵐ ω ∂fairBits, ∃ x st n ticks,
          x ∈ fiber A b ∧
          decodeClass A st = .finite ∧
          outHead st = ⟨(word x).reverse ++ o, []⟩ ∧
          Exec (mainCodeWithOutput A I).2 (startState b q o) ω st n ticks ∧
          MultiTape.Runs (mainCodeWithOutput A I).2 (startState b q o) ω st n
            (MultiTape.rate (mainBank k) (mainCodeWithOutput A I).1 * ticks)) ∧
        (∫⁻ ω, runBits (mainCodeWithOutput A I).2 (startState b q o) ω ∂fairBits ≤
          ENNReal.ofReal (Real.logb 2 (fiber A b).ncard + Execution.bitAllowance A)) ∧
        (∫⁻ ω, runTicks (mainCodeWithOutput A I).2 (startState b q o) ω ∂fairBits ≤
          ((mainLocalFactor A I (effectiveOutputStage A) * inputLen b : ℕ) : ℝ≥0∞)) ∧
        (∫⁻ ω, runTime (mainCodeWithOutput A I).2 (startState b q o) ω ∂fairBits ≤
          ((mainTimeFactor A I (effectiveOutputStage A) * inputLen b : ℕ) : ℝ≥0∞)) ∧
        ∃ Zfull : (ℕ → Bool) → ℝ≥0∞, Measurable Zfull ∧
          (∀ᵐ ω ∂fairBits,
            runTime (mainCodeWithOutput A I).2 (startState b q o) ω ≤ Zfull ω) ∧
          (∫⁻ ω, Zfull ω ∂fairBits ≤
            ((MultiTape.rate (mainBank k) (mainCodeWithOutput A I).1 *
              ((prefLocalFactor A I + EffectiveOutput.outFactor A * (1 + K_ec)) * inputLen b) :
                ℕ) : ℝ≥0∞))) :=
  main_composed A I (effectiveOutputStage A)

end ComposedMain

end LinearFiber.EffectiveMain
