module

public import LinearFiber.EffectiveMain
public import LinearFiber.EffectiveInput
public import LinearFiber.EffectiveAuxInput
import Mathlib.Tactic

/-!
# End-to-end generated main machine from ordinary binary input

This module connects both ordinary-input converters (`EffectiveInput.program_runs` for trivial
cones and `EffectiveAuxInput.prep_runs` for nontrivial cones) to `EffectiveMain.main_with_output`
without modifying `EffectiveMain.lean` or re-implementing input conversion.

* **Trivial cone (`Cone.fiberTrivial A = true`).** `triv_input_runs` unpacks
  `EffectiveInput.program_runs A` once, picks the final state
  `embed (frameOf u) (encode (Execution.initial A b))` (using `AlignmentBounds.output_embed`
  to project the work stack without any extra `rhsLayout` equality), and discharges the
  `htriv` side of `InputStage.ofRuns`. `main_trivial_cone` gives a standalone corollary for
  trivial-cone matrices with no `InputStage` hypothesis.
* **Parameterized nontrivial-cone entry points.** `finalCode`, `main_of_cone`, and
  `main_of_cone_runs` take an arbitrary auxiliary-input converter `prepCone` and its
  linear-time proof `hcone` as explicit parameters.
* **Unconditional end-to-end theorem.** `mainMachine A := finalCode A (EffectiveAuxInput.prep A)`
  and `effective_main A` instantiate `main_of_cone_runs` with `EffectiveAuxInput.prep_runs A`,
  eliminating both `InputStage` and `OutputStage`.
* **No `Classical.choose` in execution code.** `trivPrefixCode`, `coneCode`, `trivFullCode`,
  and `finalCode` are ordinary computable `def`s depending only on `A` and `prepCone` (never on
  `b` and never on an existential time constant `K`). All analytical time factors (`C_pref`,
  `C_loc`, `C_time`, `C_meas`) are chosen inside the existential quantifiers of the theorems.
-/

@[expose] public section

namespace LinearFiber.EffectiveFinal

open Cost Arithmetic MultiTape BinaryOutput InputEncoding MeasureTheory
open EffectivePreprocessing EffectiveTables EffectiveTables.Selection EffectiveTables.Execution
open EffectiveDecision EffectiveMain
open AlignmentBounds (embed frameOf)
open scoped ENNReal

section EndToEnd

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)

/-! ## 1. Connecting `EffectiveInput.program_runs` (trivial-cone input side) -/

/-- Adapt `EffectiveInput.program_runs A` directly to the `htriv` form of `InputStage.ofRuns`:
the final state is `embed (frameOf u) (encode (Execution.initial A b))`, whose work stack
projects to `encode (Execution.initial A b)` by `AlignmentBounds.output_embed`. -/
theorem triv_input_runs :
    ∃ K : ℕ, ∀ (b : Fin k → ℤ) (ω : Cost.Stream),
      ∃ (u : SerialTracks.S k) (t : ℕ),
        t ≤ K * inputLen b ∧
        SerialTracks.output u = encode (Execution.initial A b) ∧
        MultiTape.Runs (EffectiveInput.program A) (SerialTracks.initial b) ω u 0 t := by
  obtain ⟨K, hK⟩ := EffectiveInput.program_runs A
  refine ⟨K, fun b ω => ?_⟩
  obtain ⟨u, T, hrun, -, hT⟩ := hK b ω
  exact ⟨embed (frameOf u) (encode (Execution.initial A b)), T, hT,
    AlignmentBounds.output_embed (frameOf u) (encode (Execution.initial A b)), hrun⟩

/-! ## 2. Fixed machine codes (no `K` or `Classical.choose` embedded in the code) -/

/-- Trivial-cone deterministic prefix: `EffectiveInput.program A` followed by `decideProg A`. -/
def trivPrefixCode : MainCode k (tapeWidth A) :=
  .seq (liftInput (EffectiveInput.program A)) (liftProg k (tapeWidth A) (decideProg A))

/-- Nontrivial-cone program: auxiliary input converter `prepCone` followed by
`decideProg (Main.auxMat A)` (no auxiliary sampler). -/
def coneCode {wCone : ℕ} (prepCone : SerialTracks.P k wCone) : MainCode k wCone :=
  .seq (liftInput prepCone) (liftProg k wCone (decideProg (Main.auxMat A)))

/-- Trivial-cone full program: deterministic prefix once, branch on the decision bit, clear the
register bit and run `EffectiveOutput.sample A` once on `true`, stop immediately on `false`. -/
def trivFullCode : MainCode k (tapeWidth A) :=
  .seq (trivPrefixCode A)
    (.branch (fun q _ => q.2.bit)
      (.seq (clearBit k (tapeWidth A))
        (liftOutput k (tapeWidth A) (EffectiveOutput.sample A)))
      .skip)

/-- The single fixed-matrix, one-sample machine on ordinary binary input.
Branches at preprocessing time on `Cone.fiberTrivial A`, and depends only on `A` and `prepCone`
(never on `b`, and never on any existential time constant `K`). -/
def finalCode {wCone : ℕ} (prepCone : SerialTracks.P k wCone) :
    Σ w, MainCode k w :=
  if Cone.fiberTrivial A then
    ⟨tapeWidth A, trivFullCode A⟩
  else
    ⟨wCone, coneCode A prepCone⟩

@[simp] theorem finalCode_of_trivial {wCone : ℕ} (prepCone : SerialTracks.P k wCone)
    (hc : Cone.fiberTrivial A = true) :
    finalCode A prepCone = ⟨tapeWidth A, trivFullCode A⟩ := by
  simp [finalCode, hc]

@[simp] theorem finalCode_of_nontrivial {wCone : ℕ} (prepCone : SerialTracks.P k wCone)
    (hc : Cone.fiberTrivial A = false) :
    finalCode A prepCone = ⟨wCone, coneCode A prepCone⟩ := by
  simp [finalCode, hc]

/-! ## 3. Ordinary-input main theorem parameterized only by the nontrivial-cone input converter -/

open Classical in
/-- **Main theorem on ordinary binary input** (no `InputStage` hypothesis).
Takes the nontrivial-cone auxiliary-input converter `prepCone` and its linear-time specification
`hcone` as explicit arguments; the trivial-cone side is discharged unconditionally by
`EffectiveInput.program_runs A`, and the output side by `EffectiveOutput`.
All analytical time constants (`C_pref`, `C_loc`, `C_time`, `C_meas`) are chosen inside the
existential quantifiers and never enter the execution code `finalCode A prepCone`. -/
theorem main_of_cone {wCone : ℕ} (prepCone : SerialTracks.P k wCone)
    (hcone : Cone.fiberTrivial A = false →
      ∃ K_cone : ℕ, ∀ (b : Fin k → ℤ) (ω : Cost.Stream),
        ∃ (u : SerialTracks.S k) (t : ℕ),
          t ≤ K_cone * inputLen b ∧
          SerialTracks.output u =
            encode (Execution.initial (Main.auxMat A) (auxInput A b)) ∧
          MultiTape.Runs prepCone (SerialTracks.initial b) ω u 0 t) :
    ∃ C_pref C_loc C_time C_meas : ℕ, ∀ b : Fin k → ℤ,
      -- (1) Deterministic three-way classification prefix
      (∀ q o ω,
        (Cone.fiberTrivial A = true →
          ∃ st ticks, ticks ≤ C_pref * inputLen b ∧
            outHead st = ⟨o, []⟩ ∧ ClassifiesAs (fiber A b) (decodeClass A st) ∧
            Exec (trivPrefixCode A) (startState b q o) ω st 0 ticks ∧
            MultiTape.Runs (trivPrefixCode A) (startState b q o) ω st 0
              (MultiTape.rate (mainBank k) (tapeWidth A) * ticks)) ∧
        (Cone.fiberTrivial A = false →
          ∃ st ticks, ticks ≤ C_pref * inputLen b ∧
            outHead st = ⟨o, []⟩ ∧ ClassifiesAs (fiber A b) (decodeClass A st) ∧
            Exec (finalCode A prepCone).2 (startState b q o) ω st 0 ticks ∧
            MultiTape.Runs (finalCode A prepCone).2 (startState b q o) ω st 0
              (MultiTape.rate (mainBank k) (finalCode A prepCone).1 * ticks))) ∧
      -- (2) Empty or infinite fiber: 0 draws, output preserved, deterministic linear time
      ((fiber A b = ∅ ∨ (fiber A b).Infinite) → ∀ q o ω,
        ∃ st ticks, ticks ≤ C_pref * inputLen b ∧
          outHead st = ⟨o, []⟩ ∧ ClassifiesAs (fiber A b) (decodeClass A st) ∧
          Exec (finalCode A prepCone).2 (startState b q o) ω st 0 ticks ∧
          MultiTape.Runs (finalCode A prepCone).2 (startState b q o) ω st 0
            (MultiTape.rate (mainBank k) (finalCode A prepCone).1 * ticks)) ∧
      -- (3) Finite nonempty fiber: uniform binary output, expected bits, linear expected time
      ((fiber A b).Finite → (fiber A b).Nonempty → ∀ q o,
        (∀ x, fairBits {ω | ∃ st n time,
            MultiTape.Runs (finalCode A prepCone).2 (startState b q o) ω st n time ∧
            outHead st = ⟨(word x).reverse ++ o, []⟩} =
          if x ∈ fiber A b then ((fiber A b).ncard : ℝ≥0∞)⁻¹ else 0) ∧
        (∀ᵐ ω ∂fairBits, ∃ x st n ticks,
          x ∈ fiber A b ∧
          decodeClass A st = .finite ∧
          outHead st = ⟨(word x).reverse ++ o, []⟩ ∧
          Exec (finalCode A prepCone).2 (startState b q o) ω st n ticks ∧
          MultiTape.Runs (finalCode A prepCone).2 (startState b q o) ω st n
            (MultiTape.rate (mainBank k) (finalCode A prepCone).1 * ticks)) ∧
        (∫⁻ ω, runBits (finalCode A prepCone).2 (startState b q o) ω ∂fairBits ≤
          ENNReal.ofReal (Real.logb 2 (fiber A b).ncard + Execution.bitAllowance A)) ∧
        (∫⁻ ω, runTicks (finalCode A prepCone).2 (startState b q o) ω ∂fairBits ≤
          ((C_loc * inputLen b : ℕ) : ℝ≥0∞)) ∧
        (∫⁻ ω, runTime (finalCode A prepCone).2 (startState b q o) ω ∂fairBits ≤
          ((C_time * inputLen b : ℕ) : ℝ≥0∞)) ∧
        ∃ Zfull : (ℕ → Bool) → ℝ≥0∞, Measurable Zfull ∧
          (∀ᵐ ω ∂fairBits,
            runTime (finalCode A prepCone).2 (startState b q o) ω ≤ Zfull ω) ∧
          (∫⁻ ω, Zfull ω ∂fairBits ≤ ((C_meas * inputLen b : ℕ) : ℝ≥0∞))) := by
  obtain ⟨K_triv, hK_triv⟩ := triv_input_runs A
  have hK_cone_ex : ∃ K_cone : ℕ, Cone.fiberTrivial A = false →
      ∀ (b : Fin k → ℤ) (ω : Cost.Stream),
        ∃ (u : SerialTracks.S k) (t : ℕ),
          t ≤ K_cone * inputLen b ∧
          SerialTracks.output u =
            encode (Execution.initial (Main.auxMat A) (auxInput A b)) ∧
          MultiTape.Runs prepCone (SerialTracks.initial b) ω u 0 t := by
    by_cases hc : Cone.fiberTrivial A = false
    · obtain ⟨K_cone, hK⟩ := hcone hc
      exact ⟨K_cone, fun _ => hK⟩
    · exact ⟨0, fun h => absurd h hc⟩
  obtain ⟨K_cone, hK_cone⟩ := hK_cone_ex
  let I : InputStage A := InputStage.ofRuns A
    (EffectiveInput.program A) K_triv (fun _ => hK_triv)
    prepCone K_cone hK_cone
  obtain ⟨K_ec, hmain⟩ := main_with_output A I
  refine ⟨prefLocalFactor A I,
    mainLocalFactor A I (effectiveOutputStage A),
    mainTimeFactor A I (effectiveOutputStage A),
    MultiTape.rate (mainBank k) (finalCode A prepCone).1 *
      (prefLocalFactor A I + EffectiveOutput.outFactor A * (1 + K_ec)),
    fun b => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hmain b
  refine ⟨h1, h2, fun hf hn q o => ?_⟩
  obtain ⟨hu, hae, hbits, hticks, htime, Zfull, hZm, hZle, hZint⟩ := h3 hf hn q o
  refine ⟨hu, hae, hbits, hticks, htime, Zfull, hZm, hZle, ?_⟩
  rw [Nat.mul_assoc]
  exact hZint

open Classical in
/-- Convenience wrapper for `main_of_cone` accepting an unguarded auxiliary-input theorem
`∃ K_cone, ∀ b ω, ...` directly. -/
theorem main_of_cone_runs {wCone : ℕ} (prepCone : SerialTracks.P k wCone)
    (hcone : ∃ K_cone : ℕ, ∀ (b : Fin k → ℤ) (ω : Cost.Stream),
      ∃ (u : SerialTracks.S k) (t : ℕ),
        t ≤ K_cone * inputLen b ∧
        SerialTracks.output u =
          encode (Execution.initial (Main.auxMat A) (auxInput A b)) ∧
        MultiTape.Runs prepCone (SerialTracks.initial b) ω u 0 t) :
    ∃ C_pref C_loc C_time C_meas : ℕ, ∀ b : Fin k → ℤ,
      (∀ q o ω,
        (Cone.fiberTrivial A = true →
          ∃ st ticks, ticks ≤ C_pref * inputLen b ∧
            outHead st = ⟨o, []⟩ ∧ ClassifiesAs (fiber A b) (decodeClass A st) ∧
            Exec (trivPrefixCode A) (startState b q o) ω st 0 ticks ∧
            MultiTape.Runs (trivPrefixCode A) (startState b q o) ω st 0
              (MultiTape.rate (mainBank k) (tapeWidth A) * ticks)) ∧
        (Cone.fiberTrivial A = false →
          ∃ st ticks, ticks ≤ C_pref * inputLen b ∧
            outHead st = ⟨o, []⟩ ∧ ClassifiesAs (fiber A b) (decodeClass A st) ∧
            Exec (finalCode A prepCone).2 (startState b q o) ω st 0 ticks ∧
            MultiTape.Runs (finalCode A prepCone).2 (startState b q o) ω st 0
              (MultiTape.rate (mainBank k) (finalCode A prepCone).1 * ticks))) ∧
      ((fiber A b = ∅ ∨ (fiber A b).Infinite) → ∀ q o ω,
        ∃ st ticks, ticks ≤ C_pref * inputLen b ∧
          outHead st = ⟨o, []⟩ ∧ ClassifiesAs (fiber A b) (decodeClass A st) ∧
          Exec (finalCode A prepCone).2 (startState b q o) ω st 0 ticks ∧
          MultiTape.Runs (finalCode A prepCone).2 (startState b q o) ω st 0
            (MultiTape.rate (mainBank k) (finalCode A prepCone).1 * ticks)) ∧
      ((fiber A b).Finite → (fiber A b).Nonempty → ∀ q o,
        (∀ x, fairBits {ω | ∃ st n time,
            MultiTape.Runs (finalCode A prepCone).2 (startState b q o) ω st n time ∧
            outHead st = ⟨(word x).reverse ++ o, []⟩} =
          if x ∈ fiber A b then ((fiber A b).ncard : ℝ≥0∞)⁻¹ else 0) ∧
        (∀ᵐ ω ∂fairBits, ∃ x st n ticks,
          x ∈ fiber A b ∧
          decodeClass A st = .finite ∧
          outHead st = ⟨(word x).reverse ++ o, []⟩ ∧
          Exec (finalCode A prepCone).2 (startState b q o) ω st n ticks ∧
          MultiTape.Runs (finalCode A prepCone).2 (startState b q o) ω st n
            (MultiTape.rate (mainBank k) (finalCode A prepCone).1 * ticks)) ∧
        (∫⁻ ω, runBits (finalCode A prepCone).2 (startState b q o) ω ∂fairBits ≤
          ENNReal.ofReal (Real.logb 2 (fiber A b).ncard + Execution.bitAllowance A)) ∧
        (∫⁻ ω, runTicks (finalCode A prepCone).2 (startState b q o) ω ∂fairBits ≤
          ((C_loc * inputLen b : ℕ) : ℝ≥0∞)) ∧
        (∫⁻ ω, runTime (finalCode A prepCone).2 (startState b q o) ω ∂fairBits ≤
          ((C_time * inputLen b : ℕ) : ℝ≥0∞)) ∧
        ∃ Zfull : (ℕ → Bool) → ℝ≥0∞, Measurable Zfull ∧
          (∀ᵐ ω ∂fairBits,
            runTime (finalCode A prepCone).2 (startState b q o) ω ≤ Zfull ω) ∧
          (∫⁻ ω, Zfull ω ∂fairBits ≤ ((C_meas * inputLen b : ℕ) : ℝ≥0∞))) :=
  main_of_cone A prepCone (fun _ => hcone)

/-! ## 4. Unconditional trivial-cone corollary (no `hcone` or `InputStage` needed) -/

open Classical in
/-- **Unconditional ordinary-input main theorem for trivial cones.**
When `Cone.fiberTrivial A = true`, the fixed machine `trivFullCode A` (with deterministic
prefix `trivPrefixCode A`) depends only on `A` and needs no auxiliary-input converter. -/
theorem main_trivial_cone (hc : Cone.fiberTrivial A = true) :
    ∃ C_pref C_loc C_time C_meas : ℕ, ∀ b : Fin k → ℤ,
      -- (1) Deterministic classification prefix
      (∀ q o ω,
        ∃ st ticks, ticks ≤ C_pref * inputLen b ∧
          outHead st = ⟨o, []⟩ ∧ ClassifiesAs (fiber A b) (decodeClass A st) ∧
          Exec (trivPrefixCode A) (startState b q o) ω st 0 ticks ∧
          MultiTape.Runs (trivPrefixCode A) (startState b q o) ω st 0
            (MultiTape.rate (mainBank k) (tapeWidth A) * ticks)) ∧
      -- (2) Empty fiber: 0 draws, output preserved, deterministic linear time
      (fiber A b = ∅ → ∀ q o ω,
        ∃ st ticks, ticks ≤ C_pref * inputLen b ∧
          outHead st = ⟨o, []⟩ ∧ ClassifiesAs (fiber A b) (decodeClass A st) ∧
          Exec (trivFullCode A) (startState b q o) ω st 0 ticks ∧
          MultiTape.Runs (trivFullCode A) (startState b q o) ω st 0
            (MultiTape.rate (mainBank k) (tapeWidth A) * ticks)) ∧
      -- (3) Nonempty (hence finite) fiber: uniform binary output, expected bits, linear time
      ((fiber A b).Nonempty → ∀ q o,
        (∀ x, fairBits {ω | ∃ st n time,
            MultiTape.Runs (trivFullCode A) (startState b q o) ω st n time ∧
            outHead st = ⟨(word x).reverse ++ o, []⟩} =
          if x ∈ fiber A b then ((fiber A b).ncard : ℝ≥0∞)⁻¹ else 0) ∧
        (∀ᵐ ω ∂fairBits, ∃ x st n ticks,
          x ∈ fiber A b ∧
          decodeClass A st = .finite ∧
          outHead st = ⟨(word x).reverse ++ o, []⟩ ∧
          Exec (trivFullCode A) (startState b q o) ω st n ticks ∧
          MultiTape.Runs (trivFullCode A) (startState b q o) ω st n
            (MultiTape.rate (mainBank k) (tapeWidth A) * ticks)) ∧
        (∫⁻ ω, runBits (trivFullCode A) (startState b q o) ω ∂fairBits ≤
          ENNReal.ofReal (Real.logb 2 (fiber A b).ncard + Execution.bitAllowance A)) ∧
        (∫⁻ ω, runTicks (trivFullCode A) (startState b q o) ω ∂fairBits ≤
          ((C_loc * inputLen b : ℕ) : ℝ≥0∞)) ∧
        (∫⁻ ω, runTime (trivFullCode A) (startState b q o) ω ∂fairBits ≤
          ((C_time * inputLen b : ℕ) : ℝ≥0∞)) ∧
        ∃ Zfull : (ℕ → Bool) → ℝ≥0∞, Measurable Zfull ∧
          (∀ᵐ ω ∂fairBits,
            runTime (trivFullCode A) (startState b q o) ω ≤ Zfull ω) ∧
          (∫⁻ ω, Zfull ω ∂fairBits ≤ ((C_meas * inputLen b : ℕ) : ℝ≥0∞))) := by
  obtain ⟨C_pref, C_loc, C_time, C_meas, h⟩ :=
    main_of_cone A (wCone := 1) (.skip : SerialTracks.P k 1) (fun hfalse => by simp [hc] at hfalse)
  refine ⟨C_pref, C_loc, C_time, C_meas, fun b => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h b
  generalize heq : finalCode A (.skip : SerialTracks.P k 1) = c at h2 h3
  have hc' : c = ⟨tapeWidth A, trivFullCode A⟩ :=
    heq.symm.trans (finalCode_of_trivial A _ hc)
  subst hc'
  refine ⟨fun q o ω => (h1 q o ω).1 hc, fun he q o ω => h2 (Or.inl he) q o ω,
    fun hn q o => h3 (Cone.fiber_finite hc) hn q o⟩

/-! ## 5. Unconditional end-to-end main theorem (both cones connected) -/

/-- The fixed-matrix, one-sample machine on ordinary binary input with both cone branches
connected (`EffectiveInput.program A` for trivial cones, `EffectiveAuxInput.prep A` for
nontrivial cones). Depends only on `A`, never on `b` or any existential time constant `K`. -/
noncomputable def mainMachine : Σ w, MainCode k w :=
  finalCode A (EffectiveAuxInput.prep A)

@[simp] theorem mainMachine_of_trivial (hc : Cone.fiberTrivial A = true) :
    mainMachine A = ⟨tapeWidth A, trivFullCode A⟩ :=
  finalCode_of_trivial A (EffectiveAuxInput.prep A) hc

@[simp] theorem mainMachine_of_nontrivial (hc : Cone.fiberTrivial A = false) :
    mainMachine A = ⟨tapeWidth (Main.auxMat A), coneCode A (EffectiveAuxInput.prep A)⟩ :=
  finalCode_of_nontrivial A (EffectiveAuxInput.prep A) hc

open Classical in
/-- **Unconditional end-to-end main theorem on ordinary binary input (fixed integer matrix,
one sample).** Neither `InputStage` nor `OutputStage` is assumed: both cone input converters
(`EffectiveInput.program` and `EffectiveAuxInput.prep`) and the output stage
(`EffectiveOutput.sample`) are connected, and all analytical time constants are chosen inside
the existential quantifiers. -/
theorem effective_main :
    ∃ C_pref C_loc C_time C_meas : ℕ, ∀ b : Fin k → ℤ,
      -- (1) Deterministic three-way classification prefix
      (∀ q o ω,
        (Cone.fiberTrivial A = true →
          ∃ st ticks, ticks ≤ C_pref * inputLen b ∧
            outHead st = ⟨o, []⟩ ∧ ClassifiesAs (fiber A b) (decodeClass A st) ∧
            Exec (trivPrefixCode A) (startState b q o) ω st 0 ticks ∧
            MultiTape.Runs (trivPrefixCode A) (startState b q o) ω st 0
              (MultiTape.rate (mainBank k) (tapeWidth A) * ticks)) ∧
        (Cone.fiberTrivial A = false →
          ∃ st ticks, ticks ≤ C_pref * inputLen b ∧
            outHead st = ⟨o, []⟩ ∧ ClassifiesAs (fiber A b) (decodeClass A st) ∧
            Exec (mainMachine A).2 (startState b q o) ω st 0 ticks ∧
            MultiTape.Runs (mainMachine A).2 (startState b q o) ω st 0
              (MultiTape.rate (mainBank k) (mainMachine A).1 * ticks))) ∧
      -- (2) Empty or infinite fiber: 0 draws, output preserved, deterministic linear time
      ((fiber A b = ∅ ∨ (fiber A b).Infinite) → ∀ q o ω,
        ∃ st ticks, ticks ≤ C_pref * inputLen b ∧
          outHead st = ⟨o, []⟩ ∧ ClassifiesAs (fiber A b) (decodeClass A st) ∧
          Exec (mainMachine A).2 (startState b q o) ω st 0 ticks ∧
          MultiTape.Runs (mainMachine A).2 (startState b q o) ω st 0
            (MultiTape.rate (mainBank k) (mainMachine A).1 * ticks)) ∧
      -- (3) Finite nonempty fiber: uniform binary output, expected bits, linear expected time
      ((fiber A b).Finite → (fiber A b).Nonempty → ∀ q o,
        (∀ x, fairBits {ω | ∃ st n time,
            MultiTape.Runs (mainMachine A).2 (startState b q o) ω st n time ∧
            outHead st = ⟨(word x).reverse ++ o, []⟩} =
          if x ∈ fiber A b then ((fiber A b).ncard : ℝ≥0∞)⁻¹ else 0) ∧
        (∀ᵐ ω ∂fairBits, ∃ x st n ticks,
          x ∈ fiber A b ∧
          decodeClass A st = .finite ∧
          outHead st = ⟨(word x).reverse ++ o, []⟩ ∧
          Exec (mainMachine A).2 (startState b q o) ω st n ticks ∧
          MultiTape.Runs (mainMachine A).2 (startState b q o) ω st n
            (MultiTape.rate (mainBank k) (mainMachine A).1 * ticks)) ∧
        (∫⁻ ω, runBits (mainMachine A).2 (startState b q o) ω ∂fairBits ≤
          ENNReal.ofReal (Real.logb 2 (fiber A b).ncard + Execution.bitAllowance A)) ∧
        (∫⁻ ω, runTicks (mainMachine A).2 (startState b q o) ω ∂fairBits ≤
          ((C_loc * inputLen b : ℕ) : ℝ≥0∞)) ∧
        (∫⁻ ω, runTime (mainMachine A).2 (startState b q o) ω ∂fairBits ≤
          ((C_time * inputLen b : ℕ) : ℝ≥0∞)) ∧
        ∃ Zfull : (ℕ → Bool) → ℝ≥0∞, Measurable Zfull ∧
          (∀ᵐ ω ∂fairBits,
            runTime (mainMachine A).2 (startState b q o) ω ≤ Zfull ω) ∧
          (∫⁻ ω, Zfull ω ∂fairBits ≤ ((C_meas * inputLen b : ℕ) : ℝ≥0∞))) :=
  main_of_cone_runs A (EffectiveAuxInput.prep A) (EffectiveAuxInput.prep_runs A)

end EndToEnd

end LinearFiber.EffectiveFinal
