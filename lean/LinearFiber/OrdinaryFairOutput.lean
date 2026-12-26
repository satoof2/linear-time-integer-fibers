module

public import LinearFiber.AlignmentBounds
public import LinearFiber.BinaryOutput

/-!
# Ordinary binary input with early rejection and ordinary binary output

Composes the linear-time independent-head converter (`LinearFiber.SerialTracks`) and the
deterministic phase of `LinearFiber.Bounded.stdProg` (trivial cone) / `LinearFiber.Main.auxProg`
(nontrivial cone) with the early-rejection sampler with restoration and ordinary binary output
(`LinearFiber.BinaryOutput.outMainExec`).

## Execution model and boundaries

* **Deterministic phase.** One fixed `SerialTracks.bank k` code per branch:
  - Trivial cone: `ordStdProg A = seq (build k (W A)) (lift (compile (stdSuffix A)))`, where
    `stdSuffix A = seq (fullPrepareStage A).prog (stdTail A)` is `Bounded.stdProg A` without its
    initial scan (and without the extra work-track reset of `AlignmentBounds.prepSuffix`).
    Starting from `SerialTracks.initial b` (holding `ordTuple b`), it reads `0` random bits,
    takes `prepConvTime A b + prepRate A * (stdTime A b - prepScanTime A b)` bank bit operations,
    preserves the remaining heads as a frame, and leaves on the two output heads
    `encode ⟨rest (stdOut A b) [], [], decide (partitionBoxes A b ≠ [])⟩`.
  - Nontrivial cone: reuses `AlignmentBounds.alignAuxProg A` (`alignAuxProg_runs`), leaving
    `encode ⟨rest ((auxStage A).out (inputTape A b)) [], [], decide (decision = .infinite)⟩`.
* **Sampling and output phase.** Literally that of `BinaryOutput.outMainExec A b` (early-rejection
  trial `outT` with restoration and ordinary binary output on the accepted attempt, restarted via
  `Execution.ofTrial`). Decision, sample, sampling cost (including output), and random bits read
  are definitionally identical to `outMainExec A b`; output cost is never added a second time.
* **Units.** `decideCost` is charged in `bank k` bit operations (`rate (bank k) w` per tick;
  `prepConvTime` / `auxConvTime` already include this rate and are not multiplied again).
  `sampleCost` counts local transitions of `BinaryOutput.Bk` (1 per two-stack bit step and 1 per
  `emit` transition, with output reservation `mainEmit ≤ emitConst A * L`). Converting `sampleCost`
  to `Bk` bit operations multiplies it by `rate Bk 1 = 101` (`ordFairOutBitTime`), kept distinct
  from the raw reservation `emitConst A * L`.
* **Hand-off.** On a trivial cone, `ordFairOutExec_accept_handoff` connects the deterministic
  terminal tape `stdOut A b` to `BinaryOutput.outT_runs_main` via `FairReset.stdFairBoxes_rest`:
  given an accepting attempt reached by the trial control (header, padding, and restart loop),
  the selected branch's `chain` starts from `rest (stdOut A b) []`, appends `ordTuple x` to the
  output tape `O`, and restores `rest (stdOut A b) []`. Compiling the trial control and restart
  loop into a single bank code is outside this module.
-/

@[expose] public section

open Matrix Set MeasureTheory
open scoped ENNReal

namespace LinearFiber.OrdinaryFairOutput

open LinearFiber.MultiTape
open LinearFiber.SerialTracks (bank Ctrl P S initial output Converts build padded)
open LinearFiber.OrdinaryMain (stdTail prepScanTime auxScanTime auxScanTime_le)
open LinearFiber.AlignmentBounds (Frame embed frameOf lift runs_replay runs_seq_lift
  alignAuxProg auxFinal prepRate auxRate prepConvTime auxConvTime prepConvTime_spec
  auxConvTime_spec alignAuxProg_runs alignRate alignConvTime alignScanTime alignConvConst
  alignConvTime_le)
open LinearFiber.Arithmetic (rest)
open LinearFiber.InputEncoding (ordTuple)
open LinearFiber.Fair (hdr padOne)
open LinearFiber.Fair.Tape (FairBox Pair rowsOf bstream)
open LinearFiber.FairIntegration (pairsOf stdFairBoxes)
open LinearFiber.FairReset (stdFairBoxes_clean stdFairBoxes_rest)
open LinearFiber.ResetMany (postCost)
open LinearFiber.BinaryOutput (Bk rate_Bk Ctl mk chain outT mainSel emitCost
  outT_runs_main outMainExec outMainExec_eq outMainExec_eq_fair outMainExec_sampleCost
  mainEmit emitConst mainEmit_le mainEmit_of_ne_finite hasStopSampler_outMainExec outMain_spec
  manyEmit manyOut_sampleCost manyEmit_le manyEmit_of_ne_finite)

/-! ## 1. Removing the initial scan from `Bounded.stdProg` -/

/-- Removing the first program of a two-step left-associated sequence `((p ; r) ; t₂)`. -/
theorem tail_of_seq₂ {p r t₂ : Cost.Prog} {s u tf : Cost.Tape} {ω : Cost.Stream}
    {a n c : ℕ} (hp : Cost.Runs p s ω u 0 a)
    (h : Cost.Runs (.seq (.seq p r) t₂) s ω tf n c) :
    Cost.Runs (.seq r t₂) u ω tf n (c - a) ∧ a ≤ c := by
  cases h with
  | seq h₁ h₂ =>
    cases h₁ with
    | seq h₀ h₀' =>
      obtain ⟨rfl, rfl, rfl⟩ := hp.unique h₀
      have h0 : shiftBits 0 ω = ω := funext fun i => by simp [shiftBits]
      rw [h0] at h₀'
      simp only [Nat.zero_add] at h₂ ⊢
      refine ⟨?_, by omega⟩
      convert Cost.Runs.seq h₀' h₂ using 1
      omega

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)

/-- The part of `Bounded.stdProg A` after its initial forward scan (without the extra
work-track reset of `AlignmentBounds.prepSuffix`). -/
noncomputable def stdSuffix : Cost.Prog :=
  .seq (Prepare.fullPrepareStage A).prog (stdTail A)

theorem stdProg_eq :
    Bounded.stdProg A =
      .seq (.seq (.scan (.step .right)) (Prepare.fullPrepareStage A).prog) (stdTail A) := rfl

/-- The terminal stack configuration of `Bounded.stdProg A`. -/
noncomputable def stdFinal (b : Fin k → ℤ) : Cost.Tape :=
  ⟨rest (Bounded.stdOut A b) [], [], decide (Partition.partitionBoxes A b ≠ [])⟩

/-- Before subtraction: the initial scan time does not exceed `Bounded.stdTime A b`. -/
theorem prepScanTime_le_stdTime (b : Fin k → ℤ) :
    prepScanTime A b ≤ Bounded.stdTime A b := by
  have h := Bounded.stdProg_runs A b Bounded.zeroStream
  rw [stdProg_eq] at h
  exact (tail_of_seq₂
    (Arithmetic.runs_toRest (InputEncoding.inputCells A b) [] false Bounded.zeroStream) h).2

/-- `stdSuffix A` runs from the at-rest layout of `inputCells A b` to `stdFinal A b` in
`stdTime A b - prepScanTime A b` bit steps with zero random bits. -/
theorem stdSuffix_runs (b : Fin k → ℤ) (ω : Cost.Stream) :
    Cost.Runs (stdSuffix A) ⟨rest (InputEncoding.inputCells A b) [], [], false⟩ ω
      (stdFinal A b) 0 (Bounded.stdTime A b - prepScanTime A b) := by
  have h := Bounded.stdProg_runs A b ω
  rw [stdProg_eq] at h
  exact (tail_of_seq₂ (Arithmetic.runs_toRest (InputEncoding.inputCells A b) [] false ω) h).1

/-! ## 2. Deterministic bank program on the trivial cone -/

/-- Trivial cone: linear independent-head converter followed by `stdSuffix A`, lifted to the
two output heads of `SerialTracks.bank k`. -/
noncomputable def ordStdProg : P k (Prepare.W A) :=
  .seq (build k (Prepare.W A)) (lift (compile (stdSuffix A)))

/-- Exact deterministic cost on `SerialTracks.bank k` from ordinary binary input. -/
noncomputable def ordFairDecideCost (b : Fin k → ℤ) : ℕ :=
  if Cone.fiberTrivial A then
    prepConvTime A b + prepRate A * (Bounded.stdTime A b - prepScanTime A b)
  else
    auxConvTime A b + auxRate A * (Main.auxTime A b - auxScanTime A b)

/-- Trivial-cone deterministic run from `SerialTracks.initial b`, preserving the converter's
remaining heads in `frameOf u` and leaving `encode (stdFinal A b)` on the two output heads. -/
theorem ordStdProg_runs_frame (b : Fin k → ℤ) (ω : Cost.Stream) :
    ∃ u, MultiTape.Runs (build k (Prepare.W A)) (initial b) ω u 0 (prepConvTime A b) ∧
      MultiTape.Runs (ordStdProg A) (initial b) ω (embed (frameOf u) (encode (stdFinal A b))) 0
        (prepConvTime A b + prepRate A * (Bounded.stdTime A b - prepScanTime A b)) := by
  obtain ⟨u, hu, he⟩ := (prepConvTime_spec A b).1
  have hu' := runs_replay hu ω
  exact ⟨u, hu', runs_seq_lift hu' he (stdSuffix_runs A b ω)⟩

/-- Terminal state and exact time of `ordStdProg A` (for reuse by downstream integration). -/
theorem ordStdProg_runs (b : Fin k → ℤ) (ω : Cost.Stream) :
    ∃ t, MultiTape.Runs (ordStdProg A) (initial b) ω t 0
        (prepConvTime A b + prepRate A * (Bounded.stdTime A b - prepScanTime A b)) ∧
      output t = encode (stdFinal A b) := by
  obtain ⟨u, _, ht⟩ := ordStdProg_runs_frame A b ω
  exact ⟨embed (frameOf u) (encode (stdFinal A b)), ht, rfl⟩

/-! ## 3. The execution `ordFairOutExec` -/

/-- **Execution from ordinary binary input with early rejection and ordinary binary output.**
`BinaryOutput.outMainExec A b` with `decideCost` replaced by `ordFairDecideCost A b`. -/
noncomputable def ordFairOutExec (b : Fin k → ℤ) : Execution (Fin m → ℕ) :=
  { outMainExec A b with decideCost := ordFairDecideCost A b }

@[simp] theorem ordFairOutExec_decision (b : Fin k → ℤ) :
    (ordFairOutExec A b).decision = (outMainExec A b).decision := rfl

@[simp] theorem ordFairOutExec_sample (b : Fin k → ℤ) :
    (ordFairOutExec A b).sample = (outMainExec A b).sample := rfl

@[simp] theorem ordFairOutExec_sampleCost (b : Fin k → ℤ) :
    (ordFairOutExec A b).sampleCost = (outMainExec A b).sampleCost := rfl

@[simp] theorem ordFairOutExec_bitsRead (b : Fin k → ℤ) :
    (ordFairOutExec A b).bitsRead = (outMainExec A b).bitsRead := rfl

@[simp] theorem ordFairOutExec_decideCost (b : Fin k → ℤ) :
    (ordFairOutExec A b).decideCost = ordFairDecideCost A b := rfl

/-- The sampling cost is literally that of `outMainExec` (`acceptMainExec` plus `mainEmit`);
the output cost is not added a second time. -/
theorem ordFairOutExec_sampleCost_eq (b : Fin k → ℤ) (ω : ℕ → Bool) :
    (ordFairOutExec A b).sampleCost ω =
      (ResetMany.acceptMainExec A b).sampleCost ω + mainEmit A b ω :=
  outMainExec_sampleCost b ω

theorem outMainExec_decideCost_eq (b : Fin k → ℤ) :
    (outMainExec A b).decideCost =
      if Cone.fiberTrivial A then Bounded.stdTime A b else Main.auxTime A b := by
  rw [(outMainExec_eq_fair b).2.1, FairIntegration.fairMainExec_decideCost_eq]
  cases hc : Cone.fiberTrivial A
  · simp [Main.mainExec_of_nontrivial hc, Main.coneExec]
  · simp [Main.mainExec_of_trivial hc, Bounded.standardFamily_decideCost]

theorem decide_outMainExec_ne_empty (hc : Cone.fiberTrivial A = true) (b : Fin k → ℤ) :
    decide ((outMainExec A b).decision ≠ .empty) = decide (Partition.partitionBoxes A b ≠ []) := by
  have hcls : ClassifiesAs (fiber A b) (outMainExec A b).decision := (outMain_spec A).1.classify b
  have hb := Cone.isBounded_relax (b := b) hc
  by_cases hne : Partition.partitionBoxes A b = []
  · have hemp : fiber A b = ∅ := (Partition.partitionBoxes_eq_nil_iff hb).2 hne
    rw [hcls.unique (c' := .empty) hemp, hne]
    rfl
  · have hfn : (fiber A b).Nonempty := Set.nonempty_iff_ne_empty.2 fun hemp =>
      hne ((Partition.partitionBoxes_eq_nil_iff hb).1 hemp)
    rw [hcls.unique (c' := .finite) ⟨Cone.fiber_finite hc, hfn⟩]
    simp [hne]

theorem decide_outMainExec_eq_infinite (hc : Cone.fiberTrivial A = false) (b : Fin k → ℤ) :
    decide ((outMainExec A b).decision = .infinite) =
      (Main.auxStage A).bit (Main.inputTape A b) := by
  rw [(outMainExec_eq_fair b).1, FairIntegration.fairMainExec_decision_eq,
    Main.mainExec_of_nontrivial hc]
  exact Main.decide_coneExec_decision b

/-- **Exact decision charge.** Decision cost plus `R · T_scan` equals the converter time plus
`R` times the placed-input decision cost of `outMainExec`. No duplicate conversion occurs. -/
theorem ordFairOutExec_decideCost_eq_add (b : Fin k → ℤ) :
    (ordFairOutExec A b).decideCost + alignRate A * alignScanTime A b =
      alignConvTime A b + alignRate A * (outMainExec A b).decideCost := by
  rw [outMainExec_decideCost_eq]
  cases hc : Cone.fiberTrivial A
  · have hle := auxScanTime_le A b
    simp only [ordFairOutExec_decideCost, ordFairDecideCost, alignRate, alignScanTime,
      alignConvTime, hc, Bool.false_eq_true, ite_false]
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hle]
  · have hle := prepScanTime_le_stdTime A b
    simp only [ordFairOutExec_decideCost, ordFairDecideCost, alignRate, alignScanTime,
      alignConvTime, hc, ite_true]
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hle]

theorem ordFairOutExec_decideCost_le_add (b : Fin k → ℤ) :
    (ordFairOutExec A b).decideCost ≤
      alignConvTime A b + alignRate A * (outMainExec A b).decideCost := by
  have := ordFairOutExec_decideCost_eq_add A b
  omega

/-- **Deterministic phase from ordinary binary input.** On a trivial cone `ordStdProg A` ends
with `stdOut A b` and the non-emptiness bit on the two output heads; on a nontrivial cone
`alignAuxProg A` ends with the auxiliary output and the infiniteness bit. -/
theorem ordFairOutExec_runs (b : Fin k → ℤ) (ω : Cost.Stream) :
    (Cone.fiberTrivial A = true →
      ∃ t, MultiTape.Runs (ordStdProg A) (initial b) ω t 0 (ordFairOutExec A b).decideCost ∧
        output t = encode
          ⟨rest (Bounded.stdOut A b) [], [],
            decide ((ordFairOutExec A b).decision ≠ .empty)⟩) ∧
    (Cone.fiberTrivial A = false →
      ∃ t, MultiTape.Runs (alignAuxProg A) (initial b) ω t 0 (ordFairOutExec A b).decideCost ∧
        output t = encode
          ⟨rest ((Main.auxStage A).out (Main.inputTape A b)) [], [],
            decide ((ordFairOutExec A b).decision = .infinite)⟩) := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [ordFairOutExec_decision, decide_outMainExec_ne_empty A hc b,
      ordFairOutExec_decideCost, ordFairDecideCost, ite_eq_left hc]
    exact ordStdProg_runs A b ω
  · rw [ordFairOutExec_decision, decide_outMainExec_eq_infinite A hc b,
      ordFairOutExec_decideCost, ordFairDecideCost, hc]
    exact alignAuxProg_runs A b ω

/-! ## 4. Linear bounds, `FiberStatement`, `FairBitSpec`, and total time -/

/-- **Linear decision time** from ordinary binary input, for every fixed matrix `A`. -/
theorem ordFairOutExec_decideCost_linear :
    ∃ C : ℕ, ∀ b : Fin k → ℤ, (ordFairOutExec A b).decideCost ≤ C * inputLen b := by
  obtain ⟨C₀, hC₀⟩ := (outMain_spec A).1.decide_linear
  refine ⟨alignConvConst A + alignRate A * C₀, fun b => ?_⟩
  have h1 := ordFairOutExec_decideCost_le_add A b
  have h2 := Nat.mul_le_mul_left (alignRate A) (hC₀ b)
  have h3 := alignConvTime_le A b
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem ordFairOutExec_classify (b : Fin k → ℤ) :
    ClassifiesAs (fiber A b) (ordFairOutExec A b).decision :=
  (outMain_spec A).1.classify b

theorem ordFairOutExec_uniform (b : Fin k → ℤ) (hf : (fiber A b).Finite)
    (hne : (fiber A b).Nonempty) :
    UniformOutput fairBits (ordFairOutExec A b).sample (fiber A b) :=
  (outMain_spec A).1.uniform b hf hne

theorem ordFairOutExec_halts (b : Fin k → ℤ) (hf : (fiber A b).Finite)
    (hne : (fiber A b).Nonempty) :
    fairBits {ω | (ordFairOutExec A b).sample ω = none} = 0 :=
  (outMain_spec A).1.halts b hf hne

theorem ordFairOutExec_random_of_ne_finite {b : Fin k → ℤ}
    (h : (ordFairOutExec A b).decision ≠ .finite) (ω : ℕ → Bool) :
    (ordFairOutExec A b).sample ω = none ∧ (ordFairOutExec A b).sampleCost ω = 0 ∧
      (ordFairOutExec A b).bitsRead ω = 0 := by
  rw [ordFairOutExec_decision] at h
  have ha : (ResetMany.acceptMainExec A b).decision ≠ .finite := by
    rw [← (outMainExec_eq (A := A) b).1]; exact h
  have hr : (FairReset.resetMainExec A b).decision ≠ .finite := by
    rw [← (ResetMany.acceptMainExec_eq (A := A) b).1]; exact ha
  have h1 := FairReset.resetMainExec_random_of_ne_finite hr ω
  have h2 := ResetMany.acceptMainExec_eq (A := A) b
  have h3 := outMainExec_eq (A := A) b
  refine ⟨?_, ?_, ?_⟩
  · rw [ordFairOutExec_sample, h3.2.2.1, h2.2.2.1]; exact h1.1
  · rw [ordFairOutExec_sampleCost, outMainExec_sampleCost,
      ResetMany.acceptMainExec_sampleCost, mainEmit_of_ne_finite h ω,
      ResetMany.mainRestore_of_ne_finite ha ω, h1.2.1]
    simp
  · rw [ordFairOutExec_bitsRead, h3.2.2.2, h2.2.2.2]; exact h1.2.2

/-- **Main specification (`FiberStatement` and `FairBitSpec`)** for `ordFairOutExec A`:
destructures `(outMain_spec A).1`, replaces only `decide_linear` with the new linear bound,
and preserves `FairBitSpec`, `sample`, and `sampleCost` by projection. -/
theorem ordFairOut_spec :
    FiberStatement A (ordFairOutExec A) ∧ FairBitSpec (fiber A) (ordFairOutExec A) := by
  obtain ⟨hS, hF⟩ := outMain_spec A
  refine ⟨?_, ?_⟩
  · exact
      { classify := hS.classify
        decide_linear := ordFairOutExec_decideCost_linear A
        uniform := hS.uniform
        halts := hS.halts
        sample_linear := hS.sample_linear }
  · exact ResetMany.fairBitSpec_of_eq hF fun b => ordFairOutExec_bitsRead A b

/-- Expected total time (`Bounded.totalTime`, summing `bank k` decision bit operations and
`Bk` local sampling/output transitions) is `O_A(L)`. -/
theorem ordFairOutExec_totalTime_linear :
    ∃ C : ℕ, ∀ b : Fin k → ℤ,
      ∫⁻ ω, Bounded.totalTime (ordFairOutExec A b) ω ∂fairBits ≤
        ((C * inputLen b : ℕ) : ℝ≥0∞) := by
  obtain ⟨C_d, hD⟩ := ordFairOutExec_decideCost_linear A
  obtain ⟨C_s, hS⟩ := (ordFairOut_spec A).1.sample_linear
  refine ⟨C_d + C_s, fun b => ?_⟩
  have hdec : ∫⁻ _ : ℕ → Bool, ((ordFairOutExec A b).decideCost : ℝ≥0∞) ∂fairBits ≤
      ((C_d * inputLen b : ℕ) : ℝ≥0∞) := by
    rw [lintegral_const, measure_univ, mul_one]
    exact_mod_cast hD b
  have hsamp : ∫⁻ ω, (ordFairOutExec A b).sampleCost ω ∂fairBits ≤
      ((C_s * inputLen b : ℕ) : ℝ≥0∞) := by
    by_cases hfin : (ordFairOutExec A b).decision = .finite
    · have hcls := ordFairOutExec_classify A b
      rw [hfin] at hcls
      exact hS b hcls.1 hcls.2
    · have h0 : ∀ ω, (ordFairOutExec A b).sampleCost ω = 0 :=
        fun ω => (ordFairOutExec_random_of_ne_finite A hfin ω).2.1
      simp [h0]
  calc ∫⁻ ω, Bounded.totalTime (ordFairOutExec A b) ω ∂fairBits
      = ∫⁻ _ : ℕ → Bool, ((ordFairOutExec A b).decideCost : ℝ≥0∞) ∂fairBits +
          ∫⁻ ω, (ordFairOutExec A b).sampleCost ω ∂fairBits :=
        lintegral_add_left measurable_const _
    _ ≤ ((C_d * inputLen b : ℕ) : ℝ≥0∞) + ((C_s * inputLen b : ℕ) : ℝ≥0∞) :=
        add_le_add hdec hsamp
    _ = (((C_d + C_s) * inputLen b : ℕ) : ℝ≥0∞) := by
        rw [Nat.add_mul, Nat.cast_add]

/-- Total bit-operation cost with explicit unit conversion: `decideCost` is already charged in
`bank k` bit operations (`rate (bank k) w` per tick), while `sampleCost` counts local transitions
of `BinaryOutput.Bk` (including `mainEmit ≤ emitConst A · L`) and is converted to `Bk` bit
operations by multiplying by `rate Bk 1 = 101`. -/
noncomputable def ordFairOutBitTime (b : Fin k → ℤ) (ω : ℕ → Bool) : ℝ≥0∞ :=
  ((ordFairOutExec A b).decideCost : ℝ≥0∞) +
    (rate Bk 1 : ℝ≥0∞) * (ordFairOutExec A b).sampleCost ω

theorem ordFairOutBitTime_eq (b : Fin k → ℤ) (ω : ℕ → Bool) :
    ordFairOutBitTime A b ω =
      ((ordFairOutExec A b).decideCost : ℝ≥0∞) +
        (rate Bk 1 : ℝ≥0∞) * ((ResetMany.acceptMainExec A b).sampleCost ω + mainEmit A b ω) := by
  rw [ordFairOutBitTime, ordFairOutExec_sampleCost_eq]

/-- Expected bit-operation total time `O_A(L)` with the `Bk` rate conversion factor
(`rate Bk 1 = 101`) kept distinct from the raw output reservation `emitConst A · L`. -/
theorem ordFairOutBitTime_linear :
    ∃ C : ℕ, ∀ b : Fin k → ℤ,
      ∫⁻ ω, ordFairOutBitTime A b ω ∂fairBits ≤ ((C * inputLen b : ℕ) : ℝ≥0∞) := by
  obtain ⟨C_d, hD⟩ := ordFairOutExec_decideCost_linear A
  obtain ⟨C_s, hS⟩ := (ordFairOut_spec A).1.sample_linear
  refine ⟨C_d + rate Bk 1 * C_s, fun b => ?_⟩
  have hdec : ∫⁻ _ : ℕ → Bool, ((ordFairOutExec A b).decideCost : ℝ≥0∞) ∂fairBits ≤
      ((C_d * inputLen b : ℕ) : ℝ≥0∞) := by
    rw [lintegral_const, measure_univ, mul_one]
    exact_mod_cast hD b
  have hsamp : ∫⁻ ω, (ordFairOutExec A b).sampleCost ω ∂fairBits ≤
      ((C_s * inputLen b : ℕ) : ℝ≥0∞) := by
    by_cases hfin : (ordFairOutExec A b).decision = .finite
    · have hcls := ordFairOutExec_classify A b
      rw [hfin] at hcls
      exact hS b hcls.1 hcls.2
    · have h0 : ∀ ω, (ordFairOutExec A b).sampleCost ω = 0 :=
        fun ω => (ordFairOutExec_random_of_ne_finite A hfin ω).2.1
      simp [h0]
  calc ∫⁻ ω, ordFairOutBitTime A b ω ∂fairBits
      = ∫⁻ _ : ℕ → Bool, ((ordFairOutExec A b).decideCost : ℝ≥0∞) ∂fairBits +
          (rate Bk 1 : ℝ≥0∞) * ∫⁻ ω, (ordFairOutExec A b).sampleCost ω ∂fairBits := by
        rw [show (fun ω => ordFairOutBitTime A b ω) =
              fun ω => ((ordFairOutExec A b).decideCost : ℝ≥0∞) +
                (rate Bk 1 : ℝ≥0∞) * (ordFairOutExec A b).sampleCost ω from rfl,
          lintegral_add_left measurable_const, lintegral_const_mul']
        exact ENNReal.natCast_ne_top _
    _ ≤ ((C_d * inputLen b : ℕ) : ℝ≥0∞) +
          (rate Bk 1 : ℝ≥0∞) * ((C_s * inputLen b : ℕ) : ℝ≥0∞) :=
        add_le_add hdec (mul_le_mul_of_nonneg_left hsamp zero_le)
    _ = (((C_d + rate Bk 1 * C_s) * inputLen b : ℕ) : ℝ≥0∞) := by
        push_cast; ring

/-- `HasStopSampler` transfers directly from `outMainExec` (decision cost does not affect the
stopping sampler). -/
theorem hasStopSampler_ordFairOutExec (b : Fin k → ℤ) :
    Many.HasStopSampler (ordFairOutExec A b) := by
  obtain ⟨S, hS⟩ := hasStopSampler_outMainExec (A := A) b
  exact ⟨S, hS.sample, hS.sampleCost, hS.bitsRead⟩

/-- **Corollary for `n` independent samples** from ordinary binary input with ordinary binary
output (`Many.manyRun (ordFairOutExec A b) n`). -/
theorem many_ordFairOut_main :
    ∃ (C : ℕ) (D : ℝ), ∀ b : Fin k → ℤ,
      (∀ n ω, (Many.manyRun (ordFairOutExec A b) n).sampleCost ω =
        (Many.manyRun (ResetMany.acceptMainExec A b) n).sampleCost ω + manyEmit A b n ω) ∧
      (∀ n ω, manyEmit A b n ω ≤ n * ((emitConst A * inputLen b : ℕ) : ℝ≥0∞)) ∧
      ((fiber A b).Finite → (fiber A b).Nonempty → ∀ n : ℕ,
        ClassifiesAs (fiber A b) (Many.manyRun (ordFairOutExec A b) n).decision ∧
        UniformOutput fairBits (Many.manyRun (ordFairOutExec A b) n).sample
          (Set.univ.pi fun _ => fiber A b) ∧
        fairBits {ω | (Many.manyRun (ordFairOutExec A b) n).sample ω = none} = 0 ∧
        ∫⁻ ω, Bounded.totalTime (Many.manyRun (ordFairOutExec A b) n) ω ∂fairBits ≤
          ((C * ((n + 1) * inputLen b) : ℕ) : ℝ≥0∞) ∧
        ∫⁻ ω, (Many.manyRun (ordFairOutExec A b) n).bitsRead ω ∂fairBits ≤
          ENNReal.ofReal (n * Real.logb 2 (fiber A b).ncard + n * D)) := by
  obtain ⟨C, D, h⟩ := Many.many_statement (hasStopSampler_ordFairOutExec (A := A))
    (ordFairOut_spec A).1 (ordFairOut_spec A).2
  refine ⟨C, D, fun b => ⟨fun n ω => ?_, manyEmit_le b, h b⟩⟩
  exact ResetMany.manyRun_sampleCost_eq (ResetMany.hasStopSampler_acceptMainExec b)
    (hasStopSampler_ordFairOutExec A b) (outMainExec_eq b).2.2.1 (outMainExec_eq b).2.2.2
    (ordFairOutExec_sampleCost_eq A b) n ω

/-! ## 5. Hand-off from deterministic `stdOut` to accepted branch output -/

/-- **Hand-off on an accepting attempt (assuming trial control reaches the attempt).**
On a trivial cone with nonempty fiber:
1. `ordStdProg A` runs from `SerialTracks.initial b` with `0` random bits in exact time
   `(ordFairOutExec A b).decideCost`, leaving `encode ⟨rest (stdOut A b) [], [], true⟩` on the
   two output heads;
2. for any accepting attempt `ω_t` of `outT (pairsOf (stdFairBoxes A b)) mainSel` selecting
   branch `p`, `FairReset.stdFairBoxes_rest` identifies `rest p.1.cs []` with `rest (stdOut A b) []`,
   and `BinaryOutput.outT_runs_main` gives an `Exec` of `chain p.1 p.2 (mainSel p.1)` starting
   from `rest (stdOut A b) []`, appending `ordTuple x` to the output tape `O`, and restoring
   `rest (stdOut A b) []` with register `false`.

Note: reaching the accepting attempt `ω_t` (header decoding, padding early-rejection, and restart
loop) is assumed at the combined-model level; compiling it into one bank code is deferred. -/
theorem ordFairOutExec_accept_handoff (hc : Cone.fiberTrivial A = true) (b : Fin k → ℤ)
    (hne : Partition.partitionBoxes A b ≠ []) (ω₀ : Cost.Stream) :
    ∃ t, MultiTape.Runs (ordStdProg A) (initial b) ω₀ t 0 (ordFairOutExec A b).decideCost ∧
      output t = encode ⟨rest (Bounded.stdOut A b) [], [], true⟩ ∧
      ∀ {ω_t : ℕ → Bool} {p : Pair m},
        let ps := pairsOf (stdFairBoxes A b)
        ps[hdr (rowsOf ps) ω_t]? = some p →
        padOne (rowsOf ps) p.row ω_t = none →
        (p.1.prog p.2).bit p.1.cs (bstream ps p ω_t) = true →
        ∀ (o : List Bool) (r : Ctl),
          ∃ x : Fin m → ℕ, (outT ps mainSel).result ω_t = some x ∧
            ∃ r' : Ctl, Exec (chain p.1 p.2 (mainSel p.1))
              (mk {r with bit := true} ⟨rest (Bounded.stdOut A b) [], []⟩
                ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨o, []⟩)
              (bstream ps p ω_t)
              (mk {r' with bit := false} ⟨rest (Bounded.stdOut A b) [], []⟩
                ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩
                ⟨(ordTuple fun i => (x i : ℤ)).reverse ++ o, []⟩)
              ((p.1.prog p.2).used p.1.cs (bstream ps p ω_t) + (0 + 0))
              ((FairReset.FairBox.rewind p.1 p.2).time p.1.cs (bstream ps p ω_t) +
                (emitCost ps mainSel ω_t + postCost ps ω_t)) := by
  obtain ⟨t, ht, he⟩ := (ordFairOutExec_runs A b ω₀).1 hc
  rw [ordFairOutExec_decision, decide_outMainExec_ne_empty A hc b, decide_eq_true hne] at he
  refine ⟨t, ht, he, fun {ω_t} {p} hp hpad hb o r => ?_⟩
  have hmem : p.1 ∈ stdFairBoxes A b := FairIntegration.mem_pairsOf (List.mem_of_getElem? hp)
  have hclean : FairReset.FairBox.Clean p.1 := stdFairBoxes_clean A hmem
  have hrest : rest p.1.cs [] = rest (Bounded.stdOut A b) [] := stdFairBoxes_rest A hmem []
  obtain ⟨x, hx, r', hexec⟩ := outT_runs_main (pairsOf (stdFairBoxes A b)) hp hpad hb hclean
    [] o true r
  rw [hrest] at hexec
  exact ⟨x, hx, r', hexec⟩

/-! ## 6. Boundary examples -/

section Examples

/-- Nontrivial cone, infinite (`x₁ - x₂ = 0`): `.infinite`, zero random bits and output cost,
`alignAuxProg` ends with register `true`, and both `FiberStatement` and `FairBitSpec` hold. -/
example (ω : Cost.Stream) :
    (ordFairOutExec !![(1 : ℤ), -1] ![0]).decision = .infinite ∧
      (ordFairOutExec !![(1 : ℤ), -1] ![0]).bitsRead ω = 0 ∧
      mainEmit !![(1 : ℤ), -1] ![0] ω = 0 ∧
      (∃ t, MultiTape.Runs (alignAuxProg !![(1 : ℤ), -1]) (initial ![0]) ω t 0
          (ordFairOutExec !![(1 : ℤ), -1] ![0]).decideCost ∧
        output t = encode
          ⟨rest ((Main.auxStage !![(1 : ℤ), -1]).out (Main.inputTape !![(1 : ℤ), -1] ![0])) [],
            [], true⟩) ∧
      FiberStatement !![(1 : ℤ), -1] (ordFairOutExec !![(1 : ℤ), -1]) ∧
      FairBitSpec (fiber !![(1 : ℤ), -1]) (ordFairOutExec !![(1 : ℤ), -1]) := by
  have hc : Cone.fiberTrivial !![(1 : ℤ), -1] = false := by decide +kernel
  have hinf : (fiber !![(1 : ℤ), -1] ![0]).Infinite :=
    (Cone.fiber_infinite_iff ⟨0, by simp [mem_fiber]⟩).2 hc
  have hd : (ordFairOutExec !![(1 : ℤ), -1] ![0]).decision = .infinite :=
    (ordFairOutExec_classify !![(1 : ℤ), -1] ![0]).unique (c' := .infinite) hinf
  have hne : (ordFairOutExec !![(1 : ℤ), -1] ![0]).decision ≠ .finite := by rw [hd]; decide
  obtain ⟨t, ht, he⟩ := (ordFairOutExec_runs !![(1 : ℤ), -1] ![0] ω).2 hc
  rw [hd] at he
  exact ⟨hd, (ordFairOutExec_random_of_ne_finite _ hne ω).2.2,
    mainEmit_of_ne_finite hne ω, ⟨t, ht, by simpa using he⟩, ordFairOut_spec _⟩

/-- Nontrivial cone, empty (`2 x₁ - 2 x₂ = 1`): `.empty`, zero random bits and output cost. -/
example (ω : Cost.Stream) :
    (ordFairOutExec !![(2 : ℤ), -2] ![1]).decision = .empty ∧
      (ordFairOutExec !![(2 : ℤ), -2] ![1]).bitsRead ω = 0 ∧
      mainEmit !![(2 : ℤ), -2] ![1] ω = 0 := by
  have hd : (ordFairOutExec !![(2 : ℤ), -2] ![1]).decision = .empty :=
    (ordFairOutExec_classify !![(2 : ℤ), -2] ![1]).unique (c' := .empty)
      Main.fiber_two_neg_two_one
  have hne : (ordFairOutExec !![(2 : ℤ), -2] ![1]).decision ≠ .finite := by rw [hd]; decide
  exact ⟨hd, (ordFairOutExec_random_of_ne_finite _ hne ω).2.2, mainEmit_of_ne_finite hne ω⟩

/-- Trivial cone, empty (`x₁ + x₂ = -1`): `.empty`, zero random bits, `ordStdProg` leaves
`stdOut` with register `false`. -/
example (ω : Cost.Stream) :
    (ordFairOutExec !![(1 : ℤ), 1] ![-1]).decision = .empty ∧
      (ordFairOutExec !![(1 : ℤ), 1] ![-1]).bitsRead ω = 0 ∧
      mainEmit !![(1 : ℤ), 1] ![-1] ω = 0 ∧
      ∃ t, MultiTape.Runs (ordStdProg !![(1 : ℤ), 1]) (initial ![-1]) ω t 0
          (ordFairOutExec !![(1 : ℤ), 1] ![-1]).decideCost ∧
        output t = encode ⟨rest (Bounded.stdOut !![(1 : ℤ), 1] ![-1]) [], [], false⟩ := by
  have hc : Cone.fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
  have hemp : fiber !![(1 : ℤ), 1] ![-1] = ∅ := by
    ext x
    simp only [mem_fiber, Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 := congrFun h 0
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h0
    omega
  have hd : (ordFairOutExec !![(1 : ℤ), 1] ![-1]).decision = .empty :=
    (ordFairOutExec_classify !![(1 : ℤ), 1] ![-1]).unique (c' := .empty) hemp
  have hne : (ordFairOutExec !![(1 : ℤ), 1] ![-1]).decision ≠ .finite := by rw [hd]; decide
  obtain ⟨t, ht, he⟩ := (ordFairOutExec_runs !![(1 : ℤ), 1] ![-1] ω).1 hc
  rw [hd] at he
  exact ⟨hd, (ordFairOutExec_random_of_ne_finite _ hne ω).2.2,
    mainEmit_of_ne_finite hne ω, t, ht, by simpa using he⟩

/-- Trivial cone, singleton (`x₁ + x₂ = 0`, unique point `![0, 0]`): `.finite` and `ordStdProg`
leaves `stdOut` with register `true`. -/
example (ω : Cost.Stream) :
    fiber !![(1 : ℤ), 1] ![0] = {![0, 0]} ∧
      (ordFairOutExec !![(1 : ℤ), 1] ![0]).decision = .finite ∧
      ∃ t, MultiTape.Runs (ordStdProg !![(1 : ℤ), 1]) (initial ![0]) ω t 0
          (ordFairOutExec !![(1 : ℤ), 1] ![0]).decideCost ∧
        output t = encode ⟨rest (Bounded.stdOut !![(1 : ℤ), 1] ![0]) [], [], true⟩ := by
  have hc : Cone.fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
  have hfib : fiber !![(1 : ℤ), 1] ![0] = {![0, 0]} := by
    ext x
    simp only [mem_fiber, Set.mem_singleton_iff]
    constructor
    · intro h
      have h0 := congrFun h 0
      simp [mulVec, dotProduct, Fin.sum_univ_two] at h0
      ext i
      fin_cases i <;> simp at h0 ⊢ <;> omega
    · rintro rfl
      decide
  have hd : (ordFairOutExec !![(1 : ℤ), 1] ![0]).decision = .finite :=
    (ordFairOutExec_classify !![(1 : ℤ), 1] ![0]).unique (c' := .finite)
      ⟨Cone.fiber_finite hc, ⟨![0, 0], by rw [hfib]; rfl⟩⟩
  obtain ⟨t, ht, he⟩ := (ordFairOutExec_runs !![(1 : ℤ), 1] ![0] ω).1 hc
  rw [hd] at he
  exact ⟨hfib, hd, t, ht, by simpa using he⟩

/-- Trivial cone, multiple points (`x₁ + x₂ = 2`, distinct points `![0, 2]` and `![1, 1]`):
`.finite` and `ordStdProg` leaves `stdOut` with register `true`. -/
example (ω : Cost.Stream) :
    ![(0 : ℕ), 2] ∈ fiber !![(1 : ℤ), 1] ![2] ∧
      ![(1 : ℕ), 1] ∈ fiber !![(1 : ℤ), 1] ![2] ∧
      (![(0 : ℕ), 2] : Fin 2 → ℕ) ≠ ![1, 1] ∧
      (ordFairOutExec !![(1 : ℤ), 1] ![2]).decision = .finite ∧
      ∃ t, MultiTape.Runs (ordStdProg !![(1 : ℤ), 1]) (initial ![2]) ω t 0
          (ordFairOutExec !![(1 : ℤ), 1] ![2]).decideCost ∧
        output t = encode ⟨rest (Bounded.stdOut !![(1 : ℤ), 1] ![2]) [], [], true⟩ := by
  have hc : Cone.fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
  have h02 : ![(0 : ℕ), 2] ∈ fiber !![(1 : ℤ), 1] ![2] := by rw [mem_fiber]; decide
  have h11 : ![(1 : ℕ), 1] ∈ fiber !![(1 : ℤ), 1] ![2] := by rw [mem_fiber]; decide
  have hne : (![(0 : ℕ), 2] : Fin 2 → ℕ) ≠ ![1, 1] := by decide
  have hd : (ordFairOutExec !![(1 : ℤ), 1] ![2]).decision = .finite :=
    (ordFairOutExec_classify !![(1 : ℤ), 1] ![2]).unique (c' := .finite)
      ⟨Cone.fiber_finite hc, ⟨![1, 1], h11⟩⟩
  obtain ⟨t, ht, he⟩ := (ordFairOutExec_runs !![(1 : ℤ), 1] ![2] ω).1 hc
  rw [hd] at he
  exact ⟨h02, h11, hne, hd, t, ht, by simpa using he⟩

end Examples

end LinearFiber.OrdinaryFairOutput
