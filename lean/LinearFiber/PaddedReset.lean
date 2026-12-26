module

public import LinearFiber.UnaryModel

/-!
# Restoring the tape after a failed padding test

The fixed-length family (`TrialCost.Family.body`, `Family.draws`) runs the selected branch even when
the zero test on the padding fails, so that the number of random bits does not depend on the
padding. `UnaryModel.padBranchProg` does this but leaves the tape of the branch behind. Here the
selected branch of a slot `idx` is run *after* the padding test, starting from the tape that the
test leaves: the register holds the test result `z`, the left stack is `rest (cleanOut E h) []`,
the right stack is empty, and `u` is the remaining stream.

* `padResetProg E idx = branch (slotTrialRewind E idx) (slotTrial E idx ; resetWorkStage E)`.
  On `z = true` this is the trial with in-place restoration on failure; on `z = false` the raw
  trial is run (to consume its bits) and the work tracks are cleared unconditionally, so a
  successful trial leaves no trace (`resetWorkStage_after_slotTrial_cleanOut`).
* `padReset_runs`: the exact `Cost.Runs` derivation from `⟨rest (cleanOut E h) [], [], z⟩`; it
  draws exactly `(slotTrial E idx).used (cleanOut E h) u` bits on both sides, and the time is the
  explicit `padResetTime`.
* `padReset_restore`: whenever the final register is `false` the final tape is exactly
  `⟨rest (cleanOut E h) [], [], false⟩`.
* `padReset_output`: on success the output tracks `outW E` read the result of the slot trial.
* `padReset_time_le`: a uniform linear bound in the length of the prepared tape.
* `padReset_family`: with `z = zeros d v` and `u = shiftBits d.length v` for
  `d = Family.pad x (some r)` and `r = cleanSlotReadyFull E h idx`, the output reads
  `Family.body x (some r) v` and `d.length` plus the bits drawn here is `Family.draws x (some r) v`.
  The stack `x` is arbitrary: nothing about how the mask stage computes `x` or `d` is assumed.
* `outOfRange_runs`, `outOfRange_family`: an unused header only clears the register
  (`Arithmetic.setBit false`).
* Case checks: `padReset_badPad_branchOk` (bad padding, successful trial),
  `padReset_goodPad_branchFail`, `padReset_both_ok`, and `padReset_emptySlot` (an inactive slot is
  a valid `idx` whose trial always fails).

## Scope

This covers the step after the padding test for one fixed `idx`. Producing the padding stack and
the zero test (and the header dispatch between slots) are not part of this module; the family
statement takes `z`, `u` in the form the zero test produces them.
-/

@[expose] public section

namespace LinearFiber.PaddedReset

open LinearFiber.Cost LinearFiber.Cost.Unary LinearFiber.Arithmetic
open LinearFiber.Arithmetic.Transducer (stageTime)
open LinearFiber.TrialCost LinearFiber.TrialCost.Family LinearFiber.TrialRewind
open LinearFiber.UnaryModel
open LinearFiber.Bounded (WW slotTrial outW slotTrialConst slotTrial_rlinTime slotSel stdOut
  marked_stdOut)

attribute [local instance] Bounded.neZero_add_right Code.nz

variable {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)

/-! ## 1. The program -/

/-- The branch for a failed padding test: the raw slot trial, then an unconditional reset. -/
noncomputable def padFailStage (idx : Fin (Partition.maxBoxCount E)) : RStage (WW E) :=
  (slotTrial E idx).seq (RStage.ofStage (resetWorkStage E))

/-- After the padding test: branch on its result before the slot trial. -/
noncomputable def padResetProg (idx : Fin (Partition.maxBoxCount E)) : Prog :=
  .branch (slotTrialRewind E idx).prog (padFailStage E idx).prog

/-- Final register: the padding test and the trial both succeed. -/
noncomputable def padResetBit (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) (z : Bool)
    (u : Stream) : Bool :=
  z && (slotTrial E idx).bit (cleanOut E h) u

/-- Final tape: the trial's tape on success, the clean tape otherwise. -/
noncomputable def padResetOut (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) (z : Bool)
    (u : Stream) : List (Cell (WW E)) :=
  if padResetBit E h idx z u then (slotTrial E idx).out (cleanOut E h) u else cleanOut E h

/-- Exact bit time: the trial, a reset unless both tests succeed, and one or two branch steps. -/
noncomputable def padResetTime (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) (z : Bool)
    (u : Stream) : ℕ :=
  (slotTrial E idx).time (cleanOut E h) u +
    (if padResetBit E h idx z u then 0 else stageTime (WW E) 1 (stdOut E h).length) +
    (if z then 2 else 1)

theorem slotTrial_out_length (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) (u : Stream) :
    ((slotTrial E idx).out (cleanOut E h) u).length = (stdOut E h).length := by
  rw [(slotTrial_preservesData E idx (marked_cleanOut E h) u).1, length_cleanOut]

/-! ## 2. The run -/

/-- **Exact run after the padding test.** From `⟨rest (cleanOut E h) [], [], z⟩` the program
draws exactly the bits of the raw slot trial on both sides of the branch. -/
theorem padReset_runs (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) (z : Bool)
    (u : Stream) :
    Runs (padResetProg E idx) ⟨rest (cleanOut E h) [], [], z⟩ u
      ⟨rest (padResetOut E h idx z u) [], [], padResetBit E h idx z u⟩
      ((slotTrial E idx).used (cleanOut E h) u) (padResetTime E h idx z u) := by
  have hm := marked_cleanOut E h
  have hlen := slotTrial_out_length E h idx u
  cases z
  · have r := (padFailStage E idx).runs hm [] false u
    have hout : (padFailStage E idx).out (cleanOut E h) u = cleanOut E h := by
      show (resetWorkStage E).out ((slotTrial E idx).out (cleanOut E h) u) = _
      exact resetWorkStage_after_slotTrial_cleanOut E h idx u
    have hbit : (padFailStage E idx).bit (cleanOut E h) u = false := rfl
    have hused : (padFailStage E idx).used (cleanOut E h) u =
        (slotTrial E idx).used (cleanOut E h) u := by
      show _ + 0 = _; rfl
    have htime : (padFailStage E idx).time (cleanOut E h) u =
        (slotTrial E idx).time (cleanOut E h) u + stageTime (WW E) 1 (stdOut E h).length := by
      show _ + (resetWorkStage E).time _ = _
      rw [resetWorkStage_time, hlen]
    rw [hout, hbit, hused, htime] at r
    refine runs_cast (Runs.branch (by simpa using r)) ?_ rfl ?_
    · simp [padResetOut, padResetBit]
    · simp [padResetTime, padResetBit]
  · have r := (slotTrialRewind E idx).runs hm [] true u
    have hu : (slotTrialRewind E idx).used (cleanOut E h) u =
        (slotTrial E idx).used (cleanOut E h) u := rfl
    rw [hu] at r
    refine runs_cast (Runs.branch (by simpa using r)) ?_ rfl ?_
    · simp only [slotTrialRewind, padResetOut, padResetBit, Bool.true_and, Tape.mk.injEq,
        and_true]
      split_ifs with hb
      · rfl
      · rw [resetWorkStage_after_slotTrial_cleanOut]
    · simp only [slotTrialRewind, padResetTime, padResetBit, Bool.true_and, ↓reduceIte]
      split_ifs
      · rfl
      · rw [resetWorkStage_time, hlen]

/-- **Restoration.** Whenever the final register is `false`, the final tape and head are exactly
the clean tape the trial started from, with register `false`. -/
theorem padReset_restore (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) (z : Bool)
    (u : Stream) (hfail : padResetBit E h idx z u = false) :
    (⟨rest (padResetOut E h idx z u) [], [], padResetBit E h idx z u⟩ : Tape) =
      ⟨rest (cleanOut E h) [], [], false⟩ := by
  simp [padResetOut, hfail]

/-- **Output.** The output tracks of the final tape read what the slot trial (with rewind) returns
as a `stageTrial`, gated by the padding test. -/
theorem padReset_output (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) (z : Bool)
    (u : Stream) :
    tapeOutput (outW E) (padResetOut E h idx z u) (padResetBit E h idx z u) =
      if z then (stageTrial (slotTrialRewind E idx) (outW E) (marked_cleanOut E h)).result u
      else none := by
  cases z
  · simp [tapeOutput, padResetBit]
  · simp only [tapeOutput, padResetOut, padResetBit, Bool.true_and, ↓reduceIte, stageTrial,
      slotTrialRewind]
    split_ifs <;> rfl

/-- Uniform linear time in the length of the prepared tape (constant depends only on `E`, `idx`). -/
theorem padReset_time_le (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) (z : Bool)
    (u : Stream) :
    padResetTime E h idx z u ≤
      (slotTrialConst E idx + resetCellConst E) * (stdOut E h).length + 2 := by
  have hm := marked_cleanOut E h
  have h1 := (slotTrial_rlinTime E idx (cleanOut E h) u hm).1
  have h2 := (resetWorkStage_linTime E (stdOut E h) (marked_stdOut E h)).1
  rw [resetWorkStage_time] at h2
  rw [length_cleanOut] at h1
  unfold padResetTime
  rw [Nat.add_mul]
  split_ifs <;> omega

/-! ## 3. Comparison with the fixed-length family -/

theorem cleanSlotReadyFull_sample (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    (cleanSlotReadyFull E h idx).sample =
      stageTrial (slotTrialRewind E idx) (outW E) (marked_cleanOut E h) := by
  unfold cleanSlotReadyFull
  split <;> rfl

theorem stageTrial_rewind_used (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (u : Stream) :
    (stageTrial (slotTrialRewind E idx) (outW E) (marked_cleanOut E h)).used u =
      (slotTrial E idx).used (cleanOut E h) u := rfl

/-- **Family reading.** Let `r = cleanSlotReadyFull E h idx`, `x` any payload stack and
`d = pad x (some r)`. Started with the zero-test result `zeros d v` in the register and the rest
`shiftBits d.length v` of the stream, the run reads `Family.body x (some r) v` on its output tracks,
and `d.length` plus its draws equals `Family.draws x (some r) v`. -/
theorem padReset_family (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) (x : Stack)
    (v : Stream) :
    let r := cleanSlotReadyFull E h idx
    let d := pad x (some r)
    let z := zeros d v
    let u := shiftBits d.length v
    Runs (padResetProg E idx) ⟨rest (cleanOut E h) [], [], z⟩ u
        ⟨rest (padResetOut E h idx z u) [], [], padResetBit E h idx z u⟩
        ((slotTrial E idx).used (cleanOut E h) u) (padResetTime E h idx z u) ∧
      tapeOutput (outW E) (padResetOut E h idx z u) (padResetBit E h idx z u) =
        body x (some r) v ∧
      d.length + (slotTrial E idx).used (cleanOut E h) u = draws x (some r) v := by
  intro r d z u
  refine ⟨padReset_runs E h idx z u, ?_, ?_⟩
  · rw [padReset_output]
    simp only [body, z, u, d, r, cleanSlotReadyFull_sample]
  · simp only [draws, d, u, r, cleanSlotReadyFull_sample, stageTrial_rewind_used]

/-! ## 4. Unused header -/

/-- An unused header only clears the register: `0` bits and `3` steps. -/
theorem outOfRange_runs (h : Fin k → ℤ) (z : Bool) (u : Stream) :
    Runs (setBit false) ⟨rest (cleanOut E h) [], [], z⟩ u ⟨rest (cleanOut E h) [], [], false⟩ 0 3 :=
  runs_seq' (runs_step' rfl) (runs_seq' (runs_step' rfl) (runs_step' rfl) rfl rfl) rfl rfl

/-- On an unused header the padding test reads the whole payload (`pad x none = x`), and the
register clear gives `Family.body x none v = none` with `Family.draws x none v` bits. -/
theorem outOfRange_family (h : Fin k → ℤ) (x : Stack) (v : Stream) :
    Runs (setBit false) ⟨rest (cleanOut E h) [], [], zeros (pad x (none : Option (Ready m))) v⟩
        (shiftBits (pad x (none : Option (Ready m))).length v)
        ⟨rest (cleanOut E h) [], [], false⟩ 0 3 ∧
      tapeOutput (outW E) (cleanOut E h) false = body x (none : Option (Ready m)) v ∧
      (pad x (none : Option (Ready m))).length + 0 = draws x (none : Option (Ready m)) v :=
  ⟨outOfRange_runs E h _ _, rfl, rfl⟩

/-! ## 5. Cases -/

/-- Bad padding, successful trial: the trial's bits are still drawn and the tape is restored. -/
theorem padReset_badPad_branchOk (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (u : Stream) (_hb : (slotTrial E idx).bit (cleanOut E h) u = true) :
    Runs (padResetProg E idx) ⟨rest (cleanOut E h) [], [], false⟩ u
      ⟨rest (cleanOut E h) [], [], false⟩ ((slotTrial E idx).used (cleanOut E h) u)
      ((slotTrial E idx).time (cleanOut E h) u + stageTime (WW E) 1 (stdOut E h).length + 1) := by
  have r := padReset_runs E h idx false u
  rw [padReset_restore E h idx false u rfl] at r
  simpa [padResetTime, padResetBit] using r

/-- Good padding, failed trial: restored by `slotTrialRewind`. -/
theorem padReset_goodPad_branchFail (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (u : Stream) (hb : (slotTrial E idx).bit (cleanOut E h) u = false) :
    Runs (padResetProg E idx) ⟨rest (cleanOut E h) [], [], true⟩ u
      ⟨rest (cleanOut E h) [], [], false⟩ ((slotTrial E idx).used (cleanOut E h) u)
      ((slotTrial E idx).time (cleanOut E h) u + stageTime (WW E) 1 (stdOut E h).length + 2) := by
  have hf : padResetBit E h idx true u = false := by simp [padResetBit, hb]
  have r := padReset_runs E h idx true u
  rw [padReset_restore E h idx true u hf] at r
  simpa [padResetTime, hf] using r

/-- Both succeed: the trial's tape is kept and its output tracks are read. -/
theorem padReset_both_ok (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (u : Stream) (hb : (slotTrial E idx).bit (cleanOut E h) u = true) :
    Runs (padResetProg E idx) ⟨rest (cleanOut E h) [], [], true⟩ u
      ⟨rest ((slotTrial E idx).out (cleanOut E h) u) [], [], true⟩
      ((slotTrial E idx).used (cleanOut E h) u) ((slotTrial E idx).time (cleanOut E h) u + 2) ∧
    tapeOutput (outW E) ((slotTrial E idx).out (cleanOut E h) u) true =
      some fun i => (num (outW E i) ((slotTrial E idx).out (cleanOut E h) u)).toNat := by
  have ht : padResetBit E h idx true u = true := by simp [padResetBit, hb]
  have r := padReset_runs E h idx true u
  simp only [padResetOut, ht, ↓reduceIte, padResetTime, Nat.add_zero] at r
  exact ⟨r, rfl⟩

/-- An inactive slot is a valid `idx`: its trial always fails, so the final tape is the clean tape
for either padding outcome. -/
theorem padReset_emptySlot (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (hTag : slotSel E idx (stdOut E h) = none) (z : Bool) (u : Stream) :
    padResetBit E h idx z u = false ∧
      Runs (padResetProg E idx) ⟨rest (cleanOut E h) [], [], z⟩ u
        ⟨rest (cleanOut E h) [], [], false⟩ ((slotTrial E idx).used (cleanOut E h) u)
        (padResetTime E h idx z u) := by
  have hs := Bounded.slotTrial_spec E idx (marked_cleanOut E h)
    (by rw [length_cleanOut]; exact Bounded.shapeList_length_lt E h)
  rw [slotSel_cleanOut, hTag] at hs
  have hb : (slotTrial E idx).bit (cleanOut E h) u = false := (hs u).1
  have hf : padResetBit E h idx z u = false := by simp [padResetBit, hb]
  refine ⟨hf, ?_⟩
  have r := padReset_runs E h idx z u
  rwa [padReset_restore E h idx z u hf] at r

end LinearFiber.PaddedReset
