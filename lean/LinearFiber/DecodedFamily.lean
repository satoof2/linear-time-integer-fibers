module

public import LinearFiber.FamilyProgram
public import LinearFiber.RestartBound
public import LinearFiber.SlotWidths
public import LinearFiber.Cone

/-!
# The decoded fixed-header family as one program, from the input tape

`fullProg Q` runs the deterministic preparation `TrialRewind.cleanPrepProg E` on the prepared input
`Bounded.prepInput E h`. When the register reports a nonempty fiber it clears the register and runs
`restartProg (FamilyProgram.trialProg Q)`; otherwise it stops. The preparation and the register
clear are paid once. The output is read from the final tape by the fixed decoder
`LeftDecode.outDecode (outW E)` (an observation convention, not a program writing the output onto
the right stack).

Part 1 is **conditional** on the padding programs `Q : FamilyProgram.PadProgs E`:

* `fullProg_runs_iff`: on a nonempty fiber the runs of `fullProg Q` are exactly the runs of the
  restart loop from `⟨rest (cleanOut E h) [], [], false⟩`, shifted by the preparation time and `4`.
* `fullProg_runs_empty`: on an empty fiber the program stops after the preparation with register
  `false`, reading no bits.
* `runOutput`, `runTime`: the decoded output (`none` when the register is clear or when there is no
  halting run) and the exact time (`⊤` without a halting run).
* `runOutput_uniform`, `runOutput_halts`, `lintegral_runTime_le`, `decoded_family`: on a bounded
  relaxation with a nonempty fiber the output is exactly uniform on the fiber, the program halts
  almost surely and the expected time is at most `C * inputLen h`, `C` depending only on `E` and
  `Q.K`.

Part 2 removes the hypothesis when `Branches.kernelDim E ≤ 2`: `restoringPadProgs E hd` uses the
restoring group pass of `MaskStorage` and the dominant slot of `SlotWidths` (the dominant slot only
enters the proof, not the program).
-/

@[expose] public section

namespace LinearFiber.DecodedFamily

open MeasureTheory
open scoped ENNReal
open LinearFiber.Cost LinearFiber.Cost.Unary LinearFiber.Arithmetic
open LinearFiber.TrialCost LinearFiber.TrialCost.Family LinearFiber.TrialRewind
open LinearFiber.UnaryModel LinearFiber.DecodedRestart LinearFiber.FamilyProgram
open LinearFiber.Bounded (outW prepInput stdOut)

attribute [local instance] Bounded.neZero_add_right Code.nz

variable {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)

/-! ## 1. The program -/

/-- Start tape of the sampling phase: the clean prepared tape with a clear register. -/
noncomputable def startTape (h : Fin k → ℤ) : Tape := ⟨rest (cleanOut E h) [], [], false⟩

variable {E}

/-- Sampling phase: clear the register, then restart the trial. -/
noncomputable def sampleProg (Q : PadProgs E) : Prog :=
  .seq (setBit false) (restartProg (trialProg Q))

/-- **The whole program**, fixed by `E` and `Q`: preparation, then the sampling phase when the
register reports a nonempty fiber. -/
noncomputable def fullProg (Q : PadProgs E) : Prog :=
  .seq (cleanPrepProg E) (.branch (sampleProg Q) .skip)

/-- The fixed decoder of the output tracks. -/
noncomputable abbrev dec (E : Matrix (Fin k) (Fin m) ℤ) : Tape → (Fin m → ℕ) :=
  LeftDecode.outDecode (outW E)

variable (E)

theorem setBit_runs (L : List Bool) (b v : Bool) (ω : Stream) :
    Runs (setBit v) ⟨L, [], b⟩ ω ⟨L, [], v⟩ 0 3 :=
  runs_seq' (runs_step' rfl) (runs_seq' (runs_step' rfl) (runs_step' rfl) rfl rfl) rfl rfl

/-! ## 2. Runs of the whole program -/

theorem prep_runs_ne {h : Fin k → ℤ} (hne : Partition.partitionBoxes E h ≠ []) (ω : Stream) :
    Runs (cleanPrepProg E) (prepInput E h) ω ⟨rest (cleanOut E h) [], [], true⟩ 0
      (cleanPrepTime E h) := by
  have h1 := cleanPrepProg_runs E h ω
  rwa [ite_eq_left hne, decide_eq_true hne] at h1

theorem prep_runs_eq {h : Fin k → ℤ} (he : Partition.partitionBoxes E h = []) (ω : Stream) :
    Runs (cleanPrepProg E) (prepInput E h) ω ⟨rest (stdOut E h) [], [], false⟩ 0
      (cleanPrepTime E h) := by
  have h1 := cleanPrepProg_runs E h ω
  have hn : ¬ Partition.partitionBoxes E h ≠ [] := fun h' => h' he
  rwa [ite_eq_right hn, decide_eq_false hn] at h1

variable {E}

/-- **Runs on a nonempty fiber**: exactly the runs of the restart loop, after the preparation and
the register clear (`3` steps) and the branch (`1` step). -/
theorem fullProg_runs_iff (Q : PadProgs E) {h : Fin k → ℤ}
    (hne : Partition.partitionBoxes E h ≠ []) {ω : Stream} {t : Tape} {n c : ℕ} :
    Runs (fullProg Q) (prepInput E h) ω t n c ↔
      ∃ c', Runs (restartProg (trialProg Q)) (startTape E h) ω t n c' ∧
        c = cleanPrepTime E h + (3 + c' + 1) := by
  constructor
  · intro hr
    unfold fullProg at hr
    cases hr with
    | seq h1 h2 =>
      obtain ⟨rfl, rfl, rfl⟩ := (prep_runs_ne E hne ω).unique h1
      cases h2 with
      | branch h3 =>
        change Runs (sampleProg Q) _ _ _ _ _ at h3
        unfold sampleProg at h3
        cases h3 with
        | seq h4 h5 =>
          obtain ⟨rfl, rfl, rfl⟩ := (setBit_runs _ true false _).unique h4
          rw [shiftBits_zero_fun, shiftBits_zero_fun] at h5
          exact ⟨_, by simpa [startTape] using h5, by omega⟩
  · rintro ⟨c', hr, rfl⟩
    unfold fullProg
    refine runs_seq' (prep_runs_ne E hne ω) (runs_branch' ?_ rfl) (Nat.zero_add n) rfl
    change Runs (sampleProg Q) _ _ _ _ _
    rw [shiftBits_zero_fun]
    exact runs_seq' (setBit_runs _ true false ω) (by rw [shiftBits_zero_fun]; exact hr)
      (Nat.zero_add n) rfl

/-- **Run on an empty fiber**: the preparation and one branch step, no random bits. -/
theorem fullProg_runs_empty (Q : PadProgs E) {h : Fin k → ℤ}
    (he : Partition.partitionBoxes E h = []) (ω : Stream) :
    Runs (fullProg Q) (prepInput E h) ω ⟨rest (stdOut E h) [], [], false⟩ 0
      (cleanPrepTime E h + 1) :=
  runs_seq' (prep_runs_eq E he ω) (runs_branch' Runs.skip rfl) rfl rfl

variable (E)

/-- The trial, as an attempt from the start tape. -/
noncomputable abbrev att (Q : PadProgs E) (h : Fin k → ℤ) :
    Attempt (trialProg Q) (startTape E h) := attempt E Q h

theorem att_decodes (Q : PadProgs E) (h : Fin k → ℤ) :
    Decodes (att E Q h) (FamilyProgram.refTrial E h) (dec E) :=
  attempt_decodes E Q h

theorem att_right (Q : PadProgs E) (h : Fin k → ℤ) (v : Stream) :
    ((att E Q h).final v).right = [] := rfl

variable {E}

/-- **Every halting run on a nonempty fiber**: final register `true`, empty right stack, decoded
output `T.output`, bits `T.totalUsed`, and time `cleanPrepTime + 4 + restartTime`. -/
theorem fullProg_of_runs (Q : PadProgs E) {h : Fin k → ℤ}
    (hne : Partition.partitionBoxes E h ≠ []) {ω : Stream} {t : Tape} {n c : ℕ}
    (hr : Runs (fullProg Q) (prepInput E h) ω t n c) :
    t.bit = true ∧ t.right = [] ∧
      (FamilyProgram.refTrial E h).output ω = some ((dec E) t) ∧
      (n : ℝ≥0∞) = (FamilyProgram.refTrial E h).totalUsed ω ∧
      (c : ℝ≥0∞) = (cleanPrepTime E h + 4 : ℕ) + restartTime (att E Q h) ω := by
  classical
  obtain ⟨c', hr', rfl⟩ := (fullProg_runs_iff Q hne).1 hr
  have hd := att_decodes E Q h
  obtain ⟨ho, hn, hc⟩ := hd.of_runs rfl (att_right E Q h) hr'
  -- the halting tape is the final tape of the first successful attempt
  have hex : ∃ j, ¬ (FamilyProgram.refTrial E h).Fails ω j := by
    by_contra hno
    push Not at hno
    exact restartProg_not_runs_of_forall_fails (att E Q h) rfl ω
      (fun j => (hd.fails_iff ω j).1 (hno j)) hr'
  have hsucc := Nat.find_spec hex
  have hfail : ∀ i < Nat.find hex, (FamilyProgram.refTrial E h).Fails ω i :=
    fun i hi => not_not.1 (Nat.find_min hex hi)
  have hk := restartProg_runs_of_attempt (att E Q h) rfl (att_right E Q h) (Nat.find hex) ω
    (hd.bit_fail hfail) (hd.bit_succ hsucc)
  obtain ⟨rfl, -, -⟩ := hk.unique hr'
  refine ⟨hd.bit_succ hsucc, rfl, ho, hn, ?_⟩
  rw [hc]
  push_cast
  ring

/-- On a nonempty fiber, a halting run exists exactly when some attempt succeeds. -/
theorem exists_runs_iff (Q : PadProgs E) {h : Fin k → ℤ}
    (hne : Partition.partitionBoxes E h ≠ []) (ω : Stream) :
    (∃ t n c, Runs (fullProg Q) (prepInput E h) ω t n c) ↔
      ∃ j, ¬ (FamilyProgram.refTrial E h).Fails ω j := by
  have hd := att_decodes E Q h
  constructor
  · rintro ⟨t, n, c, hr⟩
    obtain ⟨c', hr', -⟩ := (fullProg_runs_iff Q hne).1 hr
    by_contra hno
    push Not at hno
    exact restartProg_not_runs_of_forall_fails (att E Q h) rfl ω
      (fun j => (hd.fails_iff ω j).1 (hno j)) hr'
  · intro hex
    obtain ⟨t, n, c', hr, -⟩ := hd.runs_of_success rfl (att_right E Q h) ω hex
    exact ⟨t, n, _, (fullProg_runs_iff Q hne).2 ⟨c', hr, rfl⟩⟩

/-! ## 3. Observed output and time -/

open Classical in
/-- Decoded output of the halting run: `none` if the final register is clear or if there is no
halting run. -/
noncomputable def runOutput (Q : PadProgs E) (h : Fin k → ℤ) (ω : Stream) : Option (Fin m → ℕ) :=
  if hr : ∃ t n c, Runs (fullProg Q) (prepInput E h) ω t n c then
    if hr.choose.bit then some ((dec E) hr.choose) else none
  else none

open Classical in
/-- Exact number of steps of the halting run, `⊤` when there is none. -/
noncomputable def runTime (Q : PadProgs E) (h : Fin k → ℤ) (ω : Stream) : ℝ≥0∞ :=
  if hr : ∃ t n c, Runs (fullProg Q) (prepInput E h) ω t n c then
    (hr.choose_spec.choose_spec.choose : ℝ≥0∞)
  else ⊤

theorem runOutput_eq_output (Q : PadProgs E) {h : Fin k → ℤ}
    (hne : Partition.partitionBoxes E h ≠ []) (ω : Stream) :
    runOutput Q h ω = (FamilyProgram.refTrial E h).output ω := by
  unfold runOutput
  split_ifs with hr hb
  · obtain ⟨n, c, hr'⟩ := hr.choose_spec
    exact ((fullProg_of_runs Q hne hr').2.2.1).symm
  · obtain ⟨n, c, hr'⟩ := hr.choose_spec
    exact absurd (fullProg_of_runs Q hne hr').1 hb
  · symm
    rw [Trial.output_eq_none_iff]
    intro j
    by_contra hj
    exact hr ((exists_runs_iff Q hne ω).2 ⟨j, hj⟩)

theorem runTime_eq (Q : PadProgs E) {h : Fin k → ℤ}
    (hne : Partition.partitionBoxes E h ≠ []) (ω : Stream) :
    runTime Q h ω = (cleanPrepTime E h + 4 : ℕ) + restartTime (att E Q h) ω := by
  classical
  unfold runTime
  split_ifs with hr
  · exact (fullProg_of_runs Q hne hr.choose_spec.choose_spec.choose_spec).2.2.2.2
  · have hall : ¬ ∃ j, ¬ (att E Q h).trial.Fails ω j := by
      rintro ⟨j, hj⟩
      rw [← (att_decodes E Q h).fails_iff_trial] at hj
      exact hr ((exists_runs_iff Q hne ω).2 ⟨j, hj⟩)
    unfold restartTime
    rw [dite_eq_right hall, add_top]

/-- On an empty fiber the decoded output is `none` and the time is the preparation plus one. -/
theorem runOutput_runTime_empty (Q : PadProgs E) {h : Fin k → ℤ}
    (he : Partition.partitionBoxes E h = []) (ω : Stream) :
    runOutput Q h ω = none ∧ runTime Q h ω = (cleanPrepTime E h + 1 : ℕ) := by
  classical
  have hr0 := fullProg_runs_empty Q he ω
  have hex : ∃ t n c, Runs (fullProg Q) (prepInput E h) ω t n c := ⟨_, _, _, hr0⟩
  obtain ⟨n, c, hr⟩ := hex.choose_spec
  obtain ⟨ht, -, -⟩ := hr0.unique hr
  constructor
  · unfold runOutput
    rw [dite_eq_left hex, ht]
    rfl
  · unfold runTime
    rw [dite_eq_left hex]
    obtain ⟨-, -, hc⟩ := hr0.unique hex.choose_spec.choose_spec.choose_spec
    rw [← hc]

/-! ## 4. Guarantees, conditional on the padding programs -/

variable (E) in
/-- On a bounded relaxation, the register after the preparation reports a nonempty fiber. -/
theorem nonempty_iff {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h)) :
    (fiber E h).Nonempty ↔ Partition.partitionBoxes E h ≠ [] := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, ne_eq, Partition.partitionBoxes_eq_nil_iff hb]

theorem represents {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h)) :
    Box.Represents ((cleanSlots E h).map Ready.box) (fiber E h) := by
  rw [cleanSlots_map_box]; exact Bounded.stdSlots_represents E hb

/-- **Uniform output** (conditional on `Q`). -/
theorem runOutput_uniform (Q : PadProgs E) {h : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax E h)) (hne : (fiber E h).Nonempty) :
    UniformOutput fairBits (runOutput Q h) (fiber E h) := by
  have hne' := (nonempty_iff E hb).1 hne
  have hU := Uniform.ofTrial_uniform_of_decode .finite 0 (represents hb)
    (T := FamilyProgram.refTrial E h) fun ω => (rewindSampler_spec E (cleanSlots E h) ω).2
  have heq : runOutput Q h = (FamilyProgram.refTrial E h).output :=
    funext (runOutput_eq_output Q hne')
  rw [heq]
  exact hU

/-- **Almost sure halting** (conditional on `Q`). -/
theorem runOutput_halts (Q : PadProgs E) {h : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax E h)) (hne : (fiber E h).Nonempty) :
    fairBits {ω | runOutput Q h ω = none} = 0 := by
  have hne' := (nonempty_iff E hb).1 hne
  have hH := Uniform.ofTrial_halts_of_decode .finite 0 (represents hb) hne
    (T := FamilyProgram.refTrial E h) fun ω => (rewindSampler_spec E (cleanSlots E h) ω).2
  have heq : runOutput Q h = (FamilyProgram.refTrial E h).output :=
    funext (runOutput_eq_output Q hne')
  rw [heq]
  exact hH

/-- **Expected linear time** (conditional on `Q`), preparation included once. The constant depends
only on `E` and `Q.K`. -/
theorem lintegral_runTime_le (Q : PadProgs E) :
    ∃ C : ℕ, ∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) → (fiber E h).Nonempty →
      ∫⁻ ω, runTime Q h ω ∂fairBits ≤ ((C * inputLen h : ℕ) : ℝ≥0∞) := by
  obtain ⟨C₀, hC₀⟩ := RestartBound.restartTime_linear E (timeConst E Q.K)
  refine ⟨cleanPrepConst E + 4 + C₀, fun h hb hne => ?_⟩
  have hne' := (nonempty_iff E hb).1 hne
  have hR := hC₀ h hb hne (att E Q h) (dec E) (att_decodes E Q h) (attempt_time_le E Q h)
  simp_rw [runTime_eq Q hne']
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have hP : cleanPrepTime E h + 4 ≤ (cleanPrepConst E + 4) * inputLen h := by
    have := cleanPrepTime_le E h
    have := one_le_inputLen h
    nlinarith
  calc ((cleanPrepTime E h + 4 : ℕ) : ℝ≥0∞) + ∫⁻ ω, restartTime (att E Q h) ω ∂fairBits
      ≤ (((cleanPrepConst E + 4) * inputLen h : ℕ) : ℝ≥0∞) + ((C₀ * inputLen h : ℕ) : ℝ≥0∞) := by
        gcongr
    _ = (((cleanPrepConst E + 4 + C₀) * inputLen h : ℕ) : ℝ≥0∞) := by
        push_cast; ring

/-- **The decoded family, conditional on the padding programs `Q`.** One fixed program
`fullProg Q` on the prepared input: on an empty fiber (bounded relaxation) it stops after the
preparation in linear time with a clear register and no output; on a nonempty fiber its decoded
output is exactly uniform, it halts almost surely, every halting run reads `T.totalUsed` bits, and
the expected time is linear. `T` is the reference trial `rewindSampler E (cleanSlots E h)`. -/
theorem decoded_family (Q : PadProgs E) :
    (∃ C : ℕ, ∀ h : Fin k → ℤ, cleanPrepTime E h + 1 ≤ C * inputLen h) ∧
    (∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) → fiber E h = ∅ → ∀ ω,
      Runs (fullProg Q) (prepInput E h) ω ⟨rest (stdOut E h) [], [], false⟩ 0
        (cleanPrepTime E h + 1) ∧ runOutput Q h ω = none) ∧
    (∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) → (fiber E h).Nonempty →
      (fiber E h).Finite ∧ UniformOutput fairBits (runOutput Q h) (fiber E h) ∧
      fairBits {ω | runOutput Q h ω = none} = 0 ∧
      ∀ ω t n c, Runs (fullProg Q) (prepInput E h) ω t n c →
        t.bit = true ∧ runOutput Q h ω = some ((dec E) t) ∧
        (n : ℝ≥0∞) = (FamilyProgram.refTrial E h).totalUsed ω) ∧
    (∃ C : ℕ, ∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) → (fiber E h).Nonempty →
      ∫⁻ ω, runTime Q h ω ∂fairBits ≤ ((C * inputLen h : ℕ) : ℝ≥0∞)) := by
  refine ⟨⟨cleanPrepConst E + 1, fun h => ?_⟩, fun h hb he ω => ?_, fun h hb hne => ?_,
    lintegral_runTime_le Q⟩
  · have := cleanPrepTime_le E h
    have := one_le_inputLen h
    nlinarith
  · have he' : Partition.partitionBoxes E h = [] := (Partition.partitionBoxes_eq_nil_iff hb).1 he
    exact ⟨fullProg_runs_empty Q he' ω, (runOutput_runTime_empty Q he' ω).1⟩
  · have hne' := (nonempty_iff E hb).1 hne
    refine ⟨(Partition.partitionBoxes_represents hb).finite, runOutput_uniform Q hb hne,
      runOutput_halts Q hb hne, fun ω t n c hr => ?_⟩
    obtain ⟨hbit, -, ho, hn, -⟩ := fullProg_of_runs Q hne' hr
    exact ⟨hbit, (runOutput_eq_output Q hne' ω).trans ho, hn⟩

/-! ## 5. Padding programs for `kernelDim E ≤ 2`

The restoring group pass `MaskStorage.restoringProg E i` is fixed by `E` and the header outcome `i`.
When some slot dominates every mask component it reads exactly the reference padding and restores
the clean tape (`MaskStorage.restoring_padding_runs`). For `kernelDim E ≤ 2` a dominant slot exists
for every input (`SlotWidths.exists_dominant_of_kernelDim_le_two`); it is used only in the proof. -/

variable (E)

theorem length_cleanSlots (h : Fin k → ℤ) :
    (cleanSlots E h).length = Partition.maxBoxCount E := by simp [cleanSlots]

/-- A header outcome as an index into `cleanSlots E h`. -/
noncomputable def toSlot (h : Fin k → ℤ) (i : Option (Fin (Partition.maxBoxCount E))) :
    Option (Fin (cleanSlots E h).length) :=
  i.map (Fin.cast (length_cleanSlots E h).symm)

theorem slotIndex_cast (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    MaskStorage.slotIndex E h (Fin.cast (length_cleanSlots E h).symm idx) = idx :=
  Fin.ext rfl

theorem map_toSlot (h : Fin k → ℤ) (i : Option (Fin (Partition.maxBoxCount E))) :
    (toSlot E h i).map (MaskStorage.slotIndex E h) = i := by
  cases i with
  | none => rfl
  | some idx => exact congrArg some (slotIndex_cast E h idx)

theorem padBits_toSlot (h : Fin k → ℤ) (i : Option (Fin (Partition.maxBoxCount E))) :
    MaskStorage.padBits E h (toSlot E h i) = padStack E h i := by
  cases i with
  | none => rfl
  | some idx =>
    simp only [MaskStorage.padBits, padStack, toSlot, Option.map_some]
    congr 2
    simp [cleanSlots]
    rfl

/-- **Padding programs from a dominant slot.** If for every input some slot dominates every mask
component, the restoring group passes are padding programs. The programs, times and constant do
not depend on the hypothesis, nor on the dominant slots, which enter only the proof. -/
noncomputable def dominantPadProgs
    (hdom : ∀ h : Fin k → ℤ, ∃ j₀, SlotWidths.Dominant (SlotWidths.slotField E h) j₀) :
    PadProgs E where
  prog i := MaskStorage.restoringProg E i
  time h i _ := MaskStorage.restoringTime E h i
  K := MaskStorage.restoringConst E
  runs h i v b := by
    obtain ⟨j₀, hj₀⟩ := hdom h
    have hr := MaskStorage.restoring_padding_runs E h (toSlot E h i)
      (Fin.cast (length_cleanSlots E h).symm j₀)
      (fun j u => by
        rw [slotIndex_cast, SlotWidths.fieldSize_eq_slotField,
          SlotWidths.fieldSize_eq_slotField]
        exact hj₀ j u) [] b v
    dsimp only at hr
    rw [map_toSlot, padBits_toSlot] at hr
    exact hr
  time_le h i _ := (MaskStorage.restoring_time_le E h i).trans
    (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- **Padding programs for `kernelDim E ≤ 2`.** `hd` is used only in the correctness proof. -/
noncomputable def restoringPadProgs (hd : Branches.kernelDim E ≤ 2) : PadProgs E :=
  dominantPadProgs E (SlotWidths.exists_dominant_of_kernelDim_le_two E hd)

theorem restoringPadProgs_prog (hd : Branches.kernelDim E ≤ 2) :
    (restoringPadProgs E hd).prog = MaskStorage.restoringProg E := rfl

theorem restoringPadProgs_K (hd : Branches.kernelDim E ≤ 2) :
    (restoringPadProgs E hd).K = MaskStorage.restoringConst E := rfl

/-- **The decoded family for `kernelDim E ≤ 2`**, without the padding hypothesis: the guarantees of
`decoded_family` for the fixed program `fullProg (restoringPadProgs E hd)`. -/
theorem decoded_family_kernelDim_le_two (hd : Branches.kernelDim E ≤ 2) :
    let Q := restoringPadProgs E hd
    (∃ C : ℕ, ∀ h : Fin k → ℤ, cleanPrepTime E h + 1 ≤ C * inputLen h) ∧
    (∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) → fiber E h = ∅ → ∀ ω,
      Runs (fullProg Q) (prepInput E h) ω ⟨rest (stdOut E h) [], [], false⟩ 0
        (cleanPrepTime E h + 1) ∧ runOutput Q h ω = none) ∧
    (∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) → (fiber E h).Nonempty →
      (fiber E h).Finite ∧ UniformOutput fairBits (runOutput Q h) (fiber E h) ∧
      fairBits {ω | runOutput Q h ω = none} = 0 ∧
      ∀ ω t n c, Runs (fullProg Q) (prepInput E h) ω t n c →
        t.bit = true ∧ runOutput Q h ω = some (dec E t) ∧
        (n : ℝ≥0∞) = (FamilyProgram.refTrial E h).totalUsed ω) ∧
    (∃ C : ℕ, ∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) → (fiber E h).Nonempty →
      ∫⁻ ω, runTime Q h ω ∂fairBits ≤ ((C * inputLen h : ℕ) : ℝ≥0∞)) :=
  decoded_family (restoringPadProgs E hd)

/-- **Trivial cone and `kernelDim E ≤ 2`**: every relaxation is bounded, so the guarantees hold
for every input without a boundedness hypothesis. -/
theorem decoded_family_trivial_kernelDim_le_two (hd : Branches.kernelDim E ≤ 2)
    (hc : Cone.fiberTrivial E = true) :
    let Q := restoringPadProgs E hd
    (∀ h : Fin k → ℤ, fiber E h = ∅ → ∀ ω,
      Runs (fullProg Q) (prepInput E h) ω ⟨rest (stdOut E h) [], [], false⟩ 0
        (cleanPrepTime E h + 1) ∧ runOutput Q h ω = none) ∧
    (∀ h : Fin k → ℤ, (fiber E h).Nonempty →
      (fiber E h).Finite ∧ UniformOutput fairBits (runOutput Q h) (fiber E h) ∧
      fairBits {ω | runOutput Q h ω = none} = 0) ∧
    (∃ C : ℕ, ∀ h : Fin k → ℤ, cleanPrepTime E h + 1 ≤ C * inputLen h ∧
      ((fiber E h).Nonempty →
        ∫⁻ ω, runTime Q h ω ∂fairBits ≤ ((C * inputLen h : ℕ) : ℝ≥0∞))) := by
  obtain ⟨⟨C₁, h₁⟩, h₂, h₃, ⟨C₄, h₄⟩⟩ := decoded_family_kernelDim_le_two E hd
  have hb : ∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) := fun _ => Cone.isBounded_relax hc
  refine ⟨fun h => h₂ h (hb h), fun h hne => ?_, ⟨C₁ + C₄, fun h => ⟨?_, fun hne => ?_⟩⟩⟩
  · obtain ⟨hf, hu, hh, -⟩ := h₃ h (hb h) hne
    exact ⟨hf, hu, hh⟩
  · exact (h₁ h).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · refine (h₄ h (hb h) hne).trans ?_
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

end LinearFiber.DecodedFamily
