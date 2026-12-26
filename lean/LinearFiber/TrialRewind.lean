module

public import LinearFiber.Bounded
import LinearFiber.Cone

/-!
# In-place work-track restoration for repeated trials

Rather than bulk-copying the prepared tape `Bounded.stdOut E h` on each trial, every slot's
preparation (`Bounded.slotPrep E idx`) and trial (`Bounded.slotTrial E idx`) preserves all
preparation data tracks (track `0` marker and every slot's tag, clamped width, and offset tracks)
and modifies only the preparation scratch track `Bounded.scrW E` together with the `trialExtra E`
work tracks (`Fin.natAdd (W E) u`).

This module constructs and verifies:

1. **Single-pass deterministic work-track reset** (`resetWorkStage E : Stage (WW E)`): a stateless
   transducer (`Transducer.rightStage` with `0` state bits) that clears `scrW E` and all
   `trialExtra E` work tracks to `false` while keeping every other track unchanged, consuming `0`
   random bits and taking exactly `stageTime (WW E) 1 L ≤ (11 * WW E + 24) * L` bit steps.
2. **Exact tape and head restoration** on the canonical cleaned tape
   `cleanOut E h = cleanTape E (stdOut E h)`:
   * `cleanPrepProg E` runs `Bounded.stdProg E` followed (when nonempty) by `resetWorkStage E`,
     leaving `⟨rest (cleanOut E h) [], [], decide (partitionBoxes E h ≠ [])⟩` deterministically in
     `O_E(inputLen h)` bit steps with `0` random bits.
   * `slotPrepReset E idx` runs `slotPrep E idx` followed by `resetWorkStage E` and restores the
     tape and head position bit-for-bit to `⟨rest (cleanOut E h) [], [], false⟩`.
   * `slotTrialRewind E idx` runs `slotTrial E idx` and, on failure (`bit = false`), runs
     `resetWorkStage E`, giving a `Cost.Attempt` whose failure state equals the initial tape and
     head position `⟨rest (cleanOut E h) [], [], false⟩` with `0` extra random bits.
   * `multi_reject_runs` composes any finite sequence of consecutive rejected trials across
     arbitrary slots into a single `Cost.Runs` derivation returning to the exact initial tape and
     head position.
3. **Comparison with existing charges and non-duplicated expected linear time**:
   * `existing_copyReserve_lt_resetTime` proves that the existing per-branch copy/rewind reserve
     `(8 * WW E + 8) * L` in `TrialCost.Family.Ready.work` is strictly smaller than the actual
     `resetWorkStage E` cost `stageTime (WW E) 1 L` for every `L ≥ 2` (and hence for every
     `stdOut E h`), while `Family.branchTime` charges no post-trial reset.
   * `rewindFixedExec E h` replaces the unproved `(8 * WW E + 8) * L` reserve in `Ready.work` with
     the `Cost.Runs`-verified `(resetWorkStage E).time` (avoiding double counting) and uses
     `slotTrialRewind E idx` (which charges the conditional post-trial reset on failure inside
     `Cost.Runs`). `bounded_rewind_fixed_standard_form` proves classification, exact uniformity,
     almost sure termination, and expected total time `O_E(inputLen h)`.

## Scope of the model

The bit-program executions of `cleanPrepProg`, `resetWorkStage`, `slotPrepReset`,
`slotTrialRewind`, and `multi_reject_runs` are proved directly in `Cost.Runs`. The auxiliary unary
stack operations (`Cost.Unary.collect`, `scan`, `zeros`) and the outer restart loop
(`Execution.ofTrial`) remain in the hybrid model of `TrialCost.Family` and are not compiled into a
single `Cost.Prog`.
-/

@[expose] public section

namespace LinearFiber.TrialRewind

open LinearFiber.Cost LinearFiber.Arithmetic LinearFiber.Arithmetic.Transducer LinearFiber.TrialCost
open LinearFiber.TrialCost.Family LinearFiber.Cost.Unary
open LinearFiber.Prepare (W headroom ne_nil_of_marked)
open LinearFiber.Bounded (WW trialExtra stdProg stdOut stdTime stdConst prepInput
  prepCells postCells marked_stdOut length_stdOut stdProg_runs stdTime_le_stdConst
  tagW scrW maskW outW slotMaskTracks scrW_ne_zero tagW_ne_scrW widW_ne_scrW offW_ne_scrW
  maskW_ne_scrW Agree tagTest tagTest_agree slotLayout slotShape slotData slotDim slotDim_le
  shapeTrial shapePrep branchTrial branchPrep selTrial selPrep slotTrial slotPrep slotSel
  slotTrialConst shapeTrialConst slotTrial_spec slotPrep_spec slotTrial_rlinTime slotPrep_linTime
  slotCode stdSlotCodes shapeList_length_lt encodes_agree fits_slot slotReady slotReady_eq_some
  slotReady_none_iff_slotSel_none box_readyOfSlot slotReady_box stdSlots_represents
  stdSlots_maxDim_le stdSlots_sizeBound slotMargin)
open MeasureTheory
open scoped ENNReal

attribute [local instance] Bounded.neZero_add_right Code.nz

variable {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)

/-! ## 1. Work tracks and single-pass deterministic restoration -/

/-- The tracks overwritten during slot mask preparation and slot trials: the preparation scratch
track `scrW E` and all `trialExtra E` work tracks (`W E ≤ j.val`). -/
noncomputable def isWorkTrack (j : Fin (WW E)) : Bool :=
  decide (j = scrW E ∨ W E ≤ j.val)

theorem isWorkTrack_zero : isWorkTrack E 0 = false := by
  unfold isWorkTrack
  simp only [decide_eq_false_iff_not, not_or, not_le]
  exact ⟨(scrW_ne_zero E).symm, NeZero.pos (W E)⟩

theorem isWorkTrack_scrW : isWorkTrack E (scrW E) = true := by
  simp [isWorkTrack]

theorem isWorkTrack_natAdd (u : Fin (trialExtra E)) :
    isWorkTrack E (Fin.natAdd (W E) u) = true := by
  simp [isWorkTrack]

theorem ne_scrW_of_not_work {j : Fin (WW E)} (hj : isWorkTrack E j = false) :
    j ≠ scrW E := by
  unfold isWorkTrack at hj
  simp only [decide_eq_false_iff_not, not_or] at hj
  exact hj.1

theorem val_lt_W_of_not_work {j : Fin (WW E)} (hj : isWorkTrack E j = false) :
    j.val < W E := by
  unfold isWorkTrack at hj
  simp only [decide_eq_false_iff_not, not_or, not_le] at hj
  exact hj.2

theorem isWorkTrack_maskW (t : Fin (Branches.kernelDim E)) :
    isWorkTrack E (maskW E t) = true :=
  isWorkTrack_natAdd E _

/-- Zero out every work track of a cell, leaving all preserved preparation tracks untouched. -/
noncomputable def cleanCell (c : Cell (WW E)) : Cell (WW E) :=
  fun j => if isWorkTrack E j then false else c j

theorem cleanCell_zero (c : Cell (WW E)) : cleanCell E c 0 = c 0 := by
  simp [cleanCell, isWorkTrack_zero]

theorem cleanCell_idem (c : Cell (WW E)) : cleanCell E (cleanCell E c) = cleanCell E c := by
  funext j
  unfold cleanCell
  cases isWorkTrack E j <;> rfl

/-- Zero out every work track on every cell of a tape. -/
noncomputable def cleanTape (cs : List (Cell (WW E))) : List (Cell (WW E)) :=
  cs.map (cleanCell E)

@[simp] theorem length_cleanTape (cs : List (Cell (WW E))) :
    (cleanTape E cs).length = cs.length :=
  List.length_map _

theorem cleanTape_idem (cs : List (Cell (WW E))) :
    cleanTape E (cleanTape E cs) = cleanTape E cs := by
  simp [cleanTape, List.map_map, Function.comp_def, cleanCell_idem]

theorem track_cleanTape_of_not_work {j : Fin (WW E)} (hj : isWorkTrack E j = false)
    (cs : List (Cell (WW E))) : track j (cleanTape E cs) = track j cs := by
  simp [cleanTape, track, List.map_map, Function.comp_def, cleanCell, hj]

theorem track_cleanTape_of_work {j : Fin (WW E)} (hj : isWorkTrack E j = true)
    (cs : List (Cell (WW E))) :
    track j (cleanTape E cs) = List.replicate cs.length false := by
  simp [cleanTape, track, List.map_map, Function.comp_def, cleanCell, hj]

theorem marked_cleanTape {cs : List (Cell (WW E))} (hcs : Marked cs) :
    Marked (cleanTape E cs) :=
  marked_of_map hcs (by
    simpa [track] using track_cleanTape_of_not_work E (isWorkTrack_zero E) cs)

/-- Zero-bit state code for stateless transducers. -/
def unitCode : Arithmetic.Code Unit where
  len := 0
  enc _ := []
  dec _ := ()
  length_enc _ := rfl
  enc_dec_enc _ := rfl

/-- Stateless transducer that clears all work tracks in a single pass. -/
noncomputable def resetWorkTransducer : Transducer (WW E) Unit where
  code := unitCode
  init := ()
  step _ c := ((), cleanCell E c)
  step_dec _ _ := rfl

theorem resetWorkTransducer_run (cs : List (Cell (WW E))) :
    ((resetWorkTransducer E).run () cs).2 = cleanTape E cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [Transducer.run, resetWorkTransducer, cleanTape, List.map_cons]
    exact congrArg (cleanCell E c :: ·) ih

/-- Single-pass deterministic work-track restoration stage with configurable final register bit.
Consumes zero random bits and runs in `stageTime (WW E) 1 cs.length` bit steps. -/
noncomputable def resetWorkStageWith (b : Bool) : Stage (WW E) :=
  (resetWorkTransducer E).rightStage (fun _ => b) (fun _ => rfl)
    (fun _ c => cleanCell_zero E c)

/-- Standard work-track restoration stage (leaves register `false`). -/
noncomputable def resetWorkStage : Stage (WW E) := resetWorkStageWith E false

@[simp] theorem resetWorkStageWith_out (b : Bool) (cs : List (Cell (WW E))) :
    (resetWorkStageWith E b).out cs = cleanTape E cs :=
  resetWorkTransducer_run E cs

@[simp] theorem resetWorkStageWith_bit (b : Bool) (cs : List (Cell (WW E))) :
    (resetWorkStageWith E b).bit cs = b := rfl

@[simp] theorem resetWorkStageWith_time (b : Bool) (cs : List (Cell (WW E))) :
    (resetWorkStageWith E b).time cs = stageTime (WW E) 1 cs.length := rfl

@[simp] theorem resetWorkStage_out (cs : List (Cell (WW E))) :
    (resetWorkStage E).out cs = cleanTape E cs :=
  resetWorkStageWith_out E false cs

@[simp] theorem resetWorkStage_bit (cs : List (Cell (WW E))) :
    (resetWorkStage E).bit cs = false := rfl

@[simp] theorem resetWorkStage_time (cs : List (Cell (WW E))) :
    (resetWorkStage E).time cs = stageTime (WW E) 1 cs.length := rfl

/-- Exact `Cost.Runs` derivation for `resetWorkStage E`: zero random bits, restores the tape to
`cleanTape E cs` and head to rest (`left = rest (cleanTape E cs) E_bot`, `right = []`,
`bit = false`). -/
theorem resetWorkStage_runs {cs : List (Cell (WW E))} (hcs : Marked cs)
    (E_bot : List Bool) (b : Bool) (ω : Stream) :
    Runs (resetWorkStage E).prog ⟨rest cs E_bot, [], b⟩ ω
      ⟨rest (cleanTape E cs) E_bot, [], false⟩ 0 (stageTime (WW E) 1 cs.length) := by
  simpa using (resetWorkStage E).runs hcs E_bot b ω

/-- Linear-time per-cell constant of `resetWorkStage E` (depends only on `E`). -/
noncomputable def resetCellConst : ℕ := 11 * WW E + 24

theorem resetWorkStageWith_linTime (b : Bool) :
    LinTime (resetWorkStageWith E b) (resetCellConst E) := by
  intro cs hcs
  refine ⟨?_, by rw [resetWorkStageWith_out]; exact length_cleanTape E cs⟩
  rw [resetWorkStageWith_time]
  have h := stageTime_le (w := WW E) (k := 1) (one_le_of_marked hcs)
  exact h.trans (Nat.mul_le_mul_right _ (by unfold resetCellConst; omega))

theorem resetWorkStage_linTime : LinTime (resetWorkStage E) (resetCellConst E) :=
  resetWorkStageWith_linTime E false

/-- Linear-time constant of `resetWorkStage E` in terms of `inputLen h` (depends only on `E`). -/
noncomputable def resetInputConst : ℕ :=
  resetCellConst E * (1 + headroom E + (slotMargin E + 1))

theorem stdOut_len_le_inputLen (h : Fin k → ℤ) :
    (stdOut E h).length ≤ (1 + headroom E + (slotMargin E + 1)) * inputLen h := by
  rw [length_stdOut]
  have hL : 1 ≤ inputLen h := one_le_inputLen h
  nlinarith

theorem resetWorkStage_time_le_inputLen (h : Fin k → ℤ) :
    (resetWorkStage E).time (stdOut E h) ≤ resetInputConst E * inputLen h := by
  have h1 := (resetWorkStage_linTime E (stdOut E h) (marked_stdOut E h)).1
  have h2 := stdOut_len_le_inputLen E h
  unfold resetInputConst
  rw [Nat.mul_assoc]
  exact h1.trans (Nat.mul_le_mul_left _ h2)

/-! ## 2. Exact preservation of preparation data tracks by `slotPrep` and `slotTrial` -/

/-- Two tapes of equal length agree on all preserved (non-work) tracks. -/
def PreservesData (cs₂ cs₁ : List (Cell (WW E))) : Prop :=
  cs₂.length = cs₁.length ∧ ∀ j : Fin (WW E), isWorkTrack E j = false → track j cs₂ = track j cs₁

theorem PreservesData.refl (cs : List (Cell (WW E))) : PreservesData E cs cs :=
  ⟨rfl, fun _ _ => rfl⟩

theorem PreservesData.trans {E : Matrix (Fin k) (Fin m) ℤ} {cs₃ cs₂ cs₁ : List (Cell (WW E))}
    (h₃ : PreservesData E cs₃ cs₂) (h₂ : PreservesData E cs₂ cs₁) : PreservesData E cs₃ cs₁ :=
  ⟨h₃.1.trans h₂.1, fun j hj => (h₃.2 j hj).trans (h₂.2 j hj)⟩

/-- Any two tapes that agree on all preserved tracks clean to the exact same tape. -/
theorem cleanTape_eq_of_preservesData {cs₂ cs₁ : List (Cell (WW E))}
    (h : PreservesData E cs₂ cs₁) : cleanTape E cs₂ = cleanTape E cs₁ := by
  apply List.ext_getElem (by simp [h.1])
  intro i hi₂ hi₁
  simp only [cleanTape, List.getElem_map]
  funext j
  unfold cleanCell
  cases hj : isWorkTrack E j with
  | true => rfl
  | false =>
    have ht := congrArg (fun l => l[i]?) (h.2 j hj)
    have h2 : i < cs₂.length := by simpa [cleanTape] using hi₂
    have h1 : i < cs₁.length := by simpa [cleanTape] using hi₁
    simp only [track, List.getElem?_map, List.getElem?_eq_getElem h2,
      List.getElem?_eq_getElem h1, Option.map_some, Option.some.injEq] at ht
    exact ht

private theorem ne_slot_of_not_work (idx : Fin (Partition.maxBoxCount E)) {d : ℕ}
    (hd : d ≤ Branches.kernelDim E) {j : Fin (WW E)} (hj : isWorkTrack E j = false) :
    (∀ t : Fin d, j ≠ (slotLayout E idx d hd).idx (.dec t)) ∧
    (∀ t : Fin d, j ≠ (slotLayout E idx d hd).idx (.mask t)) ∧
    (∀ t : Fin d, j ≠ (slotLayout E idx d hd).idx (.field t)) ∧
    (∀ r : Fin m, j ≠ (slotLayout E idx d hd).idx (.num r)) ∧
    (∀ r : Fin m, j ≠ (slotLayout E idx d hd).idx (.out r)) ∧
    j ≠ (slotLayout E idx d hd).idx .tmp := by
  have hlt := val_lt_W_of_not_work E hj
  refine ⟨fun t h => ?_, fun t h => ?_, fun t h => ?_, fun r h => ?_, fun r h => ?_, fun h => ?_⟩
  all_goals
    have hv := congrArg Fin.val h
    simp only [slotLayout, Bounded.slotIdx, Fin.val_natAdd] at hv
    omega

private theorem prepJ_preservesData (idx : Fin (Partition.maxBoxCount E)) {d : ℕ}
    (hd : d ≤ Branches.kernelDim E) (t : Fin d) (cs : List (Cell (WW E))) :
    PreservesData E ((TrialCost.prepJ (slotLayout E idx d hd) t).out cs) cs := by
  refine ⟨?_, fun j hj => ?_⟩
  · dsimp only [TrialCost.prepJ, Stage.seq]
    rw [lenStage_length, affineStage_length, affineStage_length]
  · obtain ⟨hdec, hmask, hfield, -⟩ := ne_slot_of_not_work E idx hd hj
    dsimp only [TrialCost.prepJ, Stage.seq]
    rw [lenStage_track, ite_eq_right_iff.2 (fun h => absurd h (hmask t)),
      affineStage_track _ _ _ _ (hdec t), affineStage_track _ _ _ _ (hfield t)]

private theorem prepL_preservesData (idx : Fin (Partition.maxBoxCount E)) {d : ℕ}
    (hd : d ≤ Branches.kernelDim E) :
    ∀ (L : List (Fin d)) (cs : List (Cell (WW E))),
      PreservesData E ((TrialCost.prepL (slotLayout E idx d hd) L).out cs) cs
  | [], cs => PreservesData.refl E cs
  | t :: L, cs =>
    (prepL_preservesData idx hd L _).trans (prepJ_preservesData E idx hd t cs)

private theorem drawL_preservesData (idx : Fin (Partition.maxBoxCount E)) {d : ℕ}
    (hd : d ≤ Branches.kernelDim E) :
    ∀ (L : List (Fin d)) (cs : List (Cell (WW E))) (ω : Stream),
      PreservesData E ((TrialCost.drawL (slotLayout E idx d hd) L).out cs ω) cs
  | [], cs, _ => PreservesData.refl E cs
  | t :: L, cs, ω => by
    have h1 : PreservesData E
        ((drawStage ((slotLayout E idx d hd).idx (.mask t))
          ((slotLayout E idx d hd).idx (.field t))
          ((slotLayout E idx d hd).ne_zero _)).out cs ω) cs := by
      refine ⟨drawStage_length _ _ _ _, fun j hj => ?_⟩
      obtain ⟨-, -, hfield, -⟩ := ne_slot_of_not_work E idx hd hj
      exact drawStage_track_ne _ _ _ _ (hfield t)
    exact (drawL_preservesData idx hd L _ _).trans h1

private theorem numR_preservesData (idx : Fin (Partition.maxBoxCount E)) {d : ℕ}
    (hd : d ≤ Branches.kernelDim E) (F : Shape d m) (r : Fin m)
    {cs : List (Cell (WW E))} (hcs : Marked cs) :
    PreservesData E ((numR (slotLayout E idx d hd) F r).out cs) cs := by
  have hne : cs ≠ [] := ne_nil_of_marked hcs
  set c₁ := (affineStage (coefR (slotLayout E idx d hd) F r) 0
    ((slotLayout E idx d hd).idx (.num r)) ((slotLayout E idx d hd).ne_zero _)).out cs
  have hne₁ : c₁ ≠ [] := ne_nil_of_length_eq (affineStage_length _ _ _ _) hne
  refine ⟨?_, fun j hj => ?_⟩
  · dsimp only [numR, Stage.seq]
    rw [divideStage_length, affineStage_length]
  · obtain ⟨-, -, -, hnum, hout, -⟩ := ne_slot_of_not_work E idx hd hj
    dsimp only [numR, Stage.seq]
    rw [divideStage_track F.den_pos _ _ hne₁ (hout r), affineStage_track _ _ _ _ (hnum r)]

private theorem seqList_preservesData :
    ∀ (l : List (Stage (WW E))),
      (∀ S ∈ l, ∀ cs, Marked cs → PreservesData E (S.out cs) cs) →
      ∀ cs, Marked cs → PreservesData E ((seqList l).out cs) cs
  | [], _, cs, _ => PreservesData.refl E cs
  | S :: l, hS, cs, hcs =>
    (seqList_preservesData l (fun T hT => hS T (by simp [hT])) (S.out cs) (S.marked cs hcs)).trans
      (hS S (by simp) cs hcs)

private theorem chain_preservesData (S : Stage (WW E))
    (hS : ∀ cs, Marked cs → PreservesData E (S.out cs) cs) :
    ∀ (l : List (Stage (WW E) × Bool)),
      (∀ p ∈ l, ∀ cs, Marked cs → PreservesData E (p.1.out cs) cs) →
      ∀ cs, Marked cs → ∀ ω, PreservesData E ((chain S l).out cs ω) cs
  | [], _, cs, hcs, _ => hS cs hcs
  | (A, g) :: l, hl, cs, hcs, ω => by
    have hA := hl (A, g) (by simp) cs hcs
    have hcs' := A.marked cs hcs
    have ih := chain_preservesData S hS l (fun p hp => hl p (by simp [hp])) (A.out cs) hcs'
    simp only [chain, RStage.cond, RStage.ofStage, shiftBits_zero_eq]
    cases A.bit cs <;> cases g <;> simp only [↓reduceIte, constStage]
    · exact (ih ω).trans hA
    · exact hA
    · exact hA
    · exact (ih ω).trans hA

theorem shapePrep_preservesData (idx : Fin (Partition.maxBoxCount E)) (q : Bounded.ValidShape m)
    (cs : List (Cell (WW E))) :
    PreservesData E ((shapePrep E idx q).out cs) cs :=
  prepL_preservesData E idx (slotDim_le E q.1.1 q.2) _ cs

theorem shapeTrial_preservesData (idx : Fin (Partition.maxBoxCount E)) (q : Bounded.ValidShape m)
    {cs : List (Cell (WW E))} (hcs : Marked cs) (ω : Stream) :
    PreservesData E ((shapeTrial E idx q).out cs ω) cs := by
  set Λ := slotLayout E idx (slotDim E q.1.1 q.1.2) (slotDim_le E q.1.1 q.2)
  set F := slotShape E q.1.1 q.1.2 q.2
  have h1 := prepL_preservesData E idx (slotDim_le E q.1.1 q.2) (List.finRange _) cs
  set cs₁ := (prepL Λ (List.finRange _)).out cs
  have hm₁ : Marked cs₁ := (prepL Λ (List.finRange _)).marked cs hcs
  have h2 := drawL_preservesData E idx (slotDim_le E q.1.1 q.2) (List.finRange _) cs₁ ω
  set cs₂ := (drawL Λ (List.finRange _)).out cs₁ ω
  have hm₂ : Marked cs₂ := (drawL Λ (List.finRange _)).marked cs₁ ω hm₁
  have ho : ∀ c, Marked c → PreservesData E ((outputs Λ F).out c) c := by
    intro c hc
    refine seqList_preservesData E _ (fun S hS c' hc' => ?_) c hc
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hS
    exact numR_preservesData E idx (slotDim_le E q.1.1 q.2) F r hc'
  have hc : ∀ p ∈ checks Λ F, ∀ c, Marked c → PreservesData E (p.1.out c) c := by
    intro p hp c hc'
    simp only [checks, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨j, rfl⟩ | ⟨r, rfl | rfl⟩
    · refine ⟨(negStage_track _ _ _ _).1, fun i hi => ?_⟩
      obtain ⟨-, -, -, -, -, htmp⟩ := ne_slot_of_not_work E idx (slotDim_le E q.1.1 q.2) hi
      exact (negStage_track _ _ _ _).2 i htmp
    · exact numR_preservesData E idx (slotDim_le E q.1.1 q.2) F r hc'
    · refine ⟨(negStage_track _ _ _ _).1, fun i hi => ?_⟩
      obtain ⟨-, -, -, hnum, -, -⟩ := ne_slot_of_not_work E idx (slotDim_le E q.1.1 q.2) hi
      exact (negStage_track _ _ _ _).2 i (hnum r)
  have h3 := chain_preservesData E (outputs Λ F) ho (checks Λ F) hc cs₂ hm₂
    (shiftBits ((drawL Λ (List.finRange _)).used cs₁ ω) ω)
  have hout : (shapeTrial E idx q).out cs ω =
      (chain (outputs Λ F) (checks Λ F)).out cs₂
        (shiftBits ((drawL Λ (List.finRange _)).used cs₁ ω) ω) := by
    simp only [shapeTrial, trial, RStage.seq, RStage.ofStage, shiftBits_zero_eq]; rfl
  rw [hout]
  exact h3.trans (h2.trans h1)

private theorem tagTest_preservesData (idx : Fin (Partition.maxBoxCount E)) (c : ℕ)
    (cs : List (Cell (WW E))) :
    PreservesData E ((tagTest E idx c).out cs) cs :=
  ⟨(tagTest_agree E idx c cs).1, fun j hj =>
    (tagTest_agree E idx c cs).2 j (ne_scrW_of_not_work E hj)⟩

private theorem selPrep_preservesData (idx : Fin (Partition.maxBoxCount E)) :
    ∀ (cands : List ℕ) (cs : List (Cell (WW E))),
      PreservesData E ((selPrep E idx cands).out cs) cs
  | [], cs => PreservesData.refl E cs
  | c :: cands, cs => by
    have ht := tagTest_preservesData E idx c cs
    simp only [selPrep, Prepare.branchStage]
    split_ifs
    · cases Bounded.selOf (Bounded.pairAt m c) with
      | none => exact ht
      | some q => exact (shapePrep_preservesData E idx q _).trans ht
    · exact (selPrep_preservesData idx cands _).trans ht

/-- `slotPrep E idx` preserves all non-work tracks unconditionally on every marked tape. -/
theorem slotPrep_preservesData (idx : Fin (Partition.maxBoxCount E)) (cs : List (Cell (WW E))) :
    PreservesData E ((slotPrep E idx).out cs) cs := by
  simp only [slotPrep, Prepare.branchStage, signStage_out]
  split_ifs
  · exact PreservesData.refl E cs
  · exact selPrep_preservesData E idx _ cs

private theorem selTrial_preservesData (idx : Fin (Partition.maxBoxCount E)) :
    ∀ (cands : List ℕ) {cs : List (Cell (WW E))}, Marked cs → ∀ ω,
      PreservesData E ((selTrial E idx cands).out cs ω) cs
  | [], cs, _, _ => PreservesData.refl E cs
  | c :: cands, cs, hcs, ω => by
    have ht := tagTest_preservesData E idx c cs
    have hm' := (tagTest E idx c).marked cs hcs
    simp only [selTrial, RStage.cond, RStage.ofStage, shiftBits_zero_eq]
    split_ifs
    · cases Bounded.selOf (Bounded.pairAt m c) with
      | none => exact ht
      | some q => exact (shapeTrial_preservesData E idx q hm' ω).trans ht
    · exact (selTrial_preservesData idx cands hm' ω).trans ht

/-- `slotTrial E idx` preserves all non-work tracks unconditionally on every marked tape. -/
theorem slotTrial_preservesData (idx : Fin (Partition.maxBoxCount E))
    {cs : List (Cell (WW E))} (hcs : Marked cs) (ω : Stream) :
    PreservesData E ((slotTrial E idx).out cs ω) cs := by
  simp only [slotTrial, RStage.cond, RStage.ofStage, signStage_out, shiftBits_zero_eq]
  split_ifs
  · exact PreservesData.refl E cs
  · exact selTrial_preservesData E idx _ hcs ω

/-! ## 3. Canonical cleaned tape, exact restoration, `Cost.Attempt`, and multi-rejection -/

/-- The canonical prepared tape with all work tracks (including `scrW E`) zeroed. -/
noncomputable def cleanOut (h : Fin k → ℤ) : List (Cell (WW E)) :=
  cleanTape E (stdOut E h)

theorem marked_cleanOut (h : Fin k → ℤ) : Marked (cleanOut E h) :=
  marked_cleanTape E (marked_stdOut E h)

@[simp] theorem length_cleanOut (h : Fin k → ℤ) :
    (cleanOut E h).length = (stdOut E h).length :=
  length_cleanTape E (stdOut E h)

theorem agree_cleanOut_stdOut (h : Fin k → ℤ) : Agree E (cleanOut E h) (stdOut E h) := by
  refine ⟨length_cleanOut E h, fun j hj => ?_⟩
  by_cases hw : W E ≤ j.val
  · have hwork : isWorkTrack E j = true := by simp [isWorkTrack, hw]
    rw [cleanOut, track_cleanTape_of_work E hwork]
    let u : Fin (trialExtra E) := ⟨j.val - W E, by have := j.isLt; unfold WW at this; omega⟩
    have hj_eq : j = Fin.natAdd (W E) u := Fin.ext (by simp [u]; omega)
    rw [hj_eq, stdOut, List.length_map]
    unfold track
    rw [List.map_map]
    have hfun : (fun x : Cell (W E) => Bounded.widenCell (trialExtra E) x (Fin.natAdd (W E) u)) =
        fun _ => false :=
      funext fun x => Fin.append_right x (fun _ => false) u
    show List.replicate (postCells E h).length false =
      List.map (fun x => Bounded.widenCell (trialExtra E) x (Fin.natAdd (W E) u)) (postCells E h)
    rw [hfun, List.map_const']
  · have hnwork : isWorkTrack E j = false := by
      unfold isWorkTrack
      simp only [decide_eq_false_iff_not, not_or]
      exact ⟨hj, hw⟩
    exact track_cleanTape_of_not_work E hnwork (stdOut E h)

theorem track_maskW_cleanOut (h : Fin k → ℤ) (t : Fin (Branches.kernelDim E)) :
    track (maskW E t) (cleanOut E h) = List.replicate (cleanOut E h).length false := by
  rw [length_cleanOut, cleanOut, track_cleanTape_of_work E (isWorkTrack_maskW E t)]

theorem slotSel_cleanOut (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    slotSel E idx (cleanOut E h) = slotSel E idx (stdOut E h) := by
  unfold slotSel
  rw [(agree_cleanOut_stdOut E h).num_eq (tagW_ne_scrW E idx)]

/-- After running `slotPrep E idx` on any marked tape, `resetWorkStage E` restores the tape to
`cleanTape E cs` identically. -/
theorem resetWorkStage_after_slotPrep (idx : Fin (Partition.maxBoxCount E))
    (cs : List (Cell (WW E))) :
    (resetWorkStage E).out ((slotPrep E idx).out cs) = cleanTape E cs := by
  rw [resetWorkStage_out]
  exact cleanTape_eq_of_preservesData E (slotPrep_preservesData E idx cs)

/-- After running `slotTrial E idx` on any marked tape, `resetWorkStage E` restores the tape to
`cleanTape E cs` identically. -/
theorem resetWorkStage_after_slotTrial (idx : Fin (Partition.maxBoxCount E))
    {cs : List (Cell (WW E))} (hcs : Marked cs) (ω : Stream) :
    (resetWorkStage E).out ((slotTrial E idx).out cs ω) = cleanTape E cs := by
  rw [resetWorkStage_out]
  exact cleanTape_eq_of_preservesData E (slotTrial_preservesData E idx hcs ω)

/-- On `cleanOut E h`, `slotPrep E idx` followed by `resetWorkStage E` restores the exact tape
`cleanOut E h`. -/
theorem resetWorkStage_after_slotPrep_cleanOut (h : Fin k → ℤ)
    (idx : Fin (Partition.maxBoxCount E)) :
    (resetWorkStage E).out ((slotPrep E idx).out (cleanOut E h)) = cleanOut E h := by
  rw [resetWorkStage_after_slotPrep, cleanOut, cleanTape_idem]

/-- On `cleanOut E h`, `slotTrial E idx` followed by `resetWorkStage E` restores the exact tape
`cleanOut E h`. -/
theorem resetWorkStage_after_slotTrial_cleanOut (h : Fin k → ℤ)
    (idx : Fin (Partition.maxBoxCount E)) (ω : Stream) :
    (resetWorkStage E).out ((slotTrial E idx).out (cleanOut E h) ω) = cleanOut E h := by
  rw [resetWorkStage_after_slotTrial E idx (marked_cleanOut E h), cleanOut, cleanTape_idem]

/-- Preparation program that cleans the work tracks (and `scrW E`) once when the fiber is
nonempty, leaving `⟨rest (cleanOut E h) [], [], true⟩` (or skipping in 1 step when empty). -/
noncomputable def cleanPrepProg : Prog :=
  .seq (stdProg E) (.branch (resetWorkStageWith E true).prog .skip)

/-- Exact bit time of `cleanPrepProg E` on input `h`. -/
noncomputable def cleanPrepTime (h : Fin k → ℤ) : ℕ :=
  stdTime E h + (if Partition.partitionBoxes E h ≠ [] then stageTime (WW E) 1 (stdOut E h).length
    else 0) + 1

/-- Linear-time constant of `cleanPrepProg E` (depends only on `E`). -/
noncomputable def cleanPrepConst : ℕ := stdConst E + resetInputConst E + 1

theorem cleanPrepTime_le (h : Fin k → ℤ) :
    cleanPrepTime E h ≤ cleanPrepConst E * inputLen h := by
  have h1 := stdTime_le_stdConst E h
  have h2 := resetWorkStage_time_le_inputLen E h
  have hL := one_le_inputLen h
  unfold cleanPrepTime cleanPrepConst
  split_ifs
  · rw [resetWorkStage_time] at h2; nlinarith
  · nlinarith

/-- Exact `Cost.Runs` derivation of `cleanPrepProg E`: deterministic (0 random bits), leaves
`cleanOut E h` when nonempty (and `stdOut E h` with `bit = false` when empty). -/
theorem cleanPrepProg_runs (h : Fin k → ℤ) (ω : Stream) :
    Runs (cleanPrepProg E) (prepInput E h) ω
      ⟨rest (if Partition.partitionBoxes E h ≠ [] then cleanOut E h else stdOut E h) [], [],
        decide (Partition.partitionBoxes E h ≠ [])⟩ 0 (cleanPrepTime E h) := by
  have h1 := stdProg_runs E h ω
  unfold cleanPrepProg cleanPrepTime
  by_cases hne : Partition.partitionBoxes E h ≠ []
  · rw [decide_eq_true hne] at h1
    rw [ite_eq_left hne, ite_eq_left hne, decide_eq_true hne]
    have h2 : Runs (.branch (resetWorkStageWith E true).prog .skip)
        ⟨rest (stdOut E h) [], [], true⟩ (shiftBits 0 ω)
        ⟨rest (cleanOut E h) [], [], true⟩ 0 (stageTime (WW E) 1 (stdOut E h).length + 1) := by
      refine Runs.branch ?_
      change Runs (resetWorkStageWith E true).prog _ _ _ _ _
      simpa [cleanOut] using (resetWorkStageWith E true).runs (marked_stdOut E h) [] true
        (shiftBits 0 ω)
    have hseq := h1.seq h2
    simpa [Nat.add_assoc] using hseq
  · rw [decide_eq_false hne] at h1
    rw [ite_eq_right hne, ite_eq_right hne, decide_eq_false hne]
    have h2 : Runs (.branch (resetWorkStageWith E true).prog .skip)
        ⟨rest (stdOut E h) [], [], false⟩ (shiftBits 0 ω)
        ⟨rest (stdOut E h) [], [], false⟩ 0 (0 + 1) :=
      Runs.branch Runs.skip
    have hseq := h1.seq h2
    simpa [Nat.add_assoc] using hseq

/-- Mask preparation followed by deterministic work-track restoration. -/
noncomputable def slotPrepReset (idx : Fin (Partition.maxBoxCount E)) : Stage (WW E) :=
  (slotPrep E idx).seq (resetWorkStage E)

/-- Exact `Cost.Runs` of `slotPrepReset E idx` on `cleanOut E h`: consumes `0` random bits and
returns the tape and head bit-for-bit to `⟨rest (cleanOut E h) [], [], false⟩`. -/
theorem slotPrepReset_runs (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (b : Bool) (ω : Stream) :
    Runs (slotPrepReset E idx).prog ⟨rest (cleanOut E h) [], [], b⟩ ω
      ⟨rest (cleanOut E h) [], [], false⟩ 0
      ((slotPrep E idx).time (cleanOut E h) + stageTime (WW E) 1 (stdOut E h).length) := by
  have hr := (slotPrepReset E idx).runs (marked_cleanOut E h) [] b ω
  have hout : (slotPrepReset E idx).out (cleanOut E h) = cleanOut E h :=
    resetWorkStage_after_slotPrep_cleanOut E h idx
  have hbit : (slotPrepReset E idx).bit (cleanOut E h) = false := rfl
  have htime : (slotPrepReset E idx).time (cleanOut E h) =
      (slotPrep E idx).time (cleanOut E h) + stageTime (WW E) 1 (stdOut E h).length := by
    show (slotPrep E idx).time (cleanOut E h) +
      stageTime (WW E) 1 ((slotPrep E idx).out (cleanOut E h)).length = _
    rw [(slotPrep_preservesData E idx (cleanOut E h)).1, length_cleanOut]
  rw [hout, hbit, htime] at hr
  exact hr

/-- Fixed trial stage of slot `idx` with in-place work-track restoration on failure (`bit = false`).
On success (`bit = true`), leaves the output on `outW E` untouched; on failure (`bit = false`),
runs `resetWorkStage E` with `0` extra random bits and restores the tape and head position
bit-for-bit to `⟨rest (cleanOut E h) [], [], false⟩`. -/
noncomputable def slotTrialRewind (idx : Fin (Partition.maxBoxCount E)) : RStage (WW E) where
  prog := .seq (slotTrial E idx).prog (.branch .skip (resetWorkStage E).prog)
  out cs ω := if (slotTrial E idx).bit cs ω then (slotTrial E idx).out cs ω
              else (resetWorkStage E).out ((slotTrial E idx).out cs ω)
  bit cs ω := (slotTrial E idx).bit cs ω
  used cs ω := (slotTrial E idx).used cs ω
  time cs ω := (slotTrial E idx).time cs ω +
    (if (slotTrial E idx).bit cs ω then 0
     else (resetWorkStage E).time ((slotTrial E idx).out cs ω)) + 1
  marked cs ω h := by
    split_ifs
    · exact (slotTrial E idx).marked cs ω h
    · exact (resetWorkStage E).marked _ ((slotTrial E idx).marked cs ω h)
  reach cs E_bot ω h b := by
    obtain ⟨t, ht, hrun⟩ := (slotTrial E idx).reach cs E_bot ω h b
    subst ht
    cases hb : (slotTrial E idx).bit cs ω
    · rw [hb] at hrun
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hres := (resetWorkStage E).runs ((slotTrial E idx).marked cs ω h) E_bot false
        (shiftBits ((slotTrial E idx).used cs ω) ω)
      have hbr : Runs (.branch .skip (resetWorkStage E).prog)
          ⟨rest ((slotTrial E idx).out cs ω) E_bot, [], false⟩
          (shiftBits ((slotTrial E idx).used cs ω) ω)
          ⟨rest ((resetWorkStage E).out ((slotTrial E idx).out cs ω)) E_bot, [], false⟩
          0 ((resetWorkStage E).time ((slotTrial E idx).out cs ω) + 1) :=
        Runs.branch hres
      refine ⟨_, rfl, ?_⟩
      have hseq := hrun.seq hbr
      simpa [Nat.add_assoc] using hseq
    · rw [hb] at hrun
      simp only [↓reduceIte, Nat.add_zero]
      have hbr : Runs (.branch .skip (resetWorkStage E).prog)
          ⟨rest ((slotTrial E idx).out cs ω) E_bot, [], true⟩
          (shiftBits ((slotTrial E idx).used cs ω) ω)
          ⟨rest ((slotTrial E idx).out cs ω) E_bot, [], true⟩ 0 (0 + 1) :=
        Runs.branch Runs.skip
      refine ⟨_, rfl, ?_⟩
      have hseq := hrun.seq hbr
      simpa [Nat.add_assoc] using hseq

theorem slotTrialRewind_rlinTime (idx : Fin (Partition.maxBoxCount E)) :
    RLinTime (slotTrialRewind E idx) (slotTrialConst E idx + resetCellConst E + 1) := by
  intro cs ω hcs
  obtain ⟨ht₁, hl₁⟩ := slotTrial_rlinTime E idx cs ω hcs
  have hm₁ := (slotTrial E idx).marked cs ω hcs
  obtain ⟨ht₂, hl₂⟩ := resetWorkStage_linTime E _ hm₁
  rw [hl₁] at ht₂ hl₂
  have h1 := one_le_of_marked hcs
  simp only [slotTrialRewind]
  split_ifs
  · exact ⟨by nlinarith, hl₁⟩
  · exact ⟨by nlinarith, hl₂⟩

/-- On failure (`bit = false`), `slotTrialRewind E idx` restores `cleanOut E h` identically. -/
theorem slotTrialRewind_restore_cleanOut (h : Fin k → ℤ)
    (idx : Fin (Partition.maxBoxCount E)) (ω : Stream)
    (hfail : (slotTrialRewind E idx).bit (cleanOut E h) ω = false) :
    (slotTrialRewind E idx).out (cleanOut E h) ω = cleanOut E h := by
  simp only [slotTrialRewind] at hfail ⊢
  rw [hfail]
  exact resetWorkStage_after_slotTrial_cleanOut E h idx ω

/-- `slotTrialRewind E idx` on `⟨rest (cleanOut E h) [], [], false⟩` is a genuine `Cost.Attempt`:
on every failed stream, the final `Cost.Tape` (tape contents, head position, and register bit) is
bit-for-bit equal to the initial state. -/
noncomputable def slotTrialAttempt (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    Attempt (slotTrialRewind E idx).prog ⟨rest (cleanOut E h) [], [], false⟩ where
  final ω := ⟨rest ((slotTrialRewind E idx).out (cleanOut E h) ω) [], [],
    (slotTrialRewind E idx).bit (cleanOut E h) ω⟩
  used ω := (slotTrialRewind E idx).used (cleanOut E h) ω
  time ω := (slotTrialRewind E idx).time (cleanOut E h) ω
  runs ω := (slotTrialRewind E idx).runs (marked_cleanOut E h) [] false ω
  restore ω hfail := by
    simp only [Tape.mk.injEq]
    exact ⟨congrArg (fun cs => rest cs [])
      (slotTrialRewind_restore_cleanOut E h idx ω hfail), trivial, hfail⟩

/-- Sequential composition of a list of slot trials with rewind. -/
noncomputable def seqRewindTrials : List (Fin (Partition.maxBoxCount E)) → Prog
  | [] => .skip
  | idx :: idxs => .seq (slotTrialRewind E idx).prog (seqRewindTrials idxs)

/-- Total bits consumed by a sequence of rejected slot trials. -/
noncomputable def seqRewindUsed (h : Fin k → ℤ) :
    List (Fin (Partition.maxBoxCount E)) → Stream → ℕ
  | [], _ => 0
  | idx :: idxs, ω =>
    let u := (slotTrialRewind E idx).used (cleanOut E h) ω
    u + seqRewindUsed h idxs (shiftBits u ω)

/-- Total bit steps of a sequence of rejected slot trials. -/
noncomputable def seqRewindTime (h : Fin k → ℤ) :
    List (Fin (Partition.maxBoxCount E)) → Stream → ℕ
  | [], _ => 0
  | idx :: idxs, ω =>
    let u := (slotTrialRewind E idx).used (cleanOut E h) ω
    (slotTrialRewind E idx).time (cleanOut E h) ω + seqRewindTime h idxs (shiftBits u ω)

/-- Predicate that every trial in a sequence fails on its corresponding shifted stream. -/
def AllReject (h : Fin k → ℤ) : List (Fin (Partition.maxBoxCount E)) → Stream → Prop
  | [], _ => True
  | idx :: idxs, ω =>
    (slotTrialRewind E idx).bit (cleanOut E h) ω = false ∧
    AllReject h idxs (shiftBits ((slotTrialRewind E idx).used (cleanOut E h) ω) ω)

/-- **Multiple consecutive rejections.** Any finite sequence of rejected trials (across arbitrary
slots `idxs`) runs in `Cost.Runs` starting from `⟨rest (cleanOut E h) [], [], false⟩` and returns
to the exact same tape and head position `⟨rest (cleanOut E h) [], [], false⟩`, with zero extra
random bits beyond the trials themselves. -/
theorem multi_reject_runs (h : Fin k → ℤ) :
    ∀ (idxs : List (Fin (Partition.maxBoxCount E))) (ω : Stream),
      AllReject E h idxs ω →
      Runs (seqRewindTrials E idxs) ⟨rest (cleanOut E h) [], [], false⟩ ω
        ⟨rest (cleanOut E h) [], [], false⟩
        (seqRewindUsed E h idxs ω) (seqRewindTime E h idxs ω)
  | [], _, _ => Runs.skip
  | idx :: idxs, ω, ⟨hfail, hrest⟩ => by
    have h1 := (slotTrialAttempt E h idx).runs ω
    have hr := (slotTrialAttempt E h idx).restore ω hfail
    rw [hr] at h1
    exact h1.seq (multi_reject_runs h idxs _ hrest)

/-! ## 4. Comparison with existing `Ready.work` charge -/

/-- The per-branch copy/rewind reserve currently charged inside `TrialCost.Family.Ready.work` is
`(8 * WW E + 8) * L`. For every tape of length `L ≥ 2` (including every `stdOut E h`), this
reserve is strictly smaller than the actual `Cost.Runs`-verified restoration time
`stageTime (WW E) 1 L` of `resetWorkStage E`. -/
theorem existing_copyReserve_lt_resetTime {n : ℕ} (hn : 2 ≤ n) :
    (8 * WW E + 8) * n < stageTime (WW E) 1 n := by
  unfold stageTime
  have hw : 1 ≤ WW E := NeZero.pos (WW E)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 * (2 + m) - 1 = 2 * m + 3 by omega]
  nlinarith

theorem existing_copyReserve_lt_resetTime_stdOut (h : Fin k → ℤ) :
    (8 * WW E + 8) * (stdOut E h).length < (resetWorkStage E).time (stdOut E h) := by
  rw [resetWorkStage_time]
  refine existing_copyReserve_lt_resetTime E ?_
  rw [length_stdOut]
  have := one_le_inputLen h
  have := Prepare.two_le_headroom E
  omega

/-! ## 5. Non-duplicated expected linear time with `Cost.Runs`-verified restoration -/

/-- Branch code of slot `idx` using `slotTrialRewind E idx` (which includes the conditional
in-place work-track restoration on failure inside `Cost.Runs`). -/
noncomputable def rewindSlotCode (idx : Fin (Partition.maxBoxCount E)) : Code m where
  w := WW E
  prep := slotPrep E idx
  maskTracks := slotMaskTracks E
  prog := slotTrialRewind E idx
  outTracks := outW E
  K := slotTrialConst E idx + resetCellConst E + 1
  prep_bound := (slotPrep_linTime E idx).mono (by omega)
  bound := slotTrialRewind_rlinTime E idx

/-- Fixed list of all rewind-equipped slot codes, independent of `h`. -/
noncomputable def rewindSlotCodes : List (Code m) :=
  (List.finRange (Partition.maxBoxCount E)).map (rewindSlotCode E)

/-- Non-duplicated per-branch setup work: replaces the unproved `(8 * w + 8) * L` copy reserve in
`Ready.work` with the `Cost.Runs`-verified `(resetWorkStage E).time r.cs` (while keeping the
mask-preparation run `r.prep.time r.cs` and the unary mask-collection scan charge
`r.code.maskTracks.length * (8 * r.code.w + 8) * r.cs.length`). -/
noncomputable def rewindReadyWork (r : Ready m) : ℕ :=
  r.prep.time r.cs + r.code.maskTracks.length * (8 * r.code.w + 8) * r.cs.length +
    stageTime (WW E) 1 r.cs.length

/-- Non-duplicated setup time across a list of branches (replaces `Ready.work` with
`rewindReadyWork E`). -/
noncomputable def rewindSetupTime : List (Ready m) → ℕ
  | [] => 1
  | r :: rs => rewindReadyWork E r + 4 * r.marks.length + 1 + rewindSetupTime rs +
      scanTime r.marks (longest rs)

/-- Per-trial time with `Cost.Runs`-verified in-place restoration: `rewindSetupTime E` for mask
preparation and post-prep resets, `2 * header rs` for header dispatch, and `branchTime` using
`r.sample.cost` (which is `(slotTrialRewind E idx).time + 1`, charging the post-trial reset on
failure with no double counting). -/
noncomputable def rewindTime (rs : List (Ready m)) (ω : Stream) : ℕ :=
  rewindSetupTime E rs + 2 * header rs +
    branchTime (longest rs) (shiftBits (header rs) ω) (pick rs ω)

theorem rewindTime_congr (rs : List (Ready m)) (ω ω' : Stream)
    (h : ∀ i < Padding.wordLen (rs.map Ready.box), ω i = ω' i) :
    rewindTime E rs ω' = rewindTime E rs ω := by
  have e : Padding.wordLen (rs.map Ready.box) = header rs + (longest rs).length := by
    simp [Padding.wordLen, Padding.headerLen, header, longest_length]
  rw [e] at h
  have hp : pick rs ω' = pick rs ω := by
    unfold pick
    rw [Trial.takeBits_congr (ω := ω') (ω' := ω) (q := header rs)
      (fun i hi => (h i (by omega)).symm)]
  unfold rewindTime
  rw [hp]
  cases ha : pick rs ω with
  | none => rfl
  | some r =>
    have hl := pick_le ha
    simp only [branchTime, pad_length, shiftBits_add_eq]
    congr 3
    refine (r.sample.determined _ _ ?_).2.2
    intro i hi
    rw [(r.sample_spec _).1] at hi
    unfold shiftBits; apply h
    omega

/-- Fixed-word trial with non-duplicated in-place restoration cost. -/
noncomputable def rewindSampler (rs : List (Ready m)) : Trial (Fin m → ℕ) where
  result ω := body (longest rs) (pick rs ω) (shiftBits (header rs) ω)
  used ω := header rs + draws (longest rs) (pick rs ω) (shiftBits (header rs) ω)
  cost := rewindTime E rs
  determined ω ω' h := by
    rw [(family_spec rs ω).1] at h
    rw [(family_spec rs ω').2, (family_spec rs ω).2, (family_spec rs ω').1,
      (family_spec rs ω).1, Trial.takeBits_congr h]
    exact ⟨rfl, rfl, rewindTime_congr E rs ω ω' h⟩

theorem rewindSampler_spec (rs : List (Ready m)) (ω : Stream) :
    (rewindSampler E rs).used ω = Padding.wordLen (rs.map Ready.box) ∧
    (rewindSampler E rs).result ω =
      Padding.decode (rs.map Ready.box) (takeBits ω (Padding.wordLen (rs.map Ready.box))) :=
  family_spec rs ω

/-- Upper-bound weight per branch for `rewindReadyWork E`. -/
noncomputable def rewindWeight (c : Code m) : ℕ :=
  c.K + c.maskTracks.length * (8 * c.w + 8) + resetCellConst E + c.maskTracks.length

private theorem rewindReadyWork_bounds (r : Ready m) (ω : Stream) :
    rewindReadyWork E r + r.marks.length ≤ rewindWeight E r.code * r.cs.length ∧
    r.sample.cost ω ≤ rewindWeight E r.code * r.cs.length + 1 := by
  have ht := (r.code.bound r.cs ω r.marked).1
  have ⟨hp, hlen⟩ := r.code.prep_bound r.cs r.marked
  have hst := stageTime_le (w := WW E) (k := 1) (one_le_of_marked r.marked)
  have hst' : stageTime (WW E) 1 r.cs.length ≤ resetCellConst E * r.cs.length :=
    hst.trans (Nat.mul_le_mul_right _ (by unfold resetCellConst; omega))
  have hm : r.marks.length ≤ r.code.maskTracks.length * r.cs.length := by
    have hb := (r.bounds ω).1
    have hge : r.code.prep.time r.cs +
        (r.code.maskTracks.length + 1) * (8 * r.code.w + 8) * r.cs.length = r.work := rfl
    -- directly bound marks via `Ready.bounds` or `collect_length_le`
    clear hb hge
    rw [Ready.marks]
    have hfl : ∀ (ts : List (Fin r.code.w)) (cs : List (Cell r.code.w)),
        (ts.flatMap fun t => collect (track t cs)).length ≤ ts.length * cs.length := by
      intro ts cs
      induction ts with
      | nil => simp
      | cons t ts ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 : (collect (track t cs)).length ≤ cs.length :=
          (collect_length_le _).trans (by rw [length_track])
        omega
    simpa [hlen] using hfl r.code.maskTracks (r.code.prep.out r.cs)
  constructor
  · unfold rewindReadyWork rewindWeight Ready.prep
    simp only [Nat.add_mul]
    omega
  · exact Nat.add_le_add_right (ht.trans (Nat.mul_le_mul_right _ (by unfold rewindWeight; omega))) _

noncomputable def rewindFactor : List (Code m) → ℕ
  | [] => 1
  | c :: cs => 12 * (rewindWeight E c + rewindFactor cs + 1)

theorem rewindSetup_bound (rs : List (Ready m)) (n : ℕ) (hn : 1 ≤ n)
    (hs : ∀ r ∈ rs, r.cs.length ≤ n) :
    rewindSetupTime E rs ≤ rewindFactor E (rs.map Ready.code) * n ∧
    (longest rs).length ≤ rewindFactor E (rs.map Ready.code) * n ∧
    ∀ r ∈ rs, rewindWeight E r.code * n ≤ rewindFactor E (rs.map Ready.code) * n := by
  induction rs with
  | nil => simp [rewindFactor, rewindSetupTime, longest, hn]
  | cons r rs ih =>
    obtain ⟨ht, hl, hw⟩ := ih (fun s h => hs s (by simp [h]))
    have hb := (rewindReadyWork_bounds E r (fun _ => false)).1.trans
      (Nat.mul_le_mul_left _ (hs r (by simp)))
    simp only [rewindSetupTime, longest, (scan_spec _ _).2.2, (scan_spec _ _).1,
      List.map_cons, rewindFactor, Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    refine ⟨by omega, by omega, ?_⟩
    intro s h
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := hw s h
      omega

theorem rewindSampler_cost_le (codes : List (Code m)) :
    ∃ C, ∀ (rs : List (Ready m)), rs.map Ready.code = codes →
      ∀ n, 1 ≤ n → (∀ r ∈ rs, r.cs.length ≤ n) → ∀ ω, (rewindSampler E rs).cost ω ≤ C * n := by
  refine ⟨12 * rewindFactor E codes + 2 * Padding.fieldLen codes.length + 6, ?_⟩
  intro rs he n hn hs ω
  subst codes
  obtain ⟨ht, hl, hw⟩ := rewindSetup_bound E rs n hn hs
  have hh := Nat.mul_le_mul_left (2 * header rs) hn
  change rewindTime E rs ω ≤ _
  rw [rewindTime, List.length_map, ← show header rs = Padding.fieldLen rs.length from rfl,
      Nat.add_mul, Nat.add_mul, Nat.mul_assoc 12]
  cases ha : pick rs ω with
  | none => rw [branchTime, drawTime_eq]; omega
  | some r =>
    have hm : r ∈ rs := List.mem_of_getElem? ha
    have hb := (rewindReadyWork_bounds E r (shiftBits (pad (longest rs) (some r)).length
      (shiftBits (header rs) ω))).2
    have hu := (Nat.mul_le_mul_left (rewindWeight E r.code) (hs r hm)).trans (hw r hm)
    have hp := pick_le ha
    rw [branchTime, drawTime_eq, (scan_spec _ _).2.2, Ready.marks_length, max_eq_left hp]
    have hd := pad_length (longest rs) r
    omega

/-! ### Building `Ready` slots on `cleanOut E h` with `rewindSlotCode E idx` -/

private theorem not_prepWrites_maskW_of_ge (idx : Fin (Partition.maxBoxCount E)) {d : ℕ}
    (hd : d ≤ Branches.kernelDim E) {t : Fin (Branches.kernelDim E)} (ht : d ≤ t.val)
    (j : Fin d) : ¬ TrialCost.PrepWrites (slotLayout E idx d hd) j (maskW E t) := by
  rintro (h | h | h) <;>
    (have hv := congrArg Fin.val h
     simp only [slotLayout, Bounded.slotIdx, maskW, Fin.val_natAdd] at hv
     have := j.isLt; have := t.isLt; omega)

private theorem sum_fin_ite_lt {d D : ℕ} (hd : d ≤ D) (f : Fin d → ℕ) :
    ∑ t : Fin D, (if h : t.val < d then f ⟨t.val, h⟩ else 0) = ∑ j : Fin d, f j := by
  have h1 : ∑ t : Fin D, (if h : t.val < d then f ⟨t.val, h⟩ else 0) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin D => t.val < d),
        if h : t.val < d then f ⟨t.val, h⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> rfl
  rw [h1]
  refine Finset.sum_bij (fun t ht => ⟨t.val, (Finset.mem_filter.1 ht).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j _
    exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hd⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  · intro t ht
    have hlt : t.val < d := (Finset.mem_filter.1 ht).2
    simp [hlt]

theorem cleanSlotMarks_some (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    {S : Finset (Fin m)} {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hmem : (S, l) ∈ Prepare.shapeList m)
    (hTag : slotSel E idx (stdOut E h) = some ⟨(S, l), hl⟩) :
    ((rewindSlotCode E idx).maskTracks.flatMap fun t =>
      collect (track t ((rewindSlotCode E idx).prep.out (cleanOut E h)))).length =
      Padding.boxLen (((slotShape E S l hl).box (slotData E h idx S l hl)).toBox) := by
  have hsp := slotPrep_spec E idx (marked_cleanOut E h)
    (by rw [length_cleanOut]; exact shapeList_length_lt E h)
  rw [slotSel_cleanOut, hTag] at hsp
  obtain ⟨cs₃, hag₃, hout⟩ := hsp
  have hag_std : Agree E cs₃ (stdOut E h) := hag₃.trans (agree_cleanOut_stdOut E h)
  have hE := encodes_agree E h idx (S := S) (l := l) hl hag_std
  have hF : Fits (slotShape E S l hl) (slotData E h idx S l hl) cs₃.length :=
    hag_std.1 ▸ fits_slot E h idx hmem hl
  obtain ⟨_, hpres, hmask⟩ := prepL_spec _ (slotData E h idx S l hl).width _
    (List.nodup_finRange _) hE.marked (fun j _ => hE.width j)
    (slotData E h idx S l hl).width_pos hF.1
  change ((List.finRange (Branches.kernelDim E)).map (maskW E) |>.flatMap fun tr =>
    collect (track tr ((slotPrep E idx).out (cleanOut E h)))).length = _
  rw [hout, List.flatMap_map, List.length_flatMap, ← Fin.sum_univ_def]
  have hterm : ∀ t : Fin (Branches.kernelDim E),
      (collect (track (maskW E t) ((shapePrep E idx ⟨(S, l), hl⟩).out cs₃))).length =
      if ht : t.val < slotDim E S l then
        Padding.fieldLen ((slotData E h idx S l hl).width ⟨t.val, ht⟩) else 0 := by
    intro t
    split_ifs with ht
    · have hm := (hmask ⟨t.val, ht⟩ (List.mem_finRange _)).2
      have htr : maskW E t =
          (slotLayout E idx (slotDim E S l) (slotDim_le E S hl)).idx (.mask ⟨t.val, ht⟩) := rfl
      rw [htr, shapePrep, hm, Ready.collect_mask]
    · have htr := hpres (maskW E t) fun j _ =>
        not_prepWrites_maskW_of_ge E idx (slotDim_le E S hl) (by omega) j
      rw [shapePrep, htr, hag₃.2 (maskW E t) (maskW_ne_scrW E t), track_maskW_cleanOut,
        collect_replicate_false, List.length_nil]
  simp_rw [hterm]
  exact sum_fin_ite_lt (slotDim_le E S hl) fun j =>
    Padding.fieldLen ((slotData E h idx S l hl).width j)

theorem cleanSlotMarks_none (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (hTag : slotSel E idx (stdOut E h) = none) :
    ((rewindSlotCode E idx).maskTracks.flatMap fun t =>
      collect (track t ((rewindSlotCode E idx).prep.out (cleanOut E h)))).length =
      Padding.boxLen (emptyBox m) := by
  have hsp := slotPrep_spec E idx (marked_cleanOut E h)
    (by rw [length_cleanOut]; exact shapeList_length_lt E h)
  rw [slotSel_cleanOut, hTag] at hsp
  change ((List.finRange (Branches.kernelDim E)).map (maskW E) |>.flatMap fun tr =>
    collect (track tr ((slotPrep E idx).out (cleanOut E h)))).length = _
  rw [List.flatMap_map, List.length_flatMap, ← Fin.sum_univ_def, boxLen_emptyBox]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [hsp.2 (maskW E t) (maskW_ne_scrW E t), track_maskW_cleanOut, collect_replicate_false,
    List.length_nil]

theorem cleanSlotSample_some (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    {S : Finset (Fin m)} {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hmem : (S, l) ∈ Prepare.shapeList m)
    (hTag : slotSel E idx (stdOut E h) = some ⟨(S, l), hl⟩) (ω : Stream) :
    (stageTrial (rewindSlotCode E idx).prog (rewindSlotCode E idx).outTracks
        (marked_cleanOut E h)).used ω =
      Padding.boxLen (((slotShape E S l hl).box (slotData E h idx S l hl)).toBox) ∧
    (stageTrial (rewindSlotCode E idx).prog (rewindSlotCode E idx).outTracks
        (marked_cleanOut E h)).result ω =
      Padding.decode [((slotShape E S l hl).box (slotData E h idx S l hl)).toBox]
        (takeBits ω (Padding.boxLen (((slotShape E S l hl).box (slotData E h idx S l hl)).toBox))) := by
  have hs := slotTrial_spec E idx (marked_cleanOut E h)
    (by rw [length_cleanOut]; exact shapeList_length_lt E h)
  rw [slotSel_cleanOut, hTag] at hs
  obtain ⟨cs₃, hag₃, hs⟩ := hs
  obtain ⟨h1, h2, h3, -⟩ := hs ω
  have hag_std : Agree E cs₃ (stdOut E h) := hag₃.trans (agree_cleanOut_stdOut E h)
  have hE := encodes_agree E h idx (S := S) (l := l) hl hag_std
  have hF : Fits (slotShape E S l hl) (slotData E h idx S l hl) cs₃.length :=
    hag_std.1 ▸ fits_slot E h idx hmem hl
  have k₁ := trialOf_spec _ _ _ hE hF ω
  have ew : Padding.wordLen [((slotShape E S l hl).box (slotData E h idx S l hl)).toBox] =
      Padding.boxLen (((slotShape E S l hl).box (slotData E h idx S l hl)).toBox) := by
    simp [Padding.wordLen, Padding.headerLen, Padding.payloadLen]
  rw [ew] at k₁
  refine ⟨?_, ?_⟩
  · show (slotTrial E idx).used (cleanOut E h) ω = _
    rw [h2]
    exact k₁.1
  · have e₁ : (stageTrial (rewindSlotCode E idx).prog (rewindSlotCode E idx).outTracks
        (marked_cleanOut E h)).result ω =
        (trialOf (slotLayout E idx (slotDim E S l) (slotDim_le E S hl))
          (slotShape E S l hl) hE.marked).result ω := by
      simp only [stageTrial, trialOf, rewindSlotCode, slotTrialRewind, h1, h3]
      by_cases hb : (shapeTrial E idx ⟨(S, l), hl⟩).bit cs₃ ω = true
      · simp only [shapeTrial] at hb ⊢
        simp [hb]; rfl
      · simp only [shapeTrial] at hb ⊢
        simp [hb]
    exact e₁.trans k₁.2

theorem cleanSlotSample_none (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (hTag : slotSel E idx (stdOut E h) = none) (ω : Stream) :
    (stageTrial (rewindSlotCode E idx).prog (rewindSlotCode E idx).outTracks
        (marked_cleanOut E h)).used ω = Padding.boxLen (emptyBox m) ∧
    (stageTrial (rewindSlotCode E idx).prog (rewindSlotCode E idx).outTracks
        (marked_cleanOut E h)).result ω =
      Padding.decode [emptyBox m] (takeBits ω (Padding.boxLen (emptyBox m))) := by
  have hs := slotTrial_spec E idx (marked_cleanOut E h)
    (by rw [length_cleanOut]; exact shapeList_length_lt E h)
  rw [slotSel_cleanOut, hTag] at hs
  obtain ⟨h1, h2, -⟩ := hs ω
  refine ⟨?_, ?_⟩
  · show (slotTrial E idx).used (cleanOut E h) ω = _
    rw [boxLen_emptyBox]
    exact h2
  · simp only [stageTrial, rewindSlotCode, slotTrialRewind, h1, Bool.false_eq_true, ↓reduceIte,
      boxLen_emptyBox, takeBits, List.ofFn_zero, decode_emptyBox]

/-- Active prepared slot on `cleanOut E h` equipped with `rewindSlotCode E idx`. -/
noncomputable def cleanReadyOfSlot (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (S : Finset (Fin m)) (l : List (Fin m)) (hl : ∀ i, i ∈ l)
    (hmem : (S, l) ∈ Prepare.shapeList m)
    (hTag : slotSel E idx (stdOut E h) = some ⟨(S, l), hl⟩) : Ready m where
  code := rewindSlotCode E idx
  cs := cleanOut E h
  marked := marked_cleanOut E h
  box := ((slotShape E S l hl).box (slotData E h idx S l hl)).toBox
  marks_eq := cleanSlotMarks_some E h idx hl hmem hTag
  sample_eq := cleanSlotSample_some E h idx hl hmem hTag

/-- Inactive prepared slot on `cleanOut E h` equipped with `rewindSlotCode E idx`. -/
noncomputable def cleanEmptySlotReady (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (hTag : slotSel E idx (stdOut E h) = none) : Ready m where
  code := rewindSlotCode E idx
  cs := cleanOut E h
  marked := marked_cleanOut E h
  box := emptyBox m
  marks_eq := cleanSlotMarks_none E h idx hTag
  sample_eq := cleanSlotSample_none E h idx hTag

theorem mem_shapeList_of_slotSel {h : Fin k → ℤ} {idx : Fin (Partition.maxBoxCount E)}
    {q : Bounded.ValidShape m} (hTag : slotSel E idx (stdOut E h) = some q) :
    q.1 ∈ Prepare.shapeList m := by
  unfold slotSel Bounded.pairAt Bounded.selOf at hTag
  by_cases h0 : num (tagW E idx) (stdOut E h) ≤ 0
  · rw [ite_eq_left h0] at hTag; cases hTag
  · rw [ite_eq_right h0] at hTag
    cases hp : (Prepare.shapeList m)[(num (tagW E idx) (stdOut E h)).toNat - 1]? with
    | none => simp [hp] at hTag
    | some p =>
      simp only [hp, Option.bind_some] at hTag
      by_cases hl : ∀ i, i ∈ p.2
      · rw [dite_eq_left hl] at hTag
        injection hTag with hq
        rw [← hq]
        exact List.mem_of_getElem? hp
      · rw [dite_eq_right hl] at hTag; cases hTag

/-- Prepared slot `idx` on `cleanOut E h` in the fixed-header all-slots model. -/
noncomputable def cleanSlotReadyFull (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    Ready m :=
  match hTag : slotSel E idx (stdOut E h) with
  | none => cleanEmptySlotReady E h idx hTag
  | some q =>
    cleanReadyOfSlot E h idx q.1.1 q.1.2 q.2 (mem_shapeList_of_slotSel E hTag) hTag

theorem cleanSlotReadyFull_code (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    (cleanSlotReadyFull E h idx).code = rewindSlotCode E idx := by
  unfold cleanSlotReadyFull
  split <;> rfl

theorem cleanSlotReadyFull_cs (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    (cleanSlotReadyFull E h idx).code.w = WW E ∧
      HEq (cleanSlotReadyFull E h idx).cs (cleanOut E h) := by
  unfold cleanSlotReadyFull
  split <;> exact ⟨rfl, HEq.rfl⟩

theorem cleanSlotReadyFull_length (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    (cleanSlotReadyFull E h idx).cs.length = (stdOut E h).length := by
  unfold cleanSlotReadyFull
  split <;> exact length_cleanOut E h

theorem cleanSlotReadyFull_box (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    (cleanSlotReadyFull E h idx).box = (Bounded.slotReadyFull E h idx).box := by
  have h1 : ∀ r, slotReady E h idx = some r → (Bounded.slotReadyFull E h idx).box = r.box := by
    intro r hr; unfold Bounded.slotReadyFull; split <;> simp_all
  have h2 : slotReady E h idx = none → (Bounded.slotReadyFull E h idx).box = emptyBox m := by
    intro hr; unfold Bounded.slotReadyFull; split <;> simp_all [Bounded.emptySlotReady]
  cases hr : slotReady E h idx with
  | none =>
    rw [h2 hr]
    have hsel := (slotReady_none_iff_slotSel_none E h idx).1 hr
    unfold cleanSlotReadyFull
    split
    · rfl
    · rename_i q hTag; rw [hsel] at hTag; cases hTag
  | some r =>
    rw [h1 r hr]
    obtain ⟨S, l, hl, hmem, hTag, rfl⟩ := slotReady_eq_some E hr
    unfold cleanSlotReadyFull
    split
    · rename_i hnone; rw [hTag] at hnone; cases hnone
    · rename_i q hTag'
      have hq : q = ⟨(S, l), hl⟩ := Option.some.inj (hTag'.symm.trans hTag)
      subst hq
      rfl

/-- All `Partition.maxBoxCount E` slots on `cleanOut E h`, each using `rewindSlotCode E idx`. -/
noncomputable def cleanSlots (h : Fin k → ℤ) : List (Ready m) :=
  (List.finRange (Partition.maxBoxCount E)).map (cleanSlotReadyFull E h)

theorem cleanSlots_map_code (h : Fin k → ℤ) :
    (cleanSlots E h).map Ready.code = rewindSlotCodes E := by
  simp [cleanSlots, rewindSlotCodes, cleanSlotReadyFull_code]

theorem cleanSlots_map_box (h : Fin k → ℤ) :
    (cleanSlots E h).map Ready.box = (Bounded.stdSlots E h).map Ready.box := by
  simp only [cleanSlots, Bounded.stdSlots, List.map_map]
  exact List.map_congr_left fun idx _ => cleanSlotReadyFull_box E h idx

theorem cleanSlots_header (h : Fin k → ℤ) :
    header (cleanSlots E h) = Padding.fieldLen (Partition.maxBoxCount E) := by
  simp [header, cleanSlots]

theorem cleanSlots_cs {h : Fin k → ℤ} {r : Ready m} (hr : r ∈ cleanSlots E h) :
    r.code.w = WW E ∧ HEq r.cs (cleanOut E h) := by
  obtain ⟨idx, -, rfl⟩ := List.mem_map.1 hr
  exact cleanSlotReadyFull_cs E h idx

theorem cleanSlots_len_le (h : Fin k → ℤ) :
    ∀ r ∈ cleanSlots E h, r.cs.length ≤ (1 + headroom E + (slotMargin E + 1)) * inputLen h := by
  intro r hr
  obtain ⟨idx, -, rfl⟩ := List.mem_map.1 hr
  rw [cleanSlotReadyFull_length]
  exact stdOut_len_le_inputLen E h

/-- **Fixed-header all-slots execution with `Cost.Runs`-verified in-place work-track restoration.**
Preparation runs `cleanPrepProg E`; if empty, stops immediately with `sampleCost = 0`; otherwise
restarts `rewindSampler E (cleanSlots E h)`, whose cost charges the `Cost.Runs`-verified
`resetWorkStage E` after each mask preparation and conditionally after each failed trial, without
double-counting the old copy reserve. -/
noncomputable def rewindFixedExec (h : Fin k → ℤ) : Execution (Fin m → ℕ) :=
  if Partition.partitionBoxes E h = [] then
    { decision := .empty
      decideCost := cleanPrepTime E h
      sample := fun _ => none
      sampleCost := fun _ => 0
      bitsRead := fun _ => 0 }
  else
    Execution.ofTrial .finite (cleanPrepTime E h) (rewindSampler E (cleanSlots E h))

theorem rewindFixedExec_decideCost (h : Fin k → ℤ) :
    (rewindFixedExec E h).decideCost = cleanPrepTime E h := by
  unfold rewindFixedExec
  split_ifs <;> rfl

theorem rewindFixedExec_bit (h : Fin k → ℤ) :
    decide ((rewindFixedExec E h).decision ≠ .empty) =
      decide (Partition.partitionBoxes E h ≠ []) := by
  unfold rewindFixedExec
  split_ifs with h0 <;> simp [h0, Execution.ofTrial]

theorem rewindFixedExec_classify {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h)) :
    ClassifiesAs (fiber E h) (rewindFixedExec E h).decision := by
  unfold rewindFixedExec
  split_ifs with h0
  · exact (Partition.partitionBoxes_eq_nil_iff hb).2 h0
  · refine ⟨(Partition.partitionBoxes_represents hb).finite, ?_⟩
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    exact h0 ((Partition.partitionBoxes_eq_nil_iff hb).1 hemp)

theorem rewindFixedExec_empty_iff {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h)) :
    (rewindFixedExec E h).decision = .empty ↔ fiber E h = ∅ := by
  have hc := rewindFixedExec_classify E hb
  constructor
  · intro he; rw [he] at hc; exact hc
  · intro hS; exact hc.unique hS

theorem rewindFixedExec_uniform {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    (hne : (fiber E h).Nonempty) :
    UniformOutput fairBits (rewindFixedExec E h).sample (fiber E h) := by
  have hne_bs : Partition.partitionBoxes E h ≠ [] := fun h0 =>
    hne.ne_empty ((Partition.partitionBoxes_eq_nil_iff hb).2 h0)
  unfold rewindFixedExec
  rw [ite_eq_right hne_bs]
  have hrep : Box.Represents ((cleanSlots E h).map Ready.box) (fiber E h) := by
    rw [cleanSlots_map_box]; exact stdSlots_represents E hb
  exact Uniform.ofTrial_uniform_of_decode .finite (cleanPrepTime E h) hrep
    fun ω => (rewindSampler_spec E (cleanSlots E h) ω).2

theorem rewindFixedExec_halts {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    (hne : (fiber E h).Nonempty) :
    fairBits {ω | (rewindFixedExec E h).sample ω = none} = 0 := by
  have hne_bs : Partition.partitionBoxes E h ≠ [] := fun h0 =>
    hne.ne_empty ((Partition.partitionBoxes_eq_nil_iff hb).2 h0)
  unfold rewindFixedExec
  rw [ite_eq_right hne_bs]
  have hrep : Box.Represents ((cleanSlots E h).map Ready.box) (fiber E h) := by
    rw [cleanSlots_map_box]; exact stdSlots_represents E hb
  exact Uniform.ofTrial_halts_of_decode .finite (cleanPrepTime E h) hrep hne
    fun ω => (rewindSampler_spec E (cleanSlots E h) ω).2

theorem cleanSlots_cost_le :
    ∃ C : ℕ, ∀ (h : Fin k → ℤ) (ω : Stream),
      (rewindSampler E (cleanSlots E h)).cost ω ≤ C * inputLen h := by
  obtain ⟨K, hK⟩ := rewindSampler_cost_le E (rewindSlotCodes E)
  refine ⟨K * (1 + headroom E + (slotMargin E + 1)), fun h ω => ?_⟩
  rw [Nat.mul_assoc]
  have hn : 1 ≤ (1 + headroom E + (slotMargin E + 1)) * inputLen h :=
    Nat.mul_pos (by omega) (one_le_inputLen h)
  exact hK (cleanSlots E h) (cleanSlots_map_code E h) _ hn (cleanSlots_len_le E h) ω

theorem rewindFixedExec_sample_linear :
    ∃ C : ℕ, ∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) → (fiber E h).Nonempty →
      ∫⁻ ω, (rewindFixedExec E h).sampleCost ω ∂fairBits ≤ ((C * inputLen h : ℕ) : ℝ≥0∞) := by
  obtain ⟨K_trial, hK⟩ := cleanSlots_cost_le E
  refine ⟨Uniform.trialFactor E * K_trial, fun h hb hne => ?_⟩
  have hne_bs : Partition.partitionBoxes E h ≠ [] := fun h0 =>
    hne.ne_empty ((Partition.partitionBoxes_eq_nil_iff hb).2 h0)
  unfold rewindFixedExec
  rw [ite_eq_right hne_bs]
  dsimp only [Execution.ofTrial]
  have hrep : Box.Represents ((cleanSlots E h).map Ready.box) (fiber E h) := by
    rw [cleanSlots_map_box]; exact stdSlots_represents E hb
  have hsb := stdSlots_sizeBound E hb hne
  rw [← cleanSlots_map_box] at hsb
  have hdim := stdSlots_maxDim_le E h
  rw [← cleanSlots_map_box] at hdim
  have hp : ENNReal.ofReal (Uniform.minSuccProb E) ≤
      (rewindSampler E (cleanSlots E h)).succProb := by
    have h1 := Uniform.succProb_ge_of_sizeBound_le hrep hne
      (inv_pos.2 (Partition.minDensity_pos E)) hsb hdim
      (by show ((cleanSlots E h).map Ready.box).length ≤ Partition.maxBoxCount E; simp [cleanSlots])
      (fun ω => (rewindSampler_spec E (cleanSlots E h) ω).2)
    have heq : ((2 : ℝ) ^ (Branches.kernelDim E + 1) * (Partition.maxBoxCount E : ℝ) *
        (Partition.minDensity E)⁻¹)⁻¹ = Uniform.minSuccProb E := by
      unfold Uniform.minSuccProb
      rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    rwa [heq] at h1
  have hE : ∫⁻ ω, ((rewindSampler E (cleanSlots E h)).cost ω : ℝ≥0∞) ∂fairBits ≤
      ((K_trial * inputLen h : ℕ) : ℝ≥0∞) := by
    calc ∫⁻ ω, ((rewindSampler E (cleanSlots E h)).cost ω : ℝ≥0∞) ∂fairBits
        ≤ ∫⁻ _ω, ((K_trial * inputLen h : ℕ) : ℝ≥0∞) ∂fairBits :=
          lintegral_mono fun ω => by exact_mod_cast hK h ω
      _ = ((K_trial * inputLen h : ℕ) : ℝ≥0∞) := by simp
  have h1 : ∫⁻ ω, (rewindSampler E (cleanSlots E h)).totalCost ω ∂fairBits ≤
      ((K_trial * inputLen h : ℕ) : ℝ≥0∞) / ENNReal.ofReal (Uniform.minSuccProb E) :=
    (rewindSampler E (cleanSlots E h)).lintegral_restartSum_le
      ((rewindSampler E (cleanSlots E h)).determined_cost.comp _).measurable hE hp
  refine h1.trans ?_
  rw [div_eq_mul_inv, mul_comm, ← ENNReal.ofReal_inv_of_pos (Uniform.minSuccProb_pos E),
    Nat.mul_assoc, Nat.cast_mul, Nat.cast_mul]
  gcongr
  · have hle := ENNReal.ofReal_le_ofReal (Nat.le_ceil (Uniform.minSuccProb E)⁻¹)
    simpa [Uniform.trialFactor] using hle
  · rw [Nat.cast_mul]

theorem rewindFixedExec_totalTime_linear :
    ∃ C : ℕ, ∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) →
      ∫⁻ ω, Bounded.totalTime (rewindFixedExec E h) ω ∂fairBits ≤
        ((C * inputLen h : ℕ) : ℝ≥0∞) := by
  obtain ⟨C_samp, hS⟩ := rewindFixedExec_sample_linear E
  refine ⟨cleanPrepConst E + C_samp, fun h hb => ?_⟩
  by_cases hne : (fiber E h).Nonempty
  · refine (Bounded.lintegral_totalTime_le _ (hS h hb hne)).trans ?_
    rw [rewindFixedExec_decideCost, Nat.add_mul, Nat.cast_add]
    exact add_le_add_left (by exact_mod_cast cleanPrepTime_le E h) _
  · have hnil : Partition.partitionBoxes E h = [] :=
      (Partition.partitionBoxes_eq_nil_iff hb).1 (Set.not_nonempty_iff_eq_empty.1 hne)
    have ht : ∀ ω, Bounded.totalTime (rewindFixedExec E h) ω = (cleanPrepTime E h : ℝ≥0∞) :=
      fun ω => by simp [Bounded.totalTime, rewindFixedExec, hnil]
    simp_rw [ht]
    rw [lintegral_const, measure_univ, mul_one]
    exact_mod_cast (cleanPrepTime_le E h).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

/-- **Theorem (Bounded standard form with `Cost.Runs`-verified in-place restoration).**
For a fixed integer matrix `E`, there are constants `C_prep` and `C_time` depending only on `E`
such that, for every right-hand side `h` with `relax E h` bounded, `rewindFixedExec E h`:
1. runs `cleanPrepProg E` deterministically (0 random bits) in `decideCost ≤ C_prep * inputLen h`
   steps, leaving `cleanOut E h` when nonempty;
2. for every slot `idx`, `slotPrepReset E idx` and `slotTrialRewind E idx` run in `Cost.Runs` on
   `cleanOut E h` and restore the tape and head position bit-for-bit to
   `⟨rest (cleanOut E h) [], [], false⟩` on reset/failure with `0` extra random bits;
3. classifies `fiber E h` correctly, with `.empty` iff `fiber E h = ∅`;
4. if `fiber E h` is nonempty, outputs an exactly uniform point of `fiber E h` and halts almost
   surely;
5. has expected total time (preparation plus sampling, with actual in-place restoration costs and
   without double-counting the old copy reserve) at most `C_time * inputLen h`. -/
theorem bounded_rewind_fixed_standard_form :
    ∃ C_prep C_time : ℕ, ∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) →
      let e := rewindFixedExec E h
      (∀ ω, Runs (cleanPrepProg E) (prepInput E h) ω
          ⟨rest (if Partition.partitionBoxes E h ≠ [] then cleanOut E h else stdOut E h) [], [],
            decide (e.decision ≠ .empty)⟩ 0 e.decideCost) ∧
        e.decideCost ≤ C_prep * inputLen h ∧
        (∀ idx : Fin (Partition.maxBoxCount E), ∀ ω,
          Runs (slotTrialRewind E idx).prog ⟨rest (cleanOut E h) [], [], false⟩ ω
            ⟨rest ((slotTrialRewind E idx).out (cleanOut E h) ω) [], [],
              (slotTrialRewind E idx).bit (cleanOut E h) ω⟩
            ((slotTrialRewind E idx).used (cleanOut E h) ω)
            ((slotTrialRewind E idx).time (cleanOut E h) ω) ∧
          ((slotTrialRewind E idx).bit (cleanOut E h) ω = false →
            (slotTrialRewind E idx).out (cleanOut E h) ω = cleanOut E h)) ∧
        ClassifiesAs (fiber E h) e.decision ∧
        (e.decision = .empty ↔ fiber E h = ∅) ∧
        ((fiber E h).Nonempty →
          UniformOutput fairBits e.sample (fiber E h) ∧
            fairBits {ω | e.sample ω = none} = 0) ∧
        ∫⁻ ω, Bounded.totalTime e ω ∂fairBits ≤ ((C_time * inputLen h : ℕ) : ℝ≥0∞) := by
  obtain ⟨C_time, hT⟩ := rewindFixedExec_totalTime_linear E
  refine ⟨cleanPrepConst E, C_time, fun h hb => ?_⟩
  intro e
  refine ⟨fun ω => ?_, ?_, fun idx ω =>
      ⟨(slotTrialAttempt E h idx).runs ω, slotTrialRewind_restore_cleanOut E h idx ω⟩,
    rewindFixedExec_classify E hb, rewindFixedExec_empty_iff E hb,
    fun hne => ⟨rewindFixedExec_uniform E hb hne, rewindFixedExec_halts E hb hne⟩,
    hT h hb⟩
  · rw [rewindFixedExec_bit, rewindFixedExec_decideCost]
    exact cleanPrepProg_runs E h ω
  · rw [rewindFixedExec_decideCost]
    exact cleanPrepTime_le E h

/-! ## 6. Boundary examples: empty fiber, point fiber, and multiple rejections -/

section Examples

/-- Example matrix `x₀ + x₁ = h` for boundary checks. -/
def E_ex : Matrix (Fin 1) (Fin 2) ℤ := !![1, 1]

private theorem bounded_E_ex (h : Fin 1 → ℤ) : Bornology.IsBounded (relax E_ex h) :=
  Cone.isBounded_relax (by decide +kernel)

/-- **Empty fiber** (`x₀ + x₁ = -1`): `rewindFixedExec` decides `.empty` deterministically with
zero sampling cost and zero restarts. -/
theorem example_empty_fiber :
    (rewindFixedExec E_ex ![-1]).decision = .empty ∧
    (∀ ω, (rewindFixedExec E_ex ![-1]).sampleCost ω = 0) ∧
    (∀ ω, (rewindFixedExec E_ex ![-1]).bitsRead ω = 0) := by
  have hemp : fiber E_ex ![-1] = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false, mem_fiber]
    intro hx
    have h0 := congrFun hx 0
    simp [E_ex, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    omega
  have hdec : (rewindFixedExec E_ex ![-1]).decision = .empty :=
    (rewindFixedExec_empty_iff E_ex (bounded_E_ex ![-1])).2 hemp
  have hnil : Partition.partitionBoxes E_ex ![-1] = [] :=
    (Partition.partitionBoxes_eq_nil_iff (bounded_E_ex ![-1])).1 hemp
  exact ⟨hdec, fun ω => by simp [rewindFixedExec, hnil], fun ω => by simp [rewindFixedExec, hnil]⟩

/-- **Point fiber** (`x₀ + x₁ = 0`, so `fiber = {![0, 0]}`): `rewindFixedExec` classifies as
`.finite`, outputs `![0, 0]` uniformly, and halts almost surely. -/
theorem example_point_fiber :
    fiber E_ex ![0] = {![0, 0]} ∧
    (rewindFixedExec E_ex ![0]).decision = .finite ∧
    UniformOutput fairBits (rewindFixedExec E_ex ![0]).sample {![0, 0]} ∧
    fairBits {ω | (rewindFixedExec E_ex ![0]).sample ω = none} = 0 := by
  have hfib : fiber E_ex ![0] = {![0, 0]} := by
    ext x
    simp only [mem_fiber, Set.mem_singleton_iff]
    constructor
    · intro hx
      have h0 := congrFun hx 0
      simp [E_ex, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      funext i; fin_cases i <;> simp <;> omega
    · rintro rfl
      funext i; fin_cases i
      simp [E_ex, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hne : (fiber E_ex ![0]).Nonempty := by rw [hfib]; exact Set.singleton_nonempty _
  have hcl := rewindFixedExec_classify E_ex (bounded_E_ex ![0])
  have hdec : (rewindFixedExec E_ex ![0]).decision = .finite := by
    cases hd : (rewindFixedExec E_ex ![0]).decision with
    | empty =>
      rw [hd] at hcl
      exact absurd hcl hne.ne_empty
    | finite => rfl
    | infinite =>
      rw [hd] at hcl
      exact absurd (by rw [hfib]; exact Set.finite_singleton _) hcl
  have hunif := rewindFixedExec_uniform E_ex (bounded_E_ex ![0]) hne
  rw [hfib] at hunif
  exact ⟨hfib, hdec, hunif, rewindFixedExec_halts E_ex (bounded_E_ex ![0]) hne⟩

/-- **Multiple consecutive rejections**: on any inactive slot (or any sequence of failing trials),
running `n` consecutive `slotTrialRewind` attempts returns bit-for-bit to
`⟨rest (cleanOut E h) [], [], false⟩` in `Cost.Runs`. -/
theorem example_multi_reject_inactive (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (hnone : slotReady E h idx = none) (n : ℕ) (ω : Stream) :
    Runs (seqRewindTrials E (List.replicate n idx)) ⟨rest (cleanOut E h) [], [], false⟩ ω
      ⟨rest (cleanOut E h) [], [], false⟩ 0
      (seqRewindTime E h (List.replicate n idx) ω) := by
  have hsel : slotSel E idx (cleanOut E h) = none := by
    rw [slotSel_cleanOut]
    exact (slotReady_none_iff_slotSel_none E h idx).1 hnone
  have hfail : ∀ v, (slotTrialRewind E idx).bit (cleanOut E h) v = false ∧
      (slotTrialRewind E idx).used (cleanOut E h) v = 0 := by
    intro v
    have hs := slotTrial_spec E idx (marked_cleanOut E h)
      (by rw [length_cleanOut]; exact shapeList_length_lt E h)
    rw [hsel] at hs
    obtain ⟨hb, hu, -⟩ := hs v
    exact ⟨hb, hu⟩
  have hall : ∀ m v, AllReject E h (List.replicate m idx) v ∧
      seqRewindUsed E h (List.replicate m idx) v = 0 := by
    intro m
    induction m with
    | zero => intro v; exact ⟨trivial, rfl⟩
    | succ m ih =>
      intro v
      obtain ⟨hb, hu⟩ := hfail v
      obtain ⟨h1, h2⟩ := ih (shiftBits 0 v)
      refine ⟨⟨hb, ?_⟩, ?_⟩
      · simpa [hu] using h1
      · simp only [List.replicate_succ, seqRewindUsed, hu, Nat.zero_add]
        exact h2
  have hr := multi_reject_runs E h (List.replicate n idx) ω (hall n ω).1
  rwa [(hall n ω).2] at hr

end Examples

end LinearFiber.TrialRewind
