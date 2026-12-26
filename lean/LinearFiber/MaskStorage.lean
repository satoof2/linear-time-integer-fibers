module

public import LinearFiber.TrialRewind
public import LinearFiber.GroupPadding

@[expose] public section

namespace LinearFiber.MaskStorage

open Cost Cost.Unary Arithmetic Arithmetic.Transducer TrialCost TrialRewind MaskPadding
open Bounded (WW slotPrep stdOut maskW)

attribute [local instance] Bounded.neZero_add_right

variable {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)
variable (idx : Fin (Partition.maxBoxCount E)) (gs : List (Group (WW E)))

noncomputable def component (t : Fin (Branches.kernelDim E)) : Group (WW E) :=
  ⟨[maskW E t], none⟩

noncomputable def scan : Prog :=
  .seq (slotPrep E idx).prog (.seq (passProg gs)
    (.branch (resetWorkStageWith E true).prog (resetWorkStageWith E false).prog))

variable (h : Fin k → ℤ)

noncomputable def prepared := (slotPrep E idx).out (cleanOut E h)

noncomputable def draws := passDraws gs (prepared E idx h)

noncomputable def scanTime :=
  (slotPrep E idx).time (cleanOut E h) +
    (passTime (WW E) (prepared E idx h).length (draws E idx gs h) +
      (stageTime (WW E) 1 (prepared E idx h).length + 1))

private theorem pass_reset (S : Stage (WW E))
    (hout : cleanTape E (S.out (cleanOut E h)) = cleanOut E h)
    (saved : List Bool) (b : Bool) (v : Cost.Stream) :
    let cs := S.out (cleanOut E h)
    let n := passDraws gs cs
    Runs (.seq S.prog (.seq (passProg gs)
      (.branch (resetWorkStageWith E true).prog (resetWorkStageWith E false).prog)))
      ⟨rest (cleanOut E h) saved, [], b⟩ v
      ⟨rest (cleanOut E h) saved, [], zeros (List.replicate n ()) v⟩ n
      (S.time (cleanOut E h) + (passTime (WW E) cs.length n +
        (stageTime (WW E) 1 cs.length + 1))) := by
  have hm := marked_cleanOut E h
  have hp := S.marked _ hm
  have reset (r : Bool) (u : Cost.Stream) :
      Runs (.branch (resetWorkStageWith E true).prog (resetWorkStageWith E false).prog)
        ⟨rest (S.out (cleanOut E h)) saved, [], r⟩ u ⟨rest (cleanOut E h) saved, [], r⟩ 0
        (stageTime (WW E) 1 (S.out (cleanOut E h)).length + 1) := by
    have hr := (resetWorkStageWith E r).runs hp saved r u
    rw [resetWorkStageWith_out, resetWorkStageWith_bit, resetWorkStageWith_time, hout] at hr
    cases r <;> exact Runs.branch hr
  have p := S.runs hm saved b v
  have q := passProg_runs gs hp saved (S.bit (cleanOut E h)) (shiftBits 0 v)
  simpa only [MaskPadding.shiftBits_zero, Nat.zero_add, Nat.add_zero] using p.seq (q.seq (reset _ _))

/-- The suffix may already contain a saved mask. Every step leaves it intact. -/
theorem scan_runs (saved : List Bool) (b : Bool) (v : Cost.Stream) :
    Runs (scan E idx gs) ⟨rest (cleanOut E h) saved, [], b⟩ v
      ⟨rest (cleanOut E h) saved, [], zeros (List.replicate (draws E idx gs h) ()) v⟩
      (draws E idx gs h) (scanTime E idx gs h) := by
  apply pass_reset E gs h (slotPrep E idx) _ saved b v
  simpa only [resetWorkStage_out] using resetWorkStage_after_slotPrep_cleanOut E h idx

theorem component_draws (t : Fin (Branches.kernelDim E)) (cs : List (Cell (WW E))) :
    passDraws [component E t] cs = (collect (track (maskW E t) cs)).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [passDraws, ih]
    cases hc : c (maskW E t) <;>
      simp [component, cellDraws, Group.need, selBit, track, collect, hc, Nat.add_comm]

theorem components_draws (ts : List (Fin (Branches.kernelDim E))) :
    draws E idx (ts.map (component E)) h =
      ((ts.map (maskW E)).flatMap (fun j => collect (track j (prepared E idx h)))).length := by
  unfold draws
  induction ts with
  | nil =>
    change passDraws [] (prepared E idx h) = 0
    generalize prepared E idx h = cs
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [passDraws, cellDraws, ih]
  | cons t ts ih =>
    rw [List.map_cons, passDraws_cons_group, component_draws, ih]
    simp

noncomputable def scanConst :=
  (Bounded.slotTrialConst E idx + (11 * WW E + 30 + 2 * gs.length)) *
    (1 + Prepare.headroom E + (Bounded.slotMargin E + 1)) + resetInputConst E + 1

theorem scanTime_le : scanTime E idx gs h ≤ scanConst E idx gs * inputLen h := by
  have hm := marked_cleanOut E h
  have p := (Bounded.slotPrep_linTime E idx _ hm).1
  have q := passProg_time_le gs ((slotPrep E idx).marked _ hm)
  have r := resetWorkStage_time_le_inputLen E h
  rw [resetWorkStage_time] at r
  unfold scanTime draws prepared
  rw [(slotPrep_preservesData E idx (cleanOut E h)).1, length_cleanOut] at q ⊢
  rw [length_cleanOut] at p
  unfold scanConst
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  have len := stdOut_len_le_inputLen E h
  have a := p.trans (Nat.mul_le_mul_left _ len)
  have b := q.trans (Nat.mul_le_mul_left _ len)
  have := one_le_inputLen h
  omega

noncomputable def allComponents := (List.finRange (Branches.kernelDim E)).map (component E)

theorem draws_some {S : Finset (Fin m)} {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hmem : (S, l) ∈ Prepare.shapeList m)
    (hTag : Bounded.slotSel E idx (stdOut E h) = some ⟨(S, l), hl⟩) :
    draws E idx (allComponents E) h =
      Padding.boxLen ((Bounded.slotShape E S l hl).box (Bounded.slotData E h idx S l hl)).toBox := by
  unfold allComponents
  rw [components_draws]
  exact cleanSlotMarks_some E h idx hl hmem hTag

theorem draws_none (hTag : Bounded.slotSel E idx (stdOut E h) = none) :
    draws E idx (allComponents E) h = Padding.boxLen (Family.emptyBox m) := by
  unfold allComponents
  rw [components_draws]
  exact cleanSlotMarks_none E h idx hTag

/-- A caller may overwrite this track. Keep the marker and avoid reset targets. -/
structure Destination where
  pos : Fin (WW E)
  nonzero : pos ≠ 0
  kept : isWorkTrack E pos = false

open Prepare (trackIdx Track)

noncomputable def scratch : Destination E where
  pos := Fin.castAdd (Bounded.trialExtra E)
    (trackIdx (Track.scr1 : Track k m (Branches.kernelDim E) (Partition.maxBoxCount E)))
  nonzero := Bounded.castAdd_ne_zero_ww E (Prepare.trackIdx_ne_zero (by simp))
  kept := by
    simp only [isWorkTrack, decide_eq_false_iff_not, not_or, not_le]
    refine ⟨?_, (trackIdx (Track.scr1 : Track k m (Branches.kernelDim E) (Partition.maxBoxCount E))).isLt⟩
    intro heq
    have eq := congrArg Fin.val heq
    simp [Bounded.scrW, trackIdx] at eq

variable (dst : Destination E) (t : Fin (Branches.kernelDim E))

noncomputable def copyCell (c : Cell (WW E)) : Cell (WW E) :=
  fun j => if j = dst.pos then c (maskW E t) else c j

noncomputable def copyTransducer : Transducer (WW E) Unit where
  code := unitCode
  init := ()
  step _ c := ((), copyCell E dst t c)
  step_dec _ _ := rfl

noncomputable def copyStage : Stage (WW E) :=
  (copyTransducer E dst t).rightStage (fun _ => false) (fun _ => rfl)
    (fun _ _ => ite_eq_right dst.nonzero.symm)

theorem copy_out (cs : List (Cell (WW E))) :
    (copyStage E dst t).out cs = cs.map (copyCell E dst t) := by
  change ((copyTransducer E dst t).run () cs).2 = _
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [Transducer.run, copyTransducer, List.map_cons]
    exact congrArg (copyCell E dst t c :: ·) ih

theorem copy_linear : LinTime (copyStage E dst t) (resetCellConst E) := by
  intro cs hm
  exact ⟨(resetWorkStage_linTime E cs hm).1, by rw [copy_out, List.length_map]⟩

/- Prepare, save one component, clean work tracks, then prepare and reset another slot. -/
variable (next : Fin (Partition.maxBoxCount E))

noncomputable def saveAcross : Stage (WW E) :=
  (slotPrep E idx).seq ((copyStage E dst t).seq
    ((resetWorkStage E).seq (slotPrepReset E next)))

noncomputable def stored :=
  cleanTape E ((prepared E idx h).map (copyCell E dst t))

theorem stored_track (j : Fin (WW E)) :
    track j (stored E idx h dst t) =
      if j = dst.pos then track (maskW E t) (prepared E idx h) else track j (cleanOut E h) := by
  unfold stored
  by_cases hj : j = dst.pos
  · subst j
    rw [track_cleanTape_of_not_work E dst.kept]
    simp [track, List.map_map, Function.comp_def, copyCell]
  · rw [ite_eq_right hj]
    have eq : cleanTape E (prepared E idx h) = cleanOut E h := by
      simpa only [prepared, resetWorkStage_out] using resetWorkStage_after_slotPrep_cleanOut E h idx
    conv => rhs; rw [← eq]
    simp [track, cleanTape, List.map_map, Function.comp_def, cleanCell, copyCell, hj]

theorem saveAcross_out :
    (saveAcross E idx dst t next).out (cleanOut E h) = stored E idx h dst t := by
  simp only [saveAcross, slotPrepReset, Stage.seq, resetWorkStage_after_slotPrep]
  rw [resetWorkStage_out, cleanTape_idem, copy_out]
  rfl

theorem saved_during_prep :
    track dst.pos ((slotPrep E next).out (stored E idx h dst t)) =
      track (maskW E t) (prepared E idx h) := by
  rw [(slotPrep_preservesData E next _).2 dst.pos dst.kept, stored_track, ite_eq_left rfl]

theorem saveAcross_runs (saved : List Bool) (b : Bool) (v : Cost.Stream) :
    Runs (saveAcross E idx dst t next).prog ⟨rest (cleanOut E h) saved, [], b⟩ v
      ⟨rest (stored E idx h dst t) saved, [], false⟩ 0
      ((saveAcross E idx dst t next).time (cleanOut E h)) := by
  have run := (saveAcross E idx dst t next).runs (marked_cleanOut E h) saved b v
  rw [saveAcross_out] at run
  exact run

theorem saveAcross_time_le :
    (saveAcross E idx dst t next).time (cleanOut E h) ≤
      (Bounded.slotTrialConst E idx + (resetCellConst E + (resetCellConst E +
        (Bounded.slotTrialConst E next + resetCellConst E)))) *
        (1 + Prepare.headroom E + (Bounded.slotMargin E + 1)) * inputLen h := by
  have bound := (Bounded.slotPrep_linTime E idx).seq ((copy_linear E dst t).seq
    ((resetWorkStage_linTime E).seq ((Bounded.slotPrep_linTime E next).seq
      (resetWorkStage_linTime E))))
  have ht := (bound _ (marked_cleanOut E h)).1
  rw [length_cleanOut] at ht
  rw [Nat.mul_assoc]
  exact ht.trans (Nat.mul_le_mul_left _ (stdOut_len_le_inputLen E h))

structure Entry where
  slot : Fin (Partition.maxBoxCount E)
  dest : Destination E
  field : Fin (Branches.kernelDim E)

variable (e : Entry E) (es : List (Entry E))

noncomputable def write : Stage (WW E) :=
  (slotPrep E e.slot).seq ((copyStage E e.dest e.field).seq (resetWorkStage E))

noncomputable def writeCost :=
  Bounded.slotTrialConst E e.slot + (resetCellConst E + resetCellConst E)

theorem write_linear : LinTime (write E e) (writeCost E e) :=
  (Bounded.slotPrep_linTime E e.slot).seq
    ((copy_linear E e.dest e.field).seq (resetWorkStage_linTime E))

theorem write_track (cs : List (Cell (WW E))) (d : Destination E) :
    track d.pos ((write E e).out cs) =
      if d.pos = e.dest.pos then track (maskW E e.field) ((slotPrep E e.slot).out cs)
      else track d.pos cs := by
  simp only [write, Stage.seq, resetWorkStage_out, track_cleanTape_of_not_work E d.kept, copy_out]
  split <;> rename_i hj
  · simp [track, List.map_map, Function.comp_def, copyCell, hj]
  · rw [← (slotPrep_preservesData E e.slot cs).2 d.pos d.kept]
    simp [track, List.map_map, Function.comp_def, copyCell, hj]

/-- Each expected column is checked on the actual input of its preparation. -/
def Captures (expected : Entry E → List Bool) :
    List (Entry E) → List (Cell (WW E)) → Prop
  | [], _ => True
  | a :: tail, cs =>
    track (maskW E a.field) ((slotPrep E a.slot).out cs) = expected a ∧
      Captures expected tail ((write E a).out cs)

noncomputable def store : List (Entry E) → Stage (WW E)
  | [] => resetWorkStage E
  | a :: tail => (write E a).seq (store tail)

theorem store_linear :
    LinTime (store E es) ((es.map (writeCost E)).sum + resetCellConst E) := by
  induction es with
  | nil => simpa [store] using resetWorkStage_linTime E
  | cons a tail ih =>
    simp only [store, List.map_cons, List.sum_cons, Nat.add_assoc]
    exact (write_linear E a).seq ih

theorem store_preserves (cs : List (Cell (WW E))) (d : Destination E)
    (hfresh : d.pos ∉ es.map (fun a => a.dest.pos)) :
    track d.pos ((store E es).out cs) = track d.pos cs := by
  induction es generalizing cs with
  | nil => simp [store, track_cleanTape_of_not_work E d.kept]
  | cons a tail ih =>
    rw [List.map_cons, List.mem_cons, not_or] at hfresh
    simp only [store, Stage.seq, ih _ hfresh.2, write_track, ite_eq_right hfresh.1]

theorem store_tracks (expected : Entry E → List Bool) (cs : List (Cell (WW E)))
    (hd : (es.map (fun a => a.dest.pos)).Nodup) (hc : Captures E expected es cs)
    (he : e ∈ es) : track e.dest.pos ((store E es).out cs) = expected e := by
  induction es generalizing cs with
  | nil => simp at he
  | cons a tail ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    rw [Captures] at hc
    simp only [store, Stage.seq]
    rcases List.mem_cons.mp he with rfl | htail
    · rw [store_preserves _ _ _ _ hd.1, write_track, ite_eq_left rfl]
      exact hc.1
    · exact ih _ hd.2 hc.2 htail

noncomputable def storeScan := Prog.seq (store E es).prog (passProg gs)

theorem storeScan_runs (saved : List Bool) (b : Bool) (v : Cost.Stream) :
    let cs := (store E es).out (cleanOut E h)
    let n := passDraws gs cs
    Runs (storeScan E gs es) ⟨rest (cleanOut E h) saved, [], b⟩ v
      ⟨rest cs saved, [], zeros (List.replicate n ()) v⟩ n
      ((store E es).time (cleanOut E h) + passTime (WW E) cs.length n) := by
  have hm := marked_cleanOut E h
  have p := (store E es).runs hm saved b v
  have q := passProg_runs gs ((store E es).marked _ hm) saved
    ((store E es).bit (cleanOut E h)) (shiftBits 0 v)
  simpa only [storeScan, Nat.zero_add, MaskPadding.shiftBits_zero] using p.seq q

theorem storeScan_time_le :
    let cs := (store E es).out (cleanOut E h)
    (store E es).time (cleanOut E h) + passTime (WW E) cs.length (passDraws gs cs) ≤
      ((es.map (writeCost E)).sum + resetCellConst E + (11 * WW E + 30 + 2 * gs.length)) *
        (1 + Prepare.headroom E + (Bounded.slotMargin E + 1)) * inputLen h := by
  have hm := marked_cleanOut E h
  obtain ⟨hp, hl⟩ := store_linear E es _ hm
  have hq := passProg_time_le gs ((store E es).marked _ hm)
  dsimp only
  rw [hl] at hq ⊢
  rw [Nat.mul_assoc]
  have len := stdOut_len_le_inputLen E h
  rw [← length_cleanOut] at len
  exact (Nat.add_le_add hp hq).trans (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_left _ len)

/-- For a common longest branch, feed the saved columns directly to the group pass. -/
theorem store_group_draws {r n : ℕ} (layout : Fin r → Fin n → Entry E)
    (expected : Entry E → List Bool) (f : Fin r → Fin n → ℕ) (a : Option (Fin r))
    (hd : (es.map (fun x => x.dest.pos)).Nodup)
    (hc : Captures E expected es (cleanOut E h))
    (hm : ∀ j u, layout j u ∈ es)
    (hp : ∀ j u, expected (layout j u) = List.replicate (f j u) true ++
      List.replicate ((cleanOut E h).length - f j u) false)
    (j₀ : Fin r) (hdom : ∀ j u, f j u ≤ f j₀ u) :
    passDraws (GroupPadding.compGroups (fun j u => (layout j u).dest.pos) a)
      ((store E es).out (cleanOut E h)) =
      ∑ u, f j₀ u - ∑ u, GroupPadding.selComp f a u := by
  apply GroupPadding.passDraws_compGroups _ f a _ j₀ hdom
  intro j u
  rw [store_tracks E _ es expected _ hd hc (hm j u), hp,
    (store_linear E es _ (marked_cleanOut E h)).2]

open Bounded (slotSel slotDim slotData tagW widT trialExtra offT slotLayout slotDim_le)

/-- Offsets are not read by mask preparation. This layout consumes their contents. -/
noncomputable def offsetEntry : Entry E where
  slot := idx
  field := t
  dest := {
    pos := Fin.castAdd (trialExtra E) (offT E idx (Fin.castLE (Partition.kernelDim_le E) t))
    nonzero := Bounded.castAdd_ne_zero_ww E (Prepare.trackIdx_ne_zero (by simp))
    kept := by
      simp only [isWorkTrack, decide_eq_false_iff_not, not_or, not_le]
      exact ⟨Bounded.offW_ne_scrW E idx _, (offT E idx (Fin.castLE (Partition.kernelDim_le E) t)).isLt⟩ }

abbrev Key := Fin (Partition.maxBoxCount E) × Fin (Branches.kernelDim E)

noncomputable def entries (keys : List (Key E)) :=
  keys.map fun p => offsetEntry E p.1 p.2

noncomputable def keys : List (Key E) := Finset.univ.toList

theorem entries_distinct :
    ((entries E (keys E)).map (fun a => a.dest.pos)).Nodup := by
  rw [entries, List.map_map]
  apply List.Nodup.map _ (Finset.nodup_toList _)
  rintro ⟨i,u⟩ ⟨j,v⟩ heq
  have eq := Prepare.trackIdx_injective (Fin.castAdd_injective _ _ heq)
  change Track.boxOff i (Fin.castLE (Partition.kernelDim_le E) u) =
    (Track.boxOff j (Fin.castLE (Partition.kernelDim_le E) v) :
      Track k m (Branches.kernelDim E) (Partition.maxBoxCount E)) at eq
  obtain ⟨hi, ht⟩ := Track.boxOff.inj eq
  exact Prod.ext hi (Fin.ext (congrArg (@Fin.val m) ht))

noncomputable def widthTrack :=
  Fin.castAdd (trialExtra E) (widT E idx t)

structure Inputs (cs : List (Cell (WW E))) : Prop where
  marked : Marked cs
  len : cs.length = (stdOut E h).length
  tag : ∀ i, num (tagW E i) cs = num (tagW E i) (stdOut E h)
  width : ∀ i u, num (widthTrack E i u) cs = num (widthTrack E i u) (stdOut E h)
  blank : ∀ u, track (maskW E u) cs = List.replicate cs.length false

theorem clean_inputs : Inputs E h (cleanOut E h) := by
  have agree := agree_cleanOut_stdOut E h
  exact ⟨marked_cleanOut E h, agree.1, fun i => agree.num_eq (Bounded.tagW_ne_scrW E i),
    fun i u => agree.num_eq (Bounded.widW_ne_scrW E i u), track_maskW_cleanOut E h⟩

theorem write_inputs {cs : List (Cell (WW E))} (hc : Inputs E h cs) :
    Inputs E h ((write E (offsetEntry E idx t)).out cs) := by
  have keep (j : Fin (WW E)) (hj : isWorkTrack E j = false)
      (hne : j ≠ (offsetEntry E idx t).dest.pos) :
      num j ((write E (offsetEntry E idx t)).out cs) = num j cs := by
    have orig := (slotPrep_preservesData E idx cs).2 j hj
    unfold num
    simp only [write, Stage.seq, resetWorkStage_out, track_cleanTape_of_not_work E hj, copy_out]
    apply num_congr
    change track j (((slotPrep E idx).out cs).map _) = _
    rw [← orig]
    simp [track, List.map_map, Function.comp_def, copyCell, hne]
  refine ⟨(write E _).marked _ hc.marked, ((write_linear E _ _ hc.marked).2).trans hc.len,
    fun i => (keep _ ?_ ?_).trans (hc.tag i), fun i u => (keep _ ?_ ?_).trans (hc.width i u), ?_⟩
  · simp only [isWorkTrack, decide_eq_false_iff_not, not_or, not_le]
    exact ⟨Bounded.tagW_ne_scrW E i, (Bounded.tagT E i).isLt⟩
  · intro heq
    cases Prepare.trackIdx_injective (Fin.castAdd_injective _ _ heq)
  · simp only [isWorkTrack, decide_eq_false_iff_not, not_or, not_le]
    exact ⟨Bounded.widW_ne_scrW E i u, (widT E i u).isLt⟩
  · intro heq
    cases Prepare.trackIdx_injective (Fin.castAdd_injective _ _ heq)
  · intro u
    simp only [write, Stage.seq, resetWorkStage_out, track_cleanTape_of_work E (isWorkTrack_maskW E u),
      length_cleanTape]

noncomputable def fieldSize :=
  match slotSel E idx (stdOut E h) with
  | none => 0
  | some ⟨(S,l), hl⟩ =>
    if ht : t.val < slotDim E S l then
      Padding.fieldLen ((slotData E h idx S l hl).width ⟨t.val, ht⟩)
    else 0

noncomputable def column :=
  List.replicate (fieldSize E idx h t) true ++
    List.replicate ((stdOut E h).length - fieldSize E idx h t) false

private theorem unused_mask {d : ℕ} (hd : d ≤ Branches.kernelDim E) (ht : d ≤ t.val)
    (j : Fin d) : ¬ PrepWrites (slotLayout E idx d hd) j (maskW E t) := by
  rintro (eq | eq | eq) <;>
    (have hv := congrArg Fin.val eq
     simp only [slotLayout, Bounded.slotIdx, maskW, Fin.val_natAdd] at hv
     have := j.isLt
     have := t.isLt
     omega)

/-- The output tracks are unused during preparation. -/
noncomputable def acc := Bounded.outW E (Fin.castLE (Partition.kernelDim_le E) t)

theorem acc_work : isWorkTrack E (acc E t) = true := isWorkTrack_natAdd E _

theorem acc_ne_scr : acc E t ≠ Bounded.scrW E :=
  (Bounded.castAdd_ne_natAdd _ _).symm

private theorem unused_acc {d : ℕ} (hd : d ≤ Branches.kernelDim E) (j : Fin d) :
    ¬ PrepWrites (slotLayout E idx d hd) j (acc E t) := by
  rintro (eq | eq | eq) <;>
    (have hv := congrArg Fin.val eq
     simp only [slotLayout, Bounded.slotIdx, acc, Bounded.outW, Fin.val_natAdd, Fin.val_castLE] at hv
     have := j.isLt
     omega)

theorem prep_tracks {cs : List (Cell (WW E))} (hc : Inputs E h cs) :
    track (maskW E t) ((slotPrep E idx).out cs) = column E idx h t ∧
    track (acc E t) ((slotPrep E idx).out cs) = track (acc E t) cs := by
  have spec := Bounded.slotPrep_spec E idx hc.marked
    (by rw [hc.len]; exact Bounded.shapeList_length_lt E h)
  have sel : slotSel E idx cs = slotSel E idx (stdOut E h) := by
    unfold slotSel
    rw [hc.tag]
  rw [sel] at spec
  unfold column fieldSize
  cases hs : slotSel E idx (stdOut E h) with
  | none =>
    rw [hs] at spec
    have agree : Bounded.Agree E ((slotPrep E idx).out cs) cs := spec
    refine ⟨?_, agree.2 _ (acc_ne_scr E t)⟩
    rw [agree.2 _ (Bounded.maskW_ne_scrW E t), hc.blank, hc.len]
    simp
  | some q =>
    have mem := mem_shapeList_of_slotSel E hs
    rcases q with ⟨⟨S,l⟩,hl⟩
    rw [hs] at spec
    obtain ⟨mid, agree, out⟩ := spec
    have len := agree.1.trans hc.len
    have fits := Bounded.fits_slot E h idx mem hl
    have enc := Bounded.encodes_agree E h idx (S := S) (l := l) hl
      (agree_cleanOut_stdOut E h)
    have widths : ∀ j, num ((slotLayout E idx (slotDim E S l) (slotDim_le E S hl)).idx
        (.wid j)) mid = (slotData E h idx S l hl).width j := by
      intro j
      let u := Fin.castLE (slotDim_le E S hl) j
      exact (agree.num_eq (Bounded.widW_ne_scrW E idx u)).trans
        ((hc.width idx u).trans (((clean_inputs E h).width idx u).symm.trans (enc.width j)))
    obtain ⟨_, keep, masks⟩ := prepL_spec (slotLayout E idx _ (slotDim_le E S hl))
      (slotData E h idx S l hl).width _ (List.nodup_finRange _) (agree.marked hc.marked)
      (fun j _ => widths j) (slotData E h idx S l hl).width_pos (by rw [len]; exact fits.1)
    rw [out, Bounded.shapePrep]
    refine ⟨?_, (keep _ (fun j _ => unused_acc E idx t _ j)).trans (agree.2 _ (acc_ne_scr E t))⟩
    dsimp only
    split_ifs with ht
    · have hm := (masks ⟨t.val, ht⟩ (List.mem_finRange _)).2
      rw [len] at hm
      exact hm
    · rw [keep _ (fun j _ => unused_mask E idx t (slotDim_le E S hl) (Nat.le_of_not_gt ht) j),
        agree.2 _ (Bounded.maskW_ne_scrW E t), hc.blank, hc.len]
      simp

theorem prep_column {cs : List (Cell (WW E))} (hc : Inputs E h cs) :
    track (maskW E t) ((slotPrep E idx).out cs) = column E idx h t := by
  exact (prep_tracks E idx h t hc).1

theorem offset_captures (pairs : List (Key E)) {cs : List (Cell (WW E))} (hc : Inputs E h cs) :
    Captures E (fun a => column E a.slot h a.field) (entries E pairs) cs := by
  induction pairs generalizing cs with
  | nil => trivial
  | cons p tail ih =>
    exact ⟨prep_column E p.1 h p.2 hc, ih (write_inputs E p.1 h p.2 hc)⟩

noncomputable def allEntries := entries E (keys E)

theorem offset_mem : offsetEntry E idx t ∈ allEntries E := by
  exact List.mem_map.mpr ⟨(idx,t), by simp [keys], rfl⟩

noncomputable def table := (store E (allEntries E)).out (cleanOut E h)

noncomputable def position := (offsetEntry E idx t).dest.pos

theorem table_length : (table E h).length = (stdOut E h).length :=
  ((store_linear E (allEntries E) _ (marked_cleanOut E h)).2).trans (length_cleanOut E h)

/-- All slots and components are available simultaneously, including empty columns. -/
theorem table_prefix :
    track (position E idx t) (table E h) = List.replicate (fieldSize E idx h t) true ++
      List.replicate ((table E h).length - fieldSize E idx h t) false := by
  rw [table_length]
  exact store_tracks E (offsetEntry E idx t) (allEntries E) _ _ (entries_distinct E)
    (offset_captures E h _ (clean_inputs E h)) (offset_mem E idx t)

theorem table_draws (a : Option (Fin (Partition.maxBoxCount E)))
    (hdom : ∀ j u, fieldSize E j h u ≤ fieldSize E idx h u) :
    passDraws (GroupPadding.compGroups (position E) a) (table E h) =
      ∑ u, fieldSize E idx h u - ∑ u, GroupPadding.selComp (fun j => fieldSize E j h) a u :=
  GroupPadding.passDraws_compGroups (position E) (fun j => fieldSize E j h) a
    (fun j u => table_prefix E j h u) idx hdom

theorem field_sum :
    Padding.boxLen (cleanSlotReadyFull E h idx).box = ∑ u, fieldSize E idx h u := by
  have size : Padding.boxLen (cleanSlotReadyFull E h idx).box =
      draws E idx (allComponents E) h := by
    unfold cleanSlotReadyFull
    split
    · rename_i hs
      exact (draws_none E idx h hs).symm
    · rename_i q hs
      exact (draws_some E idx h q.2 (mem_shapeList_of_slotSel E hs) hs).symm
  rw [size, allComponents, components_draws, List.flatMap_map, List.length_flatMap,
    ← Fin.sum_univ_def]
  apply Finset.sum_congr rfl
  intro u _
  change (collect (track (maskW E u) ((slotPrep E idx).out (cleanOut E h)))).length = _
  rw [prep_column E idx h u (clean_inputs E h), column]
  generalize (stdOut E h).length - fieldSize E idx h u = z
  generalize fieldSize E idx h u = n
  induction n with
  | zero => simp [Family.collect_replicate_false]
  | succ n ih => simp [List.replicate_succ, collect, ih]

noncomputable def slotIndex (j : Fin (cleanSlots E h).length) : Fin (Partition.maxBoxCount E) :=
  Fin.cast (by simp [cleanSlots]) j

theorem clean_box_sum (j : Fin (cleanSlots E h).length) :
    Padding.boxLen (cleanSlots E h)[j].box = ∑ u, fieldSize E (slotIndex E h j) h u := by
  rw [← field_sum]
  change Padding.boxLen (cleanSlots E h)[j.val].box = _
  simp [cleanSlots, slotIndex]
  rfl

/-- The schedule and selection are fixed before execution. Dominance only enters the proof. -/
theorem padding_runs (a : Option (Fin (cleanSlots E h).length))
    (j₀ : Fin (cleanSlots E h).length)
    (hdom : ∀ j u, fieldSize E (slotIndex E h j) h u ≤ fieldSize E (slotIndex E h j₀) h u)
    (saved : List Bool) (b : Bool) (v : Cost.Stream) :
    let groups := GroupPadding.compGroups (fun j => position E (slotIndex E h j)) a
    let pad := Family.pad (Family.longest (cleanSlots E h)) (a.map fun j => (cleanSlots E h)[j])
    Runs (storeScan E groups (allEntries E)) ⟨rest (cleanOut E h) saved, [], b⟩ v
      ⟨rest (table E h) saved, [], zeros pad v⟩ pad.length
      ((store E (allEntries E)).time (cleanOut E h) +
        passTime (WW E) (table E h).length pad.length) := by
  have hm := marked_cleanOut E h
  have p := (store E (allEntries E)).runs hm saved b v
  have htable : Marked (table E h) := (store E (allEntries E)).marked _ hm
  have q := GroupPadding.groupPadProg_runs (cleanSlots E h)
    (fun j => position E (slotIndex E h j)) (fun j => fieldSize E (slotIndex E h j) h)
    a htable (fun j u => table_prefix E _ h u) (clean_box_sum E h) j₀ hdom saved
    ((store E (allEntries E)).bit (cleanOut E h)) (shiftBits 0 v)
  unfold table at q
  simpa only [storeScan, table, MaskPadding.shiftBits_zero, Nat.zero_add] using p.seq q

noncomputable def paddingConst :=
  (((allEntries E).map (writeCost E)).sum + resetCellConst E +
    (11 * WW E + 30 + 2 * Branches.kernelDim E)) *
    (1 + Prepare.headroom E + (Bounded.slotMargin E + 1))

theorem padding_time_le (a : Option (Fin (cleanSlots E h).length))
    (j₀ : Fin (cleanSlots E h).length)
    (hdom : ∀ j u, fieldSize E (slotIndex E h j) h u ≤ fieldSize E (slotIndex E h j₀) h u) :
    let pad := Family.pad (Family.longest (cleanSlots E h)) (a.map fun j => (cleanSlots E h)[j])
    (store E (allEntries E)).time (cleanOut E h) +
      passTime (WW E) (table E h).length pad.length ≤ paddingConst E * inputLen h := by
  let groups := GroupPadding.compGroups (fun j => position E (slotIndex E h j)) a
  have run := padding_runs E h a j₀ hdom [] false (fun _ => false)
  have raw := storeScan_runs E groups h (allEntries E) [] false (fun _ => false)
  have bound := storeScan_time_le E groups h (allEntries E)
  have len : groups.length = Branches.kernelDim E := GroupPadding.compGroups_length _ _
  rw [len] at bound
  exact le_trans (raw.unique run).2.2.le bound

theorem acc_injective : Function.Injective (acc E) := by
  intro u v eq
  have hv := congrArg Fin.val eq
  simp [acc, Bounded.outW] at hv
  exact Fin.ext hv

theorem acc_ne_mask (u : Fin (Branches.kernelDim E)) : acc E t ≠ maskW E u := by
  intro eq
  have hv := congrArg Fin.val eq
  simp only [acc, Bounded.outW, maskW, Fin.val_natAdd, Fin.val_castLE] at hv
  have := u.isLt
  omega

noncomputable def mergeCell (c : Cell (WW E)) : Cell (WW E) := by
  classical
  exact fun j => if hj : ∃ u, acc E u = j then c j || c (maskW E hj.choose) else cleanCell E c j

theorem merge_acc (c : Cell (WW E)) :
    mergeCell E c (acc E t) = (c (acc E t) || c (maskW E t)) := by
  have hx : ∃ u, acc E u = acc E t := ⟨t, rfl⟩
  rw [mergeCell, dite_eq_left hx, acc_injective E hx.choose_spec]

theorem merge_data (c : Cell (WW E)) (j : Fin (WW E)) (hj : isWorkTrack E j = false) :
    mergeCell E c j = c j := by
  have hn : ¬ ∃ u, acc E u = j := by
    rintro ⟨u, rfl⟩
    simp [acc_work] at hj
  simp [mergeCell, hn, cleanCell, hj]

theorem merge_blank (c : Cell (WW E)) : mergeCell E c (maskW E t) = false := by
  have hn : ¬ ∃ u, acc E u = maskW E t := by
    rintro ⟨u, eq⟩
    exact acc_ne_mask E u t eq
  simp [mergeCell, hn, cleanCell, isWorkTrack_maskW]

noncomputable def mergeTransducer : Transducer (WW E) Unit where
  code := unitCode
  init := ()
  step _ c := ((), mergeCell E c)
  step_dec _ _ := rfl

noncomputable def mergeStage : Stage (WW E) :=
  (mergeTransducer E).rightStage (fun _ => false) (fun _ => rfl)
    (fun _ c => merge_data E c 0 (isWorkTrack_zero E))

theorem merge_out (cs : List (Cell (WW E))) :
    (mergeStage E).out cs = cs.map (mergeCell E) := by
  change ((mergeTransducer E).run () cs).2 = _
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [Transducer.run, mergeTransducer, List.map_cons]
    exact congrArg (mergeCell E c :: ·) ih

theorem merge_linear : LinTime (mergeStage E) (resetCellConst E) := by
  intro cs hm
  exact ⟨(resetWorkStage_linTime E cs hm).1, by rw [merge_out, List.length_map]⟩

theorem merge_preserves (cs : List (Cell (WW E))) :
    PreservesData E ((mergeStage E).out cs) cs := by
  rw [merge_out]
  refine ⟨List.length_map _, fun j hj => ?_⟩
  simp [track, List.map_map, Function.comp_def, merge_data E _ j hj]

private def bits (n a : ℕ) := List.replicate a true ++ List.replicate (n - a) false

private theorem bits_get {n a i : ℕ} (hi : i < (bits n a).length) :
    (bits n a)[i] = decide (i < a) := by
  unfold bits at hi ⊢
  rw [List.getElem_append]
  split <;> rename_i htest <;> simp at htest ⊢ <;> exact htest

private theorem merge_bits (cs : List (Cell (WW E))) {n a b : ℕ}
    (ha : track (acc E t) cs = bits n a) (hb : track (maskW E t) cs = bits n b)
    (hl : cs.length = n) :
    track (acc E t) ((mergeStage E).out cs) = bits n (max b a) := by
  have la := congrArg List.length ha
  have lb := congrArg List.length hb
  simp only [length_track, bits, List.length_append, List.length_replicate] at la lb
  rw [merge_out]
  apply List.ext_getElem
  · simp only [length_track, List.length_map, bits, List.length_append, List.length_replicate]
    omega
  intro i hi hj
  have hin : i < cs.length := by simpa using hi
  have get (j : Fin (WW E)) (v : ℕ) (eq : track j cs = bits n v) :
      cs[i] j = decide (i < v) := by
    have hget : i < (track j cs).length := by simpa using hin
    have val := (List.getElem_of_eq eq hget)
    simpa only [track, List.getElem_map, bits_get] using val
  rw [bits_get]
  simp only [track, List.getElem_map, merge_acc, get _ _ ha, get _ _ hb]
  simp [lt_max_iff, or_comm]

abbrev SlotId := Fin (Partition.maxBoxCount E)

noncomputable def gather : List (SlotId E) → Stage (WW E)
  | [] => constStage false
  | i :: tail => (gather tail).seq ((slotPrep E i).seq (mergeStage E))

noncomputable def gatherCost : List (SlotId E) → ℕ
  | [] => 3
  | i :: tail => gatherCost tail + (Bounded.slotTrialConst E i + resetCellConst E)

variable (ids : List (SlotId E))

theorem gather_linear : LinTime (gather E ids) (gatherCost E ids) := by
  induction ids with
  | nil => exact linTime_const false
  | cons i tail ih => exact ih.seq ((Bounded.slotPrep_linTime E i).seq (merge_linear E))

noncomputable def gathered := (gather E ids).out (cleanOut E h)

theorem gather_data : PreservesData E (gathered E h ids) (cleanOut E h) := by
  induction ids with
  | nil => exact PreservesData.refl E _
  | cons i tail ih =>
    exact (merge_preserves E _).trans ((slotPrep_preservesData E i _).trans ih)

theorem gather_inputs : Inputs E h (gathered E h ids) := by
  have hd := gather_data E h ids
  have base := clean_inputs E h
  have same (j : Fin (WW E)) (hj : isWorkTrack E j = false) :
      num j (gathered E h ids) = num j (cleanOut E h) := by rw [num, num, hd.2 j hj]
  refine ⟨(gather E ids).marked _ base.marked, hd.1.trans base.len,
    fun i => (same _ ?_).trans (base.tag i), fun i u => (same _ ?_).trans (base.width i u), ?_⟩
  · simp only [isWorkTrack, decide_eq_false_iff_not, not_or, not_le]
    exact ⟨Bounded.tagW_ne_scrW E i, (Bounded.tagT E i).isLt⟩
  · simp only [isWorkTrack, decide_eq_false_iff_not, not_or, not_le]
    exact ⟨Bounded.widW_ne_scrW E i u, (widT E i u).isLt⟩
  · intro u
    cases ids with
    | nil => exact base.blank u
    | cons i tail =>
      simp only [gathered, gather, Stage.seq, merge_out, track, List.map_map, Function.comp_def,
        merge_blank, List.map_const', List.length_map]

theorem gather_prefix :
    track (acc E t) (gathered E h ids) =
      List.replicate ((ids.map (fun i => fieldSize E i h t)).foldr max 0) true ++
      List.replicate ((stdOut E h).length - (ids.map (fun i => fieldSize E i h t)).foldr max 0) false := by
  induction ids with
  | nil =>
    change track (acc E t) (cleanTape E (stdOut E h)) = _
    rw [track_cleanTape_of_work E (acc_work E t)]
    simp
  | cons i tail ih =>
    have hc := gather_inputs E h tail
    obtain ⟨mask, old⟩ := prep_tracks E i h t hc
    exact merge_bits E t _ (old.trans ih) mask ((slotPrep_preservesData E i _).1.trans hc.len)

/-- Scan all slots, then prepare the selected slot once more for subtraction. -/
noncomputable def selectStage (sel : Option (SlotId E)) : Stage (WW E) :=
  match sel with
  | none => constStage false
  | some i => slotPrep E i

noncomputable def allIds := List.finRange (Partition.maxBoxCount E)

variable (sel : Option (SlotId E))

noncomputable def summaryStage := (gather E (allIds E)).seq (selectStage E sel)

noncomputable def summaryTape := (summaryStage E sel).out (cleanOut E h)

noncomputable def summaryCost :=
  gatherCost E (allIds E) + (3 + ∑ i, Bounded.slotTrialConst E i)

theorem summary_linear : LinTime (summaryStage E sel) (summaryCost E) := by
  apply (gather_linear E (allIds E)).seq
  cases sel with
  | none => exact (linTime_const false).mono (Nat.le_add_right _ _)
  | some i =>
    exact (Bounded.slotPrep_linTime E i).mono
      (le_trans (Finset.single_le_sum (f := Bounded.slotTrialConst E) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)) (Nat.le_add_left _ _))

theorem summary_data : PreservesData E (summaryTape E h sel) (cleanOut E h) := by
  have hd := gather_data E h (allIds E)
  cases sel with
  | none => exact hd
  | some i => exact (slotPrep_preservesData E i _).trans hd

theorem summary_restore : cleanTape E (summaryTape E h sel) = cleanOut E h := by
  rw [cleanTape_eq_of_preservesData E (summary_data E h sel), cleanOut, cleanTape_idem]

noncomputable def pairTrack (i : Fin 2) :=
  if i = 0 then acc E else maskW E

noncomputable def pairSize (i : Fin 2) :=
  if i = 0 then fieldSize E idx h else GroupPadding.selComp (fun j => fieldSize E j h) sel

theorem summary_prefix (hdom : ∀ j u, fieldSize E j h u ≤ fieldSize E idx h u)
    (i : Fin 2) :
    track (pairTrack E i t) (summaryTape E h sel) =
      List.replicate (pairSize E idx h sel i t) true ++
        List.replicate ((summaryTape E h sel).length - pairSize E idx h sel i t) false := by
  rw [(summary_data E h sel).1, length_cleanOut]
  have hc := gather_inputs E h (allIds E)
  unfold pairTrack pairSize
  split
  · have longest : ((allIds E).map (fun j => fieldSize E j h t)).foldr max 0 =
        fieldSize E idx h t := by
      apply GroupPadding.foldr_max_eq
      · exact List.mem_map.mpr ⟨idx, List.mem_finRange _, rfl⟩
      · intro y hy
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
        exact hdom j t
    have pref := gather_prefix E h t (allIds E)
    rw [longest] at pref
    cases sel with
    | none => exact pref
    | some j => exact (prep_tracks E j h t hc).2.trans pref
  · cases sel with
    | none =>
      have blank := hc.blank t
      rw [hc.len] at blank
      simp only [GroupPadding.selComp, List.replicate_zero, List.nil_append, Nat.sub_zero]
      exact blank
    | some j => exact prep_column E j h t hc

noncomputable def pairGroups := GroupPadding.compGroups (pairTrack E) (some 1)

theorem summary_draws (hdom : ∀ j u, fieldSize E j h u ≤ fieldSize E idx h u) :
    passDraws (pairGroups E) (summaryTape E h sel) =
      ∑ u, fieldSize E idx h u - ∑ u, GroupPadding.selComp (fun j => fieldSize E j h) sel u := by
  have dom : ∀ i u, pairSize E idx h sel i u ≤ pairSize E idx h sel 0 u := by
    intro i u
    by_cases hi : i = 0
    · subst i; exact le_rfl
    · cases sel <;> simp [pairSize, hi, GroupPadding.selComp, hdom]
  exact GroupPadding.passDraws_compGroups (pairTrack E) (pairSize E idx h sel) (some 1)
    (fun i u => summary_prefix E idx h u sel hdom i) 0 dom

variable (a : Option (Fin (cleanSlots E h).length)) (j₀ : Fin (cleanSlots E h).length)

noncomputable def padBits :=
  Family.pad (Family.longest (cleanSlots E h)) (a.map fun j => (cleanSlots E h)[j])

theorem summary_pad_length
    (hdom : ∀ j u, fieldSize E j h u ≤ fieldSize E (slotIndex E h j₀) h u) :
    passDraws (pairGroups E) (summaryTape E h (a.map (slotIndex E h))) =
      (padBits E h a).length := by
  let tr := fun j => position E (slotIndex E h j)
  let f := fun j => fieldSize E (slotIndex E h j) h
  have hd : ∀ j u, f j u ≤ f j₀ u := fun j => hdom (slotIndex E h j)
  have p := padding_runs E h a j₀ hd [] false (fun _ => false)
  have q := storeScan_runs E (GroupPadding.compGroups tr a) h (allEntries E)
    [] false (fun _ => false)
  have count : passDraws (GroupPadding.compGroups tr a) (table E h) = (padBits E h a).length :=
    (p.unique q).2.1
  rw [GroupPadding.passDraws_compGroups tr f a (fun j u => table_prefix E _ h u) j₀ hd] at count
  rw [summary_draws E _ h _ hdom]
  cases a <;> exact count

/-- Only the matrix and the selected slot determine the program. -/
noncomputable def restoringProg : Prog :=
  .seq (summaryStage E sel).prog (.seq (passProg (pairGroups E))
    (.branch (resetWorkStageWith E true).prog (resetWorkStageWith E false).prog))

noncomputable def restoringTime :=
  let cs := summaryTape E h sel
  (summaryStage E sel).time (cleanOut E h) +
    (passTime (WW E) cs.length (passDraws (pairGroups E) cs) + (stageTime (WW E) 1 cs.length + 1))

theorem restoring_runs (saved : List Bool) (b : Bool) (v : Cost.Stream) :
    let n := passDraws (pairGroups E) (summaryTape E h sel)
    Runs (restoringProg E sel) ⟨rest (cleanOut E h) saved, [], b⟩ v
      ⟨rest (cleanOut E h) saved, [], zeros (List.replicate n ()) v⟩ n (restoringTime E h sel) :=
  pass_reset E (pairGroups E) h (summaryStage E sel) (summary_restore E h sel) saved b v

theorem restoring_padding_runs
    (hdom : ∀ j u, fieldSize E j h u ≤ fieldSize E (slotIndex E h j₀) h u)
    (saved : List Bool) (b : Bool) (v : Cost.Stream) :
    let choice := a.map (slotIndex E h)
    Runs (restoringProg E choice) ⟨rest (cleanOut E h) saved, [], b⟩ v
      ⟨rest (cleanOut E h) saved, [], zeros (padBits E h a) v⟩
      (padBits E h a).length (restoringTime E h choice) := by
  have run := restoring_runs E h (a.map (slotIndex E h)) saved b v
  dsimp only at run
  rw [summary_pad_length E h a j₀ hdom, replicate_length_unit] at run
  exact run

noncomputable def restoringConst :=
  (summaryCost E + ((11 * WW E + 30 + 2 * Branches.kernelDim E) + resetCellConst E)) *
    (1 + Prepare.headroom E + (Bounded.slotMargin E + 1)) + 1

theorem restoring_time_le : restoringTime E h sel ≤ restoringConst E * inputLen h := by
  have hm := marked_cleanOut E h
  have hs : Marked (summaryTape E h sel) := (summaryStage E sel).marked _ hm
  have p := (summary_linear E sel _ hm).1
  have q := GroupPadding.groupPadProg_time_le (pairTrack E) (some 1) hs
  have r := (resetWorkStage_linTime E _ hs).1
  rw [resetWorkStage_time] at r
  have bound := Nat.add_le_add p (Nat.add_le_add q r)
  rw [(summary_data E h sel).1, length_cleanOut, ← Nat.add_mul, ← Nat.add_mul] at bound
  have total := bound.trans (Nat.mul_le_mul_left _ (stdOut_len_le_inputLen E h))
  unfold restoringTime restoringConst pairGroups
  dsimp only
  rw [(summary_data E h sel).1, length_cleanOut, Nat.add_mul _ 1, Nat.one_mul, Nat.mul_assoc]
  simpa only [Nat.add_assoc] using Nat.add_le_add total (one_le_inputLen h)

/-! ## Reversible storage on paired cells

The backward and forward scan follows Bounded.widenProg, with arbitrary positive
input and output widths. The marker is read before converting each cell.
-/

namespace Paired
variable {w v : ℕ} [NeZero w] [NeZero v] (convert : Cell w → Cell v)

/-- Walking right: step over one converted cell. -/
def forward (v : ℕ) : Prog := .seq (moveR v) (pushL [true])

/-- Walking left: read the cell on the left, write it back converted on the right, and keep in the
state whether it was the marked cell. -/
def resizeBwd : Prog :=
  decodeL w fun bits =>
    .seq (pushs (convert (Cell.dec w bits.reverse)).enc) (pushL [Cell.dec w bits.reverse 0])

/-- The loop body: the state bit (`true` once the marked cell is passed) selects the direction. -/
def resizeBody : Prog :=
  decodeL 1 fun q => if q.headD false then forward v else resizeBwd convert

/-- The whole program, from and to the rest position. -/
def resizeProg : Prog :=
  .seq (pushL [false]) (.seq (.seq (resizeBody convert) (.scan (resizeBody convert)))
    (decodeL 1 fun _ => .skip))

/-- Bit steps of `resizeProg` on `n` cells. -/
def resizeTime (w v n : ℕ) : ℕ := n * (4 * w + 2 * v + 14) + 6

omit [NeZero v] in
theorem reach_resizeFwd_body (c : Cell v) (P : List (Cell v)) (R E : List Bool) :
    Reach (resizeBody convert) (true :: (physL P ++ E)) (c.enc ++ R)
      (At (true :: (physL (c :: P) ++ E)) R) (v + 6) := by
  have hf : Reach (forward v) (physL P ++ E) (c.enc ++ R)
      (At (true :: (physL (c :: P) ++ E)) R) (v + 2) := by
    have h₁ := reach_moveR' (l := c.enc) (n := v) (by simp) (physL P ++ E) R
    have h₂ := reach_pushL [true] (c.enc.reverse ++ (physL P ++ E)) R
    exact (h₁.seq h₂).mono (fun t ht => by simpa [List.append_assoc] using ht) (by simp)
  have := reach_decodeL' (f := fun q => if q.headD false then forward v
    else resizeBwd convert) (l := [true]) (k := 1) rfl (L := physL P ++ E) hf
  exact this.mono (fun _ h => h) (by omega)

omit [NeZero v] in
theorem reach_resizeBwd_body (c : Cell w) (L : List (Cell w)) (R E : List Bool) :
    Reach (resizeBody convert) (false :: (physL (c :: L) ++ E)) R
      (At (c 0 :: (physL L ++ E)) ((convert c).enc ++ R)) (4 * w + v + 6) := by
  have hg : Reach (.seq (pushs (convert (Cell.dec w c.enc.reverse.reverse)).enc)
      (pushL [Cell.dec w c.enc.reverse.reverse 0])) (physL L ++ E) R
      (At (c 0 :: (physL L ++ E)) ((convert c).enc ++ R)) (v + 2) := by
    rw [List.reverse_reverse, Cell.dec_enc]
    have h₁ := reach_pushs (convert c).enc (physL L ++ E) R
    have h₂ := reach_pushL [c 0] (physL L ++ E) ((convert c).enc ++ R)
    exact (h₁.seq h₂).mono (fun t ht => by simpa using ht) (by simp)
  have hb := reach_decodeL' (f := fun bits =>
    Prog.seq (pushs (convert (Cell.dec w bits.reverse)).enc)
      (pushL [Cell.dec w bits.reverse 0])) (l := c.enc.reverse) (k := w) (by simp)
    (L := physL L ++ E) hg
  have : Reach (resizeBody convert) ([false] ++ (c.enc.reverse ++ (physL L ++ E))) R
      (At (c 0 :: (physL L ++ E)) ((convert c).enc ++ R)) (4 * 1 + (4 * w + (v + 2))) :=
    reach_decodeL' (f := fun q => if q.headD false then forward v
      else resizeBwd convert) (l := [false]) (k := 1) rfl hb
  rw [physL_cons, List.append_assoc]
  exact this.mono (fun _ h => h) (by omega)

theorem reach_resize_fwd_scan (E : List Bool) (Rw P : List (Cell v)) :
    Reach (.scan (resizeBody convert)) (true :: (physL P ++ E)) (physR Rw)
      (At (true :: (physL (Rw.reverse ++ P) ++ E)) []) (Rw.length * (v + 7) + 1) := by
  induction Rw generalizing P with
  | nil => exact (Reach.scan_done _ _).mono (fun t h => by simpa using h) (by simp)
  | cons c Rw ih =>
    have h := Reach.scan_more (Bounded.physR_cons_ne_nil c Rw)
      (reach_resizeFwd_body convert c P (physR Rw) E) (ih (c :: P))
    exact h.mono (fun t ht => by simpa using ht) (by simp; ring)

theorem reach_resize_bwd_scan (E : List Bool) {m : Cell w} (hm : m 0 = true) (L : List (Cell w))
    (hL : ∀ c ∈ L, c 0 = false) (R : List (Cell v)) (hR : R ≠ []) :
    Reach (.scan (resizeBody convert)) (false :: (physL (L ++ [m]) ++ E)) (physR R)
      (At (true :: (physL (((L ++ [m]).reverse.map convert) ++ R).reverse ++ E)) [])
      ((L.length + 1) * (4 * w + v + 7) + (R.length + L.length + 1) * (v + 7) + 1) := by
  have hne : physR R ≠ [] := by
    obtain ⟨c, R', rfl⟩ := List.exists_cons_of_ne_nil hR
    exact Bounded.physR_cons_ne_nil c R'
  induction L generalizing R with
  | nil =>
    have h₁ := reach_resizeBwd_body convert m [] (physR R) E
    rw [hm] at h₁
    have h₂ := reach_resize_fwd_scan convert E (convert m :: R) []
    have h := Reach.scan_more hne h₁ (by simpa using h₂)
    exact h.mono (fun t ht => by simpa using ht) (by simp; ring)
  | cons c L ih =>
    have hc : c 0 = false := hL c (by simp)
    have h₁ := reach_resizeBwd_body convert c (L ++ [m]) (physR R) E
    rw [hc] at h₁
    have h₂ := ih (fun c' hc' => hL c' (by simp [hc'])) (convert c :: R) (by simp)
      (Bounded.physR_cons_ne_nil _ _)
    have h := Reach.scan_more hne (by simpa using h₁) h₂
    rw [List.cons_append, physL_cons, List.append_assoc]
    refine h.mono (fun t ht => ?_) ?_
    · simpa using ht
    · simp; ring

theorem reach_resize_body_scan (E : List Bool) {m : Cell w} (hm : m 0 = true) (L : List (Cell w))
    (hL : ∀ c ∈ L, c 0 = false) :
    Reach (.seq (resizeBody convert) (.scan (resizeBody convert)))
      (false :: (physL (L ++ [m]) ++ E)) []
      (At (true :: (physL ((L ++ [m]).reverse.map convert).reverse ++ E)) [])
      ((L.length + 1) * (4 * w + v + 7) + (L.length + 1) * (v + 7)) := by
  cases L with
  | nil =>
    have h₁ := reach_resizeBwd_body convert m [] [] E
    rw [hm] at h₁
    have h₂ := reach_resize_fwd_scan convert E [convert m] []
    have h := h₁.seq (by simpa using h₂)
    exact h.mono (fun t ht => by simpa using ht) (by simp; ring)
  | cons c L =>
    have hc : c 0 = false := hL c (by simp)
    have h₁ := reach_resizeBwd_body convert c (L ++ [m]) [] E
    rw [hc] at h₁
    have h₂ := reach_resize_bwd_scan convert E hm L (fun c' hc' => hL c' (by simp [hc']))
      [convert c] (by simp)
    have h := h₁.seq (by simpa using h₂)
    exact h.mono (fun t ht => by simpa using ht) (by simp; ring)

/-- `resizeProg` maps a fixed conversion over a marked tape, from rest to rest. -/
theorem resizeProg_reach {cs : List (Cell w)} (hcs : Marked cs) (E : List Bool) :
    Reach (resizeProg convert) (rest cs E) [] (At (rest (cs.map convert) E) [])
      (resizeTime w v cs.length) := by
  obtain ⟨m, u, rfl, hm, hu⟩ := hcs
  have hL : ∀ c ∈ u.reverse, c 0 = false := fun c hc => hu c (List.mem_reverse.1 hc)
  have hrev : (m :: u).reverse = u.reverse ++ [m] := by simp
  have h₀ := reach_pushL [false] (rest (m :: u) E) []
  have h₁ := reach_resize_body_scan convert E hm u.reverse hL
  have h₂ := reach_decodeL' (f := fun _ => (Prog.skip)) (l := [true]) (k := 1) rfl
    (L := physL ((u.reverse ++ [m]).reverse.map convert).reverse ++ E) (R := [])
    (Reach.skip _ _)
  have h := h₀.seq (by simpa [rest, hrev] using h₁.seq (by simpa using h₂))
  refine h.mono (fun t ht => ?_) ?_
  · simpa [rest, List.map_reverse] using ht
  · simp [resizeTime]; ring

def front (c : Cell (w + w)) : Cell w := fun j => c (Fin.castAdd w j)
def back (c : Cell (w + w)) : Cell w := fun j => c (Fin.natAdd w j)
def duplicate (c : Cell w) : Cell (w + w) := Fin.append c c

omit [NeZero w] in
@[simp] theorem front_append (x y : Cell w) : front (Fin.append x y) = x :=
  funext (Fin.append_left _ _)

omit [NeZero w] in
@[simp] theorem back_append (x y : Cell w) : back (Fin.append x y) = y :=
  funext (Fin.append_right _ _)

theorem front_zero (c : Cell (w + w)) : front c 0 = c 0 :=
  congrArg c (Fin.ext rfl)

theorem marked_duplicate {cs : List (Cell w)} (hm : Marked cs) :
    Marked (cs.map duplicate) := by
  have eq (c : Cell w) : duplicate c 0 = c 0 := by
    rw [← front_zero (duplicate c), duplicate, front_append]
  obtain ⟨m,u,rfl,h₁,h₂⟩ := hm
  refine ⟨_, _, rfl, (eq m).trans h₁, ?_⟩
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  exact (eq d).trans (h₂ d hd)

/-- The simulation must also preserve the branch register and every backup cell. -/
def Simulates (A : Stage w) (B : Stage (w + w)) : Prop :=
  ∀ cs, (B.out cs).map front = A.out (cs.map front) ∧
    (B.out cs).map back = cs.map back ∧ B.bit cs = A.bit (cs.map front)

def Liftable (A : Stage w) : Prop :=
  ∃ (B : Stage (w + w)) (K : ℕ), LinTime B K ∧ Simulates A B

variable {σ : Type} (T : Transducer w σ)

def paired : Transducer (w + w) σ where
  code := T.code
  init := T.init
  step s c := ((T.step s (front c)).1, Fin.append (T.step s (front c)).2 (back c))
  step_dec s c := by rw [T.step_dec]

omit [NeZero w] in
theorem paired_run (s : σ) (cs : List (Cell (w + w))) :
    ((paired T).run s cs).1 = (T.run s (cs.map front)).1 ∧
    ((paired T).run s cs).2.map front = (T.run s (cs.map front)).2 ∧
    ((paired T).run s cs).2.map back = cs.map back := by
  induction cs generalizing s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨state, active, saved⟩ := ih (T.step s (front c)).1
    simp only [run_cons, List.map_cons]
    exact ⟨state, congrArg₂ List.cons (front_append _ _) active,
      congrArg₂ List.cons (back_append _ _) saved⟩

variable (post : σ → Bool) (hp : ∀ s, post (T.code.dec (T.code.enc s)) = post s)
  (hm : ∀ s c, (T.step s c).2 0 = c 0)

include hm in
theorem paired_mark (s : σ) (c : Cell (w + w)) : ((paired T).step s c).2 0 = c 0 := by
  rw [← front_zero ((paired T).step s c).2]
  change front (Fin.append (T.step s (front c)).2 (back c)) 0 = _
  rw [front_append, hm, front_zero]

theorem lift_right : Liftable (T.rightStage post hp hm) := by
  refine ⟨(paired T).rightStage post hp (paired_mark T hm), 18 * (T.code.len + 1) +
    11 * (w + w) + 6, ?_, ?_⟩
  · intro cs hc
    exact ⟨stageTime_le (one_le_of_marked hc), length_run _ _ _⟩
  · intro cs
    obtain ⟨state, active, saved⟩ := paired_run T T.init cs
    exact ⟨active, saved, congrArg post state⟩

theorem lift_left : Liftable (T.leftStage post hp hm) := by
  refine ⟨(paired T).leftStage post hp (paired_mark T hm), 18 * (T.code.len + 1) +
    11 * (w + w) + 6, ?_, ?_⟩
  · intro cs hc
    exact ⟨stageTime_le (one_le_of_marked hc), by simp [leftStage]⟩
  · intro cs
    obtain ⟨state, active, saved⟩ := paired_run T T.init cs.reverse
    simp only [leftStage, show (paired T).init = T.init from rfl, List.map_reverse,
      active, saved, List.reverse_reverse, state, and_self]

theorem lift_const (b : Bool) : Liftable (constStage (w := w) b) :=
  ⟨constStage b, 3, linTime_const b, fun _ => ⟨rfl,rfl,rfl⟩⟩

variable {A Y N : Stage w}

theorem Liftable.seq (ha : Liftable A) (hy : Liftable Y) : Liftable (A.seq Y) := by
  obtain ⟨B, k, hb, sb⟩ := ha
  obtain ⟨C, l, hc, sc⟩ := hy
  refine ⟨B.seq C, k+l, hb.seq hc, ?_⟩
  intro cs
  obtain ⟨x,y,_⟩ := sb cs
  obtain ⟨u,v,r⟩ := sc (B.out cs)
  simp only [Stage.seq, u, v, r, x, y, and_self]

open Prepare (branchStage)

theorem Liftable.branch (ha : Liftable A) (hy : Liftable Y) (hn : Liftable N) :
    Liftable (branchStage A Y N) := by
  obtain ⟨B, k, hb, sb⟩ := ha
  obtain ⟨C, l, hc, sc⟩ := hy
  obtain ⟨D, n, hd, sd⟩ := hn
  refine ⟨branchStage B C D, k+l+n+1, ?_, ?_⟩
  · intro cs hcs
    have hpos := one_le_of_marked hcs
    obtain ⟨t₁, l₁⟩ := hb cs hcs
    obtain ⟨t₂, l₂⟩ := hc _ (B.marked cs hcs)
    obtain ⟨t₃, l₃⟩ := hd _ (B.marked cs hcs)
    rw [l₁] at t₂ l₂ t₃ l₃
    simp only [branchStage]
    split_ifs
    · exact ⟨by nlinarith, l₂⟩
    · exact ⟨by nlinarith, l₃⟩
  · intro cs
    obtain ⟨x,y,z⟩ := sb cs
    obtain ⟨u,v,r⟩ := sc (B.out cs)
    obtain ⟨p,q,s⟩ := sd (B.out cs)
    simp only [branchStage, z]
    split <;> simp only [u,v,r,p,q,s,x,y,and_self]

theorem lift_prepL {d r : ℕ} (layout : Layout w d r) (js : List (Fin d)) :
    Liftable (prepL layout js) := by
  induction js with
  | nil => exact lift_const false
  | cons j tail ih =>
    rw [prepL, List.map_cons, seqList]
    apply Liftable.seq _ ih
    unfold prepJ affineStage lenStage
    exact (lift_right _ _ _ _).seq ((lift_right _ _ _ _).seq (lift_left _ _ _ _))

theorem lift_branchPrep (q : Option (Bounded.ValidShape m)) :
    Liftable (Bounded.branchPrep E idx q) := by
  cases q with
  | none => exact lift_const false
  | some shape => exact lift_prepL _ _

theorem lift_selPrep (tags : List ℕ) : Liftable (Bounded.selPrep E idx tags) := by
  induction tags with
  | nil => exact lift_const false
  | cons c tail ih =>
    rw [Bounded.selPrep]
    apply Liftable.branch _ (lift_branchPrep E idx _) ih
    unfold Bounded.tagTest eqZeroStage affineStage zeroStage
    exact (lift_right _ _ _ _).seq (lift_right _ _ _ _)

theorem lift_slotPrep : Liftable (slotPrep E idx) := by
  unfold slotPrep signStage
  exact (lift_right _ _ _ _).branch (lift_const false) (lift_selPrep E idx _)

theorem lift_reset : Liftable (resetWorkStage E) := by
  unfold resetWorkStage resetWorkStageWith
  exact lift_right _ _ _ _

theorem lift_store : Liftable (store E es) := by
  induction es with
  | nil => exact lift_reset E
  | cons a tail ih =>
    rw [store, write, copyStage]
    exact ((lift_slotPrep E a.slot).seq ((lift_right _ _ _ _).seq (lift_reset E))).seq ih

/-- A paired implementation is fixed once for each matrix, independently of the input. -/
noncomputable def build := Classical.choose (lift_store E (allEntries E))

noncomputable def buildCost := Classical.choose (Classical.choose_spec (lift_store E (allEntries E)))

theorem build_spec :
    LinTime (build E) (buildCost E) ∧ Simulates (store E (allEntries E)) (build E) :=
  Classical.choose_spec (Classical.choose_spec (lift_store E (allEntries E)))

noncomputable def cells := (build E).out ((cleanOut E h).map duplicate)

theorem cells_marked : Marked (cells E h) :=
  (build E).marked _ (marked_duplicate (marked_cleanOut E h))

theorem cells_front : (cells E h).map front = table E h := by
  have eq := ((build_spec E).2 ((cleanOut E h).map duplicate)).1
  have pr : front ∘ duplicate = (id : Cell (WW E) → Cell (WW E)) := funext fun c => front_append c c
  rw [List.map_map, pr, List.map_id] at eq
  exact eq

theorem cells_back : (cells E h).map back = cleanOut E h := by
  have eq := ((build_spec E).2 ((cleanOut E h).map duplicate)).2.1
  have pr : back ∘ duplicate = (id : Cell (WW E) → Cell (WW E)) := funext fun c => back_append c c
  rw [List.map_map, pr, List.map_id] at eq
  exact eq

theorem cells_length : (cells E h).length = (cleanOut E h).length := by
  simpa using congrArg List.length (cells_back E h)

noncomputable def address := Fin.castAdd (WW E) (position E idx t)

theorem cells_prefix :
    track (address E idx t) (cells E h) = List.replicate (fieldSize E idx h t) true ++
      List.replicate ((cells E h).length - fieldSize E idx h t) false := by
  have hp := table_prefix E idx h t
  rw [← cells_front, List.length_map] at hp
  simpa only [track, List.map_map, Function.comp_def, front, address] using hp

noncomputable def prepareProg : Prog :=
  .seq (resizeProg (duplicate (w := WW E))) (build E).prog

noncomputable def prepareTime :=
  resizeTime (WW E) (WW E + WW E) (cleanOut E h).length +
    (build E).time ((cleanOut E h).map duplicate)

theorem prepare_runs (saved : List Bool) (b : Bool) (ω : Cost.Stream) :
    Runs (prepareProg E) ⟨rest (cleanOut E h) saved, [], b⟩ ω
      ⟨rest (cells E h) saved, [], (build E).bit ((cleanOut E h).map duplicate)⟩
      0 (prepareTime E h) := by
  have hm := marked_cleanOut E h
  obtain ⟨⟨l,r,reg⟩, ⟨hl,hr⟩, run⟩ := resizeProg_reach duplicate hm saved b ω
  simp only at hl hr
  subst l r
  exact run.seq ((build E).runs (marked_duplicate hm) saved reg (shiftBits 0 ω))

/-- Project the saved half and put the incoming decision back in the register. -/
def restoreProg (w : ℕ) [NeZero w] : Prog :=
  .branch (.seq (resizeProg (back (w := w))) (setBit true))
    (.seq (resizeProg (back (w := w))) (setBit false))

def restoreTime (w n : ℕ) := resizeTime (w+w) w n + 3 + 1

theorem restore_runs (saved : List Bool) (b : Bool) (ω : Cost.Stream) :
    Runs (restoreProg (WW E)) ⟨rest (cells E h) saved, [], b⟩ ω
      ⟨rest (cleanOut E h) saved, [], b⟩ 0 (restoreTime (WW E) (cells E h).length) := by
  have reach := resizeProg_reach back (cells_marked E h) saved
  rw [cells_back] at reach
  obtain ⟨⟨l,r,reg⟩, ⟨hl,hr⟩, run⟩ := reach b ω
  simp only at hl hr
  subst l r
  obtain ⟨_, rfl, set⟩ := reach_setBit b (rest (cleanOut E h) saved) [] reg (shiftBits 0 ω)
  have both := run.seq set
  cases b <;> exact Runs.branch both

variable (groups : List (Group (WW E + WW E)))

noncomputable def program : Prog :=
  .seq (prepareProg E) (.seq (passProg groups) (restoreProg (WW E)))

noncomputable def totalTime :=
  prepareTime E h + (passTime (WW E + WW E) (cells E h).length (passDraws groups (cells E h)) +
    restoreTime (WW E) (cells E h).length)

theorem program_runs (saved : List Bool) (b : Bool) (ω : Cost.Stream) :
    let n := passDraws groups (cells E h)
    Runs (program E groups) ⟨rest (cleanOut E h) saved, [], b⟩ ω
      ⟨rest (cleanOut E h) saved, [], zeros (List.replicate n ()) ω⟩ n (totalTime E h groups) := by
  have p := prepare_runs E h saved b ω
  have q := passProg_runs groups (cells_marked E h) saved
    ((build E).bit ((cleanOut E h).map duplicate)) (shiftBits 0 ω)
  have run := p.seq (q.seq (restore_runs E h saved _ _))
  simpa only [program, totalTime, MaskPadding.shiftBits_zero, Nat.zero_add, Nat.add_zero] using run

noncomputable def coefficient (g : ℕ) :=
  (8 * WW E + 14 + buildCost E + (11 * (WW E + WW E) + 30 + 2 * g) + (10 * WW E + 14)) *
    (1 + Prepare.headroom E + (Bounded.slotMargin E + 1)) + 16

theorem time_le : totalTime E h groups ≤ coefficient E groups.length * inputLen h := by
  have p := ((build_spec E).1 _ (marked_duplicate (marked_cleanOut E h))).1
  rw [List.length_map] at p
  have q := passProg_time_le groups (cells_marked E h)
  rw [cells_length] at q
  have len := stdOut_len_le_inputLen E h
  rw [← length_cleanOut] at len
  have cost := Nat.mul_le_mul_left (8 * WW E + 14 + buildCost E +
    (11 * (WW E + WW E) + 30 + 2 * groups.length) + (10 * WW E + 14)) len
  unfold totalTime prepareTime restoreTime resizeTime coefficient
  rw [cells_length, Nat.add_mul _ 16, Nat.mul_assoc]
  refine le_trans ?_ (Nat.add_le_add cost (Nat.mul_le_mul_left 16 (one_le_inputLen h)))
  nlinarith

/-- This grouping uses every slot individually. The program is independent of the witness
of dominance and of the right-hand side. -/
noncomputable def slotGroups := GroupPadding.compGroups (address E) sel

theorem slot_count (hdom : ∀ j u, fieldSize E j h u ≤ fieldSize E idx h u) :
    passDraws (slotGroups E sel) (cells E h) =
      passDraws (pairGroups E) (summaryTape E h sel) := by
  rw [summary_draws E idx h sel hdom]
  exact GroupPadding.passDraws_compGroups (address E) (fun j => fieldSize E j h) sel
    (fun j u => cells_prefix E j h u) idx hdom

theorem padding_runs
    (hdom : ∀ j u, fieldSize E j h u ≤ fieldSize E (slotIndex E h j₀) h u)
    (saved : List Bool) (b : Bool) (ω : Cost.Stream) :
    let gs := slotGroups E (a.map (slotIndex E h))
    Runs (program E gs) ⟨rest (cleanOut E h) saved, [], b⟩ ω
      ⟨rest (cleanOut E h) saved, [], zeros (padBits E h a) ω⟩
      (padBits E h a).length (totalTime E h gs) := by
  have run := program_runs E h (slotGroups E (a.map (slotIndex E h))) saved b ω
  dsimp only at run
  rw [slot_count E _ h _ hdom, summary_pad_length E h a j₀ hdom, replicate_length_unit] at run
  exact run

theorem padding_time_le :
    totalTime E h (slotGroups E sel) ≤ coefficient E (Branches.kernelDim E) * inputLen h := by
  simpa only [slotGroups, GroupPadding.compGroups_length] using time_le E h (slotGroups E sel)

end Paired
end LinearFiber.MaskStorage
