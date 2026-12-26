module

public import LinearFiber.FairIntegration

/-!
# Tape restoration for the early-rejecting fair-bit trial

The fair-bit trial `Fair.Tape.machT` runs, on the chosen branch, the program
`FairBox.prog κ = extendBy (extCells F) ; boxR Λ F κ` on the prepared tape `X.cs`. The program
appends `extCells F` cells and writes the work tracks of the layout (`dec`, `mask`, `field`, `num`,
`out`, `tmp`). The cost of `machT` counts only these steps: nothing brings the tape back for the
next attempt.

This module adds the restoration and charges it.

* `dropTop` removes the last cell unless it is the marked first cell; `truncStage c` repeats it
  `c` times, at a constant cost. `cleanStage P` clears the tracks of `P` in one pass.
  `restoreStage c P` is the two in turn.
* `boxR_keeps`: `boxR` changes no track outside the work tracks `workP Λ` and keeps the length.
* `FairBox.restore_prog`: on every stream, whether the branch accepted or not, running
  `restoreStage (extCells F) (workP Λ)` after `FairBox.prog κ` gives back the prepared tape
  exactly, provided its work tracks are clear (`FairBox.Clean`).
* `FairBox.rewind κ`: the branch followed, on rejection only, by the restoration, as one
  `RStage`, so one fixed bit program with its `Cost.Runs`. It reads the same bits and returns the
  same verdict and output as `FairBox.prog κ`.
* `resetT ps`: the family trial of `machT` with `rewind` in place of `prog`. Same result and same
  bits read as `machT` on every stream (`resetT_spec`); its cost adds the restoration.
* `resetT_refinement`: uniformity, almost sure stopping, `log₂ |S| + O(1)` expected bits and
  expected total time `(q + 2 + A) (2 C + 2) 2 ^ c` for the same trial, with `A` bounding branch
  time plus restoration time.
* `resetMainExec`, `resetMain_spec`: the fixed-matrix execution with this trial;
  `FiberStatement` and `FairBitSpec` hold for it, with the same decision phase, output and bits as
  `FairIntegration.fairMainExec`.

The header and the padding are read as in `machT`, one step per bit, without touching the tape.
-/

@[expose] public section

open Matrix Set MeasureTheory
open scoped ENNReal

namespace LinearFiber.FairReset

open LinearFiber.Cost LinearFiber.Arithmetic LinearFiber.TrialCost
open LinearFiber.Fair LinearFiber.Fair.Tape

/-! ## 1. Restoration stages -/

section stages

variable {w : ℕ} [NeZero w]

/-- The last cell of a nonempty tape, read from its reversed encoding: the mark is the last bit. -/
theorem getLastD_enc_reverse (z : Cell w) : (z.enc.reverse).getLastD false = z 0 := by
  obtain ⟨v, hv⟩ : ∃ v, w = v + 1 := ⟨w - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_neZero w)).symm⟩
  subst hv
  simp [Cell.enc, List.ofFn_succ, List.getLastD_eq_getLast?]

/-- The tape without its last cell, unless that cell is marked. -/
def dropOut (cs : List (Cell w)) : List (Cell w) :=
  if (cs.getLastD fun _ => false) 0 then cs else cs.dropLast

/-- Remove the last cell unless it is marked (the only marked cell is the first one). -/
def dropTop : Stage w where
  prog := decodeL w fun l =>
    if l.getLastD false then .seq (pushL l) (setBit false) else setBit false
  out := dropOut
  bit _ := false
  time cs := 4 * w + (if (cs.getLastD fun _ => false) 0 then 2 * w + 3 else 3)
  marked cs h := by
    obtain ⟨c₀, u, rfl, hm, hu⟩ := h
    unfold dropOut
    split_ifs with hl
    · exact ⟨c₀, u, rfl, hm, hu⟩
    · rcases u.eq_nil_or_concat with rfl | ⟨u', z, rfl⟩
      · simp [hm] at hl
      · simp only [List.concat_eq_append] at hu ⊢
        refine ⟨c₀, u', ?_, hm, fun c hc => hu c (by simp [hc])⟩
        rw [← List.cons_append, List.dropLast_concat]
  reach cs E h := by
    obtain ⟨c₀, u, e, -⟩ := id h
    obtain ⟨xs, z, rfl⟩ := exists_append_singleton (l := cs) (by simp [e])
    have hl : (z.enc.reverse).length = w := by simp
    have hr : rest (xs ++ [z]) E = z.enc.reverse ++ (physL xs.reverse ++ E) := by
      simp [rest, physL]
    have hz : ((xs ++ [z]).getLastD fun _ => false) = z := by simp [List.getLastD_eq_getLast?]
    rw [hr, hz]
    cases hz0 : z 0
    · have h₂ := reach_setBit false (physL xs.reverse ++ E) []
      have := reach_decodeL' (f := fun l => if l.getLastD false then .seq (pushL l) (setBit false)
        else setBit false) (L := physL xs.reverse ++ E) (R := []) hl
        (by rw [getLastD_enc_reverse, hz0]; exact h₂)
      refine this.mono (fun t ht => ?_) (by simp)
      rw [ht]
      simp [dropOut, List.getLastD_eq_getLast?, hz0, rest]
    · have h₂ := (reach_pushL z.enc.reverse (physL xs.reverse ++ E) []).seq
        (reach_setBit false _ [])
      have := reach_decodeL' (f := fun l => if l.getLastD false then .seq (pushL l) (setBit false)
        else setBit false) (L := physL xs.reverse ++ E) (R := []) hl
        (by rw [getLastD_enc_reverse, hz0]; exact h₂)
      refine this.mono (fun t ht => ?_) (by simp [hl])
      rw [ht]
      simp [dropOut, List.getLastD_eq_getLast?, hz0, rest, physL]

theorem dropOut_of_marked {cs : List (Cell w)} (h : Marked cs) (hlen : 2 ≤ cs.length) :
    dropOut cs = cs.dropLast := by
  obtain ⟨c₀, u, rfl, -, hu⟩ := h
  rcases u.eq_nil_or_concat with rfl | ⟨u', z, rfl⟩
  · simp at hlen
  · simp only [List.concat_eq_append] at hu ⊢
    have hz : z 0 = false := hu z (by simp)
    have e : ((c₀ :: (u' ++ [z])).getLastD fun _ => false) = z := by
      rw [← List.cons_append]; exact List.getLastD_concat
    unfold dropOut
    rw [e, hz]; rfl

theorem dropTop_time_le (cs : List (Cell w)) : (dropTop : Stage w).time cs ≤ 6 * w + 3 := by
  simp only [dropTop]; split_ifs <;> omega

/-- Remove `c` unmarked cells from the end. -/
def truncStage : ℕ → Stage w
  | 0 => constStage false
  | c + 1 => (dropTop : Stage w).seq (truncStage c)

theorem truncStage_out : ∀ (c : ℕ) {cs : List (Cell w)}, Marked cs → c < cs.length →
    (truncStage c).out cs = cs.take (cs.length - c)
  | 0, cs, _, _ => by simp [truncStage, constStage]
  | c + 1, cs, h, hc => by
    simp only [truncStage, Stage.seq]
    have hd : (dropTop : Stage w).out cs = cs.dropLast := dropOut_of_marked h (by omega)
    have hm : Marked cs.dropLast := hd ▸ (dropTop : Stage w).marked cs h
    rw [hd, truncStage_out c hm (by simp; omega)]
    rw [List.dropLast_eq_take, List.take_take]
    congr 1
    simp; omega

theorem truncStage_time_le : ∀ (c : ℕ) (cs : List (Cell w)),
    (truncStage c).time cs ≤ c * (6 * w + 3) + 3
  | 0, _ => by simp [truncStage, constStage]
  | c + 1, cs => by
    simp only [truncStage, Stage.seq]
    have h1 := dropTop_time_le cs
    have h2 := truncStage_time_le c ((dropTop : Stage w).out cs)
    nlinarith

theorem truncStage_bit : ∀ (c : ℕ) (cs : List (Cell w)), (truncStage c).bit cs = false
  | 0, _ => rfl
  | c + 1, _ => truncStage_bit c _

/-- Clear the tracks in `P`. -/
def cleanCellP (P : Fin w → Bool) (c : Cell w) : Cell w := fun j => if P j then false else c j

/-- The unit state code. -/
def unitCode : Code Unit where
  len := 0
  enc _ := []
  dec _ := ()
  length_enc _ := rfl
  enc_dec_enc _ := rfl

/-- The transducer that clears the tracks of `P`. -/
def cleanT (P : Fin w → Bool) : Transducer w Unit where
  code := unitCode
  init := ()
  step _ c := ((), cleanCellP P c)
  step_dec _ _ := rfl

omit [NeZero w] in
theorem cleanT_run (P : Fin w → Bool) (s : Unit) (cs : List (Cell w)) :
    ((cleanT P).run s cs).2 = cs.map (cleanCellP P) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [Transducer.run_cons, List.map_cons]
    exact congrArg (List.cons _) (ih _)

/-- One rightward pass clearing the tracks of `P` (track `0` excluded); the register ends
`false`. -/
def cleanStage (P : Fin w → Bool) (hP : P 0 = false) : Stage w :=
  (cleanT P).rightStage (fun _ => false) (fun _ => rfl)
    (fun _ c => by simp [cleanT, cleanCellP, hP])

@[simp] theorem cleanStage_out (P : Fin w → Bool) (hP : P 0 = false) (cs : List (Cell w)) :
    (cleanStage P hP).out cs = cs.map (cleanCellP P) :=
  cleanT_run P () cs

@[simp] theorem cleanStage_bit (P : Fin w → Bool) (hP : P 0 = false) (cs : List (Cell w)) :
    (cleanStage P hP).bit cs = false := rfl

theorem cleanStage_time (P : Fin w → Bool) (hP : P 0 = false) (cs : List (Cell w)) :
    (cleanStage P hP).time cs = Transducer.stageTime w 1 cs.length := rfl

/-- Remove `c` cells, then clear the tracks of `P`. -/
def restoreStage (c : ℕ) (P : Fin w → Bool) (hP : P 0 = false) : Stage w :=
  (truncStage c).seq (cleanStage P hP)

/-- Constant of the restoration time per cell. -/
def restoreConst (c : ℕ) : ℕ := c * (6 * w + 3) + 3 + (11 * w + 24)

theorem restoreStage_time_le (c : ℕ) (P : Fin w → Bool) (hP : P 0 = false)
    {cs : List (Cell w)} (h : Marked cs) (hc : c < cs.length) :
    (restoreStage c P hP).time cs ≤ restoreConst (w := w) c * (cs.length - c) := by
  simp only [restoreStage, Stage.seq, cleanStage_time, truncStage_out c h hc, List.length_take]
  have h1 := truncStage_time_le c cs
  have hn : 1 ≤ cs.length - c := by omega
  rw [min_eq_left (by omega)]
  have h2 := Transducer.stageTime_le (w := w) (k := 1) hn
  unfold restoreConst
  nlinarith

end stages

/-! ## 2. The branch program writes only the work tracks -/

section keeps

variable {w : ℕ} [NeZero w]

/-- `S` keeps the length and every track outside `P`, on marked tapes. -/
def SKeeps (P : Fin w → Bool) (S : Stage w) : Prop :=
  ∀ cs, Marked cs → (S.out cs).length = cs.length ∧
    ∀ j, P j = false → track j (S.out cs) = track j cs

/-- `S` keeps the length and every track outside `P`, on marked tapes and every stream. -/
def Keeps (P : Fin w → Bool) (S : RStage w) : Prop :=
  ∀ cs ω, Marked cs → (S.out cs ω).length = cs.length ∧
    ∀ j, P j = false → track j (S.out cs ω) = track j cs

variable {P : Fin w → Bool}

theorem SKeeps.seq {A B : Stage w} (hA : SKeeps P A) (hB : SKeeps P B) : SKeeps P (A.seq B) := by
  intro cs h
  obtain ⟨a1, a2⟩ := hA cs h
  obtain ⟨b1, b2⟩ := hB (A.out cs) (A.marked cs h)
  exact ⟨b1.trans a1, fun j hj => (b2 j hj).trans (a2 j hj)⟩

theorem sKeeps_const (v : Bool) : SKeeps P (constStage v : Stage w) :=
  fun _ _ => ⟨rfl, fun _ _ => rfl⟩

theorem sKeeps_seqList : ∀ l : List (Stage w), (∀ S ∈ l, SKeeps P S) → SKeeps P (seqList l)
  | [], _ => sKeeps_const false
  | S :: l, h => (h S (by simp)).seq (sKeeps_seqList l fun T hT => h T (by simp [hT]))

theorem Keeps.seq {A B : RStage w} (hA : Keeps P A) (hB : Keeps P B) : Keeps P (A.seq B) := by
  intro cs ω h
  obtain ⟨a1, a2⟩ := hA cs ω h
  obtain ⟨b1, b2⟩ := hB (A.out cs ω) (shiftBits (A.used cs ω) ω) (A.marked cs ω h)
  exact ⟨b1.trans a1, fun j hj => (b2 j hj).trans (a2 j hj)⟩

theorem Keeps.cond {A Y N : RStage w} (hA : Keeps P A) (hY : Keeps P Y) (hN : Keeps P N) :
    Keeps P (RStage.cond A Y N) := by
  intro cs ω h
  obtain ⟨a1, a2⟩ := hA cs ω h
  have hm := A.marked cs ω h
  simp only [RStage.cond]
  split
  · obtain ⟨b1, b2⟩ := hY (A.out cs ω) (shiftBits (A.used cs ω) ω) hm
    exact ⟨b1.trans a1, fun j hj => (b2 j hj).trans (a2 j hj)⟩
  · obtain ⟨b1, b2⟩ := hN (A.out cs ω) (shiftBits (A.used cs ω) ω) hm
    exact ⟨b1.trans a1, fun j hj => (b2 j hj).trans (a2 j hj)⟩

theorem keeps_ofStage {S : Stage w} (h : SKeeps P S) : Keeps P (RStage.ofStage S) :=
  fun cs _ hc => h cs hc

theorem keeps_constR (v : Bool) : Keeps P (constR v : RStage w) :=
  keeps_ofStage (sKeeps_const v)

theorem keeps_orR : ∀ l : List (RStage w), (∀ S ∈ l, Keeps P S) → Keeps P (orR l)
  | [], _ => keeps_constR false
  | S :: l, h => Keeps.cond (h S (by simp)) (keeps_constR true)
      (keeps_orR l fun T hT => h T (by simp [hT]))

theorem keeps_norR : ∀ l : List (RStage w), (∀ S ∈ l, Keeps P S) → Keeps P (norR l)
  | [], _ => keeps_constR true
  | S :: l, h => Keeps.cond (h S (by simp)) (keeps_constR false)
      (keeps_norR l fun T hT => h T (by simp [hT]))

theorem keeps_rseqList : ∀ l : List (RStage w), (∀ S ∈ l, Keeps P S) → Keeps P (rseqList l)
  | [], _ => keeps_ofStage (sKeeps_const false)
  | S :: l, h => (h S (by simp)).seq (keeps_rseqList l fun T hT => h T (by simp [hT]))

theorem keeps_loopRun {R : RStage w} (hR : Keeps P R) :
    ∀ (n : ℕ) (cs : List (Cell w)) (ω : Cost.Stream), Marked cs →
      (loopRun R n cs ω).1.length = cs.length ∧
        ∀ j, P j = false → track j (loopRun R n cs ω).1 = track j cs
  | 0, _, _, _ => ⟨rfl, fun _ _ => rfl⟩
  | n + 1, cs, ω, h => by
    obtain ⟨a1, a2⟩ := hR cs ω h
    simp only [loopRun]
    split
    · obtain ⟨b1, b2⟩ := keeps_loopRun hR n (R.out cs ω) (shiftBits (R.used cs ω) ω)
        (R.marked cs ω h)
      exact ⟨b1.trans a1, fun j hj => (b2 j hj).trans (a2 j hj)⟩
    · exact ⟨a1, a2⟩

theorem keeps_loop {R : RStage w} (hR : Keeps P R) (fuel : List (Cell w) → ℕ)
    (hfuel : ∀ cs ω, Marked cs → Done R (fuel cs) cs ω) : Keeps P (loop R fuel hfuel) :=
  fun cs ω h => keeps_loopRun hR (fuel cs) cs ω h

/-- The affine stage writes only its target. -/
theorem sKeeps_affine (coef : Fin w → ℤ) (d : ℤ) {t : Fin w} (ht : t ≠ 0) (hP : P t = true) :
    SKeeps P (affineStage coef d t ht) := fun cs _ =>
  ⟨affineStage_length coef d ht cs, fun j hj =>
    affineStage_track coef d ht cs (fun e => by simp [e, hP] at hj)⟩

theorem sKeeps_divide {a : ℕ} (ha : 0 < a) (src : Fin w) {t : Fin w} (ht : t ≠ 0)
    (hP : P t = true) : SKeeps P (divideStage a src t ht) := fun cs h =>
  ⟨divideStage_length a src ht cs, fun j hj =>
    divideStage_track ha src ht (LinearFiber.Prepare.ne_nil_of_marked h)
      (fun e => by simp [e, hP] at hj)⟩

theorem sKeeps_len (u : Fin w) {t : Fin w} (ht : t ≠ 0) (hP : P t = true) :
    SKeeps P (lenStage u t ht) := fun cs _ =>
  ⟨lenStage_length u ht cs, fun j hj => by
    rw [lenStage_track]
    split_ifs with he
    · simp [he, hP] at hj
    · rfl⟩

theorem sKeeps_neg (coef : Fin w → ℤ) (e : ℤ) {u : Fin w} (hu : u ≠ 0) (hP : P u = true) :
    SKeeps P (negStage coef e u hu) := fun cs _ =>
  ⟨(negStage_track coef e hu cs).1, fun j hj =>
    (negStage_track coef e hu cs).2 j (fun h => by simp [h, hP] at hj)⟩

theorem sKeeps_zero (t : Fin w) : SKeeps P (zeroStage t) := fun cs _ => by
  rw [zeroStage_out]; exact ⟨rfl, fun _ _ => rfl⟩

theorem keeps_top {m t : Fin w} (ht : t ≠ 0) (hm : m ≠ 0) (hPt : P t = true) (hPm : P m = true) :
    Keeps P (topStage m t ht hm) := fun cs ω _ =>
  ⟨by simp [topStage], fun j hj => by
    simp only [topStage, track_reverse]
    rw [track_dtop_ne m t cs.reverse ω (fun e => by simp [e, hPt] at hj)
      (fun e => by simp [e, hPm] at hj), track_reverse, List.reverse_reverse]⟩

theorem keeps_draw (m : Fin w) {t : Fin w} (ht : t ≠ 0) (hPt : P t = true) :
    Keeps P (drawStage m t ht) := fun cs ω _ =>
  ⟨drawStage_length m ht cs ω, fun j hj =>
    drawStage_track_ne m ht cs ω (fun e => by simp [e, hPt] at hj)⟩

end keeps

/-! ### The work tracks of a layout -/

section work

variable {w : ℕ} [NeZero w] {d m : ℕ} (Λ : Layout w d m)

/-- The tracks a branch program may write: `dec`, `mask`, `field`, `num`, `out`, `tmp`. -/
def workList : List (Fin w) :=
  (List.finRange d).flatMap (fun t => [Λ.idx (.dec t), Λ.idx (.mask t), Λ.idx (.field t)]) ++
    (List.finRange m).flatMap (fun r => [Λ.idx (.num r), Λ.idx (.out r)]) ++ [Λ.idx .tmp]

/-- Membership in the work tracks. -/
def workP (j : Fin w) : Bool := decide (j ∈ workList Λ)

theorem workP_dec (t : Fin d) : workP Λ (Λ.idx (.dec t)) = true := by
  simp only [workP, workList, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  exact Or.inl (Or.inl ⟨t, Or.inl rfl⟩)
theorem workP_mask (t : Fin d) : workP Λ (Λ.idx (.mask t)) = true := by
  simp only [workP, workList, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  exact Or.inl (Or.inl ⟨t, Or.inr (Or.inl rfl)⟩)
theorem workP_field (t : Fin d) : workP Λ (Λ.idx (.field t)) = true := by
  simp only [workP, workList, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  exact Or.inl (Or.inl ⟨t, Or.inr (Or.inr rfl)⟩)
theorem workP_num (r : Fin m) : workP Λ (Λ.idx (.num r)) = true := by
  simp only [workP, workList, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  exact Or.inl (Or.inr ⟨r, Or.inl rfl⟩)
theorem workP_out (r : Fin m) : workP Λ (Λ.idx (.out r)) = true := by
  simp only [workP, workList, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  exact Or.inl (Or.inr ⟨r, Or.inr rfl⟩)
theorem workP_tmp : workP Λ (Λ.idx .tmp) = true := by
  simp only [workP, workList, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  exact Or.inr trivial

theorem workP_zero : workP Λ 0 = false := by
  simp only [workP, workList, decide_eq_false_iff_not, List.mem_append, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false, not_or, not_exists]
  refine ⟨⟨fun t => ⟨?_, ?_, ?_⟩, fun r => ⟨?_, ?_⟩⟩, ?_⟩ <;>
    exact fun h => Λ.ne_zero _ h.symm

/-! ### `boxR` keeps every other track -/

variable (F : Shape d m) (κ : Fin d → ℕ)

theorem sKeeps_prepAll : SKeeps (workP Λ) (prepAll Λ F κ) := by
  refine sKeeps_seqList _ fun S hS => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
  exact (sKeeps_affine _ _ _ (workP_tmp Λ)).seq ((sKeeps_divide F.den_pos _ _ (workP_dec Λ j)).seq
    ((sKeeps_len _ _ (workP_mask Λ j)).seq (sKeeps_affine _ _ _ (workP_field Λ j))))

theorem keeps_rejectR : Keeps (workP Λ) (rejectR Λ F κ) :=
  keeps_orR _ fun S hS => by
    obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 hS
    exact keeps_ofStage (sKeeps_neg _ _ _ (workP_tmp Λ))

theorem keeps_acceptR : Keeps (workP Λ) (acceptR Λ F κ) :=
  keeps_norR _ fun S hS => by
    obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 hS
    exact keeps_ofStage (sKeeps_neg _ _ _ (workP_tmp Λ))

theorem keeps_moreR : Keeps (workP Λ) (moreR Λ F κ) :=
  Keeps.cond (keeps_rejectR Λ F κ) (keeps_constR false)
    (Keeps.cond (keeps_acceptR Λ F κ) (keeps_constR false) (keeps_constR true))

theorem keeps_unreadR : Keeps (workP Λ) (unreadR Λ) :=
  keeps_orR _ fun S hS => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
    exact Keeps.cond (keeps_ofStage (sKeeps_zero _)) (keeps_constR false) (keeps_constR true)

theorem keeps_drawRound : Keeps (workP Λ) (drawRound Λ) :=
  keeps_rseqList _ fun S hS => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
    exact keeps_top _ _ (workP_field Λ j) (workP_mask Λ j)

theorem keeps_roundR : Keeps (workP Λ) (roundR Λ F κ) :=
  (keeps_drawRound Λ).seq (Keeps.cond (keeps_moreR Λ F κ) (keeps_unreadR Λ) (keeps_constR false))

theorem keeps_phaseB : Keeps (workP Λ) (phaseB Λ F κ) :=
  Keeps.cond (keeps_moreR Λ F κ) (keeps_loop (keeps_roundR Λ F κ) _ _) (keeps_constR false)

theorem keeps_phaseC : Keeps (workP Λ) (phaseC Λ F κ) := by
  refine Keeps.cond (keeps_rejectR Λ F κ) (keeps_constR false) ?_
  refine Keeps.seq ?_ ((keeps_ofStage ?_).seq (keeps_constR true))
  · exact keeps_rseqList _ fun S hS => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
      exact keeps_draw _ _ (workP_field Λ j)
  · refine sKeeps_seqList _ fun S hS => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hS
    exact (sKeeps_affine _ _ _ (workP_num Λ i)).seq
      (sKeeps_divide F.den_pos _ _ (workP_out Λ i))

/-- **`boxR` writes only the work tracks of its layout.** -/
theorem keeps_boxR : Keeps (workP Λ) (boxR Λ F κ) :=
  (keeps_ofStage (sKeeps_prepAll Λ F κ)).seq ((keeps_phaseB Λ F κ).seq (keeps_phaseC Λ F κ))

end work

/-! ## 3. Exact restoration after a branch program -/

namespace FairBox

variable {m : ℕ} (X : FairBox m)

/-- The residue key as a vector over the coordinates of the box. -/
def kv (κ : Normalize.Key X.affine) : Fin X.d → ℕ := κ.val

/-- The work tracks of the prepared tape are clear. -/
def Clean : Prop := ∀ j, workP X.Λ j = true → ∀ c ∈ X.cs, c j = false

/-- The restoration of a branch: remove the `extCells F` appended cells, clear the work tracks. -/
def restore : Stage X.w := restoreStage (extCells X.F) (workP X.Λ) (workP_zero X.Λ)

theorem prog_out (κ : Normalize.Key X.affine) (ω : Cost.Stream) :
    (X.prog κ).out X.cs ω =
      (boxR X.Λ X.F (kv X κ)).out (extOut (extCells X.F) X.cs) (shiftBits 0 ω) := rfl

theorem marked_prog_out (κ : Normalize.Key X.affine) (ω : Cost.Stream) :
    Marked ((X.prog κ).out X.cs ω) := (X.prog κ).marked X.cs ω X.enc.marked

theorem length_prog_out (κ : Normalize.Key X.affine) (ω : Cost.Stream) :
    ((X.prog κ).out X.cs ω).length = X.cs.length + extCells X.F := by
  have hme : Marked (extOut (extCells X.F) X.cs) :=
    (extendBy (extCells X.F)).marked X.cs X.enc.marked
  rw [prog_out, (keeps_boxR X.Λ X.F (kv X κ) (extOut (extCells X.F) X.cs) (shiftBits 0 ω)
    hme).1, length_extOut]

/-- **Exact restoration.** On every stream, accepted or not, the restoration after the branch
program gives back the prepared tape. -/
theorem restore_prog (hX : FairBox.Clean X) (κ : Normalize.Key X.affine) (ω : Cost.Stream) :
    (FairBox.restore X).out ((X.prog κ).out X.cs ω) = X.cs := by
  have hm := X.enc.marked
  have hme : Marked (extOut (extCells X.F) X.cs) := (extendBy (extCells X.F)).marked X.cs hm
  have hk := keeps_boxR X.Λ X.F (kv X κ) _ (shiftBits 0 ω) hme
  have hlen := FairBox.length_prog_out X κ ω
  have hn : 0 < X.cs.length := List.length_pos_of_ne_nil (LinearFiber.Prepare.ne_nil_of_marked hm)
  simp only [restore, restoreStage, Stage.seq, cleanStage_out]
  rw [truncStage_out _ (FairBox.marked_prog_out X κ ω) (by omega), hlen, Nat.add_sub_cancel]
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_take]
  funext j
  unfold cleanCellP
  cases hj : workP X.Λ j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have ht := congrArg (fun l => l[i]?) (hk.2 j hj)
    rw [← prog_out] at ht
    have hi₁ : i < ((X.prog κ).out X.cs ω).length := by omega
    have hi₂ : i < (extOut (extCells X.F) X.cs).length := by rw [length_extOut]; omega
    simp only [track, List.getElem?_map, List.getElem?_eq_getElem hi₁,
      List.getElem?_eq_getElem hi₂, Option.map_some, Option.some.injEq] at ht
    rw [ht]
    exact congrFun (List.getElem_append_left
      (bs := List.replicate (extCells X.F) (topCopy X.cs)) h2) j
  · simp only [↓reduceIte]
    exact (hX j hj _ (List.getElem_mem h2)).symm

theorem restore_time_le (κ : Normalize.Key X.affine) (ω : Cost.Stream) :
    (FairBox.restore X).time ((X.prog κ).out X.cs ω) ≤
      restoreConst (w := X.w) (extCells X.F) * X.cs.length := by
  have hlen := FairBox.length_prog_out X κ ω
  have hn : 0 < X.cs.length :=
    List.length_pos_of_ne_nil (LinearFiber.Prepare.ne_nil_of_marked X.enc.marked)
  have := restoreStage_time_le (extCells X.F) (workP X.Λ) (workP_zero X.Λ)
    (FairBox.marked_prog_out X κ ω) (by omega)
  rw [hlen, Nat.add_sub_cancel] at this
  exact this

/-- **The branch with restoration on rejection.** Run `prog κ`; if it accepts, stop with the output
on the tape; otherwise restore the prepared tape. One fixed bit program. -/
def rewind (κ : Normalize.Key X.affine) : RStage X.w :=
  RStage.cond (X.prog κ) (constR true) (RStage.ofStage (FairBox.restore X))

variable (κ : Normalize.Key X.affine) (v : ℕ → Bool)

theorem rewind_bit : (FairBox.rewind X κ).bit X.cs v = (X.prog κ).bit X.cs v := by
  simp only [rewind, RStage.cond]
  split <;> simp_all [constR, constStage, RStage.ofStage, restore, restoreStage, Stage.seq]

theorem rewind_used : (FairBox.rewind X κ).used X.cs v = (X.prog κ).used X.cs v := by
  simp only [rewind, RStage.cond]
  split <;> simp [constR, RStage.ofStage]

theorem rewind_out_of_accept (h : (X.prog κ).bit X.cs v = true) :
    (FairBox.rewind X κ).out X.cs v = (X.prog κ).out X.cs v := by
  simp only [rewind, RStage.cond, h, ↓reduceIte]
  rfl

theorem rewind_out_of_reject (hX : FairBox.Clean X) (h : (X.prog κ).bit X.cs v = false) :
    (FairBox.rewind X κ).out X.cs v = X.cs := by
  simp only [rewind, RStage.cond, h, Bool.false_eq_true, ↓reduceIte]
  exact FairBox.restore_prog X hX κ v

theorem rewind_time :
    (FairBox.rewind X κ).time X.cs v = (X.prog κ).time X.cs v +
      ((if (X.prog κ).bit X.cs v then 3
        else (FairBox.restore X).time ((X.prog κ).out X.cs v)) + 1) := by
  simp only [rewind, RStage.cond]
  split <;> rfl

theorem rewind_time_le :
    (FairBox.rewind X κ).time X.cs v ≤
      (X.prog κ).time X.cs v + restoreConst (w := X.w) (extCells X.F) * X.cs.length + 4 := by
  rw [rewind_time]
  have := FairBox.restore_time_le X κ v
  split <;> omega

/-- **The run of a rejecting attempt.** On rejection the branch program with restoration is one
`Cost.Runs` from the prepared tape back to the prepared tape: same bits read, register `false`. -/
theorem rewind_runs_reject (hX : FairBox.Clean X) (h : (X.prog κ).bit X.cs v = false)
    (E : List Bool)
    (b : Bool) :
    Cost.Runs (FairBox.rewind X κ).prog ⟨rest X.cs E, [], b⟩ v ⟨rest X.cs E, [], false⟩
      ((X.prog κ).used X.cs v) ((FairBox.rewind X κ).time X.cs v) := by
  have r := (FairBox.rewind X κ).runs X.enc.marked E b v
  rw [FairBox.rewind_out_of_reject X κ v hX h, FairBox.rewind_bit X κ v, h,
    FairBox.rewind_used X κ v] at r
  exact r

/-- The run of an accepting attempt: the tape and register are those of `prog κ`. -/
theorem rewind_runs_accept (h : (X.prog κ).bit X.cs v = true) (E : List Bool) (b : Bool) :
    Cost.Runs (FairBox.rewind X κ).prog ⟨rest X.cs E, [], b⟩ v
      ⟨rest ((X.prog κ).out X.cs v) E, [], true⟩
      ((X.prog κ).used X.cs v) ((FairBox.rewind X κ).time X.cs v) := by
  have r := (FairBox.rewind X κ).runs X.enc.marked E b v
  rw [FairBox.rewind_out_of_accept X κ v h, FairBox.rewind_bit X κ v, h,
    FairBox.rewind_used X κ v] at r
  exact r

/-- **Restoration after the output is read** (for repeated samples). After an accepting attempt,
once the output tracks have been read, the same restoration stage gives back the prepared tape, in
at most `restoreConst · n` further steps and no random bits. This is not charged to the trial. -/
theorem restore_after_accept (hX : FairBox.Clean X) (E : List Bool) (b : Bool) :
    Cost.Runs (FairBox.restore X).prog ⟨rest ((X.prog κ).out X.cs v) E, [], b⟩ v
      ⟨rest X.cs E, [], false⟩ 0
      ((FairBox.restore X).time ((X.prog κ).out X.cs v)) ∧
    (FairBox.restore X).time ((X.prog κ).out X.cs v) ≤
      restoreConst (w := X.w) (extCells X.F) * X.cs.length := by
  refine ⟨?_, FairBox.restore_time_le X κ v⟩
  have r := (RStage.ofStage (FairBox.restore X)).runs (FairBox.marked_prog_out X κ v) E b v
  simp only [RStage.ofStage] at r
  rw [FairBox.restore_prog X hX κ v] at r
  exact r

end FairBox

/-! ## 4. The family trial with restoration -/

section family

open Padding Prefix Boundary

variable {m : ℕ} (ps : List (Pair m))

/-- **The early-rejecting family trial with restoration.** As `machT`: read the header, stop on an
unused index; read the padding bit by bit, stop at the first `1`; then run the branch with
restoration `FairBox.rewind`, which on rejection leaves the prepared tape. -/
def resetT : Trial (Fin m → ℕ) where
  result ω :=
    match ps[hdr (rowsOf ps) ω]? with
    | none => none
    | some p =>
      match padOne (rowsOf ps) p.row ω with
      | some _ => none
      | none =>
        if (FairBox.rewind p.1 p.2).bit p.1.cs (bstream ps p ω) then
          some fun i => (num (p.1.Λ.idx (.out i))
            ((FairBox.rewind p.1 p.2).out p.1.cs (bstream ps p ω))).toNat
        else none
  used ω :=
    match ps[hdr (rowsOf ps) ω]? with
    | none => hdrLen (rowsOf ps)
    | some p =>
      match padOne (rowsOf ps) p.row ω with
      | some t => hdrLen (rowsOf ps) + t + 1
      | none => hdrLen (rowsOf ps) + padLen (rowsOf ps) p.row +
          (FairBox.rewind p.1 p.2).used p.1.cs (bstream ps p ω)
  cost ω := hdrLen (rowsOf ps) + 1 +
    match ps[hdr (rowsOf ps) ω]? with
    | none => 0
    | some p =>
      match padOne (rowsOf ps) p.row ω with
      | some t => t + 1
      | none => padLen (rowsOf ps) p.row +
          (FairBox.rewind p.1 p.2).time p.1.cs (bstream ps p ω)
  determined ω ω' h := by
    have hh : hdr (rowsOf ps) ω' = hdr (rowsOf ps) ω := hdr_congr _ fun i hi => h i (by
      split <;> [omega; (split <;> omega)])
    simp only [hh]
    cases hp : ps[hdr (rowsOf ps) ω]? with
    | none => simp
    | some p =>
      simp only [hp] at h
      cases ht : padOne (rowsOf ps) p.row ω with
      | some t =>
        simp only [ht] at h
        dsimp only
        rw [padOne_congr_some _ ht h, ht]
        simp
      | none =>
        simp only [ht] at h
        dsimp only
        rw [padOne_congr _ fun i hi => h i (by omega), ht]
        have hb : ∀ i < (FairBox.rewind p.1 p.2).used p.1.cs (bstream ps p ω),
            bstream ps p ω i = bstream ps p ω' i := fun i hi => h _ (by omega)
        obtain ⟨d₁, d₂, d₃, d₄⟩ := rstage_determined (FairBox.rewind p.1 p.2) p.1.enc.marked hb
        simp [d₁, d₂, d₃, d₄]

/-- An unused header index: the attempt fails after reading the header; no branch program runs
and the tape is not touched. -/
theorem resetT_header_reject {ω : ℕ → Bool} (h : ps[hdr (rowsOf ps) ω]? = none) :
    (resetT ps).result ω = none ∧ (resetT ps).used ω = hdrLen (rowsOf ps) ∧
      (resetT ps).cost ω = hdrLen (rowsOf ps) + 1 := by
  simp [resetT, h]

/-- A `1` in the padding at position `t`: the attempt fails after `t + 1` padding bits; no branch
program runs and the tape is not touched. -/
theorem resetT_padding_reject {ω : ℕ → Bool} {p : Pair m} (hp : ps[hdr (rowsOf ps) ω]? = some p)
    {t : ℕ} (ht : padOne (rowsOf ps) p.row ω = some t) :
    (resetT ps).result ω = none ∧ (resetT ps).used ω = hdrLen (rowsOf ps) + t + 1 ∧
      (resetT ps).cost ω = hdrLen (rowsOf ps) + 1 + (t + 1) := by
  simp [resetT, hp, ht]

/-- **Same result and same bits as `machT`** on every stream. -/
theorem resetT_eq_machT (ω : ℕ → Bool) :
    (resetT ps).used ω = (machT ps).used ω ∧ (resetT ps).result ω = (machT ps).result ω := by
  cases hp : ps[hdr (rowsOf ps) ω]? with
  | none => simp [resetT, machT, hp]
  | some p =>
    cases ht : padOne (rowsOf ps) p.row ω with
    | some t => simp [resetT, machT, hp, ht]
    | none =>
      simp only [resetT, machT, hp, ht, FairBox.rewind_used, FairBox.rewind_bit]
      refine ⟨trivial, ?_⟩
      cases hb : (p.1.prog p.2).bit p.1.cs (bstream ps p ω)
      · simp
      · simp only [↓reduceIte, FairBox.rewind_out_of_accept _ _ _ hb]

theorem resetT_spec (ω : ℕ → Bool) :
    (resetT ps).used ω = usedOf (rowsOf ps) ω ∧
      (resetT ps).result ω = machResult (rowsOf ps) ω := by
  rw [(resetT_eq_machT ps ω).1, (resetT_eq_machT ps ω).2]
  exact machT_spec ps ω

/-- The cost of one attempt: as `machT`, plus the restoration after a rejecting branch. -/
theorem resetT_cost_le_machT (ω : ℕ → Bool) :
    (resetT ps).cost ω ≤ (machT ps).cost ω +
      (match ps[hdr (rowsOf ps) ω]? with
        | none => 0
        | some p => restoreConst (w := p.1.w) (extCells p.1.F) * p.1.cs.length + 4) := by
  cases hp : ps[hdr (rowsOf ps) ω]? with
  | none => simp [resetT, machT, hp]
  | some p =>
    cases ht : padOne (rowsOf ps) p.row ω with
    | some t => simp [resetT, machT, hp, ht]
    | none =>
      simp only [resetT, machT, hp, ht]
      have := FairBox.rewind_time_le p.1 p.2 (bstream ps p ω)
      linarith

/-- Cost of one attempt against the comparisons, with `A` bounding the branch time and the
restoration on every branch. -/
theorem resetT_cost {A : ℕ}
    (hA : ∀ p ∈ ps, p.1.K p.2 * (p.1.cs.length + extCells p.1.F) +
      (restoreConst (w := p.1.w) (extCells p.1.F) * p.1.cs.length + 4) ≤ A)
    (ω : ℕ → Bool) :
    (resetT ps).cost ω ≤ (len (rowsOf ps) + 2 + A) * (cmpOf (rowsOf ps) ω + 1) := by
  have hL : hdrLen (rowsOf ps) ≤ len (rowsOf ps) := by rw [len_eq]; omega
  cases hp : ps[hdr (rowsOf ps) ω]? with
  | none =>
    have hr : (rowsOf ps)[hdr (rowsOf ps) ω]? = none := by rw [rowsOf_getElem?, hp]; rfl
    simp only [resetT, cmpOf, hp, hr]
    nlinarith
  | some p =>
    have hr := rowsOf_hdr ps hp
    have hmem := mem_of_getElem? ps hp
    have hpad : padLen (rowsOf ps) p.row + hdrLen (rowsOf ps) ≤ len (rowsOf ps) := by
      have := padLen_add (rowsOf ps) hmem; rw [len_eq]; omega
    cases ht : padOne (rowsOf ps) p.row ω with
    | some t =>
      have := ((padOne_eq_some (rowsOf ps)).1 ht).2.1
      simp only [resetT, cmpOf, hp, hr, ht]
      nlinarith
    | none =>
      obtain ⟨-, -, -, g₄⟩ := p.1.prog_spec p.2 (bstream ps p ω)
      have g₅ := FairBox.rewind_time_le p.1 p.2 (bstream ps p ω)
      have hd : dRound (rowsOf ps) p.row ω = decisionRound p.row.rows p.row.thr (lens p.row.box)
          (wordOf (lens p.row.box) (bstream ps p ω)) := rfl
      simp only [resetT, cmpOf, hp, hr, ht]
      rw [hd]
      simp only [Pair.row] at g₄ ⊢
      set r := decisionRound (normBox p.1.affine p.2).rows (normBox p.1.affine p.2).thr
        (lens (normBox p.1.affine p.2).box)
        (wordOf (lens (normBox p.1.affine p.2).box) (bstream ps p ω))
      have hK := hA p (List.mem_of_getElem? hp)
      set R := restoreConst (w := p.1.w) (extCells p.1.F) * p.1.cs.length + 4
      have h1 : p.1.K p.2 * (p.1.cs.length + extCells p.1.F) * (r + 1) + R ≤ A * (r + 1) := by
        have : (p.1.K p.2 * (p.1.cs.length + extCells p.1.F) + R) * (r + 1) ≤ A * (r + 1) :=
          Nat.mul_le_mul_right _ hK
        nlinarith
      have hR : R = restoreConst (w := p.1.w) (extCells p.1.F) * p.1.cs.length + 4 := rfl
      have h2 : (FairBox.rewind p.1 p.2).time p.1.cs (bstream ps p ω) ≤ A * (r + 1) := by
        linarith
      simp only [Pair.row] at hpad
      have h3 : len (rowsOf ps) + 1 + A * (r + 1) ≤ (len (rowsOf ps) + 2 + A) * (r + 1 + 1) := by
        nlinarith
      linarith

/-- **Guarantees of the trial with restoration.** The same as `machT_refinement`: uniform,
stops almost surely, `log₂ |S| + O(1)` expected bits; expected total time, restorations included,
at most `(q + 2 + A) (2 C + 2) 2 ^ c`. -/
theorem resetT_refinement {S : Set (Fin m → ℕ)} (h : Box.Represents ((rowsOf ps).map RowBox.box) S)
    (hS : S.Nonempty) {c d₀ : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hq : len (rowsOf ps) ≤ c + Nat.clog 2 S.ncard)
    (hp : (2⁻¹ : ℝ≥0∞) ^ c ≤ (fairTrial (rowsOf ps)).succProb)
    (hd : ∀ R ∈ rowsOf ps, R.box.dim ≤ d₀) (hC : ∀ R ∈ rowsOf ps, roundConst R.rows ≤ C)
    {A : ℕ} (hA : ∀ p ∈ ps, p.1.K p.2 * (p.1.cs.length + extCells p.1.F) +
      (restoreConst (w := p.1.w) (extCells p.1.F) * p.1.cs.length + 4) ≤ A) :
    UniformOutput fairBits (resetT ps).output S ∧
      fairBits {ω | (resetT ps).output ω = none} = 0 ∧
      ∫⁻ ω, (resetT ps).totalUsed ω ∂fairBits ≤
        ENNReal.ofReal (Real.logb 2 S.ncard +
          (c + 1 + (hdrLen (rowsOf ps) + 2 + 2 * d₀ * C) * 2 ^ c)) ∧
      ∫⁻ ω, (resetT ps).totalCost ω ∂fairBits ≤
        ((len (rowsOf ps) + 2 + A : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (2 * C) + 2) *
          ENNReal.ofReal (2 ^ c) := by
  have hu : ∀ ω, (resetT ps).used ω = usedOf (rowsOf ps) ω := fun ω => (resetT_spec ps ω).1
  have hr : ∀ ω, (resetT ps).result ω = machResult (rowsOf ps) ω := fun ω => (resetT_spec ps ω).2
  obtain ⟨m₁, m₂, -, m₄⟩ := mach_refinement (rowsOf ps) hu hr h hS hC0 hq hp hd hC
  refine ⟨m₁, m₂, m₄, ?_⟩
  refine lintegral_totalCost_of_mach (rowsOf ps) hu hr hC hp fun ω => ?_
  have := resetT_cost ps hA ω
  exact_mod_cast this

end family

/-! ## 5. The execution with restoration -/

section exec

open FairIntegration

theorem start_congr {α : Type*} {T T' : Trial α} (hu : T.used = T'.used) (ω : ℕ → Bool) :
    ∀ j, T.start ω j = T'.start ω j
  | 0 => rfl
  | j + 1 => by simp only [Trial.start, start_congr hu ω j, hu]

theorem attempt_congr {α : Type*} {T T' : Trial α} (hu : T.used = T'.used) (ω : ℕ → Bool)
    (j : ℕ) : T.attempt ω j = T'.attempt ω j := by
  simp only [Trial.attempt, start_congr hu ω j]

theorem output_congr {α : Type*} {T T' : Trial α} (hr : T.result = T'.result)
    (hu : T.used = T'.used) : T.output = T'.output := by
  classical
  funext ω
  have ha := attempt_congr hu ω
  have hf : ∀ j, T.Fails ω j ↔ T'.Fails ω j := fun j => by simp only [Trial.Fails, ha, hr]
  unfold Trial.output
  by_cases h : ∃ j, ¬T.Fails ω j
  · have h' : ∃ j, ¬T'.Fails ω j := let ⟨j, hj⟩ := h; ⟨j, (not_congr (hf j)).1 hj⟩
    simp only [h, h', ↓reduceDIte]
    have hn : Nat.find h = Nat.find h' := le_antisymm
      (Nat.find_min' h ((not_congr (hf _)).2 (Nat.find_spec h')))
      (Nat.find_min' h' ((not_congr (hf _)).1 (Nat.find_spec h)))
    rw [hn, ha, hr]
  · have h' : ¬∃ j, ¬T'.Fails ω j := fun ⟨j, hj⟩ => h ⟨j, (not_congr (hf j)).2 hj⟩
    simp only [h, h', ↓reduceDIte]

theorem totalUsed_congr {α : Type*} {T T' : Trial α} (hr : T.result = T'.result)
    (hu : T.used = T'.used) : T.totalUsed = T'.totalUsed := by
  classical
  funext ω
  have ha := attempt_congr hu ω
  unfold Trial.totalUsed
  refine tsum_congr fun j => ?_
  have hf : (∀ i < j, T.Fails ω i) ↔ (∀ i < j, T'.Fails ω i) := by
    simp only [Trial.Fails, ha, hr]
  rw [ha j, hu]
  exact if_congr hf rfl rfl

variable {N : ℕ} {α : Type*}

/-- The execution: `infinite` if `inf`, `empty` if there is no prepared box, and otherwise restarts
of `resetT (pairsOf Xs)` with outputs relabelled by `f`. -/
noncomputable def resetMergedExec (f : (Fin N → ℕ) → α) (inf : Bool) (cost : ℕ)
    (Xs : List (FairBox N)) : Execution α :=
  if inf then
    { decision := .infinite
      decideCost := cost
      sample := fun _ => none
      sampleCost := fun _ => 0
      bitsRead := fun _ => 0 }
  else if Xs.isEmpty then
    { decision := .empty
      decideCost := cost
      sample := fun _ => none
      sampleCost := fun _ => 0
      bitsRead := fun _ => 0 }
  else
    Execution.ofTrial .finite cost (Signed.mapTrial (resetT (pairsOf Xs)) f)

variable (f : (Fin N → ℕ) → α) (inf : Bool) (cost : ℕ) (Xs : List (FairBox N))

theorem mapTrial_resetT_result :
    (Signed.mapTrial (resetT (pairsOf Xs)) f).result =
      (Signed.mapTrial (machT (pairsOf Xs)) f).result := by
  funext ω
  simp only [Signed.mapTrial, (resetT_eq_machT (pairsOf Xs) ω).2]

theorem mapTrial_resetT_used :
    (Signed.mapTrial (resetT (pairsOf Xs)) f).used =
      (Signed.mapTrial (machT (pairsOf Xs)) f).used := by
  funext ω
  exact (resetT_eq_machT (pairsOf Xs) ω).1

/-- Same decision, decision cost, output and bits read as `fairMergedExec`; only the sampling cost
differs (the restorations). -/
theorem resetMergedExec_eq :
    (resetMergedExec f inf cost Xs).decision = (fairMergedExec f inf cost Xs).decision ∧
      (resetMergedExec f inf cost Xs).decideCost = (fairMergedExec f inf cost Xs).decideCost ∧
      (resetMergedExec f inf cost Xs).sample = (fairMergedExec f inf cost Xs).sample ∧
      (resetMergedExec f inf cost Xs).bitsRead = (fairMergedExec f inf cost Xs).bitsRead := by
  unfold resetMergedExec fairMergedExec
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, output_congr (mapTrial_resetT_result f Xs) (mapTrial_resetT_used f Xs),
      totalUsed_congr (mapTrial_resetT_result f Xs) (mapTrial_resetT_used f Xs)⟩

theorem resetMergedExec_random_of_ne_finite
    (hd : (resetMergedExec f inf cost Xs).decision ≠ .finite) (ω : ℕ → Bool) :
    (resetMergedExec f inf cost Xs).sample ω = none ∧
      (resetMergedExec f inf cost Xs).sampleCost ω = 0 ∧
      (resetMergedExec f inf cost Xs).bitsRead ω = 0 := by
  unfold resetMergedExec at hd ⊢
  split_ifs at hd ⊢
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact absurd rfl hd

theorem resetMergedExec_false_of_ne_nil (hne : Xs ≠ []) :
    resetMergedExec f false cost Xs =
      Execution.ofTrial .finite cost (Signed.mapTrial (resetT (pairsOf Xs)) f) := by
  cases Xs with
  | nil => exact absurd rfl hne
  | cons X Xs => rfl

variable {f cost Xs}

/-- **Guarantees of the execution with restoration**, as `fairMergedExec_refinement`, with
`A_step` bounding branch time plus restoration time. -/
theorem resetMergedExec_refinement {U : Set (Fin N → ℕ)}
    (hf : Set.InjOn f U)
    (hrep : Box.Represents ((Xs.map FairBox.affine).map AffineBox.toBox) U) (hU : U.Nonempty)
    {s K d₀ M c : ℕ} {C₀ : ℝ}
    (hsize : Box.SizeBound ((Xs.map FairBox.affine).map AffineBox.toBox) C₀ U)
    (hlen : Xs.length ≤ s) (hden : ∀ X ∈ Xs, X.affine.den ^ X.affine.dim ≤ K)
    (hdim : ∀ X ∈ Xs, X.affine.dim ≤ d₀) (hcoef : ∀ X ∈ Xs, coefBound X.affine ≤ M)
    (hc : (2 : ℝ) ^ (d₀ + 1) * (s * K : ℕ) * C₀ ≤ 2 ^ c)
    {L_tape A_step : ℕ}
    (htape : ∀ X ∈ Xs, X.cs.length ≤ L_tape)
    (hA : ∀ X ∈ Xs, ∀ κ : Normalize.Key X.affine,
      X.K κ * (X.cs.length + extCells X.F) +
        (restoreConst (w := X.w) (extCells X.F) * X.cs.length + 4) ≤ A_step) :
    let E := resetMergedExec f false cost Xs
    let C : ℝ := (d₀ + N) * (2 * d₀ + M)
    UniformOutput fairBits E.sample (f '' U) ∧
      fairBits {ω | E.sample ω = none} = 0 ∧
      ∫⁻ ω, E.bitsRead ω ∂fairBits ≤
        ENNReal.ofReal (Real.logb 2 (f '' U).ncard +
          (c + 1 + ((s * K : ℕ) + 2 + 2 * d₀ * C) * 2 ^ c)) ∧
      ∫⁻ ω, E.sampleCost ω ∂fairBits ≤
        (((s * K + d₀ * L_tape + 2 + A_step : ℕ) *
          (Nat.ceil (2 * C) + 2) * 2 ^ c : ℕ) : ℝ≥0∞) := by
  intro E C
  have hA₀ : ∀ X ∈ Xs, ∀ κ : Normalize.Key X.affine,
      X.K κ * (X.cs.length + extCells X.F) ≤ A_step := fun X hX κ =>
    le_trans (Nat.le_add_right _ _) (hA X hX κ)
  obtain ⟨r₁, r₂, r₃, -⟩ := fairMergedExec_refinement (cost := cost) hf hrep hU hsize hlen hden
    hdim hcoef hc htape hA₀
  obtain ⟨-, -, e₃, e₄⟩ := resetMergedExec_eq f false cost Xs
  refine ⟨by rw [e₃]; exact r₁, by rw [e₃]; exact r₂, by rw [e₄]; exact r₃, ?_⟩
  have hC0 : 0 ≤ C := by positivity
  have hne : Xs ≠ [] := ne_nil_of_represents_fair hrep hU
  have hE : E = Execution.ofTrial .finite cost (Signed.mapTrial (resetT (pairsOf Xs)) f) :=
    resetMergedExec_false_of_ne_nil f cost Xs hne
  set ps := pairsOf Xs
  set rs := rowsOf ps
  have hrs : rs = normCode (Xs.map FairBox.affine) := rowsOf_pairsOf Xs
  have hrep' : Box.Represents (rs.map RowBox.box) U := by
    rw [hrs, map_box_normCode]; exact Normalize.represents hrep
  have hmd : Box.maxDim (Normalize.boxes (Xs.map FairBox.affine)) ≤ d₀ :=
    Normalize.dimension.trans (Fair.maxDim_le fun B hB => by
      obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hB
      obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hP
      exact hdim X hX)
  have hbl : (Normalize.boxes (Xs.map FairBox.affine)).length ≤ s * K :=
    (Normalize.count fun P hP => by
      obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hP
      exact hden X hX).trans (Nat.mul_le_mul_right _ (by simpa using hlen))
  have he : (2 : ℝ) ^ (Box.maxDim (Normalize.boxes (Xs.map FairBox.affine)) + 1) *
      (Normalize.boxes (Xs.map FairBox.affine)).length * C₀ ≤ 2 ^ c := by
    refine le_trans ?_ hc
    have hC₀ : 0 ≤ C₀ := by
      obtain ⟨X, hX⟩ := List.exists_mem_of_ne_nil Xs hne
      have h1 := hsize X.affine.toBox (List.mem_map_of_mem (List.mem_map_of_mem hX))
      have h2 : (0 : ℝ) < X.affine.toBox.size := by exact_mod_cast X.affine.toBox.size_pos
      have h3 : (0 : ℝ) < U.ncard := by
        exact_mod_cast (Set.ncard_pos hrep.finite).2 hU
      nlinarith
    gcongr
    norm_num
  obtain ⟨hq, hpr⟩ := Normalize.rate hrep hU hsize he
  have hq' : len rs ≤ c + Nat.clog 2 U.ncard := by rw [hrs, len_normCode]; exact hq
  have hp : (2⁻¹ : ℝ≥0∞) ^ c ≤ (fairTrial rs).succProb := by
    rw [fairTrial_succProb rs hrep', Boundary.natCast_mul_two_inv_pow, hrs, len_normCode,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hpr
  have hd : ∀ R ∈ rs, R.box.dim ≤ d₀ := by
    intro R hR
    rw [hrs] at hR
    obtain ⟨P, hP, r, rfl⟩ := mem_normCode hR
    obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hP
    exact hdim X hX
  have hCr : ∀ R ∈ rs, Boundary.roundConst R.rows ≤ C := by
    intro R hR
    rw [hrs] at hR
    obtain ⟨P, hP, r, rfl⟩ := mem_normCode hR
    obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hP
    refine (roundConst_normRows_le X.affine).trans ?_
    have h1 : (X.affine.dim : ℝ) ≤ d₀ := by exact_mod_cast hdim X hX
    have h2 : (coefBound X.affine : ℝ) ≤ M := by exact_mod_cast hcoef X hX
    show _ ≤ ((d₀ : ℝ) + N) * (2 * d₀ + M)
    gcongr
  have hA' : ∀ p ∈ ps, p.1.K p.2 * (p.1.cs.length + extCells p.1.F) +
      (restoreConst (w := p.1.w) (extCells p.1.F) * p.1.cs.length + 4) ≤ A_step := fun p hp =>
    hA p.1 (mem_pairsOf hp) p.2
  obtain ⟨-, -, -, m₄⟩ := resetT_refinement ps hrep' hU hC0 hq' hp hd hCr hA'
  have hlen_rs : len rs ≤ s * K + d₀ * L_tape :=
    len_rowsOf_pairsOf_le Xs hlen hden hdim htape
  rw [hE, Execution.ofTrial, Signed.mapTrial_totalCost]
  refine m₄.trans ?_
  have h1 : ((len rs + 2 + A_step : ℕ) : ℝ≥0∞) ≤
      ((s * K + d₀ * L_tape + 2 + A_step : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by omega : len rs + 2 + A_step ≤ s * K + d₀ * L_tape + 2 + A_step)
  have h2 : ENNReal.ofReal (2 * C) + 2 ≤ ((Nat.ceil (2 * C) + 2 : ℕ) : ℝ≥0∞) := by
    have hc1 : ENNReal.ofReal (2 * C) ≤ ((Nat.ceil (2 * C) : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
    push_cast
    gcongr
  have h3 : ENNReal.ofReal ((2 : ℝ) ^ c) = ((2 ^ c : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  rw [h3]
  calc ((len rs + 2 + A_step : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (2 * C) + 2) * ((2 ^ c : ℕ) : ℝ≥0∞)
      ≤ ((s * K + d₀ * L_tape + 2 + A_step : ℕ) : ℝ≥0∞) *
          ((Nat.ceil (2 * C) + 2 : ℕ) : ℝ≥0∞) * ((2 ^ c : ℕ) : ℝ≥0∞) := by gcongr
    _ = (((s * K + d₀ * L_tape + 2 + A_step : ℕ) *
          (Nat.ceil (2 * C) + 2) * 2 ^ c : ℕ) : ℝ≥0∞) := by push_cast; rfl

end exec

/-! ## 6. Theorem `main` with restoration -/

section FairResetMain

open FairIntegration Bounded Main

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)

/-- Every branch of `stdFairBoxes A b` reads the cleared work tracks of `stdOut A b`. -/
theorem stdFairBoxes_clean {b : Fin k → ℤ} {X : FairBox m} (hX : X ∈ stdFairBoxes A b) :
    FairBox.Clean X := by
  obtain ⟨idx, S, l, hl, hmem, rfl⟩ := mem_stdFairBoxes A hX
  intro j hj c hc
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
  simp only [workP, workList, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hj
  rcases hj with ((⟨t, rfl | rfl | rfl⟩ | ⟨r, rfl | rfl⟩) | rfl) <;>
    exact Fin.append_right _ _ _

/-- All branches read the same physical tape. -/
theorem stdFairBoxes_rest {b : Fin k → ℤ} {X : FairBox m} (hX : X ∈ stdFairBoxes A b)
    (E : List Bool) : Arithmetic.rest X.cs E = Arithmetic.rest (stdOut A b) E := by
  obtain ⟨_, _, _, _, _, rfl⟩ := mem_stdFairBoxes A hX
  rfl

/-- **Restoration across branches.** A rejecting branch of `stdFairBoxes A b` leaves
`stdOut A b`, which is the tape every branch, the same or another, starts from. -/
theorem stdFairBoxes_rewind_reject {b : Fin k → ℤ} {X : FairBox m} (hX : X ∈ stdFairBoxes A b)
    (κ : Normalize.Key X.affine) (v : ℕ → Bool) (h : (X.prog κ).bit X.cs v = false) :
    HEq ((FairBox.rewind X κ).out X.cs v) (stdOut A b) ∧
      ∀ Y ∈ stdFairBoxes A b, HEq ((FairBox.rewind X κ).out X.cs v) Y.cs := by
  rw [FairBox.rewind_out_of_reject X κ v (stdFairBoxes_clean A hX) h]
  have hx := (stdFairBoxes_cs A hX).2
  exact ⟨hx, fun Y hY => hx.trans (stdFairBoxes_cs A hY).2.symm⟩

/-- **Two rejections in a row, on any two branches.** The first branch with restoration rejects,
then the second, chosen independently, starts from the same tape and rejects too: one `Cost.Runs`
from `stdOut A b` back to `stdOut A b`, with the bits and steps of both. -/
theorem stdFairBoxes_two_rejects {b : Fin k → ℤ} {X Y : FairBox m} (hX : X ∈ stdFairBoxes A b)
    (hY : Y ∈ stdFairBoxes A b) (κ : Normalize.Key X.affine) (μ : Normalize.Key Y.affine)
    (v : ℕ → Bool) (hx : (X.prog κ).bit X.cs v = false)
    (hy : (Y.prog μ).bit Y.cs (shiftBits ((X.prog κ).used X.cs v) v) = false)
    (E : List Bool) (bit : Bool) :
    Cost.Runs (.seq (FairBox.rewind X κ).prog (FairBox.rewind Y μ).prog)
      ⟨Arithmetic.rest (stdOut A b) E, [], bit⟩ v ⟨Arithmetic.rest (stdOut A b) E, [], false⟩
      ((X.prog κ).used X.cs v + (Y.prog μ).used Y.cs (shiftBits ((X.prog κ).used X.cs v) v))
      ((FairBox.rewind X κ).time X.cs v +
        (FairBox.rewind Y μ).time Y.cs (shiftBits ((X.prog κ).used X.cs v) v)) := by
  have r₁ := FairBox.rewind_runs_reject X κ v (stdFairBoxes_clean A hX) hx E bit
  have r₂ := FairBox.rewind_runs_reject Y μ _ (stdFairBoxes_clean A hY) hy E false
  rw [stdFairBoxes_rest A hX] at r₁
  rw [stdFairBoxes_rest A hY] at r₂
  exact Cost.Runs.seq r₁ r₂

/-- Per-input-bit constant of the restoration on the branches of `stdFairBoxes A b`. -/
noncomputable def restoreBranchConst : ℕ :=
  restoreConst (w := WW A) (fairExtConst A) * stdTapeConst A + 4

theorem stdFairBoxes_restore_le (b : Fin k → ℤ) {X : FairBox m} (hX : X ∈ stdFairBoxes A b) :
    restoreConst (w := X.w) (extCells X.F) * X.cs.length + 4 ≤
      restoreBranchConst A * inputLen b := by
  have h2 := stdFairBoxes_cs_length_le A b hX
  have h3 := stdFairBoxes_extCells_le A hX
  have hL := one_le_inputLen b
  have hw := (stdFairBoxes_cs A hX).1
  have hr : restoreConst (w := X.w) (extCells X.F) ≤ restoreConst (w := WW A) (fairExtConst A) := by
    unfold restoreConst; rw [hw]; nlinarith
  calc restoreConst (w := X.w) (extCells X.F) * X.cs.length + 4
      ≤ restoreConst (w := WW A) (fairExtConst A) * (stdTapeConst A * inputLen b) +
          4 * inputLen b :=
        by have := Nat.mul_le_mul hr h2; omega
    _ = restoreBranchConst A * inputLen b := by unfold restoreBranchConst; ring

/-- **The fair-bit algorithm with restoration for a fixed integer matrix `A`.** As
`FairIntegration.fairMainExec`, with the trial `resetT` that restores the prepared tape after
every rejecting branch. -/
noncomputable def resetMainExec (b : Fin k → ℤ) : Execution (Fin m → ℕ) :=
  if Cone.fiberTrivial A then
    resetMergedExec id false (stdTime A b) (stdFairBoxes A b)
  else
    coneExec A b

variable {A}

theorem resetMainExec_of_trivial (hc : Cone.fiberTrivial A = true) (b : Fin k → ℤ) :
    resetMainExec A b = resetMergedExec id false (stdTime A b) (stdFairBoxes A b) := by
  simp [resetMainExec, hc]

/-- Same decision, decision cost, output and bits read as `fairMainExec`. -/
theorem resetMainExec_eq (b : Fin k → ℤ) :
    (resetMainExec A b).decision = (fairMainExec A b).decision ∧
      (resetMainExec A b).decideCost = (fairMainExec A b).decideCost ∧
      (resetMainExec A b).sample = (fairMainExec A b).sample ∧
      (resetMainExec A b).bitsRead = (fairMainExec A b).bitsRead := by
  cases hc : Cone.fiberTrivial A
  · simp [resetMainExec, fairMainExec, hc]
  · rw [resetMainExec_of_trivial hc, fairMainExec_of_trivial hc]
    exact resetMergedExec_eq id false _ _

theorem resetMainExec_classify (b : Fin k → ℤ) :
    ClassifiesAs (fiber A b) (resetMainExec A b).decision := by
  rw [(resetMainExec_eq b).1]; exact fairMainExec_classify b

/-- The deterministic phase: the same fixed bit program runs as `fairMainExec` and `mainExec`. -/
theorem resetMainExec_runs (b : Fin k → ℤ) (ω : Cost.Stream) :
    (Cone.fiberTrivial A = true →
      Cost.Runs (stdProg A) (prepInput A b) ω
        ⟨Arithmetic.rest (stdOut A b) [], [],
          decide ((resetMainExec A b).decision ≠ .empty)⟩
        0 (resetMainExec A b).decideCost) ∧
    (Cone.fiberTrivial A = false →
      Cost.Runs (auxProg A) (mainInput A b) ω
        ⟨Arithmetic.rest ((auxStage A).out (inputTape A b)) [], [],
          decide ((resetMainExec A b).decision = .infinite)⟩
        0 (resetMainExec A b).decideCost) := by
  rw [(resetMainExec_eq b).1, (resetMainExec_eq b).2.1]
  exact fairMainExec_runs b ω

theorem resetMainExec_random_of_ne_finite {b : Fin k → ℤ}
    (h : (resetMainExec A b).decision ≠ .finite) (ω : ℕ → Bool) :
    (resetMainExec A b).sample ω = none ∧ (resetMainExec A b).sampleCost ω = 0 ∧
      (resetMainExec A b).bitsRead ω = 0 := by
  cases hc : Cone.fiberTrivial A
  · simp only [resetMainExec, hc]
    exact ⟨rfl, rfl, rfl⟩
  · rw [resetMainExec_of_trivial hc] at h ⊢
    exact resetMergedExec_random_of_ne_finite _ _ _ _ h ω

variable (A) in
/-- **Theorem (fixed integer matrix, fair bits, restoration charged).** On the same execution
`resetMainExec A`: deterministic classification in `O_A(L)` by one fixed bit program; on every
finite nonempty fiber an exactly uniform output, almost sure stopping, expected bit time
`O_A(L)` counting the restoration of the prepared tape after every rejecting branch, and
`log₂ |F_A(b)| + O_A(1)` expected fair bits. -/
theorem resetMain_spec :
    FiberStatement A (resetMainExec A) ∧ FairBitSpec (fiber A) (resetMainExec A) := by
  have hdec : ∃ C : ℕ, ∀ b, (resetMainExec A b).decideCost ≤ C * inputLen b := by
    obtain ⟨C, hC⟩ := mainExec_decideCost_le (A := A)
    exact ⟨C, fun b => by
      rw [(resetMainExec_eq b).2.1, fairMainExec_decideCost_eq]; exact hC b⟩
  cases hc : Cone.fiberTrivial A
  · refine ⟨⟨resetMainExec_classify, hdec,
      fun b hf hne => absurd hf ((Cone.fiber_infinite_iff hne).2 hc),
      fun b hf hne => absurd hf ((Cone.fiber_infinite_iff hne).2 hc),
      ⟨0, fun b hf hne => absurd hf ((Cone.fiber_infinite_iff hne).2 hc)⟩⟩,
      ⟨0, fun b hf hne => absurd hf ((Cone.fiber_infinite_iff hne).2 hc)⟩⟩
  · set s := Partition.maxBoxCount A
    set K := Partition.uniformDen A ^ Branches.kernelDim A
    set d₀ := Branches.kernelDim A
    set M := partitionCoefBound A
    set C₀ := (Partition.minDensity A)⁻¹
    set C_row : ℝ := (d₀ + m) * (2 * d₀ + M)
    set B := fairBranchConst A + restoreBranchConst A
    obtain ⟨c, hc_pow⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ (d₀ + 1) * (s * K : ℕ) * C₀)
      (by norm_num : (1 : ℝ) < 2)
    have hkey : ∀ b, (fiber A b).Nonempty →
        UniformOutput fairBits (resetMainExec A b).sample (fiber A b) ∧
        fairBits {ω | (resetMainExec A b).sample ω = none} = 0 ∧
        ∫⁻ ω, (resetMainExec A b).bitsRead ω ∂fairBits ≤
          ENNReal.ofReal (Real.logb 2 (fiber A b).ncard +
            (c + 1 + ((s * K : ℕ) + 2 + 2 * d₀ * C_row) * 2 ^ c)) ∧
        ∫⁻ ω, (resetMainExec A b).sampleCost ω ∂fairBits ≤
          (((s * K + d₀ * stdTapeConst A + 2 + B) *
            (Nat.ceil (2 * C_row) + 2) * 2 ^ c * inputLen b : ℕ) : ℝ≥0∞) := by
      intro b hne
      rw [resetMainExec_of_trivial hc]
      have hb := Cone.isBounded_relax (b := b) hc
      have hrep : Box.Represents (((stdFairBoxes A b).map FairBox.affine).map AffineBox.toBox)
          (fiber A b) := by
        rw [stdFairBoxes_map_toBox]; exact Partition.partitionBoxes_represents hb
      have hsize : Box.SizeBound (((stdFairBoxes A b).map FairBox.affine).map AffineBox.toBox)
          C₀ (fiber A b) := by
        rw [stdFairBoxes_map_toBox]; exact Partition.partitionBoxes_sizeBound hb
      have hA : ∀ X ∈ stdFairBoxes A b, ∀ κ : Normalize.Key X.affine,
          X.K κ * (X.cs.length + extCells X.F) +
            (restoreConst (w := X.w) (extCells X.F) * X.cs.length + 4) ≤ B * inputLen b :=
        fun X hX κ => by
          have h1 := stdFairBoxes_branch_le A b hX κ
          have h2 := stdFairBoxes_restore_le A b hX
          rw [Nat.add_mul]; omega
      obtain ⟨r₁, r₂, r₃, r₄⟩ := resetMergedExec_refinement (f := id) (cost := stdTime A b)
        (Set.injOn_id _) hrep hne hsize (stdFairBoxes_length_le A b)
        (fun X hX => stdFairBoxes_den_le A hX) (fun X hX => stdFairBoxes_dim_le A hX)
        (fun X hX => stdFairBoxes_coefBound_le A hX) hc_pow.le
        (fun X hX => stdFairBoxes_cs_length_le A b hX) hA
      simp only [Set.image_id] at r₁ r₃
      refine ⟨r₁, r₂, r₃, r₄.trans ?_⟩
      have hL := one_le_inputLen b
      have hlin : s * K + d₀ * (stdTapeConst A * inputLen b) + 2 + B * inputLen b ≤
          (s * K + d₀ * stdTapeConst A + 2 + B) * inputLen b := by
        have h1 : s * K ≤ s * K * inputLen b := Nat.le_mul_of_pos_right _ hL
        have h2 : 2 ≤ 2 * inputLen b := Nat.le_mul_of_pos_right _ hL
        nlinarith
      have hmul : (s * K + d₀ * (stdTapeConst A * inputLen b) + 2 + B * inputLen b) *
          (Nat.ceil (2 * C_row) + 2) * 2 ^ c ≤
          (s * K + d₀ * stdTapeConst A + 2 + B) * (Nat.ceil (2 * C_row) + 2) * 2 ^ c *
            inputLen b := by
        calc (s * K + d₀ * (stdTapeConst A * inputLen b) + 2 + B * inputLen b) *
                (Nat.ceil (2 * C_row) + 2) * 2 ^ c
            ≤ ((s * K + d₀ * stdTapeConst A + 2 + B) * inputLen b) *
                (Nat.ceil (2 * C_row) + 2) * 2 ^ c :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlin)
          _ = (s * K + d₀ * stdTapeConst A + 2 + B) * (Nat.ceil (2 * C_row) + 2) * 2 ^ c *
                inputLen b := by ring
      exact Nat.cast_le.2 hmul
    refine ⟨⟨resetMainExec_classify, hdec, fun b _ hne => (hkey b hne).1,
      fun b _ hne => (hkey b hne).2.1,
      ⟨(s * K + d₀ * stdTapeConst A + 2 + B) * (Nat.ceil (2 * C_row) + 2) * 2 ^ c,
        fun b _ hne => (hkey b hne).2.2.2⟩⟩,
      ⟨c + 1 + ((s * K : ℕ) + 2 + 2 * d₀ * C_row) * 2 ^ c,
        fun b _ hne => (hkey b hne).2.2.1⟩⟩

variable (A) in
/-- Expected total time of `resetMainExec A`, classification and restorations included, is
`O_A(L)` for every `b`. -/
theorem totalTime_resetMainExec_linear :
    ∃ C : ℕ, ∀ b : Fin k → ℤ,
      ∫⁻ ω, totalTime (resetMainExec A b) ω ∂fairBits ≤ ((C * inputLen b : ℕ) : ℝ≥0∞) := by
  obtain ⟨hspec, -⟩ := resetMain_spec A
  obtain ⟨Cd, hCd⟩ := hspec.decide_linear
  obtain ⟨Cs, hCs⟩ := hspec.sample_linear
  refine ⟨Cd + Cs, fun b => ?_⟩
  by_cases hfin : (resetMainExec A b).decision = .finite
  · have hc := resetMainExec_classify (A := A) b
    rw [hfin] at hc
    refine (lintegral_totalTime_le _ (hCs b hc.1 hc.2)).trans ?_
    rw [Nat.add_mul, Nat.cast_add]
    exact add_le_add_left (by exact_mod_cast hCd b) _
  · have h0 : ∀ ω, totalTime (resetMainExec A b) ω = ((resetMainExec A b).decideCost : ℝ≥0∞) :=
      fun ω => by simp [totalTime, (resetMainExec_random_of_ne_finite hfin ω).2.1]
    simp_rw [h0]
    rw [lintegral_const, measure_univ, mul_one]
    exact_mod_cast (hCd b).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

end FairResetMain

/-! ## Boundary examples -/

section Examples

open FairIntegration

/-- No prepared box: `empty`, no random bits, no sampling cost. -/
example (ω : ℕ → Bool) :
    (resetMergedExec (id : (Fin 1 → ℕ) → Fin 1 → ℕ) false 0 []).decision = .empty ∧
      (resetMergedExec (id : (Fin 1 → ℕ) → Fin 1 → ℕ) false 0 []).bitsRead ω = 0 ∧
      (resetMergedExec (id : (Fin 1 → ℕ) → Fin 1 → ℕ) false 0 []).sampleCost ω = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- Trivial cone, finite nonempty fiber (`x₁ + x₂ = 2`): `finite`. -/
example : (resetMainExec !![(1 : ℤ), 1] ![2]).decision = .finite := by
  rw [(resetMainExec_eq ![2]).1, fairMainExec_decision_eq]
  have hc : Cone.fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
  exact (Main.mainExec_classify (A := !![(1 : ℤ), 1]) ![2]).unique (c' := .finite)
    ⟨Cone.fiber_finite hc, ⟨![1, 1], by rw [mem_fiber]; decide⟩⟩

/-- Trivial cone, empty fiber (`x₁ + x₂ = -1`): `empty`, no random bits and no sampling cost. -/
example (ω : ℕ → Bool) :
    (resetMainExec !![(1 : ℤ), 1] ![-1]).decision = .empty ∧
      (resetMainExec !![(1 : ℤ), 1] ![-1]).bitsRead ω = 0 ∧
      (resetMainExec !![(1 : ℤ), 1] ![-1]).sampleCost ω = 0 := by
  have hd : (resetMainExec !![(1 : ℤ), 1] ![-1]).decision = .empty :=
    (resetMainExec_classify (A := !![(1 : ℤ), 1]) ![-1]).unique (c' := .empty)
      (Set.eq_empty_of_forall_notMem fun x hx => by
        rw [mem_fiber] at hx
        have := congrFun hx 0
        simp [Matrix.mulVec, dotProduct] at this
        omega)
  have h := resetMainExec_random_of_ne_finite (by rw [hd]; decide) ω
  exact ⟨hd, h.2.2, h.2.1⟩

/-- Nontrivial cone, empty fiber (`2 x₁ - 2 x₂ = 1`): `empty`, no random bits. -/
example (ω : ℕ → Bool) :
    (resetMainExec !![(2 : ℤ), -2] ![1]).decision = .empty ∧
      (resetMainExec !![(2 : ℤ), -2] ![1]).bitsRead ω = 0 := by
  have hd : (resetMainExec !![(2 : ℤ), -2] ![1]).decision = .empty :=
    (resetMainExec_classify (A := !![(2 : ℤ), -2]) ![1]).unique (c' := .empty)
      Main.fiber_two_neg_two_one
  exact ⟨hd, (resetMainExec_random_of_ne_finite (by rw [hd]; decide) ω).2.2⟩

end Examples

end LinearFiber.FairReset
