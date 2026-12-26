module

public import LinearFiber.TrialRewind
public import LinearFiber.MaskStorage

/-!
# Actual slot widths and the largest sum of mask lengths

The padding of the fixed-header slot family reads `max_j boxLen_j - boxLen_a` bits, where `j` runs
over the slots of `TrialRewind.cleanSlots E h`. A pass with one group per mask component counts
`Σ_t max_j f j t - Σ_t f a t` instead, where `f j t` is the field length of component `t` of slot
`j`. The two agree when one slot dominates in every component.

* `compLen`, `slotField`: component lengths from the actual widths, `0` past the dimension and on
  inactive slots. `sum_slotField` gives `Σ_t slotField = boxLen = Ready.marks.length`, and
  `collect_maskW_slotPrep` identifies `slotField E h idx t` with the number of marks that
  `slotPrep E idx` writes on the mask track `maskW E t` of `cleanOut E h`.
* `Dominant`: a slot dominating every component. Sufficient conditions: at most one active slot
  (`exists_dominant_of_length_le_one`), `kernelDim E ≤ 1` (`exists_dominant_of_kernelDim_le_one`)
  and `kernelDim E ≤ 2` (`exists_dominant_of_kernelDim_le_two`, which uses that the leaves of a
  split root have smaller kernel dimension).
* Under domination, `sup_boxLen_eq_of_dominant`: the largest `boxLen` over the slots is the sum of
  the dominating row, and so is the sum of the componentwise maxima.
* `fieldSize_eq_slotField`, `padding_hdom_of_dominant`: the same lengths as
  `MaskStorage.fieldSize`, so a dominating slot discharges the hypothesis of
  `MaskStorage.padding_runs`. `padding_runs_of_kernelDim_le_two` is that run without hypothesis.
* `CrossExample`: a fixed `E` with `kernelDim E = 3` and right-hand sides `h a b` for which two
  active slots have component lengths `(a + 1, b)` and `(a, b + 1)`. No slot dominates, the
  largest `boxLen` is `a + b + 1` and the componentwise maxima add up to `a + b + 2`.
-/

@[expose] public section

namespace LinearFiber.SlotWidths

open LinearFiber.Cost LinearFiber.Arithmetic LinearFiber.TrialCost LinearFiber.TrialCost.Family
open LinearFiber.Cost.Unary LinearFiber.TrialRewind
open LinearFiber.Bounded (WW stdOut maskW slotDim slotDim_le slotSel slotShape slotData slotLayout
  slotPrep_spec shapePrep shapeList_length_lt encodes_agree fits_slot maskW_ne_scrW)

attribute [local instance] Bounded.neZero_add_right Code.nz

/-! ## 1. Component lengths from the actual widths -/

section comp
variable {α : Type*}

/-- Field length of component `t` of a box, `0` past its dimension. -/
def compLen (B : Box α) (t : ℕ) : ℕ :=
  if ht : t < B.dim then Padding.fieldLen (B.width ⟨t, ht⟩) else 0

theorem compLen_of_le {B : Box α} {t : ℕ} (ht : B.dim ≤ t) : compLen B t = 0 := by
  simp [compLen, Nat.not_lt.2 ht]

theorem compLen_of_lt {B : Box α} {t : ℕ} (ht : t < B.dim) :
    compLen B t = Padding.fieldLen (B.width ⟨t, ht⟩) := by
  simp [compLen, ht]

@[simp] theorem compLen_emptyBox (m t : ℕ) : compLen (emptyBox m) t = 0 :=
  compLen_of_le (by simp)

theorem sum_fin_dite_lt {d D : ℕ} (hd : d ≤ D) (f : Fin d → ℕ) :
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

/-- The component lengths of a box add up to `boxLen` once the components cover its dimension. -/
theorem sum_compLen {B : Box α} {D : ℕ} (hD : B.dim ≤ D) :
    ∑ t : Fin D, compLen B t = Padding.boxLen B := by
  unfold compLen Padding.boxLen
  exact sum_fin_dite_lt hD fun j => Padding.fieldLen (B.width j)

end comp

variable {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)

/-- Length of mask component `t` of slot `idx` on `cleanOut E h`, read off the actual width. -/
noncomputable def slotField (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (t : Fin (Branches.kernelDim E)) : ℕ :=
  compLen (cleanSlotReadyFull E h idx).box t

theorem cleanSlotReadyFull_box_cases (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    (slotSel E idx (stdOut E h) = none ∧ (cleanSlotReadyFull E h idx).box = emptyBox m) ∨
    ∃ S l hl, (S, l) ∈ Prepare.shapeList m ∧
      slotSel E idx (stdOut E h) = some ⟨(S, l), hl⟩ ∧
      (cleanSlotReadyFull E h idx).box = ((slotShape E S l hl).box (slotData E h idx S l hl)).toBox
    := by
  unfold cleanSlotReadyFull
  split
  · rename_i hTag; exact Or.inl ⟨hTag, rfl⟩
  · rename_i q hTag
    exact Or.inr ⟨q.1.1, q.1.2, q.2, mem_shapeList_of_slotSel E hTag, hTag, rfl⟩

theorem cleanSlotReadyFull_dim_le (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    (cleanSlotReadyFull E h idx).box.dim ≤ Branches.kernelDim E := by
  rcases cleanSlotReadyFull_box_cases E h idx with ⟨-, hb⟩ | ⟨S, l, hl, -, -, hb⟩
  · rw [hb]; simp
  · rw [hb]; exact slotDim_le E S hl

/-- **Sum of the components.** `Σ_t slotField = boxLen = Ready.marks.length`. -/
theorem sum_slotField (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    ∑ t, slotField E h idx t = Padding.boxLen (cleanSlotReadyFull E h idx).box ∧
      ∑ t, slotField E h idx t = (cleanSlotReadyFull E h idx).marks.length := by
  have h1 := sum_compLen (D := Branches.kernelDim E) (cleanSlotReadyFull_dim_le E h idx)
  exact ⟨h1, h1.trans (Ready.marks_length _).symm⟩

/-- Inactive slots have all components `0`. -/
theorem slotField_of_slotSel_none {h : Fin k → ℤ} {idx : Fin (Partition.maxBoxCount E)}
    (hTag : slotSel E idx (stdOut E h) = none) (t : Fin (Branches.kernelDim E)) :
    slotField E h idx t = 0 := by
  rcases cleanSlotReadyFull_box_cases E h idx with ⟨-, hb⟩ | ⟨S, l, hl, -, hT, -⟩
  · simp [slotField, hb]
  · rw [hTag] at hT; cases hT

private theorem not_prepWrites_maskW_of_ge (idx : Fin (Partition.maxBoxCount E)) {d : ℕ}
    (hd : d ≤ Branches.kernelDim E) {t : Fin (Branches.kernelDim E)} (ht : d ≤ t.val)
    (j : Fin d) : ¬ TrialCost.PrepWrites (slotLayout E idx d hd) j (maskW E t) := by
  rintro (h | h | h) <;>
    (have hv := congrArg Fin.val h
     simp only [slotLayout, Bounded.slotIdx, maskW, Fin.val_natAdd] at hv
     have := j.isLt; have := t.isLt; omega)

/-- **Component `t` on the tape.** After `slotPrep E idx` on `cleanOut E h`, the mask track
`maskW E t` carries exactly `slotField E h idx t` marks. -/
theorem collect_maskW_slotPrep (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (t : Fin (Branches.kernelDim E)) :
    (collect (track (maskW E t) ((Bounded.slotPrep E idx).out (cleanOut E h)))).length =
      slotField E h idx t := by
  have hsp := slotPrep_spec E idx (marked_cleanOut E h)
    (by rw [length_cleanOut]; exact shapeList_length_lt E h)
  rw [slotSel_cleanOut] at hsp
  rcases cleanSlotReadyFull_box_cases E h idx with ⟨hTag, hb⟩ | ⟨S, l, hl, hmem, hTag, hb⟩
  · rw [hTag] at hsp
    rw [slotField, hb, compLen_emptyBox, hsp.2 (maskW E t) (maskW_ne_scrW E t),
      track_maskW_cleanOut, collect_replicate_false, List.length_nil]
  · rw [hTag] at hsp
    obtain ⟨cs₃, hag₃, hout⟩ := hsp
    have hag_std : Bounded.Agree E cs₃ (stdOut E h) := hag₃.trans (agree_cleanOut_stdOut E h)
    have hE := encodes_agree E h idx (S := S) (l := l) hl hag_std
    have hF : Fits (slotShape E S l hl) (slotData E h idx S l hl) cs₃.length :=
      hag_std.1 ▸ fits_slot E h idx hmem hl
    obtain ⟨_, hpres, hmask⟩ := prepL_spec _ (slotData E h idx S l hl).width _
      (List.nodup_finRange _) hE.marked (fun j _ => hE.width j)
      (slotData E h idx S l hl).width_pos hF.1
    rw [hout, slotField, hb]
    by_cases ht : t.val < slotDim E S l
    · have hm := (hmask ⟨t.val, ht⟩ (List.mem_finRange _)).2
      have htr : maskW E t =
          (slotLayout E idx (slotDim E S l) (slotDim_le E S hl)).idx (.mask ⟨t.val, ht⟩) := rfl
      rw [htr, shapePrep, hm, Ready.collect_mask, compLen_of_lt (by exact ht)]
      rfl
    · have htr := hpres (maskW E t) fun j _ =>
        not_prepWrites_maskW_of_ge E idx (slotDim_le E S hl) (Nat.not_lt.1 ht) j
      rw [shapePrep, htr, hag₃.2 (maskW E t) (maskW_ne_scrW E t), track_maskW_cleanOut,
        collect_replicate_false, List.length_nil, compLen_of_le (by exact Nat.not_lt.1 ht)]

/-! ## 2. A dominating slot -/

section dominant
variable {ι τ : Type*}

/-- Slot `j₀` dominates every slot in every component. -/
def Dominant (f : ι → τ → ℕ) (j₀ : ι) : Prop := ∀ j t, f j t ≤ f j₀ t

/-- If all rows vanish outside one common component `t₀`, a maximizer of `t₀` dominates. -/
theorem exists_dominant_of_single_comp [Fintype ι] [Nonempty ι] (f : ι → τ → ℕ) (t₀ : τ)
    (h : ∀ j t, t ≠ t₀ → f j t = 0) : ∃ j₀, Dominant f j₀ := by
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j => f j t₀) Finset.univ_nonempty
  refine ⟨j₀, fun j t => ?_⟩
  by_cases ht : t = t₀
  · subst ht; exact hj₀ j (Finset.mem_univ _)
  · rw [h j t ht]; exact Nat.zero_le _

/-- With at most one component, some slot dominates. -/
theorem exists_dominant_of_subsingleton [Fintype ι] [Nonempty ι] [Subsingleton τ]
    (f : ι → τ → ℕ) : ∃ j₀, Dominant f j₀ := by
  cases isEmpty_or_nonempty τ with
  | inl _ => exact ⟨Classical.arbitrary ι, fun _ t => isEmptyElim t⟩
  | inr hne =>
    obtain ⟨t₀⟩ := hne
    exact exists_dominant_of_single_comp f t₀ fun _ t ht => absurd (Subsingleton.elim t t₀) ht

/-- If all rows but one vanish, that one dominates. -/
theorem dominant_of_support (f : ι → τ → ℕ) (j₁ : ι) (h : ∀ j, j ≠ j₁ → ∀ t, f j t = 0) :
    Dominant f j₁ := by
  intro j t
  by_cases hj : j = j₁
  · subst hj; exact le_rfl
  · rw [h j hj t]; exact Nat.zero_le _

/-- If at most one row is nonzero, some slot dominates. -/
theorem exists_dominant_of_atMostOne [Nonempty ι] (f : ι → τ → ℕ)
    (h : ∀ i j, (∃ t, f i t ≠ 0) → (∃ t, f j t ≠ 0) → i = j) : ∃ j₀, Dominant f j₀ := by
  by_cases hex : ∃ i, ∃ t, f i t ≠ 0
  · obtain ⟨i, hi⟩ := hex
    refine ⟨i, dominant_of_support f i fun j hj t => ?_⟩
    by_contra hne
    exact hj (h j i ⟨t, hne⟩ hi)
  · push Not at hex
    exact ⟨Classical.arbitrary ι, fun j t => by rw [hex j t]; exact Nat.zero_le _⟩

/-- Under domination the largest row sum and the sum of the componentwise maxima are both the
sum of the dominating row. -/
theorem sup_sum_eq_of_dominant [Fintype ι] [Fintype τ] {f : ι → τ → ℕ} {j₀ : ι}
    (h : Dominant f j₀) :
    Finset.univ.sup (fun j => ∑ t, f j t) = ∑ t, f j₀ t ∧
      ∑ t, Finset.univ.sup (fun j => f j t) = ∑ t, f j₀ t :=
  ⟨le_antisymm (Finset.sup_le fun j _ => Finset.sum_le_sum fun t _ => h j t)
      (Finset.le_sup (f := fun j => ∑ t, f j t) (Finset.mem_univ j₀)),
    Finset.sum_congr rfl fun t _ =>
      le_antisymm (Finset.sup_le fun j _ => h j t)
        (Finset.le_sup (f := fun j => f j t) (Finset.mem_univ j₀))⟩

end dominant

theorem maxBoxCount_pos : 0 < Partition.maxBoxCount E :=
  Nat.pow_pos (Partition.one_le_uniformThreshold E)

instance : Nonempty (Fin (Partition.maxBoxCount E)) := ⟨⟨0, maxBoxCount_pos E⟩⟩

theorem two_le_length_filterMap {β : Type*} {n : ℕ} (g : Fin n → Option β) {i j : Fin n}
    (hij : i ≠ j) (hi : (g i).isSome) (hj : (g j).isSome) :
    2 ≤ ((List.finRange n).filterMap g).length := by
  rw [List.length_filterMap_eq_countP, List.countP_eq_length_filter]
  have hsub : [i, j].Subperm ((List.finRange n).filter fun a => (g a).isSome) := by
    refine (List.nodup_cons.2 ⟨by simpa using hij, List.nodup_singleton _⟩).subperm fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [*]
  simpa using hsub.length_le

/-- Two distinct active slots give two retained boxes. -/
theorem two_le_length_of_active {h : Fin k → ℤ} {i j : Fin (Partition.maxBoxCount E)}
    (hij : i ≠ j) (hi : slotSel E i (stdOut E h) ≠ none) (hj : slotSel E j (stdOut E h) ≠ none) :
    2 ≤ (Partition.partitionBoxes E h).length := by
  rw [← Bounded.stdSlots_filterMap_boxes, List.filterMap_map]
  refine two_le_length_filterMap _ hij ?_ ?_
  · rw [Function.comp_apply, id, Option.isSome_map, Option.isSome_iff_ne_none]
    exact fun h0 => hi ((Bounded.slotReady_none_iff_slotSel_none E h i).1 h0)
  · rw [Function.comp_apply, id, Option.isSome_map, Option.isSome_iff_ne_none]
    exact fun h0 => hj ((Bounded.slotReady_none_iff_slotSel_none E h j).1 h0)

theorem slotSel_ne_none_of_slotField {h : Fin k → ℤ} {idx : Fin (Partition.maxBoxCount E)}
    {t : Fin (Branches.kernelDim E)} (ht : slotField E h idx t ≠ 0) :
    slotSel E idx (stdOut E h) ≠ none :=
  fun h0 => ht (slotField_of_slotSel_none E h0 t)

/-- **At most one active slot.** -/
theorem exists_dominant_of_length_le_one {h : Fin k → ℤ}
    (hlen : (Partition.partitionBoxes E h).length ≤ 1) : ∃ j₀, Dominant (slotField E h) j₀ := by
  refine exists_dominant_of_atMostOne _ fun i j ⟨t, hi⟩ ⟨t', hj⟩ => ?_
  by_contra hij
  have := two_le_length_of_active E hij (slotSel_ne_none_of_slotField E hi)
    (slotSel_ne_none_of_slotField E hj)
  omega

/-- **`kernelDim E ≤ 1`.** -/
theorem exists_dominant_of_kernelDim_le_one (hd : Branches.kernelDim E ≤ 1) (h : Fin k → ℤ) :
    ∃ j₀, Dominant (slotField E h) j₀ := by
  have : Subsingleton (Fin (Branches.kernelDim E)) :=
    ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  exact exists_dominant_of_subsingleton _

/-! ### Leaves of a split root have smaller kernel dimension -/

section tree
open Branches

/-- Either `n` is its own only leaf, or every leaf below `n` has smaller kernel dimension. -/
theorem leaves_eq_self_or_kernelDim_lt {h : Fin k → ℤ} {K : ℕ} (n : Node m) :
    (buildTree E h K n).leaves = [n] ∨
      ∀ n' ∈ (buildTree E h K n).leaves, kernelDim (n'.mat E) < kernelDim (n.mat E) := by
  rw [buildTree]
  split_ifs with hne
  · dsimp only
    set M := Vertices.maxCoord ℚ (n.mat E) (n.rhs h)
    set sel := Order.select ((n.mat E).map (Int.cast : ℤ → ℚ)) (Order.order M)
    cases hfind : sel.find? (fun j => decide (M j < (K : ℚ))) with
    | none => left; split <;> simp_all [BranchTree.leaves]
    | some j =>
      right
      intro n' hn'
      have hj : j ∈ sel := List.mem_of_find?_eq_some hfind
      simp only [BranchTree.leaves, List.mem_flatMap, List.mem_map, List.mem_range] at hn'
      obtain ⟨_, ⟨t, _, rfl⟩, hmem⟩ := hn'
      have hdec : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) := kernelDim_fix_lt hj t
      rcases leaves_eq_self_or_kernelDim_lt (n.fix j t) with hl | hl
      · rw [hl, List.mem_singleton] at hmem; subst hmem; exact hdec
      · exact (hl n' hmem).trans hdec
  · right; simp [BranchTree.leaves]
termination_by kernelDim (n.mat E)
decreasing_by exact kernelDim_fix_lt (List.mem_of_find?_eq_some hfind) t

/-- With two retained boxes, every retained box has dimension below `kernelDim E`. -/
theorem dim_lt_of_two_le_length {h : Fin k → ℤ}
    (hlen : 2 ≤ (Partition.partitionBoxes E h).length) {B : Box (Fin m → ℕ)}
    (hB : B ∈ Partition.partitionBoxes E h) : B.dim < kernelDim E := by
  rw [Partition.partitionBoxes_eq_map_leafBox] at hlen hB
  obtain ⟨n', hn', rfl⟩ := List.mem_map.1 hB
  rw [List.length_map] at hlen
  have hn'' : n' ∈ branchLeaves E h (Partition.uniformThreshold E) :=
    (List.mem_filter.1 hn').1
  rcases leaves_eq_self_or_kernelDim_lt E (h := h) (K := Partition.uniformThreshold E)
    (Node.root m) with hl | hl
  · have : (Partition.retainedLeaves E h).length ≤ 1 := by
      unfold Partition.retainedLeaves branchLeaves rootTree
      rw [hl]
      exact (List.length_filter_le _ _).trans (by simp)
    omega
  · rw [Partition.leafBox_dim_eq, ← kernelDim_root E]
    exact hl n' hn''

end tree

theorem cleanSlot_box_mem (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    (cleanSlotReadyFull E h idx).box ∈ Partition.partitionBoxes E h ∨
      (cleanSlotReadyFull E h idx).box = emptyBox m := by
  rw [cleanSlotReadyFull_box]
  exact Bounded.stdSlots_box_mem E
    (List.mem_map.2 ⟨_, List.mem_map.2 ⟨idx, List.mem_finRange _, rfl⟩, rfl⟩)

/-- **`kernelDim E ≤ 2`.** Either at most one slot is active, or all retained boxes are leaves
below a split root and have dimension at most `1`, so only component `0` is nonzero. -/
theorem exists_dominant_of_kernelDim_le_two (hd : Branches.kernelDim E ≤ 2) (h : Fin k → ℤ) :
    ∃ j₀, Dominant (slotField E h) j₀ := by
  by_cases hlen : (Partition.partitionBoxes E h).length ≤ 1
  · exact exists_dominant_of_length_le_one E hlen
  have hlen' : 2 ≤ (Partition.partitionBoxes E h).length := by omega
  rcases Nat.eq_zero_or_pos (Branches.kernelDim E) with h0 | hpos
  · exact exists_dominant_of_kernelDim_le_one E (by omega) h
  refine exists_dominant_of_single_comp _ ⟨0, hpos⟩ fun idx t ht => ?_
  have ht1 : 1 ≤ t.val := by
    rcases Nat.eq_zero_or_pos t.val with h0 | h0
    · exact absurd (Fin.ext h0) ht
    · exact h0
  apply compLen_of_le
  rcases cleanSlot_box_mem E h idx with hm | he
  · have := dim_lt_of_two_le_length E hlen' hm; omega
  · rw [he]; simp

/-- Every retained box sits in some slot. -/
theorem exists_slot_of_mem {h : Fin k → ℤ} {B : Box (Fin m → ℕ)}
    (hB : B ∈ Partition.partitionBoxes E h) : ∃ idx, (cleanSlotReadyFull E h idx).box = B := by
  rw [← Bounded.stdSlots_filterMap_boxes, List.filterMap_map] at hB
  obtain ⟨idx, -, hidx⟩ := List.mem_filterMap.1 hB
  simp only [Function.comp_apply, id, Option.map_eq_some_iff] at hidx
  obtain ⟨r, hr, rfl⟩ := hidx
  refine ⟨idx, ?_⟩
  rw [cleanSlotReadyFull_box]
  unfold Bounded.slotReadyFull
  split <;> simp_all

/-! ### The longest payload under domination -/

theorem foldr_max_eq_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) (hle : ∀ y ∈ l, y ≤ x) :
    l.foldr max 0 = x := by
  refine le_antisymm ?_ (Bounded.le_foldr_max_of_mem hx)
  clear hx
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (hle a List.mem_cons_self) (ih fun y hy => hle y (List.mem_cons_of_mem a hy))

/-- **Pointwise inequality for the group pass.** Under a dominating slot `j₀`, the reference
padding length `(longest (cleanSlots E h)).length` is `Σ_t slotField E h j₀ t`, the largest
`boxLen` over the slots, and the componentwise maxima add up to the same number. -/
theorem longest_cleanSlots_of_dominant {h : Fin k → ℤ} {j₀ : Fin (Partition.maxBoxCount E)}
    (hdom : Dominant (slotField E h) j₀) :
    (longest (cleanSlots E h)).length = ∑ t, slotField E h j₀ t ∧
      Finset.univ.sup (fun idx => Padding.boxLen (cleanSlotReadyFull E h idx).box) =
        ∑ t, slotField E h j₀ t ∧
      ∑ t, Finset.univ.sup (fun idx => slotField E h idx t) = ∑ t, slotField E h j₀ t := by
  have hs := sup_sum_eq_of_dominant hdom
  have hrow : ∀ idx, Padding.boxLen (cleanSlotReadyFull E h idx).box = ∑ t, slotField E h idx t :=
    fun idx => (sum_slotField E h idx).1.symm
  refine ⟨?_, by simp_rw [hrow]; exact hs.1, hs.2⟩
  rw [longest_length, Padding.payloadLen, cleanSlots]
  simp only [List.map_map]
  refine foldr_max_eq_of_mem ?_ ?_
  · exact List.mem_map.2 ⟨j₀, List.mem_finRange _, by simp only [Function.comp_apply, hrow]⟩
  · intro y hy
    obtain ⟨idx, -, rfl⟩ := List.mem_map.1 hy
    simp only [Function.comp_apply, hrow]
    exact Finset.sum_le_sum fun t _ => hdom idx t


/-! ## 4. Connection to the stored-mask padding run

`MaskStorage.fieldSize` reads the same widths as `slotField`. Hence every sufficient condition of
section 2 discharges the domination hypothesis of `MaskStorage.padding_runs`. -/

section storage
open MaskStorage MaskPadding

theorem fieldSize_eq_slotField (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (t : Fin (Branches.kernelDim E)) : fieldSize E idx h t = slotField E h idx t := by
  rcases cleanSlotReadyFull_box_cases E h idx with ⟨hTag, hb⟩ | ⟨S, l, hl, -, hTag, hb⟩
  · simp [fieldSize, hTag, slotField, hb]
  · rw [slotField, hb]
    simp only [fieldSize, hTag]
    rfl

/-- A dominating slot gives the hypothesis of `MaskStorage.padding_runs`. -/
theorem padding_hdom_of_dominant {h : Fin k → ℤ} {j₀ : Fin (Partition.maxBoxCount E)}
    (hdom : Dominant (slotField E h) j₀) :
    ∀ j u, fieldSize E (slotIndex E h j) h u ≤
      fieldSize E (slotIndex E h (Fin.cast (by simp [cleanSlots]) j₀)) h u := by
  intro j u
  rw [fieldSize_eq_slotField, fieldSize_eq_slotField]
  exact hdom _ u

/-- **Unconditional padding for `kernelDim E ≤ 2`.** The stored-mask group pass reads exactly
`Family.pad (Family.longest (cleanSlots E h)) a` and returns to the stored table, for every `h`,
every selection `a` and every initial register and stream. -/
theorem padding_runs_of_kernelDim_le_two (hd : Branches.kernelDim E ≤ 2) (h : Fin k → ℤ)
    (a : Option (Fin (cleanSlots E h).length)) (saved : List Bool) (b : Bool) (v : Cost.Stream) :
    let groups := GroupPadding.compGroups (fun j => position E (slotIndex E h j)) a
    let pad := Family.pad (Family.longest (cleanSlots E h)) (a.map fun j => (cleanSlots E h)[j])
    Runs (storeScan E groups (allEntries E)) ⟨rest (cleanOut E h) saved, [], b⟩ v
      ⟨rest (table E h) saved, [], zeros pad v⟩ pad.length
      ((store E (allEntries E)).time (cleanOut E h) +
        passTime (WW E) (table E h).length pad.length) := by
  obtain ⟨j₀, hdom⟩ := exists_dominant_of_kernelDim_le_two E hd h
  exact padding_runs E h a _ (padding_hdom_of_dominant E hdom) saved b v

end storage

/-! ## 3. A fixed matrix without a dominating slot

`crossMat` has `kernelDim = 3`. Its coordinate `x₂ ∈ {0, 1}` is short, so the root splits on it.
For `K + 1 ≤ p` and `p + 1 < q` (with `K = uniformThreshold crossMat`) both children are leaves,
both are retained, and their free coordinates are `(x₀, x₁)` with widths `(p + 1, q)` and
`(p, q + 1)`. All maxima, coordinate orders and greedy selections are computed below. -/

namespace CrossExample
open Branches Vertices _root_.LinearFiber.Order Matrix

/-- `x₀ + x₂ + x₄ = h₀`, `x₁ + x₃ + x₅ = h₁`, `x₂ + x₃ = h₂`. -/
def crossMat : Matrix (Fin 3) (Fin 6) ℤ := !![1, 0, 1, 0, 1, 0; 0, 1, 0, 1, 0, 1; 0, 0, 1, 1, 0, 0]
/-- The right-hand side `(p, q, 1)`. -/
def crossRhs (p q : ℕ) : Fin 3 → ℤ := ![p, q, 1]

/-- The polytope of `crossMat` as three equations and nonnegativity. -/
theorem mem_poly_cross {x : Fin 6 → ℚ} {p q : ℕ} : x ∈ poly ℚ crossMat (crossRhs p q) ↔
    (x 0 + x 2 + x 4 = p ∧ x 1 + x 3 + x 5 = q ∧ x 2 + x 3 = 1) ∧ ∀ j, 0 ≤ x j := by
  rw [mem_poly]
  refine and_congr_left fun _ => ?_
  simp only [funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp [cmat, cvec, mulVec, dotProduct, Fin.sum_univ_six, crossMat, crossRhs]

/-- The child fixing `x₂ = t`. -/
def child (t : ℕ) : Node 6 := (Node.root 6).fix 2 t

theorem mem_poly_root {x : Fin 6 → ℚ} {p q : ℕ} :
    x ∈ poly ℚ ((Node.root 6).mat crossMat) ((Node.root 6).rhs (crossRhs p q)) ↔
      x ∈ poly ℚ crossMat (crossRhs p q) := by
  simp [Node.mat, Node.rhs, Node.root, mem_poly_augMat]

theorem mem_poly_child {x : Fin 6 → ℚ} {p q t : ℕ} :
    x ∈ poly ℚ ((child t).mat crossMat) ((child t).rhs (crossRhs p q)) ↔
      x ∈ poly ℚ crossMat (crossRhs p q) ∧ x 2 = t := by
  simp [child, Node.fix, Node.mat, Node.rhs, Node.root, mem_poly_augMat]

/-- A maximum is identified by a point attaining a uniform upper bound. -/
theorem maxCoord_eq_of {k m : ℕ} {G : Matrix (Fin k) (Fin m) ℤ} {g : Fin k → ℤ} (U : Fin m → ℚ)
    (hU : ∀ y ∈ poly ℚ G g, ∀ j, y j ≤ U j) {i : Fin m} {x : Fin m → ℚ}
    (hx : x ∈ poly ℚ G g) (hxi : x i = U i) : maxCoord ℚ G g i = U i := by
  have hg := isGreatest_maxCoord ⟨x, hx⟩
    (fun j => ⟨U j, by rintro _ ⟨y, hy, rfl⟩; exact hU y hy j⟩) i
  exact hg.unique ⟨⟨x, hx, hxi⟩, by rintro _ ⟨y, hy, rfl⟩; exact hU y hy i⟩

/-- Root maxima `(p, q, 1, 1, p, q)`. -/
theorem maxCoord_root {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    maxCoord ℚ ((Node.root 6).mat crossMat) ((Node.root 6).rhs (crossRhs p q)) =
      ![(p : ℚ), q, 1, 1, p, q] := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
  have hU : ∀ y ∈ poly ℚ ((Node.root 6).mat crossMat) ((Node.root 6).rhs (crossRhs p q)), ∀ j,
      y j ≤ (![(p : ℚ), q, 1, 1, p, q] : Fin 6 → ℚ) j := by
    intro y hy j
    obtain ⟨⟨e0, e1, e2⟩, hn⟩ := mem_poly_cross.1 (mem_poly_root.1 hy)
    have := hn 0; have := hn 1; have := hn 2; have := hn 3; have := hn 4; have := hn 5
    fin_cases j <;> simp <;> linarith
  have mem : ∀ x : Fin 6 → ℚ, x 0 + x 2 + x 4 = p → x 1 + x 3 + x 5 = q → x 2 + x 3 = 1 →
      (∀ j, 0 ≤ x j) → x ∈ poly ℚ ((Node.root 6).mat crossMat) ((Node.root 6).rhs (crossRhs p q)) :=
    fun x a b c d => mem_poly_root.2 (mem_poly_cross.2 ⟨⟨a, b, c⟩, d⟩)
  have Pa := mem ![p, q - 1, 0, 1, 0, 0] (by simp) (by simp) (by simp)
    (by intro j; fin_cases j <;> simp; linarith)
  have Pb := mem ![0, q - 1, 0, 1, p, 0] (by simp) (by simp) (by simp)
    (by intro j; fin_cases j <;> simp; linarith)
  have Pc := mem ![p - 1, q, 1, 0, 0, 0] (by simp) (by simp) (by simp)
    (by intro j; fin_cases j <;> simp; linarith)
  have Pd := mem ![p - 1, 0, 1, 0, 0, q] (by simp) (by simp) (by simp)
    (by intro j; fin_cases j <;> simp; linarith)
  funext i
  fin_cases i
  · exact maxCoord_eq_of _ hU Pa (by simp)
  · exact maxCoord_eq_of _ hU Pc (by simp)
  · exact maxCoord_eq_of _ hU Pc (by simp)
  · exact maxCoord_eq_of _ hU Pa (by simp)
  · exact maxCoord_eq_of _ hU Pb (by simp)
  · exact maxCoord_eq_of _ hU Pd (by simp)

/-- Maxima of the child `x₂ = 0`: `(p, q - 1, 0, 1, p, q - 1)`. -/
theorem maxCoord_child0 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    maxCoord ℚ ((child 0).mat crossMat) ((child 0).rhs (crossRhs p q)) =
      ![(p : ℚ), q - 1, 0, 1, p, q - 1] := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
  have hU : ∀ y ∈ poly ℚ ((child 0).mat crossMat) ((child 0).rhs (crossRhs p q)), ∀ j,
      y j ≤ (![(p : ℚ), q - 1, 0, 1, p, q - 1] : Fin 6 → ℚ) j := by
    intro y hy j
    obtain ⟨hy, h2⟩ := mem_poly_child.1 hy
    obtain ⟨⟨e0, e1, e2⟩, hn⟩ := mem_poly_cross.1 hy
    have := hn 0; have := hn 1; have := hn 2; have := hn 3; have := hn 4; have := hn 5
    simp only [Nat.cast_zero] at h2
    fin_cases j <;> simp <;> linarith
  have mem : ∀ x : Fin 6 → ℚ, x 0 + x 2 + x 4 = p → x 1 + x 3 + x 5 = q → x 2 + x 3 = 1 →
      (∀ j, 0 ≤ x j) → x 2 = 0 →
        x ∈ poly ℚ ((child 0).mat crossMat) ((child 0).rhs (crossRhs p q)) :=
    fun x a b c d e => mem_poly_child.2 ⟨mem_poly_cross.2 ⟨⟨a, b, c⟩, d⟩, by simpa using e⟩
  have Pa := mem ![p, q - 1, 0, 1, 0, 0] (by simp) (by simp) (by simp)
    (by intro j; fin_cases j <;> simp; linarith) (by simp)
  have Pb := mem ![0, 0, 0, 1, p, q - 1] (by simp) (by simp) (by simp)
    (by intro j; fin_cases j <;> simp; linarith) (by simp)
  funext i
  fin_cases i
  · exact maxCoord_eq_of _ hU Pa (by simp)
  · exact maxCoord_eq_of _ hU Pa (by simp)
  · exact maxCoord_eq_of _ hU Pa (by simp)
  · exact maxCoord_eq_of _ hU Pa (by simp)
  · exact maxCoord_eq_of _ hU Pb (by simp)
  · exact maxCoord_eq_of _ hU Pb (by simp)

/-- Maxima of the child `x₂ = 1`: `(p - 1, q, 1, 0, p - 1, q)`. -/
theorem maxCoord_child1 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    maxCoord ℚ ((child 1).mat crossMat) ((child 1).rhs (crossRhs p q)) =
      ![(p : ℚ) - 1, q, 1, 0, p - 1, q] := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
  have hU : ∀ y ∈ poly ℚ ((child 1).mat crossMat) ((child 1).rhs (crossRhs p q)), ∀ j,
      y j ≤ (![(p : ℚ) - 1, q, 1, 0, p - 1, q] : Fin 6 → ℚ) j := by
    intro y hy j
    obtain ⟨hy, h2⟩ := mem_poly_child.1 hy
    obtain ⟨⟨e0, e1, e2⟩, hn⟩ := mem_poly_cross.1 hy
    have := hn 0; have := hn 1; have := hn 2; have := hn 3; have := hn 4; have := hn 5
    simp only [Nat.cast_one] at h2
    fin_cases j <;> simp <;> linarith
  have mem : ∀ x : Fin 6 → ℚ, x 0 + x 2 + x 4 = p → x 1 + x 3 + x 5 = q → x 2 + x 3 = 1 →
      (∀ j, 0 ≤ x j) → x 2 = 1 →
        x ∈ poly ℚ ((child 1).mat crossMat) ((child 1).rhs (crossRhs p q)) :=
    fun x a b c d e => mem_poly_child.2 ⟨mem_poly_cross.2 ⟨⟨a, b, c⟩, d⟩, by simpa using e⟩
  have Pa := mem ![p - 1, q, 1, 0, 0, 0] (by simp) (by simp) (by simp)
    (by intro j; fin_cases j <;> simp; linarith) (by simp)
  have Pb := mem ![0, 0, 1, 0, p - 1, q] (by simp) (by simp) (by simp)
    (by intro j; fin_cases j <;> simp; linarith) (by simp)
  funext i
  fin_cases i
  · exact maxCoord_eq_of _ hU Pa (by simp)
  · exact maxCoord_eq_of _ hU Pa (by simp)
  · exact maxCoord_eq_of _ hU Pa (by simp)
  · exact maxCoord_eq_of _ hU Pa (by simp)
  · exact maxCoord_eq_of _ hU Pb (by simp)
  · exact maxCoord_eq_of _ hU Pb (by simp)

theorem mem_kernel_root {w : Fin 6 → ℚ} :
    w ∈ kernel (((Node.root 6).mat crossMat).map (Int.cast : ℤ → ℚ)) ↔
      w 0 + w 2 + w 4 = 0 ∧ w 1 + w 3 + w 5 = 0 ∧ w 2 + w 3 = 0 := by
  rw [Node.mat, mem_kernel_augMat, mem_kernel]
  simp only [Node.root, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
  simp only [funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp [mulVec, dotProduct, Fin.sum_univ_six, crossMat]

theorem mem_kernel_child {t : ℕ} {w : Fin 6 → ℚ} :
    w ∈ kernel (((child t).mat crossMat).map (Int.cast : ℤ → ℚ)) ↔
      (w 0 + w 2 + w 4 = 0 ∧ w 1 + w 3 + w 5 = 0 ∧ w 2 + w 3 = 0) ∧ w 2 = 0 := by
  rw [Node.mat, mem_kernel_augMat, mem_kernel]
  simp only [child, Node.fix, Node.root, insert_empty_eq, Finset.mem_singleton, forall_eq]
  simp only [funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp [mulVec, dotProduct, Fin.sum_univ_six, crossMat]

section select
variable {r : ℕ} {G : Matrix (Fin r) (Fin 6) ℚ}

/-- Append `i` when some kernel vector vanishes on `acc` but not at `i`. -/
theorem step_append {acc : List (Fin 6)} {i : Fin 6} (v : kernel G)
    (h0 : ∀ j ∈ acc, (v : Fin 6 → ℚ) j = 0) (hi : (v : Fin 6 → ℚ) i ≠ 0) :
    step G acc i = acc ++ [i] := by
  refine step_of_notMem fun h => hi ?_
  have := apply_eq_zero_of_mem_span h (v := v) (by
    rintro _ ⟨j, hj, rfl⟩
    exact h0 j hj)
  simpa using this

/-- Skip `i` when its coordinate is a combination of the kept ones. -/
theorem step_skip {acc : List (Fin 6)} {i : Fin 6} (c : Fin 6 → ℚ)
    (hc : ∀ j, j ∉ acc → c j = 0)
    (h : ∀ v : kernel G, (v : Fin 6 → ℚ) i = ∑ j, c j * (v : Fin 6 → ℚ) j) :
    step G acc i = acc := by
  refine step_of_mem ?_
  have : coordFun G i = ∑ j, c j • coordFun G j := LinearMap.ext fun v => by
    simp [h v]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : j ∈ acc
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  · rw [hc j hj, zero_smul]; exact Submodule.zero_mem _

end select

/-- At the root the scan keeps `x₂`, `x₀`, `x₁`. -/
theorem select_root :
    select (((Node.root 6).mat crossMat).map (Int.cast : ℤ → ℚ)) [2, 3, 0, 4, 1, 5] =
      [2, 0, 1] := by
  set G := ((Node.root 6).mat crossMat).map (Int.cast : ℤ → ℚ)
  have va : (![0, 0, 1, -1, -1, 1] : Fin 6 → ℚ) ∈ kernel G := mem_kernel_root.2 (by norm_num)
  have vb : (![1, 0, 0, 0, -1, 0] : Fin 6 → ℚ) ∈ kernel G := mem_kernel_root.2 (by norm_num)
  have vc : (![0, 1, 0, 0, 0, -1] : Fin 6 → ℚ) ∈ kernel G := mem_kernel_root.2 (by norm_num)
  have e2 : step G [] 2 = [2] := step_append (G := G) ⟨_, va⟩ (by simp) (by simp)
  have e3 : step G [2] 3 = [2] :=
    step_skip (G := G) ![0, 0, -1, 0, 0, 0] (by intro j hj; fin_cases j <;> simp_all) fun v => by
      have := (mem_kernel_root.1 v.2); simp [Fin.sum_univ_six]; linarith
  have e0 : step G [2] 0 = [2, 0] := step_append (G := G) ⟨_, vb⟩ (by simp) (by simp)
  have e4 : step G [2, 0] 4 = [2, 0] :=
    step_skip (G := G) ![-1, 0, -1, 0, 0, 0] (by intro j hj; fin_cases j <;> simp_all) fun v => by
      have := (mem_kernel_root.1 v.2); simp [Fin.sum_univ_six]; linarith
  have e1 : step G [2, 0] 1 = [2, 0, 1] := step_append (G := G) ⟨_, vc⟩ (by simp) (by simp)
  have e5 : step G [2, 0, 1] 5 = [2, 0, 1] :=
    step_skip (G := G) ![0, -1, 1, 0, 0, 0] (by intro j hj; fin_cases j <;> simp_all) fun v => by
      have := (mem_kernel_root.1 v.2); simp [Fin.sum_univ_six]; linarith
  simp only [select, List.foldl_cons, List.foldl_nil, e2, e3, e0, e4, e1, e5]

/-- In both children the scan keeps `x₀`, `x₁`. -/
theorem select_child (t : ℕ) (l : List (Fin 6))
    (hl : l = [2, 3, 0, 4, 1, 5] ∨ l = [3, 2, 0, 4, 1, 5]) :
    select (((child t).mat crossMat).map (Int.cast : ℤ → ℚ)) l = [0, 1] := by
  set G := ((child t).mat crossMat).map (Int.cast : ℤ → ℚ)
  have vb : (![1, 0, 0, 0, -1, 0] : Fin 6 → ℚ) ∈ kernel G := mem_kernel_child.2 (by norm_num)
  have vc : (![0, 1, 0, 0, 0, -1] : Fin 6 → ℚ) ∈ kernel G := mem_kernel_child.2 (by norm_num)
  have e2 : step G [] 2 = [] :=
    step_skip (G := G) 0 (by intro j hj; fin_cases j <;> simp_all) fun v => by
      have := (mem_kernel_child.1 v.2); simp; linarith
  have e3 : step G [] 3 = [] :=
    step_skip (G := G) 0 (by intro j hj; fin_cases j <;> simp_all) fun v => by
      have := (mem_kernel_child.1 v.2); simp; linarith
  have e0 : step G [] 0 = [0] := step_append (G := G) ⟨_, vb⟩ (by simp) (by simp)
  have e4 : step G [0] 4 = [0] :=
    step_skip (G := G) ![-1, 0, 0, 0, 0, 0] (by intro j hj; fin_cases j <;> simp_all) fun v => by
      have := (mem_kernel_child.1 v.2); simp [Fin.sum_univ_six]; linarith
  have e1 : step G [0] 1 = [0, 1] := step_append (G := G) ⟨_, vc⟩ (by simp) (by simp)
  have e5 : step G [0, 1] 5 = [0, 1] :=
    step_skip (G := G) ![0, -1, 0, 0, 0, 0] (by intro j hj; fin_cases j <;> simp_all) fun v => by
      have := (mem_kernel_child.1 v.2); simp [Fin.sum_univ_six]; linarith
  rcases hl with rfl | rfl <;>
    simp only [select, List.foldl_cons, List.foldl_nil, e2, e3, e0, e4, e1, e5]

section tree
variable {k m : ℕ} {E' : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ} {K : ℕ} {n : Node m}

theorem buildTree_leaf (hne : (feasible ℚ (n.mat E') (n.rhs h)).Nonempty)
    (hf : (select ((n.mat E').map (Int.cast : ℤ → ℚ))
      (order (maxCoord ℚ (n.mat E') (n.rhs h)))).find?
        (fun j => decide (maxCoord ℚ (n.mat E') (n.rhs h) j < (K : ℚ))) = none) :
    buildTree E' h K n = .leaf n := by
  rw [buildTree]
  split_ifs
  · dsimp only
    split <;> simp_all

theorem buildTree_split (hne : (feasible ℚ (n.mat E') (n.rhs h)).Nonempty) {j : Fin m}
    (hf : (select ((n.mat E').map (Int.cast : ℤ → ℚ))
      (order (maxCoord ℚ (n.mat E') (n.rhs h)))).find?
        (fun j => decide (maxCoord ℚ (n.mat E') (n.rhs h) j < (K : ℚ))) = some j) :
    buildTree E' h K n = .split n j ((List.range (⌊maxCoord ℚ (n.mat E') (n.rhs h) j⌋₊ + 1)).map
      fun t => buildTree E' h K (n.fix j t)) := by
  rw [buildTree]
  split_ifs
  · dsimp only
    split <;> simp_all

end tree

theorem order_root (p q : ℚ) (h1 : 1 < p) (hpq : p < q) :
    order (![p, q, 1, 1, p, q] : Fin 6 → ℚ) = [2, 3, 0, 4, 1, 5] := by
  have a4 : ¬ q < p := not_lt.2 hpq.le
  have a5 : ¬ p < 1 := not_lt.2 h1.le
  have a6 : ¬ q < 1 := not_lt.2 (h1.trans hpq).le
  simp [order, List.finRange_succ, Prod.Lex.toLex_le_toLex, List.insertionSort_cons,
    List.insertionSort_nil, a4, a5, a6, h1, hpq, (h1.trans hpq).ne', hpq.ne', h1.ne', h1.ne,
    hpq.ne]

theorem order_child0 (p q : ℚ) (h1 : 1 < p) (hpq : p < q) :
    order (![p, q, 0, 1, p, q] : Fin 6 → ℚ) = [2, 3, 0, 4, 1, 5] := by
  have h0 : (0 : ℚ) < p := by linarith
  have a4 : ¬ q < p := not_lt.2 hpq.le
  have a5 : ¬ p < 1 := not_lt.2 h1.le
  have a6 : ¬ q < 1 := not_lt.2 (h1.trans hpq).le
  have a9 : ¬ p < 0 := not_lt.2 h0.le
  have a10 : ¬ q < 0 := not_lt.2 (h0.trans hpq).le
  simp [order, List.finRange_succ, Prod.Lex.toLex_le_toLex, List.insertionSort_cons,
    List.insertionSort_nil, a4, a5, a6, a9, a10, h1, hpq, (h1.trans hpq).ne', hpq.ne', h1.ne',
    h1.ne, hpq.ne, h0.ne', (h0.trans hpq).ne']

theorem order_child1 (p q : ℚ) (h1 : 1 < p) (hpq : p < q) :
    order (![p, q, 1, 0, p, q] : Fin 6 → ℚ) = [3, 2, 0, 4, 1, 5] := by
  have c1 : ¬ (1 : ℚ) < 0 := by norm_num
  have h0 : (0 : ℚ) < p := by linarith
  have a4 : ¬ q < p := not_lt.2 hpq.le
  have a5 : ¬ p < 1 := not_lt.2 h1.le
  have a6 : ¬ q < 1 := not_lt.2 (h1.trans hpq).le
  have a9 : ¬ p < 0 := not_lt.2 h0.le
  have a10 : ¬ q < 0 := not_lt.2 (h0.trans hpq).le
  simp [order, List.finRange_succ, Prod.Lex.toLex_le_toLex, List.insertionSort_cons,
    List.insertionSort_nil, a4, a5, a6, a9, a10, h1, hpq, h0, (h1.trans hpq).ne', hpq.ne', h1.ne',
    h1.ne, hpq.ne, h0.ne', (h0.trans hpq).ne', h0.ne, c1]

theorem feasible_root {p q : ℕ} (hq : 1 ≤ q) :
    (feasible ℚ ((Node.root 6).mat crossMat) ((Node.root 6).rhs (crossRhs p q))).Nonempty := by
  have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
  refine feasible_nonempty_iff.2 ⟨![p, q - 1, 0, 1, 0, 0], mem_poly_root.2 (mem_poly_cross.2
    ⟨⟨by simp, by simp, by simp⟩, fun j => by fin_cases j <;> simp; linarith⟩)⟩

theorem feasible_child {p q t : ℕ} (ht : t ≤ 1) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (feasible ℚ ((child t).mat crossMat) ((child t).rhs (crossRhs p q))).Nonempty := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
  interval_cases t
  · exact feasible_nonempty_iff.2 ⟨![p, q - 1, 0, 1, 0, 0], mem_poly_child.2 ⟨mem_poly_cross.2
      ⟨⟨by simp, by simp, by simp⟩, fun j => by fin_cases j <;> simp; linarith⟩, by simp⟩⟩
  · exact feasible_nonempty_iff.2 ⟨![p - 1, q, 1, 0, 0, 0], mem_poly_child.2 ⟨mem_poly_cross.2
      ⟨⟨by simp, by simp, by simp⟩, fun j => by fin_cases j <;> simp; linarith⟩, by simp⟩⟩

/-- **The tree.** For `1 < K`, `K + 1 ≤ p` and `p + 1 < q` the root splits on `x₂` and both children
are leaves. -/
theorem branchLeaves_eq {K p q : ℕ} (hK : 1 < K) (hp : K + 1 ≤ p) (hq : p + 1 < q) :
    branchLeaves crossMat (crossRhs p q) K = [child 0, child 1] := by
  have hK' : (1 : ℚ) < K := by exact_mod_cast hK
  have hp' : (K : ℚ) + 1 ≤ p := by exact_mod_cast hp
  have hq' : (p : ℚ) + 1 < q := by exact_mod_cast hq
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have hroot : buildTree crossMat (crossRhs p q) K (Node.root 6) =
      .split (Node.root 6) 2 ((List.range 2).map fun t =>
        buildTree crossMat (crossRhs p q) K ((Node.root 6).fix 2 t)) := by
    have hs := buildTree_split (K := K) (feasible_root hq1) (j := 2) (by
      rw [maxCoord_root hp1 hq1, order_root _ _ (by linarith) (by linarith), select_root]
      simp [hK'])
    rw [hs, maxCoord_root hp1 hq1]
    simp
  have hleaf : ∀ t ≤ 1, buildTree crossMat (crossRhs p q) K (child t) = .leaf (child t) := by
    intro t ht
    refine buildTree_leaf (feasible_child ht hp1 hq1) ?_
    interval_cases t
    · rw [maxCoord_child0 hp1 hq1]
      have e : (![(p : ℚ), q - 1, 0, 1, p, q - 1] : Fin 6 → ℚ) =
          ![(p : ℚ), (q - 1 : ℚ), 0, 1, p, (q - 1 : ℚ)] := rfl
      rw [order_child0 _ _ (by linarith) (by linarith), select_child _ _ (Or.inl rfl)]
      simp only [List.find?_cons, List.find?_nil]
      simp [not_lt.2 (show (K : ℚ) ≤ p by linarith), not_lt.2 (show (K : ℚ) ≤ q - 1 by linarith)]
    · rw [maxCoord_child1 hp1 hq1]
      rw [order_child1 _ _ (by linarith) (by linarith), select_child _ _ (Or.inr rfl)]
      simp [not_lt.2 (show (K : ℚ) ≤ p - 1 by linarith), not_lt.2 (show (K : ℚ) ≤ q by linarith)]
  unfold branchLeaves rootTree
  rw [hroot]
  have e0 := hleaf 0 (by norm_num)
  have e1 := hleaf 1 le_rfl
  simp only [child] at e0 e1
  simp [BranchTree.leaves, List.range_succ, e0, e1, child]

theorem mem_fiber_child {t : ℕ} {x : Fin 6 → ℕ} {p q : ℕ} :
    x ∈ (child t).fiber crossMat (crossRhs p q) ↔
      ((x 0 : ℤ) + x 2 + x 4 = p ∧ (x 1 : ℤ) + x 3 + x 5 = q ∧ (x 2 : ℤ) + x 3 = 1) ∧ x 2 = t := by
  simp only [Node.fiber, child, Node.fix, Node.mat, Node.rhs, Node.root, mem_fiber_augMat,
    insert_empty_eq, Finset.mem_singleton, forall_eq, Function.update_self]
  refine and_congr_left fun _ => ?_
  simp only [mem_fiber, funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp [mulVec, dotProduct, Fin.sum_univ_six, crossMat, crossRhs]

/-- Both children contain integer points, hence are retained. -/
theorem hasResidue_child {t p q : ℕ} (ht : t ≤ 1) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Partition.leafHasResidue crossMat (crossRhs p q) (child t) = true := by
  by_contra hres
  have hempty := Partition.leaf_fiber_eq_empty_of_not_hasResidue (Bool.eq_false_iff.2 hres)
  interval_cases t
  · have : (![p, q - 1, 0, 1, 0, 0] : Fin 6 → ℕ) ∈ (child 0).fiber crossMat (crossRhs p q) :=
      mem_fiber_child.2 ⟨⟨by simp, by simp; omega, by simp⟩, by simp⟩
    rw [hempty] at this; exact this
  · have : (![p - 1, q, 1, 0, 0, 0] : Fin 6 → ℕ) ∈ (child 1).fiber crossMat (crossRhs p q) :=
      mem_fiber_child.2 ⟨⟨by simp; omega, by simp, by simp⟩, by simp⟩
    rw [hempty] at this; exact this

/-! #### Widths of the two leaves -/

theorem compLen_leafBox {k m : ℕ} (E' : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) (n : Node m)
    (i : ℕ) : compLen (Partition.leafBox E' h n) i =
      if hi : i < (select (cmat ℚ (n.mat E')) (Partition.leafOrder E' h n)).length then
        Padding.fieldLen (⌊maxCoord ℚ (n.mat E') (n.rhs h)
          ((select (cmat ℚ (n.mat E')) (Partition.leafOrder E' h n))[i])⌋₊ + 1)
      else 0 := rfl

theorem leafBox_dim {k m : ℕ} (E' : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) (n : Node m) :
    (Partition.leafBox E' h n).dim =
      (select (cmat ℚ (n.mat E')) (Partition.leafOrder E' h n)).length := rfl

/-- Leaf `x₂ = 0`: widths `(p + 1, q)` on `(x₀, x₁)`. -/
theorem leafBox_child0 {p q : ℕ} (hp : 2 ≤ p) (hq : p + 1 < q) :
    let B := Partition.leafBox crossMat (crossRhs p q) (child 0)
    B.dim = 2 ∧ compLen B 0 = Padding.fieldLen (p + 1) ∧ compLen B 1 = Padding.fieldLen q := by
  intro B
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (p : ℚ) + 1 < q := by exact_mod_cast hq
  have hsel : select (cmat ℚ ((child 0).mat crossMat))
      (Partition.leafOrder crossMat (crossRhs p q) (child 0)) = [0, 1] := by
    unfold Partition.leafOrder
    rw [maxCoord_child0 (by omega) (by omega), order_child0 _ _ (by linarith) (by linarith)]
    exact select_child _ _ (Or.inl rfl)
  refine ⟨by rw [leafBox_dim, hsel]; rfl, ?_, ?_⟩
  · rw [compLen_leafBox, hsel, maxCoord_child0 (by omega) (by omega)]
    simp
  · rw [compLen_leafBox, hsel, maxCoord_child0 (by omega) (by omega)]
    have : ((q : ℚ) - 1) = ((q - 1 : ℕ) : ℚ) := by rw [Nat.cast_sub (by omega)]; simp
    simp [this, Nat.sub_add_cancel (show 1 ≤ q by omega)]

/-- Leaf `x₂ = 1`: widths `(p, q + 1)` on `(x₀, x₁)`. -/
theorem leafBox_child1 {p q : ℕ} (hp : 3 ≤ p) (hq : p + 1 < q) :
    let B := Partition.leafBox crossMat (crossRhs p q) (child 1)
    B.dim = 2 ∧ compLen B 0 = Padding.fieldLen p ∧ compLen B 1 = Padding.fieldLen (q + 1) := by
  intro B
  have hp' : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (p : ℚ) + 1 < q := by exact_mod_cast hq
  have hsel : select (cmat ℚ ((child 1).mat crossMat))
      (Partition.leafOrder crossMat (crossRhs p q) (child 1)) = [0, 1] := by
    unfold Partition.leafOrder
    rw [maxCoord_child1 (by omega) (by omega), order_child1 _ _ (by linarith) (by linarith)]
    exact select_child _ _ (Or.inr rfl)
  refine ⟨by rw [leafBox_dim, hsel]; rfl, ?_, ?_⟩
  · rw [compLen_leafBox, hsel, maxCoord_child1 (by omega) (by omega)]
    have : ((p : ℚ) - 1) = ((p - 1 : ℕ) : ℚ) := by rw [Nat.cast_sub (by omega)]; simp
    simp [this, Nat.sub_add_cancel (show 1 ≤ p by omega)]
  · rw [compLen_leafBox, hsel, maxCoord_child1 (by omega) (by omega)]
    simp

/-! #### The threshold and the retained boxes -/

/-- The branching threshold is at least `2` once there is a variable. -/
theorem two_le_uniformThreshold {k m : ℕ} (E' : Matrix (Fin k) (Fin m) ℤ) (hm : 1 ≤ m) :
    2 ≤ Partition.uniformThreshold E' := by
  have h := Partition.den_div_delta_le_uniformThreshold E'
  have hD : (1 : ℚ) ≤ Partition.uniformDen E' := by exact_mod_cast Partition.uniformDen_pos E'
  have hC : (1 : ℚ) ≤ Partition.uniformCoefBound E' := by
    exact_mod_cast Partition.one_le_uniformCoefBound E'
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  simp only [Partition.uniformDelta, Inner.delta, one_div, div_inv_eq_mul] at h
  have h1 : (1 : ℚ) ≤ m * Partition.uniformCoefBound E' := one_le_mul_of_one_le_of_one_le hm' hC
  have h2 : (2 : ℚ) ≤ 2 * m * Partition.uniformCoefBound E' := by rw [mul_assoc]; linarith
  have h3 : 2 * m * (Partition.uniformCoefBound E' : ℚ) ≤
      Partition.uniformDen E' * (2 * m * Partition.uniformCoefBound E') :=
    le_mul_of_one_le_left (by linarith) hD
  have : (2 : ℚ) ≤ Partition.uniformThreshold E' := by linarith
  exact_mod_cast this

/-- `crossMat` has a three-dimensional kernel. -/
theorem kernelDim_crossMat : kernelDim crossMat = 3 := by
  rw [← kernelDim_root crossMat]
  have hl := length_select (K := ℚ) (G := cmat ℚ ((Node.root 6).mat crossMat))
    (mem_order (maxCoord ℚ ((Node.root 6).mat crossMat) ((Node.root 6).rhs (crossRhs 2 4))))
  rw [maxCoord_root (by norm_num) (by norm_num)] at hl
  have ho := order_root 2 4 (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at hl
  rw [ho] at hl
  change (select (((Node.root 6).mat crossMat).map (Int.cast : ℤ → ℚ)) _).length = _ at hl
  rw [select_root] at hl
  exact hl.symm

/-- **The retained boxes.** For `K = uniformThreshold crossMat`, `K + 1 ≤ p` and `p + 1 < q`. -/
theorem partitionBoxes_cross {p q : ℕ} (hp : Partition.uniformThreshold crossMat + 1 ≤ p)
    (hq : p + 1 < q) :
    Partition.partitionBoxes crossMat (crossRhs p q) =
      [Partition.leafBox crossMat (crossRhs p q) (child 0),
        Partition.leafBox crossMat (crossRhs p q) (child 1)] := by
  have hK := two_le_uniformThreshold crossMat (by norm_num)
  rw [Partition.partitionBoxes_eq_map_leafBox, Partition.retainedLeaves,
    branchLeaves_eq (by omega) hp hq]
  simp [hasResidue_child (t := 0) (p := p) (q := q) (by norm_num) (by omega) (by omega),
    hasResidue_child (t := 1) (p := p) (q := q) le_rfl (by omega) (by omega)]

/-! #### Slots -/

theorem fieldLen_two_pow (a : ℕ) : Padding.fieldLen (2 ^ a) = a := by
  unfold Padding.fieldLen
  have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
  refine le_antisymm (Nat.size_le.2 (by omega)) ?_
  cases a with
  | zero => exact Nat.zero_le _
  | succ a => exact Nat.succ_le_of_lt (Nat.lt_size.2 (by rw [pow_succ]; omega))

theorem fieldLen_two_pow_add_one (a : ℕ) : Padding.fieldLen (2 ^ a + 1) = a + 1 := by
  simp [Padding.fieldLen, Nat.size_pow]

theorem boxLen_of_dim_two {B : Box (Fin 6 → ℕ)} (hB : B.dim = 2) :
    Padding.boxLen B = compLen B 0 + compLen B 1 := by
  rw [← sum_compLen (D := 2) hB.le, Fin.sum_univ_two]
  rfl

/-- **No dominating slot.** For `K = uniformThreshold crossMat`, `K < 2 ^ a` and `a < b`, the
right-hand side `(2 ^ a, 2 ^ b, 1)` has two active slots with component lengths `(a + 1, b)` and
`(a, b + 1)`. No slot dominates both. The reference padding reads up to `a + b + 1` bits
(`(longest (cleanSlots …)).length`), while the componentwise maxima add up to at least
`a + b + 2`. -/
theorem cross_no_dominant {a b : ℕ} (ha : Partition.uniformThreshold crossMat < 2 ^ a)
    (hab : a < b) :
    (¬ ∃ j₀, Dominant (slotField crossMat (crossRhs (2 ^ a) (2 ^ b))) j₀) ∧
      (Family.longest (cleanSlots crossMat (crossRhs (2 ^ a) (2 ^ b)))).length = a + b + 1 ∧
      a + b + 2 ≤ ∑ t, Finset.univ.sup
        (fun idx => slotField crossMat (crossRhs (2 ^ a) (2 ^ b)) idx t) := by
  have hK := two_le_uniformThreshold crossMat (by norm_num)
  have hp : Partition.uniformThreshold crossMat + 1 ≤ 2 ^ a := ha
  have hq : 2 ^ a + 1 < 2 ^ b := by
    have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
    rw [pow_succ] at this
    omega
  have hboxes := partitionBoxes_cross hp hq
  obtain ⟨d0, c00, c01⟩ := leafBox_child0 (by omega) hq
  obtain ⟨d1, c10, c11⟩ := leafBox_child1 (by omega) hq
  rw [fieldLen_two_pow_add_one] at c00 c11
  rw [fieldLen_two_pow] at c01 c10
  set h := crossRhs (2 ^ a) (2 ^ b) with hh
  set B0 := Partition.leafBox crossMat h (child 0) with hB0
  set B1 := Partition.leafBox crossMat h (child 1) with hB1
  have hkd : Branches.kernelDim crossMat = 3 := kernelDim_crossMat
  let t0 : Fin (Branches.kernelDim crossMat) := ⟨0, by omega⟩
  let t1 : Fin (Branches.kernelDim crossMat) := ⟨1, by omega⟩
  obtain ⟨i0, hi0⟩ := exists_slot_of_mem crossMat (h := h) (B := B0) (by rw [hboxes]; simp)
  obtain ⟨i1, hi1⟩ := exists_slot_of_mem crossMat (h := h) (B := B1) (by rw [hboxes]; simp)
  have cases : ∀ idx, (cleanSlotReadyFull crossMat h idx).box = B0 ∨
      (cleanSlotReadyFull crossMat h idx).box = B1 ∨
      (cleanSlotReadyFull crossMat h idx).box = emptyBox 6 := by
    intro idx
    rcases cleanSlot_box_mem crossMat h idx with hm | he
    · rw [hboxes] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm
      · exact Or.inl hm
      · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr he)
  have bl0 : Padding.boxLen B0 = a + b + 1 := by rw [boxLen_of_dim_two d0, c00, c01]; omega
  have bl1 : Padding.boxLen B1 = a + b + 1 := by rw [boxLen_of_dim_two d1, c10, c11]; omega
  have v00 : slotField crossMat h i0 t0 = a + 1 := by simp only [slotField, hi0]; exact c00
  have v11 : slotField crossMat h i1 t1 = b + 1 := by simp only [slotField, hi1]; exact c11
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨j₀, hdom⟩
    have h0 := hdom i0 t0
    have h1 := hdom i1 t1
    rw [v00] at h0
    rw [v11] at h1
    simp only [slotField] at h0 h1
    rcases cases j₀ with hj | hj | hj <;> rw [hj] at h0 h1
    · have : compLen B0 1 = b := c01
      simp only [t1] at h1; omega
    · have : compLen B1 0 = a := c10
      simp only [t0] at h0; omega
    · simp at h0
  · rw [longest_length, Padding.payloadLen, cleanSlots]
    simp only [List.map_map]
    refine foldr_max_eq_of_mem (List.mem_map.2 ⟨i0, List.mem_finRange _, ?_⟩) ?_
    · simp [hi0, bl0]
    · intro y hy
      obtain ⟨idx, -, rfl⟩ := List.mem_map.1 hy
      rcases cases idx with hj | hj | hj <;> simp [hj, bl0, bl1]
  · have hne : t0 ≠ t1 := by simp [t0, t1, Fin.ext_iff]
    have hsub := Finset.sum_le_sum_of_subset (f := fun t => Finset.univ.sup
      (fun idx => slotField crossMat h idx t)) (Finset.subset_univ {t0, t1})
    rw [Finset.sum_pair hne] at hsub
    have l0 : a + 1 ≤ Finset.univ.sup (fun idx => slotField crossMat h idx t0) :=
      v00 ▸ Finset.le_sup (f := fun idx => slotField crossMat h idx t0) (Finset.mem_univ i0)
    have l1 : b + 1 ≤ Finset.univ.sup (fun idx => slotField crossMat h idx t1) :=
      v11 ▸ Finset.le_sup (f := fun idx => slotField crossMat h idx t1) (Finset.mem_univ i1)
    omega

/-- **A real input without a dominating slot.** -/
theorem exists_no_dominant :
    ∃ h : Fin 3 → ℤ, ¬ ∃ j₀, Dominant (slotField crossMat h) j₀ :=
  ⟨_, (cross_no_dominant (a := Partition.uniformThreshold crossMat)
    (b := Partition.uniformThreshold crossMat + 1) Nat.lt_two_pow_self (by omega)).1⟩

end CrossExample

end LinearFiber.SlotWidths
