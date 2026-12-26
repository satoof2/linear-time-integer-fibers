module

public import LinearFiber.Branches
public import LinearFiber.Density

/-!
# Box partition of a bounded integer fiber

Combines the branching tree (`Branches`) and the leaf density estimate (`Density`) to prove the
structural part of Proposition `box` (Box representation): for a fixed matrix `E` and any
right-hand side `h` with bounded real relaxation `relax E h`, the retained leaf boxes form a
finite list of `AffineBox`es whose valid tuples partition `fiber E h` with a fixed positive
density lower bound `η_E` and fixed list-length bound `s_E` depending only on `E`.

Main results:

* Uniform constants depending only on `E`: `uniformCoefBound E`, `uniformDen E`,
  `uniformDelta E`, `uniformThreshold E`, `maxBoxCount E` (`s_E = K ^ (dim ker E)`),
  `minDensity E` (`η_E = (δ / (2 D)) ^ (dim ker E) > 0`).
* Retained boxes: `retainedLeaves E h`, `partitionAffineBoxes E h`, `partitionBoxes E h`.
* Disjoint-union equivalence: `representsEquiv` (general `Box.Represents bs S` gives an explicit
  equivalence `(Σ i : Fin bs.length, {y // bs[i].IsValid y}) ≃ {x // x ∈ S}`), specialized to
  `partitionEquiv`.
* Partition properties (for bounded `relax E h`):
  `partitionBoxes_represents`, `partitionBoxes_retained`, `partitionBoxes_densityBound`,
  `partitionBoxes_sizeBound`, `partitionBoxes_eq_nil_iff`, `partitionBoxes_length_le`,
  `partitionBoxes_maxDim_le`, and the packaged theorem `box_representation`.
-/

@[expose] public section

open Matrix Module Submodule

namespace LinearFiber

namespace Partition

open _root_.LinearFiber.Branches _root_.LinearFiber.Density _root_.LinearFiber.Order
  _root_.LinearFiber.Vertices _root_.LinearFiber.Inner _root_.LinearFiber.Residue

variable {k m : ℕ}

/-! ## Kernel dimension bounds -/

section DimBounds

/-- Adding coordinate-fixing rows cannot increase the kernel dimension. -/
theorem kernelDim_augMat_le (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m)) :
    kernelDim (augMat E S) ≤ kernelDim E := by
  unfold kernelDim
  refine Submodule.finrank_mono ?_
  intro w hw
  exact (mem_kernel_augMat.1 hw).1

/-- The kernel dimension is at most the number of columns `m`. -/
theorem kernelDim_le (E : Matrix (Fin k) (Fin m) ℤ) : kernelDim E ≤ m := by
  unfold kernelDim
  calc Module.finrank ℚ (Order.kernel (E.map (Int.cast : ℤ → ℚ)))
      ≤ Module.finrank ℚ (Fin m → ℚ) := Submodule.finrank_le _
    _ = m := Module.finrank_fin_fun ℚ

/-- A positive kernel dimension implies at least one column. -/
theorem pos_of_kernelDim_pos {E : Matrix (Fin k) (Fin m) ℤ} (h : 0 < kernelDim E) : 0 < m :=
  lt_of_lt_of_le h (kernelDim_le E)

end DimBounds

/-! ## Uniform constants depending only on `E` -/

section UniformConstants

/-- Uniform row-sum bound `C_* ≥ 1` on recovery coefficients across all appearing matrices
`augMat E S` and all coordinate orders. -/
noncomputable def uniformCoefBound (E : Matrix (Fin k) (Fin m) ℤ) : ℚ :=
  max 1 ((m : ℚ) * (exists_uniform_coef_bound E).choose)

theorem one_le_uniformCoefBound (E : Matrix (Fin k) (Fin m) ℤ) :
    1 ≤ uniformCoefBound E :=
  le_max_left _ _

theorem uniformCoefBound_pos (E : Matrix (Fin k) (Fin m) ℤ) :
    0 < uniformCoefBound E :=
  lt_of_lt_of_le zero_lt_one (one_le_uniformCoefBound E)

/-- Every row of every recovery map for every appearing matrix and coordinate order has
`ℓ¹`-norm at most `uniformCoefBound E`. -/
theorem sum_abs_coef_le_uniformCoefBound (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m))
    {l : List (Fin m)} (hl : l.Perm (List.finRange m))
    (P : Recovery (cmat ℚ (augMat E S)) (select (cmat ℚ (augMat E S)) l).get) (i : Fin m) :
    ∑ t, |P.coef i t| ≤ uniformCoefBound E := by
  have hspec := (exists_uniform_coef_bound E).choose_spec
  set B := (exists_uniform_coef_bound E).choose
  have hB0 : 0 ≤ B := hspec.1
  have hB : ∀ t, |P.coef i t| ≤ B := hspec.2 S l hl P i
  have hall : ∀ j, j ∈ l := fun j => hl.symm.subset (List.mem_finRange j)
  have hlen : (select (cmat ℚ (augMat E S)) l).length ≤ m := by
    rw [length_select hall]
    exact (kernelDim_augMat_le E S).trans (kernelDim_le E)
  calc ∑ t, |P.coef i t|
      ≤ ∑ _t : Fin (select (cmat ℚ (augMat E S)) l).length, B :=
        Finset.sum_le_sum fun t _ => hB t
    _ = ((select (cmat ℚ (augMat E S)) l).length : ℚ) * B := by simp
    _ ≤ (m : ℚ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hB0
    _ ≤ uniformCoefBound E := le_max_right _ _

/-- Common positive integer denominator `D` divisible by the recovery denominator of every
appearing matrix and coordinate order. -/
noncomputable def uniformDen (E : Matrix (Fin k) (Fin m) ℤ) : ℕ :=
  (exists_uniform_den E).choose

theorem uniformDen_pos (E : Matrix (Fin k) (Fin m) ℤ) : 0 < uniformDen E :=
  (exists_uniform_den E).choose_spec.1

theorem recovery_den_dvd_uniformDen (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m))
    {l : List (Fin m)} (hl : l.Perm (List.finRange m)) (hall : ∀ i, i ∈ l) :
    (recovery (cmat ℚ (augMat E S)) hall).den ∣ uniformDen E :=
  (exists_uniform_den E).choose_spec.2 S l hl

theorem recovery_den_le_uniformDen (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m))
    {l : List (Fin m)} (hl : l.Perm (List.finRange m)) (hall : ∀ i, i ∈ l) :
    (recovery (cmat ℚ (augMat E S)) hall).den ≤ uniformDen E :=
  Nat.le_of_dvd (uniformDen_pos E) (recovery_den_dvd_uniformDen E S hl hall)

/-- Uniform inner-box scale `δ = 1 / (2 m C_*)`. -/
noncomputable def uniformDelta (E : Matrix (Fin k) (Fin m) ℤ) : ℚ :=
  delta m (uniformCoefBound E)

/-- Uniform branching threshold `K = max 1 ⌈D / δ⌉₊`. -/
noncomputable def uniformThreshold (E : Matrix (Fin k) (Fin m) ℤ) : ℕ :=
  max 1 ⌈(uniformDen E : ℚ) / uniformDelta E⌉₊

theorem one_le_uniformThreshold (E : Matrix (Fin k) (Fin m) ℤ) :
    1 ≤ uniformThreshold E :=
  le_max_left _ _

theorem den_div_delta_le_uniformThreshold (E : Matrix (Fin k) (Fin m) ℤ) :
    (uniformDen E : ℚ) / uniformDelta E ≤ (uniformThreshold E : ℚ) := by
  have h1 : (uniformDen E : ℚ) / uniformDelta E ≤
      (⌈(uniformDen E : ℚ) / uniformDelta E⌉₊ : ℚ) :=
    Nat.le_ceil _
  have h2 : (⌈(uniformDen E : ℚ) / uniformDelta E⌉₊ : ℚ) ≤ (uniformThreshold E : ℚ) := by
    exact_mod_cast le_max_right 1 ⌈(uniformDen E : ℚ) / uniformDelta E⌉₊
  exact h1.trans h2

/-- Fixed upper bound `s_E = K ^ (dim ker E)` on the number of retained boxes. -/
noncomputable def maxBoxCount (E : Matrix (Fin k) (Fin m) ℤ) : ℕ :=
  uniformThreshold E ^ kernelDim E

/-- Fixed positive lower bound `η_E = (δ / (2 D)) ^ (dim ker E)` on the valid fraction in every
retained box. Equals `1` when `dim ker E = 0` (in particular when `m = 0`). -/
noncomputable def minDensity (E : Matrix (Fin k) (Fin m) ℤ) : ℝ :=
  (delta m (uniformCoefBound E : ℝ) / (2 * (uniformDen E : ℝ))) ^ kernelDim E

theorem minDensity_pos (E : Matrix (Fin k) (Fin m) ℤ) : 0 < minDensity E := by
  unfold minDensity
  rcases Nat.eq_zero_or_pos (kernelDim E) with hd | hd
  · rw [hd, pow_zero]
    exact zero_lt_one
  · have hm : 0 < m := pos_of_kernelDim_pos hd
    have hC : (0 : ℝ) < (uniformCoefBound E : ℝ) := by exact_mod_cast uniformCoefBound_pos E
    have hδ : 0 < delta m (uniformCoefBound E : ℝ) := delta_pos hm hC
    have hD : (0 : ℝ) < (uniformDen E : ℝ) := by exact_mod_cast uniformDen_pos E
    positivity

theorem minDensity_le_pow (E : Matrix (Fin k) (Fin m) ℤ) {d : ℕ} (hd : d ≤ kernelDim E) :
    minDensity E ≤ (delta m (uniformCoefBound E : ℝ) / (2 * (uniformDen E : ℝ))) ^ d := by
  unfold minDensity
  have hC1 : (1 : ℝ) ≤ (uniformCoefBound E : ℝ) := by exact_mod_cast one_le_uniformCoefBound E
  have hδ0 : 0 ≤ delta m (uniformCoefBound E : ℝ) := delta_nonneg (by linarith)
  have hδ1 : delta m (uniformCoefBound E : ℝ) ≤ 1 := delta_le_one m hC1
  have hD1 : (1 : ℝ) ≤ (uniformDen E : ℝ) := by exact_mod_cast uniformDen_pos E
  have hbase0 : 0 ≤ delta m (uniformCoefBound E : ℝ) / (2 * (uniformDen E : ℝ)) := by positivity
  have hbase1 : delta m (uniformCoefBound E : ℝ) / (2 * (uniformDen E : ℝ)) ≤ 1 :=
    (div_le_one (by linarith)).2 (by linarith)
  exact pow_le_pow_of_le_one hbase0 hbase1 hd

theorem maxBoxCount_eq_one_of_kernelDim_zero {E : Matrix (Fin k) (Fin m) ℤ}
    (h : kernelDim E = 0) : maxBoxCount E = 1 := by
  simp [maxBoxCount, h]

theorem minDensity_eq_one_of_kernelDim_zero {E : Matrix (Fin k) (Fin m) ℤ}
    (h : kernelDim E = 0) : minDensity E = 1 := by
  simp [minDensity, h]

end UniformConstants

/-! ## Leaf boxes and retained partition -/

section LeafBoxes

variable (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ)

/-- The coordinate order at a node `n`, sorted by increasing `maxCoord`. -/
noncomputable def leafOrder (n : Node m) : List (Fin m) :=
  order (maxCoord ℚ (n.mat E) (n.rhs h))

/-- The recovery map at a node `n`. -/
noncomputable def leafRecovery (n : Node m) :
    Recovery (cmat ℚ (n.mat E)) (select (cmat ℚ (n.mat E)) (leafOrder E h n)).get :=
  recovery (cmat ℚ (n.mat E)) (mem_order (maxCoord ℚ (n.mat E) (n.rhs h)))

/-- The integer outer `AffineBox` at a node `n`. -/
noncomputable def leafAffineBox (n : Node m) : AffineBox m :=
  outerAffineBox (leafRecovery E h n) (n.rhs h)

/-- The underlying `Box` at a node `n`. -/
noncomputable def leafBox (n : Node m) : Box (Fin m → ℕ) :=
  (leafAffineBox E h n).toBox

/-- Whether a node `n` has at least one admissible residue modulo its recovery denominator. -/
noncomputable def leafHasResidue (n : Node m) : Bool :=
  decide (recResidues (leafRecovery E h n) (n.rhs h)).Nonempty

/-- The terminal nodes of the branching tree that have an admissible residue. -/
noncomputable def retainedLeaves : List (Node m) :=
  (branchLeaves E h (uniformThreshold E)).filter (leafHasResidue E h)

/-- The list of retained `AffineBox`es representing `fiber E h`. -/
noncomputable def partitionAffineBoxes : List (AffineBox m) :=
  (retainedLeaves E h).map (leafAffineBox E h)

/-- The list of retained `Box`es representing `fiber E h`. -/
noncomputable def partitionBoxes : List (Box (Fin m → ℕ)) :=
  (partitionAffineBoxes E h).map AffineBox.toBox

theorem partitionBoxes_eq_map_leafBox :
    partitionBoxes E h = (retainedLeaves E h).map (leafBox E h) := by
  simp [partitionBoxes, partitionAffineBoxes, leafBox]

theorem leafHasResidue_eq_true_iff (n : Node m) :
    leafHasResidue E h n = true ↔ (recResidues (leafRecovery E h n) (n.rhs h)).Nonempty := by
  simp [leafHasResidue]

theorem leafHasResidue_eq_false_iff (n : Node m) :
    leafHasResidue E h n = false ↔ recResidues (leafRecovery E h n) (n.rhs h) = ∅ := by
  simp [leafHasResidue, Finset.not_nonempty_iff_eq_empty]

theorem leafBox_dim_eq (n : Node m) :
    (leafBox E h n).dim = kernelDim (n.mat E) := by
  change (select (cmat ℚ (n.mat E)) (leafOrder E h n)).length = kernelDim (n.mat E)
  exact length_select (mem_order _)

theorem leafBox_dim_le (n : Node m) : (leafBox E h n).dim ≤ kernelDim E := by
  rw [leafBox_dim_eq]
  exact kernelDim_augMat_le E n.fixed

/-- Packaged leaf properties for every leaf of `branchLeaves E h (uniformThreshold E)` on a
bounded relaxation. -/
theorem leaf_fraction {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax E h))
    {n : Node m} (hn : n ∈ branchLeaves E h (uniformThreshold E)) :
    (leafBox E h n).image = n.fiber E h ∧
      Set.InjOn (leafBox E h n).out ↑(leafBox E h n).validTuples ∧
      ((n.fiber E h).Nonempty ↔ (recResidues (leafRecovery E h n) (n.rhs h)).Nonempty) ∧
      ((recResidues (leafRecovery E h n) (n.rhs h)).Nonempty →
        0 < (leafBox E h n).validCount ∧
        minDensity E * ((leafBox E h n).size : ℝ) ≤ ((leafBox E h n).validCount : ℝ)) := by
  have hb_root : Bornology.IsBounded ((Node.root m).relax E h) := by rwa [relax_root]
  have hbn : Bornology.IsBounded (n.relax E h) := leaf_relax_isBounded hb_root hn
  have hne : (n.relax E h).Nonempty := leaf_relax_nonempty (Node.root m) n hn
  have hM : ∀ t, (uniformThreshold E : ℚ) ≤
      maxCoord ℚ (n.mat E) (n.rhs h)
        ((select (cmat ℚ (n.mat E)) (leafOrder E h n)).get t) := fun t =>
    leaf_maxCoord_ge (Node.root m) n hn _ (List.get_mem _ _)
  have hperm := perm_order (maxCoord ℚ (n.mat E) (n.rhs h))
  have hfrac := relax_fraction hbn hne (mem_order _) (pairwise_order_le _) (leafRecovery E h n)
    (one_le_uniformCoefBound E)
    (sum_abs_coef_le_uniformCoefBound E n.fixed hperm (leafRecovery E h n))
    (recovery_den_le_uniformDen E n.fixed hperm (mem_order _))
    (den_div_delta_le_uniformThreshold E)
    hM
  refine ⟨hfrac.1, hfrac.2.1, hfrac.2.2.1, fun hr => ?_⟩
  obtain ⟨hpos, hdens⟩ := hfrac.2.2.2 hr
  refine ⟨hpos, ?_⟩
  have hd : (select (cmat ℚ (n.mat E)) (leafOrder E h n)).length ≤ kernelDim E :=
    leafBox_dim_le E h n
  exact le_trans (mul_le_mul_of_nonneg_right (minDensity_le_pow E hd) (Nat.cast_nonneg _)) hdens

theorem leaf_fiber_eq_empty_of_not_hasResidue {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ}
    {n : Node m} (hres : leafHasResidue E h n = false) :
    n.fiber E h = ∅ :=
  (validCount_eq_zero_of_residues_empty (leafRecovery E h n)
    ((leafHasResidue_eq_false_iff E h n).1 hres)).2

end LeafBoxes

/-! ## Disjoint-union equivalence from `Box.Represents` -/

section RepresentsEquiv

variable {α : Type*}

/-- Any `Box.Represents bs S` yields an explicit equivalence between the disjoint union (sigma
type) of the valid tuples of the boxes in `bs` and the elements of `S`. -/
noncomputable def representsEquiv {bs : List (Box α)} {S : Set α} (h : Box.Represents bs S) :
    (Σ i : Fin bs.length, {y // (bs.get i).IsValid y}) ≃ {x // x ∈ S} :=
  Equiv.ofBijective
    (fun p => ⟨(bs.get p.1).out p.2.1, by
      rw [h.cover]
      exact Set.mem_iUnion₂.2 ⟨bs.get p.1, List.get_mem bs p.1,
        p.2.1, (Box.mem_validTuples).2 p.2.2, rfl⟩⟩)
    ⟨by
      rintro ⟨i₁, ⟨y₁, hy₁⟩⟩ ⟨i₂, ⟨y₂, hy₂⟩⟩ heq
      have hout : (bs.get i₁).out y₁ = (bs.get i₂).out y₂ := congrArg Subtype.val heq
      have hi : i₁ = i₂ := by
        by_contra hne
        have hdisj : Disjoint (bs.get i₁).image (bs.get i₂).image := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact List.pairwise_iff_getElem.1 h.pairwise i₁ i₂ i₁.isLt i₂.isLt hlt
          · exact (List.pairwise_iff_getElem.1 h.pairwise i₂ i₁ i₂.isLt i₁.isLt hgt).symm
        have hm₁ : (bs.get i₁).out y₁ ∈ (bs.get i₁).image :=
          ⟨y₁, (Box.mem_validTuples).2 hy₁, rfl⟩
        have hm₂ : (bs.get i₁).out y₁ ∈ (bs.get i₂).image :=
          ⟨y₂, (Box.mem_validTuples).2 hy₂, hout.symm⟩
        exact Set.disjoint_left.1 hdisj hm₁ hm₂
      subst hi
      have hy : y₁ = y₂ :=
        h.injOn (bs.get i₁) (List.get_mem bs i₁)
          ((Box.mem_validTuples).2 hy₁) ((Box.mem_validTuples).2 hy₂) hout
      subst hy
      rfl,
    by
      rintro ⟨x, hx⟩
      rw [h.cover] at hx
      obtain ⟨B, hB, y, hy, rfl⟩ := Set.mem_iUnion₂.1 hx
      obtain ⟨i, rfl⟩ := List.get_of_mem hB
      exact ⟨⟨i, ⟨y, (Box.mem_validTuples).1 hy⟩⟩, rfl⟩⟩

theorem representsEquiv_apply {bs : List (Box α)} {S : Set α} (h : Box.Represents bs S)
    (i : Fin bs.length) (y : {y // (bs.get i).IsValid y}) :
    ((representsEquiv h ⟨i, y⟩ : {x // x ∈ S}) : α) = (bs.get i).out y.1 :=
  rfl

end RepresentsEquiv

/-! ## Main box-partition theorems (`geometry:box`) -/

section PartitionTheorems

variable {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ}

/-- The retained boxes number at most `maxBoxCount E = K ^ (dim ker E)` (no boundedness needed). -/
theorem partitionBoxes_length_le (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) :
    (partitionBoxes E h).length ≤ maxBoxCount E := by
  rw [partitionBoxes_eq_map_leafBox, List.length_map]
  exact (List.length_filter_le _ _).trans (branchLeaves_length_le (one_le_uniformThreshold E))

/-- The number of retained `AffineBox`es is at most `maxBoxCount E`. -/
theorem partitionAffineBoxes_length_le (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) :
    (partitionAffineBoxes E h).length ≤ maxBoxCount E := by
  simpa [partitionBoxes] using partitionBoxes_length_le E h

/-- Every retained box has dimension at most `dim ker E`. -/
theorem partitionBoxes_maxDim_le (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) :
    Box.maxDim (partitionBoxes E h) ≤ kernelDim E := by
  rw [partitionBoxes_eq_map_leafBox]
  unfold Box.maxDim
  have haux : ∀ l : List ℕ, (∀ d ∈ l, d ≤ kernelDim E) → l.foldr max 0 ≤ kernelDim E := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons d ds ih =>
      intro hl
      simp only [List.foldr_cons]
      exact max_le (hl d (by simp)) (ih fun d' hd' => hl d' (by simp [hd']))
  refine haux _ fun d hd => ?_
  rw [List.mem_map] at hd
  obtain ⟨B, hB, rfl⟩ := hd
  rw [List.mem_map] at hB
  obtain ⟨n, _, rfl⟩ := hB
  exact leafBox_dim_le E h n

/-- For a bounded relaxation, `partitionBoxes E h` partitions `fiber E h` through valid tuples. -/
theorem partitionBoxes_represents (hb : Bornology.IsBounded (relax E h)) :
    Box.Represents (partitionBoxes E h) (fiber E h) := by
  rw [partitionBoxes_eq_map_leafBox]
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rw [List.mem_map] at hB
    obtain ⟨n, hn, rfl⟩ := hB
    exact (leaf_fraction hb (List.mem_of_mem_filter hn)).2.1
  · rw [List.pairwise_map]
    have hpair := pairwise_disjoint_branchLeaves_fiber (E := E) (h := h) (K := uniformThreshold E)
    rw [List.pairwise_map] at hpair
    have hfilt := hpair.filter (leafHasResidue E h)
    refine hfilt.imp_of_mem fun {n₁ n₂} hn₁ hn₂ hd => ?_
    rw [(leaf_fraction hb (List.mem_of_mem_filter hn₁)).1,
      (leaf_fraction hb (List.mem_of_mem_filter hn₂)).1]
    exact hd
  · rw [fiber_eq_biUnion_leaves (K := uniformThreshold E) hb]
    ext x
    simp only [Set.mem_iUnion, List.mem_map, exists_prop]
    constructor
    · rintro ⟨n, hn, hxn⟩
      have hres : leafHasResidue E h n = true := by
        rw [leafHasResidue_eq_true_iff]
        exact (leaf_fraction hb hn).2.2.1.1 ⟨x, hxn⟩
      refine ⟨leafBox E h n, ⟨n, List.mem_filter.2 ⟨hn, hres⟩, rfl⟩, ?_⟩
      rwa [(leaf_fraction hb hn).1]
    · rintro ⟨_, ⟨n, hn, rfl⟩, hxn⟩
      have hn' := List.mem_of_mem_filter hn
      rw [(leaf_fraction hb hn').1] at hxn
      exact ⟨n, hn', hxn⟩

/-- Every retained box has at least one valid tuple. -/
theorem partitionBoxes_retained (hb : Bornology.IsBounded (relax E h)) :
    Box.Retained (partitionBoxes E h) := by
  rw [partitionBoxes_eq_map_leafBox]
  intro B hB
  rw [List.mem_map] at hB
  obtain ⟨n, hn, rfl⟩ := hB
  obtain ⟨hn', hres⟩ := List.mem_filter.1 hn
  exact ((leaf_fraction hb hn').2.2.2 ((leafHasResidue_eq_true_iff E h n).1 hres)).1

/-- Every retained box has valid fraction at least `minDensity E`. -/
theorem partitionBoxes_densityBound (hb : Bornology.IsBounded (relax E h)) :
    Box.DensityBound (partitionBoxes E h) (minDensity E) := by
  rw [partitionBoxes_eq_map_leafBox]
  intro B hB
  rw [List.mem_map] at hB
  obtain ⟨n, hn, rfl⟩ := hB
  obtain ⟨hn', hres⟩ := List.mem_filter.1 hn
  exact ((leaf_fraction hb hn').2.2.2 ((leafHasResidue_eq_true_iff E h n).1 hres)).2

/-- Every retained box has size at most `(minDensity E)⁻¹ * |fiber E h|`. -/
theorem partitionBoxes_sizeBound (hb : Bornology.IsBounded (relax E h)) :
    Box.SizeBound (partitionBoxes E h) (minDensity E)⁻¹ (fiber E h) :=
  (partitionBoxes_densityBound hb).sizeBound (minDensity_pos E) (partitionBoxes_represents hb)

/-- The retained box list is empty precisely when `fiber E h` is empty. -/
theorem partitionBoxes_eq_nil_iff (hb : Bornology.IsBounded (relax E h)) :
    fiber E h = ∅ ↔ partitionBoxes E h = [] :=
  (partitionBoxes_represents hb).eq_empty_iff (partitionBoxes_retained hb)

/-- Explicit equivalence between the disjoint union of valid tuples of the retained leaf boxes
and the integer fiber `fiber E h`. -/
noncomputable def partitionEquiv (hb : Bornology.IsBounded (relax E h)) :
    (Σ i : Fin (partitionBoxes E h).length, {y // ((partitionBoxes E h).get i).IsValid y}) ≃
      {x // x ∈ fiber E h} :=
  representsEquiv (partitionBoxes_represents hb)

theorem partitionEquiv_apply (hb : Bornology.IsBounded (relax E h))
    (i : Fin (partitionBoxes E h).length)
    (y : {y // ((partitionBoxes E h).get i).IsValid y}) :
    ((partitionEquiv hb ⟨i, y⟩ : {x // x ∈ fiber E h}) : Fin m → ℕ) =
      ((partitionBoxes E h).get i).out y.1 :=
  rfl

/-- **Proposition (Box representation)** (`geometry:box`, structural part): for fixed `E`,
there exist constants `s_E : ℕ` and `η_E > 0` depending only on `E` such that for every `h` with
bounded real relaxation `relax E h`, the list `partitionBoxes E h` of affine boxes has length at
most `s_E`, partitions `fiber E h` through valid tuples, retains only nonempty boxes, satisfies
the common density lower bound `η_E`, and is empty iff `fiber E h` is empty. -/
theorem box_representation (E : Matrix (Fin k) (Fin m) ℤ) :
    ∃ (s_E : ℕ) (η_E : ℝ), 0 < η_E ∧
      ∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) →
        let bs := partitionBoxes E h
        bs.length ≤ s_E ∧
          Box.maxDim bs ≤ kernelDim E ∧
          Box.Represents bs (fiber E h) ∧
          Box.Retained bs ∧
          Box.DensityBound bs η_E ∧
          (fiber E h = ∅ ↔ bs = []) :=
  ⟨maxBoxCount E, minDensity E, minDensity_pos E, fun _ hb =>
    ⟨partitionBoxes_length_le E _,
     partitionBoxes_maxDim_le E _,
     partitionBoxes_represents hb,
     partitionBoxes_retained hb,
     partitionBoxes_densityBound hb,
     partitionBoxes_eq_nil_iff hb⟩⟩

end PartitionTheorems

/-! ## Boundary examples -/

section Examples

/-- Zero columns (`m = 0`, `E = 0`, `h = ![0]`): `s_E = 1`, `η_E = 1`, one 0-dimensional box
representing the unique empty tuple. -/
example :
    let E : Matrix (Fin 1) (Fin 0) ℤ := 0
    let h : Fin 1 → ℤ := ![0]
    maxBoxCount E = 1 ∧
      minDensity E = 1 ∧
      (partitionBoxes E h).length = 1 ∧
      Box.Represents (partitionBoxes E h) (fiber E h) ∧
      Box.Retained (partitionBoxes E h) ∧
      Box.DensityBound (partitionBoxes E h) 1 := by
  intro E h
  have hdim : kernelDim E = 0 := Nat.eq_zero_of_le_zero (kernelDim_le E)
  have hb : Bornology.IsBounded (relax E h) :=
    (Bornology.isBounded_singleton (x := (Fin.elim0 : Fin 0 → ℝ))).subset
      fun x _ => Set.mem_singleton_iff.2 (Subsingleton.elim x _)
  have hne : (fiber E h).Nonempty :=
    ⟨Fin.elim0, by funext i; fin_cases i; simp [E, h, mulVec, dotProduct]⟩
  have hnil : partitionBoxes E h ≠ [] := by
    intro h0
    exact hne.ne_empty ((partitionBoxes_eq_nil_iff hb).2 h0)
  have hle : (partitionBoxes E h).length ≤ 1 := by
    simpa [maxBoxCount_eq_one_of_kernelDim_zero hdim] using partitionBoxes_length_le E h
  have hpos : 0 < (partitionBoxes E h).length := List.length_pos_of_ne_nil hnil
  refine ⟨maxBoxCount_eq_one_of_kernelDim_zero hdim,
    minDensity_eq_one_of_kernelDim_zero hdim,
    by omega,
    partitionBoxes_represents hb,
    partitionBoxes_retained hb, ?_⟩
  simpa [minDensity_eq_one_of_kernelDim_zero hdim] using partitionBoxes_densityBound hb

/-- Inconsistent system (`x₀ + x₁ = -1`): empty relaxation is bounded, `fiber = ∅`,
and `partitionBoxes = []`. -/
example :
    let E : Matrix (Fin 1) (Fin 2) ℤ := !![1, 1]
    let h : Fin 1 → ℤ := ![-1]
    fiber E h = ∅ ∧ partitionBoxes E h = [] := by
  intro E h
  have hrel : relax E h = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have h0 := congrFun hx.1 0
    simp [E, h, mulVec, dotProduct, Fin.sum_univ_two] at h0
    have := hx.2 0; have := hx.2 1
    linarith
  have hb : Bornology.IsBounded (relax E h) := by
    rw [hrel]; exact Bornology.isBounded_empty
  have hf : fiber E h = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have := cast_mem_relax hx
    rw [hrel] at this
    exact this
  exact ⟨hf, (partitionBoxes_eq_nil_iff hb).1 hf⟩

/-- Nonempty bounded real relaxation with no integer solution (`2 x₀ + 2 x₁ = 1`):
residue filtering removes every leaf, giving `partitionBoxes = []`. -/
example :
    let E : Matrix (Fin 1) (Fin 2) ℤ := !![2, 2]
    let h : Fin 1 → ℤ := ![1]
    (relax E h).Nonempty ∧ fiber E h = ∅ ∧ partitionBoxes E h = [] := by
  intro E h
  have hne : (relax E h).Nonempty := by
    refine ⟨![1 / 2, 0], ?_, fun j => by fin_cases j <;> norm_num⟩
    funext i; fin_cases i
    simp [E, h, mulVec, dotProduct, Fin.sum_univ_two]
  have hb : Bornology.IsBounded (relax E h) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    have h0 := congrFun hx.1 0
    simp [E, h, mulVec, dotProduct, Fin.sum_univ_two] at h0
    have hnn0 := hx.2 0; have hnn1 := hx.2 1
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.2 j)]
    fin_cases j <;> dsimp <;> linarith
  have hf : fiber E h = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have h0 := congrFun hx 0
    simp [E, h, mulVec, dotProduct, Fin.sum_univ_two] at h0
    omega
  exact ⟨hne, hf, (partitionBoxes_eq_nil_iff hb).1 hf⟩

/-- Zero-dimensional kernel with an integer solution (`E = 1`, `h = ![2, 3]`):
`s_E = 1`, `η_E = 1`, single nonempty box representing `{![2, 3]}`. -/
example :
    let E : Matrix (Fin 2) (Fin 2) ℤ := 1
    let h : Fin 2 → ℤ := ![2, 3]
    (partitionBoxes E h).length = 1 ∧
      Box.Represents (partitionBoxes E h) (fiber E h) ∧
      Box.Retained (partitionBoxes E h) ∧
      Box.DensityBound (partitionBoxes E h) 1 := by
  intro E h
  have hker : Order.kernel (E.map (Int.cast : ℤ → ℚ)) = ⊥ := by
    ext v
    simp only [Order.mem_kernel, Submodule.mem_bot, E, Matrix.map_one _ Int.cast_zero Int.cast_one,
      one_mulVec]
  have hdim : kernelDim E = 0 := by simp [kernelDim, hker]
  have hrel : relax E h ⊆ {![(2 : ℝ), 3]} := by
    intro x hx
    simp only [Set.mem_singleton_iff]
    funext i
    have hi := congrFun hx.1 i
    simp only [E, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec] at hi
    fin_cases i <;> simpa [h] using hi
  have hb : Bornology.IsBounded (relax E h) :=
    (Bornology.isBounded_singleton (x := (![(2 : ℝ), 3]))).subset hrel
  have hne : (fiber E h).Nonempty := ⟨![2, 3], by funext i; fin_cases i <;> simp [E, h]⟩
  have hnil : partitionBoxes E h ≠ [] := fun h0 =>
    hne.ne_empty ((partitionBoxes_eq_nil_iff hb).2 h0)
  have hle : (partitionBoxes E h).length ≤ 1 := by
    simpa [maxBoxCount_eq_one_of_kernelDim_zero hdim] using partitionBoxes_length_le E h
  have hpos : 0 < (partitionBoxes E h).length := List.length_pos_of_ne_nil hnil
  refine ⟨by omega, partitionBoxes_represents hb, partitionBoxes_retained hb, ?_⟩
  simpa [minDensity_eq_one_of_kernelDim_zero hdim] using partitionBoxes_densityBound hb

/-- Positive-dimensional bounded system (`x₀ + x₁ = 5`): nonempty retained box list
representing `fiber`, with `Retained` and common density bound `minDensity E > 0`. -/
example :
    let E : Matrix (Fin 1) (Fin 2) ℤ := !![1, 1]
    let h : Fin 1 → ℤ := ![5]
    partitionBoxes E h ≠ [] ∧
      Box.Represents (partitionBoxes E h) (fiber E h) ∧
      Box.Retained (partitionBoxes E h) ∧
      Box.DensityBound (partitionBoxes E h) (minDensity E) := by
  intro E h
  have hb : Bornology.IsBounded (relax E h) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨5, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    have h0 := congrFun hx.1 0
    simp [E, h, mulVec, dotProduct, Fin.sum_univ_two] at h0
    have hnn0 := hx.2 0; have hnn1 := hx.2 1
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.2 j)]
    fin_cases j <;> dsimp <;> linarith
  have hne : (fiber E h).Nonempty := by
    refine ⟨![5, 0], ?_⟩
    funext i; fin_cases i; simp [E, h, mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨fun h0 => hne.ne_empty ((partitionBoxes_eq_nil_iff hb).2 h0),
    partitionBoxes_represents hb,
    partitionBoxes_retained hb,
    partitionBoxes_densityBound hb⟩

end Examples

end Partition

end LinearFiber
