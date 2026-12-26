module

public import LinearFiber.Core
public import LinearFiber.Vertices
public import LinearFiber.Order

/-!
# Branching on thin coordinates

At a node of the preparation tree we have a system `G x = g, x ≥ 0` obtained from the initial
system `E x = h, x ≥ 0` by fixing a subset `S` of coordinates to nonnegative integers `v`.

To keep all appearing matrices in a single type `Matrix (Fin (k + m)) (Fin m) ℤ`, we represent the
augmented system by `augMat E S` and `augRhs h S v`, appending the coordinate row `eⱼ` with value
`v j` for `j ∈ S` and a zero row `0 = 0` for `j ∉ S`. Both `Vertices` and `Order` handle redundant
and zero rows without rank assumptions.

Main results:

* `mem_fiber_augMat`, `mem_relax_augMat`, `mem_kernel_augMat`: solutions and kernels of augmented
  systems.
* `fiber_eq_biUnion_fix`, `disjoint_fiber_fix`, `pairwise_disjoint_fix_fiber`: fixing a coordinate
  `j` to `t ∈ {0, …, u}` partitions the integer solutions when `x j ≤ u` on the fiber, and sibling
  relaxations (and fibers) are pairwise disjoint.
* `finrank_kernel_insert_add_one`, `kernelDim_insert_add_one`: fixing any coordinate whose
  functional is nonzero on the current kernel (in particular any coordinate selected by
  `Order.select`) strictly decreases the kernel dimension by `1`, whether or not the child
  relaxation is empty.
* `buildTree` and `rootTree`: recursive branching on the first selected coordinate with
  `maxCoord < K`.
* `mem_fiber_iff_exists_leaf`, `fiber_eq_biUnion_leaves`, `pairwise_disjoint_leaves_fiber`: for a
  bounded relaxation, the leaves partition the integer fiber into pairwise disjoint subsets, and
  every leaf is nonempty, bounded, and has all selected coordinate maxima at least `K`.
* `depth_rootTree_le`, `branchLeaves_length_le`, `nodeCount_rootTree_le`: depth is at most
  `dim ker E`, leaf count is at most `K ^ (dim ker E)`, and total visited nodes are at most
  `∑ r ≤ dim ker E, K ^ r` (for `1 ≤ K`).
* `appearingMatrices`, `card_appearingMatrices_le`: at most `2 ^ m` matrices can appear.
* `exists_uniform_coef_bound`, `exists_uniform_den`, `inputLen_augRhs_le`: fixed constants across
  all appearing matrices and orders, and linear bit-length bound on augmented right-hand sides.
-/

@[expose] public section

open Matrix Module Submodule

namespace LinearFiber

namespace Branches

variable {k m : ℕ}

/-! ## Augmented systems and nodes -/

/-- Append coordinate-fixing rows for `S` to `E`, padded with zero rows outside `S` so that every
appearing matrix has type `Matrix (Fin (k + m)) (Fin m) ℤ`. -/
def augMat (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m)) :
    Matrix (Fin (k + m)) (Fin m) ℤ :=
  Fin.append E (fun j i => if j ∈ S ∧ j = i then 1 else 0)

/-- The right-hand side matching `augMat E S`: `h` on the original rows, `v j` on `j ∈ S`, and
`0` on unfixed coordinates. -/
def augRhs (h : Fin k → ℤ) (S : Finset (Fin m)) (v : Fin m → ℕ) : Fin (k + m) → ℤ :=
  Fin.append h (fun j => if j ∈ S then (v j : ℤ) else 0)

/-- A node of the branching tree: the set of fixed coordinates and their integer values. -/
structure Node (m : ℕ) where
  fixed : Finset (Fin m)
  val : Fin m → ℕ

namespace Node

/-- The root node, with no fixed coordinates. -/
def root (m : ℕ) : Node m := ⟨∅, fun _ => 0⟩

/-- The child node obtained by fixing coordinate `j` to `t`. -/
def fix (n : Node m) (j : Fin m) (t : ℕ) : Node m :=
  ⟨insert j n.fixed, Function.update n.val j t⟩

/-- The augmented matrix of a node. -/
def mat (E : Matrix (Fin k) (Fin m) ℤ) (n : Node m) : Matrix (Fin (k + m)) (Fin m) ℤ :=
  augMat E n.fixed

/-- The augmented right-hand side of a node. -/
def rhs (h : Fin k → ℤ) (n : Node m) : Fin (k + m) → ℤ :=
  augRhs h n.fixed n.val

/-- The integer fiber of a node. -/
def fiber (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) (n : Node m) : Set (Fin m → ℕ) :=
  LinearFiber.fiber (n.mat E) (n.rhs h)

/-- The real relaxation of a node. -/
def relax (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) (n : Node m) : Set (Fin m → ℝ) :=
  LinearFiber.relax (n.mat E) (n.rhs h)

/-- The polyhedron of a node over an ordered field `K`. -/
def poly (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) (n : Node m) : Set (Fin m → K) :=
  Vertices.poly K (n.mat E) (n.rhs h)

end Node

section AugAlgebra

variable {R : Type*} [CommRing R]

theorem augMat_castAdd (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m)) (i : Fin k) :
    augMat E S (Fin.castAdd m i) = E i :=
  Fin.append_left _ _ i

theorem augMat_natAdd (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m)) (j : Fin m) :
    augMat E S (Fin.natAdd k j) = fun i => if j ∈ S ∧ j = i then 1 else 0 :=
  Fin.append_right _ _ j

theorem augRhs_castAdd (h : Fin k → ℤ) (S : Finset (Fin m)) (v : Fin m → ℕ) (i : Fin k) :
    augRhs h S v (Fin.castAdd m i) = h i :=
  Fin.append_left _ _ i

theorem augRhs_natAdd (h : Fin k → ℤ) (S : Finset (Fin m)) (v : Fin m → ℕ) (j : Fin m) :
    augRhs h S v (Fin.natAdd k j) = if j ∈ S then (v j : ℤ) else 0 :=
  Fin.append_right _ _ j

theorem augMat_mulVec_castAdd (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m))
    (x : Fin m → ℤ) (i : Fin k) :
    (augMat E S *ᵥ x) (Fin.castAdd m i) = (E *ᵥ x) i := by
  simp [mulVec, dotProduct, augMat_castAdd]

theorem augMat_mulVec_natAdd (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m))
    (x : Fin m → ℤ) (j : Fin m) :
    (augMat E S *ᵥ x) (Fin.natAdd k j) = if j ∈ S then x j else 0 := by
  simp only [mulVec, dotProduct, augMat_natAdd]
  by_cases hj : j ∈ S
  · simp [hj]
  · simp [hj]

theorem map_augMat_mulVec_castAdd (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m))
    (x : Fin m → R) (i : Fin k) :
    ((augMat E S).map (Int.cast : ℤ → R) *ᵥ x) (Fin.castAdd m i) =
      (E.map (Int.cast : ℤ → R) *ᵥ x) i := by
  simp [mulVec, dotProduct, augMat_castAdd]

theorem map_augMat_mulVec_natAdd (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m))
    (x : Fin m → R) (j : Fin m) :
    ((augMat E S).map (Int.cast : ℤ → R) *ᵥ x) (Fin.natAdd k j) = if j ∈ S then x j else 0 := by
  simp only [mulVec, dotProduct, Matrix.map_apply, augMat_natAdd]
  by_cases hj : j ∈ S
  · simp [hj]
  · simp [hj]

theorem mem_fiber_augMat {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ} {S : Finset (Fin m)}
    {v : Fin m → ℕ} {x : Fin m → ℕ} :
    x ∈ fiber (augMat E S) (augRhs h S v) ↔ x ∈ fiber E h ∧ ∀ j ∈ S, x j = v j := by
  simp only [mem_fiber, funext_iff, Fin.forall_fin_add]
  constructor
  · rintro ⟨hE, hS⟩
    refine ⟨fun i => ?_, fun j hj => ?_⟩
    · have := hE i
      rwa [augMat_mulVec_castAdd, augRhs_castAdd] at this
    · have := hS j
      rw [augMat_mulVec_natAdd, augRhs_natAdd] at this
      simp only [hj, ↓reduceIte] at this
      exact_mod_cast this
  · rintro ⟨hE, hS⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [augMat_mulVec_castAdd, augRhs_castAdd]
      exact hE i
    · rw [augMat_mulVec_natAdd, augRhs_natAdd]
      by_cases hj : j ∈ S
      · simp [hj, hS j hj]
      · simp [hj]

theorem mem_poly_augMat {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ} {S : Finset (Fin m)} {v : Fin m → ℕ}
    {x : Fin m → K} :
    x ∈ Vertices.poly K (augMat E S) (augRhs h S v) ↔
      x ∈ Vertices.poly K E h ∧ ∀ j ∈ S, x j = (v j : K) := by
  simp only [Vertices.mem_poly, Vertices.cmat, Vertices.cvec, funext_iff, Fin.forall_fin_add]
  constructor
  · rintro ⟨⟨hE, hS⟩, hnn⟩
    refine ⟨⟨fun i => ?_, hnn⟩, fun j hj => ?_⟩
    · have := hE i
      rwa [map_augMat_mulVec_castAdd, augRhs_castAdd] at this
    · have := hS j
      rw [map_augMat_mulVec_natAdd, augRhs_natAdd] at this
      simp only [hj, ↓reduceIte] at this
      simpa using this
  · rintro ⟨⟨hE, hnn⟩, hS⟩
    refine ⟨⟨fun i => ?_, fun j => ?_⟩, hnn⟩
    · rw [map_augMat_mulVec_castAdd, augRhs_castAdd]
      exact hE i
    · rw [map_augMat_mulVec_natAdd, augRhs_natAdd]
      by_cases hj : j ∈ S
      · simp [hj, hS j hj]
      · simp [hj]

theorem mem_relax_augMat {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ} {S : Finset (Fin m)}
    {v : Fin m → ℕ} {x : Fin m → ℝ} :
    x ∈ relax (augMat E S) (augRhs h S v) ↔ x ∈ relax E h ∧ ∀ j ∈ S, x j = (v j : ℝ) :=
  mem_poly_augMat (K := ℝ)

theorem mem_kernel_augMat {K : Type*} [Field K] {E : Matrix (Fin k) (Fin m) ℤ}
    {S : Finset (Fin m)} {w : Fin m → K} :
    w ∈ Order.kernel ((augMat E S).map (Int.cast : ℤ → K)) ↔
      w ∈ Order.kernel (E.map (Int.cast : ℤ → K)) ∧ ∀ j ∈ S, w j = 0 := by
  simp only [Order.mem_kernel, funext_iff, Pi.zero_apply, Fin.forall_fin_add]
  constructor
  · rintro ⟨hE, hS⟩
    refine ⟨fun i => ?_, fun j hj => ?_⟩
    · have := hE i
      rwa [map_augMat_mulVec_castAdd] at this
    · have := hS j
      rw [map_augMat_mulVec_natAdd] at this
      simpa [hj] using this
  · rintro ⟨hE, hS⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [map_augMat_mulVec_castAdd]
      exact hE i
    · rw [map_augMat_mulVec_natAdd]
      split_ifs with hj
      · exact hS j hj
      · rfl

theorem fiber_root (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) :
    (Node.root m).fiber E h = fiber E h := by
  ext x
  simp [Node.fiber, Node.mat, Node.rhs, Node.root, mem_fiber_augMat]

theorem relax_root (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) :
    (Node.root m).relax E h = relax E h := by
  ext x
  simp [Node.relax, Node.mat, Node.rhs, Node.root, mem_relax_augMat]

theorem kernel_augMat_empty {K : Type*} [Field K] (E : Matrix (Fin k) (Fin m) ℤ) :
    Order.kernel ((augMat E ∅).map (Int.cast : ℤ → K)) =
      Order.kernel (E.map (Int.cast : ℤ → K)) :=
  Submodule.ext fun _ => (mem_kernel_augMat (S := ∅)).trans (by simp)

end AugAlgebra

/-! ## Single-step coordinate fixing: coverage, disjointness, boundedness -/

section SingleSplit

variable {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ}

theorem mem_fiber_fix {n : Node m} {j : Fin m} (hj : j ∉ n.fixed) (t : ℕ) {x : Fin m → ℕ} :
    x ∈ (n.fix j t).fiber E h ↔ x ∈ n.fiber E h ∧ x j = t := by
  simp only [Node.fiber, Node.mat, Node.rhs, Node.fix, mem_fiber_augMat, Finset.mem_insert]
  constructor
  · rintro ⟨hE, hS⟩
    refine ⟨⟨hE, fun i hi => ?_⟩, ?_⟩
    · have hij : i ≠ j := fun h' => hj (h' ▸ hi)
      simpa [Function.update, hij] using hS i (Or.inr hi)
    · simpa [Function.update] using hS j (Or.inl rfl)
  · rintro ⟨⟨hE, hS⟩, hxj⟩
    refine ⟨hE, fun i hi => ?_⟩
    rcases hi with rfl | hi
    · simpa [Function.update] using hxj
    · have hij : i ≠ j := fun h' => hj (h' ▸ hi)
      simpa [Function.update, hij] using hS i hi

theorem mem_relax_fix {n : Node m} {j : Fin m} (hj : j ∉ n.fixed) (t : ℕ) {x : Fin m → ℝ} :
    x ∈ (n.fix j t).relax E h ↔ x ∈ n.relax E h ∧ x j = (t : ℝ) := by
  simp only [Node.relax, Node.mat, Node.rhs, Node.fix, mem_relax_augMat, Finset.mem_insert]
  constructor
  · rintro ⟨hE, hS⟩
    refine ⟨⟨hE, fun i hi => ?_⟩, ?_⟩
    · have hij : i ≠ j := fun h' => hj (h' ▸ hi)
      simpa [Function.update, hij] using hS i (Or.inr hi)
    · simpa [Function.update] using hS j (Or.inl rfl)
  · rintro ⟨⟨hE, hS⟩, hxj⟩
    refine ⟨hE, fun i hi => ?_⟩
    rcases hi with rfl | hi
    · simpa [Function.update] using hxj
    · have hij : i ≠ j := fun h' => hj (h' ▸ hi)
      simpa [Function.update, hij] using hS i hi

theorem relax_fix_subset {n : Node m} {j : Fin m} (hj : j ∉ n.fixed) (t : ℕ) :
    (n.fix j t).relax E h ⊆ n.relax E h :=
  fun _ hx => ((mem_relax_fix hj t).1 hx).1

theorem isBounded_relax_fix {n : Node m} {j : Fin m} (hj : j ∉ n.fixed) (t : ℕ)
    (hb : Bornology.IsBounded (n.relax E h)) :
    Bornology.IsBounded ((n.fix j t).relax E h) :=
  hb.subset (relax_fix_subset hj t)

/-- Sibling children have disjoint real relaxations. -/
theorem disjoint_relax_fix (n : Node m) (j : Fin m) {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) :
    Disjoint ((n.fix j t₁).relax E h) ((n.fix j t₂).relax E h) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h₁ : x j = (t₁ : ℝ) := by
    have := ((mem_relax_augMat.1 hx₁).2 j (Finset.mem_insert_self j n.fixed))
    simpa [Node.fix, Function.update] using this
  have h₂ : x j = (t₂ : ℝ) := by
    have := ((mem_relax_augMat.1 hx₂).2 j (Finset.mem_insert_self j n.fixed))
    simpa [Node.fix, Function.update] using this
  exact hne (by exact_mod_cast h₁.symm.trans h₂)

/-- Sibling children have disjoint integer fibers. -/
theorem disjoint_fiber_fix (n : Node m) (j : Fin m) {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) :
    Disjoint ((n.fix j t₁).fiber E h) ((n.fix j t₂).fiber E h) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h₁ : x j = t₁ := by
    have := ((mem_fiber_augMat.1 hx₁).2 j (Finset.mem_insert_self j n.fixed))
    simpa [Node.fix, Function.update] using this
  have h₂ : x j = t₂ := by
    have := ((mem_fiber_augMat.1 hx₂).2 j (Finset.mem_insert_self j n.fixed))
    simpa [Node.fix, Function.update] using this
  exact hne (h₁.symm.trans h₂)

theorem pairwise_disjoint_fix_relax (n : Node m) (j : Fin m) (u : ℕ) :
    ((List.range (u + 1)).map fun t => (n.fix j t).relax E h).Pairwise Disjoint := by
  rw [List.pairwise_map]
  exact List.nodup_range.imp fun hne => disjoint_relax_fix n j hne

theorem pairwise_disjoint_fix_fiber (n : Node m) (j : Fin m) (u : ℕ) :
    ((List.range (u + 1)).map fun t => (n.fix j t).fiber E h).Pairwise Disjoint := by
  rw [List.pairwise_map]
  exact List.nodup_range.imp fun hne => disjoint_fiber_fix n j hne

/-- If `x j ≤ u` on the node's fiber, then the children for `t = 0, …, u` cover the fiber. -/
theorem mem_fiber_iff_exists_fix {n : Node m} {j : Fin m} (hj : j ∉ n.fixed) {u : ℕ}
    (hu : ∀ x ∈ n.fiber E h, x j ≤ u) {x : Fin m → ℕ} :
    x ∈ n.fiber E h ↔ ∃ t ∈ List.range (u + 1), x ∈ (n.fix j t).fiber E h := by
  constructor
  · intro hx
    refine ⟨x j, List.mem_range.2 (Nat.lt_succ_of_le (hu x hx)), (mem_fiber_fix hj (x j)).2 ⟨hx, rfl⟩⟩
  · rintro ⟨t, -, hxt⟩
    exact ((mem_fiber_fix hj t).1 hxt).1

theorem fiber_eq_biUnion_fix {n : Node m} {j : Fin m} (hj : j ∉ n.fixed) {u : ℕ}
    (hu : ∀ x ∈ n.fiber E h, x j ≤ u) :
    n.fiber E h = ⋃ t ∈ Finset.range (u + 1), (n.fix j t).fiber E h := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range]
  simpa [List.mem_range] using mem_fiber_iff_exists_fix (E := E) (h := h) hj hu (x := x)

/-- On a bounded node, every coordinate of an integer solution is at most `⌊maxCoord⌋₊`. -/
theorem coord_le_floor_maxCoord {n : Node m} (hb : Bornology.IsBounded (n.relax E h))
    {x : Fin m → ℕ} (hx : x ∈ n.fiber E h) (j : Fin m) :
    x j ≤ Nat.floor (Vertices.maxCoord ℚ (n.mat E) (n.rhs h) j) := by
  have hxR : (fun i => (x i : ℝ)) ∈ n.relax E h := cast_mem_relax hx
  have hmax := Vertices.relax_isGreatest_maxCoord hb ⟨_, hxR⟩ j
  have hleR : (x j : ℝ) ≤ (Vertices.maxCoord ℚ (n.mat E) (n.rhs h) j : ℝ) :=
    hmax.2 ⟨_, hxR, rfl⟩
  have hleQ : (x j : ℚ) ≤ Vertices.maxCoord ℚ (n.mat E) (n.rhs h) j := by exact_mod_cast hleR
  exact Nat.le_floor hleQ

end SingleSplit

/-! ## Kernel dimension and strict decrease on splits -/

section Dimension

/-- The dimension of the homogeneous solution space `ker G` over `ℚ`. -/
noncomputable def kernelDim (G : Matrix (Fin k) (Fin m) ℤ) : ℕ :=
  Module.finrank ℚ (Order.kernel (G.map (Int.cast : ℤ → ℚ)))

/-- The kernel dimension is the same over any field of characteristic zero (in particular `ℝ`). -/
theorem finrank_kernel_eq_kernelDim (K : Type*) [Field K] [CharZero K]
    (G : Matrix (Fin k) (Fin m) ℤ) :
    Module.finrank K (Order.kernel (G.map (Int.cast : ℤ → K))) = kernelDim G := by
  let l := List.finRange m
  have hl : ∀ i, i ∈ l := List.mem_finRange
  let P := Order.recovery (G.map (Int.cast : ℤ → ℚ)) hl
  let PK := P.ratCast K
  let sel := (Order.select (G.map (Int.cast : ℤ → ℚ)) l).get
  let e : Order.kernel (G.map (Int.cast : ℤ → K)) ≃ₗ[K]
      (Fin (Order.select (G.map (Int.cast : ℤ → ℚ)) l).length → K) :=
    { toFun := fun v t => (v : Fin m → K) (sel t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨PK.coef *ᵥ y, (Order.mem_kernel _).2 (PK.mulVec_coef y)⟩
      left_inv := fun v => by
        ext i
        have hv : G.map (Int.cast : ℤ → K) *ᵥ (v : Fin m → K) = 0 := (Order.mem_kernel _).1 v.2
        have hpt := PK.eq_point (v : Fin m → K)
        rw [hv] at hpt
        change (PK.coef *ᵥ ((v : Fin m → K) ∘ sel)) i = (v : Fin m → K) i
        simpa [Order.Recovery.point] using congrFun hpt.symm i
      right_inv := fun y => PK.coef_comp y }
  rw [e.finrank_eq, Module.finrank_fin_fun]
  exact Order.length_select hl

theorem kernelDim_root (E : Matrix (Fin k) (Fin m) ℤ) :
    kernelDim ((Node.root m).mat E) = kernelDim E := by
  unfold kernelDim Node.mat Node.root
  rw [kernel_augMat_empty]

/-- An already-fixed coordinate has zero functional on the kernel. -/
theorem coordFun_eq_zero_of_mem {K : Type*} [Field K] (E : Matrix (Fin k) (Fin m) ℤ)
    {S : Finset (Fin m)} {j : Fin m} (hj : j ∈ S) :
    Order.coordFun ((augMat E S).map (Int.cast : ℤ → K)) j = 0 := by
  ext v
  exact (mem_kernel_augMat.1 v.2).2 j hj

/-- A coordinate with nonzero functional on the kernel is not yet fixed. -/
theorem not_mem_of_coordFun_ne_zero {K : Type*} [Field K] {E : Matrix (Fin k) (Fin m) ℤ}
    {S : Finset (Fin m)} {j : Fin m}
    (h : Order.coordFun ((augMat E S).map (Int.cast : ℤ → K)) j ≠ 0) : j ∉ S :=
  fun hj => h (coordFun_eq_zero_of_mem E hj)

/-- Every selected coordinate has nonzero functional on the kernel. -/
theorem coordFun_ne_zero_of_mem_select {K : Type*} [Field K] {G : Matrix (Fin k) (Fin m) K}
    {l : List (Fin m)} {j : Fin m} (hj : j ∈ Order.select G l) :
    Order.coordFun G j ≠ 0 := by
  obtain ⟨t, rfl⟩ := List.get_of_mem hj
  exact (Order.linearIndependent_select G l).ne_zero t

/-- A coordinate already fixed cannot be selected again. -/
theorem not_mem_fixed_of_mem_select {K : Type*} [Field K] {E : Matrix (Fin k) (Fin m) ℤ}
    {S : Finset (Fin m)} {l : List (Fin m)} {j : Fin m}
    (hj : j ∈ Order.select ((augMat E S).map (Int.cast : ℤ → K)) l) : j ∉ S :=
  not_mem_of_coordFun_ne_zero (coordFun_ne_zero_of_mem_select hj)

/-- Fixing a coordinate whose functional is nonzero on the current kernel reduces the kernel
dimension by exactly `1`, whether or not the resulting real region is empty. -/
theorem finrank_kernel_insert_add_one {K : Type*} [Field K] (E : Matrix (Fin k) (Fin m) ℤ)
    (S : Finset (Fin m)) {j : Fin m}
    (hj : Order.coordFun ((augMat E S).map (Int.cast : ℤ → K)) j ≠ 0) :
    Module.finrank K (Order.kernel ((augMat E (insert j S)).map (Int.cast : ℤ → K))) + 1 =
      Module.finrank K (Order.kernel ((augMat E S).map (Int.cast : ℤ → K))) := by
  let f := Order.coordFun ((augMat E S).map (Int.cast : ℤ → K)) j
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro c _
    have hex : ∃ v, f v ≠ 0 := by
      by_contra h
      push Not at h
      exact hj (LinearMap.ext h)
    obtain ⟨v, hv⟩ := hex
    refine ⟨(c * (f v)⁻¹) • v, ?_⟩
    simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv]
  have hker : Order.kernel ((augMat E (insert j S)).map (Int.cast : ℤ → K)) ≃ₗ[K]
      LinearMap.ker f :=
    { toFun := fun w =>
        ⟨⟨w.1, mem_kernel_augMat.2 ⟨(mem_kernel_augMat.1 w.2).1, fun i hi =>
          (mem_kernel_augMat.1 w.2).2 i (Finset.mem_insert_of_mem hi)⟩⟩,
          (mem_kernel_augMat.1 w.2).2 j (Finset.mem_insert_self j S)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u =>
        ⟨u.1.1, mem_kernel_augMat.2 ⟨(mem_kernel_augMat.1 u.1.2).1, fun i hi => by
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact u.2
          · exact (mem_kernel_augMat.1 u.1.2).2 i hi⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_self, ← hker.finrank_eq, add_comm] at hrn
  exact hrn

theorem kernelDim_insert_add_one {E : Matrix (Fin k) (Fin m) ℤ} {S : Finset (Fin m)}
    {l : List (Fin m)} {j : Fin m}
    (hj : j ∈ Order.select ((augMat E S).map (Int.cast : ℤ → ℚ)) l) :
    kernelDim (augMat E (insert j S)) + 1 = kernelDim (augMat E S) :=
  finrank_kernel_insert_add_one E S (coordFun_ne_zero_of_mem_select hj)

theorem kernelDim_fix_lt {E : Matrix (Fin k) (Fin m) ℤ} {n : Node m} {l : List (Fin m)}
    {j : Fin m} (hj : j ∈ Order.select ((n.mat E).map (Int.cast : ℤ → ℚ)) l) (t : ℕ) :
    kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) := by
  have h := kernelDim_insert_add_one hj
  change kernelDim (augMat E (insert j n.fixed)) < kernelDim (augMat E n.fixed)
  omega

end Dimension

/-! ## Branching tree and its bounds -/

/-- The branching tree produced by recursively fixing short selected coordinates. -/
inductive BranchTree (m : ℕ) where
  | empty (node : Node m)
  | leaf (node : Node m)
  | split (node : Node m) (coord : Fin m) (children : List (BranchTree m))

namespace BranchTree

/-- Nonempty terminal nodes of a branching tree. -/
def leaves : BranchTree m → List (Node m)
  | .empty _ => []
  | .leaf n => [n]
  | .split _ _ cs => cs.flatMap leaves

/-- Total number of terminal nodes (counting both `empty` and `leaf` nodes). -/
def terminalCount : BranchTree m → ℕ
  | .empty _ => 1
  | .leaf _ => 1
  | .split _ _ cs => (cs.map terminalCount).sum

/-- Maximum number of splits along any root-to-leaf branch. -/
def depth : BranchTree m → ℕ
  | .empty _ => 0
  | .leaf _ => 0
  | .split _ _ cs => 1 + (cs.map depth).foldr max 0

/-- Total number of visited nodes (internal and terminal). -/
def nodeCount : BranchTree m → ℕ
  | .empty _ => 1
  | .leaf _ => 1
  | .split _ _ cs => 1 + (cs.map nodeCount).sum

theorem leaves_length_le_terminalCount (T : BranchTree m) :
    T.leaves.length ≤ T.terminalCount := by
  match T with
  | .empty _ => simp [leaves, terminalCount]
  | .leaf _ => simp [leaves, terminalCount]
  | .split _ _ cs =>
    simp only [leaves, terminalCount, List.length_flatMap]
    exact list_sum_le cs
where
  list_sum_le : ∀ cs : List (BranchTree m),
      (cs.map (fun c => c.leaves.length)).sum ≤ (cs.map terminalCount).sum
    | [] => by simp
    | c :: cs => by
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (leaves_length_le_terminalCount c) (list_sum_le cs)

end BranchTree

private theorem floor_add_one_le_of_lt {q : ℚ} {K : ℕ} (hK : 1 ≤ K) (hq : q < (K : ℚ)) :
    Nat.floor q + 1 ≤ K := by
  by_cases h0 : 0 ≤ q
  · exact Nat.succ_le_of_lt ((Nat.floor_lt h0).2 hq)
  · rw [Nat.floor_of_nonpos (le_of_not_ge h0)]
    exact hK

private theorem list_foldr_max_le {l : List ℕ} {b : ℕ} (h : ∀ x ∈ l, x ≤ b) :
    l.foldr max 0 ≤ b := by
  induction l with
  | nil => exact Nat.zero_le b
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem list_sum_le_length_mul {l : List ℕ} {b : ℕ} (h : ∀ x ∈ l, x ≤ b) :
    l.sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    rw [Nat.add_comm (l.length * b) b]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem pairwise_disjoint_flatMap {α β : Type*} {L : List α} {f : α → List (Set β)}
    (hf : ∀ a ∈ L, (f a).Pairwise Disjoint)
    (hdisj : L.Pairwise fun a₁ a₂ => ∀ s₁ ∈ f a₁, ∀ s₂ ∈ f a₂, Disjoint s₁ s₂) :
    (L.flatMap f).Pairwise Disjoint := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.pairwise_append]
    rw [List.pairwise_cons] at hdisj
    refine ⟨hf a List.mem_cons_self,
      ih (fun b hb => hf b (List.mem_cons_of_mem a hb)) hdisj.2, ?_⟩
    intro s₁ hs₁ s₂ hs₂
    rw [List.mem_flatMap] at hs₂
    obtain ⟨b, hb, hs₂⟩ := hs₂
    exact hdisj.1 b hb s₁ hs₁ s₂ hs₂

/-- Build the branching tree from `n` with threshold `K`:
* if the real relaxation is empty, stop with `.empty n`;
* otherwise compute `M = maxCoord ℚ` and `sel = Order.select _ (Order.order M)`;
* if some `j ∈ sel` has `M j < K`, split on the first such `j` over `0, …, ⌊M j⌋₊`;
* otherwise stop with `.leaf n`. -/
noncomputable def buildTree (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) (K : ℕ)
    (n : Node m) : BranchTree m :=
  if (Vertices.feasible ℚ (n.mat E) (n.rhs h)).Nonempty then
    let M := Vertices.maxCoord ℚ (n.mat E) (n.rhs h)
    let sel := Order.select ((n.mat E).map (Int.cast : ℤ → ℚ)) (Order.order M)
    match hfind : sel.find? (fun j => decide (M j < (K : ℚ))) with
    | none => .leaf n
    | some j =>
      have hj : j ∈ sel := List.mem_of_find?_eq_some hfind
      have _hdec : kernelDim ((n.fix j 0).mat E) < kernelDim (n.mat E) :=
        kernelDim_fix_lt hj 0
      .split n j ((List.range (Nat.floor (M j) + 1)).map fun t =>
        have _hdec_t : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) :=
          kernelDim_fix_lt hj t
        buildTree E h K (n.fix j t))
  else
    .empty n
termination_by kernelDim (n.mat E)

/-- The branching tree starting from the root node (no fixed coordinates). -/
noncomputable def rootTree (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) (K : ℕ) :
    BranchTree m :=
  buildTree E h K (Node.root m)

/-- The list of nonempty terminal nodes starting from the root. -/
noncomputable def branchLeaves (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) (K : ℕ) :
    List (Node m) :=
  (rootTree E h K).leaves

section TreeProperties

variable {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ} {K : ℕ}

/-- Every leaf of `buildTree` has a nonempty real relaxation. -/
theorem leaf_relax_nonempty (n : Node m) :
    ∀ n' ∈ (buildTree E h K n).leaves, (n'.relax E h).Nonempty := by
  intro n' hn'
  rw [buildTree] at hn'
  split_ifs at hn' with hne
  · dsimp only at hn'
    set M := Vertices.maxCoord ℚ (n.mat E) (n.rhs h)
    set sel := Order.select ((n.mat E).map (Int.cast : ℤ → ℚ)) (Order.order M)
    cases hfind : sel.find? (fun j => decide (M j < (K : ℚ))) with
    | none =>
      rw [hfind] at hn'
      simp only [BranchTree.leaves, List.mem_singleton] at hn'
      subst hn'
      exact Vertices.relax_nonempty_iff.2 hne
    | some j =>
      rw [hfind] at hn'
      have hj : j ∈ sel := List.mem_of_find?_eq_some hfind
      have _hdec : kernelDim ((n.fix j 0).mat E) < kernelDim (n.mat E) := kernelDim_fix_lt hj 0
      simp only [BranchTree.leaves, List.mem_flatMap, List.mem_map, List.mem_range] at hn'
      obtain ⟨_, ⟨t, _, rfl⟩, hmem⟩ := hn'
      have _hdec_t : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) := kernelDim_fix_lt hj t
      exact leaf_relax_nonempty (n.fix j t) n' hmem
  · simp [BranchTree.leaves] at hn'
termination_by kernelDim (n.mat E)

/-- Every leaf's relaxation is a subset of the starting node's relaxation. -/
theorem leaf_relax_subset (n : Node m) :
    ∀ n' ∈ (buildTree E h K n).leaves, n'.relax E h ⊆ n.relax E h := by
  intro n' hn'
  rw [buildTree] at hn'
  split_ifs at hn' with hne
  · dsimp only at hn'
    set M := Vertices.maxCoord ℚ (n.mat E) (n.rhs h)
    set sel := Order.select ((n.mat E).map (Int.cast : ℤ → ℚ)) (Order.order M)
    cases hfind : sel.find? (fun j => decide (M j < (K : ℚ))) with
    | none =>
      rw [hfind] at hn'
      simp only [BranchTree.leaves, List.mem_singleton] at hn'
      subst hn'
      exact Set.Subset.rfl
    | some j =>
      rw [hfind] at hn'
      have hj : j ∈ sel := List.mem_of_find?_eq_some hfind
      have hnot : j ∉ n.fixed := not_mem_fixed_of_mem_select hj
      simp only [BranchTree.leaves, List.mem_flatMap, List.mem_map, List.mem_range] at hn'
      obtain ⟨_, ⟨t, _, rfl⟩, hmem⟩ := hn'
      have _hdec_t : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) := kernelDim_fix_lt hj t
      exact (leaf_relax_subset (n.fix j t) n' hmem).trans (relax_fix_subset hnot t)
  · simp [BranchTree.leaves] at hn'
termination_by kernelDim (n.mat E)

/-- Boundedness is inherited by every leaf. -/
theorem leaf_relax_isBounded {n : Node m} (hb : Bornology.IsBounded (n.relax E h))
    {n' : Node m} (hn' : n' ∈ (buildTree E h K n).leaves) :
    Bornology.IsBounded (n'.relax E h) :=
  hb.subset (leaf_relax_subset n n' hn')

/-- At every leaf, every selected coordinate has maximum at least `K`. -/
theorem leaf_maxCoord_ge (n : Node m) :
    ∀ n' ∈ (buildTree E h K n).leaves,
      ∀ j ∈ Order.select ((n'.mat E).map (Int.cast : ℤ → ℚ))
        (Order.order (Vertices.maxCoord ℚ (n'.mat E) (n'.rhs h))),
        (K : ℚ) ≤ Vertices.maxCoord ℚ (n'.mat E) (n'.rhs h) j := by
  intro n' hn'
  rw [buildTree] at hn'
  split_ifs at hn' with hne
  · dsimp only at hn'
    set M := Vertices.maxCoord ℚ (n.mat E) (n.rhs h)
    set sel := Order.select ((n.mat E).map (Int.cast : ℤ → ℚ)) (Order.order M)
    cases hfind : sel.find? (fun j => decide (M j < (K : ℚ))) with
    | none =>
      rw [hfind] at hn'
      simp only [BranchTree.leaves, List.mem_singleton] at hn'
      subst hn'
      intro j hj
      have hfalse := List.find?_eq_none.1 hfind j hj
      simpa using hfalse
    | some j =>
      rw [hfind] at hn'
      have hj : j ∈ sel := List.mem_of_find?_eq_some hfind
      simp only [BranchTree.leaves, List.mem_flatMap, List.mem_map, List.mem_range] at hn'
      obtain ⟨_, ⟨t, _, rfl⟩, hmem⟩ := hn'
      have _hdec_t : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) := kernelDim_fix_lt hj t
      exact leaf_maxCoord_ge (n.fix j t) n' hmem
  · simp [BranchTree.leaves] at hn'
termination_by kernelDim (n.mat E)

/-- Every newly fixed coordinate value at a leaf is strictly less than `K` (for `1 ≤ K`). -/
theorem leaf_val_lt (hK : 1 ≤ K) (n : Node m) (hn : ∀ i ∈ n.fixed, n.val i < K) :
    ∀ n' ∈ (buildTree E h K n).leaves, ∀ i ∈ n'.fixed, n'.val i < K := by
  intro n' hn'
  rw [buildTree] at hn'
  split_ifs at hn' with hne
  · dsimp only at hn'
    set M := Vertices.maxCoord ℚ (n.mat E) (n.rhs h)
    set sel := Order.select ((n.mat E).map (Int.cast : ℤ → ℚ)) (Order.order M)
    cases hfind : sel.find? (fun j => decide (M j < (K : ℚ))) with
    | none =>
      rw [hfind] at hn'
      simp only [BranchTree.leaves, List.mem_singleton] at hn'
      subst hn'
      exact hn
    | some j =>
      rw [hfind] at hn'
      have hj : j ∈ sel := List.mem_of_find?_eq_some hfind
      have hjlt : M j < (K : ℚ) := by
        simpa using List.find?_some hfind
      simp only [BranchTree.leaves, List.mem_flatMap, List.mem_map, List.mem_range] at hn'
      obtain ⟨_, ⟨t, ht, rfl⟩, hmem⟩ := hn'
      have _hdec_t : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) := kernelDim_fix_lt hj t
      refine leaf_val_lt hK (n.fix j t) (fun i hi => ?_) n' hmem
      simp only [Node.fix, Finset.mem_insert] at hi ⊢
      rcases hi with rfl | hi
      · simp only [Function.update_self]
        exact lt_of_lt_of_le ht (floor_add_one_le_of_lt hK hjlt)
      · by_cases hij : i = j
        · subst hij
          simp only [Function.update_self]
          exact lt_of_lt_of_le ht (floor_add_one_le_of_lt hK hjlt)
        · simp only [Function.update_of_ne hij]
          exact hn i hi
  · simp [BranchTree.leaves] at hn'
termination_by kernelDim (n.mat E)

theorem branchLeaves_val_lt (hK : 1 ≤ K) {n' : Node m} (hn' : n' ∈ branchLeaves E h K) :
    ∀ i ∈ n'.fixed, n'.val i < K :=
  leaf_val_lt hK (Node.root m) (by simp [Node.root]) n' hn'

/-- For a bounded node, the integer solutions are covered by the leaves of `buildTree`. -/
theorem mem_fiber_iff_exists_leaf (n : Node m) (hb : Bornology.IsBounded (n.relax E h))
    (x : Fin m → ℕ) :
    x ∈ n.fiber E h ↔ ∃ n' ∈ (buildTree E h K n).leaves, x ∈ n'.fiber E h := by
  rw [buildTree]
  split_ifs with hne
  · dsimp only
    set M := Vertices.maxCoord ℚ (n.mat E) (n.rhs h)
    set sel := Order.select ((n.mat E).map (Int.cast : ℤ → ℚ)) (Order.order M)
    cases hfind : sel.find? (fun j => decide (M j < (K : ℚ))) with
    | none =>
      simp [BranchTree.leaves]
    | some j =>
      have hj : j ∈ sel := List.mem_of_find?_eq_some hfind
      have hnot : j ∉ n.fixed := not_mem_fixed_of_mem_select hj
      have hu : ∀ y ∈ n.fiber E h, y j ≤ Nat.floor (M j) :=
        fun y hy => coord_le_floor_maxCoord hb hy j
      rw [mem_fiber_iff_exists_fix hnot hu]
      simp only [BranchTree.leaves, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨t, ht, hxt⟩
        have _hdec_t : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) := kernelDim_fix_lt hj t
        obtain ⟨n', hn', hxn'⟩ :=
          (mem_fiber_iff_exists_leaf (n.fix j t) (isBounded_relax_fix hnot t hb) x).1 hxt
        exact ⟨n', ⟨_, ⟨t, ht, rfl⟩, hn'⟩, hxn'⟩
      · rintro ⟨n', ⟨_, ⟨t, ht, rfl⟩, hn'⟩, hxn'⟩
        have _hdec_t : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) := kernelDim_fix_lt hj t
        exact ⟨t, ht,
          (mem_fiber_iff_exists_leaf (n.fix j t) (isBounded_relax_fix hnot t hb) x).2 ⟨n', hn', hxn'⟩⟩
  · simp only [BranchTree.leaves, List.not_mem_nil, false_and, exists_false, iff_false]
    intro hx
    exact hne (Vertices.relax_nonempty_iff.1 ⟨_, cast_mem_relax hx⟩)
termination_by kernelDim (n.mat E)

/-- For a bounded system, the leaves partition the integer fiber. -/
theorem fiber_eq_biUnion_leaves (hb : Bornology.IsBounded (relax E h)) :
    fiber E h = ⋃ n' ∈ branchLeaves E h K, n'.fiber E h := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  rw [← fiber_root E h]
  exact mem_fiber_iff_exists_leaf (K := K) (Node.root m) (by rwa [relax_root]) x

/-- Distinct leaves of `buildTree` have pairwise disjoint real relaxations. -/
theorem pairwise_disjoint_leaves_relax (n : Node m) :
    ((buildTree E h K n).leaves.map fun n' => n'.relax E h).Pairwise Disjoint := by
  rw [buildTree]
  split_ifs with hne
  · dsimp only
    set M := Vertices.maxCoord ℚ (n.mat E) (n.rhs h)
    set sel := Order.select ((n.mat E).map (Int.cast : ℤ → ℚ)) (Order.order M)
    cases hfind : sel.find? (fun j => decide (M j < (K : ℚ))) with
    | none =>
      simp [BranchTree.leaves]
    | some j =>
      have hj : j ∈ sel := List.mem_of_find?_eq_some hfind
      simp only [BranchTree.leaves, List.map_flatMap, List.flatMap_map]
      refine pairwise_disjoint_flatMap
        (L := List.range (Nat.floor (M j) + 1))
        (f := fun t => (buildTree E h K (n.fix j t)).leaves.map fun n' => n'.relax E h) ?_ ?_
      · intro t _
        have _hdec_t : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) := kernelDim_fix_lt hj t
        exact pairwise_disjoint_leaves_relax (n.fix j t)
      · refine List.nodup_range.imp fun {t₁ t₂} hne' s₁ hs₁ s₂ hs₂ => ?_
        rw [List.mem_map] at hs₁ hs₂
        obtain ⟨n₁, hn₁, rfl⟩ := hs₁
        obtain ⟨n₂, hn₂, rfl⟩ := hs₂
        exact (disjoint_relax_fix n j hne').mono
          (leaf_relax_subset (n.fix j t₁) n₁ hn₁)
          (leaf_relax_subset (n.fix j t₂) n₂ hn₂)
  · simp [BranchTree.leaves]
termination_by kernelDim (n.mat E)

/-- Distinct leaves of `buildTree` have pairwise disjoint integer fibers. -/
theorem pairwise_disjoint_leaves_fiber (n : Node m) :
    ((buildTree E h K n).leaves.map fun n' => n'.fiber E h).Pairwise Disjoint := by
  have hR := pairwise_disjoint_leaves_relax (E := E) (h := h) (K := K) n
  rw [List.pairwise_map] at hR ⊢
  refine hR.imp fun {n₁ n₂} hdisj => ?_
  rw [Set.disjoint_left] at hdisj ⊢
  intro x hx₁ hx₂
  exact hdisj (cast_mem_relax hx₁) (cast_mem_relax hx₂)

theorem pairwise_disjoint_branchLeaves_fiber :
    ((branchLeaves E h K).map fun n' => n'.fiber E h).Pairwise Disjoint :=
  pairwise_disjoint_leaves_fiber (Node.root m)

/-- A branch has at most `kernelDim (n.mat E)` splits. -/
theorem depth_buildTree_le (n : Node m) :
    (buildTree E h K n).depth ≤ kernelDim (n.mat E) := by
  rw [buildTree]
  split_ifs with hne
  · dsimp only
    set M := Vertices.maxCoord ℚ (n.mat E) (n.rhs h)
    set sel := Order.select ((n.mat E).map (Int.cast : ℤ → ℚ)) (Order.order M)
    cases hfind : sel.find? (fun j => decide (M j < (K : ℚ))) with
    | none =>
      simp [BranchTree.depth]
    | some j =>
      have hj : j ∈ sel := List.mem_of_find?_eq_some hfind
      have hdim : kernelDim (augMat E (insert j n.fixed)) + 1 = kernelDim (n.mat E) :=
        kernelDim_insert_add_one hj
      simp only [BranchTree.depth, List.map_map]
      have hle : ((List.range (Nat.floor (M j) + 1)).map
          (BranchTree.depth ∘ fun t => buildTree E h K (n.fix j t))).foldr max 0 ≤
          kernelDim (augMat E (insert j n.fixed)) := by
        refine list_foldr_max_le fun d hd => ?_
        rw [List.mem_map] at hd
        obtain ⟨t, _, rfl⟩ := hd
        have _hdec_t : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) := kernelDim_fix_lt hj t
        exact depth_buildTree_le (n.fix j t)
      omega
  · simp [BranchTree.depth]
termination_by kernelDim (n.mat E)

/-- A branch from the root has at most `dim ker E` splits. -/
theorem depth_rootTree_le : (rootTree E h K).depth ≤ kernelDim E := by
  simpa [rootTree, kernelDim_root] using depth_buildTree_le (E := E) (h := h) (K := K) (Node.root m)

/-- There are at most `K ^ kernelDim (n.mat E)` terminal nodes (counting empty nodes too). -/
theorem terminalCount_buildTree_le (hK : 1 ≤ K) (n : Node m) :
    (buildTree E h K n).terminalCount ≤ K ^ kernelDim (n.mat E) := by
  rw [buildTree]
  split_ifs with hne
  · dsimp only
    set M := Vertices.maxCoord ℚ (n.mat E) (n.rhs h)
    set sel := Order.select ((n.mat E).map (Int.cast : ℤ → ℚ)) (Order.order M)
    cases hfind : sel.find? (fun j => decide (M j < (K : ℚ))) with
    | none =>
      simp only [BranchTree.terminalCount]
      exact Nat.one_le_pow _ _ hK
    | some j =>
      have hj : j ∈ sel := List.mem_of_find?_eq_some hfind
      have hjlt : M j < (K : ℚ) := by simpa using List.find?_some hfind
      have hdim : kernelDim (augMat E (insert j n.fixed)) + 1 = kernelDim (n.mat E) :=
        kernelDim_insert_add_one hj
      simp only [BranchTree.terminalCount, List.map_map]
      have hsum : ((List.range (Nat.floor (M j) + 1)).map
          (BranchTree.terminalCount ∘ fun t => buildTree E h K (n.fix j t))).sum ≤
          (Nat.floor (M j) + 1) * K ^ kernelDim (augMat E (insert j n.fixed)) := by
        have := list_sum_le_length_mul
          (l := (List.range (Nat.floor (M j) + 1)).map
            (BranchTree.terminalCount ∘ fun t => buildTree E h K (n.fix j t)))
          (b := K ^ kernelDim (augMat E (insert j n.fixed))) fun c hc => by
            rw [List.mem_map] at hc
            obtain ⟨t, _, rfl⟩ := hc
            have _hdec_t : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) :=
              kernelDim_fix_lt hj t
            exact terminalCount_buildTree_le hK (n.fix j t)
        simpa [List.length_map, List.length_range] using this
      calc _ ≤ (Nat.floor (M j) + 1) * K ^ kernelDim (augMat E (insert j n.fixed)) := hsum
        _ ≤ K * K ^ kernelDim (augMat E (insert j n.fixed)) :=
          Nat.mul_le_mul_right _ (floor_add_one_le_of_lt hK hjlt)
        _ = K ^ (kernelDim (augMat E (insert j n.fixed)) + 1) := by
          rw [pow_succ, mul_comm]
        _ = K ^ kernelDim (n.mat E) := by rw [hdim]
  · simp only [BranchTree.terminalCount]
    exact Nat.one_le_pow _ _ hK
termination_by kernelDim (n.mat E)

theorem leaves_length_buildTree_le (hK : 1 ≤ K) (n : Node m) :
    (buildTree E h K n).leaves.length ≤ K ^ kernelDim (n.mat E) :=
  (BranchTree.leaves_length_le_terminalCount _).trans (terminalCount_buildTree_le hK n)

/-- There are at most `K ^ (dim ker E)` terminal nodes from the root. -/
theorem branchLeaves_length_le (hK : 1 ≤ K) :
    (branchLeaves E h K).length ≤ K ^ kernelDim E := by
  simpa [branchLeaves, rootTree, kernelDim_root] using
    leaves_length_buildTree_le (E := E) (h := h) hK (Node.root m)

private theorem geom_sum_succ (K d : ℕ) :
    1 + K * ∑ r ∈ Finset.range (d + 1), K ^ r = ∑ r ∈ Finset.range (d + 2), K ^ r := by
  rw [Finset.sum_range_succ' (fun r => K ^ r) (d + 1), Finset.mul_sum]
  simp only [pow_zero, pow_succ', add_comm]

/-- The total number of visited nodes is at most `1 + K + … + K ^ (kernelDim (n.mat E))`. -/
theorem nodeCount_buildTree_le (hK : 1 ≤ K) (n : Node m) :
    (buildTree E h K n).nodeCount ≤ ∑ r ∈ Finset.range (kernelDim (n.mat E) + 1), K ^ r := by
  rw [buildTree]
  split_ifs with hne
  · dsimp only
    set M := Vertices.maxCoord ℚ (n.mat E) (n.rhs h)
    set sel := Order.select ((n.mat E).map (Int.cast : ℤ → ℚ)) (Order.order M)
    cases hfind : sel.find? (fun j => decide (M j < (K : ℚ))) with
    | none =>
      simp only [BranchTree.nodeCount]
      calc 1 = K ^ 0 := (pow_zero K).symm
        _ ≤ ∑ r ∈ Finset.range (kernelDim (n.mat E) + 1), K ^ r :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.succ_pos _))
    | some j =>
      have hj : j ∈ sel := List.mem_of_find?_eq_some hfind
      have hjlt : M j < (K : ℚ) := by simpa using List.find?_some hfind
      have hdim : kernelDim (augMat E (insert j n.fixed)) + 1 = kernelDim (n.mat E) :=
        kernelDim_insert_add_one hj
      simp only [BranchTree.nodeCount, List.map_map]
      have hsum : ((List.range (Nat.floor (M j) + 1)).map
          (BranchTree.nodeCount ∘ fun t => buildTree E h K (n.fix j t))).sum ≤
          (Nat.floor (M j) + 1) *
            ∑ r ∈ Finset.range (kernelDim (augMat E (insert j n.fixed)) + 1), K ^ r := by
        have := list_sum_le_length_mul
          (l := (List.range (Nat.floor (M j) + 1)).map
            (BranchTree.nodeCount ∘ fun t => buildTree E h K (n.fix j t)))
          (b := ∑ r ∈ Finset.range (kernelDim (augMat E (insert j n.fixed)) + 1), K ^ r)
          fun c hc => by
            rw [List.mem_map] at hc
            obtain ⟨t, _, rfl⟩ := hc
            have _hdec_t : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) :=
              kernelDim_fix_lt hj t
            exact nodeCount_buildTree_le hK (n.fix j t)
        simpa [List.length_map, List.length_range] using this
      calc 1 + _ ≤ 1 + (Nat.floor (M j) + 1) *
            ∑ r ∈ Finset.range (kernelDim (augMat E (insert j n.fixed)) + 1), K ^ r :=
          Nat.add_le_add_left hsum 1
        _ ≤ 1 + K * ∑ r ∈ Finset.range (kernelDim (augMat E (insert j n.fixed)) + 1), K ^ r :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (floor_add_one_le_of_lt hK hjlt)) 1
        _ = ∑ r ∈ Finset.range (kernelDim (augMat E (insert j n.fixed)) + 2), K ^ r :=
          geom_sum_succ K _
        _ = ∑ r ∈ Finset.range (kernelDim (n.mat E) + 1), K ^ r := by rw [← hdim]
  · simp only [BranchTree.nodeCount]
    calc 1 = K ^ 0 := (pow_zero K).symm
      _ ≤ ∑ r ∈ Finset.range (kernelDim (n.mat E) + 1), K ^ r :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.succ_pos _))
termination_by kernelDim (n.mat E)

theorem nodeCount_rootTree_le (hK : 1 ≤ K) :
    (rootTree E h K).nodeCount ≤ ∑ r ∈ Finset.range (kernelDim E + 1), K ^ r := by
  simpa [rootTree, kernelDim_root] using
    nodeCount_buildTree_le (E := E) (h := h) hK (Node.root m)

end TreeProperties

/-! ## Appearing matrices and uniform fixed constants -/

section FixedBounds

/-- The finite set of all augmented matrices that can appear in the branching tree of `E`. -/
def appearingMatrices (E : Matrix (Fin k) (Fin m) ℤ) :
    Finset (Matrix (Fin (k + m)) (Fin m) ℤ) :=
  Finset.univ.image (augMat E)

theorem mem_appearingMatrices (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m)) :
    augMat E S ∈ appearingMatrices E :=
  Finset.mem_image_of_mem _ (Finset.mem_univ S)

/-- At most `2 ^ m` augmented matrices can appear. -/
theorem card_appearingMatrices_le (E : Matrix (Fin k) (Fin m) ℤ) :
    (appearingMatrices E).card ≤ 2 ^ m :=
  Finset.card_image_le.trans (by simp)

/-- The bit length of an augmented right-hand side whose fixed values are `< K` exceeds
`inputLen h` by at most a constant depending only on `m` and `K`. -/
theorem inputLen_augRhs_le (h : Fin k → ℤ) (S : Finset (Fin m)) (v : Fin m → ℕ) (K : ℕ)
    (hv : ∀ j ∈ S, v j < K) :
    inputLen (augRhs h S v) ≤ inputLen h + m * (1 + K.size) := by
  have happ := inputLen_append h (fun j => if j ∈ S then (v j : ℤ) else 0)
  have hsum : ∑ j : Fin m, intLen (if j ∈ S then (v j : ℤ) else 0) ≤ m * (1 + K.size) := by
    calc ∑ j : Fin m, intLen (if j ∈ S then (v j : ℤ) else 0)
        ≤ ∑ _j : Fin m, (1 + K.size) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceIte, intLen, Int.natAbs_natCast]
            exact Nat.add_le_add_left (Nat.size_le_size (le_of_lt (hv j hj))) 1
          · simp only [hj, ↓reduceIte, intLen, Int.natAbs_zero, Nat.size_zero, add_zero]
            exact Nat.le_add_right 1 K.size
      _ = m * (1 + K.size) := by simp
  have hlen : inputLen (fun j : Fin m => if j ∈ S then (v j : ℤ) else 0) =
      1 + ∑ j : Fin m, intLen (if j ∈ S then (v j : ℤ) else 0) := rfl
  change inputLen (Fin.append h (fun j => if j ∈ S then (v j : ℤ) else 0)) ≤ _
  omega

/-- One rational bound `B` on all recovery coefficients across all appearing matrices `augMat E S`
and all orders of coordinates. -/
theorem exists_uniform_coef_bound (E : Matrix (Fin k) (Fin m) ℤ) :
    ∃ B : ℚ, 0 ≤ B ∧ ∀ S : Finset (Fin m), ∀ l : List (Fin m), l.Perm (List.finRange m) →
      ∀ P : Order.Recovery ((augMat E S).map (Int.cast : ℤ → ℚ))
        (Order.select ((augMat E S).map (Int.cast : ℤ → ℚ)) l).get,
        ∀ i t, |P.coef i t| ≤ B := by
  have hS : ∀ S : Finset (Fin m),
      ∃ B : ℚ, ∀ l : List (Fin m), l.Perm (List.finRange m) →
        ∀ P : Order.Recovery ((augMat E S).map (Int.cast : ℤ → ℚ))
          (Order.select ((augMat E S).map (Int.cast : ℤ → ℚ)) l).get,
          ∀ i t, |P.coef i t| ≤ B :=
    fun S => Order.exists_coef_bound ((augMat E S).map (Int.cast : ℤ → ℚ))
  choose B hB using hS
  refine ⟨∑ S : Finset (Fin m), max (B S) 0,
    Finset.sum_nonneg fun _ _ => le_max_right _ _,
    fun S l hl P i t => ?_⟩
  calc |P.coef i t| ≤ B S := hB S l hl P i t
    _ ≤ max (B S) 0 := le_max_left _ _
    _ ≤ ∑ S' : Finset (Fin m), max (B S') 0 :=
      Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ S)

/-- One positive integer common denominator `D` divisible by the recovery denominator of every
appearing matrix `augMat E S` and every coordinate order. -/
theorem exists_uniform_den (E : Matrix (Fin k) (Fin m) ℤ) :
    ∃ D : ℕ, 0 < D ∧ ∀ S : Finset (Fin m), ∀ l : List (Fin m), (hl : l.Perm (List.finRange m)) →
      (Order.recovery ((augMat E S).map (Int.cast : ℤ → ℚ))
        (fun i => hl.symm.subset (List.mem_finRange i))).den ∣ D := by
  let denOf (S : Finset (Fin m)) (l : List (Fin m)) : ℕ :=
    if h : ∀ i, i ∈ l then
      (Order.recovery ((augMat E S).map (Int.cast : ℤ → ℚ)) h).den
    else 1
  have hden_pos : ∀ S l, 0 < denOf S l := fun S l => by
    unfold denOf
    split_ifs with h
    · exact Order.Recovery.den_pos _
    · exact Nat.one_pos
  let D : ℕ := ∏ S : Finset (Fin m), ((List.finRange m).permutations.map (denOf S)).prod
  refine ⟨D, ?_, fun S l hl => ?_⟩
  · refine Finset.prod_pos fun S _ => ?_
    refine List.prod_pos fun d hd => ?_
    rw [List.mem_map] at hd
    obtain ⟨l', _, rfl⟩ := hd
    exact hden_pos S l'
  · have hall : ∀ i, i ∈ l := fun i => hl.symm.subset (List.mem_finRange i)
    have h1 : denOf S l ∣ ((List.finRange m).permutations.map (denOf S)).prod :=
      List.dvd_prod (List.mem_map.2 ⟨l, List.mem_permutations.2 hl, rfl⟩)
    have h2 : ((List.finRange m).permutations.map (denOf S)).prod ∣ D :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ S)
    have h3 : (Order.recovery ((augMat E S).map (Int.cast : ℤ → ℚ)) hall).den = denOf S l := by
      simp [denOf, hall]
    rw [h3]
    exact h1.trans h2

end FixedBounds

/-! ## Boundary examples -/

section Examples

/-- Zero columns: no splits, one leaf (the root) when consistent, depth 0. -/
example : (rootTree (0 : Matrix (Fin 1) (Fin 0) ℤ) ![0] 2).leaves = [Node.root 0] ∧
    (rootTree (0 : Matrix (Fin 1) (Fin 0) ℤ) ![0] 2).depth = 0 := by
  have hne : (Vertices.feasible ℚ ((Node.root 0).mat (0 : Matrix (Fin 1) (Fin 0) ℤ))
      ((Node.root 0).rhs ![0])).Nonempty := by
    rw [Vertices.feasible_nonempty_iff]
    refine ⟨Fin.elim0, ?_⟩
    rw [← Node.poly, show (Node.root 0).poly ℚ (0 : Matrix (Fin 1) (Fin 0) ℤ) ![0] =
      Vertices.poly ℚ (augMat (0 : Matrix (Fin 1) (Fin 0) ℤ) ∅) (augRhs ![0] ∅ _) from rfl,
      mem_poly_augMat]
    refine ⟨⟨?_, fun j => Fin.elim0 j⟩, by simp⟩
    funext i; fin_cases i; simp [mulVec, dotProduct]
  have hord : Order.order (Vertices.maxCoord ℚ
      ((Node.root 0).mat (0 : Matrix (Fin 1) (Fin 0) ℤ)) ((Node.root 0).rhs ![0])) = [] :=
    List.eq_nil_of_length_eq_zero (by simp [Order.order])
  have hsel : Order.select (((Node.root 0).mat (0 : Matrix (Fin 1) (Fin 0) ℤ)).map (Int.cast : ℤ → ℚ))
      (Order.order (Vertices.maxCoord ℚ
        ((Node.root 0).mat (0 : Matrix (Fin 1) (Fin 0) ℤ)) ((Node.root 0).rhs ![0]))) = [] := by
    rw [hord]; rfl
  rw [rootTree, buildTree]
  simp only [hne, ↓reduceIte]
  rw [hsel]
  simp [BranchTree.leaves, BranchTree.depth]

/-- Inconsistent system `x₀ + x₁ = -1`: relaxation is empty, so `branchLeaves = []`. -/
example : branchLeaves !![(1 : ℤ), 1] ![-1] 2 = [] := by
  have hempty : ¬ (Vertices.feasible ℚ ((Node.root 2).mat !![(1 : ℤ), 1])
      ((Node.root 2).rhs ![-1])).Nonempty := by
    rw [← Vertices.relax_nonempty_iff]
    rintro ⟨x, hx⟩
    have hx' : x ∈ relax !![(1 : ℤ), 1] ![-1] := by
      rw [← relax_root]
      exact hx
    have h0 := congrFun hx'.1 0
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h0
    have := hx'.2 0
    have := hx'.2 1
    linarith
  rw [branchLeaves, rootTree, buildTree]
  simp [hempty, BranchTree.leaves]

/-- Dimension drop on a zero-width coordinate (`flat`: `x₀ + x₁ = 0`, `x₂ + x₃ = 3`):
fixing `x₀` lowers `kernelDim` from `2` to `1`. -/
example : kernelDim (augMat Vertices.flat {0}) + 1 = kernelDim (augMat Vertices.flat ∅) := by
  refine finrank_kernel_insert_add_one Vertices.flat ∅ ?_
  intro h
  have hv : (![1, -1, 0, 0] : Fin 4 → ℚ) ∈
      Order.kernel ((augMat Vertices.flat ∅).map (Int.cast : ℤ → ℚ)) := by
    rw [mem_kernel_augMat]
    refine ⟨?_, by simp⟩
    rw [Order.mem_kernel]
    funext i
    fin_cases i <;> simp [Vertices.flat, mulVec, dotProduct, Fin.sum_univ_four]
  have := LinearMap.congr_fun h ⟨_, hv⟩
  simp at this

/-- Paper's Figure 4.2: `x₀ + x₁ + 2x₂ = 5`, `x₂ + x₃ = 2`.
Splitting on `x₂ ∈ {0, 1, 2}` partitions the fiber into three disjoint slices and lowers the
kernel dimension by `1`. -/
def figMat : Matrix (Fin 2) (Fin 4) ℤ := !![1, 1, 2, 0; 0, 0, 1, 1]

example :
    fiber figMat ![5, 2] =
      ⋃ t ∈ Finset.range 3, ((Node.root 4).fix 2 t).fiber figMat ![5, 2] ∧
    (((List.range 3).map fun t => ((Node.root 4).fix 2 t).fiber figMat ![5, 2]).Pairwise Disjoint) ∧
    kernelDim (augMat figMat {2}) + 1 = kernelDim (augMat figMat ∅) := by
  refine ⟨?_, pairwise_disjoint_fix_fiber (Node.root 4) 2 2, ?_⟩
  · rw [← fiber_root figMat ![5, 2]]
    refine fiber_eq_biUnion_fix (by simp [Node.root]) fun x hx => ?_
    rw [fiber_root] at hx
    have h1 := congrFun hx 1
    simp [figMat, mulVec, dotProduct, Fin.sum_univ_four] at h1
    omega
  · refine finrank_kernel_insert_add_one figMat ∅ ?_
    intro h
    have hv : (![-2, 0, 1, -1] : Fin 4 → ℚ) ∈
        Order.kernel ((augMat figMat ∅).map (Int.cast : ℤ → ℚ)) := by
      rw [mem_kernel_augMat]
      refine ⟨?_, by simp⟩
      rw [Order.mem_kernel]
      funext i
      fin_cases i <;> simp [figMat, mulVec, dotProduct, Fin.sum_univ_four]
    have := LinearMap.congr_fun h ⟨_, hv⟩
    simp at this

end Examples

end Branches

end LinearFiber
