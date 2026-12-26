module

public import LinearFiber.Core
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Vertices and coordinate maxima of a polyhedron in the nonnegative orthant

For an integer matrix `G` with `k` rows and `m` columns and an integer right-hand side `g`,
`poly K G g` is the polyhedron `Q = {x ∈ K^m : G x = g, x ≥ 0}` over an ordered field `K`.
Over `ℝ` it is the relaxation `relax G g` of the common definitions.

The candidate list depends on `G` only.

* `bases G` is the finite set of column subsets `B` whose columns are linearly independent
  (`mem_bases_iff`). Rows of `G` may be dependent: no row rank assumption is made.
* `vertexMap K G B` is a rational matrix `T` (a left inverse of the columns `B`, padded with zero
  rows outside `B`): with `N = P Gᵀ G P + (1 - P)` for the coordinate projection `P` onto `B`,
  `T = N⁻¹ P Gᵀ`. The candidate of `B` is `cand K G g B = T g`. It vanishes outside `B`
  (`cand_apply_of_not_mem`) and equals every solution of `G x = g` supported in `B`
  (`cand_eq_of_support`), even when `G x = g` has redundant rows. When the equations restricted to
  `B` are inconsistent the candidate is a least-squares point that the feasibility test rejects.
* `feasible K G g` is the finite set of candidates lying in `Q`.

Main results, for every ordered field `K`:

* `extremePoints_eq` : the feasible candidates are exactly the vertices of `Q`.
* `feasible_nonempty_iff` : `Q` is nonempty exactly when some candidate is feasible. No boundedness
  is needed, since `Q` lies in the orthant.
* `exists_feasible_ge` : a linear objective that is bounded above on the recession directions of
  `Q` is maximized on the feasible candidates.
* `isGreatest_maxCoord` : on a nonempty `Q` with every coordinate bounded above, the coordinate
  maximum `maxCoord K G g i` is attained by a feasible candidate.

Over `ℚ` everything is computable from `G` and `g`, and `relax_isGreatest_maxCoord` transfers the
rational maxima to the real relaxation `relax G g` of a bounded system.
-/

@[expose] public section

open Matrix

namespace LinearFiber

namespace Vertices

variable {k m : ℕ}

section Field

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The matrix `G` with entries in `K`. -/
def cmat (G : Matrix (Fin k) (Fin m) ℤ) : Matrix (Fin k) (Fin m) K := G.map (Int.cast : ℤ → K)

/-- The right-hand side `g` with entries in `K`. -/
def cvec (g : Fin k → ℤ) : Fin k → K := fun i => (g i : K)

/-- The polyhedron `Q = {x ∈ K^m : G x = g, x ≥ 0}`. -/
def poly (G : Matrix (Fin k) (Fin m) ℤ) (g : Fin k → ℤ) : Set (Fin m → K) :=
  {x | G.map (Int.cast : ℤ → K) *ᵥ x = (fun i => (g i : K)) ∧ ∀ j, 0 ≤ x j}

/-- Over `ℝ` the polyhedron is the relaxation of the common definitions. -/
theorem poly_real (G : Matrix (Fin k) (Fin m) ℤ) (g : Fin k → ℤ) : poly ℝ G g = relax G g := rfl

instance (G : Matrix (Fin k) (Fin m) ℤ) (g : Fin k → ℤ) : DecidablePred (· ∈ poly K G g) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The coordinate projection onto `B`. -/
def proj (B : Finset (Fin m)) : Matrix (Fin m) (Fin m) K :=
  diagonal fun j => if j ∈ B then 1 else 0

/-- The square matrix `N = P Gᵀ G P + (1 - P)`, invertible exactly when the columns `B` of `G` are
independent. -/
def normalMat (G : Matrix (Fin k) (Fin m) ℤ) (B : Finset (Fin m)) : Matrix (Fin m) (Fin m) K :=
  proj K B * (cmat K G)ᵀ * cmat K G * proj K B + (1 - proj K B)

/-- The candidate map `T = N⁻¹ P Gᵀ`, written with the adjugate so that it is computable over
`ℚ`. -/
def vertexMap (G : Matrix (Fin k) (Fin m) ℤ) (B : Finset (Fin m)) : Matrix (Fin m) (Fin k) K :=
  ((normalMat K G B).det⁻¹ • (normalMat K G B).adjugate) * (proj K B * (cmat K G)ᵀ)

/-- The candidate `T g` of the column subset `B`. -/
def cand (G : Matrix (Fin k) (Fin m) ℤ) (g : Fin k → ℤ) (B : Finset (Fin m)) : Fin m → K :=
  vertexMap K G B *ᵥ cvec K g

end Field

/-- The column subsets of `G` with independent columns, decided over `ℚ`. This finite set depends
on `G` only. -/
def bases (G : Matrix (Fin k) (Fin m) ℤ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun B => (normalMat ℚ G B).det ≠ 0

/-- The fixed list of rational candidate maps. -/
def vertexMaps (G : Matrix (Fin k) (Fin m) ℤ) : Finset (Matrix (Fin m) (Fin k) ℚ) :=
  (bases G).image (vertexMap ℚ G)

theorem card_vertexMaps_le (G : Matrix (Fin k) (Fin m) ℤ) : (vertexMaps G).card ≤ 2 ^ m :=
  Finset.card_image_le.trans <| (Finset.card_filter_le _ _).trans <| by simp

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The feasible candidates: the candidates of all bases that lie in `Q`. -/
def feasible (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : Matrix (Fin k) (Fin m) ℤ) (g : Fin k → ℤ) : Finset (Fin m → K) :=
  ((bases G).image (cand K G g)).filter (· ∈ poly K G g)

variable {G : Matrix (Fin k) (Fin m) ℤ} {g : Fin k → ℤ}

omit [IsStrictOrderedRing K] in
theorem mem_poly {x : Fin m → K} :
    x ∈ poly K G g ↔ cmat K G *ᵥ x = cvec K g ∧ ∀ j, 0 ≤ x j := Iff.rfl

theorem mem_feasible {c : Fin m → K} :
    c ∈ feasible K G g ↔ (∃ B ∈ bases G, cand K G g B = c) ∧ c ∈ poly K G g := by
  simp [feasible]

theorem vertexMaps_apply (B : Finset (Fin m)) :
    cand ℚ G g B = vertexMap ℚ G B *ᵥ cvec ℚ g := rfl

/-! ### Algebra of the normal matrix -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem proj_mulVec (B : Finset (Fin m)) (x : Fin m → K) (j : Fin m) :
    (proj K B *ᵥ x) j = if j ∈ B then x j else 0 := by
  simp [proj, mulVec_diagonal]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem proj_mulVec_of_support {B : Finset (Fin m)} {x : Fin m → K} (hx : ∀ j ∉ B, x j = 0) :
    proj K B *ᵥ x = x := by
  funext j
  rw [proj_mulVec]
  split_ifs with h
  · rfl
  · exact (hx j h).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem normalMat_mulVec (B : Finset (Fin m)) (x : Fin m → K) :
    normalMat K G B *ᵥ x =
      proj K B *ᵥ ((cmat K G)ᵀ *ᵥ (cmat K G *ᵥ (proj K B *ᵥ x))) + (x - proj K B *ᵥ x) := by
  rw [normalMat, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem normalMat_mulVec_apply_of_not_mem {B : Finset (Fin m)} (x : Fin m → K) {j : Fin m}
    (hj : j ∉ B) : (normalMat K G B *ᵥ x) j = x j := by
  rw [normalMat_mulVec, Pi.add_apply, Pi.sub_apply, proj_mulVec, proj_mulVec]
  simp [hj]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem normalMat_mulVec_of_support {B : Finset (Fin m)} {x : Fin m → K}
    (hx : ∀ j ∉ B, x j = 0) :
    normalMat K G B *ᵥ x = proj K B *ᵥ ((cmat K G)ᵀ *ᵥ (cmat K G *ᵥ x)) := by
  rw [normalMat_mulVec, proj_mulVec_of_support hx, sub_self, add_zero]

/-- The determinant of the normal matrix does not depend on the field. -/
theorem normalMat_map (B : Finset (Fin m)) :
    (normalMat ℚ G B).map (Rat.castHom K) = normalMat K G B := by
  have hG : (cmat ℚ G).map (Rat.castHom K) = cmat K G := by
    ext i j; simp [cmat]
  have hP : (proj ℚ B).map (Rat.castHom K) = proj K B := by
    ext i j
    by_cases h : i = j
    · subst h; by_cases hi : i ∈ B <;> simp [proj, hi]
    · simp [proj, diagonal_apply_ne _ h]
  rw [normalMat, normalMat, Matrix.map_add _ (map_add _), Matrix.map_sub _ (map_sub _),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
    transpose_map, hG, hP]

theorem det_normalMat_ne_zero_iff (B : Finset (Fin m)) :
    (normalMat K G B).det ≠ 0 ↔ (normalMat ℚ G B).det ≠ 0 := by
  rw [← normalMat_map (K := K), ← RingHom.mapMatrix_apply, ← RingHom.map_det, ne_eq, ne_eq,
    map_eq_zero_iff _ (Rat.castHom K).injective]

theorem mem_bases_iff_det {B : Finset (Fin m)} : B ∈ bases G ↔ (normalMat K G B).det ≠ 0 := by
  simp [bases, det_normalMat_ne_zero_iff (K := K)]

/-- A vanishing determinant gives a nonzero kernel vector supported in `B`. -/
theorem exists_kernel_of_det_eq_zero {B : Finset (Fin m)} (h : (normalMat K G B).det = 0) :
    ∃ v : Fin m → K, v ≠ 0 ∧ cmat K G *ᵥ v = 0 ∧ ∀ j ∉ B, v j = 0 := by
  obtain ⟨w, hw0, hw⟩ := (exists_mulVec_eq_zero_iff (M := normalMat K G B)).2 h
  have hsupp : ∀ j ∉ B, w j = 0 := fun j hj => by
    have := congrFun hw j
    rwa [normalMat_mulVec_apply_of_not_mem w hj] at this
  refine ⟨w, hw0, ?_, hsupp⟩
  rw [normalMat_mulVec_of_support hsupp] at hw
  have h1 : w ⬝ᵥ (proj K B *ᵥ ((cmat K G)ᵀ *ᵥ (cmat K G *ᵥ w))) = 0 := by rw [hw, dotProduct_zero]
  have h2 : w ⬝ᵥ (proj K B *ᵥ ((cmat K G)ᵀ *ᵥ (cmat K G *ᵥ w))) =
      (cmat K G *ᵥ w) ⬝ᵥ (cmat K G *ᵥ w) := by
    have hwP : w ᵥ* proj K B = w := by
      funext j
      rw [proj, vecMul_diagonal]
      by_cases hj : j ∈ B
      · simp [hj]
      · simp [hj, hsupp j hj]
    rw [dotProduct_mulVec, hwP, dotProduct_mulVec, vecMul_transpose]
  rw [h2] at h1
  exact dotProduct_self_eq_zero.1 h1

/-- Bases are exactly the subsets of independent columns: no nonzero solution of `G v = 0` is
supported in `B`. -/
theorem mem_bases_iff {B : Finset (Fin m)} :
    B ∈ bases G ↔ ∀ v : Fin m → K, cmat K G *ᵥ v = 0 → (∀ j ∉ B, v j = 0) → v = 0 := by
  rw [mem_bases_iff_det (K := K)]
  constructor
  · intro hdet v hv hsupp
    by_contra hne
    apply hdet
    refine (exists_mulVec_eq_zero_iff (M := normalMat K G B)).1 ⟨v, hne, ?_⟩
    rw [normalMat_mulVec_of_support hsupp, hv, mulVec_zero, mulVec_zero]
  · intro h hdet
    obtain ⟨v, hv0, hv, hsupp⟩ := exists_kernel_of_det_eq_zero hdet
    exact hv0 (h v hv hsupp)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem vertexMap_eq_inv (B : Finset (Fin m)) :
    vertexMap K G B = (normalMat K G B)⁻¹ * (proj K B * (cmat K G)ᵀ) := by
  rw [vertexMap, inv_def, Ring.inverse_eq_inv]

theorem normalMat_mulVec_cand {B : Finset (Fin m)} (hB : B ∈ bases G) :
    normalMat K G B *ᵥ cand K G g B = proj K B *ᵥ ((cmat K G)ᵀ *ᵥ cvec K g) := by
  have hu : IsUnit (normalMat K G B).det := isUnit_iff_ne_zero.2 ((mem_bases_iff_det).1 hB)
  rw [cand, vertexMap_eq_inv, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
    Matrix.one_mul, ← mulVec_mulVec]

/-- The candidate vanishes outside its basis. -/
theorem cand_apply_of_not_mem {B : Finset (Fin m)} (hB : B ∈ bases G) {j : Fin m} (hj : j ∉ B) :
    cand K G g B j = 0 := by
  have := congrFun (normalMat_mulVec_cand (K := K) (g := g) hB) j
  rw [normalMat_mulVec_apply_of_not_mem _ hj, proj_mulVec] at this
  simpa [hj] using this

/-- Every solution of `G x = g` supported in a basis is its candidate. Redundant rows of `G` are
allowed. -/
theorem cand_eq_of_support {B : Finset (Fin m)} (hB : B ∈ bases G) {x : Fin m → K}
    (hx : cmat K G *ᵥ x = cvec K g) (hsupp : ∀ j ∉ B, x j = 0) : cand K G g B = x := by
  have hu : IsUnit (normalMat K G B).det := isUnit_iff_ne_zero.2 ((mem_bases_iff_det).1 hB)
  have hN : normalMat K G B *ᵥ x = proj K B *ᵥ ((cmat K G)ᵀ *ᵥ cvec K g) := by
    rw [normalMat_mulVec_of_support hsupp, hx]
  rw [cand, vertexMap_eq_inv, ← mulVec_mulVec, ← mulVec_mulVec, ← hN, mulVec_mulVec,
    nonsing_inv_mul _ hu, one_mulVec]

/-! ### Moving inside the polyhedron -/

/-- The support of a vector. -/
def supp (x : Fin m → K) : Finset (Fin m) := Finset.univ.filter fun j => x j ≠ 0

omit [IsStrictOrderedRing K] in
theorem not_mem_supp {x : Fin m → K} {j : Fin m} : j ∉ supp x ↔ x j = 0 := by
  simp [supp]

omit [IsStrictOrderedRing K] in
theorem add_smul_mem_poly {x d : Fin m → K} (hx : x ∈ poly K G g) (hd : cmat K G *ᵥ d = 0)
    {s : K} (hs : ∀ j, 0 ≤ x j + s * d j) : x + s • d ∈ poly K G g := by
  refine ⟨?_, fun j => by simpa using hs j⟩
  change cmat K G *ᵥ (x + s • d) = cvec K g
  rw [mulVec_add, mulVec_smul, hd, smul_zero, add_zero]
  exact hx.1

/-- Moving from `x` along a direction `d` of the kernel supported in the support of `x` and having
a negative coordinate: all steps up to some `t > 0` stay in `Q`, and the step `t` creates a new
zero coordinate. -/
theorem exists_step {x d : Fin m → K} (hx : x ∈ poly K G g) (hd : cmat K G *ᵥ d = 0)
    (hsupp : ∀ j, x j = 0 → d j = 0) (hneg : ∃ j, d j < 0) :
    ∃ t : K, 0 < t ∧ (∀ s, 0 ≤ s → s ≤ t → x + s • d ∈ poly K G g) ∧
      ∃ j, x j ≠ 0 ∧ (x + t • d) j = 0 := by
  classical
  set S := Finset.univ.filter fun j => d j < 0
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := hneg
    exact ⟨j, by simp [S, hj]⟩
  obtain ⟨j₀, hj₀S, hmin⟩ := S.exists_min_image (fun j => x j / -d j) hS
  have hd₀ : d j₀ < 0 := by simpa [S] using hj₀S
  have hx₀ : x j₀ ≠ 0 := fun h => hd₀.ne (hsupp j₀ h)
  have hxpos : 0 < x j₀ := lt_of_le_of_ne (hx.2 j₀) (Ne.symm hx₀)
  have hnd : 0 < -d j₀ := neg_pos.2 hd₀
  refine ⟨x j₀ / -d j₀, div_pos hxpos hnd, fun s hs0 hst => ?_, j₀, hx₀, ?_⟩
  · refine add_smul_mem_poly hx hd fun j => ?_
    by_cases hj : d j < 0
    · have hjS : j ∈ S := by simp [S, hj]
      have h1 : s ≤ x j / -d j := hst.trans (hmin j hjS)
      have h2 : s * -d j ≤ x j := (le_div_iff₀ (neg_pos.2 hj)).1 h1
      linarith
    · have := mul_nonneg hs0 (not_lt.1 hj)
      linarith [hx.2 j]
  · show x j₀ + x j₀ / -d j₀ * d j₀ = 0
    rw [div_neg, neg_mul, div_mul_cancel₀ _ hd₀.ne]
    ring

/-- From `x`, a small step along a kernel direction supported in the support of `x` stays in `Q`.
-/
theorem exists_pos_step {x d : Fin m → K} (hx : x ∈ poly K G g) (hd : cmat K G *ᵥ d = 0)
    (hsupp : ∀ j, x j = 0 → d j = 0) : ∃ t : K, 0 < t ∧ x + t • d ∈ poly K G g := by
  by_cases hneg : ∃ j, d j < 0
  · obtain ⟨t, ht, hmem, -⟩ := exists_step hx hd hsupp hneg
    exact ⟨t, ht, hmem t ht.le le_rfl⟩
  · push Not at hneg
    refine ⟨1, one_pos, add_smul_mem_poly hx hd fun j => ?_⟩
    linarith [hx.2 j, hneg j]

/-! ### Vertices -/

/-- Each feasible candidate is a vertex of `Q`. -/
theorem mem_extremePoints_of_mem_feasible {c : Fin m → K} (hc : c ∈ feasible K G g) :
    c ∈ (poly K G g).extremePoints K := by
  obtain ⟨⟨B, hB, rfl⟩, hmem⟩ := mem_feasible.1 hc
  refine mem_extremePoints.2 ⟨hmem, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
  obtain ⟨a, b, ha, hb, -, hab⟩ := hseg
  have hzero : ∀ j ∉ B, x₁ j = 0 ∧ x₂ j = 0 := fun j hj => by
    have h := congrFun hab j
    rw [cand_apply_of_not_mem hB hj] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    have h1 := mul_nonneg ha.le (hx₁.2 j)
    have h2 := mul_nonneg hb.le (hx₂.2 j)
    constructor
    · exact (mul_eq_zero.1 (by linarith : a * x₁ j = 0)).resolve_left ha.ne'
    · exact (mul_eq_zero.1 (by linarith : b * x₂ j = 0)).resolve_left hb.ne'
  exact ⟨(cand_eq_of_support hB hx₁.1 fun j hj => (hzero j hj).1).symm,
    (cand_eq_of_support hB hx₂.1 fun j hj => (hzero j hj).2).symm⟩

/-- The support of a vertex is a basis. -/
theorem supp_mem_bases_of_mem_extremePoints {x : Fin m → K}
    (hx : x ∈ (poly K G g).extremePoints K) : supp x ∈ bases G := by
  rw [mem_bases_iff (K := K)]
  intro v hv hsupp
  have hmem := (mem_extremePoints.1 hx).1
  have hs : ∀ j, x j = 0 → v j = 0 := fun j h => hsupp j (not_mem_supp.2 h)
  have hs' : ∀ j, x j = 0 → (-v) j = 0 := fun j h => by simp [hs j h]
  have hv' : cmat K G *ᵥ (-v) = 0 := by rw [mulVec_neg, hv, neg_zero]
  obtain ⟨t₁, ht₁, h₁⟩ := exists_pos_step hmem hv hs
  obtain ⟨t₂, ht₂, h₂⟩ := exists_pos_step hmem hv' hs'
  -- Shrink both steps to `t = min t₁ t₂` using convexity of the segment from `x`.
  set t := min t₁ t₂
  have ht : 0 < t := lt_min ht₁ ht₂
  have shrink : ∀ {d : Fin m → K} {t' : K}, cmat K G *ᵥ d = 0 → 0 < t' → t ≤ t' →
      x + t' • d ∈ poly K G g → x + t • d ∈ poly K G g := fun {d t'} hGd ht' hle hmem' => by
    refine add_smul_mem_poly hmem hGd fun j => ?_
    · have hxj := hmem.2 j
      have hyj := hmem'.2 j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hyj
      -- `x j + t d j` is a convex combination of `x j` and `x j + t' d j`.
      have hθ : 0 ≤ t / t' := div_nonneg ht.le ht'.le
      have hθ1 : t / t' ≤ 1 := (div_le_one ht').2 hle
      have : x j + t * d j = (1 - t / t') * x j + (t / t') * (x j + t' * d j) := by
        field_simp; ring
      rw [this]
      exact add_nonneg (mul_nonneg (by linarith) hxj) (mul_nonneg hθ hyj)
  have hy₁ := shrink hv ht₁ (min_le_left _ _) h₁
  have hy₂ := shrink hv' ht₂ (min_le_right _ _) h₂
  have hseg : x ∈ openSegment K (x + t • v) (x + t • -v) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      funext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring⟩
  have heq := ((mem_extremePoints.1 hx).2 _ hy₁ _ hy₂ hseg).1
  have : t • v = 0 := by simpa using heq
  exact (smul_eq_zero.1 this).resolve_left ht.ne'

/-- Each vertex of `Q` is a feasible candidate. -/
theorem mem_feasible_of_mem_extremePoints {x : Fin m → K}
    (hx : x ∈ (poly K G g).extremePoints K) : x ∈ feasible K G g := by
  have hmem := (mem_extremePoints.1 hx).1
  have hB := supp_mem_bases_of_mem_extremePoints hx
  exact mem_feasible.2 ⟨⟨_, hB, cand_eq_of_support hB hmem.1 fun j hj => not_mem_supp.1 hj⟩, hmem⟩

/-- The feasible candidates are exactly the vertices of `Q`. -/
theorem extremePoints_eq : (poly K G g).extremePoints K = ↑(feasible K G g) := by
  ext x
  exact ⟨mem_feasible_of_mem_extremePoints, mem_extremePoints_of_mem_feasible⟩

/-! ### Optimization over the candidates -/

/-- A linear objective `a` that is bounded above on the recession directions `{v ≥ 0, G v = 0}` is
at least as large at some feasible candidate as at any given point of `Q`. -/
theorem exists_feasible_ge (a : Fin m → K)
    (ha : ∀ v : Fin m → K, cmat K G *ᵥ v = 0 → (∀ j, 0 ≤ v j) → a ⬝ᵥ v ≤ 0)
    {x : Fin m → K} (hx : x ∈ poly K G g) : ∃ c ∈ feasible K G g, a ⬝ᵥ x ≤ a ⬝ᵥ c := by
  induction hn : (supp x).card using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hB : supp x ∈ bases G
  · refine ⟨x, mem_feasible.2 ⟨⟨_, hB, ?_⟩, hx⟩, le_rfl⟩
    exact cand_eq_of_support hB hx.1 fun j hj => not_mem_supp.1 hj
  · have hdet : (normalMat K G (supp x)).det = 0 := by
      by_contra h
      exact hB ((mem_bases_iff_det (K := K)).2 h)
    obtain ⟨v, hv0, hv, hvs⟩ := exists_kernel_of_det_eq_zero hdet
    -- A direction in the kernel with a negative coordinate that does not decrease `a`.
    obtain ⟨d, hd, hds, hda, hdneg⟩ : ∃ d : Fin m → K, cmat K G *ᵥ d = 0 ∧
        (∀ j, x j = 0 → d j = 0) ∧ 0 ≤ a ⬝ᵥ d ∧ ∃ j, d j < 0 := by
      have hvs' : ∀ j, x j = 0 → v j = 0 := fun j h => hvs j (not_mem_supp.2 h)
      have hnv : cmat K G *ᵥ (-v) = 0 := by rw [mulVec_neg, hv, neg_zero]
      have hnvs : ∀ j, x j = 0 → (-v) j = 0 := fun j h => by simp [hvs' j h]
      have negOf : ∀ w : Fin m → K, cmat K G *ᵥ w = 0 → 0 < a ⬝ᵥ w → ∃ j, w j < 0 :=
        fun w hw hpos => by
          by_contra hcon
          push Not at hcon
          exact absurd (ha w hw hcon) (not_le.2 hpos)
      rcases lt_trichotomy (a ⬝ᵥ v) 0 with hlt | heq | hgt
      · refine ⟨-v, hnv, hnvs, by rw [dotProduct_neg]; linarith, negOf _ hnv ?_⟩
        rw [dotProduct_neg]; linarith
      · by_cases hneg : ∃ j, v j < 0
        · exact ⟨v, hv, hvs', heq.ge, hneg⟩
        · push Not at hneg
          obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
            by_contra h; push Not at h; exact hv0 (funext h)
          refine ⟨-v, hnv, hnvs, by rw [dotProduct_neg, heq, neg_zero], j, ?_⟩
          simpa using lt_of_le_of_ne (hneg j) (Ne.symm hj)
      · exact ⟨v, hv, hvs', hgt.le, negOf _ hv hgt⟩
    obtain ⟨t, ht, hmem, j₀, hj₀, hz⟩ := exists_step hx hd hds hdneg
    have hx' := hmem t ht.le le_rfl
    have hsub : supp (x + t • d) ⊂ supp x := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun h => ?_⟩
      · rw [supp, Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, fun hxj => hj.2 ?_⟩
        simp [hxj, hds j hxj]
      · have : j₀ ∈ supp (x + t • d) := by rw [h]; simpa [supp] using hj₀
        exact (not_mem_supp.2 hz) this
    obtain ⟨c, hc, hle⟩ := ih _ (hn ▸ Finset.card_lt_card hsub) hx' rfl
    refine ⟨c, hc, le_trans ?_ hle⟩
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have := mul_nonneg ht.le hda
    linarith

/-- `Q` is nonempty exactly when some candidate is feasible. No boundedness is needed. -/
theorem feasible_nonempty_iff : (feasible K G g).Nonempty ↔ (poly K G g).Nonempty := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, (mem_feasible.1 hc).2⟩
  · rintro ⟨x, hx⟩
    obtain ⟨c, hc, -⟩ := exists_feasible_ge 0 (fun v _ _ => by simp) hx
    exact ⟨c, hc⟩

theorem poly_eq_empty_iff : poly K G g = ∅ ↔ feasible K G g = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← Finset.not_nonempty_iff_eq_empty, feasible_nonempty_iff]

/-- On a nonempty `Q` whose coordinates are bounded above, `Q` has no nonzero recession
direction. -/
theorem recession_eq_zero {x₀ : Fin m → K} (hx₀ : x₀ ∈ poly K G g)
    (hb : ∀ j, BddAbove ((fun x : Fin m → K => x j) '' poly K G g)) (v : Fin m → K)
    (hv : cmat K G *ᵥ v = 0) (hnn : ∀ j, 0 ≤ v j) : v = 0 := by
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  have hpos : 0 < v j := lt_of_le_of_ne (hnn j) (Ne.symm hj)
  obtain ⟨R, hR⟩ := hb j
  set s := max 0 ((R - x₀ j) / v j) + 1
  have hs0 : 0 ≤ s := by positivity
  have hmem : x₀ + s • v ∈ poly K G g :=
    add_smul_mem_poly hx₀ hv fun i => add_nonneg (hx₀.2 i) (mul_nonneg hs0 (hnn i))
  have hle : x₀ j + s * v j ≤ R := by
    simpa using hR ⟨_, hmem, rfl⟩
  have h1 : (R - x₀ j) / v j + 1 ≤ s := by
    simp only [s]; linarith [le_max_right (0 : K) ((R - x₀ j) / v j)]
  have h2 : ((R - x₀ j) / v j + 1) * v j ≤ s * v j := mul_le_mul_of_nonneg_right h1 hpos.le
  have h3 : ((R - x₀ j) / v j + 1) * v j = R - x₀ j + v j := by field_simp
  linarith

open Classical in
/-- The largest `i`-th coordinate among the feasible candidates (`0` if there is none). -/
noncomputable def maxCoord (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : Matrix (Fin k) (Fin m) ℤ) (g : Fin k → ℤ) (i : Fin m) : K :=
  if h : (feasible K G g).Nonempty then (feasible K G g).sup' h fun c => c i else 0

theorem exists_feasible_maxCoord (hne : (poly K G g).Nonempty) (i : Fin m) :
    ∃ c ∈ feasible K G g, c i = maxCoord K G g i := by
  have h := feasible_nonempty_iff.2 hne
  obtain ⟨c, hc, hci⟩ := Finset.exists_mem_eq_sup' h fun c => c i
  exact ⟨c, hc, by simp [maxCoord, h, hci]⟩

theorem le_maxCoord {c : Fin m → K} (hc : c ∈ feasible K G g) (i : Fin m) :
    c i ≤ maxCoord K G g i := by
  have h : (feasible K G g).Nonempty := ⟨c, hc⟩
  simp only [maxCoord, h, dite_true]
  exact Finset.le_sup' (fun c => c i) hc

/-- On a nonempty `Q` whose coordinates are bounded above, the maximum of each coordinate exists
and is attained by a feasible candidate. -/
theorem isGreatest_maxCoord (hne : (poly K G g).Nonempty)
    (hb : ∀ j, BddAbove ((fun x : Fin m → K => x j) '' poly K G g)) (i : Fin m) :
    IsGreatest ((fun x : Fin m → K => x i) '' poly K G g) (maxCoord K G g i) := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc, hci⟩ := exists_feasible_maxCoord ⟨x₀, hx₀⟩ i
    exact ⟨c, (mem_feasible.1 hc).2, hci⟩
  · rintro _ ⟨x, hx, rfl⟩
    have ha : ∀ v : Fin m → K, cmat K G *ᵥ v = 0 → (∀ j, 0 ≤ v j) →
        Pi.single i 1 ⬝ᵥ v ≤ 0 := fun v hv hnn => by
      rw [recession_eq_zero hx₀ hb v hv hnn, dotProduct_zero]
    obtain ⟨c, hc, hle⟩ := exists_feasible_ge (Pi.single i 1) ha hx
    simp only [single_dotProduct, one_mul] at hle
    exact hle.trans (le_maxCoord hc i)

end Field

/-! ### Rational candidates and the real relaxation -/

section Cast

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {G : Matrix (Fin k) (Fin m) ℤ} {g : Fin k → ℤ}

theorem cmat_map : (cmat ℚ G).map (Rat.castHom K) = cmat K G := by
  ext i j; simp [cmat]

theorem vertexMap_map (B : Finset (Fin m)) :
    (vertexMap ℚ G B).map (Rat.castHom K) = vertexMap K G B := by
  have hP : (proj ℚ B).map (Rat.castHom K) = proj K B := by
    ext i j
    by_cases h : i = j
    · subst h; by_cases hi : i ∈ B <;> simp [proj, hi]
    · simp [proj, diagonal_apply_ne _ h]
  have hN := normalMat_map (K := K) (G := G) B
  rw [vertexMap, vertexMap, Matrix.map_mul, Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul _),
    transpose_map, cmat_map, hP, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
    RingHom.mapMatrix_apply, hN, map_inv₀, RingHom.map_det, RingHom.mapMatrix_apply, hN]

/-- Rational candidates computed once give the candidates over every ordered field. -/
theorem cand_cast (B : Finset (Fin m)) :
    cand K G g B = fun j => ((cand ℚ G g B j : ℚ) : K) := by
  funext j
  have := RingHom.map_mulVec (Rat.castHom K) (vertexMap ℚ G B) (cvec ℚ g) j
  rw [vertexMap_map] at this
  rw [cand, cand]
  simp only [eq_ratCast] at this
  rw [this]
  congr 1
  funext i
  simp [cvec]

theorem cast_mem_poly_iff {c : Fin m → ℚ} :
    (fun j => (c j : K)) ∈ poly K G g ↔ c ∈ poly ℚ G g := by
  have key : cmat K G *ᵥ (fun j => (c j : K)) = fun i => ((cmat ℚ G *ᵥ c) i : K) := by
    funext i
    have := RingHom.map_mulVec (Rat.castHom K) (cmat ℚ G) c i
    rw [cmat_map] at this
    simpa [Function.comp_def] using this.symm
  have hg : cvec K g = fun i => ((cvec ℚ g i : ℚ) : K) := by funext i; simp [cvec]
  rw [mem_poly, mem_poly, key, hg]
  refine and_congr ⟨fun h => funext fun i => ?_, fun h => by rw [h]⟩ (forall_congr' fun j => ?_)
  · exact_mod_cast congrFun h i
  · exact Rat.cast_nonneg

theorem feasible_cast : feasible K G g = (feasible ℚ G g).image fun c j => (c j : K) := by
  ext x
  simp only [Finset.mem_image, mem_feasible]
  constructor
  · rintro ⟨⟨B, hB, rfl⟩, hmem⟩
    rw [cand_cast] at hmem ⊢
    exact ⟨cand ℚ G g B, ⟨⟨B, hB, rfl⟩, cast_mem_poly_iff.1 hmem⟩, rfl⟩
  · rintro ⟨c, ⟨⟨B, hB, rfl⟩, hmem⟩, rfl⟩
    exact ⟨⟨B, hB, (cand_cast B)⟩, cast_mem_poly_iff.2 hmem⟩

/-- The real relaxation is nonempty exactly when some rational candidate is feasible. -/
theorem relax_nonempty_iff : (relax G g).Nonempty ↔ (feasible ℚ G g).Nonempty := by
  rw [← poly_real, ← feasible_nonempty_iff, feasible_cast, Finset.image_nonempty]

/-- A bounded relaxation has its coordinates bounded above. -/
theorem bddAbove_of_isBounded (hb : Bornology.IsBounded (relax G g)) (j : Fin m) :
    BddAbove ((fun x : Fin m → ℝ => x j) '' poly ℝ G g) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  refine ⟨C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (le_abs_self _).trans ((Real.norm_eq_abs (x j)).symm ▸ (norm_le_pi_norm x j).trans (hC x hx))

/-- On a bounded nonempty relaxation, the maximum of the `i`-th coordinate is the rational number
`maxCoord ℚ G g i` and is attained at a feasible rational candidate. -/
theorem relax_isGreatest_maxCoord (hb : Bornology.IsBounded (relax G g))
    (hne : (relax G g).Nonempty) (i : Fin m) :
    IsGreatest ((fun x : Fin m → ℝ => x i) '' relax G g) (maxCoord ℚ G g i : ℝ) := by
  have hb' := bddAbove_of_isBounded hb
  have hne' : (poly ℝ G g).Nonempty := hne
  have hQ := isGreatest_maxCoord hne' hb' i
  have hneq : (poly ℚ G g).Nonempty := by
    obtain ⟨c, hc⟩ := (relax_nonempty_iff).1 hne
    exact ⟨c, (mem_feasible.1 hc).2⟩
  obtain ⟨c, hc, hci⟩ := exists_feasible_maxCoord hneq i
  have hcR : (fun j => (c j : ℝ)) ∈ feasible ℝ G g := by
    rw [feasible_cast]; exact Finset.mem_image_of_mem _ hc
  have hval : maxCoord ℝ G g i = (maxCoord ℚ G g i : ℝ) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨c', hc', hc'i⟩ := exists_feasible_maxCoord hne' i
      rw [feasible_cast] at hc'
      obtain ⟨c'', hc'', rfl⟩ := Finset.mem_image.1 hc'
      rw [← hc'i]
      show ((c'' i : ℚ) : ℝ) ≤ _
      exact_mod_cast le_maxCoord hc'' i
    · rw [← hci]
      exact le_maxCoord hcR i
  rw [← poly_real, ← hval]
  exact hQ

end Cast

/-! ## Boundary examples -/

section Examples

/-- No columns: `Q` is the single empty vector when `g = 0` and empty otherwise. -/
example : (feasible ℚ (0 : Matrix (Fin 1) (Fin 0) ℤ) ![0]).Nonempty := by
  rw [feasible_nonempty_iff]
  exact ⟨Fin.elim0, by simp [mem_poly, cmat, cvec, funext_iff]⟩

example : feasible ℚ (0 : Matrix (Fin 1) (Fin 0) ℤ) ![1] = ∅ := by
  rw [← poly_eq_empty_iff]
  ext x
  simp [mem_poly, cmat, cvec, funext_iff]

/-- A zero row (row rank deficiency) and an unbounded `Q = ℝ²₊`: the vertex test still works. -/
example : (feasible ℚ (0 : Matrix (Fin 1) (Fin 2) ℤ) ![0]).Nonempty := by
  rw [feasible_nonempty_iff]
  exact ⟨0, by simp [mem_poly, cmat, cvec, funext_iff]⟩

/-- Two equal rows `x₁ + x₂ = 2`: consistent right-hand side. -/
def dup : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 1]

/-- The full column set of `dup` is not a basis, a single column is. -/
example : (Finset.univ : Finset (Fin 2)) ∉ bases dup := by
  rw [mem_bases_iff (K := ℚ)]
  intro h
  have := congrFun (h ![1, -1] (by funext i; fin_cases i <;> simp [cmat, dup, mulVec,
    dotProduct, Fin.sum_univ_two]) (by simp)) 0
  simp at this

example : ({0} : Finset (Fin 2)) ∈ bases dup := by
  rw [mem_bases_iff (K := ℚ)]
  intro v hv hs
  have h1 : v 1 = 0 := hs 1 (by decide)
  have := congrFun hv 0
  simp [cmat, dup, mulVec, dotProduct, Fin.sum_univ_two, h1] at this
  funext i; fin_cases i <;> simp [this, h1]

/-- The candidate of the basis `{0}` for `x₁ + x₂ = 2` (twice) is the vertex `(2, 0)`. -/
example (hB : ({0} : Finset (Fin 2)) ∈ bases dup) : cand ℚ dup ![2, 2] {0} = ![2, 0] := by
  refine cand_eq_of_support hB ?_ ?_
  · funext i; fin_cases i <;> simp [cmat, cvec, dup, mulVec, dotProduct, Fin.sum_univ_two]
  · intro j hj
    fin_cases j
    · simp at hj
    · rfl

/-- Inconsistent duplicated rows `x₁ + x₂ = 2`, `x₁ + x₂ = 3`: no feasible candidate. -/
example : feasible ℚ dup ![2, 3] = ∅ := by
  rw [← poly_eq_empty_iff]
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨h, -⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [dup, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  linarith

/-- The maximum of a coordinate for the duplicated rows: `M₁ = 2`. -/
example : maxCoord ℚ dup ![2, 2] 0 = 2 := by
  have hQ : ∀ x ∈ poly ℚ dup ![2, 2], x 0 + x 1 = 2 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
    rintro x ⟨h, hnn⟩
    have := congrFun h 0
    simp [dup, mulVec, dotProduct, Fin.sum_univ_two] at this
    exact ⟨this, hnn 0, hnn 1⟩
  have hmem : (![2, 0] : Fin 2 → ℚ) ∈ poly ℚ dup ![2, 2] := by
    refine ⟨?_, fun j => by fin_cases j <;> simp⟩
    funext i; fin_cases i <;> simp [dup, mulVec, dotProduct, Fin.sum_univ_two]
  have hb : ∀ j, BddAbove ((fun x : Fin 2 → ℚ => x j) '' poly ℚ dup ![2, 2]) := by
    intro j
    refine ⟨2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h, h0, h1⟩ := hQ x hx
    fin_cases j <;> simp <;> linarith
  refine (isGreatest_maxCoord ⟨_, hmem⟩ hb 0).unique ⟨⟨_, hmem, by simp⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨h, h0, h1⟩ := hQ x hx
  simp only
  linarith

/-- The example of the text: `x₁ + x₂ = 0`, `x₃ + x₄ = 3`. The coordinates `x₁, x₂` vanish on `Q`
although the kernel is two-dimensional: `M₁ = M₂ = 0`, `M₃ = 3`. -/
def flat : Matrix (Fin 2) (Fin 4) ℤ := !![1, 1, 0, 0; 0, 0, 1, 1]

example : maxCoord ℚ flat ![0, 3] 0 = 0 ∧ maxCoord ℚ flat ![0, 3] 2 = 3 := by
  have hQ : ∀ x ∈ poly ℚ flat ![0, 3],
      x 0 + x 1 = 0 ∧ x 2 + x 3 = 3 ∧ ∀ j, 0 ≤ x j := by
    rintro x ⟨h, hnn⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [flat, mulVec, dotProduct, Fin.sum_univ_four] at h0 h1
    exact ⟨h0, h1, hnn⟩
  have hmem : (![0, 0, 3, 0] : Fin 4 → ℚ) ∈ poly ℚ flat ![0, 3] := by
    refine ⟨?_, fun j => by fin_cases j <;> simp⟩
    funext i; fin_cases i <;> simp [flat, mulVec, dotProduct, Fin.sum_univ_four]
  have hb : ∀ j, BddAbove ((fun x : Fin 4 → ℚ => x j) '' poly ℚ flat ![0, 3]) := by
    intro j
    refine ⟨3, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h0, h1, hnn⟩ := hQ x hx
    have := hnn 0; have := hnn 1; have := hnn 2; have := hnn 3
    fin_cases j <;> simp <;> linarith
  constructor
  · refine (isGreatest_maxCoord ⟨_, hmem⟩ hb 0).unique ⟨⟨_, hmem, by simp⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h0, -, hnn⟩ := hQ x hx
    have := hnn 1
    simp only
    linarith
  · refine (isGreatest_maxCoord ⟨_, hmem⟩ hb 2).unique ⟨⟨_, hmem, by simp⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨-, h1, hnn⟩ := hQ x hx
    have := hnn 3
    simp only
    linarith

end Examples

end Vertices

end LinearFiber
