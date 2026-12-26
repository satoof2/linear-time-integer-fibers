module

public import LinearFiber.Vertices
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Order.Round

/-!
# Dilation families of rational polytopes

For a bounded nonempty rational polytope `P = relax A b₀ = {x ∈ ℝ^m : A x = b₀, x ≥ 0}` of affine
dimension `d = affineDim A b₀ = Module.finrank ℝ (vectorSpan ℝ (relax A b₀))`, along positive
integers `n` for which the dilated polytope `n • P` contains an integer point (equivalently
`fiber A ((n : ℤ) • b₀)` is nonempty), the number of integer points satisfies
`|n • P ∩ ℤ^m| = Θ_P(n^d)`.

The proof follows the rational direction space `dirSpace A b₀ = vectorSpan ℝ (relax A b₀)`:

* `dirSpace_eq_vectorSpan_feasible` shows that `dirSpace A b₀` is spanned by differences of the
  rational vertices from `LinearFiber.Vertices.feasible`.
* `exists_int_basis_and_coords` clears denominators in a rational basis of the direction space to
  obtain `d` linearly independent integer vectors `v : Fin d → Fin m → ℤ` spanning `dirSpace A b₀`
  over `ℝ`, together with `d` coordinate indices `J : Fin d → Fin m` whose projection is injective
  on `dirSpace A b₀`.
* `exists_relInterior_ball` constructs a relative interior point `p ∈ relax A b₀` (the barycenter
  of the vertices) and a radius `ρ > 0` such that the `ℓ_∞` ball around `p` in `affineSpan ℝ P`
  lies in `relax A b₀`.
* `dilation_upper_bound` projects `fiber A ((n : ℤ) • b₀)` onto the `d` coordinates `J` to bound
  its cardinality by `C₂ * n ^ d` for every `n > 0`.
* `dilation_lower_bound` rounds `n • p - z` onto the integer lattice spanned by `v` and counts
  integer combinations staying in the dilated relative ball, obtaining `n ^ d ≤ Q * |F|` for every
  admissible `n > 0`.
* `dilation_bounds` packages both bounds in real form `c₁ * n ^ d ≤ |F| ≤ c₂ * n ^ d`, and
  `b0_ne_zero_of_affineDim_pos`, `inputLen_nsmul_bounds`, and `logb_card_lower_bound` record the
  consequences for positive-dimensional families.
-/

@[expose] public section

open Matrix
open scoped Pointwise

namespace LinearFiber

namespace Dilation

open Vertices

variable {k m : ℕ}

/-! ## Dilated fibers and relaxations -/

section Scaling

/-- Scaling a point of `fiber A ((n : ℤ) • b₀)` by `n⁻¹` lands in `relax A b₀`. -/
theorem inv_smul_cast_mem_relax {A : Matrix (Fin k) (Fin m) ℤ} {b₀ : Fin k → ℤ} {n : ℕ}
    (hn : 0 < n) {x : Fin m → ℕ} (hx : x ∈ fiber A ((n : ℤ) • b₀)) :
    (n : ℝ)⁻¹ • (fun j => (x j : ℝ)) ∈ relax A b₀ := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  refine ⟨?_, fun j => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Nat.cast_nonneg _)⟩
  rw [mulVec_smul]
  have hxR := (cast_mem_relax hx).1
  funext i
  have hi := congrFun hxR i
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast] at hi ⊢
  rw [hi, inv_mul_cancel_left₀ hnR]

/-- For `n > 0`, integer points in `fiber A ((n : ℤ) • b₀)` correspond to integer points in
`(n : ℝ) • relax A b₀`. -/
theorem mem_fiber_nsmul_iff_mem_smul_relax {A : Matrix (Fin k) (Fin m) ℤ} {b₀ : Fin k → ℤ}
    {n : ℕ} (hn : 0 < n) {x : Fin m → ℕ} :
    x ∈ fiber A ((n : ℤ) • b₀) ↔ (fun j => (x j : ℝ)) ∈ (n : ℝ) • relax A b₀ := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  constructor
  · intro hx
    refine ⟨(n : ℝ)⁻¹ • (fun j => (x j : ℝ)), inv_smul_cast_mem_relax hn hx, ?_⟩
    dsimp only
    rw [smul_inv_smul₀ hnR]
  · rintro ⟨y, hy, hyx⟩
    rw [mem_fiber]
    funext i
    have hmul : A.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (x j : ℝ)) =
        fun i => (((n : ℤ) • b₀) i : ℝ) := by
      rw [← hyx, mulVec_smul, hy.1]
      funext r
      simp [Pi.smul_apply, smul_eq_mul]
    have hi := congrFun hmul i
    have hcast : ((A *ᵥ fun j => (x j : ℤ)) i : ℝ) = (((n : ℤ) • b₀) i : ℝ) := by
      simpa [mulVec, dotProduct] using hi
    exact Int.cast_injective hcast

end Scaling

/-! ## Rational direction space and affine dimension -/

section DirectionSpace

/-- The linear direction space `V = vectorSpan ℝ (relax A b₀)` parallel to the affine hull of
`relax A b₀`. -/
noncomputable def dirSpace (A : Matrix (Fin k) (Fin m) ℤ) (b₀ : Fin k → ℤ) :
    Submodule ℝ (Fin m → ℝ) :=
  vectorSpan ℝ (relax A b₀)

/-- The affine dimension `d` of `relax A b₀`. -/
noncomputable def affineDim (A : Matrix (Fin k) (Fin m) ℤ) (b₀ : Fin k → ℤ) : ℕ :=
  Module.finrank ℝ (dirSpace A b₀)

/-- Every vector in `dirSpace A b₀` lies in the kernel of `A`. -/
theorem mulVec_eq_zero_of_mem_dirSpace {A : Matrix (Fin k) (Fin m) ℤ} {b₀ : Fin k → ℤ}
    {w : Fin m → ℝ} (hw : w ∈ dirSpace A b₀) :
    cmat ℝ A *ᵥ w = 0 := by
  have hle : dirSpace A b₀ ≤ LinearMap.ker (cmat ℝ A).mulVecLin := by
    rw [dirSpace, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, vsub_eq_sub, mulVec_sub,
      cmat, hx.1, hy.1, sub_self]
  exact hle hw

/-- Every linear functional on `Fin m → ℝ` is a dot product with some vector `a`. -/
private theorem exists_dotProduct_of_linearMap (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) :
    ∃ a : Fin m → ℝ, ∀ x, f x = a ⬝ᵥ x := by
  refine ⟨fun j => f (Pi.single j 1), fun x => ?_⟩
  have hx : x = ∑ j : Fin m, x j • Pi.single j (1 : ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- For a bounded nonempty polyhedron `relax A b₀`, its direction space is spanned by differences
of its rational vertices `feasible ℝ A b₀`. -/
theorem dirSpace_eq_vectorSpan_feasible {A : Matrix (Fin k) (Fin m) ℤ} {b₀ : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax A b₀)) (hne : (relax A b₀).Nonempty) :
    dirSpace A b₀ = vectorSpan ℝ (feasible ℝ A b₀ : Set (Fin m → ℝ)) := by
  set S : Set (Fin m → ℝ) := (feasible ℝ A b₀ : Set (Fin m → ℝ))
  have hsub : S ⊆ relax A b₀ := fun c hc => (mem_feasible.1 hc).2
  apply le_antisymm
  · have hfe : (feasible ℝ A b₀).Nonempty := feasible_nonempty_iff.2 hne
    obtain ⟨x₀, hx₀⟩ := hfe
    have hx₀P : x₀ ∈ relax A b₀ := hsub hx₀
    have hbdd : ∀ j, BddAbove ((fun x : Fin m → ℝ => x j) '' poly ℝ A b₀) :=
      fun j => bddAbove_of_isBounded hb j
    have hrec : ∀ v : Fin m → ℝ, cmat ℝ A *ᵥ v = 0 → (∀ j, 0 ≤ v j) → v = 0 :=
      recession_eq_zero hx₀P hbdd
    have hmem : ∀ x ∈ relax A b₀, x - x₀ ∈ vectorSpan ℝ S := by
      intro x hx
      by_contra hnot
      obtain ⟨f, hfx, hfW⟩ := Submodule.exists_le_ker_of_notMem hnot
      obtain ⟨a, ha⟩ := exists_dotProduct_of_linearMap f
      have hconst : ∀ c ∈ feasible ℝ A b₀, a ⬝ᵥ c = a ⬝ᵥ x₀ := by
        intro c hc
        have hdiff : c - x₀ ∈ vectorSpan ℝ S := vsub_mem_vectorSpan ℝ hc hx₀
        have h0 : f (c - x₀) = 0 := hfW hdiff
        rw [ha, dotProduct_sub] at h0
        linarith
      obtain ⟨c₁, hc₁, hle₁⟩ := exists_feasible_ge a (fun v hv hnn => by
        rw [hrec v hv hnn, dotProduct_zero]) hx
      obtain ⟨c₂, hc₂, hle₂⟩ := exists_feasible_ge (-a) (fun v hv hnn => by
        rw [hrec v hv hnn, dotProduct_zero]) hx
      rw [hconst c₁ hc₁] at hle₁
      simp only [neg_dotProduct, neg_le_neg_iff] at hle₂
      rw [hconst c₂ hc₂] at hle₂
      have heq : a ⬝ᵥ x = a ⬝ᵥ x₀ := le_antisymm hle₁ hle₂
      apply hfx
      rw [ha, dotProduct_sub, heq, sub_self]
    rw [dirSpace, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change x - y ∈ vectorSpan ℝ S
    have : x - y = (x - x₀) - (y - x₀) := by abel
    rw [this]
    exact Submodule.sub_mem _ (hmem x hx) (hmem y hy)
  · exact vectorSpan_mono ℝ hsub

/-- Clearing denominators of a single rational vector produces a nonzero natural multiple that is
integral. -/
private theorem exists_int_of_rat_vec (u : Fin m → ℚ) :
    ∃ (D : ℕ) (v : Fin m → ℤ), 0 < D ∧ ∀ j, (v j : ℚ) = (D : ℚ) * u j := by
  let D : ℕ := ∏ j : Fin m, (u j).den
  have hDpos : 0 < D := Finset.prod_pos fun j _ => (u j).den_pos
  have hdvd : ∀ j : Fin m, (u j).den ∣ D := fun j => Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  refine ⟨D, fun j => (u j).num * ((D / (u j).den : ℕ) : ℤ), hDpos, fun j => ?_⟩
  have hden0 : ((u j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (u j).den_pos.ne'
  have hmul : ((D / (u j).den : ℕ) : ℚ) * ((u j).den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (hdvd j)
  calc
    (((u j).num * ((D / (u j).den : ℕ) : ℤ) : ℤ) : ℚ)
        = ((u j).num : ℚ) * ((D / (u j).den : ℕ) : ℚ) := by push_cast; rfl
    _ = ((u j).num : ℚ) / ((u j).den : ℚ) * (((D / (u j).den : ℕ) : ℚ) * ((u j).den : ℚ)) := by
        field_simp [hden0]
    _ = u j * (D : ℚ) := by rw [Rat.num_div_den, hmul]
    _ = (D : ℚ) * u j := mul_comm _ _

/-- A `ℚ`-linearly independent family of `d` vectors in `ℚ^m` admits `d` coordinate indices
forming a nonsingular `d × d` submatrix. -/
private theorem exists_coords_det_ne_zero {d : ℕ} {v : Fin d → Fin m → ℚ}
    (hli : LinearIndependent ℚ v) :
    ∃ J : Fin d → Fin m, (Matrix.of fun i r => v i (J r)).det ≠ 0 := by
  let M : Matrix (Fin d) (Fin m) ℚ := Matrix.of v
  -- The columns of `M` span `Fin d → ℚ`.
  have hspan : Submodule.span ℚ (Set.range fun j : Fin m => fun i : Fin d => v i j) = ⊤ := by
    by_contra hne
    obtain ⟨f, hfne, hfker⟩ := Submodule.exists_le_ker_of_notMem
      (show ∃ x : Fin d → ℚ, x ∉ Submodule.span ℚ (Set.range fun j i => v i j) by
        by_contra h
        push Not at h
        exact hne (eq_top_iff.2 fun x _ => h x)).choose_spec
    let c : Fin d → ℚ := fun i => f (Pi.single i 1)
    have hc_apply : ∀ y : Fin d → ℚ, f y = c ⬝ᵥ y := by
      intro y
      have hy : y = ∑ i : Fin d, y i • Pi.single i (1 : ℚ) := by
        funext r
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, c]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hzero : ∑ i : Fin d, c i • v i = 0 := by
      funext j
      have hj : (fun i => v i j) ∈ Submodule.span ℚ (Set.range fun j' i => v i j') :=
        Submodule.subset_span ⟨j, rfl⟩
      have h0 : f (fun i => v i j) = 0 := hfker hj
      rw [hc_apply] at h0
      simpa [Finset.sum_apply, dotProduct, smul_eq_mul] using h0
    have hc0 : c = 0 := by
      funext i
      exact Fintype.linearIndependent_iff.1 hli c hzero i
    apply hfne
    rw [hc_apply, hc0, zero_dotProduct]
  -- Extract a subset of columns forming a basis of `Fin d → ℚ`.
  obtain ⟨I, hIsub, hIspan, hIli⟩ :=
    exists_linearIndependent ℚ (Set.range fun j : Fin m => fun i : Fin d => v i j)
  have hIfin : I.Finite := (Set.finite_range _).subset hIsub
  have : Fintype I := hIfin.fintype
  have hIspan_top : Submodule.span ℚ (Set.range (Subtype.val : I → Fin d → ℚ)) = ⊤ := by
    rw [Subtype.range_coe, hIspan, hspan]
  have hIcard : Fintype.card I = d := by
    let bI : Module.Basis I ℚ (Fin d → ℚ) := Module.Basis.mk hIli (le_of_eq hIspan_top.symm)
    have hfr := Module.finrank_eq_card_basis bI
    simpa using hfr.symm
  let e : Fin d ≃ I := (Fintype.equivFinOfCardEq hIcard).symm
  let J : Fin d → Fin m := fun r => (hIsub (e r).2).choose
  have hJ_spec : ∀ r, (fun i => v i (J r)) = (e r).1 := fun r => (hIsub (e r).2).choose_spec
  refine ⟨J, ?_⟩
  have hliJ : LinearIndependent ℚ (Matrix.of (fun r i => v i (J r))).row := by
    have : (Matrix.of (fun r i => v i (J r))).row = Subtype.val ∘ e := by
      funext r; exact hJ_spec r
    rw [this]
    exact hIli.comp e e.injective
  have hdetT : (Matrix.of (fun r i => v i (J r))).det ≠ 0 := by
    intro hdet0
    have hnot : ¬ LinearIndependent ℚ (Matrix.of (fun r i => v i (J r))).row := by
      rw [Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, hdet0]
      exact not_isUnit_zero
    exact hnot hliJ
  have hT : (Matrix.of fun i r => v i (J r))ᵀ = Matrix.of (fun r i => v i (J r)) := rfl
  rwa [← Matrix.det_transpose, hT]

/-- For a bounded nonempty polyhedron `relax A b₀` of affine dimension `d = affineDim A b₀`,
there exist `d` linearly independent integer direction vectors spanning `dirSpace A b₀` over `ℝ`
and `d` coordinate indices whose projection is injective on `dirSpace A b₀`. -/
theorem exists_int_basis_and_coords {A : Matrix (Fin k) (Fin m) ℤ} {b₀ : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax A b₀)) (hne : (relax A b₀).Nonempty) :
    ∃ (v : Fin (affineDim A b₀) → Fin m → ℤ) (J : Fin (affineDim A b₀) → Fin m),
      LinearIndependent ℝ (fun i j => (v i j : ℝ)) ∧
      Submodule.span ℝ (Set.range fun i j => (v i j : ℝ)) = dirSpace A b₀ ∧
      ∀ w ∈ dirSpace A b₀, (∀ r, w (J r) = 0) → w = 0 := by
  let VQ : Submodule ℚ (Fin m → ℚ) :=
    vectorSpan ℚ (feasible ℚ A b₀ : Set (Fin m → ℚ))
  let dQ : ℕ := Module.finrank ℚ VQ
  let bQ : Module.Basis (Fin dQ) ℚ VQ := Module.finBasis ℚ VQ
  -- Clear denominators of each basis vector of `VQ`.
  have hclear : ∀ i : Fin dQ, ∃ (D : ℕ) (w : Fin m → ℤ), 0 < D ∧
      ∀ j, (w j : ℚ) = (D : ℚ) * (bQ i : Fin m → ℚ) j :=
    fun i => exists_int_of_rat_vec (bQ i : Fin m → ℚ)
  choose D v hDpos hv_eq using hclear
  -- The scaled vectors `(v i : Fin m → ℚ)` are `ℚ`-linearly independent.
  have hvQ_eq : ∀ i, (fun j => (v i j : ℚ)) = (D i : ℚ) • (bQ i : Fin m → ℚ) := by
    intro i; funext j; exact hv_eq i j
  have hvQ_li : LinearIndependent ℚ (fun i j => (v i j : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ i : Fin dQ, (g i * (D i : ℚ)) • (bQ i : Fin m → ℚ) = 0 := by
      rw [← hg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hvQ_eq i, smul_smul]
    have hg'' : ∑ i : Fin dQ, (g i * (D i : ℚ)) • bQ i = 0 :=
      Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul] using hg')
    intro i
    have hi := Fintype.linearIndependent_iff.1 bQ.linearIndependent (fun i => g i * (D i : ℚ)) hg'' i
    exact (mul_eq_zero.1 hi).resolve_right (Nat.cast_ne_zero.2 (hDpos i).ne')
  -- Extract `dQ` coordinates with nonzero `dQ × dQ` determinant over `ℚ`.
  obtain ⟨J, hdetQ⟩ := exists_coords_det_ne_zero hvQ_li
  -- Transfer the nonzero determinant to `ℝ`.
  have hdetR : (Matrix.of fun i r => (v i (J r) : ℝ)).det ≠ 0 := by
    have hmap : RingHom.mapMatrix (Rat.castHom ℝ) (Matrix.of fun i r => (v i (J r) : ℚ)) =
        Matrix.of fun i r => (v i (J r) : ℝ) := by
      ext i r; simp
    rw [← hmap, ← RingHom.map_det]
    simpa using hdetQ
  -- Hence `(v i : Fin m → ℝ)` is `ℝ`-linearly independent.
  have hvR_li : LinearIndependent ℝ (fun i j => (v i j : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmul : (Matrix.of fun i r => (v i (J r) : ℝ))ᵀ *ᵥ g = 0 := by
      funext r
      have hr := congrFun hg (J r)
      simpa [mulVec, dotProduct, Finset.sum_apply, smul_eq_mul, mul_comm] using hr
    have hdetT : (Matrix.of fun i r => (v i (J r) : ℝ))ᵀ.det ≠ 0 := by
      rwa [Matrix.det_transpose]
    have hg0 : g = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul
    intro i; simp [hg0]
  -- Show `span ℝ (range vR) = dirSpace A b₀`.
  have hspan_eq : Submodule.span ℝ (Set.range fun i j => (v i j : ℝ)) = dirSpace A b₀ := by
    rw [dirSpace_eq_vectorSpan_feasible hb hne]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hmemQ : (fun j => (v i j : ℚ)) ∈ VQ := by
        rw [hvQ_eq i]
        exact VQ.smul_mem (D i : ℚ) (bQ i).2
      -- Transfer membership from `vectorSpan ℚ (feasible ℚ)` to `vectorSpan ℝ (feasible ℝ)`.
      have hcast_mem : ∀ w ∈ VQ, (fun j => (w j : ℝ)) ∈
          vectorSpan ℝ (feasible ℝ A b₀ : Set (Fin m → ℝ)) := by
        intro w hw
        dsimp only [VQ] at hw
        rw [vectorSpan_def] at hw
        refine Submodule.span_induction (p := fun w _ =>
          (fun j => (w j : ℝ)) ∈ vectorSpan ℝ (feasible ℝ A b₀ : Set (Fin m → ℝ))) ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨x, hx, y, hy, rfl⟩
          have hxR : (fun j => (x j : ℝ)) ∈ (feasible ℝ A b₀ : Set (Fin m → ℝ)) := by
            rw [Finset.mem_coe, feasible_cast]; exact Finset.mem_image_of_mem _ hx
          have hyR : (fun j => (y j : ℝ)) ∈ (feasible ℝ A b₀ : Set (Fin m → ℝ)) := by
            rw [Finset.mem_coe, feasible_cast]; exact Finset.mem_image_of_mem _ hy
          have hsub : (fun j => ((x - y) j : ℝ)) =
              (fun j => (x j : ℝ)) - (fun j => (y j : ℝ)) := by
            funext j; simp
          change (fun j => ((x - y) j : ℝ)) ∈ _
          rw [hsub]
          exact vsub_mem_vectorSpan ℝ hxR hyR
        · have h0 : (fun j : Fin m => (((0 : Fin m → ℚ) j) : ℝ)) = 0 := by funext j; simp
          rw [h0]
          exact Submodule.zero_mem _
        · intro x y _ _ hx hy
          have : (fun j => ((x + y) j : ℝ)) = (fun j => (x j : ℝ)) + (fun j => (y j : ℝ)) := by
            funext j; simp
          rw [this]
          exact Submodule.add_mem _ hx hy
        · intro a x _ hx
          have : (fun j => ((a • x) j : ℝ)) = (a : ℝ) • (fun j => (x j : ℝ)) := by
            funext j; simp
          rw [this]
          exact Submodule.smul_mem _ _ hx
      simpa using hcast_mem _ hmemQ
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [Finset.mem_coe, feasible_cast] at hx hy
      obtain ⟨xQ, hxQ, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨yQ, hyQ, rfl⟩ := Finset.mem_image.1 hy
      have hdiffQ : xQ - yQ ∈ VQ := vsub_mem_vectorSpan ℚ hxQ hyQ
      let c := bQ.repr ⟨xQ - yQ, hdiffQ⟩
      have hsumQ : xQ - yQ = ∑ i : Fin dQ, (c i / (D i : ℚ)) • (fun j => (v i j : ℚ)) := by
        have hrepr := bQ.sum_repr ⟨xQ - yQ, hdiffQ⟩
        have hcoe := congrArg Subtype.val hrepr
        simp only [Submodule.coe_sum, Submodule.coe_smul] at hcoe
        rw [← hcoe]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hvQ_eq i, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (hDpos i).ne')]
      have hsumR : (fun j => (xQ j : ℝ)) - (fun j => (yQ j : ℝ)) =
          ∑ i : Fin dQ, ((c i / (D i : ℚ) : ℚ) : ℝ) • (fun j => (v i j : ℝ)) := by
        funext j
        have hj := congrFun hsumQ j
        have hjR := congrArg (fun q : ℚ => (q : ℝ)) hj
        simpa [Finset.sum_apply, smul_eq_mul] using hjR
      change (fun j => (xQ j : ℝ)) - (fun j => (yQ j : ℝ)) ∈
        Submodule.span ℝ (Set.range fun i j => (v i j : ℝ))
      rw [hsumR]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- Deduce `dQ = affineDim A b₀`.
  have hd_eq : dQ = affineDim A b₀ := by
    rw [affineDim, ← hspan_eq, finrank_span_eq_card hvR_li, Fintype.card_fin]
  -- Coordinate projection `J` is injective on `dirSpace A b₀`.
  have hinj : ∀ w ∈ dirSpace A b₀, (∀ r : Fin dQ, w (J r) = 0) → w = 0 := by
    intro w hw hJ
    rw [← hspan_eq, Finsupp.mem_span_range_iff_exists_finsupp] at hw
    obtain ⟨g, rfl⟩ := hw
    have hgsum : g.sum (fun i a => a • fun j => (v i j : ℝ)) =
        ∑ i : Fin dQ, g i • fun j => (v i j : ℝ) :=
      Finsupp.sum_fintype g (fun i a => a • fun j => (v i j : ℝ)) (fun _ => zero_smul _ _)
    rw [hgsum] at hJ ⊢
    have hmul : (Matrix.of fun i r => (v i (J r) : ℝ))ᵀ *ᵥ (fun i => g i) = 0 := by
      funext r
      have hr := hJ r
      simpa [mulVec, dotProduct, Finset.sum_apply, smul_eq_mul, mul_comm] using hr
    have hdetT : (Matrix.of fun i r => (v i (J r) : ℝ))ᵀ.det ≠ 0 := by
      rwa [Matrix.det_transpose]
    have hg0 : (fun i => g i) = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : g i = 0 := congrFun hg0 i
    simp [hi]
  -- Transport along `e : Fin (affineDim A b₀) ≃ Fin dQ`.
  let e : Fin (affineDim A b₀) ≃ Fin dQ := finCongr hd_eq.symm
  refine ⟨fun i => v (e i), fun r => J (e r), hvR_li.comp e e.injective, ?_, ?_⟩
  · have hrange : (Set.range fun i : Fin (affineDim A b₀) => fun j => (v (e i) j : ℝ)) =
        Set.range fun i : Fin dQ => fun j => (v i j : ℝ) := by
      ext w; constructor
      · rintro ⟨i, rfl⟩; exact ⟨e i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨e.symm i, by simp⟩
    rw [hrange, hspan_eq]
  · intro w hw hJ
    refine hinj w hw fun r => ?_
    simpa using hJ (e.symm r)

end DirectionSpace

/-! ## Relative interior point and ball -/

section RelativeInterior

/-- The barycenter of all feasible vertices of `relax A b₀`. -/
noncomputable def relInteriorPoint (A : Matrix (Fin k) (Fin m) ℤ) (b₀ : Fin k → ℤ) :
    Fin m → ℝ :=
  ((feasible ℝ A b₀).card : ℝ)⁻¹ • ∑ c ∈ feasible ℝ A b₀, c

theorem relInteriorPoint_mem {A : Matrix (Fin k) (Fin m) ℤ} {b₀ : Fin k → ℤ}
    (hne : (relax A b₀).Nonempty) :
    relInteriorPoint A b₀ ∈ relax A b₀ := by
  have hfe : (feasible ℝ A b₀).Nonempty := feasible_nonempty_iff.2 hne
  have hcard : ((feasible ℝ A b₀).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hfe.card_pos.ne'
  refine ⟨?_, fun j => ?_⟩
  · rw [relInteriorPoint, mulVec_smul]
    have hsum : A.map (Int.cast : ℤ → ℝ) *ᵥ ∑ c ∈ feasible ℝ A b₀, c =
        ∑ c ∈ feasible ℝ A b₀, A.map (Int.cast : ℤ → ℝ) *ᵥ c := by
      change (A.map (Int.cast : ℤ → ℝ)).mulVecLin (∑ c ∈ feasible ℝ A b₀, c) =
        ∑ c ∈ feasible ℝ A b₀, (A.map (Int.cast : ℤ → ℝ)).mulVecLin c
      exact map_sum _ _ _
    rw [hsum]
    have hterm : ∑ c ∈ feasible ℝ A b₀, A.map (Int.cast : ℤ → ℝ) *ᵥ c =
        ((feasible ℝ A b₀).card : ℝ) • (fun i => (b₀ i : ℝ)) := by
      calc
        ∑ c ∈ feasible ℝ A b₀, A.map (Int.cast : ℤ → ℝ) *ᵥ c
            = ∑ _c ∈ feasible ℝ A b₀, (fun i => (b₀ i : ℝ)) :=
              Finset.sum_congr rfl fun c hc => (mem_feasible.1 hc).2.1
        _ = (feasible ℝ A b₀).card • (fun i => (b₀ i : ℝ)) := Finset.sum_const _
        _ = ((feasible ℝ A b₀).card : ℝ) • (fun i => (b₀ i : ℝ)) :=
              (Nat.cast_smul_eq_nsmul ℝ _ _).symm
    rw [hterm, inv_smul_smul₀ hcard]
  · rw [relInteriorPoint, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun c hc => (mem_feasible.1 hc).2.2 j)

/-- A coordinate vanishing at `relInteriorPoint A b₀` vanishes on all of `relax A b₀`. -/
theorem eq_zero_of_relInteriorPoint_eq_zero {A : Matrix (Fin k) (Fin m) ℤ} {b₀ : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax A b₀)) (hne : (relax A b₀).Nonempty)
    {j : Fin m} (hj : relInteriorPoint A b₀ j = 0) :
    ∀ x ∈ relax A b₀, x j = 0 := by
  have hfe : (feasible ℝ A b₀).Nonempty := feasible_nonempty_iff.2 hne
  have hcard : (0 : ℝ) < (feasible ℝ A b₀).card := Nat.cast_pos.2 hfe.card_pos
  have hsum0 : ∑ c ∈ feasible ℝ A b₀, c j = 0 := by
    rw [relInteriorPoint, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hj
    exact (mul_eq_zero.1 hj).resolve_left (inv_ne_zero hcard.ne')
  have hall : ∀ c ∈ feasible ℝ A b₀, c j = 0 := fun c hc =>
    (Finset.sum_eq_zero_iff_of_nonneg fun c' hc' => (mem_feasible.1 hc').2.2 j).1 hsum0 c hc
  obtain ⟨cmax, hcmax, hmax_eq⟩ := exists_feasible_maxCoord hne j
  have hmax0 : maxCoord ℝ A b₀ j = 0 := by
    rw [← hmax_eq, hall cmax hcmax]
  have hbdd : ∀ i, BddAbove ((fun x : Fin m → ℝ => x i) '' poly ℝ A b₀) :=
    fun i => bddAbove_of_isBounded hb i
  have hgr := isGreatest_maxCoord hne hbdd j
  intro x hx
  have hle : x j ≤ maxCoord ℝ A b₀ j := hgr.2 ⟨x, hx, rfl⟩
  linarith [hx.2 j, hmax0]

/-- Existence of a relative interior point `p ∈ relax A b₀` and `ρ > 0` such that the `ℓ_∞` ball
of radius `ρ` around `p` in `affineSpan ℝ (relax A b₀)` lies inside `relax A b₀`. -/
theorem exists_relInterior_ball {A : Matrix (Fin k) (Fin m) ℤ} {b₀ : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax A b₀)) (hne : (relax A b₀).Nonempty) :
    ∃ (p : Fin m → ℝ) (ρ : ℝ), p ∈ relax A b₀ ∧ 0 < ρ ∧
      ∀ y : Fin m → ℝ, y - p ∈ dirSpace A b₀ → (∀ j, |y j - p j| ≤ ρ) → y ∈ relax A b₀ := by
  let p := relInteriorPoint A b₀
  have hp : p ∈ relax A b₀ := relInteriorPoint_mem hne
  let posIdx : Finset (Fin m) := Finset.univ.filter fun j => 0 < p j
  let ρ : ℝ := if h : posIdx.Nonempty then posIdx.inf' h p else 1
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).2 fun j hj => (Finset.mem_filter.1 hj).2
    · norm_num
  refine ⟨p, ρ, hp, hρ, fun y hyV hyball => ?_⟩
  refine ⟨?_, fun j => ?_⟩
  · have hmul0 : cmat ℝ A *ᵥ (y - p) = 0 := mulVec_eq_zero_of_mem_dirSpace hyV
    rw [mulVec_sub, sub_eq_zero] at hmul0
    exact hmul0.trans hp.1
  · by_cases hpos : 0 < p j
    · have hjmem : j ∈ posIdx := Finset.mem_filter.2 ⟨Finset.mem_univ j, hpos⟩
      have hneIdx : posIdx.Nonempty := ⟨j, hjmem⟩
      have hρle : ρ ≤ p j := by
        dsimp only [ρ]
        rw [dite_eq_left hneIdx]
        exact Finset.inf'_le p hjmem
      have habs := abs_le.1 (hyball j)
      linarith
    · have hpj0 : p j = 0 := le_antisymm (not_lt.1 hpos) (hp.2 j)
      have hall : ∀ x ∈ relax A b₀, x j = 0 := eq_zero_of_relInteriorPoint_eq_zero hb hne hpj0
      have hw0 : (y - p) j = 0 := by
        have hle : dirSpace A b₀ ≤ LinearMap.ker (LinearMap.proj j : (Fin m → ℝ) →ₗ[ℝ] ℝ) := by
          rw [dirSpace, vectorSpan_def, Submodule.span_le]
          rintro _ ⟨x, hx, z, hz, rfl⟩
          simp [hall x hx, hall z hz]
        exact hle hyV
      have hyj : y j = 0 := by
        simp only [Pi.sub_apply, hpj0, sub_zero] at hw0
        exact hw0
      rw [hyj]

end RelativeInterior

/-! ## Upper bound: `|n P ∩ ℤ^m| = O_P(n^d)` -/

section UpperBound

/-- Upper bound: for a bounded nonempty rational polytope `relax A b₀` of affine dimension `d`,
there exists a positive constant `C₂` depending only on `A` and `b₀` such that for every `n > 0`,
`fiber A ((n : ℤ) • b₀)` is finite and has cardinality at most `C₂ * n ^ d`. -/
theorem dilation_upper_bound {A : Matrix (Fin k) (Fin m) ℤ} {b₀ : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax A b₀)) (hne : (relax A b₀).Nonempty) :
    ∃ C₂ : ℕ, 0 < C₂ ∧ ∀ n : ℕ, 0 < n →
      (fiber A ((n : ℤ) • b₀)).Finite ∧
      (fiber A ((n : ℤ) • b₀)).ncard ≤ C₂ * n ^ affineDim A b₀ := by
  obtain ⟨_, J, _, _, hJinj⟩ := exists_int_basis_and_coords hb hne
  -- Uniform natural upper bound `B` on all coordinates of `relax A b₀`.
  have hB : ∃ B : ℕ, ∀ x ∈ relax A b₀, ∀ j : Fin m, x j ≤ (B : ℝ) := by
    let B : ℕ := Finset.univ.sup fun j : Fin m => Nat.ceil (maxCoord ℝ A b₀ j)
    refine ⟨B, fun x hx j => ?_⟩
    have hbdd : ∀ i, BddAbove ((fun y : Fin m → ℝ => y i) '' poly ℝ A b₀) :=
      fun i => bddAbove_of_isBounded hb i
    have hle : x j ≤ maxCoord ℝ A b₀ j := (isGreatest_maxCoord hne hbdd j).2 ⟨x, hx, rfl⟩
    have hceil : maxCoord ℝ A b₀ j ≤ (Nat.ceil (maxCoord ℝ A b₀ j) : ℝ) := Nat.le_ceil _
    have hsup : Nat.ceil (maxCoord ℝ A b₀ j) ≤ B :=
      Finset.le_sup (f := fun j => Nat.ceil (maxCoord ℝ A b₀ j)) (Finset.mem_univ j)
    exact hle.trans (hceil.trans (Nat.cast_le.2 hsup))
  obtain ⟨B, hB⟩ := hB
  refine ⟨(B + 1) ^ affineDim A b₀, Nat.pow_pos (Nat.succ_pos B), fun n hn => ?_⟩
  let S := fiber A ((n : ℤ) • b₀)
  let box : Finset (Fin (affineDim A b₀) → ℕ) :=
    Fintype.piFinset fun _ => Finset.range (n * B + 1)
  let projJ : (Fin m → ℕ) → (Fin (affineDim A b₀) → ℕ) := fun x r => x (J r)
  have hmaps : Set.MapsTo projJ S (box : Set (Fin (affineDim A b₀) → ℕ)) := by
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro r
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hy := inv_smul_cast_mem_relax hn hx
    have hle := hB _ hy (J r)
    rw [Pi.smul_apply, smul_eq_mul] at hle
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hmul : (x (J r) : ℝ) ≤ (n : ℝ) * (B : ℝ) := by
      have := mul_le_mul_of_nonneg_left hle hnR.le
      rwa [mul_inv_cancel_left₀ hnR.ne'] at this
    exact_mod_cast hmul
  have hinj : Set.InjOn projJ S := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hy₁ := inv_smul_cast_mem_relax hn hx₁
    have hy₂ := inv_smul_cast_mem_relax hn hx₂
    have hdiff : (n : ℝ)⁻¹ • (fun j => (x₁ j : ℝ)) - (n : ℝ)⁻¹ • (fun j => (x₂ j : ℝ)) ∈
        dirSpace A b₀ :=
      vsub_mem_vectorSpan ℝ hy₁ hy₂
    have hzero : (n : ℝ)⁻¹ • (fun j => (x₁ j : ℝ)) - (n : ℝ)⁻¹ • (fun j => (x₂ j : ℝ)) = 0 := by
      refine hJinj _ hdiff fun r => ?_
      have hr : x₁ (J r) = x₂ (J r) := congrFun heq r
      simp [hr]
    have hsmul : (n : ℝ)⁻¹ • (fun j => (x₁ j : ℝ)) = (n : ℝ)⁻¹ • (fun j => (x₂ j : ℝ)) :=
      sub_eq_zero.1 hzero
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    funext j
    have hj := congrFun hsmul j
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    have hj' : (x₁ j : ℝ) = (x₂ j : ℝ) := mul_left_cancel₀ (inv_ne_zero hnR) hj
    exact Nat.cast_injective hj'
  have hfin : S.Finite := Set.Finite.of_finite_image (box.finite_toSet.subset hmaps.image_subset) hinj
  refine ⟨hfin, ?_⟩
  have hcard_le : S.ncard ≤ box.card := by
    rw [Set.ncard_eq_toFinset_card S hfin]
    exact Finset.card_le_card_of_injOn projJ
      (fun x hx => hmaps (hfin.mem_toFinset.1 hx))
      (fun x₁ hx₁ x₂ hx₂ heq => hinj (hfin.mem_toFinset.1 hx₁) (hfin.mem_toFinset.1 hx₂) heq)
  have hbox_card : box.card = (n * B + 1) ^ affineDim A b₀ := by
    simp [box, Fintype.card_piFinset]
  have hlin : n * B + 1 ≤ (B + 1) * n := by
    have : 1 ≤ n := hn
    nlinarith
  calc
    S.ncard ≤ (n * B + 1) ^ affineDim A b₀ := hbox_card ▸ hcard_le
    _ ≤ ((B + 1) * n) ^ affineDim A b₀ := Nat.pow_le_pow_left hlin _
    _ = (B + 1) ^ affineDim A b₀ * n ^ affineDim A b₀ := Nat.mul_pow _ _ _

end UpperBound

/-! ## Lower bound: `|n P ∩ ℤ^m| = Ω_P(n^d)` for admissible `n` -/

section LowerBound

/-- Lower bound: for a bounded nonempty rational polytope `relax A b₀` of affine dimension `d`,
there exists a positive constant `Q` depending only on `A` and `b₀` such that for every `n > 0`
with `fiber A ((n : ℤ) • b₀)` nonempty, `n ^ d ≤ Q * (fiber A ((n : ℤ) • b₀)).ncard`. -/
theorem dilation_lower_bound {A : Matrix (Fin k) (Fin m) ℤ} {b₀ : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax A b₀)) (hne : (relax A b₀).Nonempty) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ n : ℕ, 0 < n → (fiber A ((n : ℤ) • b₀)).Nonempty →
      n ^ affineDim A b₀ ≤ Q * (fiber A ((n : ℤ) • b₀)).ncard := by
  set d := affineDim A b₀
  have hfin_all : ∀ n : ℕ, 0 < n → (fiber A ((n : ℤ) • b₀)).Finite := by
    obtain ⟨_, _, h⟩ := dilation_upper_bound hb hne
    exact fun n hn => (h n hn).1
  obtain ⟨v, _, hvR_li, hvR_span, _⟩ := exists_int_basis_and_coords hb hne
  obtain ⟨p, ρ, hp, hρ, hball⟩ := exists_relInterior_ball hb hne
  -- Total L1 magnitude `Mv` of all integer basis vectors.
  let Mv : ℕ := ∑ i : Fin d, ∑ j : Fin m, (v i j).natAbs
  -- Choose `q ≥ 1` with `2 * Mv ≤ q * ρ`.
  let q : ℕ := max 1 (Nat.ceil (2 * (Mv : ℝ) / ρ))
  have hq_pos : 0 < q := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hq_bound : 2 * (Mv : ℝ) ≤ (q : ℝ) * ρ := by
    have h1 : 2 * (Mv : ℝ) / ρ ≤ (Nat.ceil (2 * (Mv : ℝ) / ρ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * (Mv : ℝ) / ρ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.2 (le_max_right _ _)
    exact (div_le_iff₀ hρ).1 (h1.trans h2)
  refine ⟨q ^ d, Nat.pow_pos hq_pos, fun n hn hne_n => ?_⟩
  have hfin_n : (fiber A ((n : ℤ) • b₀)).Finite := hfin_all n hn
  by_cases hnq : n < q
  · -- Small admissible `n < q`: nonempty fiber has `ncard ≥ 1` and `n ^ d ≤ q ^ d`.
    have hcard_pos : 1 ≤ (fiber A ((n : ℤ) • b₀)).ncard :=
      Nat.one_le_iff_ne_zero.2 ((Set.ncard_pos hfin_n).2 hne_n).ne'
    calc
      n ^ d ≤ q ^ d := Nat.pow_le_pow_left hnq.le d
      _ = q ^ d * 1 := (Nat.mul_one _).symm
      _ ≤ q ^ d * (fiber A ((n : ℤ) • b₀)).ncard := Nat.mul_le_mul_left _ hcard_pos
  · -- Large admissible `n ≥ q`: round `n • p - z` and shift along `v` in a box of side `T + 1`.
    push Not at hnq
    obtain ⟨z, hz⟩ := hne_n
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hz_relax : (n : ℝ)⁻¹ • (fun j => (z j : ℝ)) ∈ relax A b₀ :=
      inv_smul_cast_mem_relax hn hz
    have hdiff_V : (n : ℝ) • p - (fun j => (z j : ℝ)) ∈ dirSpace A b₀ := by
      have h1 : p - (n : ℝ)⁻¹ • (fun j => (z j : ℝ)) ∈ dirSpace A b₀ :=
        vsub_mem_vectorSpan ℝ hp hz_relax
      have h2 := Submodule.smul_mem (dirSpace A b₀) (n : ℝ) h1
      rwa [smul_sub, smul_inv_smul₀ hnR.ne'] at h2
    rw [← hvR_span, Finsupp.mem_span_range_iff_exists_finsupp] at hdiff_V
    obtain ⟨aF, haF⟩ := hdiff_V
    let a : Fin d → ℝ := fun i => aF i
    have ha : ∑ i : Fin d, a i • (fun j => (v i j : ℝ)) = (n : ℝ) • p - (fun j => (z j : ℝ)) := by
      rw [← Finsupp.sum_fintype aF (fun i c => c • fun j => (v i j : ℝ)) (fun _ => zero_smul _ _)]
      exact haF
    let kint : Fin d → ℤ := fun i => round (a i)
    let z' : Fin m → ℤ := fun j => (z j : ℤ) + ∑ i : Fin d, kint i * v i j
    let T : ℕ := n / q
    have hT_pos : 1 ≤ T := Nat.div_pos hnq hq_pos
    let box : Finset (Fin d → ℕ) := Fintype.piFinset fun _ => Finset.range (T + 1)
    let shiftInt : (Fin d → ℕ) → (Fin m → ℤ) :=
      fun t j => z' j + ∑ i : Fin d, (t i : ℤ) * v i j
    -- Every `t ∈ box` yields a valid nonnegative integer point in `fiber A ((n : ℤ) • b₀)`.
    have hshift_mem : ∀ t ∈ box,
        (∀ j, 0 ≤ shiftInt t j) ∧
        (fun j => (shiftInt t j).toNat) ∈ fiber A ((n : ℤ) • b₀) := by
      intro t ht
      rw [Fintype.mem_piFinset] at ht
      have ht_le : ∀ i, t i ≤ T := fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (ht i))
      -- Express `shiftInt t - n • p` as a linear combination of `v i`.
      have hvec : (fun j => (shiftInt t j : ℝ)) - (n : ℝ) • p =
          ∑ i : Fin d, (((kint i : ℝ) - a i) + (t i : ℝ)) • (fun j => (v i j : ℝ)) := by
        funext j
        have haj : (n : ℝ) * p j - (z j : ℝ) = ∑ i : Fin d, a i * (v i j : ℝ) := by
          have := congrFun ha j
          simpa [Finset.sum_apply, smul_eq_mul] using this.symm
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, shiftInt, z', Int.cast_add,
          Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_apply]
        have hsum_split : ∑ i : Fin d, (((kint i : ℝ) - a i) + (t i : ℝ)) * (v i j : ℝ) =
            (∑ i : Fin d, (kint i : ℝ) * (v i j : ℝ)) - (∑ i : Fin d, a i * (v i j : ℝ)) +
            (∑ i : Fin d, (t i : ℝ) * (v i j : ℝ)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [hsum_split, ← haj]
        ring
      let y : Fin m → ℝ := (n : ℝ)⁻¹ • (fun j => (shiftInt t j : ℝ))
      have hy_V : y - p ∈ dirSpace A b₀ := by
        have h1 : (fun j => (shiftInt t j : ℝ)) - (n : ℝ) • p ∈ dirSpace A b₀ := by
          rw [hvec, ← hvR_span]
          exact Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have h2 := Submodule.smul_mem (dirSpace A b₀) (n : ℝ)⁻¹ h1
        rwa [smul_sub, inv_smul_smul₀ hnR.ne'] at h2
      have hy_ball : ∀ j : Fin m, |y j - p j| ≤ ρ := by
        intro j
        have hyj : y j - p j = (n : ℝ)⁻¹ * (((fun j => (shiftInt t j : ℝ)) - (n : ℝ) • p) j) := by
          simp only [y, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          field_simp [hnR.ne']
        rw [hyj, abs_mul, abs_of_pos (inv_pos.2 hnR), hvec, Finset.sum_apply]
        have hsum_le : |∑ i : Fin d, (((kint i : ℝ) - a i) + (t i : ℝ)) * (v i j : ℝ)| ≤
            ((T : ℝ) + 1 / 2) * (Mv : ℝ) := by
          calc
            |∑ i : Fin d, (((kint i : ℝ) - a i) + (t i : ℝ)) * (v i j : ℝ)|
                ≤ ∑ i : Fin d, |(((kint i : ℝ) - a i) + (t i : ℝ)) * (v i j : ℝ)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i : Fin d, |((kint i : ℝ) - a i) + (t i : ℝ)| * |(v i j : ℝ)| := by
                  refine Finset.sum_congr rfl fun i _ => abs_mul _ _
            _ ≤ ∑ i : Fin d, ((T : ℝ) + 1 / 2) * |(v i j : ℝ)| := by
                  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                  have hround : |(kint i : ℝ) - a i| ≤ 1 / 2 := by
                    rw [abs_sub_comm]
                    exact abs_sub_round (a i)
                  have htR : |(t i : ℝ)| ≤ (T : ℝ) := by
                    rw [abs_of_nonneg (Nat.cast_nonneg _)]
                    exact Nat.cast_le.2 (ht_le i)
                  calc
                    |((kint i : ℝ) - a i) + (t i : ℝ)|
                        ≤ |(kint i : ℝ) - a i| + |(t i : ℝ)| := abs_add_le _ _
                    _ ≤ 1 / 2 + (T : ℝ) := add_le_add hround htR
                    _ = (T : ℝ) + 1 / 2 := add_comm _ _
            _ = ((T : ℝ) + 1 / 2) * ∑ i : Fin d, |(v i j : ℝ)| := (Finset.mul_sum _ _ _).symm
            _ ≤ ((T : ℝ) + 1 / 2) * (Mv : ℝ) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  have hMv_cast : (Mv : ℝ) = ∑ i : Fin d, ∑ j' : Fin m, |(v i j' : ℝ)| := by
                    simp only [Mv, Nat.cast_sum]
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j' _ => ?_
                    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
                  rw [hMv_cast]
                  exact Finset.sum_le_sum fun i _ =>
                    Finset.single_le_sum (f := fun j' => |(v i j' : ℝ)|)
                      (fun j' _ => abs_nonneg _) (Finset.mem_univ j)
        have hT_half : (T : ℝ) + 1 / 2 ≤ 2 * (T : ℝ) := by
          have : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.2 hT_pos
          linarith
        have hTq : (T : ℝ) * (q : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self n q
        have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq_pos
        have hbound : ((T : ℝ) + 1 / 2) * (Mv : ℝ) ≤ (n : ℝ) * ρ := by
          calc
            ((T : ℝ) + 1 / 2) * (Mv : ℝ)
                ≤ (2 * (T : ℝ)) * (Mv : ℝ) := mul_le_mul_of_nonneg_right hT_half (Nat.cast_nonneg _)
            _ = (T : ℝ) * (2 * (Mv : ℝ)) := by ring
            _ ≤ (T : ℝ) * ((q : ℝ) * ρ) := mul_le_mul_of_nonneg_left hq_bound (Nat.cast_nonneg _)
            _ = ((T : ℝ) * (q : ℝ)) * ρ := by ring
            _ ≤ (n : ℝ) * ρ := mul_le_mul_of_nonneg_right hTq hρ.le
        calc
          (n : ℝ)⁻¹ * |∑ i : Fin d, (((kint i : ℝ) - a i) + (t i : ℝ)) * (v i j : ℝ)|
              ≤ (n : ℝ)⁻¹ * (((T : ℝ) + 1 / 2) * (Mv : ℝ)) :=
                mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hnR.le)
          _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ρ) :=
                mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hnR.le)
          _ = ρ := inv_mul_cancel_left₀ hnR.ne' ρ
      have hy_relax : y ∈ relax A b₀ := hball y hy_V hy_ball
      have hnn : ∀ j, 0 ≤ shiftInt t j := by
        intro j
        have hj : 0 ≤ (n : ℝ)⁻¹ * (shiftInt t j : ℝ) := hy_relax.2 j
        have hjR : (0 : ℝ) ≤ (shiftInt t j : ℝ) := by
          have := mul_nonneg hnR.le hj
          rwa [mul_inv_cancel_left₀ hnR.ne'] at this
        exact_mod_cast hjR
      refine ⟨hnn, ?_⟩
      rw [mem_fiber_nsmul_iff_mem_smul_relax hn]
      refine ⟨y, hy_relax, ?_⟩
      funext j
      simp only [y, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hnR.ne']
      have htoNat : ((shiftInt t j).toNat : ℤ) = shiftInt t j := Int.toNat_of_nonneg (hnn j)
      exact_mod_cast htoNat.symm
    -- Define the injection `box → fiber A ((n : ℤ) • b₀)`.
    let f : (Fin d → ℕ) → (Fin m → ℕ) := fun t j => (shiftInt t j).toNat
    have hf_maps : Set.MapsTo f (box : Set (Fin d → ℕ)) (fiber A ((n : ℤ) • b₀)) :=
      fun t ht => (hshift_mem t ht).2
    have hf_inj : Set.InjOn f (box : Set (Fin d → ℕ)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hnn₁ := (hshift_mem t₁ ht₁).1
      have hnn₂ := (hshift_mem t₂ ht₂).1
      have hint_eq : shiftInt t₁ = shiftInt t₂ := by
        funext j
        have hj := congrArg (fun a : ℕ => (a : ℤ)) (congrFun heq j)
        simpa [f, Int.toNat_of_nonneg (hnn₁ j), Int.toNat_of_nonneg (hnn₂ j)] using hj
      have hlin : ∑ i : Fin d, ((t₁ i : ℝ) - (t₂ i : ℝ)) • (fun j => (v i j : ℝ)) = 0 := by
        funext j
        have hj := congrArg (fun a : ℤ => (a : ℝ)) (congrFun hint_eq j)
        simp only [shiftInt, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hj
        have hsub : ∑ i : Fin d, (t₁ i : ℝ) * (v i j : ℝ) -
            ∑ i : Fin d, (t₂ i : ℝ) * (v i j : ℝ) = 0 := by linarith
        simpa [Finset.sum_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib] using hsub
      have hzero := Fintype.linearIndependent_iff.1 hvR_li _ hlin
      funext i
      have hi : (t₁ i : ℝ) = (t₂ i : ℝ) := sub_eq_zero.1 (hzero i)
      exact Nat.cast_injective hi
    have hcard_ge : box.card ≤ (fiber A ((n : ℤ) • b₀)).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hfin_n]
      exact Finset.card_le_card_of_injOn f
        (fun t ht => hfin_n.mem_toFinset.2 (hf_maps ht))
        (fun t₁ ht₁ t₂ ht₂ heq => hf_inj ht₁ ht₂ heq)
    have hbox_card : box.card = (T + 1) ^ d := by
      simp [box, Fintype.card_piFinset]
    have hn_le : n ≤ q * (T + 1) := by
      have hdiv := Nat.div_add_mod n q
      have hmod : n % q < q := Nat.mod_lt n hq_pos
      have hmul : q * (T + 1) = q * (n / q) + q := by dsimp only [T]; ring
      omega
    calc
      n ^ d ≤ (q * (T + 1)) ^ d := Nat.pow_le_pow_left hn_le d
      _ = q ^ d * (T + 1) ^ d := Nat.mul_pow _ _ _
      _ = q ^ d * box.card := by rw [hbox_card]
      _ ≤ q ^ d * (fiber A ((n : ℤ) • b₀)).ncard := Nat.mul_le_mul_left _ hcard_ge

/-- Combined two-sided `Θ_P(n^d)` bound in real form: for a bounded nonempty rational polytope
`relax A b₀` of affine dimension `d`, there exist `0 < c₁` and `0 < c₂` such that along all
positive integers `n` for which `fiber A ((n : ℤ) • b₀)` is nonempty,
`c₁ * n ^ d ≤ |fiber A ((n : ℤ) • b₀)| ≤ c₂ * n ^ d`. -/
theorem dilation_bounds {A : Matrix (Fin k) (Fin m) ℤ} {b₀ : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax A b₀)) (hne : (relax A b₀).Nonempty) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, 0 < n → (fiber A ((n : ℤ) • b₀)).Nonempty →
        c₁ * (n : ℝ) ^ affineDim A b₀ ≤ ((fiber A ((n : ℤ) • b₀)).ncard : ℝ) ∧
        ((fiber A ((n : ℤ) • b₀)).ncard : ℝ) ≤ c₂ * (n : ℝ) ^ affineDim A b₀ := by
  obtain ⟨Q, hQ, hlo⟩ := dilation_lower_bound hb hne
  obtain ⟨C₂, hC₂, hup⟩ := dilation_upper_bound hb hne
  refine ⟨(Q : ℝ)⁻¹, (C₂ : ℝ), inv_pos.2 (Nat.cast_pos.2 hQ), Nat.cast_pos.2 hC₂,
    fun n hn hne_n => ?_⟩
  constructor
  · have h1 : ((n ^ affineDim A b₀ : ℕ) : ℝ) ≤ ((Q * (fiber A ((n : ℤ) • b₀)).ncard : ℕ) : ℝ) :=
      Nat.cast_le.2 (hlo n hn hne_n)
    push_cast at h1
    have hQR : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
    rw [inv_mul_le_iff₀ hQR]
    exact h1
  · have h2 : (((fiber A ((n : ℤ) • b₀)).ncard : ℕ) : ℝ) ≤
        ((C₂ * n ^ affineDim A b₀ : ℕ) : ℝ) := Nat.cast_le.2 (hup n hn).2
    simpa using h2

end LowerBound

/-! ## Positive dimension, input length, and entropy lower bound -/

section Corollaries

/-- A positive-dimensional bounded nonempty nonnegative slice cannot have `b₀ = 0`. -/
theorem b0_ne_zero_of_affineDim_pos {A : Matrix (Fin k) (Fin m) ℤ} {b₀ : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax A b₀)) (hne : (relax A b₀).Nonempty)
    (hd : 0 < affineDim A b₀) :
    b₀ ≠ 0 := by
  intro hb0
  subst hb0
  have hbdd : ∀ j, BddAbove ((fun x : Fin m → ℝ => x j) '' poly ℝ A 0) :=
    fun j => bddAbove_of_isBounded hb j
  obtain ⟨x₀, hx₀⟩ := hne
  have hrec := recession_eq_zero hx₀ hbdd
  have hall0 : ∀ x ∈ relax A (0 : Fin k → ℤ), x = 0 := by
    intro x hx
    exact hrec x (by funext i; simpa [cmat, cvec] using congrFun hx.1 i) hx.2
  have hdir0 : dirSpace A (0 : Fin k → ℤ) = ⊥ := by
    rw [eq_bot_iff, dirSpace, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp [hall0 x hx, hall0 y hy]
  have hd0 : affineDim A (0 : Fin k → ℤ) = 0 := by
    rw [affineDim, hdir0, finrank_bot]
  omega

/-- Logarithmic cardinality lower bound `d * log₂ n - C ≤ log₂ |fiber A (n • b₀)|` along
admissible positive `n`, matching the entropy lower bound for uniform sampling. -/
theorem logb_card_lower_bound {A : Matrix (Fin k) (Fin m) ℤ} {b₀ : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax A b₀)) (hne : (relax A b₀).Nonempty) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → (fiber A ((n : ℤ) • b₀)).Nonempty →
      (affineDim A b₀ : ℝ) * Real.logb 2 (n : ℝ) - C ≤
        Real.logb 2 ((fiber A ((n : ℤ) • b₀)).ncard : ℝ) := by
  obtain ⟨Q, hQ, hlo⟩ := dilation_lower_bound hb hne
  refine ⟨Real.logb 2 (Q : ℝ), fun n hn hne_n => ?_⟩
  have hfin : (fiber A ((n : ℤ) • b₀)).Finite := (dilation_upper_bound hb hne).choose_spec.2 n hn |>.1
  have hcard_pos : (0 : ℝ) < ((fiber A ((n : ℤ) • b₀)).ncard : ℝ) :=
    Nat.cast_pos.2 ((Set.ncard_pos hfin).2 hne_n)
  have hQR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.2 hQ
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hpow : (n : ℝ) ^ affineDim A b₀ ≤ (Q : ℝ) * ((fiber A ((n : ℤ) • b₀)).ncard : ℝ) := by
    exact_mod_cast hlo n hn hne_n
  have hlog : Real.logb 2 ((n : ℝ) ^ affineDim A b₀) ≤
      Real.logb 2 ((Q : ℝ) * ((fiber A ((n : ℤ) • b₀)).ncard : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (pow_pos hnR _) hpow
  rw [Real.logb_pow, Real.logb_mul hQR.ne' hcard_pos.ne'] at hlog
  linarith

/-- For nonzero `b₀`, the input length `inputLen ((n : ℤ) • b₀)` grows as `Θ(n.size)`. -/
theorem inputLen_nsmul_bounds {b₀ : Fin k → ℤ} (hb0 : b₀ ≠ 0) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      n.size ≤ inputLen ((n : ℤ) • b₀) ∧
      inputLen ((n : ℤ) • b₀) ≤ C * (n.size + 1) := by
  have hex : ∃ i₀ : Fin k, b₀ i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hb0 (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  let M : ℕ := ∑ i : Fin k, (1 + (b₀ i).natAbs.size)
  refine ⟨1 + k + M, by omega, fun n hn => ?_⟩
  constructor
  · have hle : n ≤ (((n : ℤ) • b₀) i₀).natAbs := by
      simp only [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
      have hpos : 1 ≤ (b₀ i₀).natAbs := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 hi₀)
      exact Nat.le_mul_of_pos_right n hpos
    have hsize : n.size ≤ (((n : ℤ) • b₀) i₀).natAbs.size := Nat.size_le_size hle
    have h1 : (((n : ℤ) • b₀) i₀).natAbs.size ≤ intLen (((n : ℤ) • b₀) i₀) := by
      simp [intLen]
    exact hsize.trans (h1.trans (intLen_le_inputLen _ i₀))
  · have hterm : ∀ i : Fin k, intLen (((n : ℤ) • b₀) i) ≤ 1 + n.size + (b₀ i).natAbs.size := by
      intro i
      simp only [intLen, Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
      have hmul : (n * (b₀ i).natAbs).size ≤ n.size + (b₀ i).natAbs.size := by
        rw [Nat.size_le]
        calc
          n * (b₀ i).natAbs < 2 ^ n.size * 2 ^ (b₀ i).natAbs.size :=
            Nat.mul_lt_mul'' (Nat.lt_size_self n) (Nat.lt_size_self _)
          _ = 2 ^ (n.size + (b₀ i).natAbs.size) := (Nat.pow_add 2 _ _).symm
      omega
    have hsum : ∑ i : Fin k, intLen (((n : ℤ) • b₀) i) ≤ k * n.size + M := by
      calc
        ∑ i : Fin k, intLen (((n : ℤ) • b₀) i)
            ≤ ∑ i : Fin k, (n.size + (1 + (b₀ i).natAbs.size)) :=
              Finset.sum_le_sum fun i _ => by have := hterm i; omega
        _ = (∑ _i : Fin k, n.size) + ∑ i : Fin k, (1 + (b₀ i).natAbs.size) :=
              Finset.sum_add_distrib
        _ = k * n.size + M := by simp [M]
    simp only [inputLen]
    nlinarith

end Corollaries

/-! ## Boundary examples -/

section Examples

/-- Parity example: `2 x₁ + 2 x₂ = 1` has a 1-dimensional bounded nonempty relaxation,
is empty for odd `n` (showing admissibility is necessary), and has `r + 1` integer points
for even `n = 2 r`. -/
def parityMat : Matrix (Fin 1) (Fin 2) ℤ := !![2, 2]

theorem parityMat_relax_bounded : Bornology.IsBounded (relax parityMat ![1]) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro j
  have h0 := congrFun hx.1 0
  simp only [parityMat, Matrix.map_apply, mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_ofNat, Int.cast_one] at h0
  have hx0 := hx.2 0
  have hx1 := hx.2 1
  rw [Real.norm_eq_abs, abs_of_nonneg (hx.2 j)]
  fin_cases j <;> dsimp <;> linarith

theorem parityMat_relax_nonempty : (relax parityMat ![1]).Nonempty := by
  refine ⟨![(1 / 2 : ℝ), 0], ?_, fun j => by fin_cases j <;> norm_num⟩
  funext i
  fin_cases i
  simp [parityMat, mulVec, dotProduct, Fin.sum_univ_two]

/-- For `n = 1`, `fiber parityMat (1 • ![1])` is empty (non-admissible `n`). -/
example : fiber parityMat ((1 : ℤ) • ![1]) = ∅ := by
  ext x
  simp only [mem_fiber, Set.mem_empty_iff_false, iff_false]
  intro h
  have h0 := congrFun h 0
  simp [parityMat, mulVec, dotProduct, Fin.sum_univ_two] at h0
  omega

/-- For even `n = 2 * r`, `fiber parityMat ((2 * r : ℤ) • ![1])` is nonempty. -/
example (r : ℕ) : (fiber parityMat (((2 * r : ℕ) : ℤ) • ![1])).Nonempty := by
  refine ⟨![r, 0], ?_⟩
  rw [mem_fiber]
  funext i
  fin_cases i
  simp [parityMat, mulVec, dotProduct, Fin.sum_univ_two]

/-- Zero-dimensional example: `2 x₁ = 1` has `affineDim = 0`, empty fiber for `n = 1`,
and cardinality `1` for even `n = 2 * r`. -/
def pointMat : Matrix (Fin 1) (Fin 1) ℤ := !![2]

example : affineDim pointMat ![1] = 0 := by
  have hsub : ∀ x ∈ relax pointMat ![1], x = ![(1 / 2 : ℝ)] := by
    intro x hx
    have h0 := congrFun hx.1 0
    simp [pointMat, mulVec, dotProduct] at h0
    funext j
    fin_cases j
    simp
    linarith
  have hdir : dirSpace pointMat ![1] = ⊥ := by
    rw [eq_bot_iff, dirSpace, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp [hsub x hx, hsub y hy]
  rw [affineDim, hdir, finrank_bot]

example : fiber pointMat ((1 : ℤ) • ![1]) = ∅ := by
  ext x
  simp only [mem_fiber, Set.mem_empty_iff_false, iff_false]
  intro h
  have h0 := congrFun h 0
  simp [pointMat, mulVec, dotProduct] at h0
  omega

example (r : ℕ) : (fiber pointMat (((2 * r : ℕ) : ℤ) • ![1])).ncard = 1 := by
  have heq : fiber pointMat (((2 * r : ℕ) : ℤ) • ![1]) = {![r]} := by
    ext x
    simp only [mem_fiber, Set.mem_singleton_iff]
    constructor
    · intro h
      have h0 := congrFun h 0
      simp [pointMat, mulVec, dotProduct] at h0
      funext j
      fin_cases j
      simp
      omega
    · rintro rfl
      funext i
      fin_cases i
      simp [pointMat, mulVec, dotProduct]
  rw [heq, Set.ncard_singleton]

/-- Positive-dimensional slice with vanishing coordinates (`flat` from `Vertices`):
`x₁ + x₂ = 0`, `x₃ + x₄ = 1` has a 1-dimensional relaxation in `ℝ^4` even though `ker A` is
2-dimensional, and `|fiber flat (n • ![0, 1])| = n + 1` for every `n`. -/
example (n : ℕ) : (fiber flat ((n : ℤ) • ![0, 1])).ncard = n + 1 := by
  let g : Fin (n + 1) → Fin 4 → ℕ := fun t => ![0, 0, t.1, n - t.1]
  have himg : Set.range g = fiber flat ((n : ℤ) • ![0, 1]) := by
    ext x
    simp only [Set.mem_range, mem_fiber]
    constructor
    · rintro ⟨t, rfl⟩
      funext i
      fin_cases i <;> simp [g, flat, mulVec, dotProduct, Fin.sum_univ_four]
      have ht : t.1 ≤ n := Nat.lt_succ_iff.1 t.2
      omega
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [flat, mulVec, dotProduct, Fin.sum_univ_four] at h0 h1
      have hx0 : x 0 = 0 := by omega
      have hx1 : x 1 = 0 := by omega
      have hx2 : x 2 < n + 1 := by omega
      refine ⟨⟨x 2, hx2⟩, ?_⟩
      funext j
      fin_cases j <;> simp [g, hx0, hx1]
      omega
  have hinj : Function.Injective g := by
    intro t₁ t₂ h
    have h2 := congrFun h 2
    simp [g] at h2
    exact Fin.ext h2
  rw [← himg, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

end Examples

end Dilation

end LinearFiber
