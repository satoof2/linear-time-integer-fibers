module

public import LinearFiber.Vertices
public import Mathlib.Analysis.Convex.Combination

/-!
# One point with simultaneous slack

For a convex set `S` in the nonnegative orthant of `K^m` whose coordinates attain their maxima
`M i`, the mean `p` of `m` maximizers (one for each coordinate, not necessarily distinct) lies in
`S` and satisfies `M i / m ≤ p i ≤ M i` for every coordinate (`exists_center`). Indeed the `i`-th
maximizer contributes `M i / m` to `p i` and all other summands are nonnegative.

For the polyhedron `Q = poly K G g` the construction is made canonical and choice free:

* `argmax K G g i` is the finite set of feasible candidates (vertices of `Q`) maximizing the
  `i`-th coordinate; `maximizer K G g i` is their mean, whose `i`-th coordinate is
  `maxCoord K G g i` (`maximizer_apply_self`).
* `center K G g` is the mean of the `m` maximizers. On a nonempty `Q` it lies in `Q`
  (`center_mem`) and `maxCoord K G g i / m ≤ center K G g i ≤ maxCoord K G g i`
  (`maxCoord_div_le_center`, `center_le_maxCoord`). No boundedness is needed for these
  inequalities: `maxCoord` is the maximum over the feasible candidates. When every coordinate is
  bounded above on `Q`, `maxCoord` is the maximum over `Q` (`Vertices.isGreatest_maxCoord`).
* A coordinate with `maxCoord K G g i = 0`, in particular one vanishing on all of `Q`
  (`maxCoord_eq_zero_of_vanish`), has `center K G g i = 0` (`center_eq_zero_iff`); otherwise
  `center K G g i > 0` (`center_pos_iff`). With no columns (`m = 0`) the center is the empty
  vector, which lies in `Q` whenever `Q` is nonempty.

Over `ℚ` the center is computed from `G` and `g` alone, and `relax_center` transfers it to the real
relaxation of a bounded nonempty system.
-/

@[expose] public section

open Matrix

namespace LinearFiber

namespace Center

open Vertices

variable {m : ℕ}

section General

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The mean of `m` points of `K^m`. -/
def mean (v : Fin m → Fin m → K) : Fin m → K := (m : K)⁻¹ • ∑ i, v i

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mean_apply (v : Fin m → Fin m → K) (j : Fin m) : mean v j = (∑ i, v i j) / m := by
  simp [mean, Finset.sum_apply, div_eq_inv_mul]

/-- The mean of `m` points of a nonempty convex set lies in the set (for `m = 0` the mean is the
empty vector). -/
theorem mean_mem {S : Set (Fin m → K)} (hS : Convex K S) (hne : S.Nonempty)
    {v : Fin m → Fin m → K} (hv : ∀ i, v i ∈ S) : mean v ∈ S := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨x, hx⟩ := hne
    rwa [Subsingleton.elim (mean v) x]
  · rw [mean, Finset.smul_sum]
    refine hS.sum_mem (fun _ _ => by positivity) ?_ fun i _ => hv i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne')]

/-- The `i`-th point contributes `v i i / m` to the `i`-th coordinate of the mean. -/
theorem div_le_mean {v : Fin m → Fin m → K} (hnn : ∀ i j, 0 ≤ v i j) (i : Fin m) :
    v i i / m ≤ mean v i := by
  rw [mean_apply]
  gcongr
  exact Finset.single_le_sum (fun j _ => hnn j i) (Finset.mem_univ i)

theorem mean_le {v : Fin m → Fin m → K} {M : Fin m → K} (h : ∀ i j, v i j ≤ M j) (j : Fin m) :
    mean v j ≤ M j := by
  have hm : (0 : K) < m := by exact_mod_cast j.pos
  rw [mean_apply, div_le_iff₀ hm]
  calc ∑ i, v i j ≤ ∑ _i : Fin m, M j := Finset.sum_le_sum fun i _ => h i j
    _ = M j * m := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **Simultaneous slack** for a convex set in the orthant: the mean of maximizers of the `m`
coordinates is a point `p` of `S` with `M i / m ≤ p i ≤ M i`. -/
theorem exists_center {S : Set (Fin m → K)} (hS : Convex K S) (hnn : ∀ x ∈ S, ∀ j, 0 ≤ x j)
    (hne : S.Nonempty) {M : Fin m → K}
    (hM : ∀ i, IsGreatest ((fun x : Fin m → K => x i) '' S) (M i)) :
    ∃ p ∈ S, ∀ i, M i / m ≤ p i ∧ p i ≤ M i := by
  have h : ∀ i, ∃ x ∈ S, x i = M i := fun i => (hM i).1
  choose v hvS hvi using h
  refine ⟨mean v, mean_mem hS hne hvS, fun i => ⟨?_, ?_⟩⟩
  · have := div_le_mean (fun i j => hnn _ (hvS i) j) i
    rwa [hvi] at this
  · exact mean_le (fun i' j => (hM j).2 ⟨v i', hvS i', rfl⟩) i

/-- The mean of a nonempty finite subset of a convex set lies in the set. -/
theorem avg_mem {S : Set (Fin m → K)} (hS : Convex K S) {A : Finset (Fin m → K)}
    (hA : A.Nonempty) (hAS : ∀ c ∈ A, c ∈ S) : ((A.card : K)⁻¹ • ∑ c ∈ A, c) ∈ S := by
  rw [Finset.smul_sum]
  refine hS.sum_mem (fun _ _ => by positivity) ?_ hAS
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hA.card_pos.ne')]

end General

/-! ### The canonical center of a polyhedron -/

section Poly

variable {k : ℕ} (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The feasible candidates maximizing the `i`-th coordinate. -/
def argmax (G : Matrix (Fin k) (Fin m) ℤ) (g : Fin k → ℤ) (i : Fin m) : Finset (Fin m → K) :=
  (feasible K G g).filter fun c => ∀ c' ∈ feasible K G g, c' i ≤ c i

/-- The mean of the feasible candidates maximizing the `i`-th coordinate. -/
def maximizer (G : Matrix (Fin k) (Fin m) ℤ) (g : Fin k → ℤ) (i : Fin m) : Fin m → K :=
  ((argmax K G g i).card : K)⁻¹ • ∑ c ∈ argmax K G g i, c

/-- The point with simultaneous slack: the mean of the `m` maximizers. -/
def center (G : Matrix (Fin k) (Fin m) ℤ) (g : Fin k → ℤ) : Fin m → K :=
  mean (maximizer K G g)

/-- The points of `Q` below every coordinate maximum. -/
def box (G : Matrix (Fin k) (Fin m) ℤ) (g : Fin k → ℤ) : Set (Fin m → K) :=
  {x | x ∈ poly K G g ∧ ∀ j, x j ≤ maxCoord K G g j}

variable {K} {G : Matrix (Fin k) (Fin m) ℤ} {g : Fin k → ℤ}

theorem convex_poly : Convex K (poly K G g) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, fun j => ?_⟩
  · change cmat K G *ᵥ (a • x + b • y) = cvec K g
    rw [mulVec_add, mulVec_smul, mulVec_smul, (mem_poly.1 hx).1, (mem_poly.1 hy).1, ← add_smul,
      hab, one_smul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.2 j)) (mul_nonneg hb (hy.2 j))

theorem convex_box : Convex K (box K G g) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_poly hx.1 hy.1 ha hb hab, fun j => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hx.2 j) ha
  have h2 := mul_le_mul_of_nonneg_left (hy.2 j) hb
  have h3 : a * maxCoord K G g j + b * maxCoord K G g j = maxCoord K G g j := by
    rw [← add_mul, hab, one_mul]
  linarith

theorem mem_box_of_mem_feasible {c : Fin m → K} (hc : c ∈ feasible K G g) : c ∈ box K G g :=
  ⟨(mem_feasible.1 hc).2, fun j => le_maxCoord hc j⟩

theorem mem_argmax {c : Fin m → K} {i : Fin m} :
    c ∈ argmax K G g i ↔ c ∈ feasible K G g ∧ c i = maxCoord K G g i := by
  unfold argmax
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hc, hmax⟩
    refine ⟨hc, le_antisymm (le_maxCoord hc i) ?_⟩
    obtain ⟨c', hc', hc'i⟩ := exists_feasible_maxCoord (feasible_nonempty_iff.1 ⟨c, hc⟩) i
    rw [← hc'i]
    exact hmax c' hc'
  · rintro ⟨hc, hci⟩
    exact ⟨hc, fun c' hc' => by rw [hci]; exact le_maxCoord hc' i⟩

theorem argmax_nonempty (hne : (poly K G g).Nonempty) (i : Fin m) :
    (argmax K G g i).Nonempty := by
  obtain ⟨c, hc, hci⟩ := exists_feasible_maxCoord hne i
  exact ⟨c, mem_argmax.2 ⟨hc, hci⟩⟩

theorem maximizer_mem_box (hne : (poly K G g).Nonempty) (i : Fin m) :
    maximizer K G g i ∈ box K G g :=
  avg_mem convex_box (argmax_nonempty hne i) fun _ hc =>
    mem_box_of_mem_feasible (mem_argmax.1 hc).1

theorem maximizer_mem (hne : (poly K G g).Nonempty) (i : Fin m) :
    maximizer K G g i ∈ poly K G g :=
  (maximizer_mem_box hne i).1

/-- The `i`-th maximizer attains the maximum of the `i`-th coordinate. -/
theorem maximizer_apply_self (hne : (poly K G g).Nonempty) (i : Fin m) :
    maximizer K G g i i = maxCoord K G g i := by
  simp only [maximizer, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun c hc => (mem_argmax.1 hc).2, Finset.sum_const, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (argmax_nonempty hne i).card_pos.ne'),
    one_mul]

theorem center_mem_box (hne : (poly K G g).Nonempty) : center K G g ∈ box K G g := by
  obtain ⟨c, hc⟩ := feasible_nonempty_iff.2 hne
  exact mean_mem convex_box ⟨c, mem_box_of_mem_feasible hc⟩ (maximizer_mem_box hne)

/-- The center lies in `Q`. -/
theorem center_mem (hne : (poly K G g).Nonempty) : center K G g ∈ poly K G g :=
  (center_mem_box hne).1

/-- Upper bound: `p i ≤ M i`. -/
theorem center_le_maxCoord (hne : (poly K G g).Nonempty) (i : Fin m) :
    center K G g i ≤ maxCoord K G g i :=
  (center_mem_box hne).2 i

/-- Lower bound (simultaneous slack): `M i / m ≤ p i`. -/
theorem maxCoord_div_le_center (hne : (poly K G g).Nonempty) (i : Fin m) :
    maxCoord K G g i / m ≤ center K G g i := by
  have := div_le_mean (fun i j => (maximizer_mem hne i).2 j) i
  rwa [maximizer_apply_self hne] at this

theorem maxCoord_le_mul_center (hne : (poly K G g).Nonempty) (i : Fin m) :
    maxCoord K G g i ≤ m * center K G g i := by
  have hm : (0 : K) < m := by exact_mod_cast i.pos
  exact (div_le_iff₀' hm).1 (maxCoord_div_le_center hne i)

theorem maxCoord_nonneg (hne : (poly K G g).Nonempty) (i : Fin m) : 0 ≤ maxCoord K G g i := by
  obtain ⟨c, hc, hci⟩ := exists_feasible_maxCoord hne i
  rw [← hci]
  exact (mem_feasible.1 hc).2.2 i

/-- A coordinate vanishing on all of `Q` has maximum `0` (also when `Q` is empty). -/
theorem maxCoord_eq_zero_of_vanish {i : Fin m} (h : ∀ x ∈ poly K G g, x i = 0) :
    maxCoord K G g i = 0 := by
  by_cases hne : (poly K G g).Nonempty
  · obtain ⟨c, hc, hci⟩ := exists_feasible_maxCoord hne i
    rw [← hci]
    exact h c (mem_feasible.1 hc).2
  · have : ¬ (feasible K G g).Nonempty := fun h' => hne (feasible_nonempty_iff.1 h')
    simp [maxCoord, this]

/-- Zero branch: the center vanishes exactly at the coordinates with maximum `0`. -/
theorem center_eq_zero_iff (hne : (poly K G g).Nonempty) (i : Fin m) :
    center K G g i = 0 ↔ maxCoord K G g i = 0 := by
  have hm : (0 : K) < m := by exact_mod_cast i.pos
  have hlo := maxCoord_div_le_center hne i
  have hhi := center_le_maxCoord hne i
  have hM := maxCoord_nonneg hne i
  constructor
  · intro h
    rw [h, div_le_iff₀ hm, zero_mul] at hlo
    exact le_antisymm hlo hM
  · intro h
    rw [h, zero_div] at hlo
    rw [h] at hhi
    exact le_antisymm hhi hlo

theorem center_pos_iff (hne : (poly K G g).Nonempty) (i : Fin m) :
    0 < center K G g i ↔ 0 < maxCoord K G g i := by
  have h0 : 0 ≤ center K G g i := (center_mem hne).2 i
  rw [h0.lt_iff_ne', (maxCoord_nonneg hne i).lt_iff_ne', Ne, Ne, center_eq_zero_iff hne i]

/-- A point within `M i / (2m)` of the center in the `i`-th coordinate keeps the slack
`M i / (2m)`, in particular it is nonnegative there. -/
theorem div_two_le_of_abs_sub_center_le (hne : (poly K G g).Nonempty) {i : Fin m} {x : K}
    (hx : |x - center K G g i| ≤ maxCoord K G g i / (2 * m)) :
    maxCoord K G g i / (2 * m) ≤ x := by
  have hm : (0 : K) < m := by exact_mod_cast i.pos
  have hlo := maxCoord_div_le_center hne i
  have h2 : maxCoord K G g i / m = 2 * (maxCoord K G g i / (2 * m)) := by
    field_simp
  have := (abs_le.1 hx).1
  linarith

/-- Simultaneous slack for a polyhedron whose coordinates are bounded above: the maxima over `Q`
are `maxCoord K G g i`, and the center satisfies the bounds of the lemma. -/
theorem isGreatest_and_center (hne : (poly K G g).Nonempty)
    (hb : ∀ j, BddAbove ((fun x : Fin m → K => x j) '' poly K G g)) (i : Fin m) :
    IsGreatest ((fun x : Fin m → K => x i) '' poly K G g) (maxCoord K G g i) ∧
      maxCoord K G g i / m ≤ center K G g i ∧ center K G g i ≤ maxCoord K G g i :=
  ⟨isGreatest_maxCoord hne hb i, maxCoord_div_le_center hne i, center_le_maxCoord hne i⟩

end Poly

/-! ### The real relaxation -/

section Real

variable {k : ℕ} {G : Matrix (Fin k) (Fin m) ℤ} {g : Fin k → ℤ}

/-- **Lemma (Center)** for a bounded nonempty real relaxation: the rational center lies in
`relax G g`, the real maximum of the `i`-th coordinate is the rational number `maxCoord ℚ G g i`,
and `M i / m ≤ p i ≤ M i`. -/
theorem relax_center (hb : Bornology.IsBounded (relax G g)) (hne : (relax G g).Nonempty) :
    (fun j => (center ℚ G g j : ℝ)) ∈ relax G g ∧
      ∀ i, IsGreatest ((fun x : Fin m → ℝ => x i) '' relax G g) (maxCoord ℚ G g i : ℝ) ∧
        maxCoord ℚ G g i / m ≤ center ℚ G g i ∧ center ℚ G g i ≤ maxCoord ℚ G g i := by
  have hneq : (poly ℚ G g).Nonempty := by
    obtain ⟨c, hc⟩ := relax_nonempty_iff.1 hne
    exact ⟨c, (mem_feasible.1 hc).2⟩
  refine ⟨?_, fun i => ⟨relax_isGreatest_maxCoord hb hne i, maxCoord_div_le_center hneq i,
    center_le_maxCoord hneq i⟩⟩
  rw [← poly_real]
  exact (cast_mem_poly_iff (K := ℝ)).2 (center_mem hneq)

/-- The statement of the text: a bounded nonempty relaxation has a point `p` (with rational
coordinates) such that `M i / m ≤ p i ≤ M i` for the coordinate maxima `M i` over `relax G g`. -/
theorem exists_center_relax (hb : Bornology.IsBounded (relax G g))
    (hne : (relax G g).Nonempty) :
    ∃ p : Fin m → ℚ, (fun j => (p j : ℝ)) ∈ relax G g ∧
      ∀ i (M : ℝ), IsGreatest ((fun x : Fin m → ℝ => x i) '' relax G g) M →
        M / m ≤ p i ∧ (p i : ℝ) ≤ M := by
  obtain ⟨hmem, h⟩ := relax_center hb hne
  refine ⟨center ℚ G g, hmem, fun i M hM => ?_⟩
  obtain ⟨hG, hlo, hhi⟩ := h i
  rw [hM.unique hG]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

end Real

/-! ## Boundary examples -/

section Examples

/-- No columns: the center is the empty vector and lies in `Q = {()}`. -/
example : center ℚ (0 : Matrix (Fin 1) (Fin 0) ℤ) ![0] ∈ poly ℚ (0 : Matrix (Fin 1) (Fin 0) ℤ) ![0] :=
  center_mem ⟨Fin.elim0, by simp [mem_poly, cmat, cvec, funext_iff]⟩

/-- `Vertices.flat`: `x₁ + x₂ = 0`, `x₃ + x₄ = 3`. The coordinates `x₁, x₂` vanish on `Q`, so the
center vanishes there, while `x₃, x₄` get the slack `M / 4 > 0`. -/
theorem flat_poly {x : Fin 4 → ℚ} (hx : x ∈ poly ℚ flat ![0, 3]) :
    x 0 + x 1 = 0 ∧ x 2 + x 3 = 3 ∧ ∀ j, 0 ≤ x j := by
  obtain ⟨h, hnn⟩ := hx
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [flat, mulVec, dotProduct, Fin.sum_univ_four] at h0 h1
  exact ⟨h0, h1, hnn⟩

theorem flat_mem : (![0, 0, 3, 0] : Fin 4 → ℚ) ∈ poly ℚ flat ![0, 3] := by
  refine ⟨?_, fun j => by fin_cases j <;> simp⟩
  funext i; fin_cases i <;> simp [flat, mulVec, dotProduct, Fin.sum_univ_four]

example : center ℚ flat ![0, 3] 0 = 0 ∧ center ℚ flat ![0, 3] 1 = 0 := by
  have hne : (poly ℚ flat ![0, 3]).Nonempty := ⟨_, flat_mem⟩
  refine ⟨(center_eq_zero_iff hne 0).2 (maxCoord_eq_zero_of_vanish fun x hx => ?_),
    (center_eq_zero_iff hne 1).2 (maxCoord_eq_zero_of_vanish fun x hx => ?_)⟩ <;>
  · obtain ⟨h, -, hnn⟩ := flat_poly hx
    have := hnn 0; have := hnn 1
    linarith

example : 3 / 4 ≤ center ℚ flat ![0, 3] 2 := by
  have hne : (poly ℚ flat ![0, 3]).Nonempty := ⟨_, flat_mem⟩
  have hM : maxCoord ℚ flat ![0, 3] 2 = 3 := by
    have hb : ∀ j, BddAbove ((fun x : Fin 4 → ℚ => x j) '' poly ℚ flat ![0, 3]) := by
      intro j
      refine ⟨3, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨h0, h1, hnn⟩ := flat_poly hx
      have := hnn 0; have := hnn 1; have := hnn 2; have := hnn 3
      fin_cases j <;> simp <;> linarith
    refine (isGreatest_maxCoord hne hb 2).unique ⟨⟨_, flat_mem, by simp⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨-, h1, hnn⟩ := flat_poly hx
    have := hnn 3
    simp only
    linarith
  have := maxCoord_div_le_center hne 2
  rw [hM] at this
  norm_num at this ⊢
  linarith

/-- The strip `x₁ + x₂ + x₃ = 4`, `x₃ + x₄ = 1` of the text (`N = 4`, `s = 1`) with maxima
`M = (4, 4, 1, 1)`. -/
def strip : Matrix (Fin 2) (Fin 4) ℤ := !![1, 1, 1, 0; 0, 0, 1, 1]

/-- The four maximizers chosen in the text; three of them lie on the face `x₃ = 0`. -/
def stripMax : Fin 4 → Fin 4 → ℚ := ![![4, 0, 0, 1], ![0, 4, 0, 1], ![0, 3, 1, 0], ![4, 0, 0, 1]]

theorem strip_poly {x : Fin 4 → ℚ} :
    x ∈ poly ℚ strip ![4, 1] ↔ x 0 + x 1 + x 2 = 4 ∧ x 2 + x 3 = 1 ∧ ∀ j, 0 ≤ x j := by
  constructor
  · rintro ⟨h, hnn⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [strip, mulVec, dotProduct, Fin.sum_univ_four] at h0 h1
    exact ⟨by linarith, h1, hnn⟩
  · rintro ⟨h0, h1, hnn⟩
    refine ⟨?_, hnn⟩
    funext i; fin_cases i <;> simp [strip, mulVec, dotProduct, Fin.sum_univ_four] <;> linarith

theorem stripMax_mem (i : Fin 4) : stripMax i ∈ poly ℚ strip ![4, 1] := by
  rw [strip_poly]
  fin_cases i <;> refine ⟨by norm_num [stripMax], by simp [stripMax], fun j => ?_⟩ <;>
    fin_cases j <;> simp [stripMax]

theorem strip_isGreatest (i : Fin 4) :
    IsGreatest ((fun x : Fin 4 → ℚ => x i) '' poly ℚ strip ![4, 1]) (![4, 4, 1, 1] i) := by
  refine ⟨⟨stripMax i, stripMax_mem i, by fin_cases i <;> simp [stripMax]⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨h0, h1, hnn⟩ := strip_poly.1 hx
  have := hnn 0; have := hnn 1; have := hnn 2; have := hnn 3
  fin_cases i <;> simp <;> linarith

/-- Their mean is `(2, 7/4, 1/4, 3/4)`: a point of `Q` with `p₃ = 1/4 = M₃ / 4`, so the lower bound
`M i / m` of the lemma is attained. -/
example : mean stripMax = ![2, 7 / 4, 1 / 4, 3 / 4] ∧ mean stripMax ∈ poly ℚ strip ![4, 1] ∧
    ∀ i, ![4, 4, 1, 1] i / 4 ≤ mean stripMax i ∧ mean stripMax i ≤ ![4, 4, 1, 1] i := by
  have hS : Convex ℚ (poly ℚ strip ![4, 1]) := convex_poly
  refine ⟨?_, mean_mem hS ⟨_, stripMax_mem 0⟩ stripMax_mem, fun i => ⟨?_, ?_⟩⟩
  · funext j; fin_cases j <;> simp [mean_apply, stripMax, Fin.sum_univ_four] <;> norm_num
  · have := div_le_mean (fun i j => (stripMax_mem i).2 j) i
    have h : stripMax i i = ![4, 4, 1, 1] i := by fin_cases i <;> simp [stripMax]
    rw [h] at this
    exact_mod_cast this
  · exact mean_le (fun i' j => (strip_isGreatest j).2 ⟨_, stripMax_mem i', rfl⟩) i

end Examples

end Center

end LinearFiber
