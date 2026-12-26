module

public import LinearFiber.Order
public import LinearFiber.Center

/-!
# An inner box

Given a nonempty polyhedron `Q = poly K G g`, its coordinate maxima `M i = maxCoord K G g i`,
a center `p = center K G g` with simultaneous slack `M i / m ≤ p i ≤ M i`, and a recovery map
`P : Recovery G sel` obtained from an order sorted by increasing `M`, let `C_* ≥ 1` bound the row
sums `∑ t, |P.coef i t|` and set `δ = 1 / (2 m C_*)`.

The inner box and outer box in the free coordinates `sel` are
* `innerBox sel p M δ = ∏ t, [p (sel t) - δ M (sel t), p (sel t) + δ M (sel t)]`,
* `outerBox sel M = ∏ t, [0, M (sel t)]`.

Main results:

* `coefBound G` (`≥ 1`) and `matDelta G = 1 / (2 m coefBound G)` depend on the matrix `G` only
  and bound every row sum `∑ t, |P.coef i t|` across all coordinate orders (`sum_abs_coef_le_coefBound`).
  `exists_family_coefBound` provides a single constant `C_* ≥ 1` for any finite family of matrices.
* `abs_sub_point_le`: for any `y ∈ innerBox sel p M (delta m C_*)`, the recovered point
  `x = P.point g y` satisfies `|x i - p i| ≤ M i / (2 m)`. When `M i = 0` and `p i = 0`, every
  summand vanishes and `x i = 0` (`point_apply_eq_zero_of_max_eq_zero`); otherwise
  `M i / (2 m) ≤ x i` (`div_two_le_point`), so `x` is nonnegative and lies in `Q`.
* `poly_box_containment` / `poly_box_containment_default`:
  `innerBox ⊆ (fun x => x ∘ sel) '' poly K G g ⊆ outerBox`.
* `numer_affineBox_nonneg_of_mem_innerBox`: for a rational recovery, any natural tuple in the inner
  box has nonnegative numerators in `Recovery.affineBox`.
* `relax_box_containment` / `relax_box_containment_default`: the real relaxation version for a
  bounded nonempty `relax G g`, using the rational center, rational maxima, and rational recovery
  transported to `ℝ`.
-/

@[expose] public section

open Matrix

namespace LinearFiber

namespace Inner

open _root_.LinearFiber.Order Vertices Center

/-! ## Boxes and radius factor -/

section Boxes

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {m d : ℕ}

/-- The radius factor `δ = 1 / (2 m C_*)`. For `m = 0` this is `0`. -/
def delta (m : ℕ) (Cstar : K) : K := 1 / (2 * (m : K) * Cstar)

theorem delta_nonneg {Cstar : K} (hC : 0 ≤ Cstar) : 0 ≤ delta m Cstar := by
  unfold delta
  positivity

theorem delta_pos (hm : 0 < m) {Cstar : K} (hC : 0 < Cstar) : 0 < delta m Cstar := by
  unfold delta
  have hm' : (0 : K) < m := by exact_mod_cast hm
  positivity

theorem delta_mul_eq {Cstar : K} (hC : Cstar ≠ 0) (hm : 0 < m) :
    delta m Cstar * Cstar = 1 / (2 * (m : K)) := by
  unfold delta
  have hm' : (m : K) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  field_simp

/-- The inner box `∏ t, [p (sel t) - δ M (sel t), p (sel t) + δ M (sel t)]`. -/
def innerBox (sel : Fin d → Fin m) (p M : Fin m → K) (δ : K) : Set (Fin d → K) :=
  Set.pi Set.univ fun t => Set.Icc (p (sel t) - δ * M (sel t)) (p (sel t) + δ * M (sel t))

/-- The outer box `∏ t, [0, M (sel t)]`. -/
def outerBox (sel : Fin d → Fin m) (M : Fin m → K) : Set (Fin d → K) :=
  Set.pi Set.univ fun t => Set.Icc 0 (M (sel t))

omit [IsStrictOrderedRing K] in
theorem mem_innerBox {sel : Fin d → Fin m} {p M : Fin m → K} {δ : K} {y : Fin d → K} :
    y ∈ innerBox sel p M δ ↔
      ∀ t, p (sel t) - δ * M (sel t) ≤ y t ∧ y t ≤ p (sel t) + δ * M (sel t) := by
  simp only [innerBox, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]

theorem mem_innerBox_iff_abs {sel : Fin d → Fin m} {p M : Fin m → K} {δ : K} {y : Fin d → K} :
    y ∈ innerBox sel p M δ ↔ ∀ t, |y t - p (sel t)| ≤ δ * M (sel t) := by
  rw [mem_innerBox]
  refine forall_congr' fun t => ?_
  rw [abs_sub_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

omit [IsStrictOrderedRing K] in
theorem mem_outerBox {sel : Fin d → Fin m} {M : Fin m → K} {y : Fin d → K} :
    y ∈ outerBox sel M ↔ ∀ t, 0 ≤ y t ∧ y t ≤ M (sel t) := by
  simp only [outerBox, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Each axis of the inner box is an interval of length `2 δ M (sel t)`. -/
theorem innerBox_interval_length (sel : Fin d → Fin m) (p M : Fin m → K) (δ : K) (t : Fin d) :
    (p (sel t) - δ * M (sel t)) + 2 * δ * M (sel t) = p (sel t) + δ * M (sel t) := by
  ring

theorem center_comp_mem_innerBox (sel : Fin d → Fin m) (p : Fin m → K) {M : Fin m → K}
    (hM : ∀ i, 0 ≤ M i) {δ : K} (hδ : 0 ≤ δ) : p ∘ sel ∈ innerBox sel p M δ := by
  rw [mem_innerBox_iff_abs]
  intro t
  simp only [Function.comp_apply, sub_self, abs_zero]
  exact mul_nonneg hδ (hM (sel t))

theorem cast_mem_innerBox_iff {sel : Fin d → Fin m} {p M : Fin m → ℚ} {δ : ℚ} {y : Fin d → ℚ} :
    (fun t => (y t : K)) ∈ innerBox sel (fun i => (p i : K)) (fun i => (M i : K)) (δ : K) ↔
      y ∈ innerBox sel p M δ := by
  simp only [mem_innerBox]
  refine forall_congr' fun t => ?_
  exact_mod_cast Iff.rfl

theorem cast_mem_outerBox_iff {sel : Fin d → Fin m} {M : Fin m → ℚ} {y : Fin d → ℚ} :
    (fun t => (y t : K)) ∈ outerBox sel (fun i => (M i : K)) ↔ y ∈ outerBox sel M := by
  simp only [mem_outerBox]
  refine forall_congr' fun t => ?_
  exact_mod_cast Iff.rfl

end Boxes

/-! ## Row-sum bounds depending only on the fixed matrix -/

section Bounds

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {k m : ℕ}

/-- A constant `C_* ≥ 1`, depending only on `G`, bounding every row sum `∑ t, |C_{it}|` across all
coordinate orders. -/
noncomputable def coefBound (G : Matrix (Fin k) (Fin m) K) : K :=
  max 1 (((List.finRange m).permutations.map fun l => ∑ i, ∑ t, |Order.coefOf G l i t|).sum)

omit [IsStrictOrderedRing K] in
theorem one_le_coefBound (G : Matrix (Fin k) (Fin m) K) : 1 ≤ coefBound G :=
  le_max_left _ _

theorem coefBound_pos (G : Matrix (Fin k) (Fin m) K) : 0 < coefBound G :=
  lt_of_lt_of_le zero_lt_one (one_le_coefBound G)

/-- Every row sum `∑ t, |P.coef i t|` of every recovery of every coordinate order is at most
`coefBound G`. -/
theorem sum_abs_coef_le_coefBound (G : Matrix (Fin k) (Fin m) K) {l : List (Fin m)}
    (hl : l.Perm (List.finRange m)) (P : Recovery G (select G l).get) (i : Fin m) :
    ∑ t, |P.coef i t| ≤ coefBound G := by
  have hall : ∀ j, j ∈ l := fun j => hl.symm.subset (List.mem_finRange j)
  have hP : P.coef = Order.coefOf G l := by
    rw [Order.coefOf, dite_eq_left hall]
    exact P.coef_eq _
  rw [hP]
  refine le_trans ?_ (le_max_right 1 _)
  calc ∑ t, |Order.coefOf G l i t|
      ≤ ∑ i', ∑ t, |Order.coefOf G l i' t| :=
        Finset.single_le_sum (f := fun i' => ∑ t, |Order.coefOf G l i' t|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    _ ≤ _ := List.single_le_sum
        (fun _ hx => by
          obtain ⟨l', _, rfl⟩ := List.mem_map.1 hx
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        _ (List.mem_map.2 ⟨l, List.mem_permutations.2 hl, rfl⟩)

/-- The radius factor `δ = 1 / (2 m coefBound G)`, depending on `G` only. -/
noncomputable def matDelta (G : Matrix (Fin k) (Fin m) K) : K := delta m (coefBound G)

theorem matDelta_nonneg (G : Matrix (Fin k) (Fin m) K) : 0 ≤ matDelta G :=
  delta_nonneg (coefBound_pos G).le

theorem matDelta_pos (hm : 0 < m) (G : Matrix (Fin k) (Fin m) K) : 0 < matDelta G :=
  delta_pos hm (coefBound_pos G)

/-- Existence of a row-sum bound `C_* ≥ 1` depending only on `G`. -/
theorem exists_coefBound (G : Matrix (Fin k) (Fin m) K) :
    ∃ Cstar : K, 1 ≤ Cstar ∧ ∀ l : List (Fin m), l.Perm (List.finRange m) →
      ∀ P : Recovery G (select G l).get, ∀ i, ∑ t, |P.coef i t| ≤ Cstar :=
  ⟨coefBound G, one_le_coefBound G, fun _ hl P i => sum_abs_coef_le_coefBound G hl P i⟩

/-- Existence of a single row-sum bound `C_* ≥ 1` across any finite family of matrices (for instance
all augmented stacks of a fixed matrix). -/
theorem exists_family_coefBound (F : Finset (Matrix (Fin k) (Fin m) K)) :
    ∃ Cstar : K, 1 ≤ Cstar ∧ ∀ G ∈ F, ∀ l : List (Fin m), l.Perm (List.finRange m) →
      ∀ P : Recovery G (select G l).get, ∀ i, ∑ t, |P.coef i t| ≤ Cstar := by
  refine ⟨max 1 (∑ G ∈ F, coefBound G), le_max_left _ _, fun G hG l hl P i => ?_⟩
  refine le_trans (sum_abs_coef_le_coefBound G hl P i) (le_trans ?_ (le_max_right 1 _))
  exact Finset.single_le_sum (fun G' _ => (coefBound_pos G').le) hG

/-- Transporting a rational row-sum bound along `Recovery.ratCast`. -/
theorem sum_abs_ratCast_coef_le {G : Matrix (Fin k) (Fin m) ℤ} {d : ℕ} {sel : Fin d → Fin m}
    (P : Recovery (cmat ℚ G) sel) {Cstar : ℚ} {i : Fin m}
    (hC : ∑ t, |P.coef i t| ≤ Cstar) :
    ∑ t, |(P.ratCast K).coef i t| ≤ (Cstar : K) := by
  have hcast : ∑ t, |(P.ratCast K).coef i t| = ((∑ t, |P.coef i t| : ℚ) : K) := by
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Rat.cast_abs]
    rfl
  rw [hcast]
  exact_mod_cast hC

end Bounds

/-! ## Core containment estimate -/

section Core

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {k m d : ℕ} {G : Matrix (Fin k) (Fin m) K} {g : Fin k → K} {sel : Fin d → Fin m}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Difference of recovered points at `y` and `p ∘ sel`. -/
theorem point_sub_eq (P : Recovery G sel) {p : Fin m → K} (hp : G *ᵥ p = g) (y : Fin d → K)
    (i : Fin m) : P.point g y i - p i = ∑ t, P.coef i t * (y t - p (sel t)) := by
  have hpeq := congrFun (P.eq_point p) i
  rw [hp] at hpeq
  have hsub : P.point g y i - p i = (P.coef *ᵥ y) i - (P.coef *ᵥ (p ∘ sel)) i := by
    conv_lhs => rw [hpeq]
    simp only [Recovery.point, Pi.add_apply]
    ring
  rw [hsub]
  simp only [mulVec, dotProduct, Function.comp_apply, ← Finset.sum_sub_distrib, ← mul_sub]

/-- Core deviation bound: for `y` in the inner box around `p`, each recovered coordinate `x i`
satisfies `|x i - p i| ≤ M i / (2 m)`. -/
theorem abs_sub_point_le (P : Recovery G sel) {p M : Fin m → K} (hp : G *ᵥ p = g)
    (hM : ∀ i, 0 ≤ M i) (hord : ∀ i t, P.coef i t ≠ 0 → M (sel t) ≤ M i)
    {Cstar : K} (hCpos : 0 < Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar)
    {y : Fin d → K} (hy : y ∈ innerBox sel p M (delta m Cstar)) (i : Fin m) :
    |P.point g y i - p i| ≤ M i / (2 * m) := by
  have hy' := mem_innerBox_iff_abs.1 hy
  have hδ : 0 ≤ delta m Cstar := delta_nonneg hCpos.le
  rw [point_sub_eq P hp y i]
  calc |∑ t, P.coef i t * (y t - p (sel t))|
      ≤ ∑ t, |P.coef i t * (y t - p (sel t))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t, |P.coef i t| * |y t - p (sel t)| := by simp only [abs_mul]
    _ ≤ ∑ t, |P.coef i t| * (delta m Cstar * M (sel t)) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hy' t) (abs_nonneg _)
    _ ≤ ∑ t, |P.coef i t| * (delta m Cstar * M i) := by
        refine Finset.sum_le_sum fun t _ => ?_
        by_cases hct : P.coef i t = 0
        · simp [hct]
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hord i t hct) hδ) (abs_nonneg _)
    _ = (∑ t, |P.coef i t|) * (delta m Cstar * M i) := (Finset.sum_mul ..).symm
    _ ≤ Cstar * (delta m Cstar * M i) :=
        mul_le_mul_of_nonneg_right (hC i) (mul_nonneg hδ (hM i))
    _ = (delta m Cstar * Cstar) * M i := by ring
    _ = M i / (2 * m) := by
        rw [delta_mul_eq hCpos.ne' i.pos]
        ring

/-- When `M i = 0` and `p i = 0`, every point of the inner box recovers `x i = 0`. -/
theorem point_apply_eq_zero_of_max_eq_zero (P : Recovery G sel) {p M : Fin m → K}
    (hp : G *ᵥ p = g) (hM : ∀ i, 0 ≤ M i) (hord : ∀ i t, P.coef i t ≠ 0 → M (sel t) ≤ M i)
    {Cstar : K} (hCpos : 0 < Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar)
    {y : Fin d → K} (hy : y ∈ innerBox sel p M (delta m Cstar)) {i : Fin m}
    (hMi : M i = 0) (hpi : p i = 0) : P.point g y i = 0 := by
  have h := abs_sub_point_le P hp hM hord hCpos hC hy i
  rw [hMi, hpi, sub_zero, zero_div] at h
  exact abs_nonpos_iff.1 h

/-- Simultaneous slack gives `M i / (2 m) ≤ x i` for every recovered coordinate. -/
theorem div_two_le_point (P : Recovery G sel) {p M : Fin m → K} (hp : G *ᵥ p = g)
    (hM : ∀ i, 0 ≤ M i) (hp_lo : ∀ i, M i / m ≤ p i)
    (hord : ∀ i t, P.coef i t ≠ 0 → M (sel t) ≤ M i)
    {Cstar : K} (hCpos : 0 < Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar)
    {y : Fin d → K} (hy : y ∈ innerBox sel p M (delta m Cstar)) (i : Fin m) :
    M i / (2 * m) ≤ P.point g y i := by
  have hm : (0 : K) < m := by exact_mod_cast i.pos
  have h := (abs_le.1 (abs_sub_point_le P hp hM hord hCpos hC hy i)).1
  have hlo := hp_lo i
  have h2 : M i / m = 2 * (M i / (2 * m)) := by field_simp
  linarith

/-- Nonnegativity of every recovered coordinate from the inner box. -/
theorem point_nonneg (P : Recovery G sel) {p M : Fin m → K} (hp : G *ᵥ p = g)
    (hM : ∀ i, 0 ≤ M i) (hp_lo : ∀ i, M i / m ≤ p i)
    (hord : ∀ i t, P.coef i t ≠ 0 → M (sel t) ≤ M i)
    {Cstar : K} (hCpos : 0 < Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar)
    {y : Fin d → K} (hy : y ∈ innerBox sel p M (delta m Cstar)) (i : Fin m) :
    0 ≤ P.point g y i := by
  have hm : (0 : K) < m := by exact_mod_cast i.pos
  exact le_trans (div_nonneg (hM i) (by positivity))
    (div_two_le_point P hp hM hp_lo hord hCpos hC hy i)

/-- Every `y` in the inner box recovers a nonnegative solution of `G x = g`. -/
theorem point_mem_general (P : Recovery G sel) {p M : Fin m → K} (hp : G *ᵥ p = g)
    (hM : ∀ i, 0 ≤ M i) (hp_lo : ∀ i, M i / m ≤ p i)
    (hord : ∀ i t, P.coef i t ≠ 0 → M (sel t) ≤ M i)
    {Cstar : K} (hCpos : 0 < Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar)
    {y : Fin d → K} (hy : y ∈ innerBox sel p M (delta m Cstar)) :
    G *ᵥ P.point g y = g ∧ ∀ i, 0 ≤ P.point g y i :=
  ⟨P.mulVec_point ⟨p, hp⟩ y, point_nonneg P hp hM hp_lo hord hCpos hC hy⟩

/-- General inner containment: `B_in ⊆ {x ∘ sel : G x = g, x ≥ 0}`. -/
theorem innerBox_subset_proj_general (P : Recovery G sel) {p M : Fin m → K} (hp : G *ᵥ p = g)
    (hM : ∀ i, 0 ≤ M i) (hp_lo : ∀ i, M i / m ≤ p i)
    (hord : ∀ i t, P.coef i t ≠ 0 → M (sel t) ≤ M i)
    {Cstar : K} (hCpos : 0 < Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar) :
    innerBox sel p M (delta m Cstar) ⊆
      (fun x => x ∘ sel) '' {x | G *ᵥ x = g ∧ ∀ i, 0 ≤ x i} := fun y hy =>
  ⟨P.point g y, point_mem_general P hp hM hp_lo hord hCpos hC hy, P.point_comp ⟨p, hp⟩ y⟩

/-- General outer containment: `{x ∘ sel : x ∈ Q} ⊆ B_out` whenever `0 ≤ x i ≤ M i` on `Q`. -/
theorem proj_subset_outerBox_general {Q : Set (Fin m → K)} {M : Fin m → K}
    (hQ : ∀ x ∈ Q, ∀ i, 0 ≤ x i ∧ x i ≤ M i) :
    (fun x => x ∘ sel) '' Q ⊆ outerBox sel M := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_outerBox]
  intro t
  exact hQ x hx (sel t)

end Core

/-! ## Containment for the polyhedron `poly K G g` -/

section Poly

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {k m : ℕ} {G : Matrix (Fin k) (Fin m) ℤ} {g : Fin k → ℤ}

/-- Every `y` in the inner box around `center K G g` recovers a point of `poly K G g`.
No boundedness assumption is needed here. -/
theorem point_mem_poly (hne : (poly K G g).Nonempty)
    {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hs : l.Pairwise fun a b => maxCoord K G g a ≤ maxCoord K G g b)
    (P : Recovery (cmat K G) (select (cmat K G) l).get)
    {Cstar : K} (hCpos : 0 < Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar)
    {y : Fin (select (cmat K G) l).length → K}
    (hy : y ∈ innerBox (select (cmat K G) l).get (center K G g) (maxCoord K G g) (delta m Cstar)) :
    P.point (cvec K g) y ∈ poly K G g :=
  point_mem_general P (center_mem hne).1 (maxCoord_nonneg hne) (maxCoord_div_le_center hne)
    (fun _ _ h => coef_ne_zero_le (maxCoord K G g) hl hs P h) hCpos hC hy

/-- The same statement using the canonical order `order (maxCoord K G g)` and the matrix-only
bound `coefBound (cmat K G)`. -/
theorem point_mem_poly_default (hne : (poly K G g).Nonempty)
    (P : Recovery (cmat K G) (select (cmat K G) (order (maxCoord K G g))).get)
    {y : Fin (select (cmat K G) (order (maxCoord K G g))).length → K}
    (hy : y ∈ innerBox (select (cmat K G) (order (maxCoord K G g))).get
      (center K G g) (maxCoord K G g) (matDelta (cmat K G))) :
    P.point (cvec K g) y ∈ poly K G g :=
  point_mem_poly hne (mem_order _) (pairwise_order_le _) P (coefBound_pos _)
    (fun i => sum_abs_coef_le_coefBound _ (perm_order _) P i) hy

/-- `B_in ⊆ {x ∘ sel : x ∈ poly K G g}` (no boundedness needed). -/
theorem innerBox_subset_proj_poly (hne : (poly K G g).Nonempty)
    {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hs : l.Pairwise fun a b => maxCoord K G g a ≤ maxCoord K G g b)
    (P : Recovery (cmat K G) (select (cmat K G) l).get)
    {Cstar : K} (hCpos : 0 < Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar) :
    innerBox (select (cmat K G) l).get (center K G g) (maxCoord K G g) (delta m Cstar) ⊆
      (fun x => x ∘ (select (cmat K G) l).get) '' poly K G g :=
  innerBox_subset_proj_general P (center_mem hne).1 (maxCoord_nonneg hne)
    (maxCoord_div_le_center hne) (fun _ _ h => coef_ne_zero_le (maxCoord K G g) hl hs P h) hCpos hC

/-- Every point of the inner box has nonnegative coordinates (no boundedness needed). -/
theorem nonneg_of_mem_innerBox (hne : (poly K G g).Nonempty)
    {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hs : l.Pairwise fun a b => maxCoord K G g a ≤ maxCoord K G g b)
    (P : Recovery (cmat K G) (select (cmat K G) l).get)
    {Cstar : K} (hCpos : 0 < Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar)
    {y : Fin (select (cmat K G) l).length → K}
    (hy : y ∈ innerBox (select (cmat K G) l).get (center K G g) (maxCoord K G g) (delta m Cstar))
    (t : Fin (select (cmat K G) l).length) : 0 ≤ y t := by
  obtain ⟨x, hx, rfl⟩ := innerBox_subset_proj_poly hne hl hs P hCpos hC hy
  exact hx.2 _

/-- `{x ∘ sel : x ∈ poly K G g} ⊆ B_out` when every coordinate is bounded above on `poly K G g`. -/
theorem proj_poly_subset_outerBox {d : ℕ} (sel : Fin d → Fin m)
    (hne : (poly K G g).Nonempty)
    (hb : ∀ j, BddAbove ((fun x : Fin m → K => x j) '' poly K G g)) :
    (fun x => x ∘ sel) '' poly K G g ⊆ outerBox sel (maxCoord K G g) :=
  proj_subset_outerBox_general fun x hx i =>
    ⟨hx.2 i, (isGreatest_maxCoord hne hb i).2 ⟨x, hx, rfl⟩⟩

/-- **Lemma (Containment)** over an ordered field `K`: `B_in ⊆ {x ∘ sel : x ∈ Q} ⊆ B_out`. -/
theorem poly_box_containment (hne : (poly K G g).Nonempty)
    (hb : ∀ j, BddAbove ((fun x : Fin m → K => x j) '' poly K G g))
    {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hs : l.Pairwise fun a b => maxCoord K G g a ≤ maxCoord K G g b)
    (P : Recovery (cmat K G) (select (cmat K G) l).get)
    {Cstar : K} (hCpos : 0 < Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar) :
    innerBox (select (cmat K G) l).get (center K G g) (maxCoord K G g) (delta m Cstar) ⊆
        (fun x => x ∘ (select (cmat K G) l).get) '' poly K G g ∧
      (fun x => x ∘ (select (cmat K G) l).get) '' poly K G g ⊆
        outerBox (select (cmat K G) l).get (maxCoord K G g) :=
  ⟨innerBox_subset_proj_poly hne hl hs P hCpos hC, proj_poly_subset_outerBox _ hne hb⟩

/-- **Lemma (Containment)** with the canonical order `order (maxCoord K G g)` and the matrix-only
constant `coefBound (cmat K G)`. -/
theorem poly_box_containment_default (hne : (poly K G g).Nonempty)
    (hb : ∀ j, BddAbove ((fun x : Fin m → K => x j) '' poly K G g))
    (P : Recovery (cmat K G) (select (cmat K G) (order (maxCoord K G g))).get) :
    innerBox (select (cmat K G) (order (maxCoord K G g))).get
        (center K G g) (maxCoord K G g) (matDelta (cmat K G)) ⊆
        (fun x => x ∘ (select (cmat K G) (order (maxCoord K G g))).get) '' poly K G g ∧
      (fun x => x ∘ (select (cmat K G) (order (maxCoord K G g))).get) '' poly K G g ⊆
        outerBox (select (cmat K G) (order (maxCoord K G g))).get (maxCoord K G g) :=
  poly_box_containment hne hb (mem_order _) (pairwise_order_le _) P (coefBound_pos _)
    (fun i => sum_abs_coef_le_coefBound _ (perm_order _) P i)

/-- Every natural tuple in the inner box gives nonnegative numerators in `Recovery.affineBox`. -/
theorem numer_affineBox_nonneg_of_mem_innerBox (hne : (poly ℚ G g).Nonempty)
    {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hs : l.Pairwise fun a b => maxCoord ℚ G g a ≤ maxCoord ℚ G g b)
    (P : Recovery (cmat ℚ G) (select (cmat ℚ G) l).get)
    {Cstar : ℚ} (hCpos : 0 < Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar)
    {w : Fin (select (cmat ℚ G) l).length → ℕ} {hw : ∀ t, 0 < w t}
    {y : Fin (select (cmat ℚ G) l).length → ℕ}
    (hy : (fun t => (y t : ℚ)) ∈
      innerBox (select (cmat ℚ G) l).get (center ℚ G g) (maxCoord ℚ G g) (delta m Cstar))
    (i : Fin m) : 0 ≤ (P.affineBox g w hw).numer y i := by
  have hpt : 0 ≤ P.point (cvec ℚ g) (fun t => (y t : ℚ)) i :=
    (point_mem_poly hne hl hs P hCpos hC hy).2 i
  have hnum := Recovery.cast_numer_affineBox (P := P) (g := g) (w := w) (hw := hw) y i
  have hD : (0 : ℚ) ≤ P.den := by positivity
  have hq : (0 : ℚ) ≤ ((P.affineBox g w hw).numer y i : ℚ) := by
    rw [hnum]
    exact mul_nonneg hD hpt
  exact_mod_cast hq

end Poly

/-! ## Containment for the real relaxation `relax G g` -/

section Real

variable {k m : ℕ} {G : Matrix (Fin k) (Fin m) ℤ} {g : Fin k → ℤ}

/-- Every real point `y` of the inner box (around the rational center, with rational maxima and
rational recovery transported to `ℝ`) recovers a point of `relax G g`. -/
theorem relax_point_mem (hne : (relax G g).Nonempty)
    {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hs : l.Pairwise fun a b => maxCoord ℚ G g a ≤ maxCoord ℚ G g b)
    (P : Recovery (cmat ℚ G) (select (cmat ℚ G) l).get)
    {Cstar : ℚ} (hCpos : 0 < Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar)
    {y : Fin (select (cmat ℚ G) l).length → ℝ}
    (hy : y ∈ innerBox (select (cmat ℚ G) l).get
      (fun i => (center ℚ G g i : ℝ)) (fun i => (maxCoord ℚ G g i : ℝ))
      (delta m (Cstar : ℝ))) :
    (P.ratCast ℝ).point (cvec ℝ g) y ∈ relax G g := by
  have hneq : (poly ℚ G g).Nonempty := by
    obtain ⟨c, hc⟩ := relax_nonempty_iff.1 hne
    exact ⟨c, (mem_feasible.1 hc).2⟩
  have hp_mem : (fun i => (center ℚ G g i : ℝ)) ∈ poly ℝ G g :=
    (cast_mem_poly_iff (K := ℝ)).2 (center_mem hneq)
  have hM : ∀ i, (0 : ℝ) ≤ (maxCoord ℚ G g i : ℝ) := fun i => by
    exact_mod_cast maxCoord_nonneg hneq i
  have hp_lo : ∀ i, (maxCoord ℚ G g i : ℝ) / m ≤ (center ℚ G g i : ℝ) := fun i => by
    exact_mod_cast maxCoord_div_le_center hneq i
  have hord : ∀ i t, (P.ratCast ℝ).coef i t ≠ 0 →
      (maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℝ) ≤ (maxCoord ℚ G g i : ℝ) :=
    fun _ _ h => by exact_mod_cast ratCast_coef_ne_zero_le (maxCoord ℚ G g) hl hs P ℝ h
  rw [← poly_real]
  exact point_mem_general (P.ratCast ℝ) hp_mem.1 hM hp_lo hord (by exact_mod_cast hCpos)
    (fun i => sum_abs_ratCast_coef_le P (hC i)) hy

/-- `B_in ⊆ {x ∘ sel : x ∈ relax G g}` (no boundedness needed). -/
theorem relax_innerBox_subset (hne : (relax G g).Nonempty)
    {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hs : l.Pairwise fun a b => maxCoord ℚ G g a ≤ maxCoord ℚ G g b)
    (P : Recovery (cmat ℚ G) (select (cmat ℚ G) l).get)
    {Cstar : ℚ} (hCpos : 0 < Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar) :
    innerBox (select (cmat ℚ G) l).get
        (fun i => (center ℚ G g i : ℝ)) (fun i => (maxCoord ℚ G g i : ℝ))
        (delta m (Cstar : ℝ)) ⊆
      (fun x => x ∘ (select (cmat ℚ G) l).get) '' relax G g := by
  intro y hy
  have hneq : (poly ℚ G g).Nonempty := by
    obtain ⟨c, hc⟩ := relax_nonempty_iff.1 hne
    exact ⟨c, (mem_feasible.1 hc).2⟩
  have hp_eq : cmat ℝ G *ᵥ (fun i => (center ℚ G g i : ℝ)) = cvec ℝ g :=
    ((cast_mem_poly_iff (K := ℝ)).2 (center_mem hneq)).1
  exact ⟨(P.ratCast ℝ).point (cvec ℝ g) y, relax_point_mem hne hl hs P hCpos hC hy,
    (P.ratCast ℝ).point_comp ⟨_, hp_eq⟩ y⟩

/-- **Lemma (Containment)** for a bounded nonempty real relaxation `relax G g`:
`B_in ⊆ {x ∘ sel : x ∈ relax G g} ⊆ B_out`. -/
theorem relax_box_containment (hb : Bornology.IsBounded (relax G g)) (hne : (relax G g).Nonempty)
    {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hs : l.Pairwise fun a b => maxCoord ℚ G g a ≤ maxCoord ℚ G g b)
    (P : Recovery (cmat ℚ G) (select (cmat ℚ G) l).get)
    {Cstar : ℚ} (hCpos : 0 < Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar) :
    innerBox (select (cmat ℚ G) l).get
        (fun i => (center ℚ G g i : ℝ)) (fun i => (maxCoord ℚ G g i : ℝ))
        (delta m (Cstar : ℝ)) ⊆
        (fun x => x ∘ (select (cmat ℚ G) l).get) '' relax G g ∧
      (fun x => x ∘ (select (cmat ℚ G) l).get) '' relax G g ⊆
        outerBox (select (cmat ℚ G) l).get (fun i => (maxCoord ℚ G g i : ℝ)) := by
  refine ⟨relax_innerBox_subset hne hl hs P hCpos hC, ?_⟩
  exact proj_subset_outerBox_general fun x hx i =>
    ⟨hx.2 i, (relax_isGreatest_maxCoord hb hne i).2 ⟨x, hx, rfl⟩⟩

/-- **Lemma (Containment)** for `relax G g` with the canonical order and the matrix-only constant
`coefBound (cmat ℚ G)`. -/
theorem relax_box_containment_default (hb : Bornology.IsBounded (relax G g))
    (hne : (relax G g).Nonempty)
    (P : Recovery (cmat ℚ G) (select (cmat ℚ G) (order (maxCoord ℚ G g))).get) :
    innerBox (select (cmat ℚ G) (order (maxCoord ℚ G g))).get
        (fun i => (center ℚ G g i : ℝ)) (fun i => (maxCoord ℚ G g i : ℝ))
        (delta m ((coefBound (cmat ℚ G) : ℚ) : ℝ)) ⊆
        (fun x => x ∘ (select (cmat ℚ G) (order (maxCoord ℚ G g))).get) '' relax G g ∧
      (fun x => x ∘ (select (cmat ℚ G) (order (maxCoord ℚ G g))).get) '' relax G g ⊆
        outerBox (select (cmat ℚ G) (order (maxCoord ℚ G g))).get
          (fun i => (maxCoord ℚ G g i : ℝ)) :=
  relax_box_containment hb hne (mem_order _) (pairwise_order_le _) P (coefBound_pos _)
    (fun i => sum_abs_coef_le_coefBound _ (perm_order _) P i)

end Real

/-! ## Boundary examples -/

section Examples

/-- No columns (`m = 0`): `B_in ⊆ {x ∘ sel : x ∈ Q} ⊆ B_out` holds vacuously. -/
example :
    let G : Matrix (Fin 1) (Fin 0) ℤ := 0
    let g : Fin 1 → ℤ := ![0]
    let l := order (maxCoord ℚ G g)
    innerBox (select (cmat ℚ G) l).get (center ℚ G g) (maxCoord ℚ G g) (matDelta (cmat ℚ G)) ⊆
        (fun x => x ∘ (select (cmat ℚ G) l).get) '' poly ℚ G g ∧
      (fun x => x ∘ (select (cmat ℚ G) l).get) '' poly ℚ G g ⊆
        outerBox (select (cmat ℚ G) l).get (maxCoord ℚ G g) := by
  intro G g l
  have hne : (poly ℚ G g).Nonempty := ⟨Fin.elim0, by simp [mem_poly, cmat, cvec, funext_iff, G, g]⟩
  have hb : ∀ j : Fin 0, BddAbove ((fun x : Fin 0 → ℚ => x j) '' poly ℚ G g) := fun j => j.elim0
  exact poly_box_containment_default hne hb (recovery (cmat ℚ G) (mem_order (maxCoord ℚ G g)))

/-- Zero-dimensional kernel (`G = 1`, `g = ![2, 3]`): nothing is selected (`d = 0`), and the empty
tuple recovers `![2, 3] ∈ Q`. -/
example :
    let G : Matrix (Fin 2) (Fin 2) ℤ := 1
    let g : Fin 2 → ℤ := ![2, 3]
    let l := order (maxCoord ℚ G g)
    innerBox (select (cmat ℚ G) l).get (center ℚ G g) (maxCoord ℚ G g) (matDelta (cmat ℚ G)) ⊆
        (fun x => x ∘ (select (cmat ℚ G) l).get) '' poly ℚ G g ∧
      (fun x => x ∘ (select (cmat ℚ G) l).get) '' poly ℚ G g ⊆
        outerBox (select (cmat ℚ G) l).get (maxCoord ℚ G g) := by
  intro G g l
  have hmem : (![2, 3] : Fin 2 → ℚ) ∈ poly ℚ G g := by
    refine ⟨?_, fun j => by fin_cases j <;> norm_num⟩
    funext i; fin_cases i <;> simp [G, g]
  have hne : (poly ℚ G g).Nonempty := ⟨_, hmem⟩
  have hb : ∀ j, BddAbove ((fun x : Fin 2 → ℚ => x j) '' poly ℚ G g) := by
    intro j
    refine ⟨3, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x = ![2, 3] := by
      have h := hx.1
      have h1 : G.map (Int.cast : ℤ → ℚ) = (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [G]
      rw [h1, one_mulVec] at h
      funext i
      have hi := congrFun h i
      fin_cases i <;> simpa [g] using hi
    subst hx'
    fin_cases j <;> norm_num
  exact poly_box_containment_default hne hb (recovery (cmat ℚ G) (mem_order (maxCoord ℚ G g)))

/-- `Vertices.flat`: `x₁ + x₂ = 0`, `x₃ + x₄ = 3`. Coordinates `x₁, x₂` vanish identically on `Q`,
so every `y` in the inner box recovers `x₁ = x₂ = 0` and lies in `Q`. -/
example (P : Recovery (cmat ℚ flat) (select (cmat ℚ flat) (order (maxCoord ℚ flat ![0, 3]))).get)
    (y : Fin (select (cmat ℚ flat) (order (maxCoord ℚ flat ![0, 3]))).length → ℚ)
    (hy : y ∈ innerBox (select (cmat ℚ flat) (order (maxCoord ℚ flat ![0, 3]))).get
      (center ℚ flat ![0, 3]) (maxCoord ℚ flat ![0, 3]) (matDelta (cmat ℚ flat))) :
    P.point (cvec ℚ ![0, 3]) y ∈ poly ℚ flat ![0, 3] ∧
      P.point (cvec ℚ ![0, 3]) y 0 = 0 ∧ P.point (cvec ℚ ![0, 3]) y 1 = 0 := by
  have hne : (poly ℚ flat ![0, 3]).Nonempty := ⟨_, flat_mem⟩
  have hpt := point_mem_poly_default hne P hy
  have h01 := flat_poly hpt
  have hnn0 := h01.2.2 0
  have hnn1 := h01.2.2 1
  exact ⟨hpt, by linarith [h01.1], by linarith [h01.1]⟩

/-- Explicit recovery for the strip `x₁ + x₂ + x₃ = 4`, `x₃ + x₄ = 1` with free coordinates
`sel = ![2, 0]` (`x₃, x₁`), giving `x = (y₁, 4 - y₀ - y₁, y₀, 1 - y₀)`. -/
def stripRecovery : Recovery (cmat ℚ strip) (![2, 0] : Fin 2 → Fin 4) where
  base := !![0, 0; 1, 0; 0, 0; 0, 1]
  coef := !![0, 1; -1, -1; 1, 0; -1, 0]
  base_mul_add := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [strip, cmat, selMat, Fin.sum_univ_two]
  mul_coef := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [strip, cmat, Matrix.mul_apply, Fin.sum_univ_four]
  selMat_mul_coef := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [selMat, Matrix.mul_apply, Fin.sum_univ_four]

/-- On the strip with `M = (4, 4, 1, 1)`, center `p = (2, 7/4, 1/4, 3/4)` from the text, and
row-sum bound `C_* = 2` (`δ = 1 / 16`), the inner box is `[3/16, 5/16] × [7/4, 9/4]`, and every
point in it recovers a point of `poly ℚ strip ![4, 1]`. -/
example :
    innerBox (![2, 0] : Fin 2 → Fin 4) ![2, 7 / 4, 1 / 4, 3 / 4] ![4, 4, 1, 1] (delta 4 (2 : ℚ)) ⊆
        (fun x => x ∘ (![2, 0] : Fin 2 → Fin 4)) '' poly ℚ strip ![4, 1] ∧
      (fun x => x ∘ (![2, 0] : Fin 2 → Fin 4)) '' poly ℚ strip ![4, 1] ⊆
        outerBox (![2, 0] : Fin 2 → Fin 4) ![4, 4, 1, 1] := by
  have hp_mem : (![2, 7 / 4, 1 / 4, 3 / 4] : Fin 4 → ℚ) ∈ poly ℚ strip ![4, 1] := by
    rw [strip_poly]
    refine ⟨by norm_num, by norm_num, fun j => by fin_cases j <;> norm_num⟩
  have hM : ∀ i : Fin 4, (0 : ℚ) ≤ ![4, 4, 1, 1] i := fun i => by fin_cases i <;> norm_num
  have hp_lo : ∀ i : Fin 4, (![4, 4, 1, 1] i : ℚ) / 4 ≤ ![2, 7 / 4, 1 / 4, 3 / 4] i := fun i => by
    fin_cases i <;> norm_num
  have hord : ∀ i t, stripRecovery.coef i t ≠ 0 →
      (![4, 4, 1, 1] ((![2, 0] : Fin 2 → Fin 4) t) : ℚ) ≤ ![4, 4, 1, 1] i := by
    intro i t ht
    fin_cases i <;> fin_cases t <;> simp [stripRecovery] at ht ⊢
  have hC : ∀ i : Fin 4, ∑ t : Fin 2, |stripRecovery.coef i t| ≤ (2 : ℚ) := by
    intro i
    fin_cases i <;> norm_num [stripRecovery, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · exact innerBox_subset_proj_general stripRecovery hp_mem.1 hM hp_lo hord (by norm_num) hC
  · exact proj_subset_outerBox_general fun x hx i =>
      ⟨hx.2 i, (strip_isGreatest i).2 ⟨x, hx, rfl⟩⟩

end Examples

end Inner

end LinearFiber
