module

public import LinearFiber.Interval
public import LinearFiber.Inner
public import LinearFiber.Residue

/-!
# A positive fraction of valid integer points

At a terminal node of the branching tree with free coordinates `sel` (`d = |S|`), recovery map
`P : Recovery (cmat ℚ G) sel` of denominator `D = P.den`, coordinate maxima `M i = maxCoord ℚ G g i`,
and row-sum bound `C_* ≥ 1` (`δ = 1 / (2 m C_*)`), the integer outer box is
`outerAffineBox P g = P.affineBox g (fun t => ⌊M (sel t)⌋₊ + 1) _`.

Main results:

* `image_outerAffineBox`, `injOn_outerAffineBox`: on a bounded nonempty polyhedron, the valid
  outputs of `outerAffineBox P g` are injectively mapped onto `fiber G g`.
* `validCount_eq_zero_of_residues_empty`: when `recResidues P g = ∅`, the box has no valid tuples
  and `fiber G g = ∅`.
* `density_of_dim_zero`: when `d = 0` and `poly ℚ G g` is nonempty, `fiber G g` is nonempty iff
  `recResidues P g` is nonempty, in which case `validCount = size = 1` (valid fraction `1`).
* `density_lower_bound`, `density_lower_bound_common`, `fiber_nonempty_iff_residues_nonempty`,
  `relax_fraction`: when `M (sel t) ≥ D / δ` for every free coordinate `t`, the node has integer
  points iff `recResidues P g` is nonempty, and in that case the valid fraction in the outer box
  is at least `(δ / (2 D)) ^ d` (in the `Box.DensityBound` form
  `(δ / (2 D)) ^ d * size ≤ validCount`), in particular `0 < validCount`.
-/

@[expose] public section

open Matrix

namespace LinearFiber

namespace Density

open _root_.LinearFiber.Order Vertices Center _root_.LinearFiber.Inner Residue

/-! ## Elementary inequalities -/

section Elem

/-- For `v ≥ 1`, `⌊2 v⌋₊ ≥ v`. -/
theorem le_natFloor_two_mul {v : ℝ} (hv : 1 ≤ v) : v ≤ (⌊2 * v⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one (2 * v)
  linarith

/-- For `M ≥ 1`, `⌊M⌋₊ + 1 ≤ 2 M`. -/
theorem natFloor_add_one_le_two_mul {M : ℝ} (hM : 1 ≤ M) : ((⌊M⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * M := by
  have h := Nat.floor_le (show (0 : ℝ) ≤ M by linarith)
  push_cast
  linarith

/-- For `C_* ≥ 1`, `δ = 1 / (2 m C_*) ≤ 1` (including `m = 0`). -/
theorem delta_le_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (m : ℕ) {Cstar : K} (hC : 1 ≤ Cstar) : delta m Cstar ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [delta]
  · unfold delta
    have hm' : (1 : K) ≤ m := by exact_mod_cast hm
    have hden : (1 : K) ≤ 2 * (m : K) * Cstar := by nlinarith
    exact (div_le_one (by linarith)).2 hden

theorem delta_rat_cast (m : ℕ) (Cstar : ℚ) :
    ((delta m Cstar : ℚ) : ℝ) = delta m (Cstar : ℝ) := by
  simp [delta]

/-- `(δ / (2 D)) ^ d > 0` whenever `C_* > 0`, `D > 0`, and `sel : Fin d → Fin m` (for `d = 0`
the power is `1`, and for `d > 0` we automatically have `m > 0` so `δ > 0`). -/
theorem densityRatio_pos {m d : ℕ} (sel : Fin d → Fin m) {Cstar : ℝ} (hC : 0 < Cstar)
    {D : ℝ} (hD : 0 < D) : 0 < (delta m Cstar / (2 * D)) ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hm : 0 < m := (sel ⟨0, hd⟩).pos
    have hδ : 0 < delta m Cstar := delta_pos hm hC
    positivity

/-- Boundedness of `relax G g` implies every coordinate is bounded above on `poly ℚ G g`. -/
theorem bddAbove_poly_of_isBounded {k m : ℕ} {G : Matrix (Fin k) (Fin m) ℤ} {g : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax G g)) (j : Fin m) :
    BddAbove ((fun x : Fin m → ℚ => x j) '' poly ℚ G g) := by
  obtain ⟨u, hu⟩ := bddAbove_of_isBounded hb j
  refine ⟨(⌈u⌉ : ℚ), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxr : (fun i => (x i : ℝ)) ∈ relax G g := by
    rw [← poly_real]
    exact (cast_mem_poly_iff (K := ℝ)).2 hx
  have hle : (x j : ℝ) ≤ u := hu ⟨_, hxr, rfl⟩
  have hle' : (x j : ℝ) ≤ (⌈u⌉ : ℤ) := le_trans hle (Int.le_ceil u)
  exact_mod_cast hle'

end Elem

/-! ## The integer outer box -/

section OuterBox

variable {k m d : ℕ} {G : Matrix (Fin k) (Fin m) ℤ} {sel : Fin d → Fin m}

/-- Side lengths `⌊M (sel t)⌋₊ + 1` of the integer outer box. -/
def outerWidth (M : Fin m → ℚ) (sel : Fin d → Fin m) (t : Fin d) : ℕ :=
  ⌊M (sel t)⌋₊ + 1

theorem outerWidth_pos (M : Fin m → ℚ) (sel : Fin d → Fin m) (t : Fin d) :
    0 < outerWidth M sel t :=
  Nat.succ_pos _

/-- The integer outer box for a recovery `P` and right-hand side `g`. -/
noncomputable abbrev outerAffineBox (P : Recovery (cmat ℚ G) sel) (g : Fin k → ℤ) : AffineBox m :=
  P.affineBox g (outerWidth (maxCoord ℚ G g) sel) (outerWidth_pos _ _)

theorem boxResidues_outerAffineBox (P : Recovery (cmat ℚ G) sel) (g : Fin k → ℤ) :
    boxResidues (outerAffineBox P g) = recResidues P g :=
  rfl

theorem injOn_outerAffineBox (P : Recovery (cmat ℚ G) sel) (g : Fin k → ℤ) :
    Set.InjOn (outerAffineBox P g).toBox.out ↑(outerAffineBox P g).toBox.validTuples :=
  Recovery.injOn_affineBox

/-- On a nonempty polyhedron with all coordinates bounded above, the valid image of the integer
outer box is the entire integer fiber `fiber G g`. -/
theorem image_outerAffineBox (P : Recovery (cmat ℚ G) sel) {g : Fin k → ℤ}
    (hne : (poly ℚ G g).Nonempty)
    (hb : ∀ j, BddAbove ((fun x : Fin m → ℚ => x j) '' poly ℚ G g)) :
    (outerAffineBox P g).toBox.image = fiber G g := by
  have hg : ∃ x : Fin m → ℚ, G.map (Int.cast : ℤ → ℚ) *ᵥ x = fun j => (g j : ℚ) :=
    let ⟨x, hx⟩ := hne; ⟨x, hx.1⟩
  have himg := Recovery.image_affineBox (P := P) (g := g)
    (w := outerWidth (maxCoord ℚ G g) sel) (hw := outerWidth_pos _ _) hg
  change (P.affineBox g (outerWidth (maxCoord ℚ G g) sel) (outerWidth_pos _ _)).toBox.image =
    fiber G g
  rw [himg]
  ext x
  simp only [Set.mem_ofPred_eq, mem_fiber, and_iff_left_iff_imp]
  intro hx t
  have hxq : (fun i => (x i : ℚ)) ∈ poly ℚ G g := by
    refine ⟨?_, fun i => Nat.cast_nonneg _⟩
    have h := cast_mulVec G fun i => (x i : ℤ)
    simp only [Int.cast_natCast] at h
    rw [← h, hx]
  have hle : (x (sel t) : ℚ) ≤ maxCoord ℚ G g (sel t) :=
    (isGreatest_maxCoord hne hb (sel t)).2 ⟨_, hxq, rfl⟩
  have hfl : x (sel t) ≤ ⌊maxCoord ℚ G g (sel t)⌋₊ := Nat.le_floor hle
  exact Nat.lt_succ_of_le hfl

/-- Without admissible residues, the outer box has no valid tuples and the fiber is empty. -/
theorem validCount_eq_zero_of_residues_empty (P : Recovery (cmat ℚ G) sel) {g : Fin k → ℤ}
    (h : recResidues P g = ∅) :
    (outerAffineBox P g).toBox.validCount = 0 ∧ fiber G g = ∅ := by
  refine ⟨?_, fiber_eq_empty (P := P) h⟩
  simp only [Box.validCount, validTuples_eq_empty (P := outerAffineBox P g) h, Finset.card_empty]

end OuterBox

/-! ## Zero free coordinates (`d = 0`) -/

section DimZero

variable {k m : ℕ} {G : Matrix (Fin k) (Fin m) ℤ} {g : Fin k → ℤ}

/-- When there are no free coordinates (`d = 0`) and `poly ℚ G g` is nonempty, the single empty
tuple recovers `center ℚ G g`, so it is valid iff `recResidues P g` is nonempty; in that case
`validCount = size = 1`. -/
theorem validCount_of_dim_zero {sel : Fin 0 → Fin m} (P : Recovery (cmat ℚ G) sel)
    (hne : (poly ℚ G g).Nonempty) (hr : (recResidues P g).Nonempty) :
    (outerAffineBox P g).toBox.validCount = 1 ∧ (outerAffineBox P g).toBox.size = 1 := by
  have hvalid : Fin.elim0 ∈ (outerAffineBox P g).toBox.validTuples := by
    refine (mem_validTuples_iff (P := outerAffineBox P g)).2 ⟨fun t => t.elim0, ?_, ?_⟩
    · obtain ⟨r, hr'⟩ := hr
      change (fun t : Fin 0 => Fin.elim0 t % P.den) ∈ recResidues P g
      have heq : (fun t : Fin 0 => Fin.elim0 t % P.den) = r := funext fun t => t.elim0
      rwa [heq]
    · intro i
      have hpeq := congrFun (P.eq_point (center ℚ G g)) i
      have hceq : cmat ℚ G *ᵥ center ℚ G g = cvec ℚ g := (center_mem hne).1
      rw [hceq] at hpeq
      have hsel : (center ℚ G g) ∘ sel = fun t : Fin 0 => (Fin.elim0 t : ℚ) :=
        funext fun t => t.elim0
      rw [hsel] at hpeq
      have hnum := Recovery.cast_numer_affineBox (P := P) (g := g)
        (w := outerWidth (maxCoord ℚ G g) sel) (hw := outerWidth_pos _ _) Fin.elim0 i
      have hnn : 0 ≤ P.point (cvec ℚ g) (fun t : Fin 0 => (Fin.elim0 t : ℚ)) i := by
        rw [← hpeq]
        exact (center_mem hne).2 i
      have hD : (0 : ℚ) ≤ P.den := by positivity
      have hq : (0 : ℚ) ≤ ((outerAffineBox P g).numer Fin.elim0 i : ℚ) := by
        rw [hnum]
        exact mul_nonneg hD hnn
      exact_mod_cast hq
  have hle : (outerAffineBox P g).toBox.validCount ≤ 1 :=
    (outerAffineBox P g).toBox.validCount_le_size.trans_eq (Box.size_eq_one_of_dim_eq_zero _ rfl)
  have hpos : 0 < (outerAffineBox P g).toBox.validCount := Finset.card_pos.2 ⟨Fin.elim0, hvalid⟩
  exact ⟨by omega, Box.size_eq_one_of_dim_eq_zero _ rfl⟩

/-- For `d = 0` and nonempty `poly ℚ G g`, the fiber is nonempty iff `recResidues P g` is
nonempty (no threshold or boundedness needed). -/
theorem fiber_nonempty_iff_of_dim_zero {sel : Fin 0 → Fin m} (P : Recovery (cmat ℚ G) sel)
    (hne : (poly ℚ G g).Nonempty) :
    (fiber G g).Nonempty ↔ (recResidues P g).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, reduce_mem_of_mem_fiber (P := P) hx⟩
  · intro hr
    have hvc : (outerAffineBox P g).toBox.validTuples.card = 1 := (validCount_of_dim_zero P hne hr).1
    have hne_vt : (outerAffineBox P g).toBox.validTuples.Nonempty :=
      Finset.card_pos.1 (by omega)
    obtain ⟨y, hy⟩ := hne_vt
    have hg : ∃ x : Fin m → ℚ, G.map (Int.cast : ℤ → ℚ) *ᵥ x = fun j => (g j : ℚ) :=
      let ⟨x, hx⟩ := hne; ⟨x, hx.1⟩
    have himg : (outerAffineBox P g).toBox.out y ∈ (outerAffineBox P g).toBox.image :=
      ⟨y, hy, rfl⟩
    have himg_eq := Recovery.image_affineBox (P := P) (g := g)
      (w := outerWidth (maxCoord ℚ G g) sel) (hw := outerWidth_pos _ _) hg
    change (outerAffineBox P g).toBox.out y ∈
      (P.affineBox g (outerWidth (maxCoord ℚ G g) sel) (outerWidth_pos _ _)).toBox.image at himg
    rw [himg_eq] at himg
    exact ⟨_, himg.1⟩

end DimZero

/-! ## Counting admissible residues in the inner box -/

section Fraction

variable {k m : ℕ} {G : Matrix (Fin k) (Fin m) ℤ} {g : Fin k → ℤ}

/-- The integers in the `t`-th inner interval congruent to `r t` modulo `P.den`. -/
noncomputable def innerAxisSet {d : ℕ} {sel : Fin d → Fin m}
    (P : Recovery (cmat ℚ G) sel) (g : Fin k → ℤ) (δ : ℚ) (r : Fin d → ℕ) (t : Fin d) :
    Finset ℤ :=
  residuesIn (P.den : ℤ) (r t : ℤ)
    ((center ℚ G g (sel t) - δ * maxCoord ℚ G g (sel t) : ℚ) : ℝ)
    ((center ℚ G g (sel t) + δ * maxCoord ℚ G g (sel t) : ℚ) : ℝ)

/-- Every integer in `innerAxisSet` is nonnegative when `C_* ≥ 1` and `poly ℚ G g` is nonempty. -/
theorem nonneg_of_mem_innerAxisSet {d : ℕ} {sel : Fin d → Fin m}
    (P : Recovery (cmat ℚ G) sel) (hne : (poly ℚ G g).Nonempty)
    {Cstar : ℚ} (hC1 : 1 ≤ Cstar) (r : Fin d → ℕ) {t : Fin d} {z : ℤ}
    (hz : z ∈ innerAxisSet P g (delta m Cstar) r t) : 0 ≤ z := by
  have hlo := (mem_residuesIn.1 hz).1
  have hm : (0 : ℚ) < m := by exact_mod_cast (sel t).pos
  have hM : 0 ≤ maxCoord ℚ G g (sel t) := maxCoord_nonneg hne (sel t)
  have hp : maxCoord ℚ G g (sel t) / m ≤ center ℚ G g (sel t) :=
    maxCoord_div_le_center hne (sel t)
  have hδ : delta m Cstar ≤ 1 / (2 * (m : ℚ)) := by
    unfold delta
    have h1 : (2 * (m : ℚ)) ≤ 2 * (m : ℚ) * Cstar := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) h1
  have hsub : 0 ≤ center ℚ G g (sel t) - delta m Cstar * maxCoord ℚ G g (sel t) := by
    have hmul : delta m Cstar * maxCoord ℚ G g (sel t) ≤ 1 / (2 * (m : ℚ)) * maxCoord ℚ G g (sel t) :=
      mul_le_mul_of_nonneg_right hδ hM
    have hhalf : 1 / (2 * (m : ℚ)) * maxCoord ℚ G g (sel t) ≤ maxCoord ℚ G g (sel t) / m := by
      rw [one_div_mul_eq_div]
      have : maxCoord ℚ G g (sel t) / m = 2 * (maxCoord ℚ G g (sel t) / (2 * (m : ℚ))) := by
        field_simp
      have h0 : 0 ≤ maxCoord ℚ G g (sel t) / (2 * (m : ℚ)) := div_nonneg hM (by positivity)
      linarith
    linarith
  have hzR : (0 : ℝ) ≤ (z : ℝ) := le_trans (by exact_mod_cast hsub) hlo
  exact_mod_cast hzR

theorem card_image_toNat_innerAxisSet {d : ℕ} {sel : Fin d → Fin m}
    (P : Recovery (cmat ℚ G) sel) (hne : (poly ℚ G g).Nonempty)
    {Cstar : ℚ} (hC1 : 1 ≤ Cstar) (r : Fin d → ℕ) (t : Fin d) :
    ((innerAxisSet P g (delta m Cstar) r t).image Int.toNat).card =
      (innerAxisSet P g (delta m Cstar) r t).card := by
  refine Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ h => ?_
  have h1 := nonneg_of_mem_innerAxisSet P hne hC1 r hz₁
  have h2 := nonneg_of_mem_innerAxisSet P hne hC1 r hz₂
  have := congrArg (Int.ofNat) h
  simpa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] using this

/-- The Cartesian product of the one-dimensional residue choices in the inner box. -/
noncomputable def innerGrid {d : ℕ} {sel : Fin d → Fin m}
    (P : Recovery (cmat ℚ G) sel) (g : Fin k → ℤ) (δ : ℚ) (r : Fin d → ℕ) :
    Finset (Fin d → ℕ) :=
  Fintype.piFinset fun t => (innerAxisSet P g δ r t).image Int.toNat

/-- Every tuple in `innerGrid` is a valid tuple of the integer outer box. -/
theorem innerGrid_subset_validTuples (hne : (poly ℚ G g).Nonempty)
    (hb : ∀ j, BddAbove ((fun x : Fin m → ℚ => x j) '' poly ℚ G g))
    {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hs : l.Pairwise fun a b => maxCoord ℚ G g a ≤ maxCoord ℚ G g b)
    (P : Recovery (cmat ℚ G) (select (cmat ℚ G) l).get)
    {Cstar : ℚ} (hC1 : 1 ≤ Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar)
    {r : Fin (select (cmat ℚ G) l).length → ℕ} (hr : r ∈ recResidues P g) :
    innerGrid P g (delta m Cstar) r ⊆ (outerAffineBox P g).toBox.validTuples := by
  intro y hy
  have hCpos : 0 < Cstar := lt_of_lt_of_le zero_lt_one hC1
  have hy_mem : ∀ t, ∃ z ∈ innerAxisSet P g (delta m Cstar) r t, z.toNat = y t := by
    intro t
    have ht := Fintype.mem_piFinset.1 hy t
    exact Finset.mem_image.1 ht
  have hy_in : (fun t => (y t : ℚ)) ∈
      innerBox (select (cmat ℚ G) l).get (center ℚ G g) (maxCoord ℚ G g) (delta m Cstar) := by
    rw [mem_innerBox]
    intro t
    obtain ⟨z, hz, hzy⟩ := hy_mem t
    have hznn := nonneg_of_mem_innerAxisSet P hne hC1 r hz
    have hzeq : (y t : ℤ) = z := by rw [← hzy, Int.toNat_of_nonneg hznn]
    obtain ⟨hlo, hhi, -⟩ := mem_residuesIn.1 hz
    have hlo' : ((center ℚ G g ((select (cmat ℚ G) l).get t) -
        delta m Cstar * maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℚ) : ℝ) ≤ ((y t : ℚ) : ℝ) := by
      simpa [← hzeq] using hlo
    have hhi' : ((y t : ℚ) : ℝ) ≤ ((center ℚ G g ((select (cmat ℚ G) l).get t) +
        delta m Cstar * maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℚ) : ℝ) := by
      simpa [← hzeq] using hhi
    exact ⟨by exact_mod_cast hlo', by exact_mod_cast hhi'⟩
  have hy_mod : (fun t => y t % P.den) = r := by
    funext t
    obtain ⟨z, hz, hzy⟩ := hy_mem t
    have hznn := nonneg_of_mem_innerAxisSet P hne hC1 r hz
    have hzeq : (y t : ℤ) = z := by rw [← hzy, Int.toNat_of_nonneg hznn]
    have hmod : (y t : ℤ) ≡ (r t : ℤ) [ZMOD (P.den : ℤ)] := hzeq ▸ (mem_residuesIn.1 hz).2.2
    have hlt : r t < P.den := lt_of_mem_residues hr t
    have hnat : y t % P.den = r t % P.den := Int.natCast_modEq_iff.1 hmod
    exact hnat.trans (Nat.mod_eq_of_lt hlt)
  have hy_out : ∀ t, y t < outerWidth (maxCoord ℚ G g) (select (cmat ℚ G) l).get t := by
    intro t
    have hcont := poly_box_containment hne hb hl hs P hCpos hC
    have hmem_out : (fun t => (y t : ℚ)) ∈
        outerBox (select (cmat ℚ G) l).get (maxCoord ℚ G g) :=
      hcont.2 (hcont.1 hy_in)
    have hle : (y t : ℚ) ≤ maxCoord ℚ G g ((select (cmat ℚ G) l).get t) :=
      (mem_outerBox.1 hmem_out t).2
    exact Nat.lt_succ_of_le (Nat.le_floor hle)
  refine (mem_validTuples_iff (P := outerAffineBox P g)).2 ⟨hy_out, ?_, ?_⟩
  · change (fun t => y t % P.den) ∈ recResidues P g
    rwa [hy_mod]
  · exact numer_affineBox_nonneg_of_mem_innerBox hne hl hs P hCpos hC hy_in

/-- The number of valid tuples is at least `∏ t, ⌊2 δ M (sel t) / D⌋₊`. -/
theorem prod_floor_le_validCount (hne : (poly ℚ G g).Nonempty)
    (hb : ∀ j, BddAbove ((fun x : Fin m → ℚ => x j) '' poly ℚ G g))
    {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hs : l.Pairwise fun a b => maxCoord ℚ G g a ≤ maxCoord ℚ G g b)
    (P : Recovery (cmat ℚ G) (select (cmat ℚ G) l).get)
    {Cstar : ℚ} (hC1 : 1 ≤ Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar)
    (hr : (recResidues P g).Nonempty) :
    ∏ t, ⌊(2 * delta m (Cstar : ℝ) * (maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℝ)) /
        (P.den : ℤ)⌋₊ ≤
      (outerAffineBox P g).toBox.validCount := by
  obtain ⟨r, hr'⟩ := hr
  have hsub := innerGrid_subset_validTuples hne hb hl hs P hC1 hC hr'
  have hcard : (innerGrid P g (delta m Cstar) r).card ≤ (outerAffineBox P g).toBox.validCount :=
    Finset.card_le_card hsub
  have hgrid : (innerGrid P g (delta m Cstar) r).card =
      ∏ t, (innerAxisSet P g (delta m Cstar) r t).card := by
    rw [innerGrid, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun t _ => card_image_toNat_innerAxisSet P hne hC1 r t
  rw [hgrid] at hcard
  refine le_trans ?_ hcard
  refine Finset.prod_le_prod fun t _ => ?_
  have hD : (0 : ℤ) < P.den := by exact_mod_cast P.den_pos
  have hlen : ((center ℚ G g ((select (cmat ℚ G) l).get t) +
      delta m Cstar * maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℚ) : ℝ) =
      ((center ℚ G g ((select (cmat ℚ G) l).get t) -
        delta m Cstar * maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℚ) : ℝ) +
      2 * delta m (Cstar : ℝ) * (maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℝ) := by
    push_cast
    rw [delta_rat_cast]
    ring
  rw [innerAxisSet, hlen]
  exact floor_le_card_residuesIn hD (r t : ℤ) _ _

/-- **Lemma (A positive fraction)** (`geometry:fraction`): if every selected coordinate satisfies
`M (sel t) ≥ D / δ` and `recResidues P g` is nonempty, the valid fraction in the outer box is at
least `(δ / (2 D)) ^ d`. Holds uniformly for `d = 0` and `d > 0`. -/
theorem density_lower_bound (hne : (poly ℚ G g).Nonempty)
    (hb : ∀ j, BddAbove ((fun x : Fin m → ℚ => x j) '' poly ℚ G g))
    {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hs : l.Pairwise fun a b => maxCoord ℚ G g a ≤ maxCoord ℚ G g b)
    (P : Recovery (cmat ℚ G) (select (cmat ℚ G) l).get)
    {Cstar : ℚ} (hC1 : 1 ≤ Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar)
    (hM : ∀ t, (P.den : ℚ) / delta m Cstar ≤ maxCoord ℚ G g ((select (cmat ℚ G) l).get t))
    (hr : (recResidues P g).Nonempty) :
    (delta m (Cstar : ℝ) / (2 * (P.den : ℝ))) ^ (select (cmat ℚ G) l).length *
        ((outerAffineBox P g).toBox.size : ℝ) ≤
      ((outerAffineBox P g).toBox.validCount : ℝ) := by
  have hC1R : (1 : ℝ) ≤ (Cstar : ℝ) := by exact_mod_cast hC1
  have hCposR : (0 : ℝ) < (Cstar : ℝ) := lt_of_lt_of_le zero_lt_one hC1R
  have hDR : (0 : ℝ) < (P.den : ℝ) := by exact_mod_cast P.den_pos
  have hprod := prod_floor_le_validCount hne hb hl hs P hC1 hC hr
  have hprodR : (∏ t, (⌊(2 * delta m (Cstar : ℝ) *
      (maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℝ)) / (P.den : ℤ)⌋₊ : ℝ)) ≤
      ((outerAffineBox P g).toBox.validCount : ℝ) := by
    exact_mod_cast hprod
  refine le_trans ?_ hprodR
  have hsize : ((outerAffineBox P g).toBox.size : ℝ) =
      ∏ t, ((⌊maxCoord ℚ G g ((select (cmat ℚ G) l).get t)⌋₊ + 1 : ℕ) : ℝ) := by
    simp only [Box.size, outerAffineBox, Recovery.affineBox, AffineBox.toBox, outerWidth,
      Nat.cast_prod]
    rfl
  have hpow : (delta m (Cstar : ℝ) / (2 * (P.den : ℝ))) ^ (select (cmat ℚ G) l).length =
      ∏ _t : Fin (select (cmat ℚ G) l).length, (delta m (Cstar : ℝ) / (2 * (P.den : ℝ))) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hsize, hpow, ← Finset.prod_mul_distrib]
  have hδ0 : 0 ≤ delta m (Cstar : ℝ) := delta_nonneg hCposR.le
  gcongr with t _
  have hm : 0 < m := ((select (cmat ℚ G) l).get t).pos
  have hδpos : 0 < delta m (Cstar : ℝ) := delta_pos hm hCposR
  have hMt : (P.den : ℝ) / delta m (Cstar : ℝ) ≤
      (maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℝ) := by
    have := hM t
    have hcast : (((P.den : ℚ) / delta m Cstar : ℚ) : ℝ) ≤
        (maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℝ) := by exact_mod_cast this
    simpa [delta_rat_cast] using hcast
  have hv : 1 ≤ delta m (Cstar : ℝ) * (maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℝ) /
      (P.den : ℝ) := by
    rw [le_div_iff₀ hDR, one_mul]
    exact (div_le_iff₀ hδpos).1 hMt |>.trans_eq (mul_comm _ _)
  have hM1 : (1 : ℝ) ≤ (maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℝ) := by
    have hδle : delta m (Cstar : ℝ) ≤ 1 := delta_le_one m hC1R
    have hD1 : (1 : ℝ) ≤ (P.den : ℝ) := by exact_mod_cast P.den_pos
    have h1 : (1 : ℝ) ≤ (P.den : ℝ) / delta m (Cstar : ℝ) :=
      (le_div_iff₀ hδpos).2 (by linarith)
    exact le_trans h1 hMt
  have hfl_eq : ⌊(maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℝ)⌋₊ =
      ⌊maxCoord ℚ G g ((select (cmat ℚ G) l).get t)⌋₊ := by
    have h0 : 0 ≤ maxCoord ℚ G g ((select (cmat ℚ G) l).get t) := maxCoord_nonneg hne _
    rw [Nat.floor_eq_iff (by exact_mod_cast h0)]
    have hq := (Nat.floor_eq_iff h0).1 rfl
    exact ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩
  have hup : ((⌊maxCoord ℚ G g ((select (cmat ℚ G) l).get t)⌋₊ + 1 : ℕ) : ℝ) ≤
      2 * (maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℝ) := by
    rw [← hfl_eq]
    exact natFloor_add_one_le_two_mul hM1
  have hstep1 : delta m (Cstar : ℝ) / (2 * (P.den : ℝ)) *
      ((⌊maxCoord ℚ G g ((select (cmat ℚ G) l).get t)⌋₊ + 1 : ℕ) : ℝ) ≤
      delta m (Cstar : ℝ) * (maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℝ) / (P.den : ℝ) := by
    have := mul_le_mul_of_nonneg_left hup (show 0 ≤ delta m (Cstar : ℝ) / (2 * (P.den : ℝ)) by
      positivity)
    refine le_trans this (le_of_eq ?_)
    field_simp
  have hstep2 : delta m (Cstar : ℝ) * (maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℝ) /
      (P.den : ℝ) ≤
      (⌊(2 * delta m (Cstar : ℝ) * (maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℝ)) /
        (P.den : ℤ)⌋₊ : ℝ) := by
    have h2 : (2 * delta m (Cstar : ℝ) * (maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℝ)) /
        (P.den : ℤ) =
        2 * (delta m (Cstar : ℝ) * (maxCoord ℚ G g ((select (cmat ℚ G) l).get t) : ℝ) /
          (P.den : ℝ)) := by
      push_cast; ring
    rw [h2]
    exact le_natFloor_two_mul hv
  exact le_trans hstep1 hstep2

/-- **Lemma (A positive fraction)** with a common denominator `D ≥ P.den` and integer threshold
`K ≥ D / δ` (for instance `K = ⌈D / δ⌉₊` shared across all leaves of the branching tree). -/
theorem density_lower_bound_common (hne : (poly ℚ G g).Nonempty)
    (hb : ∀ j, BddAbove ((fun x : Fin m → ℚ => x j) '' poly ℚ G g))
    {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hs : l.Pairwise fun a b => maxCoord ℚ G g a ≤ maxCoord ℚ G g b)
    (P : Recovery (cmat ℚ G) (select (cmat ℚ G) l).get)
    {Cstar : ℚ} (hC1 : 1 ≤ Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar)
    {D K : ℕ} (hPD : P.den ≤ D) (hK : (D : ℚ) / delta m Cstar ≤ K)
    (hM : ∀ t, (K : ℚ) ≤ maxCoord ℚ G g ((select (cmat ℚ G) l).get t))
    (hr : (recResidues P g).Nonempty) :
    (delta m (Cstar : ℝ) / (2 * (D : ℝ))) ^ (select (cmat ℚ G) l).length *
        ((outerAffineBox P g).toBox.size : ℝ) ≤
      ((outerAffineBox P g).toBox.validCount : ℝ) := by
  have hCpos : 0 < Cstar := lt_of_lt_of_le zero_lt_one hC1
  have hM' : ∀ t, (P.den : ℚ) / delta m Cstar ≤ maxCoord ℚ G g ((select (cmat ℚ G) l).get t) := by
    intro t
    have hδ : 0 ≤ delta m Cstar := delta_nonneg hCpos.le
    have hle : (P.den : ℚ) / delta m Cstar ≤ (D : ℚ) / delta m Cstar :=
      div_le_div_of_nonneg_right (by exact_mod_cast hPD) hδ
    exact le_trans (le_trans hle hK) (hM t)
  have hbase := density_lower_bound hne hb hl hs P hC1 hC hM' hr
  refine le_trans ?_ hbase
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hδR : 0 ≤ delta m (Cstar : ℝ) := delta_nonneg (by exact_mod_cast hCpos.le)
  have hPpos : (0 : ℝ) < 2 * (P.den : ℝ) := by
    have : (0 : ℝ) < P.den := by exact_mod_cast P.den_pos
    linarith
  have hle : delta m (Cstar : ℝ) / (2 * (D : ℝ)) ≤ delta m (Cstar : ℝ) / (2 * (P.den : ℝ)) :=
    div_le_div_of_nonneg_left hδR hPpos (by exact_mod_cast Nat.mul_le_mul_left 2 hPD)
  exact pow_le_pow_left₀ (by positivity) hle _

/-- Under the threshold hypothesis, nonemptiness of `recResidues P g` gives `0 < validCount`. -/
theorem validCount_pos_of_residues_nonempty (hne : (poly ℚ G g).Nonempty)
    (hb : ∀ j, BddAbove ((fun x : Fin m → ℚ => x j) '' poly ℚ G g))
    {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hs : l.Pairwise fun a b => maxCoord ℚ G g a ≤ maxCoord ℚ G g b)
    (P : Recovery (cmat ℚ G) (select (cmat ℚ G) l).get)
    {Cstar : ℚ} (hC1 : 1 ≤ Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar)
    (hM : ∀ t, (P.den : ℚ) / delta m Cstar ≤ maxCoord ℚ G g ((select (cmat ℚ G) l).get t))
    (hr : (recResidues P g).Nonempty) :
    0 < (outerAffineBox P g).toBox.validCount := by
  have hden := density_lower_bound hne hb hl hs P hC1 hC hM hr
  have hpos1 : 0 < (delta m (Cstar : ℝ) / (2 * (P.den : ℝ))) ^ (select (cmat ℚ G) l).length :=
    densityRatio_pos (select (cmat ℚ G) l).get (by exact_mod_cast lt_of_lt_of_le zero_lt_one hC1)
      (by exact_mod_cast P.den_pos)
  have hpos2 : (0 : ℝ) < ((outerAffineBox P g).toBox.size : ℝ) := by
    exact_mod_cast (outerAffineBox P g).toBox.size_pos
  have hpos : (0 : ℝ) < ((outerAffineBox P g).toBox.validCount : ℝ) :=
    lt_of_lt_of_le (mul_pos hpos1 hpos2) hden
  exact_mod_cast hpos

/-- **Lemma (A positive fraction)**, existence part: when `M (sel t) ≥ D / δ` for every selected
coordinate, the integer fiber is nonempty iff `recResidues P g` is nonempty. -/
theorem fiber_nonempty_iff_residues_nonempty (hne : (poly ℚ G g).Nonempty)
    (hb : ∀ j, BddAbove ((fun x : Fin m → ℚ => x j) '' poly ℚ G g))
    {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hs : l.Pairwise fun a b => maxCoord ℚ G g a ≤ maxCoord ℚ G g b)
    (P : Recovery (cmat ℚ G) (select (cmat ℚ G) l).get)
    {Cstar : ℚ} (hC1 : 1 ≤ Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar)
    (hM : ∀ t, (P.den : ℚ) / delta m Cstar ≤ maxCoord ℚ G g ((select (cmat ℚ G) l).get t)) :
    (fiber G g).Nonempty ↔ (recResidues P g).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, reduce_mem_of_mem_fiber (P := P) hx⟩
  · intro hr
    have hvc := validCount_pos_of_residues_nonempty hne hb hl hs P hC1 hC hM hr
    obtain ⟨y, hy⟩ := Finset.card_pos.1 hvc
    rw [← image_outerAffineBox P hne hb]
    exact ⟨_, y, hy, rfl⟩

/-- Packaged statement of **Lemma (A positive fraction)** for a bounded nonempty real relaxation
`relax G g`, with common denominator `D ≥ P.den` and threshold `K ≥ D / δ`. -/
theorem relax_fraction (hb : Bornology.IsBounded (relax G g)) (hne : (relax G g).Nonempty)
    {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hs : l.Pairwise fun a b => maxCoord ℚ G g a ≤ maxCoord ℚ G g b)
    (P : Recovery (cmat ℚ G) (select (cmat ℚ G) l).get)
    {Cstar : ℚ} (hC1 : 1 ≤ Cstar) (hC : ∀ i, ∑ t, |P.coef i t| ≤ Cstar)
    {D K : ℕ} (hPD : P.den ≤ D) (hK : (D : ℚ) / delta m Cstar ≤ K)
    (hM : ∀ t, (K : ℚ) ≤ maxCoord ℚ G g ((select (cmat ℚ G) l).get t)) :
    (outerAffineBox P g).toBox.image = fiber G g ∧
      Set.InjOn (outerAffineBox P g).toBox.out ↑(outerAffineBox P g).toBox.validTuples ∧
      ((fiber G g).Nonempty ↔ (recResidues P g).Nonempty) ∧
      ((recResidues P g).Nonempty →
        0 < (outerAffineBox P g).toBox.validCount ∧
        (delta m (Cstar : ℝ) / (2 * (D : ℝ))) ^ (select (cmat ℚ G) l).length *
          ((outerAffineBox P g).toBox.size : ℝ) ≤
          ((outerAffineBox P g).toBox.validCount : ℝ)) := by
  have hneq : (poly ℚ G g).Nonempty := by
    obtain ⟨c, hc⟩ := relax_nonempty_iff.1 hne
    exact ⟨c, (mem_feasible.1 hc).2⟩
  have hbq : ∀ j, BddAbove ((fun x : Fin m → ℚ => x j) '' poly ℚ G g) :=
    bddAbove_poly_of_isBounded hb
  have hCpos : 0 < Cstar := lt_of_lt_of_le zero_lt_one hC1
  have hM' : ∀ t, (P.den : ℚ) / delta m Cstar ≤ maxCoord ℚ G g ((select (cmat ℚ G) l).get t) := by
    intro t
    have hδ : 0 ≤ delta m Cstar := delta_nonneg hCpos.le
    exact le_trans (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hPD) hδ) hK) (hM t)
  refine ⟨image_outerAffineBox P hneq hbq, injOn_outerAffineBox P g,
    fiber_nonempty_iff_residues_nonempty hneq hbq hl hs P hC1 hC hM',
    fun hr => ⟨validCount_pos_of_residues_nonempty hneq hbq hl hs P hC1 hC hM' hr,
      density_lower_bound_common hneq hbq hl hs P hC1 hC hPD hK hM hr⟩⟩

end Fraction

/-! ## Boundary examples -/

section Examples

/-- No columns (`m = 0`, `d = 0`): the empty tuple is valid, `validCount = size = 1`. -/
example :
    let G : Matrix (Fin 1) (Fin 0) ℤ := 0
    let g : Fin 1 → ℤ := ![0]
    let P : Recovery (cmat ℚ G) (Fin.elim0 : Fin 0 → Fin 0) :=
      { base := 0, coef := 0,
        base_mul_add := by ext i; exact i.elim0,
        mul_coef := by ext _ j; exact j.elim0,
        selMat_mul_coef := by ext i; exact i.elim0 }
    (outerAffineBox P g).toBox.validCount = 1 ∧ (outerAffineBox P g).toBox.size = 1 := by
  intro G g P
  have hne : (poly ℚ G g).Nonempty := ⟨Fin.elim0, by simp [mem_poly, cmat, cvec, funext_iff, G, g]⟩
  have hr : (recResidues P g).Nonempty := by
    refine ⟨Fin.elim0, ?_⟩
    exact (mem_residues (D := P.den) (off := P.baseNum *ᵥ g) (lin := P.coefNum)).2
      ⟨fun t => t.elim0, fun i => i.elim0⟩
  exact validCount_of_dim_zero P hne hr

/-- Zero-dimensional kernel (`G = 1`, `g = ![2, 3]`): `d = 0`, admissible residue exists,
`validCount = size = 1`. -/
example :
    let G : Matrix (Fin 2) (Fin 2) ℤ := 1
    let g : Fin 2 → ℤ := ![2, 3]
    let P : Recovery (cmat ℚ G) (Fin.elim0 : Fin 0 → Fin 2) :=
      { base := 1, coef := 0,
        base_mul_add := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [G, cmat],
        mul_coef := by ext _ j; exact j.elim0,
        selMat_mul_coef := by ext i; exact i.elim0 }
    (outerAffineBox P g).toBox.validCount = 1 ∧ (outerAffineBox P g).toBox.size = 1 := by
  intro G g P
  have hne : (poly ℚ G g).Nonempty := by
    refine ⟨![2, 3], ?_, fun j => by fin_cases j <;> norm_num⟩
    funext i; fin_cases i <;> simp [G, g]
  have hr : (recResidues P g).Nonempty := by
    have hx : (![2, 3] : Fin 2 → ℕ) ∈ fiber G g := by
      funext i; fin_cases i <;> simp [G, g]
    exact ⟨_, reduce_mem_of_mem_fiber (P := P) hx⟩
  exact validCount_of_dim_zero P hne hr

/-- Zero-dimensional kernel without admissible residue (`2 x = 1`): `recResidues = ∅`,
`validCount = 0`, `fiber = ∅`. -/
example :
    let G : Matrix (Fin 1) (Fin 1) ℤ := !![2]
    let g : Fin 1 → ℤ := ![1]
    let P : Recovery (cmat ℚ G) (Fin.elim0 : Fin 0 → Fin 1) :=
      { base := !![(1 / 2 : ℚ)], coef := 0,
        base_mul_add := by
          ext i j; fin_cases i; fin_cases j
          rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
          simp [G, cmat],
        mul_coef := by ext _ j; exact j.elim0,
        selMat_mul_coef := by ext i; exact i.elim0 }
    (outerAffineBox P g).toBox.validCount = 0 ∧ fiber G g = ∅ := by
  intro G g P
  have hne : (poly ℚ G g).Nonempty := by
    refine ⟨![1 / 2], ?_, fun j => by fin_cases j; norm_num⟩
    funext i; fin_cases i; simp [G, g, mulVec, dotProduct]
  have hf : fiber G g = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have h0 := congrFun hx 0
    simp [G, g, mulVec, dotProduct] at h0
    omega
  have hr : recResidues P g = ∅ := by
    by_contra hne_r
    have := (fiber_nonempty_iff_of_dim_zero P hne).2 (Finset.nonempty_iff_ne_empty.2 hne_r)
    rw [hf] at this
    exact Set.not_nonempty_empty this
  exact validCount_eq_zero_of_residues_empty P hr

/-- Positive dimension (`d = 1`) without admissible residue (`2 x₀ + 2 x₁ = 1`):
`recResidues = ∅`, `validCount = 0`, `fiber = ∅`. -/
example :
    let G : Matrix (Fin 1) (Fin 2) ℤ := !![2, 2]
    let g : Fin 1 → ℤ := ![1]
    let P : Recovery (cmat ℚ G) (![0] : Fin 1 → Fin 2) :=
      { base := !![(0 : ℚ); 1 / 2], coef := !![(1 : ℚ); -1],
        base_mul_add := by
          ext i j
          rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
          fin_cases i <;> fin_cases j <;> simp [G, cmat, selMat],
        mul_coef := by
          ext i j
          rw [Matrix.mul_apply]
          fin_cases i; fin_cases j
          simp [G, cmat, Fin.sum_univ_two],
        selMat_mul_coef := by
          ext i j
          rw [Matrix.mul_apply]
          fin_cases i; fin_cases j
          simp [selMat] }
    (outerAffineBox P g).toBox.validCount = 0 ∧ fiber G g = ∅ := by
  intro G g P
  have hg : ∃ x : Fin 2 → ℚ, G.map (Int.cast : ℤ → ℚ) *ᵥ x = fun j => (g j : ℚ) := by
    refine ⟨![0, 1 / 2], ?_⟩
    funext i; fin_cases i; simp [G, g, mulVec, dotProduct, Fin.sum_univ_two]
  have hr : recResidues P g = ∅ := by
    by_contra hne_r
    obtain ⟨x, hx⟩ := (recResidues_nonempty_iff (P := P) hg).1 (Finset.nonempty_iff_ne_empty.2 hne_r)
    have h0 := congrFun hx 0
    simp [G, g, mulVec, dotProduct, Fin.sum_univ_two] at h0
    omega
  exact validCount_eq_zero_of_residues_empty P hr

/-- Positive dimension (`d = 1`) with admissible residue (`x₀ + x₁ = 10`, `M = (10, 10)`, `D = 1`,
`C_* = 1`, `δ = 1 / 4`, threshold `D / δ = 4 ≤ 10`): `density_lower_bound` yields
`(1 / 8) * size ≤ validCount` and `0 < validCount`. -/
example :
    let G : Matrix (Fin 1) (Fin 2) ℤ := !![1, 1]
    let g : Fin 1 → ℤ := ![10]
    let l := order (maxCoord ℚ G g)
    let P := recovery (cmat ℚ G) (mem_order (maxCoord ℚ G g))
    (delta 2 ((coefBound (cmat ℚ G) : ℚ) : ℝ) / (2 * (P.den : ℝ))) ^ (select (cmat ℚ G) l).length *
        ((outerAffineBox P g).toBox.size : ℝ) ≤
      ((outerAffineBox P g).toBox.validCount : ℝ) ∨
      ∃ t, maxCoord ℚ G g ((select (cmat ℚ G) l).get t) <
        (P.den : ℚ) / delta 2 (coefBound (cmat ℚ G)) := by
  intro G g l P
  by_cases hM : ∀ t, (P.den : ℚ) / delta 2 (coefBound (cmat ℚ G)) ≤
      maxCoord ℚ G g ((select (cmat ℚ G) l).get t)
  · left
    have hne : (poly ℚ G g).Nonempty := by
      refine ⟨![10, 0], ?_, fun j => by fin_cases j <;> norm_num⟩
      funext i; fin_cases i; simp [G, g, mulVec, dotProduct, Fin.sum_univ_two]
    have hb : ∀ j, BddAbove ((fun x : Fin 2 → ℚ => x j) '' poly ℚ G g) := by
      intro j
      refine ⟨10, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h0 := congrFun hx.1 0
      simp [G, g, mulVec, dotProduct, Fin.sum_univ_two] at h0
      have hnn0 := hx.2 0; have hnn1 := hx.2 1
      fin_cases j <;> simp <;> linarith
    have hr : (recResidues P g).Nonempty := by
      have hx : (![10, 0] : Fin 2 → ℕ) ∈ fiber G g := by
        funext i; fin_cases i; simp [G, g, mulVec, dotProduct, Fin.sum_univ_two]
      exact ⟨_, reduce_mem_of_mem_fiber (P := P) hx⟩
    exact density_lower_bound hne hb (mem_order _) (pairwise_order_le _) P
      (one_le_coefBound _) (fun i => sum_abs_coef_le_coefBound _ (perm_order _) P i) hM hr
  · right
    push Not at hM
    exact hM

end Examples

end Density

end LinearFiber
