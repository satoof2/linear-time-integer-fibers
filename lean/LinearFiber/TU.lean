module

public import LinearFiber.Inner
public import Mathlib.Data.Nat.Log

/-!
# Totally unimodular systems

A matrix `E` over `ℤ` is totally unimodular (`IsTotallyUnimodular E`) if every square minor of `E`
is `0`, `1`, or `-1`.

Main results:

* `IsTotallyUnimodular.append_unit_rows`, `IsTotallyUnimodular.append_unit_cols`: appending unit
  rows or columns preserves total unimodularity.
* `solution_integral_of_support`, `feasible_integral`, `maxCoord_integral`: every feasible vertex
  and every coordinate maximum of a totally unimodular system `E x = h, x ≥ 0` with integral `h`
  is integral.
* `round`: for a totally unimodular matrix `E`, integral `h`, real point `x ∈ relax E h`, and any
  coordinate subset `S`, there is an integer point `z ∈ fiber E h` with
  `⌊x j⌋ ≤ z j ≤ ⌈x j⌉` for all `j ∈ S`.
* `coef_mem_zero_one_neg_one`, `abs_coef_le_one`, `sum_abs_coef_le_dim`: every recovery map for a
  totally unimodular matrix has coefficients in `{0, 1, -1}`, so `C_* = d` and `δ = 1 / (2 m d)`.
* `single_box_density`, `single_box_binary_density`, `single_box_default`,
  `single_box_binary_default`: for a bounded nonempty totally unimodular relaxation with `d > 0`,
  the single outer integer box has valid fraction at least `(6 m d) ^ (-d)` and rounding every
  side length up to a power of two gives valid fraction at least `(12 m d) ^ (-d)`. For `d = 0`,
  the unique feasible point is integral and the valid fraction is `1` (`single_box_dim_zero`).
-/

@[expose] public section

open Matrix

namespace LinearFiber

namespace TU

open _root_.LinearFiber.Order Vertices Center _root_.LinearFiber.Inner

/-! ## Total unimodularity and basic closure properties -/

section Defs

/-- A matrix over `ℤ` is totally unimodular if every square minor is `0`, `1`, or `-1`. -/
def IsTotallyUnimodular {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ) : Prop :=
  ∀ (n : ℕ) (r : Fin n → Fin k) (c : Fin n → Fin m),
    (E.submatrix r c).det = 0 ∨ (E.submatrix r c).det = 1 ∨ (E.submatrix r c).det = -1

theorem IsTotallyUnimodular.abs_det_le_one {k m : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) {n : ℕ} (r : Fin n → Fin k) (c : Fin n → Fin m) :
    |(E.submatrix r c).det| ≤ 1 := by
  rcases hE n r c with h | h | h <;> simp [h]

theorem IsTotallyUnimodular.det_eq_one_or_neg_one {k m : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) {n : ℕ} {r : Fin n → Fin k} {c : Fin n → Fin m}
    (hdet : (E.submatrix r c).det ≠ 0) :
    (E.submatrix r c).det = 1 ∨ (E.submatrix r c).det = -1 := by
  rcases hE n r c with h | h | h
  · exact absurd h hdet
  · exact Or.inl h
  · exact Or.inr h

theorem IsTotallyUnimodular.det_mul_self {k m : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) {n : ℕ} {r : Fin n → Fin k} {c : Fin n → Fin m}
    (hdet : (E.submatrix r c).det ≠ 0) :
    (E.submatrix r c).det * (E.submatrix r c).det = 1 := by
  rcases hE.det_eq_one_or_neg_one hdet with h | h <;> simp [h]

theorem IsTotallyUnimodular.transpose {k m : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) : IsTotallyUnimodular Eᵀ := by
  intro n r c
  have h : (Eᵀ.submatrix r c).det = (E.submatrix c r).det := by
    rw [← Matrix.det_transpose]
    rfl
  rw [h]
  exact hE n c r

theorem IsTotallyUnimodular.submatrix {k m k' m' : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) (f : Fin k' → Fin k) (g : Fin m' → Fin m) :
    IsTotallyUnimodular (E.submatrix f g) := by
  intro n r c
  simpa [Matrix.submatrix_submatrix] using hE n (f ∘ r) (g ∘ c)

/-- Vertical stacking of two matrices on `Fin (k + r)`. -/
def stackRows {k r m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ) (R : Matrix (Fin r) (Fin m) ℤ) :
    Matrix (Fin (k + r)) (Fin m) ℤ :=
  Matrix.of fun a j => Sum.elim (fun i => E i j) (fun i => R i j) (finSumFinEquiv.symm a)

/-- Horizontal stacking of two matrices on `Fin (m + r)`. -/
def stackCols {k m r : ℕ} (E : Matrix (Fin k) (Fin m) ℤ) (C : Matrix (Fin k) (Fin r) ℤ) :
    Matrix (Fin k) (Fin (m + r)) ℤ :=
  Matrix.of fun i b => Sum.elim (fun j => E i j) (fun j => C i j) (finSumFinEquiv.symm b)

@[simp] theorem stackRows_castAdd {k r m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)
    (R : Matrix (Fin r) (Fin m) ℤ) (i : Fin k) (j : Fin m) :
    stackRows E R (Fin.castAdd r i) j = E i j := by
  simp [stackRows, ← finSumFinEquiv_apply_left]

@[simp] theorem stackRows_natAdd {k r m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)
    (R : Matrix (Fin r) (Fin m) ℤ) (i : Fin r) (j : Fin m) :
    stackRows E R (Fin.natAdd k i) j = R i j := by
  simp [stackRows, ← finSumFinEquiv_apply_right]

@[simp] theorem stackCols_castAdd {k m r : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)
    (C : Matrix (Fin k) (Fin r) ℤ) (i : Fin k) (j : Fin m) :
    stackCols E C i (Fin.castAdd r j) = E i j := by
  simp [stackCols, ← finSumFinEquiv_apply_left]

@[simp] theorem stackCols_natAdd {k m r : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)
    (C : Matrix (Fin k) (Fin r) ℤ) (i : Fin k) (j : Fin r) :
    stackCols E C i (Fin.natAdd m j) = C i j := by
  simp [stackCols, ← finSumFinEquiv_apply_right]

private theorem neg_one_pow_mul_mem {z : ℤ} (hz : z = 0 ∨ z = 1 ∨ z = -1) (p : ℕ) :
    (-1 : ℤ) ^ p * z = 0 ∨ (-1 : ℤ) ^ p * z = 1 ∨ (-1 : ℤ) ^ p * z = -1 := by
  rcases neg_one_pow_eq_or ℤ p with hp | hp <;> rw [hp] <;>
    rcases hz with rfl | rfl | rfl <;> simp

/-- Stacking `E` on top of a matrix `R` whose rows are standard basis vectors preserves total
unimodularity. -/
theorem IsTotallyUnimodular.append_unit_rows {k r m : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) (R : Matrix (Fin r) (Fin m) ℤ)
    (hR : ∀ i : Fin r, ∃ j : Fin m, ∀ j' : Fin m, R i j' = if j' = j then 1 else 0) :
    IsTotallyUnimodular (stackRows E R) := by
  intro n
  induction n with
  | zero =>
    intro row col
    exact Or.inr (Or.inl Matrix.det_isEmpty)
  | succ n ih =>
    intro row col
    by_cases hbot : ∃ a : Fin (n + 1), ∃ i : Fin r, finSumFinEquiv.symm (row a) = Sum.inr i
    · obtain ⟨a, i, hai⟩ := hbot
      obtain ⟨j₀, hj₀⟩ := hR i
      have hrow_a : ∀ b : Fin (n + 1),
          (stackRows E R).submatrix row col a b = if col b = j₀ then 1 else 0 := by
        intro b
        simp [stackRows, hai, hj₀]
      by_cases hex : ∃ b : Fin (n + 1), col b = j₀
      · obtain ⟨b, hb⟩ := hex
        by_cases huniq : ∀ b' : Fin (n + 1), col b' = j₀ → b' = b
        · rw [Matrix.det_succ_row ((stackRows E R).submatrix row col) a]
          have hsum :
              ∑ b' : Fin (n + 1), (-1 : ℤ) ^ ((a : ℕ) + (b' : ℕ)) *
                  ((stackRows E R).submatrix row col) a b' *
                  (((stackRows E R).submatrix row col).submatrix a.succAbove b'.succAbove).det =
                (-1 : ℤ) ^ ((a : ℕ) + (b : ℕ)) *
                  (((stackRows E R).submatrix row col).submatrix a.succAbove b.succAbove).det := by
            rw [Finset.sum_eq_single b]
            · rw [hrow_a b]; simp [hb]
            · intro b' _ hb'ne
              have hne : col b' ≠ j₀ := fun h => hb'ne (huniq b' h)
              rw [hrow_a b']; simp [hne]
            · intro hmem; exact absurd (Finset.mem_univ b) hmem
          rw [hsum]
          have hsub : (((stackRows E R).submatrix row col).submatrix a.succAbove b.succAbove).det =
              ((stackRows E R).submatrix (row ∘ a.succAbove) (col ∘ b.succAbove)).det := by
            rw [Matrix.submatrix_submatrix]
          rw [hsub]
          exact neg_one_pow_mul_mem (ih (row ∘ a.succAbove) (col ∘ b.succAbove)) _
        · push Not at huniq
          obtain ⟨b', hb'eq, hb'ne⟩ := huniq
          have hcol_eq : ∀ x, ((stackRows E R).submatrix row col) x b' =
              ((stackRows E R).submatrix row col) x b := fun x => by
            simp [hb, hb'eq]
          exact Or.inl (Matrix.det_zero_of_column_eq hb'ne hcol_eq)
      · push Not at hex
        have hzero : ∀ b, ((stackRows E R).submatrix row col) a b = 0 := fun b => by
          rw [hrow_a b]; simp [hex b]
        exact Or.inl (Matrix.det_eq_zero_of_row_eq_zero a hzero)
    · push Not at hbot
      have htop : ∀ a : Fin (n + 1), ∃ i : Fin k, finSumFinEquiv.symm (row a) = Sum.inl i := by
        intro a
        cases h : finSumFinEquiv.symm (row a) with
        | inl i => exact ⟨i, rfl⟩
        | inr i => exact absurd h (hbot a i)
      choose row' hrow' using htop
      have hsub : (stackRows E R).submatrix row col = E.submatrix row' col := by
        ext a b
        simp [stackRows, hrow' a]
      rw [hsub]
      exact hE (n + 1) row' col

/-- Appending columns that are standard basis vectors to a totally unimodular matrix preserves
total unimodularity. -/
theorem IsTotallyUnimodular.append_unit_cols {k m r : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) (C : Matrix (Fin k) (Fin r) ℤ)
    (hC : ∀ j : Fin r, ∃ i : Fin k, ∀ i' : Fin k, C i' j = if i' = i then 1 else 0) :
    IsTotallyUnimodular (stackCols E C) := by
  have hT := hE.transpose.append_unit_rows Cᵀ hC
  have heq : (stackRows Eᵀ Cᵀ)ᵀ = stackCols E C := by
    ext i j
    cases h : finSumFinEquiv.symm j <;> simp [stackRows, stackCols, h]
  rw [← heq]
  exact hT.transpose

end Defs

/-! ## Nonsingular square submatrix of a basis and integrality of vertices -/

section Integrality

/-- For a matrix `M : Matrix (Fin k) (Fin r) ℚ` with injective `mulVecLin`, there exist `r` rows
forming a nonsingular `r × r` submatrix. -/
theorem exists_nonsingular_row_submatrix {k r : ℕ} (M : Matrix (Fin k) (Fin r) ℚ)
    (hinj : ∀ v : Fin r → ℚ, M *ᵥ v = 0 → v = 0) :
    ∃ rowIdx : Fin r → Fin k, (M.submatrix rowIdx id).det ≠ 0 := by
  have hspan : Submodule.span ℚ (Set.range fun i : Fin k => M i) = ⊤ := by
    by_contra hne
    have hlt : Submodule.span ℚ (Set.range fun i : Fin k => M i) < ⊤ := lt_top_iff_ne_top.2 hne
    obtain ⟨φ, hφ0, hφker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    let v : Fin r → ℚ := fun j => φ (Pi.single j 1)
    have hφeq : ∀ w : Fin r → ℚ, φ w = w ⬝ᵥ v := by
      intro w
      have hw : w = ∑ j : Fin r, w j • Pi.single j (1 : ℚ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      simp [map_sum, map_smul, dotProduct, v, smul_eq_mul]
    have hMv : M *ᵥ v = 0 := by
      funext i
      have hi : M i ∈ Submodule.span ℚ (Set.range fun i : Fin k => M i) :=
        Submodule.subset_span ⟨i, rfl⟩
      have h0 : φ (M i) = 0 := hφker hi
      simpa [mulVec, hφeq] using h0
    have hv0 : v = 0 := hinj v hMv
    apply hφ0
    ext w
    simp [hφeq, hv0]
  obtain ⟨I, hIsub, hIspan, hIind⟩ :=
    exists_linearIndependent ℚ (Set.range fun i : Fin k => M i)
  rw [hspan] at hIspan
  have hIfin : I.Finite := (Set.finite_range _).subset hIsub
  let : Fintype I := hIfin.fintype
  have hIrange : Set.range (Subtype.val : I → Fin r → ℚ) = I := Subtype.range_coe
  let b : Module.Basis I ℚ (Fin r → ℚ) := Module.Basis.mk hIind (by rw [hIrange]; exact hIspan.ge)
  have hcard : Fintype.card I = r := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin r ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  have hchoose : ∀ t : Fin r, ∃ i : Fin k, M i = (e t : Fin r → ℚ) := fun t =>
    hIsub (e t).2
  choose rowIdx hrowIdx using hchoose
  refine ⟨rowIdx, ?_⟩
  have hind : LinearIndependent ℚ (Matrix.row (M.submatrix rowIdx id)) := by
    have heq : Matrix.row (M.submatrix rowIdx id) = fun t => (e t : Fin r → ℚ) := by
      funext t; exact hrowIdx t
    rw [heq]
    exact hIind.comp e e.injective
  have hunit : IsUnit (M.submatrix rowIdx id) :=
    (Matrix.linearIndependent_row_iff_isUnit (A := M.submatrix rowIdx id)).1 hind
  exact (Matrix.isUnit_iff_isUnit_det _).1 hunit |>.ne_zero

/-- For a totally unimodular matrix `E` and any basis `B ∈ bases E`, there exist `B.card` rows
forming a square submatrix of determinant `±1`. -/
theorem exists_unimodular_submatrix {k m : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) {B : Finset (Fin m)} (hB : B ∈ bases E) :
    let e : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
    ∃ rowIdx : Fin B.card → Fin k,
      (E.submatrix rowIdx (fun t => (e t : Fin m))).det = 1 ∨
        (E.submatrix rowIdx (fun t => (e t : Fin m))).det = -1 := by
  intro e
  let colIdx : Fin B.card → Fin m := fun t => (e t : Fin m)
  let M : Matrix (Fin k) (Fin B.card) ℚ := (cmat ℚ E).submatrix id colIdx
  have hinj : ∀ v : Fin B.card → ℚ, M *ᵥ v = 0 → v = 0 := by
    intro v hv
    let w : Fin m → ℚ := fun j => if hj : j ∈ B then v (e.symm ⟨j, hj⟩) else 0
    have hsupp : ∀ j ∉ B, w j = 0 := fun j hj => dite_eq_right_iff.2 fun h => absurd h hj
    have hEw : cmat ℚ E *ᵥ w = 0 := by
      funext i
      have hi := congrFun hv i
      simp only [M, mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hi ⊢
      rw [← hi]
      have hsum : ∑ j : Fin m, cmat ℚ E i j * w j = ∑ j ∈ B, cmat ℚ E i j * w j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ B) fun j _ hj => ?_
        simp [hsupp j hj]
      rw [hsum]
      refine Finset.sum_bij (fun (j : Fin m) (hj : j ∈ B) => e.symm ⟨j, hj⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro j₁ hj₁ j₂ hj₂ heq
        exact congrArg Subtype.val (e.symm.injective heq)
      · intro t _
        exact ⟨(e t : Fin m), (e t).2, by simp⟩
      · intro j hj
        simp [w, hj, colIdx]
    have hw0 : w = 0 := (mem_bases_iff (K := ℚ)).1 hB w hEw hsupp
    funext t
    have ht := congrFun hw0 (e t : Fin m)
    simpa [w, (e t).2] using ht
  obtain ⟨rowIdx, hdet⟩ := exists_nonsingular_row_submatrix M hinj
  refine ⟨rowIdx, hE.det_eq_one_or_neg_one ?_⟩
  intro h0
  apply hdet
  have hcast : (M.submatrix rowIdx id).det =
      (((E.submatrix rowIdx colIdx).det : ℤ) : ℚ) := by
    have hmat : M.submatrix rowIdx id = (E.submatrix rowIdx colIdx).map (Int.castRingHom ℚ) := by
      ext a b; simp [M, cmat, colIdx]
    rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simp
  rw [hcast, h0, Int.cast_zero]

/-- If a square matrix over `ℚ` has nonzero determinant and `A *ᵥ v = 0`, then `v = 0`. -/
private theorem eq_zero_of_mulVec_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}
    (hdet : A.det ≠ 0) {v : Fin n → ℚ} (hv : A *ᵥ v = 0) : v = 0 := by
  by_contra hne
  exact hdet ((Matrix.exists_mulVec_eq_zero_iff (M := A)).1 ⟨v, hne, hv⟩)

/-- Every solution `x : Fin m → ℚ` of `E x = h` supported in a basis `B ∈ bases E` of a totally
unimodular matrix `E` with integral `h` is integral. -/
theorem solution_integral_of_support {k m : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) {h : Fin k → ℤ} {B : Finset (Fin m)} (hB : B ∈ bases E)
    {x : Fin m → ℚ} (hx : cmat ℚ E *ᵥ x = cvec ℚ h) (hsupp : ∀ j ∉ B, x j = 0) :
    ∃ z : Fin m → ℤ, ∀ j, x j = (z j : ℚ) := by
  let e : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let colIdx : Fin B.card → Fin m := fun t => (e t : Fin m)
  obtain ⟨rowIdx, hdet⟩ := exists_unimodular_submatrix hE hB
  let S : Matrix (Fin B.card) (Fin B.card) ℤ := E.submatrix rowIdx colIdx
  have hSdet : S.det * S.det = 1 := by
    change (E.submatrix rowIdx (fun t => (e t : Fin m))).det *
      (E.submatrix rowIdx (fun t => (e t : Fin m))).det = 1
    rcases hdet with h1 | h1 <;> rw [h1] <;> norm_num
  let b : Fin B.card → ℤ := fun a => h (rowIdx a)
  let zB : Fin B.card → ℤ := S.det • (S.adjugate *ᵥ b)
  have hSzB : S *ᵥ zB = b := by
    simp only [zB, mulVec_smul, mulVec_mulVec, Matrix.mul_adjugate, smul_mulVec, one_mulVec,
      smul_smul, hSdet, one_smul]
  let z : Fin m → ℤ := fun j => if hj : j ∈ B then zB (e.symm ⟨j, hj⟩) else 0
  refine ⟨z, fun j => ?_⟩
  let xB : Fin B.card → ℚ := fun t => x (colIdx t)
  let SQ : Matrix (Fin B.card) (Fin B.card) ℚ := S.map (Int.castRingHom ℚ)
  have hSQ_det : SQ.det ≠ 0 := by
    have hmap : SQ.det = (S.det : ℚ) := by
      simp only [SQ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Int.coe_castRingHom]
    rw [hmap]
    change (((E.submatrix rowIdx (fun t => (e t : Fin m))).det : ℤ) : ℚ) ≠ 0
    rcases hdet with h1 | h1 <;> rw [h1] <;> norm_num
  have hSQ_xB : SQ *ᵥ xB = fun a => (b a : ℚ) := by
    funext a
    have ha := congrFun hx (rowIdx a)
    simp only [SQ, S, b, mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
      cmat, cvec] at ha ⊢
    rw [← ha]
    have hsum : ∑ j : Fin m, (E (rowIdx a) j : ℚ) * x j =
        ∑ j ∈ B, (E (rowIdx a) j : ℚ) * x j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ B) fun j' _ hj' => ?_
      simp [hsupp j' hj']
    rw [hsum]
    symm
    refine Finset.sum_bij (fun (j' : Fin m) (hj' : j' ∈ B) => e.symm ⟨j', hj'⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ heq
      exact congrArg Subtype.val (e.symm.injective heq)
    · intro t _
      exact ⟨(e t : Fin m), (e t).2, by simp⟩
    · intro j' hj'
      simp [xB, colIdx]
  have hSQ_zB : SQ *ᵥ (fun t => (zB t : ℚ)) = fun a => (b a : ℚ) := by
    funext a
    have ha := congrFun hSzB a
    have hcast := congrArg (Int.cast : ℤ → ℚ) ha
    simpa [SQ, mulVec, dotProduct] using hcast
  have hdiff : SQ *ᵥ (xB - fun t => (zB t : ℚ)) = 0 := by
    rw [mulVec_sub, hSQ_xB, hSQ_zB, sub_self]
  have hxB_eq : xB = fun t => (zB t : ℚ) :=
    sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero hSQ_det hdiff)
  by_cases hj : j ∈ B
  · have := congrFun hxB_eq (e.symm ⟨j, hj⟩)
    simpa [xB, colIdx, z, hj] using this
  · simp [z, hj, hsupp j hj]

/-- Every feasible candidate of a totally unimodular system is integral. -/
theorem feasible_integral {k m : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) {h : Fin k → ℤ} {c : Fin m → ℚ}
    (hc : c ∈ feasible ℚ E h) :
    ∃ z : Fin m → ℕ, ∀ j, c j = (z j : ℚ) := by
  obtain ⟨⟨B, hB, rfl⟩, hmem⟩ := mem_feasible.1 hc
  obtain ⟨z, hz⟩ := solution_integral_of_support hE hB hmem.1
    (fun j hj => cand_apply_of_not_mem hB hj)
  refine ⟨fun j => (z j).toNat, fun j => ?_⟩
  have hnn : (0 : ℤ) ≤ z j := by
    have hq : (0 : ℚ) ≤ (z j : ℚ) := hz j ▸ hmem.2 j
    exact_mod_cast hq
  rw [hz j, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]

/-- On a nonempty totally unimodular polyhedron, every coordinate maximum `maxCoord ℚ E h i` is a
natural number. -/
theorem maxCoord_integral {k m : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) {h : Fin k → ℤ} (hne : (poly ℚ E h).Nonempty) (i : Fin m) :
    ((⌊maxCoord ℚ E h i⌋₊ : ℕ) : ℚ) = maxCoord ℚ E h i := by
  obtain ⟨c, hc, hci⟩ := exists_feasible_maxCoord hne i
  obtain ⟨z, hz⟩ := feasible_integral hE hc
  rw [← hci, hz i, Nat.floor_natCast]

end Integrality

/-! ## Rounding inside a feasible slice (Lemma `round`) -/

section Round

/-- **Lemma (`round`)**: For a totally unimodular matrix `E`, integral `h`, any real point
`x ∈ relax E h`, and any coordinate subset `S`, there is an integer point `z ∈ fiber E h` with
`⌊x j⌋ ≤ z j ≤ ⌈x j⌉` for every `j ∈ S`. -/
theorem round {k m : ℕ} {E : Matrix (Fin k) (Fin m) ℤ} (hE : IsTotallyUnimodular E)
    {h : Fin k → ℤ} {x : Fin m → ℝ} (hx : x ∈ relax E h) (S : Finset (Fin m)) :
    ∃ z ∈ fiber E h, ∀ j ∈ S, ⌊x j⌋ ≤ (z j : ℤ) ∧ (z j : ℤ) ≤ ⌈x j⌉ := by
  let r := S.card
  let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let idx : Fin r → Fin m := fun t => (e t : Fin m)
  let lo : Fin m → ℤ := fun j => if j ∈ S then ⌊x j⌋ else 0
  let hi : Fin r → ℤ := fun t => ⌈x (idx t)⌉
  have hlo_nn : ∀ j, 0 ≤ lo j := by
    intro j
    dsimp only [lo]
    split_ifs
    · exact Int.floor_nonneg.2 (hx.2 j)
    · exact le_rfl
  have hlo_le : ∀ j, (lo j : ℝ) ≤ x j := by
    intro j
    dsimp only [lo]
    split_ifs
    · exact Int.floor_le (x j)
    · simpa using hx.2 j
  let R : Matrix (Fin r) (Fin m) ℤ := Matrix.of fun t j => if j = idx t then 1 else 0
  let E₁ : Matrix (Fin (k + r)) (Fin m) ℤ := stackRows E R
  have hE₁ : IsTotallyUnimodular E₁ := hE.append_unit_rows R (fun t => ⟨idx t, fun _ => rfl⟩)
  let C : Matrix (Fin (k + r)) (Fin r) ℤ :=
    Matrix.of fun a t => if a = finSumFinEquiv (Sum.inr t) then 1 else 0
  let A' : Matrix (Fin (k + r)) (Fin (m + r)) ℤ := stackCols E₁ C
  have hA' : IsTotallyUnimodular A' :=
    hE₁.append_unit_cols C (fun t => ⟨finSumFinEquiv (Sum.inr t), fun _ => rfl⟩)
  let h₁ : Fin k → ℤ := h - E *ᵥ lo
  let h₂ : Fin r → ℤ := fun t => hi t - lo (idx t)
  let b' : Fin (k + r) → ℤ := fun a => Sum.elim h₁ h₂ (finSumFinEquiv.symm a)
  let y₀ : Fin m → ℝ := fun j => x j - (lo j : ℝ)
  let s₀ : Fin r → ℝ := fun t => (hi t : ℝ) - x (idx t)
  let w₀ : Fin (m + r) → ℝ := fun c => Sum.elim y₀ s₀ (finSumFinEquiv.symm c)
  have hw₀ : w₀ ∈ relax A' b' := by
    refine ⟨?_, ?_⟩
    · funext a
      have hsum :
          (A'.map (Int.cast : ℤ → ℝ) *ᵥ w₀) a =
            (E₁.map (Int.cast : ℤ → ℝ) *ᵥ y₀) a + (C.map (Int.cast : ℤ → ℝ) *ᵥ s₀) a := by
        simp only [mulVec, dotProduct, Matrix.map_apply]
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp [A', w₀]
        · refine Finset.sum_congr rfl fun t _ => ?_
          simp [A', w₀]
      rw [hsum]
      cases ha : finSumFinEquiv.symm a with
      | inl i =>
        have hC0 : (C.map (Int.cast : ℤ → ℝ) *ᵥ s₀) a = 0 := by
          simp only [mulVec, dotProduct, Matrix.map_apply, C, Matrix.of_apply]
          refine Finset.sum_eq_zero fun t _ => ?_
          have hne : a ≠ finSumFinEquiv (Sum.inr t) := by
            intro heq
            have := congrArg finSumFinEquiv.symm heq
            simp [ha] at this
          rw [ite_eq_right_iff.2 fun h => absurd h hne, Int.cast_zero, zero_mul]
        have hE1 : (E₁.map (Int.cast : ℤ → ℝ) *ᵥ y₀) a =
            (E.map (Int.cast : ℤ → ℝ) *ᵥ x) i -
              (E.map (Int.cast : ℤ → ℝ) *ᵥ fun j => (lo j : ℝ)) i := by
          simp only [mulVec, dotProduct, Matrix.map_apply, E₁, stackRows, Matrix.of_apply,
            ha, Sum.elim_inl, y₀, mul_sub, Finset.sum_sub_distrib]
        have hElo : (E.map (Int.cast : ℤ → ℝ) *ᵥ fun j => (lo j : ℝ)) i = ((E *ᵥ lo) i : ℝ) := by
          simp [mulVec, dotProduct]
        rw [hC0, add_zero, hE1, hx.1, hElo]
        simp [b', ha, h₁]
      | inr t =>
        have ha' : a = finSumFinEquiv (Sum.inr t) := (Equiv.symm_apply_eq _).1 ha
        have hC1 : (C.map (Int.cast : ℤ → ℝ) *ᵥ s₀) a = s₀ t := by
          simp only [mulVec, dotProduct, Matrix.map_apply, C, Matrix.of_apply, ha',
            Equiv.apply_eq_iff_eq, Sum.inr.injEq]
          rw [Finset.sum_eq_single t]
          · simp
          · intro t' _ ht'; simp [Ne.symm ht']
          · intro hm; exact absurd (Finset.mem_univ t) hm
        have hE1 : (E₁.map (Int.cast : ℤ → ℝ) *ᵥ y₀) a = y₀ (idx t) := by
          simp only [mulVec, dotProduct, Matrix.map_apply, E₁, stackRows, Matrix.of_apply,
            ha, Sum.elim_inr, R]
          rw [Finset.sum_eq_single (idx t)]
          · simp
          · intro j _ hj; simp [hj]
          · intro hm; exact absurd (Finset.mem_univ (idx t)) hm
        rw [hE1, hC1]
        simp only [y₀, s₀, b', ha, Sum.elim_inr, h₂, Int.cast_sub]
        ring
    · intro c
      cases hc : finSumFinEquiv.symm c with
      | inl j =>
        simp only [w₀, hc, Sum.elim_inl, y₀, sub_nonneg]
        exact hlo_le j
      | inr t =>
        simp only [w₀, hc, Sum.elim_inr, s₀, sub_nonneg]
        exact Int.le_ceil (x (idx t))
  obtain ⟨w, hw⟩ := relax_nonempty_iff.1 ⟨w₀, hw₀⟩
  obtain ⟨wNat, hwNat⟩ := feasible_integral hA' hw
  have hw_eq : A' *ᵥ (fun c => (wNat c : ℤ)) = b' := by
    have hmem := (mem_feasible.1 hw).2.1
    funext a
    have ha := congrFun hmem a
    simp only [mulVec, dotProduct, Matrix.map_apply] at ha
    have hcast : ((A' *ᵥ (fun c => (wNat c : ℤ))) a : ℚ) = (b' a : ℚ) := by
      simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      rw [← ha]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hwNat c]
    exact_mod_cast hcast
  let yInt : Fin m → ℤ := fun j => (wNat (finSumFinEquiv (Sum.inl j)) : ℤ)
  let sInt : Fin r → ℤ := fun t => (wNat (finSumFinEquiv (Sum.inr t)) : ℤ)
  have hsplit : ∀ a : Fin (k + r),
      (A' *ᵥ (fun c => (wNat c : ℤ))) a = (E₁ *ᵥ yInt) a + (C *ᵥ sInt) a := by
    intro a
    simp only [mulVec, dotProduct]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [A', yInt]
    · refine Finset.sum_congr rfl fun t _ => ?_
      simp [A', sInt]
  let z : Fin m → ℕ := fun j => (lo j + yInt j).toNat
  have hz_cast : ∀ j, (z j : ℤ) = lo j + yInt j := fun j =>
    Int.toNat_of_nonneg (add_nonneg (hlo_nn j) (Nat.cast_nonneg _))
  refine ⟨z, ?_, ?_⟩
  · funext i
    have ha := congrFun hw_eq (finSumFinEquiv (Sum.inl i))
    rw [hsplit] at ha
    have hC0 : (C *ᵥ sInt) (finSumFinEquiv (Sum.inl i)) = 0 := by
      simp only [mulVec, dotProduct, C, Matrix.of_apply, Equiv.apply_eq_iff_eq,
        reduceCtorEq, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    have hE1 : (E₁ *ᵥ yInt) (finSumFinEquiv (Sum.inl i)) = (E *ᵥ yInt) i := by
      simp [E₁, mulVec, dotProduct]
    rw [hC0, add_zero, hE1] at ha
    simp only [b', Equiv.symm_apply_apply, Sum.elim_inl, h₁, Pi.sub_apply] at ha
    have hvec : (fun j => (z j : ℤ)) = lo + yInt := funext fun j => hz_cast j
    rw [hvec, mulVec_add, Pi.add_apply, ha]
    ring
  · intro j hj
    let t : Fin r := e.symm ⟨j, hj⟩
    have hidx : idx t = j := by simp [idx, t]
    have ha := congrFun hw_eq (finSumFinEquiv (Sum.inr t))
    rw [hsplit] at ha
    have hC1 : (C *ᵥ sInt) (finSumFinEquiv (Sum.inr t)) = sInt t := by
      simp only [mulVec, dotProduct, C, Matrix.of_apply, Equiv.apply_eq_iff_eq, Sum.inr.injEq]
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ ht'; simp [Ne.symm ht']
      · intro hm; exact absurd (Finset.mem_univ t) hm
    have hE1 : (E₁ *ᵥ yInt) (finSumFinEquiv (Sum.inr t)) = yInt j := by
      simp only [E₁, mulVec, dotProduct, finSumFinEquiv_apply_right, stackRows_natAdd, R,
        Matrix.of_apply, hidx]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj']
      · intro hm; exact absurd (Finset.mem_univ j) hm
    rw [hE1, hC1] at ha
    simp only [b', Equiv.symm_apply_apply, Sum.elim_inr, h₂, hidx] at ha
    have hlo_j : lo j = ⌊x j⌋ := by simp [lo, hj]
    have hhi_t : hi t = ⌈x j⌉ := by simp [hi, hidx]
    have hy_nn : 0 ≤ yInt j := Nat.cast_nonneg _
    have hs_nn : 0 ≤ sInt t := Nat.cast_nonneg _
    rw [hz_cast j]
    constructor <;> linarith

end Round

/-! ## Recovery coefficient bounds for totally unimodular matrices -/

section RecoveryBound

/-- The free-coordinate map `sel` of any `Recovery` is injective. -/
theorem sel_injective_of_recovery {k m d : ℕ} {G : Matrix (Fin k) (Fin m) ℚ}
    {sel : Fin d → Fin m} (P : Recovery G sel) : Function.Injective sel := by
  intro t₁ t₂ h
  have h1 := P.coef_sel t₁ t₁
  have h2 := P.coef_sel t₂ t₁
  rw [h] at h1
  rw [h1] at h2
  by_contra hne
  simp [Ne.symm hne] at h2

/-- The complement of the free coordinates `sel` of any `Recovery` forms a basis (independent
columns of `E`). -/
theorem compl_image_mem_bases {k m d : ℕ} {E : Matrix (Fin k) (Fin m) ℤ} {sel : Fin d → Fin m}
    (P : Recovery (cmat ℚ E) sel) : (Finset.univ.image sel)ᶜ ∈ bases E := by
  rw [mem_bases_iff (K := ℚ)]
  intro v hv hsupp
  have hcomp : v ∘ sel = 0 := by
    funext t
    exact hsupp (sel t) (by simp)
  have heq := P.eq_point v
  rw [hv, hcomp] at heq
  simpa [Recovery.point] using heq

/-- Every recovery coefficient of a totally unimodular matrix lies in `{0, 1, -1}`. -/
theorem coef_mem_zero_one_neg_one {k m d : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) {sel : Fin d → Fin m} (P : Recovery (cmat ℚ E) sel)
    (i : Fin m) (t : Fin d) :
    P.coef i t = 0 ∨ P.coef i t = 1 ∨ P.coef i t = -1 := by
  let S : Finset (Fin m) := Finset.univ.image sel
  let B : Finset (Fin m) := Sᶜ
  have hB : B ∈ bases E := compl_image_mem_bases P
  by_cases hi : i ∈ B
  · let e : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
    let colIdx : Fin B.card → Fin m := fun s => (e s : Fin m)
    obtain ⟨rowIdx, hdet⟩ := exists_unimodular_submatrix hE hB
    let M : Matrix (Fin B.card) (Fin B.card) ℤ := E.submatrix rowIdx colIdx
    have hMdet : M.det * M.det = 1 := by
      change (E.submatrix rowIdx (fun s => (e s : Fin m))).det *
        (E.submatrix rowIdx (fun s => (e s : Fin m))).det = 1
      rcases hdet with h1 | h1 <;> rw [h1] <;> norm_num
    let b : Fin B.card → ℤ := fun a => -E (rowIdx a) (sel t)
    let zB : Fin B.card → ℤ := M.det • M.cramer b
    have hMzB : M *ᵥ zB = b := by
      simp only [zB, mulVec_smul, Matrix.mulVec_cramer, smul_smul, hMdet, one_smul]
    -- Show `v_B = zB` over `ℚ`
    let vB : Fin B.card → ℚ := fun s => P.coef (colIdx s) t
    let MQ : Matrix (Fin B.card) (Fin B.card) ℚ := M.map (Int.castRingHom ℚ)
    have hMQ_det : MQ.det ≠ 0 := by
      have hmap : MQ.det = (M.det : ℚ) := by
        simp only [MQ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Int.coe_castRingHom]
      rw [hmap]
      change (((E.submatrix rowIdx (fun s => (e s : Fin m))).det : ℤ) : ℚ) ≠ 0
      rcases hdet with h1 | h1 <;> rw [h1] <;> norm_num
    have hMQ_vB : MQ *ᵥ vB = fun a => (b a : ℚ) := by
      funext a
      have hcol : (cmat ℚ E *ᵥ (fun j => P.coef j t)) (rowIdx a) = 0 := by
        have h0 := congrFun (P.mulVec_coef (Pi.single t 1)) (rowIdx a)
        rw [mulVec_single_one] at h0
        exact h0
      simp only [cmat, mulVec, dotProduct, Matrix.map_apply] at hcol
      have hsplit :
          ∑ j : Fin m, (E (rowIdx a) j : ℚ) * P.coef j t =
            (∑ j ∈ B, (E (rowIdx a) j : ℚ) * P.coef j t) +
              (∑ j ∈ S, (E (rowIdx a) j : ℚ) * P.coef j t) := by
        rw [← Finset.sum_union disjoint_compl_left]
        simp [B]
      rw [hsplit] at hcol
      have hS_sum : ∑ j ∈ S, (E (rowIdx a) j : ℚ) * P.coef j t = (E (rowIdx a) (sel t) : ℚ) := by
        rw [Finset.sum_eq_single (sel t)]
        · simp [P.coef_sel t t]
        · intro j hj hne
          obtain ⟨t', _, rfl⟩ := Finset.mem_image.1 hj
          have ht' : t' ≠ t := fun h => hne (congrArg sel h)
          simp [P.coef_sel t' t, ht']
        · intro hmem; exact absurd (Finset.mem_image_of_mem sel (Finset.mem_univ t)) hmem
      rw [hS_sum] at hcol
      have hB_sum : (MQ *ᵥ vB) a = ∑ j ∈ B, (E (rowIdx a) j : ℚ) * P.coef j t := by
        simp only [MQ, M, mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
          Int.coe_castRingHom]
        symm
        refine Finset.sum_bij (fun (j : Fin m) (hj : j ∈ B) => e.symm ⟨j, hj⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro j₁ hj₁ j₂ hj₂ heq
          exact congrArg Subtype.val (e.symm.injective heq)
        · intro s _
          exact ⟨(e s : Fin m), (e s).2, by simp⟩
        · intro j hj
          simp [vB, colIdx]
      rw [hB_sum]
      simp only [b, Int.cast_neg]
      linarith
    have hMQ_zB : MQ *ᵥ (fun s => (zB s : ℚ)) = fun a => (b a : ℚ) := by
      funext a
      have ha := congrFun hMzB a
      have hcast := congrArg (Int.cast : ℤ → ℚ) ha
      simpa [MQ, mulVec, dotProduct] using hcast
    have hvB_eq : vB = fun s => (zB s : ℚ) :=
      sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero hMQ_det (by rw [mulVec_sub, hMQ_vB, hMQ_zB, sub_self]))
    let s₀ : Fin B.card := e.symm ⟨i, hi⟩
    have hcoef_eq : P.coef i t = (zB s₀ : ℚ) := by
      have := congrFun hvB_eq s₀
      simpa [vB, colIdx, s₀] using this
    -- Now show `zB s₀ ∈ {0, 1, -1}` via Cramer's rule
    have hcramer_eq : M.cramer b s₀ = -(E.submatrix rowIdx (Function.update colIdx s₀ (sel t))).det := by
      rw [Matrix.cramer_apply]
      have hcol_neg : M.updateCol s₀ b =
          (E.submatrix rowIdx (Function.update colIdx s₀ (sel t))).updateCol s₀
            ((-1 : ℤ) • fun a => E (rowIdx a) (sel t)) := by
        ext a s
        by_cases hs : s = s₀
        · subst hs; simp [b]
        · simp [M, hs]
      rw [hcol_neg, Matrix.det_updateCol_smul]
      have hupd : (E.submatrix rowIdx (Function.update colIdx s₀ (sel t))).updateCol s₀
          (fun a => E (rowIdx a) (sel t)) =
          E.submatrix rowIdx (Function.update colIdx s₀ (sel t)) := by
        ext a s
        by_cases hs : s = s₀
        · subst hs; simp
        · simp [hs]
      rw [hupd]
      ring
    have hminor := hE B.card rowIdx (Function.update colIdx s₀ (sel t))
    have hzB_val : zB s₀ = 0 ∨ zB s₀ = 1 ∨ zB s₀ = -1 := by
      have hval : zB s₀ = M.det * -(E.submatrix rowIdx (Function.update colIdx s₀ (sel t))).det := by
        simp [zB, hcramer_eq]
      rw [hval]
      have hMdet_mem : M.det = 1 ∨ M.det = -1 := hdet
      rcases hMdet_mem with hm | hm <;> rcases hminor with hn | hn | hn <;> simp [hm, hn]
    rw [hcoef_eq]
    rcases hzB_val with hz | hz | hz <;> simp [hz]
  · have hiS : i ∈ S := by simpa [B] using hi
    obtain ⟨t', _, rfl⟩ := Finset.mem_image.1 hiS
    rw [P.coef_sel t' t]
    split_ifs <;> simp

theorem abs_coef_le_one {k m d : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) {sel : Fin d → Fin m} (P : Recovery (cmat ℚ E) sel)
    (i : Fin m) (t : Fin d) : |P.coef i t| ≤ 1 := by
  rcases coef_mem_zero_one_neg_one hE P i t with h | h | h <;> simp [h]

/-- For a totally unimodular matrix, every row sum `∑ t, |P.coef i t|` is at most `d`. -/
theorem sum_abs_coef_le_dim {k m d : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) {sel : Fin d → Fin m} (P : Recovery (cmat ℚ E) sel)
    (i : Fin m) : ∑ t : Fin d, |P.coef i t| ≤ (d : ℚ) := by
  calc ∑ t : Fin d, |P.coef i t|
      ≤ ∑ _t : Fin d, (1 : ℚ) := Finset.sum_le_sum fun t _ => abs_coef_le_one hE P i t
    _ = (d : ℚ) := by simp

end RecoveryBound

/-! ## Single-box and binary-rounded valid fraction bounds (Theorem `single`) -/

section SingleBox

/-- Round a positive natural number up to the nearest power of two: `2 ^ ⌈log₂ w⌉`. -/
def pow2Ceil (w : ℕ) : ℕ := 2 ^ Nat.clog 2 w

theorem pow2Ceil_pos (w : ℕ) : 0 < pow2Ceil w := Nat.pow_pos (by norm_num)

theorem le_pow2Ceil {w : ℕ} : w ≤ pow2Ceil w :=
  Nat.le_pow_clog (by norm_num) w

theorem pow2Ceil_le_two_mul {w : ℕ} (hw : 0 < w) : pow2Ceil w ≤ 2 * w := by
  unfold pow2Ceil
  rcases Nat.eq_zero_or_pos (Nat.clog 2 w) with h0 | hpos
  · rw [h0, pow_zero]; omega
  · have hlt : 2 ^ (Nat.clog 2 w - 1) < w := by
      have hnot : ¬ w ≤ 2 ^ (Nat.clog 2 w - 1) := by
        intro hle
        have := (Nat.clog_le_iff_le_pow (by norm_num)).2 hle
        omega
      omega
    have hpow : 2 ^ Nat.clog 2 w = 2 * 2 ^ (Nat.clog 2 w - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    omega

/-- Side lengths `⌊M (sel t)⌋₊ + 1` of the single outer integer box. -/
def outerWidth {m d : ℕ} (M : Fin m → ℚ) (sel : Fin d → Fin m) (t : Fin d) : ℕ :=
  ⌊M (sel t)⌋₊ + 1

theorem outerWidth_pos {m d : ℕ} (M : Fin m → ℚ) (sel : Fin d → Fin m) (t : Fin d) :
    0 < outerWidth M sel t := Nat.succ_pos _

/-- The single outer integer box for a recovery `P` and right-hand side `h`. -/
noncomputable def outerAffineBox {k m d : ℕ} {E : Matrix (Fin k) (Fin m) ℤ} {sel : Fin d → Fin m}
    (P : Recovery (cmat ℚ E) sel) (h : Fin k → ℤ) : AffineBox m :=
  P.affineBox h (outerWidth (maxCoord ℚ E h) sel) (outerWidth_pos _ _)

/-- The outer integer box with every side length rounded up to a power of two. -/
noncomputable def binaryOuterAffineBox {k m d : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    {sel : Fin d → Fin m} (P : Recovery (cmat ℚ E) sel) (h : Fin k → ℤ) : AffineBox m :=
  P.affineBox h (fun t => pow2Ceil (outerWidth (maxCoord ℚ E h) sel t))
    (fun _ => pow2Ceil_pos _)

/-- On a bounded nonempty relaxation, the single outer box represents `fiber E h`. -/
theorem represents_outerAffineBox {k m d : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    {h : Fin k → ℤ} {sel : Fin d → Fin m} (P : Recovery (cmat ℚ E) sel)
    (hb : Bornology.IsBounded (relax E h)) (hne : (relax E h).Nonempty) :
    Box.Represents [(outerAffineBox P h).toBox] (fiber E h) := by
  have hg : ∃ x : Fin m → ℚ, E.map (Int.cast : ℤ → ℚ) *ᵥ x = fun j => (h j : ℚ) := by
    obtain ⟨c, hc⟩ := relax_nonempty_iff.1 hne
    exact ⟨c, (mem_feasible.1 hc).2.1⟩
  refine ⟨fun B hB => ?_, List.pairwise_singleton _ _, ?_⟩
  · simp only [List.mem_singleton] at hB
    subst hB
    exact Recovery.injOn_affineBox
  · simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left, outerAffineBox]
    have himg := Recovery.image_affineBox (P := P) (g := h)
      (w := outerWidth (maxCoord ℚ E h) sel) (hw := outerWidth_pos _ _) hg
    rw [himg]
    ext x
    simp only [mem_fiber, Set.mem_ofPred_eq, iff_self_and]
    intro hx t
    have hxr : (fun j => (x j : ℝ)) ∈ relax E h := cast_mem_relax hx
    have hle : (x (sel t) : ℝ) ≤ (maxCoord ℚ E h (sel t) : ℝ) :=
      (relax_isGreatest_maxCoord hb hne (sel t)).2 ⟨_, hxr, rfl⟩
    have hleq : (x (sel t) : ℚ) ≤ maxCoord ℚ E h (sel t) := by exact_mod_cast hle
    have hfl : x (sel t) ≤ ⌊maxCoord ℚ E h (sel t)⌋₊ := Nat.le_floor hleq
    exact Nat.lt_succ_of_le hfl

/-- On a bounded nonempty relaxation, the binary-rounded outer box also represents `fiber E h`. -/
theorem represents_binaryOuterAffineBox {k m d : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    {h : Fin k → ℤ} {sel : Fin d → Fin m} (P : Recovery (cmat ℚ E) sel)
    (hb : Bornology.IsBounded (relax E h)) (hne : (relax E h).Nonempty) :
    Box.Represents [(binaryOuterAffineBox P h).toBox] (fiber E h) := by
  have hg : ∃ x : Fin m → ℚ, E.map (Int.cast : ℤ → ℚ) *ᵥ x = fun j => (h j : ℚ) := by
    obtain ⟨c, hc⟩ := relax_nonempty_iff.1 hne
    exact ⟨c, (mem_feasible.1 hc).2.1⟩
  refine ⟨fun B hB => ?_, List.pairwise_singleton _ _, ?_⟩
  · simp only [List.mem_singleton] at hB
    subst hB
    exact Recovery.injOn_affineBox
  · simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left, binaryOuterAffineBox]
    have himg := Recovery.image_affineBox (P := P) (g := h)
      (w := fun t => pow2Ceil (outerWidth (maxCoord ℚ E h) sel t))
      (hw := fun _ => pow2Ceil_pos _) hg
    rw [himg]
    ext x
    simp only [mem_fiber, Set.mem_ofPred_eq, iff_self_and]
    intro hx t
    have hxr : (fun j => (x j : ℝ)) ∈ relax E h := cast_mem_relax hx
    have hle : (x (sel t) : ℝ) ≤ (maxCoord ℚ E h (sel t) : ℝ) :=
      (relax_isGreatest_maxCoord hb hne (sel t)).2 ⟨_, hxr, rfl⟩
    have hleq : (x (sel t) : ℚ) ≤ maxCoord ℚ E h (sel t) := by exact_mod_cast hle
    have hfl : x (sel t) ≤ ⌊maxCoord ℚ E h (sel t)⌋₊ := Nat.le_floor hleq
    exact lt_of_lt_of_le (Nat.lt_succ_of_le hfl) le_pow2Ceil

/-- When `d = 0`, a nonempty totally unimodular relaxation has a unique feasible point, which is
integral, and the zero-dimensional outer box has valid fraction `1`. -/
theorem single_box_dim_zero {k m : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) {h : Fin k → ℤ} (hne : (relax E h).Nonempty)
    {sel : Fin 0 → Fin m} (P : Recovery (cmat ℚ E) sel) :
    Box.Represents [(outerAffineBox P h).toBox] (fiber E h) ∧
      (outerAffineBox P h).toBox.size = 1 ∧
      (outerAffineBox P h).toBox.validCount = 1 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨z, hz, _⟩ := round hE hx ∅
  have hg : ∃ xq : Fin m → ℚ, E.map (Int.cast : ℤ → ℚ) *ᵥ xq = fun j => (h j : ℚ) := by
    obtain ⟨c, hc⟩ := relax_nonempty_iff.1 ⟨x, hx⟩
    exact ⟨c, (mem_feasible.1 hc).2.1⟩
  have hrep : Box.Represents [(outerAffineBox P h).toBox] (fiber E h) := by
    refine ⟨fun B hB => ?_, List.pairwise_singleton _ _, ?_⟩
    · simp only [List.mem_singleton] at hB
      subst hB
      exact Recovery.injOn_affineBox
    · simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left, outerAffineBox]
      have himg := Recovery.image_affineBox (P := P) (g := h)
        (w := outerWidth (maxCoord ℚ E h) sel) (hw := outerWidth_pos _ _) hg
      rw [himg]
      ext y
      simp only [mem_fiber, Set.mem_ofPred_eq, iff_self_and]
      intro _ t; exact t.elim0
  have hsize : (outerAffineBox P h).toBox.size = 1 :=
    Box.size_eq_one_of_dim_eq_zero _ rfl
  have hle : (outerAffineBox P h).toBox.validCount ≤ 1 :=
    hsize ▸ (outerAffineBox P h).toBox.validCount_le_size
  have hpos : 0 < (outerAffineBox P h).toBox.validCount := by
    have hcard := hrep.ncard_eq
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hcard
    rw [← hcard]
    exact Set.ncard_pos hrep.finite |>.2 ⟨z, hz⟩
  exact ⟨hrep, hsize, by omega⟩

/-- Elementary grid-count inequality: for `0 < δ ≤ 1` and any `M : ℕ`,
`δ * (M + 1) / 3 ≤ 1 + ⌊2 * δ * M / 3⌋₊`. -/
private theorem grid_count_ge {δ : ℝ} (_hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ) :
    δ / 3 * ((M + 1 : ℕ) : ℝ) ≤ ((1 + ⌊2 * δ * (M : ℝ) / 3⌋₊ : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [Nat.cast_zero, mul_zero, zero_div, Nat.floor_zero, add_zero, Nat.cast_one,
      zero_add, mul_one]
    linarith
  · have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hfl : 2 * δ * (M : ℝ) / 3 < (⌊2 * δ * (M : ℝ) / 3⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    push_cast
    nlinarith

/-- If `⌊r⌋ ≤ n ≤ ⌈r⌉`, then `|(n : ℝ) - r| < 1`. -/
private theorem abs_sub_lt_one_of_floor_le_le_ceil {r : ℝ} {n : ℤ}
    (hlo : ⌊r⌋ ≤ n) (hhi : n ≤ ⌈r⌉) : |(n : ℝ) - r| < 1 := by
  have h1 : r - 1 < (⌊r⌋ : ℝ) := Int.sub_one_lt_floor r
  have h2 : (⌈r⌉ : ℝ) < r + 1 := Int.ceil_lt_add_one r
  have hlo' : (⌊r⌋ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
  have hhi' : (n : ℝ) ≤ (⌈r⌉ : ℝ) := by exact_mod_cast hhi
  rw [abs_lt]
  constructor <;> linarith

/-- **Theorem (`single`, outer box)**: For a totally unimodular matrix `E`, integral `h`, bounded
nonempty relaxation `relax E h`, sorted coordinate order `l`, and `d > 0`, the single outer box
represents `fiber E h` and has valid fraction at least `(6 m d) ^ (-d)`. -/
theorem single_box_density {k m : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) {h : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax E h)) (hne : (relax E h).Nonempty)
    {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hs : l.Pairwise fun a b => maxCoord ℚ E h a ≤ maxCoord ℚ E h b)
    (P : Recovery (cmat ℚ E) (select (cmat ℚ E) l).get)
    (hd : 0 < (select (cmat ℚ E) l).length) :
    Box.Represents [(outerAffineBox P h).toBox] (fiber E h) ∧
      ((6 * (m : ℝ) * ((select (cmat ℚ E) l).length : ℝ))⁻¹) ^ (select (cmat ℚ E) l).length *
          ((outerAffineBox P h).toBox.size : ℝ) ≤
        ((outerAffineBox P h).toBox.validCount : ℝ) := by
  let d := (select (cmat ℚ E) l).length
  let sel := (select (cmat ℚ E) l).get
  have hrep := represents_outerAffineBox P hb hne
  refine ⟨hrep, ?_⟩
  have hm : 0 < m := (sel ⟨0, hd⟩).pos
  have hneq : (poly ℚ E h).Nonempty := by
    obtain ⟨c, hc⟩ := relax_nonempty_iff.1 hne
    exact ⟨c, (mem_feasible.1 hc).2⟩
  -- Coefficient bound `C_* = d`, `δ = 1 / (2 m d)`.
  have hCpos_q : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hC : ∀ i, ∑ t : Fin d, |P.coef i t| ≤ (d : ℚ) := sum_abs_coef_le_dim hE P
  set δ : ℝ := delta m ((d : ℚ) : ℝ)
  have hδ_pos : 0 < δ := delta_pos hm (by exact_mod_cast hd)
  have hδ_le_one : δ ≤ 1 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hden : (1 : ℝ) ≤ 2 * (m : ℝ) * ((d : ℚ) : ℝ) := by push_cast; nlinarith
    exact (div_le_one (by positivity)).2 hden
  -- Every maximum `maxCoord ℚ E h i` is a natural number `Mnat i`.
  let Mnat : Fin m → ℕ := fun i => ⌊maxCoord ℚ E h i⌋₊
  have hMnat : ∀ i, (Mnat i : ℝ) = (maxCoord ℚ E h i : ℝ) := fun i => by
    have hq := maxCoord_integral hE hneq i
    exact_mod_cast hq
  -- Grid in the inner box with step 3.
  let p : Fin m → ℝ := fun i => (center ℚ E h i : ℝ)
  let leftEnd : Fin d → ℝ := fun t => p (sel t) - δ * (Mnat (sel t) : ℝ)
  let q : Fin d → ℕ := fun t => 1 + ⌊2 * δ * (Mnat (sel t) : ℝ) / 3⌋₊
  let grid : Finset (Fin d → ℕ) := Fintype.piFinset fun t => Finset.range (q t)
  let gPt : (Fin d → ℕ) → (Fin d → ℝ) := fun idx t => leftEnd t + 3 * (idx t : ℝ)
  have hgPt_in : ∀ idx ∈ grid, gPt idx ∈
      innerBox sel p (fun i => (maxCoord ℚ E h i : ℝ)) δ := by
    intro idx hidx
    rw [mem_innerBox]
    intro t
    have ht_lt : idx t < q t := Finset.mem_range.1 (Fintype.mem_piFinset.1 hidx t)
    have ht_le : (idx t : ℝ) ≤ (⌊2 * δ * (Mnat (sel t) : ℝ) / 3⌋₊ : ℝ) := by
      dsimp only [q] at ht_lt
      have : idx t ≤ ⌊2 * δ * (Mnat (sel t) : ℝ) / 3⌋₊ := by omega
      exact_mod_cast this
    have hfl_le : (⌊2 * δ * (Mnat (sel t) : ℝ) / 3⌋₊ : ℝ) ≤ 2 * δ * (Mnat (sel t) : ℝ) / 3 :=
      Nat.floor_le (by positivity)
    rw [← hMnat (sel t)]
    constructor
    · simp only [gPt, leftEnd]
      linarith [show (0 : ℝ) ≤ 3 * (idx t : ℝ) by positivity]
    · simp only [gPt, leftEnd]
      linarith
  -- Round each grid point to an integer point in `fiber E h`.
  have hround_ex : ∀ idx : Fin d → ℕ, idx ∈ grid →
      ∃ z ∈ fiber E h, ∀ t : Fin d, ⌊gPt idx t⌋ ≤ (z (sel t) : ℤ) ∧ (z (sel t) : ℤ) ≤ ⌈gPt idx t⌉ := by
    intro idx hidx
    have hmem := relax_innerBox_subset hne hl hs P hCpos_q hC (hgPt_in idx hidx)
    obtain ⟨x, hx, hxsel⟩ := hmem
    obtain ⟨z, hz, hzround⟩ := round hE hx (Finset.univ.image sel)
    refine ⟨z, hz, fun t => ?_⟩
    have hxt : x (sel t) = gPt idx t := congrFun hxsel t
    rw [← hxt]
    exact hzround (sel t) (Finset.mem_image_of_mem sel (Finset.mem_univ t))
  classical
  let roundPt : (Fin d → ℕ) → (Fin m → ℕ) := fun idx =>
    if hidx : idx ∈ grid then (hround_ex idx hidx).choose else fun _ => 0
  have hround_mem : ∀ idx ∈ grid, roundPt idx ∈ fiber E h := fun idx hidx => by
    simp only [roundPt, dite_eq_left hidx]
    exact (hround_ex idx hidx).choose_spec.1
  have hround_bounds : ∀ idx ∈ grid, ∀ t : Fin d,
      ⌊gPt idx t⌋ ≤ (roundPt idx (sel t) : ℤ) ∧ (roundPt idx (sel t) : ℤ) ≤ ⌈gPt idx t⌉ := by
    intro idx hidx t
    simp only [roundPt, dite_eq_left hidx]
    exact (hround_ex idx hidx).choose_spec.2 t
  have hround_inj : Set.InjOn roundPt ↑grid := by
    intro idx₁ h₁ idx₂ h₂ heq
    by_contra hne_idx
    have hex_t : ∃ t : Fin d, idx₁ t ≠ idx₂ t := by
      by_contra hall
      push Not at hall
      exact hne_idx (funext hall)
    obtain ⟨t, ht⟩ := hex_t
    have hb₁ := abs_sub_lt_one_of_floor_le_le_ceil (hround_bounds idx₁ h₁ t).1
      (hround_bounds idx₁ h₁ t).2
    have hb₂ := abs_sub_lt_one_of_floor_le_le_ceil (hround_bounds idx₂ h₂ t).1
      (hround_bounds idx₂ h₂ t).2
    have hsame : (roundPt idx₁ (sel t) : ℝ) = (roundPt idx₂ (sel t) : ℝ) := by
      rw [heq]
    have hlt2 : |gPt idx₁ t - gPt idx₂ t| < 2 := by
      have htri : |gPt idx₁ t - gPt idx₂ t| ≤
          |((roundPt idx₁ (sel t) : ℤ) : ℝ) - gPt idx₁ t| +
            |((roundPt idx₂ (sel t) : ℤ) : ℝ) - gPt idx₂ t| := by
        rw [show gPt idx₁ t - gPt idx₂ t =
            (((roundPt idx₂ (sel t) : ℤ) : ℝ) - gPt idx₂ t) -
              (((roundPt idx₁ (sel t) : ℤ) : ℝ) - gPt idx₁ t) by
          simp [hsame]]
        have := abs_sub (((roundPt idx₂ (sel t) : ℤ) : ℝ) - gPt idx₂ t)
          (((roundPt idx₁ (sel t) : ℤ) : ℝ) - gPt idx₁ t)
        linarith
      linarith
    have hge3 : (3 : ℝ) ≤ |gPt idx₁ t - gPt idx₂ t| := by
      have hdiff : gPt idx₁ t - gPt idx₂ t = 3 * ((idx₁ t : ℝ) - (idx₂ t : ℝ)) := by
        simp only [gPt]; ring
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h1 : (1 : ℝ) ≤ |(idx₁ t : ℝ) - (idx₂ t : ℝ)| := by
        rcases lt_or_gt_of_ne ht with hlt | hgt
        · have : (idx₁ t : ℝ) + 1 ≤ (idx₂ t : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (idx₂ t : ℝ) + 1 ≤ (idx₁ t : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          rw [abs_of_pos (by linarith)]; linarith
      linarith
    linarith
  -- Count valid tuples via the injection from `grid` into `fiber E h`.
  have hcard_le : grid.card ≤ (outerAffineBox P h).toBox.validCount := by
    have hncard := hrep.ncard_eq
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hncard
    rw [← hncard]
    have hsub : roundPt '' (grid : Set (Fin d → ℕ)) ⊆ fiber E h := by
      rintro _ ⟨idx, hidx, rfl⟩
      exact hround_mem idx hidx
    calc grid.card = (grid : Set (Fin d → ℕ)).ncard := (Set.ncard_coe_finset grid).symm
      _ = (roundPt '' (grid : Set (Fin d → ℕ))).ncard := (hround_inj.ncard_image).symm
      _ ≤ (fiber E h).ncard := Set.ncard_le_ncard hsub hrep.finite
  have hgrid_card : (grid.card : ℝ) = ∏ t : Fin d, (q t : ℝ) := by
    have : grid.card = ∏ t : Fin d, q t := by
      simp [grid, Fintype.card_piFinset]
    rw [this, Nat.cast_prod]
  have hsize_eq : ((outerAffineBox P h).toBox.size : ℝ) =
      ∏ t : Fin d, ((Mnat (sel t) + 1 : ℕ) : ℝ) := by
    simp only [outerAffineBox, AffineBox.toBox, Box.size, Mnat, Nat.cast_prod]
    rfl
  have hδ3 : δ / 3 = (6 * (m : ℝ) * (d : ℝ))⁻¹ := by
    simp only [δ, delta, Rat.cast_natCast]
    field_simp
    ring
  calc ((6 * (m : ℝ) * (d : ℝ))⁻¹) ^ d * ((outerAffineBox P h).toBox.size : ℝ)
      = (δ / 3) ^ d * ∏ t : Fin d, ((Mnat (sel t) + 1 : ℕ) : ℝ) := by rw [hδ3, hsize_eq]
    _ = ∏ t : Fin d, (δ / 3 * ((Mnat (sel t) + 1 : ℕ) : ℝ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ t : Fin d, (q t : ℝ) := by
        have hprod : ∀ s : Finset (Fin d),
            ∏ t ∈ s, (δ / 3 * ((Mnat (sel t) + 1 : ℕ) : ℝ)) ≤ ∏ t ∈ s, (q t : ℝ) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.prod_cons, Finset.prod_cons]
            exact mul_le_mul (grid_count_ge hδ_pos hδ_le_one (Mnat (sel a))) ih
              (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
        exact hprod Finset.univ
    _ = (grid.card : ℝ) := hgrid_card.symm
    _ ≤ ((outerAffineBox P h).toBox.validCount : ℝ) := by exact_mod_cast hcard_le

/-- **Theorem (`single`, binary-rounded box)**: Rounding every side length of the single outer box
up to a power of two gives a box representing `fiber E h` with valid fraction at least
`(12 m d) ^ (-d)`. -/
theorem single_box_binary_density {k m : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) {h : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax E h)) (hne : (relax E h).Nonempty)
    {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (hs : l.Pairwise fun a b => maxCoord ℚ E h a ≤ maxCoord ℚ E h b)
    (P : Recovery (cmat ℚ E) (select (cmat ℚ E) l).get)
    (hd : 0 < (select (cmat ℚ E) l).length) :
    Box.Represents [(binaryOuterAffineBox P h).toBox] (fiber E h) ∧
      ((12 * (m : ℝ) * ((select (cmat ℚ E) l).length : ℝ))⁻¹) ^ (select (cmat ℚ E) l).length *
          ((binaryOuterAffineBox P h).toBox.size : ℝ) ≤
        ((binaryOuterAffineBox P h).toBox.validCount : ℝ) := by
  set d := (select (cmat ℚ E) l).length
  obtain ⟨hrep_out, hdens_out⟩ := single_box_density hE hb hne hl hs P hd
  have hrep_bin := represents_binaryOuterAffineBox P hb hne
  refine ⟨hrep_bin, ?_⟩
  have hvalid_eq : (binaryOuterAffineBox P h).toBox.validCount =
      (outerAffineBox P h).toBox.validCount := by
    have h1 := hrep_bin.ncard_eq
    have h2 := hrep_out.ncard_eq
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1 h2
    omega
  have hsize_le : ((binaryOuterAffineBox P h).toBox.size : ℝ) ≤
      (2 : ℝ) ^ d * ((outerAffineBox P h).toBox.size : ℝ) := by
    have hnat : (binaryOuterAffineBox P h).toBox.size ≤
        2 ^ d * (outerAffineBox P h).toBox.size := by
      simp only [binaryOuterAffineBox, outerAffineBox, AffineBox.toBox, Box.size]
      calc ∏ t : Fin d, pow2Ceil (outerWidth (maxCoord ℚ E h) (select (cmat ℚ E) l).get t)
          ≤ ∏ t : Fin d, (2 * outerWidth (maxCoord ℚ E h) (select (cmat ℚ E) l).get t) :=
            Finset.prod_le_prod fun t _ => pow2Ceil_le_two_mul (outerWidth_pos _ _ t)
        _ = 2 ^ d * ∏ t : Fin d, outerWidth (maxCoord ℚ E h) (select (cmat ℚ E) l).get t := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  have hfactor : ((12 * (m : ℝ) * (d : ℝ))⁻¹) ^ d * (2 : ℝ) ^ d =
      ((6 * (m : ℝ) * (d : ℝ))⁻¹) ^ d := by
    rw [← mul_pow]
    congr 1
    have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ((select (cmat ℚ E) l).get ⟨0, hd⟩).pos.ne'
    have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
    field_simp
    ring
  rw [hvalid_eq]
  calc ((12 * (m : ℝ) * (d : ℝ))⁻¹) ^ d * ((binaryOuterAffineBox P h).toBox.size : ℝ)
      ≤ ((12 * (m : ℝ) * (d : ℝ))⁻¹) ^ d * ((2 : ℝ) ^ d * ((outerAffineBox P h).toBox.size : ℝ)) :=
        mul_le_mul_of_nonneg_left hsize_le (by positivity)
    _ = (((12 * (m : ℝ) * (d : ℝ))⁻¹) ^ d * (2 : ℝ) ^ d) * ((outerAffineBox P h).toBox.size : ℝ) :=
        by ring
    _ = ((6 * (m : ℝ) * (d : ℝ))⁻¹) ^ d * ((outerAffineBox P h).toBox.size : ℝ) := by rw [hfactor]
    _ ≤ ((outerAffineBox P h).toBox.validCount : ℝ) := hdens_out

/-- `Box.DensityBound` form of `single_box_density` using the canonical order `order (maxCoord ℚ E h)`. -/
theorem single_box_default {k m : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) {h : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax E h)) (hne : (relax E h).Nonempty)
    (P : Recovery (cmat ℚ E) (select (cmat ℚ E) (order (maxCoord ℚ E h))).get)
    (hd : 0 < (select (cmat ℚ E) (order (maxCoord ℚ E h))).length) :
    Box.Represents [(outerAffineBox P h).toBox] (fiber E h) ∧
      Box.DensityBound [(outerAffineBox P h).toBox]
        ((6 * (m : ℝ) * ((select (cmat ℚ E) (order (maxCoord ℚ E h))).length : ℝ)) ^
          (-((select (cmat ℚ E) (order (maxCoord ℚ E h))).length : ℤ))) := by
  obtain ⟨hrep, hdens⟩ :=
    single_box_density hE hb hne (mem_order _) (pairwise_order_le _) P hd
  refine ⟨hrep, ?_⟩
  intro B hB
  simp only [List.mem_singleton] at hB
  subst hB
  rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
  exact hdens

/-- `Box.DensityBound` form of `single_box_binary_density` using the canonical order. -/
theorem single_box_binary_default {k m : ℕ} {E : Matrix (Fin k) (Fin m) ℤ}
    (hE : IsTotallyUnimodular E) {h : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax E h)) (hne : (relax E h).Nonempty)
    (P : Recovery (cmat ℚ E) (select (cmat ℚ E) (order (maxCoord ℚ E h))).get)
    (hd : 0 < (select (cmat ℚ E) (order (maxCoord ℚ E h))).length) :
    Box.Represents [(binaryOuterAffineBox P h).toBox] (fiber E h) ∧
      Box.DensityBound [(binaryOuterAffineBox P h).toBox]
        ((12 * (m : ℝ) * ((select (cmat ℚ E) (order (maxCoord ℚ E h))).length : ℝ)) ^
          (-((select (cmat ℚ E) (order (maxCoord ℚ E h))).length : ℤ))) := by
  obtain ⟨hrep, hdens⟩ :=
    single_box_binary_density hE hb hne (mem_order _) (pairwise_order_le _) P hd
  refine ⟨hrep, ?_⟩
  intro B hB
  simp only [List.mem_singleton] at hB
  subst hB
  rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
  exact hdens

end SingleBox

/-! ## Boundary examples -/

section Examples

/-- Any zero matrix is totally unimodular. -/
theorem isTotallyUnimodular_zero (k m : ℕ) :
    IsTotallyUnimodular (0 : Matrix (Fin k) (Fin m) ℤ) := by
  intro n r c
  cases n with
  | zero => exact Or.inr (Or.inl Matrix.det_isEmpty)
  | succ n =>
    exact Or.inl (Matrix.det_eq_zero_of_row_eq_zero 0 (fun _ => rfl))

/-- The identity matrix is totally unimodular. -/
theorem isTotallyUnimodular_one (m : ℕ) :
    IsTotallyUnimodular (1 : Matrix (Fin m) (Fin m) ℤ) := by
  have h := (isTotallyUnimodular_zero 0 m).append_unit_rows (1 : Matrix (Fin m) (Fin m) ℤ)
    (fun i => ⟨i, fun j => by
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]⟩)
  have heq : (1 : Matrix (Fin m) (Fin m) ℤ) =
      (stackRows (0 : Matrix (Fin 0) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ)).submatrix
        (fun i => finSumFinEquiv (Sum.inr i)) id := by
    ext i j
    simp only [stackRows, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
      Equiv.symm_apply_apply, Sum.elim_inr]
  rw [heq]
  exact h.submatrix _ _

/-- No columns (`m = 0, d = 0`): the zero-dimensional box represents `fiber 0 ![0]` with
`size = validCount = 1`. -/
example :
    let E : Matrix (Fin 1) (Fin 0) ℤ := 0
    let h : Fin 1 → ℤ := ![0]
    let P : Recovery (cmat ℚ E) (Fin.elim0 : Fin 0 → Fin 0) :=
      { base := 0
        coef := 0
        base_mul_add := by ext i; exact i.elim0
        mul_coef := by ext i j; exact j.elim0
        selMat_mul_coef := by ext i; exact i.elim0 }
    Box.Represents [(outerAffineBox P h).toBox] (fiber E h) ∧
      (outerAffineBox P h).toBox.size = 1 ∧
      (outerAffineBox P h).toBox.validCount = 1 := by
  intro E h P
  have hne : (relax E h).Nonempty := ⟨Fin.elim0, by simp [mem_relax, E, h, funext_iff]⟩
  exact single_box_dim_zero (isTotallyUnimodular_zero 1 0) hne P

/-- Zero-dimensional kernel (`E = 1`, `h = ![2, 3]`): `d = 0`, unique integral solution, valid
fraction `1`. -/
example :
    let E : Matrix (Fin 2) (Fin 2) ℤ := 1
    let h : Fin 2 → ℤ := ![2, 3]
    let P : Recovery (cmat ℚ E) (Fin.elim0 : Fin 0 → Fin 2) :=
      { base := 1
        coef := 0
        base_mul_add := by ext i j; fin_cases i <;> fin_cases j <;> simp [E, cmat]
        mul_coef := by ext i j; exact j.elim0
        selMat_mul_coef := by ext i; exact i.elim0 }
    Box.Represents [(outerAffineBox P h).toBox] (fiber E h) ∧
      (outerAffineBox P h).toBox.size = 1 ∧
      (outerAffineBox P h).toBox.validCount = 1 := by
  intro E h P
  have hne : (relax E h).Nonempty := by
    refine ⟨![2, 3], ?_, fun j => by fin_cases j <;> norm_num⟩
    funext i; fin_cases i <;> simp [E, h, mulVec, dotProduct]
  exact single_box_dim_zero (isTotallyUnimodular_one 2) hne P

/-- Simplex `x₀ + x₁ = 5` (`m = 2, d = 1`): `E = !![1, 1]` is totally unimodular, `round` rounds
`(2.3, 2.7)` to an integer point in the fiber with `2 ≤ z₀ ≤ 3`, and `single_box_default` /
`single_box_binary_default` give valid fractions `≥ 1 / 12` and `≥ 1 / 24`. -/
theorem simplex_tu : IsTotallyUnimodular (!![1, 1] : Matrix (Fin 1) (Fin 2) ℤ) := by
  intro n r c
  cases n with
  | zero => exact Or.inr (Or.inl Matrix.det_isEmpty)
  | succ n =>
    cases n with
    | zero =>
      have h : ((!![(1 : ℤ), 1]).submatrix r c).det = 1 := by
        rw [Matrix.det_fin_one]
        have hr : r 0 = 0 := Subsingleton.elim _ _
        simp only [Matrix.submatrix_apply, hr]
        rcases Fin.eq_zero_or_eq_succ (c 0) with hc | ⟨j, hc⟩
        · simp [hc]
        · have hj : j = 0 := Subsingleton.elim _ _
          simp [hc, hj]
      exact Or.inr (Or.inl h)
    | succ n =>
      have hrow : ((!![(1 : ℤ), 1]).submatrix r c) 0 =
          ((!![(1 : ℤ), 1]).submatrix r c) 1 := by
        funext j
        simp [Subsingleton.elim (r 0) (r 1)]
      exact Or.inl (Matrix.det_zero_of_row_eq Fin.zero_ne_one hrow)

example :
    ∃ z ∈ fiber (!![1, 1] : Matrix (Fin 1) (Fin 2) ℤ) ![5],
      (2 : ℤ) ≤ (z 0 : ℤ) ∧ (z 0 : ℤ) ≤ 3 := by
  have hx : (![(23 : ℝ) / 10, 27 / 10] : Fin 2 → ℝ) ∈
      relax (!![1, 1] : Matrix (Fin 1) (Fin 2) ℤ) ![5] := by
    refine ⟨?_, fun j => by fin_cases j <;> norm_num⟩
    funext i; fin_cases i; simp [mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  obtain ⟨z, hz, hzr⟩ := round simplex_tu hx {0}
  refine ⟨z, hz, ?_⟩
  have h0 := hzr 0 (by simp)
  have hfl : ⌊(23 : ℝ) / 10⌋ = 2 := by rw [Int.floor_eq_iff]; norm_num
  have hcl : ⌈(23 : ℝ) / 10⌉ = 3 := by rw [Int.ceil_eq_iff]; norm_num
  simpa [hfl, hcl] using h0

example :
    let E : Matrix (Fin 1) (Fin 2) ℤ := !![1, 1]
    let h : Fin 1 → ℤ := ![5]
    let P := recovery (cmat ℚ E) (mem_order (maxCoord ℚ E h))
    Box.Represents [(outerAffineBox P h).toBox] (fiber E h) ∧
      Box.DensityBound [(outerAffineBox P h).toBox]
        ((6 * (2 : ℝ) * ((select (cmat ℚ E) (order (maxCoord ℚ E h))).length : ℝ)) ^
          (-((select (cmat ℚ E) (order (maxCoord ℚ E h))).length : ℤ))) ∧
      Box.Represents [(binaryOuterAffineBox P h).toBox] (fiber E h) ∧
      Box.DensityBound [(binaryOuterAffineBox P h).toBox]
        ((12 * (2 : ℝ) * ((select (cmat ℚ E) (order (maxCoord ℚ E h))).length : ℝ)) ^
          (-((select (cmat ℚ E) (order (maxCoord ℚ E h))).length : ℤ))) := by
  intro E h P
  have hne : (relax E h).Nonempty := by
    refine ⟨![5, 0], ?_, fun j => by fin_cases j <;> norm_num⟩
    funext i; fin_cases i; simp [E, h, mulVec, dotProduct, Fin.sum_univ_two]
  have hb : Bornology.IsBounded (relax E h) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨5, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    have h0 := congrFun hx.1 0
    simp [E, h, mulVec, dotProduct, Fin.sum_univ_two] at h0
    have hnn0 := hx.2 0
    have hnn1 := hx.2 1
    rw [Real.norm_eq_abs]
    fin_cases j
    · simp only [Fin.isValue, Fin.zero_eta, abs_of_nonneg hnn0]; linarith
    · simp only [Fin.isValue, Fin.mk_one, abs_of_nonneg hnn1]; linarith
  have hd : 0 < (select (cmat ℚ E) (order (maxCoord ℚ E h))).length := by
    rw [length_select (mem_order _)]
    have hv : (![1, -1] : Fin 2 → ℚ) ∈ kernel (cmat ℚ E) := by
      rw [mem_kernel]; funext i; fin_cases i; simp [E, cmat, mulVec, dotProduct, Fin.sum_univ_two]
    have hv0 : (![1, -1] : Fin 2 → ℚ) ≠ 0 := by
      intro heq; have := congrFun heq 0; simp at this
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, hv⟩, fun h0 => hv0 (congrArg Subtype.val h0)⟩
  obtain ⟨h1, h2⟩ := single_box_default simplex_tu hb hne P hd
  obtain ⟨h3, h4⟩ := single_box_binary_default simplex_tu hb hne P hd
  exact ⟨h1, h2, h3, h4⟩

end Examples

end TU

end LinearFiber
