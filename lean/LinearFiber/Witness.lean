module

public import LinearFiber.Core
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Data.DFinsupp.WellFounded

/-!
# A bounded witness for feasibility

For a fixed integer matrix `E` there is an effectively computable integer `c_E ≥ 1` such that, if
`E z = h` has a nonnegative integral solution, it has one with `z i ≤ c_E (1 + ‖h‖₁)` for every
`i` (`exists_small_witness`).

Subsets of columns are encoded by masks, so that every matrix stays indexed by `Fin m`.

* `gram E S` is the Gram matrix of the columns in `S`, completed by the identity outside `S`. Its
  determinant vanishes exactly when the columns in `S` admit a nonzero integer relation
  (`det_gram_eq_zero_iff`); the columns are independent otherwise.
* `leftInv E S = adj (gram E S) * (E restricted to S)ᵀ` satisfies
  `leftInv E S * restrict E S = det (gram E S) • mask S` (`leftInv_mul_restrict`): divided by the
  determinant it is a rational left inverse of the columns in `S` (`ratLeftInv_mul`).
* `relation E S j` is the integer relation obtained from an independent set `S` and a column
  `j ∉ S` depending on it (`relation_spec`). Its entries are bounded by a constant `relBound E`
  (the `K₀` of the proof). Every dependent set of columns contains such a relation, which may be
  oriented so that its first nonzero entry is positive (`exists_oriented_relation`).
* For a lexicographically least solution, the columns of the coordinates at least `K₀` are
  independent (`independent_large_of_lexMin`). The left inverse then bounds those coordinates
  linearly in `‖h‖₁` (`lexMin_le`).

The constants `relBound`, `invNorm`, `witnessConst` are ordinary (computable) functions of `E`,
built from determinants and adjugates of finitely many integer matrices; the witness itself is
only shown to exist. `witnessBound_lt_two_pow` bounds the bit length of `c_E (1 + ‖h‖₁)` by
`size c_E + L`, where `L` is the input length of `h`.
-/

@[expose] public section

open Matrix Finset

namespace LinearFiber.Witness

variable {k m : ℕ}

/-! ## Norms -/

/-- The `ℓ¹` norm `∑ |h l|`. -/
def l1 {n : ℕ} (h : Fin n → ℤ) : ℕ := ∑ l, (h l).natAbs

/-- The sum of the absolute values of the entries of a matrix. -/
def matNorm {a b : ℕ} (P : Matrix (Fin a) (Fin b) ℤ) : ℕ := ∑ i, ∑ l, (P i l).natAbs

theorem natAbs_le_l1 {n : ℕ} (h : Fin n → ℤ) (i : Fin n) : (h i).natAbs ≤ l1 h :=
  single_le_sum (f := fun l => (h l).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem natAbs_le_matNorm {a b : ℕ} (P : Matrix (Fin a) (Fin b) ℤ) (i : Fin a) (l : Fin b) :
    (P i l).natAbs ≤ matNorm P :=
  (single_le_sum (f := fun l => (P i l).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ l)).trans
    (single_le_sum (f := fun i => ∑ l, (P i l).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem l1_sub_le {n : ℕ} (u v : Fin n → ℤ) : l1 (u - v) ≤ l1 u + l1 v := by
  unfold l1; rw [← sum_add_distrib]
  exact sum_le_sum fun l _ => by simpa using Int.natAbs_sub_le (u l) (v l)

/-- `‖P r‖₁ ≤ ∑ |P i l| |r l|`. -/
theorem l1_mulVec_le_sum {a b : ℕ} (P : Matrix (Fin a) (Fin b) ℤ) (r : Fin b → ℤ) :
    l1 (P *ᵥ r) ≤ ∑ i, ∑ l, (P i l).natAbs * (r l).natAbs := by
  refine sum_le_sum fun i _ => ?_
  simp only [mulVec, dotProduct]
  refine (Int.natAbs_sum_le _ _).trans (le_of_eq ?_)
  simp [Int.natAbs_mul]

theorem l1_mulVec_le {a b : ℕ} (P : Matrix (Fin a) (Fin b) ℤ) (r : Fin b → ℤ) :
    l1 (P *ᵥ r) ≤ matNorm P * l1 r := by
  calc l1 (P *ᵥ r) ≤ ∑ i, ∑ l, (P i l).natAbs * (r l).natAbs := l1_mulVec_le_sum P r
    _ ≤ ∑ i, ∑ l, (P i l).natAbs * l1 r :=
      sum_le_sum fun i _ => sum_le_sum fun l _ => Nat.mul_le_mul_left _ (natAbs_le_l1 r l)
    _ = matNorm P * l1 r := by simp only [matNorm, sum_mul]

theorem l1_mulVec_le_of_le {a b : ℕ} (P : Matrix (Fin a) (Fin b) ℤ) {r : Fin b → ℤ} {B : ℕ}
    (hr : ∀ l, (r l).natAbs ≤ B) : l1 (P *ᵥ r) ≤ matNorm P * B := by
  calc l1 (P *ᵥ r) ≤ ∑ i, ∑ l, (P i l).natAbs * (r l).natAbs := l1_mulVec_le_sum P r
    _ ≤ ∑ i, ∑ l, (P i l).natAbs * B :=
      sum_le_sum fun i _ => sum_le_sum fun l _ => Nat.mul_le_mul_left _ (hr l)
    _ = matNorm P * B := by simp only [matNorm, sum_mul]

/-! ## Masks, Gram matrices and left inverses -/

/-- The diagonal projection onto the coordinates in `S`. -/
def mask (S : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℤ :=
  diagonal fun i => if i ∈ S then 1 else 0

/-- `E` with the columns outside `S` replaced by zero. -/
def restrict (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m)) : Matrix (Fin k) (Fin m) ℤ :=
  E * mask S

/-- The Gram matrix of the columns in `S`, completed by the identity outside `S`. -/
def gram (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℤ :=
  (restrict E S)ᵀ * restrict E S + (1 - mask S)

/-- Numerator of a rational left inverse of the columns in `S`; the denominator is
`det (gram E S)`. -/
def leftInv (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m)) : Matrix (Fin m) (Fin k) ℤ :=
  adjugate (gram E S) * (restrict E S)ᵀ

/-- A vector is supported on `S`. -/
def Supported (S : Finset (Fin m)) (v : Fin m → ℤ) : Prop := ∀ i, i ∉ S → v i = 0

section Algebra

variable (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m))

theorem mask_mulVec (v : Fin m → ℤ) : mask S *ᵥ v = fun i => if i ∈ S then v i else 0 := by
  ext i; simp [mask, mulVec_diagonal]

theorem mask_mulVec_eq_self_iff {v : Fin m → ℤ} : mask S *ᵥ v = v ↔ Supported S v := by
  rw [mask_mulVec, funext_iff]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ S <;> simp [hi, eq_comm]

theorem mask_mul_mask : mask S * mask S = mask S := by
  simp only [mask, diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp

theorem transpose_mask : (mask S)ᵀ = mask S := diagonal_transpose _

theorem mask_mul_one_sub : mask S * (1 - mask S) = 0 := by
  rw [mul_sub, mul_one, mask_mul_mask, sub_self]

theorem one_sub_mul_mask : (1 - mask S) * mask S = 0 := by
  rw [sub_mul, one_mul, mask_mul_mask, sub_self]

theorem one_sub_mask_mul_self : (1 - mask S) * (1 - mask S) = 1 - mask S := by
  rw [sub_mul, one_mul, mask_mul_one_sub, sub_zero]

theorem restrict_mul_one_sub : restrict E S * (1 - mask S) = 0 := by
  rw [restrict, Matrix.mul_assoc, mask_mul_one_sub, Matrix.mul_zero]

theorem one_sub_mul_restrict_transpose : (1 - mask S) * (restrict E S)ᵀ = 0 := by
  have := congrArg transpose (restrict_mul_one_sub E S)
  rwa [transpose_mul, transpose_sub, transpose_one, transpose_mask, transpose_zero] at this

theorem gram_mul_one_sub : gram E S * (1 - mask S) = 1 - mask S := by
  rw [gram, Matrix.add_mul, Matrix.mul_assoc, restrict_mul_one_sub, Matrix.mul_zero, zero_add,
    one_sub_mask_mul_self]

theorem one_sub_mul_gram : (1 - mask S) * gram E S = 1 - mask S := by
  rw [gram, Matrix.mul_add, ← Matrix.mul_assoc, one_sub_mul_restrict_transpose, Matrix.zero_mul,
    zero_add, one_sub_mask_mul_self]

/-- `adj (gram E S) / det` is a rational left inverse of the columns in `S`. -/
theorem leftInv_mul_restrict : leftInv E S * restrict E S = (gram E S).det • mask S := by
  have h1 : (restrict E S)ᵀ * restrict E S = gram E S - (1 - mask S) := by
    rw [gram, add_sub_cancel_right]
  have h2 : adjugate (gram E S) * (1 - mask S) = (gram E S).det • (1 - mask S) := by
    conv_lhs => rw [← gram_mul_one_sub E S, ← Matrix.mul_assoc, adjugate_mul, smul_mul,
      Matrix.one_mul]
  rw [leftInv, Matrix.mul_assoc, h1, Matrix.mul_sub, adjugate_mul, h2, ← smul_sub,
    sub_sub_cancel]

/-- The rows of `leftInv E S` outside `S` vanish. -/
theorem one_sub_mul_leftInv : (1 - mask S) * leftInv E S = 0 := by
  have h : (1 - mask S) * adjugate (gram E S) = (gram E S).det • (1 - mask S) := by
    conv_lhs => rw [← one_sub_mul_gram E S, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one]
  rw [leftInv, ← Matrix.mul_assoc, h, smul_mul, one_sub_mul_restrict_transpose, smul_zero]

theorem supported_leftInv_mulVec (r : Fin k → ℤ) : Supported S (leftInv E S *ᵥ r) := by
  rw [← mask_mulVec_eq_self_iff]
  have h := congrArg (· *ᵥ r) (one_sub_mul_leftInv E S)
  simp only [← mulVec_mulVec, zero_mulVec, sub_mulVec, one_mulVec] at h
  exact (sub_eq_zero.mp h).symm

theorem restrict_mulVec_of_supported {v : Fin m → ℤ} (hv : Supported S v) :
    restrict E S *ᵥ v = E *ᵥ v := by
  rw [restrict, ← mulVec_mulVec, (mask_mulVec_eq_self_iff S).mpr hv]

/-- On vectors supported on `S`, `leftInv E S` inverts `E` up to the factor `det (gram E S)`. -/
theorem leftInv_mulVec_mulVec {v : Fin m → ℤ} (hv : Supported S v) :
    leftInv E S *ᵥ (E *ᵥ v) = (gram E S).det • v := by
  rw [← restrict_mulVec_of_supported E S hv, mulVec_mulVec, leftInv_mul_restrict, smul_mulVec,
    (mask_mulVec_eq_self_iff S).mpr hv]

theorem gram_mulVec_eq_zero_iff {w : Fin m → ℤ} :
    gram E S *ᵥ w = 0 ↔ Supported S w ∧ E *ᵥ w = 0 := by
  constructor
  · intro hw
    have hs : Supported S w := by
      have h := congrArg ((1 - mask S) *ᵥ ·) hw
      simp only [mulVec_mulVec, one_sub_mul_gram, mulVec_zero, sub_mulVec, one_mulVec] at h
      exact (mask_mulVec_eq_self_iff S).mp (sub_eq_zero.mp h).symm
    have hr : (restrict E S)ᵀ *ᵥ (restrict E S *ᵥ w) = 0 := by
      have h0 : (1 - mask S) *ᵥ w = 0 := by
        rw [sub_mulVec, one_mulVec, (mask_mulVec_eq_self_iff S).mpr hs, sub_self]
      rw [gram, add_mulVec, h0, add_zero, ← mulVec_mulVec] at hw
      exact hw
    have hz : restrict E S *ᵥ w ⬝ᵥ (restrict E S *ᵥ w) = 0 := by
      have := congrArg (w ⬝ᵥ ·) hr
      rwa [dotProduct_mulVec, vecMul_transpose, dotProduct_zero] at this
    exact ⟨hs, (restrict_mulVec_of_supported E S hs).symm.trans (dotProduct_self_eq_zero.mp hz)⟩
  · rintro ⟨hs, he⟩
    rw [gram, add_mulVec, ← mulVec_mulVec, restrict_mulVec_of_supported E S hs, he, mulVec_zero,
      zero_add, sub_mulVec, one_mulVec, (mask_mulVec_eq_self_iff S).mpr hs, sub_self]

/-- The columns in `S` are dependent exactly when the Gram determinant vanishes. -/
theorem det_gram_eq_zero_iff :
    (gram E S).det = 0 ↔ ∃ w ≠ 0, Supported S w ∧ E *ᵥ w = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  simp only [gram_mulVec_eq_zero_iff]

theorem det_gram_ne_zero_iff :
    (gram E S).det ≠ 0 ↔ ∀ w, Supported S w → E *ᵥ w = 0 → w = 0 := by
  rw [Ne, det_gram_eq_zero_iff]; push Not
  exact forall_congr' fun w => ⟨fun h hs he => by_contra fun hw => h hw hs he,
    fun h hw hs he => hw (h hs he)⟩

/-- The rational left inverse `adj (gram E S) * (E restricted to S)ᵀ / det (gram E S)`. -/
def ratLeftInv (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m)) : Matrix (Fin m) (Fin k) ℚ :=
  ((gram E S).det : ℚ)⁻¹ • (leftInv E S).map (Int.castRingHom ℚ)

/-- For independent columns, `ratLeftInv E S` is a left inverse of the columns in `S`. -/
theorem ratLeftInv_mul (hS : (gram E S).det ≠ 0) :
    ratLeftInv E S * (restrict E S).map (Int.castRingHom ℚ) = (mask S).map (Int.castRingHom ℚ) := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℚ)) (leftInv_mul_restrict E S)
  simp only [Matrix.map_mul] at h
  rw [ratLeftInv, smul_mul, h, map_smul' _ _ _ (map_mul _), smul_smul, eq_intCast,
    inv_mul_cancel₀ (Int.cast_ne_zero.mpr hS), one_smul]

theorem gram_empty : gram E ∅ = 1 := by
  have : mask (∅ : Finset (Fin m)) = 0 := by simp [mask]
  simp [gram, restrict, this]

end Algebra

/-! ## Integer relations of dependent columns -/

/-- The relation `adj(G_S) E_Sᵀ E_j - det(G_S) e_j` between a column `j` and an independent set
`S` on which it depends. -/
def relation (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m)) (j : Fin m) : Fin m → ℤ :=
  leftInv E S *ᵥ (fun l => E l j) - (gram E S).det • Pi.single j 1

/-- The bound `K₀`: one more than every entry of every `relation E S j`. -/
def relBound (E : Matrix (Fin k) (Fin m) ℤ) : ℕ :=
  1 + ∑ S : Finset (Fin m), ∑ j, (l1 (leftInv E S *ᵥ fun l => E l j) + (gram E S).det.natAbs)

theorem one_le_relBound (E : Matrix (Fin k) (Fin m) ℤ) : 1 ≤ relBound E := Nat.le_add_right _ _

theorem natAbs_relation_lt (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m)) (j i : Fin m) :
    (relation E S j i).natAbs < relBound E := by
  have h1 : (relation E S j i).natAbs ≤
      l1 (leftInv E S *ᵥ fun l => E l j) + (gram E S).det.natAbs := by
    refine (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (natAbs_le_l1 _ i) ?_)
    by_cases h : i = j <;> simp [h]
  have h2 := (single_le_sum (f := fun j => l1 (leftInv E S *ᵥ fun l => E l j) +
      (gram E S).det.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
    (single_le_sum (f := fun S : Finset (Fin m) => ∑ j, (l1 (leftInv E S *ᵥ fun l => E l j) +
      (gram E S).det.natAbs)) (fun _ _ => Nat.zero_le _) (mem_univ S))
  unfold relBound; omega

theorem mulVec_single_one (E : Matrix (Fin k) (Fin m) ℤ) (j : Fin m) :
    E *ᵥ Pi.single j 1 = fun l => E l j := by
  ext l; simp [Matrix.mulVec_single]

/-- If `S` is independent and `insert j S` dependent, `relation E S j` is a nonzero relation
supported on `insert j S`. -/
theorem relation_spec (E : Matrix (Fin k) (Fin m) ℤ) {S : Finset (Fin m)} {j : Fin m}
    (hj : j ∉ S) (hS : (gram E S).det ≠ 0) (hdep : (gram E (insert j S)).det = 0) :
    relation E S j ≠ 0 ∧ Supported (insert j S) (relation E S j) ∧
      E *ᵥ relation E S j = 0 := by
  have hsupp := supported_leftInv_mulVec E S (fun l => E l j)
  have hjval : relation E S j j = -(gram E S).det := by
    simp [relation, hsupp j hj]
  refine ⟨fun h => hS (by have := congrFun h j; rw [hjval] at this; simpa using this), ?_, ?_⟩
  · intro i hi
    have hiS : i ∉ S := fun h => hi (mem_insert_of_mem h)
    have hij : i ≠ j := fun h => hi (h ▸ mem_insert_self _ _)
    simp [relation, hsupp i hiS, hij]
  · obtain ⟨w, hw0, hws, hwE⟩ := (det_gram_eq_zero_iff E _).mp hdep
    -- split `w` into its part on `S` and its entry at `j`
    set w' : Fin m → ℤ := mask S *ᵥ w
    have hw'S : Supported S w' := by
      intro i hi; simp [w', mask_mulVec, hi]
    have hsplit : w = w' + w j • Pi.single j 1 := by
      ext i
      by_cases hi : i ∈ S
      · have : i ≠ j := fun h => hj (h ▸ hi)
        simp [w', mask_mulVec, hi, this]
      · by_cases hij : i = j
        · subst hij; simp [w', mask_mulVec, hi]
        · simp [w', mask_mulVec, hi, hij, hws i (by simp [hij, hi])]
    have hwj : w j ≠ 0 := by
      intro h
      refine hw0 ((det_gram_ne_zero_iff E S).mp hS w (fun i hi => ?_) hwE)
      rw [hsplit]; simp [h, hw'S i hi]
    have hcol : w j • (fun l => E l j) = -(E *ᵥ w') := by
      have := hwE; rw [hsplit, mulVec_add, mulVec_smul, mulVec_single_one] at this
      exact eq_neg_of_add_eq_zero_right this
    have : w j • (E *ᵥ relation E S j) = 0 := by
      rw [relation, mulVec_sub, mulVec_smul, mulVec_single_one, smul_sub, ← mulVec_smul,
        ← mulVec_smul, hcol, smul_comm (w j) (gram E S).det, hcol, mulVec_neg, mulVec_neg,
        leftInv_mulVec_mulVec E S hw'S, mulVec_smul, smul_neg, sub_self]
    exact (smul_eq_zero.mp this).resolve_left hwj

/-- Every dependent set of columns `J` carries an integer relation, supported on `J`, with entries
of absolute value less than `K₀` and with first nonzero entry positive. -/
theorem exists_oriented_relation (E : Matrix (Fin k) (Fin m) ℤ) {J : Finset (Fin m)}
    (hJ : (gram E J).det = 0) :
    ∃ v : Fin m → ℤ, Supported J v ∧ E *ᵥ v = 0 ∧ (∀ i, (v i).natAbs < relBound E) ∧
      ∃ i₀, 0 < v i₀ ∧ ∀ i < i₀, v i = 0 := by
  -- a largest independent subset of `J`
  have hne : (J.powerset.filter fun S => (gram E S).det ≠ 0).Nonempty :=
    ⟨∅, by simp [gram_empty]⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image _ Finset.card hne
  simp only [mem_filter, mem_powerset] at hS hmax
  obtain ⟨hSJ, hSdet⟩ := hS
  have hSneJ : S ≠ J := fun h => hSdet (h ▸ hJ)
  obtain ⟨j, hjJ, hjS⟩ := exists_of_ssubset (lt_of_le_of_ne hSJ hSneJ)
  have hdep : (gram E (insert j S)).det = 0 := by
    by_contra h
    have := hmax _ ⟨insert_subset hjJ hSJ, h⟩
    rw [card_insert_of_notMem hjS] at this; omega
  obtain ⟨hv0, hvs, hvE⟩ := relation_spec E hjS hSdet hdep
  set v := relation E S j
  obtain ⟨i₀, hi₀, hmin⟩ := WellFounded.has_min wellFounded_lt {i | v i ≠ 0}
    (by by_contra h; exact hv0 (funext fun i => by by_contra hi; exact h ⟨i, hi⟩))
  have hbefore : ∀ i < i₀, v i = 0 := fun i hi => by
    by_contra h; exact hmin i h hi
  have hsupp : Supported J v := fun i hi => hvs i fun h =>
    hi ((mem_insert.mp h).elim (· ▸ hjJ) (hSJ ·))
  rcases lt_or_gt_of_ne (show v i₀ ≠ 0 from hi₀) with hneg | hpos
  · refine ⟨-v, fun i hi => by simp [hsupp i hi], by rw [mulVec_neg, hvE, neg_zero],
      fun i => by simpa using natAbs_relation_lt E S j i, i₀, by simpa using hneg,
      fun i hi => by simp [hbefore i hi]⟩
  · exact ⟨v, hsupp, hvE, natAbs_relation_lt E S j, i₀, hpos, hbefore⟩

/-! ## The lexicographically least solution -/

/-- `z` is a lexicographically least point of `fiber E h`. -/
def IsLexMin (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) (z : Fin m → ℕ) : Prop :=
  z ∈ fiber E h ∧ ∀ z' ∈ fiber E h, ¬ toLex z' < toLex z

theorem exists_isLexMin {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ}
    (hne : (fiber E h).Nonempty) : ∃ z, IsLexMin E h z := by
  obtain ⟨y, hy, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Lex (Fin m → ℕ)))
    (toLex '' fiber E h) (hne.image _)
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨z, hz, fun z' hz' hlt => hmin _ ⟨z', hz', rfl⟩ hlt⟩

/-- The coordinates of `z` that are at least `K₀`. -/
def large (E : Matrix (Fin k) (Fin m) ℤ) (z : Fin m → ℕ) : Finset (Fin m) :=
  univ.filter fun i => relBound E ≤ z i

/-- For a lexicographically least solution, the columns of the large coordinates are
independent: otherwise subtracting an oriented relation gives a smaller solution. -/
theorem independent_large_of_lexMin {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ}
    {z : Fin m → ℕ} (hz : IsLexMin E h z) : (gram E (large E z)).det ≠ 0 := by
  intro hdep
  obtain ⟨v, hvs, hvE, hvb, i₀, hpos, hbefore⟩ := exists_oriented_relation E hdep
  have hnn : ∀ i, v i ≤ z i := fun i => by
    by_cases hi : i ∈ large E z
    · have h1 := hvb i
      have h2 : relBound E ≤ z i := (mem_filter.mp hi).2
      have : v i ≤ (v i).natAbs := Int.le_natAbs
      omega
    · rw [hvs i hi]; exact Int.natCast_nonneg _
  set z' : Fin m → ℕ := fun i => ((z i : ℤ) - v i).toNat
  have hz'cast : (fun i => (z' i : ℤ)) = (fun i => (z i : ℤ)) - v := by
    ext i; simp only [z', Pi.sub_apply]; rw [Int.toNat_of_nonneg (by linarith [hnn i])]
  have hz'mem : z' ∈ fiber E h := by
    rw [mem_fiber, hz'cast, mulVec_sub, hvE, sub_zero]; exact hz.1
  refine hz.2 z' hz'mem ⟨i₀, fun i hi => ?_, ?_⟩
  · have := congrFun hz'cast i
    simp only [Pi.sub_apply, hbefore i hi, sub_zero] at this
    exact_mod_cast this
  · have := congrFun hz'cast i₀
    simp only [Pi.sub_apply] at this
    show z' i₀ < z i₀
    omega

/-! ## The witness bound -/

/-- A bound for every rational left inverse in the finite list. -/
def invNorm (E : Matrix (Fin k) (Fin m) ℤ) : ℕ := ∑ S : Finset (Fin m), matNorm (leftInv E S)

/-- The constant `c_E`. -/
def witnessConst (E : Matrix (Fin k) (Fin m) ℤ) : ℕ :=
  relBound E + invNorm E * (1 + matNorm E * relBound E)

/-- The witness bound `B(h) = c_E (1 + ‖h‖₁)`. -/
def witnessBound (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) : ℕ :=
  witnessConst E * (1 + l1 h)

theorem one_le_witnessConst (E : Matrix (Fin k) (Fin m) ℤ) : 1 ≤ witnessConst E :=
  (one_le_relBound E).trans (Nat.le_add_right _ _)

theorem matNorm_le_invNorm (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m)) :
    matNorm (leftInv E S) ≤ invNorm E :=
  single_le_sum (f := fun S : Finset (Fin m) => matNorm (leftInv E S))
    (fun _ _ => Nat.zero_le _) (mem_univ S)

/-- Every coordinate of a lexicographically least solution is at most `c_E (1 + ‖h‖₁)`. -/
theorem lexMin_le {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ} {z : Fin m → ℕ}
    (hz : IsLexMin E h z) (i : Fin m) : z i ≤ witnessBound E h := by
  set J := large E z
  set K := relBound E
  by_cases hi : i ∈ J
  swap
  · have : z i < K := by simpa [J, large] using hi
    calc z i ≤ K * 1 := by omega
      _ ≤ witnessConst E * (1 + l1 h) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  -- split `z` into its large and small parts
  set x : Fin m → ℤ := fun i => if i ∈ J then (z i : ℤ) else 0
  set y : Fin m → ℤ := fun i => if i ∈ J then 0 else (z i : ℤ)
  have hxs : Supported J x := fun i hi => by simp [x, hi]
  have hy : ∀ l, (y l).natAbs ≤ K := fun l => by
    by_cases hl : l ∈ J
    · simp [y, hl]
    · have : z l < K := by simpa [J, large] using hl
      simp only [y, hl, ite_false, Int.natAbs_natCast]; omega
  have hEx : E *ᵥ x = h - E *ᵥ y := by
    have hxy : (fun i => (z i : ℤ)) = x + y := by
      ext i; by_cases hi : i ∈ J <;> simp [x, y, hi]
    have := hz.1; rw [mem_fiber, hxy, mulVec_add] at this
    rw [← this, add_sub_cancel_right]
  have hdet := independent_large_of_lexMin hz
  have key := leftInv_mulVec_mulVec E J hxs
  rw [hEx] at key
  have hxi : z i ≤ ((leftInv E J *ᵥ (h - E *ᵥ y)) i).natAbs := by
    rw [key, Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]
    simp only [x, hi, ite_true, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hdet)
  have hr : l1 (h - E *ᵥ y) ≤ l1 h + matNorm E * K :=
    (l1_sub_le _ _).trans (Nat.add_le_add_left (l1_mulVec_le_of_le E hy) _)
  have hP := (natAbs_le_l1 _ i).trans (l1_mulVec_le (leftInv E J) (h - E *ᵥ y))
  have hP' : matNorm (leftInv E J) * l1 (h - E *ᵥ y) ≤ invNorm E * (l1 h + matNorm E * K) :=
    Nat.mul_le_mul (matNorm_le_invNorm E J) hr
  have hfin : invNorm E * (l1 h + matNorm E * K) ≤ witnessConst E * (1 + l1 h) := by
    unfold witnessConst
    have : l1 h + matNorm E * K ≤ (1 + matNorm E * K) * (1 + l1 h) := by
      generalize matNorm E * K = a; generalize l1 h = b; nlinarith [Nat.zero_le (a * b)]
    calc invNorm E * (l1 h + matNorm E * K)
        ≤ invNorm E * ((1 + matNorm E * K) * (1 + l1 h)) := Nat.mul_le_mul_left _ this
      _ ≤ (K + invNorm E * (1 + matNorm E * K)) * (1 + l1 h) := by
        rw [← Nat.mul_assoc, Nat.add_mul]; exact Nat.le_add_left _ _
  exact hxi.trans (hP.trans (hP'.trans hfin))

/-- **Small witness.** If `E z = h` has a nonnegative integral solution, it has one with
`z i ≤ c_E (1 + ‖h‖₁)` for every `i`, where `c_E = witnessConst E ≥ 1` depends only on `E`. -/
theorem exists_small_witness {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ}
    (hne : (fiber E h).Nonempty) :
    ∃ z ∈ fiber E h, ∀ i, z i ≤ witnessConst E * (1 + l1 h) := by
  obtain ⟨z, hz⟩ := exists_isLexMin hne
  exact ⟨z, hz.1, lexMin_le hz⟩

/-- The fiber is nonempty exactly when it meets the box `[0, B(h)]^m`. -/
theorem fiber_nonempty_iff {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ} :
    (fiber E h).Nonempty ↔ ∃ z ∈ fiber E h, ∀ i, z i ≤ witnessBound E h :=
  ⟨exists_small_witness, fun ⟨z, hz, _⟩ => ⟨z, hz⟩⟩

/-! ## Bit length of the bound -/

theorem one_add_sum_le_prod {n : ℕ} (a : Fin n → ℕ) : 1 + ∑ l, a l ≤ ∏ l, (1 + a l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have := ih (fun l => a l.succ)
    calc 1 + (a 0 + ∑ i : Fin n, a i.succ) ≤ (1 + a 0) * (1 + ∑ i : Fin n, a i.succ) := by
          generalize a 0 = u; generalize ∑ i : Fin n, a i.succ = v; nlinarith [Nat.zero_le (u * v)]
      _ ≤ (1 + a 0) * ∏ i : Fin n, (1 + a i.succ) := Nat.mul_le_mul_left _ this

theorem one_add_l1_le_two_pow_inputLen {n : ℕ} (h : Fin n → ℤ) :
    1 + l1 h ≤ 2 ^ inputLen h := by
  calc 1 + l1 h ≤ ∏ l, (1 + (h l).natAbs) := one_add_sum_le_prod _
    _ ≤ ∏ l, 2 ^ intLen (h l) := prod_le_prod fun l _ => by
        have := Nat.lt_size_self (h l).natAbs
        unfold intLen; rw [pow_add]; omega
    _ = 2 ^ ∑ l, intLen (h l) := (prod_pow_eq_pow_sum _ _ _)
    _ ≤ 2 ^ inputLen h := Nat.pow_le_pow_right (by norm_num) (by unfold inputLen; omega)

/-- `B(h) < 2 ^ (size c_E + L)`: the bound, hence every coordinate of the witness, has
`O_E(L)` bits. -/
theorem witnessBound_lt_two_pow (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) :
    witnessBound E h < 2 ^ ((witnessConst E).size + inputLen h) := by
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self _) (one_add_l1_le_two_pow_inputLen h)
    (by positivity)

/-! ## Boundary examples -/

/-- The constant is computed by evaluation in the kernel. -/
example : witnessConst !![(1 : ℤ)] = 9 := by decide
example : witnessConst !![(1 : ℤ), 1] = 57 := by decide

/-- No rows and no columns: the single empty vector, `c_E = 1`. -/
example : witnessConst (0 : Matrix (Fin 0) (Fin 0) ℤ) = 1 := by decide

/-- The relation between the two equal columns of `(1 1)`, oriented with first entry positive. -/
example : relation !![(1 : ℤ), 1] {0} 1 = ![1, -1] := by decide
example : !![(1 : ℤ), 1] *ᵥ ![1, -1] = 0 := by decide

/-- A dependent pair of columns has vanishing Gram determinant, a single nonzero column does not. -/
example : (gram !![(1 : ℤ), 1] univ).det = 0 := by decide
example : (gram !![(1 : ℤ), 1] {0}).det = 1 := by decide

/-- `ratLeftInv` of the column `2`: the left inverse `1/2`. -/
example : ratLeftInv !![(2 : ℤ)] univ = !![1 / 2] := by
  have h1 : leftInv !![(2 : ℤ)] univ = !![2] := by decide
  have h2 : (gram !![(2 : ℤ)] univ).det = 4 := by decide
  rw [ratLeftInv, h1, h2]
  ext i j; fin_cases i; fin_cases j
  simp; norm_num

/-- The linear term is necessary: for `E = (1)` the only solution of `z = t` is `t`. -/
example (t : ℕ) (z : Fin 1 → ℕ) (hz : z ∈ fiber !![(1 : ℤ)] ![(t : ℤ)]) : z 0 = t := by
  have := congrFun hz 0
  simp [mulVec, dotProduct] at this
  exact_mod_cast this

/-- An unbounded fiber (`x₀ = x₁`) still has a witness within the bound, for every `h`. -/
example (h : Fin 1 → ℤ) (hne : (fiber !![(1 : ℤ), -1] h).Nonempty) :
    ∃ z ∈ fiber !![(1 : ℤ), -1] h, ∀ i, z i ≤ 57 * (1 + l1 h) := by
  have hc : witnessConst !![(1 : ℤ), -1] = 57 := by decide
  simpa [hc] using exists_small_witness hne

/-- An empty fiber: `2 z = 1`. The lemma asserts nothing, and the box criterion agrees. -/
example : ¬ ∃ z ∈ fiber !![(2 : ℤ)] ![1], ∀ i, z i ≤ witnessBound !![(2 : ℤ)] ![1] := by
  rintro ⟨z, hz, -⟩
  have := congrFun hz 0
  simp [mulVec, dotProduct] at this
  omega

end LinearFiber.Witness
