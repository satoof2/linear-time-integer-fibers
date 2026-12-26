module
public import LinearFiber.Residue
public import LinearFiber.Padding

@[expose] public section
namespace LinearFiber.Normalize
open Residue Padding Matrix
variable {m : ℕ} (P : AffineBox m)

def keys := (boxResidues P).filter fun r => ∀ j, r j < P.width j
abbrev Key := ↥(keys P)
variable (r : Key P)

def lift (z : Fin P.dim → ℕ) := fun j => r.val j + P.den * z j

theorem rem_lift (z : Fin P.dim → ℕ) :
    (fun j => lift P r z j % P.den) = r.val := by
  funext j
  simp [lift, Nat.mod_eq_of_lt (lt_of_mem_residues
    (Finset.mem_filter.mp r.property).1 j)]

theorem integral (z : Fin P.dim → ℕ) :
    ∃ x : Fin m → ℤ, ∀ i, P.recover (lift P r z) i = x i := by
  rw [exists_int_recover_iff, rem_lift]
  exact (Finset.mem_filter.mp r.property).1

def side (j : Fin P.dim) := (P.width j - 1 - r.val j) / P.den + 1

theorem range_iff (j : Fin P.dim) (n : ℕ) :
    n < side P r j ↔ r.val j + P.den * n < P.width j := by
  have := (Finset.mem_filter.mp r.property).2 j
  rw [side, Nat.lt_succ_iff, Nat.le_div_iff_mul_le P.den_pos, Nat.mul_comm]
  omega

def rect : Box (Fin m → ℕ) where
  dim := P.dim
  width := side P r
  width_pos _ := Nat.succ_pos _
  test z := P.test (lift P r z)
  out z := P.out (lift P r z)

theorem valid (z : Fin P.dim → ℕ) :
    (rect P r).IsValid z ↔ P.toBox.IsValid (lift P r z) := by
  unfold Box.IsValid
  apply and_congr _ Iff.rfl
  exact (Box.mem_tuples (B := rect P r) (y := z)).trans
    ((forall_congr' fun j => range_iff P r j (z j)).trans
      (Box.mem_tuples (B := P.toBox) (y := lift P r z)).symm)

theorem sub : (rect P r).image ⊆ P.toBox.image := by
  intro x hx
  obtain ⟨z,hz,e⟩ := Box.mem_image.mp hx
  exact Box.mem_image.mpr ⟨_, (valid P r z).mp hz,e⟩

theorem small : (rect P r).size ≤ P.toBox.size := by
  apply Finset.prod_le_prod
  intro j _
  exact Nat.succ_le_of_lt ((Nat.div_le_self _ _).trans_lt (by
    have := P.width_pos j
    change P.width j - 1 - r.val j < P.width j
    omega))

noncomputable def parts := (keys P).attach.toList.map (rect P)
noncomputable def boxes (ps : List (AffineBox m)) := ps.flatMap parts

theorem cover_one {x} (hx : x ∈ P.toBox.image) :
    ∃ B ∈ parts P, x ∈ B.image := by
  obtain ⟨y,hy,e⟩ := Box.mem_image.mp hx
  let r : Key P := ⟨fun j => y j % P.den, Finset.mem_filter.mpr
    ⟨(test_iff (P := P) |>.mp hy.2).1, fun j =>
      (Nat.mod_le _ _).trans_lt (Box.mem_tuples.mp hy.1 j)⟩⟩
  let z := fun j => y j / P.den
  have h : lift P r z = y := funext fun j => Nat.mod_add_div _ _
  refine ⟨rect P r, List.mem_map.mpr ⟨r, by simp, rfl⟩, Box.mem_image.mpr
    ⟨z,(valid P r z).mpr (h.symm ▸ hy), ?_⟩⟩
  change P.toBox.out (lift P r z) = x
  rw [h,e]

open Box
variable {ps : List (AffineBox m)} {S : Set (Fin m → ℕ)}

theorem represents (h : Represents (ps.map AffineBox.toBox) S) :
    Represents (boxes ps) S := by
  have inj := fun (A : AffineBox m) (ha : A ∈ ps) =>
    h.injOn A.toBox (List.mem_map_of_mem ha)
  have subset : ∀ A : AffineBox m, ∀ B ∈ parts A, B.image ⊆ A.toBox.image := by
    intro A B hb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
    exact sub A k
  constructor
  · intro B hb
    obtain ⟨A,ha,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
    intro z hz w hw e
    have eq := inj A ha (Box.mem_validTuples.mpr ((valid A k z).mp (Box.mem_validTuples.mp hz)))
      (Box.mem_validTuples.mpr ((valid A k w).mp (Box.mem_validTuples.mp hw))) e
    funext j
    exact Nat.eq_of_mul_eq_mul_left A.den_pos (Nat.add_left_cancel (congrFun eq j))
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro A ha
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp (keys A).attach.nodup_toList)
      intro k l ne
      apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨z,hz,ez⟩ := Box.mem_image.mp hx
      obtain ⟨w,hw,ew⟩ := Box.mem_image.mp hy
      have eq := inj A ha (Box.mem_validTuples.mpr ((valid A k z).mp hz))
        (Box.mem_validTuples.mpr ((valid A l w).mp hw)) (ez.trans ew.symm)
      apply ne
      apply Subtype.ext
      rw [← rem_lift A k z, ← rem_lift A l w, eq]
    · apply List.Pairwise.imp _ (List.pairwise_map.mp h.pairwise)
      intro A C hd B hb D hd'
      exact Disjoint.mono (subset A B hb) (subset C D hd') hd
  · rw [h.cover]
    ext x
    simp only [Set.mem_iUnion, boxes, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_,⟨A,ha,rfl⟩,hx⟩
      obtain ⟨B,hb,hx⟩ := cover_one A hx
      exact ⟨B,⟨A,ha,hb⟩,hx⟩
    · rintro ⟨B,⟨A,ha,hb⟩,hx⟩
      exact ⟨_,⟨A,ha,rfl⟩,subset A B hb hx⟩

theorem count {K : ℕ} (hk : ∀ A ∈ ps, A.den ^ A.dim ≤ K) :
    (boxes ps).length ≤ ps.length * K := by
  induction ps with
  | nil => simp [boxes]
  | cons A ps ih =>
    have h : (parts A).length ≤ K := by
      simp only [parts, List.length_map, Finset.length_toList, Finset.card_attach]
      exact (Finset.card_filter_le _ _).trans (card_residues_le.trans (hk A (by simp)))
    rw [boxes, List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun B hb => hk B (by simp [hb])) h

theorem bounds (h : Represents (ps.map AffineBox.toBox) S) (hs : S.Nonempty)
    {C : ℝ} (hc : SizeBound (ps.map AffineBox.toBox) C S) :
    (S.ncard : ℝ) ≤ 2 ^ wordLen (boxes ps) ∧
    (2 : ℝ) ^ wordLen (boxes ps) ≤
      2 ^ (maxDim (boxes ps) + 1) * (boxes ps).length * C * S.ncard := by
  apply pad_of_nonempty (represents h) hs
  intro B hb
  obtain ⟨A,ha,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
  exact le_trans (Nat.cast_le.mpr (small A k)) (hc _ (List.mem_map_of_mem ha))

def row (i : Fin m) (j : Fin P.dim) : ℤ := -(P.linear i j * P.den)

theorem rows (z : Fin P.dim → ℕ) :
    (rect P r).IsValid z ↔
      (∀ j, (z j : ℤ) ≤ (side P r j : ℤ) - 1) ∧
      ∀ i, (∑ j, row P i j * z j) ≤ P.numer r.val i := by
  rw [valid]
  unfold Box.IsValid
  refine and_congr ?_ ?_
  · exact (Box.mem_tuples (B := P.toBox) (y := lift P r z)).trans
      (forall_congr' fun j => (range_iff P r j (z j)).symm.trans (by omega))
  · change P.test (lift P r z) = true ↔ _
    rw [test_iff, rem_lift, and_iff_right (Finset.mem_filter.mp r.property).1]
    apply forall_congr'
    intro i
    simp only [AffineBox.numer, Pi.add_apply, Matrix.mulVec, dotProduct, lift,
      Nat.cast_add, Nat.cast_mul, mul_add, Finset.sum_add_distrib, row, neg_mul,
      Finset.sum_neg_distrib, mul_assoc]
    omega

theorem dimension : maxDim (boxes ps) ≤ maxDim (ps.map AffineBox.toBox) := by
  suffices ∀ bs : List (Box (Fin m → ℕ)), (∀ B ∈ bs, B.dim ≤ maxDim (ps.map AffineBox.toBox)) →
      maxDim bs ≤ maxDim (ps.map AffineBox.toBox) by
    apply this
    intro B hb
    obtain ⟨A,ha,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
    exact dim_le_maxDim (B := A.toBox) (List.mem_map_of_mem ha)
  intro bs
  induction bs with
  | nil => exact fun _ => Nat.zero_le _
  | cons B bs ih =>
    intro h
    exact max_le (h B (by simp)) (ih fun A ha => h A (by simp [ha]))

theorem rate (h : Represents (ps.map AffineBox.toBox) S) (hs : S.Nonempty)
    {C : ℝ} (hc : SizeBound (ps.map AffineBox.toBox) C S) {c : ℕ}
    (he : (2 : ℝ) ^ (maxDim (boxes ps) + 1) * (boxes ps).length * C ≤ 2^c) :
    wordLen (boxes ps) ≤ c + Nat.clog 2 S.ncard ∧
    (2 : ℝ)⁻¹ ^ c ≤ (S.ncard : ℝ) / 2^wordLen (boxes ps) := by
  have hu := (bounds h hs hc).2.trans (mul_le_mul_of_nonneg_right he (by positivity))
  constructor
  · have hn : 2 ^ wordLen (boxes ps) ≤ 2 ^ c * S.ncard := by exact_mod_cast hu
    apply (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
    rw [pow_add, ← fieldLen_eq_clog]
    exact hn.trans (Nat.mul_le_mul_left _ (le_two_pow_fieldLen _))
  · rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity), mul_comm, ← mul_div_assoc,
      le_div_iff₀ (by positivity), one_mul]
    exact hu

/-- The extra term depends only on the fixed matrix and a bounded residue. -/
theorem threshold (i : Fin m) :
    intLen (P.numer r.val i) ≤
      max (intLen (P.offset i)) (intLen ((P.linear *ᵥ fun j => (r.val j : ℤ)) i)) + 1 := by
  let a := P.offset i
  let b := (P.linear *ᵥ fun j => (r.val j : ℤ)) i
  let k := max a.natAbs.size b.natAbs.size
  have ha := (Nat.lt_size_self a.natAbs).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show a.natAbs.size ≤ k from le_max_left _ _))
  have hb := (Nat.lt_size_self b.natAbs).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show b.natAbs.size ≤ k from le_max_right _ _))
  have h : (a+b).natAbs.size ≤ k+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have := Int.natAbs_add_le a b
    omega
  change 1 + (a+b).natAbs.size ≤ max (1+a.natAbs.size) (1+b.natAbs.size) + 1
  unfold k at h
  omega

end LinearFiber.Normalize
