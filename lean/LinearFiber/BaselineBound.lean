module

public import LinearFiber.AlignedWidths
public import LinearFiber.EarlyRestart

/-!
# A uniform bound on the padding of the normalized branches

For a fixed matrix `A` and a right-hand side `b` with bounded relaxation, the normalized branches
`EarlyControl.Directory.branches A b` of the prepared boxes `FairIntegration.stdFairBoxes A b`
have payload lengths that differ by at most a constant `padBound A` depending only on `A`.

* `boxLen_leafBox`, `boxLen_le`: the field length of a retained box is the sum of the aligned
  field lengths of its leaf, so two retained boxes differ by at most
  `kernelDim A * AlignedWidths.alignedConst A`.
* `bits_le_fieldLen`, `fieldLen_le_bits`: for a denominator `0 < D ≤ U`,
  `bits D w 0 ≤ fieldLen w ≤ bits D w 0 + fieldLen U`.
* `baseline_le`: the baselines of two prepared boxes differ by at most `baseGap A`.
* `fits`: every branch needs at most `padBound A` padding marks, i.e.
  `EarlyControl.Directory.Fits A b (padBound A)`.
* `fits_of_fiber`, `exists_fits`, `fits_of_trivial`: the bound holds on every finite nonempty
  fiber, and on every right-hand side when the cone of `A` is trivial.
* `forPadding_guarantees`: the program `EarlyRestart.forPadding A (padBound A)`, fixed before
  the right-hand side, has the guarantees of `EarlyRestart.Guarantees` on every finite nonempty
  fiber.

The constants are defined from `AlignedWidths.alignedConst` and `Partition.uniformDen`, which are
existential constants fixed by the matrix; no computable value is given.
-/

@[expose] public section

namespace LinearFiber.BaselineBound

open LinearFiber.Padding LinearFiber.Fair LinearFiber.Fair.Tape LinearFiber.FairIntegration
open LinearFiber.EarlyControl LinearFiber.EarlyControl.Directory

/-! ## 1. Retained boxes: field lengths differ by a constant -/

section Leaves

variable {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ)

theorem fieldLen_alignedWidth (n : Branches.Node m) (r : ℕ) :
    fieldLen (AlignedWidths.alignedWidth E h n r) =
      if _hr : r < (Partition.leafBox E h n).dim then
        SlotWidths.compLen (Partition.leafBox E h n) ((Partition.leafBox E h n).dim - 1 - r)
      else 0 := by
  unfold AlignedWidths.alignedWidth
  rw [SlotWidths.CrossExample.leafBox_dim]
  split_ifs with hr
  · rw [SlotWidths.CrossExample.compLen_leafBox]
    split_ifs with h2
    · rfl
    · exact absurd (by unfold AlignedWidths.nodeSel at hr; omega) h2
  · rfl

/-- The field length of a leaf box is the sum of its aligned field lengths. -/
theorem boxLen_leafBox (n : Branches.Node m) :
    boxLen (Partition.leafBox E h n) =
      ∑ r : Fin (Branches.kernelDim E), fieldLen (AlignedWidths.alignedWidth E h n r) := by
  have hD := Partition.leafBox_dim_le E h n
  let f : Fin (Partition.leafBox E h n).dim → ℕ := fun j =>
    SlotWidths.compLen (Partition.leafBox E h n) ((Partition.leafBox E h n).dim - 1 - j.val)
  symm
  calc ∑ r : Fin (Branches.kernelDim E), fieldLen (AlignedWidths.alignedWidth E h n r)
      = ∑ r : Fin (Branches.kernelDim E),
          (if hr : r.val < (Partition.leafBox E h n).dim then f ⟨r.val, hr⟩ else 0) :=
        Finset.sum_congr rfl fun r _ => fieldLen_alignedWidth E h n r.val
    _ = ∑ j, f j := SlotWidths.sum_fin_dite_lt hD f
    _ = ∑ j : Fin (Partition.leafBox E h n).dim,
          SlotWidths.compLen (Partition.leafBox E h n) j := by
        refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
        simp only [f, Fin.revPerm_apply, Fin.val_rev]
        congr 1
        omega
    _ = _ := SlotWidths.sum_compLen le_rfl

theorem boxLen_leafBox_le (hb : Bornology.IsBounded (relax E h)) {n₁ n₂ : Branches.Node m}
    (h₁ : n₁ ∈ Branches.branchLeaves E h (Partition.uniformThreshold E))
    (h₂ : n₂ ∈ Branches.branchLeaves E h (Partition.uniformThreshold E)) :
    boxLen (Partition.leafBox E h n₁) ≤
      boxLen (Partition.leafBox E h n₂) +
        Branches.kernelDim E * AlignedWidths.alignedConst E := by
  rw [boxLen_leafBox, boxLen_leafBox]
  calc ∑ r : Fin (Branches.kernelDim E), fieldLen (AlignedWidths.alignedWidth E h n₁ r)
      ≤ ∑ r : Fin (Branches.kernelDim E),
          (fieldLen (AlignedWidths.alignedWidth E h n₂ r) + AlignedWidths.alignedConst E) :=
        Finset.sum_le_sum fun r _ =>
          AlignedWidths.fieldLen_le_add (AlignedWidths.one_le_alignedWidth E h n₂ r)
            (AlignedWidths.alignedWidth_le hb h₁ h₂ r.isLt)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]

/-- **Retained boxes.** On a bounded relaxation two retained boxes have field lengths differing
by at most `kernelDim E * alignedConst E`. -/
theorem boxLen_le (hb : Bornology.IsBounded (relax E h)) {B₁ B₂ : Box (Fin m → ℕ)}
    (h₁ : B₁ ∈ Partition.partitionBoxes E h) (h₂ : B₂ ∈ Partition.partitionBoxes E h) :
    boxLen B₁ ≤ boxLen B₂ + Branches.kernelDim E * AlignedWidths.alignedConst E := by
  rw [Partition.partitionBoxes_eq_map_leafBox] at h₁ h₂
  obtain ⟨n₁, hn₁, rfl⟩ := List.mem_map.1 h₁
  obtain ⟨n₂, hn₂, rfl⟩ := List.mem_map.1 h₂
  exact boxLen_leafBox_le E h hb (List.mem_filter.1 hn₁).1 (List.mem_filter.1 hn₂).1

end Leaves

/-! ## 2. Baseline bits against field lengths -/

theorem bits_le_fieldLen (D w : ℕ) : bits D w 0 ≤ fieldLen w := by
  unfold bits fieldLen
  exact Nat.size_le_size (by simpa using Nat.div_le_self (w - 1) D)

theorem fieldLen_le_bits {D U : ℕ} (hD : 0 < D) (hU : D ≤ U) (w : ℕ) :
    fieldLen w ≤ bits D w 0 + fieldLen U := by
  rw [fieldLen_le_iff, pow_add]
  have g := (bits_le hD w 0 (bits D w 0)).mp le_rfl
  have u := le_two_pow_fieldLen U
  calc w ≤ D * 2 ^ bits D w 0 := by omega
    _ ≤ 2 ^ fieldLen U * 2 ^ bits D w 0 := Nat.mul_le_mul_right _ (hU.trans u)
    _ = _ := Nat.mul_comm _ _

/-- Boundary checks: `D = 1`, `w = D`, `2D`, `2D + 1` and `w = 1`. -/
example : bits 1 1 0 = 0 ∧ fieldLen 1 = 0 ∧ bits 3 3 0 = 0 ∧ fieldLen 3 = 2 ∧
    bits 3 6 0 = 1 ∧ fieldLen 6 = 3 ∧ bits 3 7 0 = 2 ∧ fieldLen 7 = 3 ∧
    bits 1 5 0 = fieldLen 5 := by decide

section Boxes

variable {m : ℕ}

theorem baseline_le_boxLen (X : FairBox m) : baseline X ≤ boxLen X.affine.toBox :=
  Finset.sum_le_sum fun _ _ => bits_le_fieldLen _ _

theorem boxLen_le_baseline {U : ℕ} (X : FairBox m) (hU : X.F.den ≤ U) :
    boxLen X.affine.toBox ≤ baseline X + X.d * fieldLen U := by
  calc boxLen X.affine.toBox
      ≤ ∑ j : Fin X.d, (bits X.F.den (X.B.width j) 0 + fieldLen U) :=
        Finset.sum_le_sum fun j _ => fieldLen_le_bits X.F.den_pos hU _
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
        rfl

end Boxes

/-! ## 3. The uniform constants and the bound -/

section Bound

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)

/-- Rounding loss of one field: `fieldLen` of the uniform denominator bound. -/
noncomputable def roundConst : ℕ := fieldLen (Partition.uniformDen A)

/-- `H₀ = d (C + R)`: bound on the difference of two baselines. -/
noncomputable def baseGap : ℕ :=
  Branches.kernelDim A * (AlignedWidths.alignedConst A + roundConst A)

/-- `H = d (C + R + 1)`: bound on the number of padding marks of every branch. -/
noncomputable def padBound : ℕ :=
  Branches.kernelDim A * (AlignedWidths.alignedConst A + roundConst A + 1)

/-- Zero kernel dimension: every sum is empty and no padding is needed. -/
theorem padBound_of_kernelDim (hd : Branches.kernelDim A = 0) : padBound A = 0 := by
  rw [padBound, hd, Nat.zero_mul]

theorem baseGap_le_padBound : baseGap A ≤ padBound A :=
  Nat.mul_le_mul_left _ (Nat.le_succ _)

variable {A b}

theorem toBox_mem {X : FairBox m} (hX : X ∈ stdFairBoxes A b) :
    X.affine.toBox ∈ Partition.partitionBoxes A b := by
  rw [← stdFairBoxes_map_toBox]
  exact List.mem_map_of_mem (List.mem_map_of_mem hX)

theorem den_le {X : FairBox m} (hX : X ∈ stdFairBoxes A b) :
    X.F.den ≤ Partition.uniformDen A := by
  have hmem : X.affine ∈ Partition.partitionAffineBoxes A b := by
    rw [← stdFairBoxes_map_affine]
    exact List.mem_map_of_mem hX
  obtain ⟨n, hn⟩ := mem_partitionAffineBoxes A hmem
  change X.affine.den ≤ _
  rw [hn]
  exact leafAffineBox_den_le A b n

variable (A b) in
/-- Finite nonempty fibers have bounded relaxations. -/
theorem isBounded_of_fiber (hfin : (fiber A b).Finite) (hne : (fiber A b).Nonempty) :
    Bornology.IsBounded (relax A b) := by
  apply Cone.isBounded_relax
  cases hc : Cone.fiberTrivial A with
  | true => rfl
  | false => exact absurd ((Cone.fiber_infinite_iff hne).mpr hc) hfin.not_infinite

/-- **Baselines.** Two prepared boxes have baselines differing by at most `baseGap A`. -/
theorem baseline_le (hb : Bornology.IsBounded (relax A b)) {X Y : FairBox m}
    (hX : X ∈ stdFairBoxes A b) (hY : Y ∈ stdFairBoxes A b) :
    baseline Y ≤ baseline X + baseGap A := by
  have h1 := baseline_le_boxLen Y
  have h2 := boxLen_le A b hb (toBox_mem hY) (toBox_mem hX)
  have h3 := boxLen_le_baseline X (den_le hX)
  have h4 : X.d * fieldLen (Partition.uniformDen A) ≤
      Branches.kernelDim A * fieldLen (Partition.uniformDen A) :=
    Nat.mul_le_mul_right _ (stdFairBoxes_dim_le A hX)
  unfold baseGap roundConst
  rw [Nat.mul_add]
  omega

theorem foldr_max_le {B : ℕ} : ∀ xs : List ℕ, (∀ x ∈ xs, x ≤ B) → xs.foldr max 0 ≤ B
  | [], _ => Nat.zero_le _
  | x :: xs, g => max_le (g x List.mem_cons_self)
      (foldr_max_le xs fun a ha => g a (List.mem_cons_of_mem _ ha))

/-- **Uniform padding bound.** On a bounded relaxation every branch needs at most `padBound A`
padding marks. -/
theorem fits (hb : Bornology.IsBounded (relax A b)) : Fits A b (padBound A) := by
  intro p hp
  rw [pad_formula _ hp]
  apply foldr_max_le
  intro a ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
  have g := baseline_le hb (mem_pairsOf hp) (mem_pairsOf hq)
  have d := (deficit_spec p).2.trans (stdFairBoxes_dim_le A (mem_pairsOf hp))
  have e : padBound A = baseGap A + Branches.kernelDim A := by
    unfold padBound baseGap
    rw [Nat.mul_add, Nat.mul_one]
  rw [e]
  omega

/-- The baseline form used by `Directory.spread_of_baselines`, with headroom `baseGap A`. -/
theorem spread (hb : Bornology.IsBounded (relax A b)) :
    let _ : Headroom A := ⟨baseGap A⟩
    Spread A b := by
  intro inst
  apply spread_of_baselines
  intro p hp q hq
  have := baseline_le hb (mem_pairsOf hp) (mem_pairsOf hq)
  change baseline q.1 ≤ baseline p.1 + limit A + baseGap A
  omega

variable (A b) in
theorem fits_of_fiber (hfin : (fiber A b).Finite) (hne : (fiber A b).Nonempty) :
    Fits A b (padBound A) :=
  fits (isBounded_of_fiber A b hfin hne)

variable (A) in
/-- The bound is chosen before the right-hand side. -/
theorem exists_fits :
    ∃ H, ∀ b, (fiber A b).Finite → (fiber A b).Nonempty → Fits A b H :=
  ⟨padBound A, fun b => fits_of_fiber A b⟩

variable (A) in
/-- With a trivial cone the bound holds on every right-hand side, empty fibers included. -/
theorem fits_of_trivial (hc : Cone.fiberTrivial A = true) (b : Fin k → ℤ) :
    Fits A b (padBound A) :=
  fits (Cone.isBounded_relax hc)

variable (A) in
/-- **The fixed program.** `forPadding A (padBound A)` depends only on `A` and has the
guarantees of `EarlyRestart.Guarantees` on every finite nonempty fiber. -/
theorem forPadding_guarantees :
    ∃ (K : ℕ) (D : ℝ), ∀ b, (fiber A b).Finite → (fiber A b).Nonempty →
      EarlyRestart.Guarantees A b (EarlyRestart.forPadding A (padBound A)) K D := by
  obtain ⟨K, D, h⟩ := EarlyRestart.forPadding_spec A (padBound A)
  exact ⟨K, D, fun b hf hn => h b (fits_of_fiber A b hf hn) hf hn⟩

end Bound

end LinearFiber.BaselineBound
