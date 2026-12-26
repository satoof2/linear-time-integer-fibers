module

public import LinearFiber.SlotWidths

/-!
# The componentwise maxima in selection order overestimate by an unbounded amount

`SlotWidths.slotField E h idx t` is the field length of the `t`-th selected coordinate of slot
`idx`, the components being listed in selection order (increasing maxima) and padded by `0`.
Put `Δ(h) = Σ_t max_idx slotField E h idx t - (longest (cleanSlots E h)).length`, the excess of the
sum of the componentwise maxima over the largest sum. `SlotWidths.CrossExample` has `Δ = 1`. Here
a fixed matrix gives `Δ` without a uniform bound.

In the variable order `(x, u, y, z, w, v)` the system is `x + u = 1`, `x + y + z = K`, `w + v = N`
with `K = Partition.uniformThreshold gapMat` (fixed with the matrix) and `N > K`.

* The root has maxima `(1, 1, K, K, N, N)`, selects `x, y, w` and splits on `x ∈ {0, 1}`.
* The child `x = 0` is a leaf selecting `y, w` with maxima `K, N`.
* The child `x = 1` has maxima `(1, 0, K - 1, K - 1, N, N)` and splits on `y ∈ {0, …, K - 1}`.
* Every grandchild is a leaf with one-dimensional kernel; it selects `w` or `v`, both of maximum
  `N`. The grandchildren are handled together, without expanding the `K` branches.

All leaves contain integer points and are retained. With `ℓ w = fieldLen (w + 1)` the slots have
component lengths `(ℓ K, ℓ N, 0)`, `(ℓ N, 0, 0)` or `0`. The largest sum is `ℓ K + ℓ N`
(`gap_eq`), the componentwise maxima add up to `2 * ℓ N`, so `Δ = ℓ N - ℓ K`. Choosing `N` a large
power of two gives `gap_unbounded` and `not_exists_gap_bound`.

This only refutes a uniform bound on `Δ` for the present alignment in selection order. It says
nothing about other alignments, about the largest sum itself or about the main theorem.
-/

@[expose] public section

namespace LinearFiber.UnalignedGap

open LinearFiber.TrialCost LinearFiber.TrialCost.Family LinearFiber.TrialRewind
open LinearFiber.SlotWidths
open Branches Vertices _root_.LinearFiber.Order Matrix

/-! ## The matrix and its nodes -/

/-- `x + u = h₀`, `x + y + z = h₁`, `w + v = h₂` in the variable order `(x, u, y, z, w, v)`. -/
def gapMat : Matrix (Fin 3) (Fin 6) ℤ :=
  !![1, 1, 0, 0, 0, 0; 1, 0, 1, 1, 0, 0; 0, 0, 0, 0, 1, 1]

/-- The right-hand side `(1, K, N)`. -/
def gapRhs (K N : ℕ) : Fin 3 → ℤ := ![1, K, N]

/-- The child fixing `x = t`. -/
def xNode (t : ℕ) : Node 6 := (Node.root 6).fix 0 t

/-- The grandchild fixing `x = 1` and `y = t`. -/
def yNode (t : ℕ) : Node 6 := (xNode 1).fix 2 t

theorem mem_poly_gap {x : Fin 6 → ℚ} {K N : ℕ} : x ∈ poly ℚ gapMat (gapRhs K N) ↔
    (x 0 + x 1 = 1 ∧ x 0 + x 2 + x 3 = K ∧ x 4 + x 5 = N) ∧ ∀ j, 0 ≤ x j := by
  rw [mem_poly]
  refine and_congr_left fun _ => ?_
  simp only [funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp [cmat, cvec, mulVec, dotProduct, Fin.sum_univ_six, gapMat, gapRhs]

theorem mem_poly_root {x : Fin 6 → ℚ} {K N : ℕ} :
    x ∈ poly ℚ ((Node.root 6).mat gapMat) ((Node.root 6).rhs (gapRhs K N)) ↔
      x ∈ poly ℚ gapMat (gapRhs K N) := by
  simp [Node.mat, Node.rhs, Node.root, mem_poly_augMat]

theorem mem_poly_xNode {x : Fin 6 → ℚ} {K N t : ℕ} :
    x ∈ poly ℚ ((xNode t).mat gapMat) ((xNode t).rhs (gapRhs K N)) ↔
      x ∈ poly ℚ gapMat (gapRhs K N) ∧ x 0 = t := by
  simp [xNode, Node.fix, Node.mat, Node.rhs, Node.root, mem_poly_augMat]

theorem mem_poly_yNode {x : Fin 6 → ℚ} {K N t : ℕ} :
    x ∈ poly ℚ ((yNode t).mat gapMat) ((yNode t).rhs (gapRhs K N)) ↔
      x ∈ poly ℚ gapMat (gapRhs K N) ∧ x 0 = 1 ∧ x 2 = t := by
  simp [yNode, xNode, Node.fix, Node.mat, Node.rhs, Node.root, mem_poly_augMat,
    Function.update_apply]
  exact fun _ => and_comm


/-! ## Maxima -/

/-- Root maxima `(1, 1, K, K, N, N)`. -/
theorem maxCoord_root {K N : ℕ} (hK : 1 ≤ K) :
    maxCoord ℚ ((Node.root 6).mat gapMat) ((Node.root 6).rhs (gapRhs K N)) =
      ![1, 1, (K : ℚ), K, N, N] := by
  have hK' : (1 : ℚ) ≤ K := by exact_mod_cast hK
  have hU : ∀ y ∈ poly ℚ ((Node.root 6).mat gapMat) ((Node.root 6).rhs (gapRhs K N)), ∀ j,
      y j ≤ (![1, 1, (K : ℚ), K, N, N] : Fin 6 → ℚ) j := by
    intro y hy j
    obtain ⟨⟨e0, e1, e2⟩, hn⟩ := mem_poly_gap.1 (mem_poly_root.1 hy)
    have := hn 0; have := hn 1; have := hn 2; have := hn 3; have := hn 4; have := hn 5
    fin_cases j <;> simp <;> linarith
  have mem : ∀ x : Fin 6 → ℚ, x 0 + x 1 = 1 → x 0 + x 2 + x 3 = K → x 4 + x 5 = N →
      (∀ j, 0 ≤ x j) →
        x ∈ poly ℚ ((Node.root 6).mat gapMat) ((Node.root 6).rhs (gapRhs K N)) :=
    fun x a b c d => mem_poly_root.2 (mem_poly_gap.2 ⟨⟨a, b, c⟩, d⟩)
  have Pa := mem ![1, 0, K - 1, 0, N, 0] (by simp) (by simp) (by simp)
    (by intro j; fin_cases j <;> simp; linarith)
  have Pb := mem ![0, 1, K, 0, 0, N] (by simp) (by simp) (by simp)
    (by intro j; fin_cases j <;> simp)
  have Pc := mem ![0, 1, 0, K, 0, N] (by simp) (by simp) (by simp)
    (by intro j; fin_cases j <;> simp)
  funext i
  fin_cases i
  · exact CrossExample.maxCoord_eq_of _ hU Pa (by simp)
  · exact CrossExample.maxCoord_eq_of _ hU Pb (by simp)
  · exact CrossExample.maxCoord_eq_of _ hU Pb (by simp)
  · exact CrossExample.maxCoord_eq_of _ hU Pc (by simp)
  · exact CrossExample.maxCoord_eq_of _ hU Pa (by simp)
  · exact CrossExample.maxCoord_eq_of _ hU Pb (by simp)

/-- Maxima of the child `x = 0`: `(0, 1, K, K, N, N)`. -/
theorem maxCoord_xNode0 {K N : ℕ} :
    maxCoord ℚ ((xNode 0).mat gapMat) ((xNode 0).rhs (gapRhs K N)) =
      ![0, 1, (K : ℚ), K, N, N] := by
  have hU : ∀ y ∈ poly ℚ ((xNode 0).mat gapMat) ((xNode 0).rhs (gapRhs K N)), ∀ j,
      y j ≤ (![0, 1, (K : ℚ), K, N, N] : Fin 6 → ℚ) j := by
    intro y hy j
    obtain ⟨hy, h0⟩ := mem_poly_xNode.1 hy
    obtain ⟨⟨e0, e1, e2⟩, hn⟩ := mem_poly_gap.1 hy
    have := hn 0; have := hn 1; have := hn 2; have := hn 3; have := hn 4; have := hn 5
    simp only [Nat.cast_zero] at h0
    fin_cases j <;> simp <;> linarith
  have mem : ∀ x : Fin 6 → ℚ, x 0 + x 1 = 1 → x 0 + x 2 + x 3 = K → x 4 + x 5 = N →
      (∀ j, 0 ≤ x j) → x 0 = 0 →
        x ∈ poly ℚ ((xNode 0).mat gapMat) ((xNode 0).rhs (gapRhs K N)) :=
    fun x a b c d e => mem_poly_xNode.2 ⟨mem_poly_gap.2 ⟨⟨a, b, c⟩, d⟩, by simpa using e⟩
  have Pa := mem ![0, 1, K, 0, N, 0] (by simp) (by simp) (by simp)
    (by intro j; fin_cases j <;> simp) (by simp)
  have Pb := mem ![0, 1, 0, K, 0, N] (by simp) (by simp) (by simp)
    (by intro j; fin_cases j <;> simp) (by simp)
  funext i
  fin_cases i
  · exact CrossExample.maxCoord_eq_of _ hU Pa (by simp)
  · exact CrossExample.maxCoord_eq_of _ hU Pa (by simp)
  · exact CrossExample.maxCoord_eq_of _ hU Pa (by simp)
  · exact CrossExample.maxCoord_eq_of _ hU Pb (by simp)
  · exact CrossExample.maxCoord_eq_of _ hU Pa (by simp)
  · exact CrossExample.maxCoord_eq_of _ hU Pb (by simp)

/-- Maxima of the child `x = 1`: `(1, 0, K - 1, K - 1, N, N)`. -/
theorem maxCoord_xNode1 {K N : ℕ} (hK : 1 ≤ K) :
    maxCoord ℚ ((xNode 1).mat gapMat) ((xNode 1).rhs (gapRhs K N)) =
      ![1, 0, (K : ℚ) - 1, K - 1, N, N] := by
  have hK' : (1 : ℚ) ≤ K := by exact_mod_cast hK
  have hU : ∀ y ∈ poly ℚ ((xNode 1).mat gapMat) ((xNode 1).rhs (gapRhs K N)), ∀ j,
      y j ≤ (![1, 0, (K : ℚ) - 1, K - 1, N, N] : Fin 6 → ℚ) j := by
    intro y hy j
    obtain ⟨hy, h0⟩ := mem_poly_xNode.1 hy
    obtain ⟨⟨e0, e1, e2⟩, hn⟩ := mem_poly_gap.1 hy
    have := hn 0; have := hn 1; have := hn 2; have := hn 3; have := hn 4; have := hn 5
    simp only [Nat.cast_one] at h0
    fin_cases j <;> simp <;> linarith
  have mem : ∀ x : Fin 6 → ℚ, x 0 + x 1 = 1 → x 0 + x 2 + x 3 = K → x 4 + x 5 = N →
      (∀ j, 0 ≤ x j) → x 0 = 1 →
        x ∈ poly ℚ ((xNode 1).mat gapMat) ((xNode 1).rhs (gapRhs K N)) :=
    fun x a b c d e => mem_poly_xNode.2 ⟨mem_poly_gap.2 ⟨⟨a, b, c⟩, d⟩, by simpa using e⟩
  have Pa := mem ![1, 0, K - 1, 0, N, 0] (by simp) (by simp) (by simp)
    (by intro j; fin_cases j <;> simp; linarith) (by simp)
  have Pb := mem ![1, 0, 0, K - 1, 0, N] (by simp) (by simp) (by simp)
    (by intro j; fin_cases j <;> simp; linarith) (by simp)
  funext i
  fin_cases i
  · exact CrossExample.maxCoord_eq_of _ hU Pa (by simp)
  · exact CrossExample.maxCoord_eq_of _ hU Pa (by simp)
  · exact CrossExample.maxCoord_eq_of _ hU Pa (by simp)
  · exact CrossExample.maxCoord_eq_of _ hU Pb (by simp)
  · exact CrossExample.maxCoord_eq_of _ hU Pa (by simp)
  · exact CrossExample.maxCoord_eq_of _ hU Pb (by simp)

/-- In every grandchild `x = 1`, `y = t` with `t < K`, the coordinates `w` and `v` have maximum
`N`. -/
theorem maxCoord_yNode {K N t : ℕ} (ht : t < K) :
    maxCoord ℚ ((yNode t).mat gapMat) ((yNode t).rhs (gapRhs K N)) 4 = N ∧
      maxCoord ℚ ((yNode t).mat gapMat) ((yNode t).rhs (gapRhs K N)) 5 = N := by
  have ht' : (t : ℚ) + 1 ≤ K := by exact_mod_cast ht
  have hU : ∀ y ∈ poly ℚ ((yNode t).mat gapMat) ((yNode t).rhs (gapRhs K N)), ∀ j,
      y j ≤ (![1, 1, (K : ℚ), K, N, N] : Fin 6 → ℚ) j := by
    intro y hy j
    obtain ⟨⟨e0, e1, e2⟩, hn⟩ := mem_poly_gap.1 (mem_poly_yNode.1 hy).1
    have := hn 0; have := hn 1; have := hn 2; have := hn 3; have := hn 4; have := hn 5
    fin_cases j <;> simp <;> linarith
  have mem : ∀ x : Fin 6 → ℚ, x 0 + x 1 = 1 → x 0 + x 2 + x 3 = K → x 4 + x 5 = N →
      (∀ j, 0 ≤ x j) → x 0 = 1 → x 2 = t →
        x ∈ poly ℚ ((yNode t).mat gapMat) ((yNode t).rhs (gapRhs K N)) :=
    fun x a b c d e f => mem_poly_yNode.2 ⟨mem_poly_gap.2 ⟨⟨a, b, c⟩, d⟩, e, f⟩
  have Pa := mem ![1, 0, t, K - 1 - t, N, 0] (by simp) (by simp) (by simp)
    (by intro j; fin_cases j <;> simp; linarith) (by simp) (by simp)
  have Pb := mem ![1, 0, t, K - 1 - t, 0, N] (by simp) (by simp) (by simp)
    (by intro j; fin_cases j <;> simp; linarith) (by simp) (by simp)
  exact ⟨CrossExample.maxCoord_eq_of _ hU Pa (by simp),
    CrossExample.maxCoord_eq_of _ hU Pb (by simp)⟩

/-! ## Kernels and selections -/

theorem mem_kernel_root {w : Fin 6 → ℚ} :
    w ∈ kernel (((Node.root 6).mat gapMat).map (Int.cast : ℤ → ℚ)) ↔
      w 0 + w 1 = 0 ∧ w 0 + w 2 + w 3 = 0 ∧ w 4 + w 5 = 0 := by
  rw [Node.mat, mem_kernel_augMat, mem_kernel]
  simp only [Node.root, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
  simp only [funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp [mulVec, dotProduct, Fin.sum_univ_six, gapMat]

theorem mem_kernel_xNode {t : ℕ} {w : Fin 6 → ℚ} :
    w ∈ kernel (((xNode t).mat gapMat).map (Int.cast : ℤ → ℚ)) ↔
      (w 0 + w 1 = 0 ∧ w 0 + w 2 + w 3 = 0 ∧ w 4 + w 5 = 0) ∧ w 0 = 0 := by
  rw [Node.mat, mem_kernel_augMat, mem_kernel]
  simp only [xNode, Node.fix, Node.root, insert_empty_eq, Finset.mem_singleton, forall_eq]
  simp only [funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp [mulVec, dotProduct, Fin.sum_univ_six, gapMat]

theorem mem_kernel_yNode {t : ℕ} {w : Fin 6 → ℚ} :
    w ∈ kernel (((yNode t).mat gapMat).map (Int.cast : ℤ → ℚ)) ↔
      (w 0 + w 1 = 0 ∧ w 0 + w 2 + w 3 = 0 ∧ w 4 + w 5 = 0) ∧ w 2 = 0 ∧ w 0 = 0 := by
  rw [Node.mat, mem_kernel_augMat, mem_kernel]
  simp only [yNode, xNode, Node.fix, Node.root, insert_empty_eq, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  simp only [funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp [mulVec, dotProduct, Fin.sum_univ_six, gapMat]

/-- At the root the scan keeps `x`, `y`, `w`. -/
theorem select_root :
    select (((Node.root 6).mat gapMat).map (Int.cast : ℤ → ℚ)) [0, 1, 2, 3, 4, 5] =
      [0, 2, 4] := by
  set G := ((Node.root 6).mat gapMat).map (Int.cast : ℤ → ℚ)
  have va : (![1, -1, 0, -1, 0, 0] : Fin 6 → ℚ) ∈ kernel G := mem_kernel_root.2 (by norm_num)
  have vb : (![0, 0, 1, -1, 0, 0] : Fin 6 → ℚ) ∈ kernel G := mem_kernel_root.2 (by norm_num)
  have vc : (![0, 0, 0, 0, 1, -1] : Fin 6 → ℚ) ∈ kernel G := mem_kernel_root.2 (by norm_num)
  have e0 : step G [] 0 = [0] := CrossExample.step_append (G := G) ⟨_, va⟩ (by simp) (by simp)
  have e1 : step G [0] 1 = [0] :=
    CrossExample.step_skip (G := G) ![-1, 0, 0, 0, 0, 0]
      (by intro j hj; fin_cases j <;> simp_all) fun v => by
        have := (mem_kernel_root.1 v.2); simp [Fin.sum_univ_six]; linarith
  have e2 : step G [0] 2 = [0, 2] :=
    CrossExample.step_append (G := G) ⟨_, vb⟩ (by simp) (by simp)
  have e3 : step G [0, 2] 3 = [0, 2] :=
    CrossExample.step_skip (G := G) ![-1, 0, -1, 0, 0, 0]
      (by intro j hj; fin_cases j <;> simp_all) fun v => by
        have := (mem_kernel_root.1 v.2); simp [Fin.sum_univ_six]; linarith
  have e4 : step G [0, 2] 4 = [0, 2, 4] :=
    CrossExample.step_append (G := G) ⟨_, vc⟩ (by simp) (by simp)
  have e5 : step G [0, 2, 4] 5 = [0, 2, 4] :=
    CrossExample.step_skip (G := G) ![0, 0, 0, 0, -1, 0]
      (by intro j hj; fin_cases j <;> simp_all) fun v => by
        have := (mem_kernel_root.1 v.2); simp [Fin.sum_univ_six]; linarith
  simp only [select, List.foldl_cons, List.foldl_nil, e0, e1, e2, e3, e4, e5]

/-- In both children the scan keeps `y`, `w`. -/
theorem select_xNode (t : ℕ) (l : List (Fin 6))
    (hl : l = [0, 1, 2, 3, 4, 5] ∨ l = [1, 0, 2, 3, 4, 5]) :
    select (((xNode t).mat gapMat).map (Int.cast : ℤ → ℚ)) l = [2, 4] := by
  set G := ((xNode t).mat gapMat).map (Int.cast : ℤ → ℚ)
  have vb : (![0, 0, 1, -1, 0, 0] : Fin 6 → ℚ) ∈ kernel G := mem_kernel_xNode.2 (by norm_num)
  have vc : (![0, 0, 0, 0, 1, -1] : Fin 6 → ℚ) ∈ kernel G := mem_kernel_xNode.2 (by norm_num)
  have e0 : step G [] 0 = [] :=
    CrossExample.step_skip (G := G) 0 (by intro j hj; fin_cases j <;> simp_all) fun v => by
      have := (mem_kernel_xNode.1 v.2); simp; linarith
  have e1 : step G [] 1 = [] :=
    CrossExample.step_skip (G := G) 0 (by intro j hj; fin_cases j <;> simp_all) fun v => by
      have := (mem_kernel_xNode.1 v.2); simp; linarith
  have e2 : step G [] 2 = [2] := CrossExample.step_append (G := G) ⟨_, vb⟩ (by simp) (by simp)
  have e3 : step G [2] 3 = [2] :=
    CrossExample.step_skip (G := G) ![0, 0, -1, 0, 0, 0]
      (by intro j hj; fin_cases j <;> simp_all) fun v => by
        have := (mem_kernel_xNode.1 v.2); simp [Fin.sum_univ_six]; linarith
  have e4 : step G [2] 4 = [2, 4] :=
    CrossExample.step_append (G := G) ⟨_, vc⟩ (by simp) (by simp)
  have e5 : step G [2, 4] 5 = [2, 4] :=
    CrossExample.step_skip (G := G) ![0, 0, 0, 0, -1, 0]
      (by intro j hj; fin_cases j <;> simp_all) fun v => by
        have := (mem_kernel_xNode.1 v.2); simp [Fin.sum_univ_six]; linarith
  rcases hl with rfl | rfl <;>
    simp only [select, List.foldl_cons, List.foldl_nil, e0, e1, e2, e3, e4, e5]

/-- In a grandchild the scan of the index order keeps `w` only. -/
theorem select_yNode_finRange (t : ℕ) :
    select (((yNode t).mat gapMat).map (Int.cast : ℤ → ℚ)) [0, 1, 2, 3, 4, 5] = [4] := by
  set G := ((yNode t).mat gapMat).map (Int.cast : ℤ → ℚ)
  have vc : (![0, 0, 0, 0, 1, -1] : Fin 6 → ℚ) ∈ kernel G := mem_kernel_yNode.2 (by norm_num)
  have z : ∀ i : Fin 6, i ≠ 4 → i ≠ 5 → step G [] i = [] := fun i h4 h5 =>
    CrossExample.step_skip (G := G) 0 (by intro j hj; fin_cases j <;> simp_all) fun v => by
      have := (mem_kernel_yNode.1 v.2)
      fin_cases i <;> simp_all <;> linarith
  have e4 : step G [] 4 = [4] := CrossExample.step_append (G := G) ⟨_, vc⟩ (by simp) (by simp)
  have e5 : step G [4] 5 = [4] :=
    CrossExample.step_skip (G := G) ![0, 0, 0, 0, -1, 0]
      (by intro j hj; fin_cases j <;> simp_all) fun v => by
        have := (mem_kernel_yNode.1 v.2); simp [Fin.sum_univ_six]; linarith
  simp only [select, List.foldl_cons, List.foldl_nil, z 0 (by decide) (by decide),
    z 1 (by decide) (by decide), z 2 (by decide) (by decide), z 3 (by decide) (by decide), e4, e5]

/-- A grandchild has a one-dimensional kernel. -/
theorem kernelDim_yNode (t : ℕ) : kernelDim ((yNode t).mat gapMat) = 1 := by
  have hl := length_select (K := ℚ) (G := ((yNode t).mat gapMat).map (Int.cast : ℤ → ℚ))
    (l := [0, 1, 2, 3, 4, 5]) (by decide)
  rw [select_yNode_finRange] at hl
  exact hl.symm

/-- In a grandchild only `w` and `v` have nonzero functional, so any scan selects one of them. -/
theorem mem_select_yNode {t : ℕ} {l : List (Fin 6)} {j : Fin 6}
    (hj : j ∈ select (((yNode t).mat gapMat).map (Int.cast : ℤ → ℚ)) l) : j = 4 ∨ j = 5 := by
  have hne := coordFun_ne_zero_of_mem_select hj
  by_contra hc
  push Not at hc
  apply hne
  refine LinearMap.ext fun v => ?_
  have := mem_kernel_yNode.1 v.2
  simp only [coordFun_apply, LinearMap.zero_apply]
  fin_cases j <;> simp_all <;> linarith

/-- In a grandchild the scan along any order of all coordinates selects exactly one of `w`, `v`. -/
theorem select_yNode {t : ℕ} {l : List (Fin 6)} (hl : ∀ i, i ∈ l) :
    ∃ j, select (((yNode t).mat gapMat).map (Int.cast : ℤ → ℚ)) l = [j] ∧ (j = 4 ∨ j = 5) := by
  have hlen := length_select (K := ℚ) (G := ((yNode t).mat gapMat).map (Int.cast : ℤ → ℚ)) hl
  change _ = kernelDim ((yNode t).mat gapMat) at hlen
  rw [kernelDim_yNode] at hlen
  obtain ⟨j, hj⟩ := List.length_eq_one_iff.1 hlen
  exact ⟨j, hj, mem_select_yNode (l := l) (by rw [hj]; simp)⟩


/-- `gapMat` has a three-dimensional kernel. -/
theorem kernelDim_gapMat : kernelDim gapMat = 3 := by
  rw [← kernelDim_root gapMat]
  have hl := length_select (K := ℚ) (G := ((Node.root 6).mat gapMat).map (Int.cast : ℤ → ℚ))
    (l := [0, 1, 2, 3, 4, 5]) (by decide)
  rw [select_root] at hl
  exact hl.symm

/-! ## Orders -/

theorem order_root (a b : ℚ) (h1 : 1 < a) (hab : a < b) :
    order (![1, 1, a, a, b, b] : Fin 6 → ℚ) = [0, 1, 2, 3, 4, 5] := by
  simp [order, List.finRange_succ, Prod.Lex.toLex_le_toLex, List.insertionSort_cons,
    List.insertionSort_nil, h1, hab, h1.ne, hab.ne]

theorem order_xNode0 (a b : ℚ) (h1 : 1 < a) (hab : a < b) :
    order (![0, 1, a, a, b, b] : Fin 6 → ℚ) = [0, 1, 2, 3, 4, 5] := by
  simp [order, List.finRange_succ, Prod.Lex.toLex_le_toLex, List.insertionSort_cons,
    List.insertionSort_nil, h1, hab, h1.ne, hab.ne]

theorem order_xNode1 (a b : ℚ) (h1 : 1 ≤ a) (hab : a < b) :
    order (![1, 0, a, a, b, b] : Fin 6 → ℚ) = [1, 0, 2, 3, 4, 5] := by
  have c1 : ¬ (1 : ℚ) < 0 := by norm_num
  have h0 : (0 : ℚ) < a := by linarith
  rcases h1.eq_or_lt with rfl | h1
  · simp [order, List.finRange_succ, Prod.Lex.toLex_le_toLex, List.insertionSort_cons,
      List.insertionSort_nil, hab, hab.ne, c1]
  · simp [order, List.finRange_succ, Prod.Lex.toLex_le_toLex, List.insertionSort_cons,
      List.insertionSort_nil, h1, hab, h0, h1.ne, hab.ne, h0.ne, c1]

/-! ## The tree -/

theorem feasible_root {K N : ℕ} (hK : 1 ≤ K) :
    (feasible ℚ ((Node.root 6).mat gapMat) ((Node.root 6).rhs (gapRhs K N))).Nonempty := by
  have hK' : (1 : ℚ) ≤ K := by exact_mod_cast hK
  refine feasible_nonempty_iff.2 ⟨![1, 0, K - 1, 0, N, 0], mem_poly_root.2 (mem_poly_gap.2
    ⟨⟨by simp, by simp, by simp⟩, fun j => by fin_cases j <;> simp; linarith⟩)⟩

theorem feasible_xNode {K N t : ℕ} (ht : t ≤ 1) (hK : 1 ≤ K) :
    (feasible ℚ ((xNode t).mat gapMat) ((xNode t).rhs (gapRhs K N))).Nonempty := by
  have hK' : (1 : ℚ) ≤ K := by exact_mod_cast hK
  interval_cases t
  · exact feasible_nonempty_iff.2 ⟨![0, 1, K, 0, N, 0], mem_poly_xNode.2 ⟨mem_poly_gap.2
      ⟨⟨by simp, by simp, by simp⟩, fun j => by fin_cases j <;> simp⟩, by simp⟩⟩
  · exact feasible_nonempty_iff.2 ⟨![1, 0, K - 1, 0, N, 0], mem_poly_xNode.2 ⟨mem_poly_gap.2
      ⟨⟨by simp, by simp, by simp⟩, fun j => by fin_cases j <;> simp; linarith⟩, by simp⟩⟩

theorem feasible_yNode {K N t : ℕ} (ht : t < K) :
    (feasible ℚ ((yNode t).mat gapMat) ((yNode t).rhs (gapRhs K N))).Nonempty := by
  have ht' : (t : ℚ) + 1 ≤ K := by exact_mod_cast ht
  refine feasible_nonempty_iff.2 ⟨![1, 0, t, K - 1 - t, N, 0], mem_poly_yNode.2
    ⟨mem_poly_gap.2 ⟨⟨by simp, by simp, by simp⟩, fun j => by fin_cases j <;> simp; linarith⟩,
      by simp, by simp⟩⟩

/-- **The tree.** For `1 < K < N` the root splits on `x`; the child `x = 0` is a leaf, the child
`x = 1` splits on `y` into `K` leaves. -/
theorem branchLeaves_eq {K N : ℕ} (hK : 1 < K) (hN : K < N) :
    branchLeaves gapMat (gapRhs K N) K = xNode 0 :: (List.range K).map yNode := by
  have hK' : (1 : ℚ) < K := by exact_mod_cast hK
  have hN' : (K : ℚ) < N := by exact_mod_cast hN
  have hK1 : 1 ≤ K := hK.le
  have hK2 : (2 : ℚ) ≤ K := by exact_mod_cast hK
  have hroot : buildTree gapMat (gapRhs K N) K (Node.root 6) =
      .split (Node.root 6) 0 ((List.range 2).map fun t =>
        buildTree gapMat (gapRhs K N) K (xNode t)) := by
    have hs := CrossExample.buildTree_split (K := K) (feasible_root hK1) (j := 0) (by
      rw [maxCoord_root hK1, order_root _ _ hK' hN', select_root]
      simp [hK'])
    rw [hs, maxCoord_root hK1]
    simp [xNode]
  have hx0 : buildTree gapMat (gapRhs K N) K (xNode 0) = .leaf (xNode 0) := by
    refine CrossExample.buildTree_leaf (feasible_xNode (t := 0) (by norm_num) hK1) ?_
    rw [maxCoord_xNode0, order_xNode0 _ _ hK' hN', select_xNode _ _ (Or.inl rfl)]
    simp [hN.le]
  have hfl : ⌊(K : ℚ) - 1⌋₊ + 1 = K := by
    have : (K : ℚ) - 1 = ((K - 1 : ℕ) : ℚ) := by rw [Nat.cast_sub hK1]; simp
    rw [this, Nat.floor_natCast]; omega
  have hx1 : buildTree gapMat (gapRhs K N) K (xNode 1) =
      .split (xNode 1) 2 ((List.range K).map fun t =>
        buildTree gapMat (gapRhs K N) K (yNode t)) := by
    have hs := CrossExample.buildTree_split (K := K) (feasible_xNode (t := 1) le_rfl hK1)
      (j := 2) (by
        rw [maxCoord_xNode1 hK1, order_xNode1 _ _ (by linarith) (by linarith),
          select_xNode _ _ (Or.inr rfl)]
        simp)
    rw [hs, maxCoord_xNode1 hK1]
    simp only [Matrix.cons_val, hfl]
    rfl
  have hy : ∀ t ∈ List.range K,
      buildTree gapMat (gapRhs K N) K (yNode t) = .leaf (yNode t) := by
    intro t ht
    have ht := List.mem_range.1 ht
    refine CrossExample.buildTree_leaf (feasible_yNode ht) ?_
    rw [List.find?_eq_none]
    intro j hj
    obtain ⟨h4, h5⟩ := maxCoord_yNode (N := N) ht
    rcases mem_select_yNode hj with rfl | rfl <;> simp [h4, h5, hN.le]
  unfold branchLeaves rootTree
  rw [hroot]
  simp only [BranchTree.leaves, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, hx0, hx1,
    List.map_congr_left hy, List.flatMap_map, List.append_nil, List.singleton_append]
  congr 1
  induction List.range K <;> simp_all


/-! ## Retained leaves and their boxes -/

theorem mem_fiber_gap {x : Fin 6 → ℕ} {K N : ℕ} :
    x ∈ LinearFiber.fiber gapMat (gapRhs K N) ↔
      (x 0 : ℤ) + x 1 = 1 ∧ (x 0 : ℤ) + x 2 + x 3 = K ∧ (x 4 : ℤ) + x 5 = N := by
  simp only [mem_fiber, funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp [mulVec, dotProduct, Fin.sum_univ_six, gapMat, gapRhs]

/-- A leaf with an integer point is retained. -/
theorem hasResidue_of_mem {h : Fin 3 → ℤ} {n : Node 6} {x : Fin 6 → ℕ}
    (hx : x ∈ n.fiber gapMat h) : Partition.leafHasResidue gapMat h n = true := by
  by_contra hres
  have hempty := Partition.leaf_fiber_eq_empty_of_not_hasResidue (Bool.eq_false_iff.2 hres)
  rw [hempty] at hx
  exact hx

theorem hasResidue_xNode0 {K N : ℕ} :
    Partition.leafHasResidue gapMat (gapRhs K N) (xNode 0) = true := by
  refine hasResidue_of_mem (x := ![0, 1, K, 0, N, 0]) ?_
  simp only [Node.fiber, xNode, Node.fix, Node.mat, Node.rhs, Node.root, mem_fiber_augMat,
    insert_empty_eq, Finset.mem_singleton, forall_eq, Function.update_self]
  exact ⟨mem_fiber_gap.2 (by simp), by simp⟩

theorem hasResidue_yNode {K N t : ℕ} (ht : t < K) :
    Partition.leafHasResidue gapMat (gapRhs K N) (yNode t) = true := by
  refine hasResidue_of_mem (x := ![1, 0, t, K - 1 - t, N, 0]) ?_
  simp only [Node.fiber, yNode, xNode, Node.fix, Node.mat, Node.rhs, Node.root, mem_fiber_augMat,
    insert_empty_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    Function.update_self]
  refine ⟨mem_fiber_gap.2 ⟨by simp, by simp; omega, by simp⟩, by simp, by simp⟩

/-- **The retained boxes.** For `K = uniformThreshold gapMat < N`: the box of `x = 0`, then the
boxes of the `K` grandchildren. -/
theorem partitionBoxes_gap {N : ℕ} (hN : Partition.uniformThreshold gapMat < N) :
    Partition.partitionBoxes gapMat (gapRhs (Partition.uniformThreshold gapMat) N) =
      Partition.leafBox gapMat (gapRhs (Partition.uniformThreshold gapMat) N) (xNode 0) ::
        (List.range (Partition.uniformThreshold gapMat)).map fun t =>
          Partition.leafBox gapMat (gapRhs (Partition.uniformThreshold gapMat) N) (yNode t) := by
  have hK := CrossExample.two_le_uniformThreshold gapMat (by norm_num)
  rw [Partition.partitionBoxes_eq_map_leafBox, Partition.retainedLeaves,
    branchLeaves_eq (by omega) hN, List.filter_eq_self.2]
  · simp
  · intro n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact hasResidue_xNode0
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hn
      exact hasResidue_yNode (List.mem_range.1 ht)

/-- The leaf `x = 0`: widths `K + 1`, `N + 1` on `(y, w)`. -/
theorem leafBox_xNode0 {K N : ℕ} (hK : 1 < K) (hN : K < N) :
    let B := Partition.leafBox gapMat (gapRhs K N) (xNode 0)
    B.dim = 2 ∧ compLen B 0 = Padding.fieldLen (K + 1) ∧
      compLen B 1 = Padding.fieldLen (N + 1) := by
  intro B
  have hK' : (1 : ℚ) < K := by exact_mod_cast hK
  have hN' : (K : ℚ) < N := by exact_mod_cast hN
  have hsel : select (cmat ℚ ((xNode 0).mat gapMat))
      (Partition.leafOrder gapMat (gapRhs K N) (xNode 0)) = [2, 4] := by
    unfold Partition.leafOrder
    rw [maxCoord_xNode0, order_xNode0 _ _ hK' hN']
    exact select_xNode _ _ (Or.inl rfl)
  refine ⟨by rw [CrossExample.leafBox_dim, hsel]; rfl, ?_, ?_⟩
  · rw [CrossExample.compLen_leafBox, hsel, maxCoord_xNode0]
    simp
  · rw [CrossExample.compLen_leafBox, hsel, maxCoord_xNode0]
    simp

/-- A grandchild `x = 1`, `y = t`: one free coordinate (`w` or `v`) of width `N + 1`. -/
theorem leafBox_yNode {K N t : ℕ} (ht : t < K) :
    let B := Partition.leafBox gapMat (gapRhs K N) (yNode t)
    B.dim = 1 ∧ compLen B 0 = Padding.fieldLen (N + 1) := by
  intro B
  obtain ⟨j, hj, hj45⟩ := select_yNode (t := t)
    (mem_order (maxCoord ℚ ((yNode t).mat gapMat) ((yNode t).rhs (gapRhs K N))))
  have hsel : select (cmat ℚ ((yNode t).mat gapMat))
      (Partition.leafOrder gapMat (gapRhs K N) (yNode t)) = [j] := hj
  obtain ⟨h4, h5⟩ := maxCoord_yNode (N := N) ht
  refine ⟨by rw [CrossExample.leafBox_dim, hsel]; rfl, ?_⟩
  rw [CrossExample.compLen_leafBox, hsel]
  rcases hj45 with rfl | rfl <;> simp [h4, h5]

/-! ## The gap -/

theorem fieldLen_succ (n : ℕ) : Padding.fieldLen (n + 1) = n.size := by
  simp [Padding.fieldLen]

/-- **The gap.** For `K = uniformThreshold gapMat < N` and `ℓ w = fieldLen (w + 1)`, the largest
sum over the slots is `ℓ K + ℓ N` and the componentwise maxima add up to `2 * ℓ N`. -/
theorem gap_eq {N : ℕ} (hN : Partition.uniformThreshold gapMat < N) :
    (longest (cleanSlots gapMat (gapRhs (Partition.uniformThreshold gapMat) N))).length =
        Padding.fieldLen (Partition.uniformThreshold gapMat + 1) + Padding.fieldLen (N + 1) ∧
      ∑ t, Finset.univ.sup
          (fun idx => slotField gapMat (gapRhs (Partition.uniformThreshold gapMat) N) idx t) =
        2 * Padding.fieldLen (N + 1) := by
  have hboxes := partitionBoxes_gap hN
  set K := Partition.uniformThreshold gapMat with hKdef
  have hK : 2 ≤ K := CrossExample.two_le_uniformThreshold gapMat (by norm_num)
  set h := gapRhs K N with hh
  set B0 := Partition.leafBox gapMat h (xNode 0) with hB0
  set lK := Padding.fieldLen (K + 1) with hlK
  set lN := Padding.fieldLen (N + 1) with hlN
  have hle : lK ≤ lN := by
    rw [hlK, hlN, fieldLen_succ, fieldLen_succ]; exact Nat.size_le_size hN.le
  obtain ⟨d0, c00, c01⟩ := leafBox_xNode0 (K := K) (N := N) (by omega) hN
  have comp0 : ∀ s, compLen B0 s = if s = 0 then lK else if s = 1 then lN else 0 := by
    intro s
    rcases s with _ | _ | s
    · exact c00
    · exact c01
    · rw [compLen_of_le (by rw [d0]; omega)]; simp
  have compY : ∀ t < K, ∀ s,
      compLen (Partition.leafBox gapMat h (yNode t)) s = if s = 0 then lN else 0 := by
    intro t ht s
    obtain ⟨d, c⟩ := leafBox_yNode (N := N) ht
    rcases s with _ | s
    · exact c
    · rw [compLen_of_le (by rw [d]; omega)]; simp
  have cases : ∀ idx, (cleanSlotReadyFull gapMat h idx).box = B0 ∨
      (∃ t < K, (cleanSlotReadyFull gapMat h idx).box = Partition.leafBox gapMat h (yNode t)) ∨
      (cleanSlotReadyFull gapMat h idx).box = emptyBox 6 := by
    intro idx
    rcases cleanSlot_box_mem gapMat h idx with hm | he
    · rw [hboxes] at hm
      rcases List.mem_cons.1 hm with hm | hm
      · exact Or.inl hm
      · obtain ⟨t, ht, he⟩ := List.mem_map.1 hm
        exact Or.inr (Or.inl ⟨t, List.mem_range.1 ht, he.symm⟩)
    · exact Or.inr (Or.inr he)
  obtain ⟨i0, hi0⟩ := exists_slot_of_mem gapMat (h := h) (B := B0) (by rw [hboxes]; simp)
  obtain ⟨i1, hi1⟩ := exists_slot_of_mem gapMat (h := h)
    (B := Partition.leafBox gapMat h (yNode 0)) (by
      rw [hboxes]; exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨0, by simp; omega, rfl⟩))
  -- every slot, componentwise
  have slotComp : ∀ idx (s : ℕ), compLen (cleanSlotReadyFull gapMat h idx).box s ≤
      if s < 2 then lN else 0 := by
    intro idx s
    rcases cases idx with hb | ⟨t, ht, hb⟩ | hb <;> rw [hb]
    · rw [comp0]; split_ifs <;> omega
    · rw [compY t ht]; split_ifs <;> omega
    · simp
  have boxLen_le : ∀ idx, Padding.boxLen (cleanSlotReadyFull gapMat h idx).box ≤ lK + lN := by
    intro idx
    rcases cases idx with hb | ⟨t, ht, hb⟩ | hb <;> rw [hb]
    · rw [CrossExample.boxLen_of_dim_two d0, c00, c01]
    · obtain ⟨d, c⟩ := leafBox_yNode (N := N) ht
      rw [← sum_compLen (D := 1) d.le, Fin.sum_univ_one]
      change compLen _ 0 ≤ _
      rw [c]; omega
    · rw [← sum_compLen (D := 0) (by simp)]; simp
  refine ⟨?_, ?_⟩
  · rw [longest_length, Padding.payloadLen, cleanSlots]
    simp only [List.map_map]
    refine foldr_max_eq_of_mem (List.mem_map.2 ⟨i0, List.mem_finRange _, ?_⟩) ?_
    · simp only [Function.comp_apply, hi0]
      rw [CrossExample.boxLen_of_dim_two d0, c00, c01]
    · intro y hy
      obtain ⟨idx, -, rfl⟩ := List.mem_map.1 hy
      exact boxLen_le idx
  · have hsup : ∀ t : Fin (kernelDim gapMat),
        Finset.univ.sup (fun idx => slotField gapMat h idx t) = if t.val < 2 then lN else 0 := by
      intro t
      refine le_antisymm (Finset.sup_le fun idx _ => slotComp idx t) ?_
      split_ifs with ht
      · rcases (show t.val = 0 ∨ t.val = 1 by omega) with h0 | h1
        · refine Finset.le_sup_of_le (Finset.mem_univ i1) ?_
          simp only [slotField, hi1, compY 0 (by omega), h0]
          simp
        · refine Finset.le_sup_of_le (Finset.mem_univ i0) ?_
          simp only [slotField, hi0, comp0, h1]
          simp
      · exact Nat.zero_le _
    simp only [hsup]
    rw [Fin.sum_univ_eq_sum_range (fun s => if s < 2 then lN else 0), kernelDim_gapMat]
    simp [Finset.sum_range_succ]
    omega

/-- The gap is `Δ = ℓ N - ℓ K`. -/
theorem gap_sub {N : ℕ} (hN : Partition.uniformThreshold gapMat < N) :
    ∑ t, Finset.univ.sup
          (fun idx => slotField gapMat (gapRhs (Partition.uniformThreshold gapMat) N) idx t) -
        (longest (cleanSlots gapMat (gapRhs (Partition.uniformThreshold gapMat) N))).length =
      Padding.fieldLen (N + 1) - Padding.fieldLen (Partition.uniformThreshold gapMat + 1) := by
  obtain ⟨h1, h2⟩ := gap_eq hN
  rw [h1, h2]
  omega

/-- **Unbounded gap.** For every `c` some right-hand side has `Δ > c`: take
`N = 2 ^ (ℓ K + c + 1)`. -/
theorem gap_unbounded (c : ℕ) : ∃ h : Fin 3 → ℤ,
    (longest (cleanSlots gapMat h)).length + c <
      ∑ t, Finset.univ.sup (fun idx => slotField gapMat h idx t) := by
  have hN : Partition.uniformThreshold gapMat <
      2 ^ (Padding.fieldLen (Partition.uniformThreshold gapMat + 1) + c + 1) := by
    have h1 := Nat.lt_size_self (Partition.uniformThreshold gapMat)
    have h2 : 2 ^ (Partition.uniformThreshold gapMat).size ≤
        2 ^ (Padding.fieldLen (Partition.uniformThreshold gapMat + 1) + c + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by rw [fieldLen_succ]; omega)
    omega
  refine ⟨gapRhs (Partition.uniformThreshold gapMat)
    (2 ^ (Padding.fieldLen (Partition.uniformThreshold gapMat + 1) + c + 1)), ?_⟩
  obtain ⟨h1, h2⟩ := gap_eq hN
  rw [h1, h2, CrossExample.fieldLen_two_pow_add_one]
  omega

/-- **No uniform bound.** No constant bounds the excess of the componentwise maxima over the largest
sum for all right-hand sides of `gapMat`. -/
theorem not_exists_gap_bound : ¬ ∃ C, ∀ h : Fin 3 → ℤ,
    ∑ t, Finset.univ.sup (fun idx => slotField gapMat h idx t) ≤
      (longest (cleanSlots gapMat h)).length + C := by
  rintro ⟨C, hC⟩
  obtain ⟨h, hh⟩ := gap_unbounded C
  exact absurd (hC h) (not_le.2 hh)

end LinearFiber.UnalignedGap
