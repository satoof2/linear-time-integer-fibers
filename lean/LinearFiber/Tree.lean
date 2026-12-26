module

public import LinearFiber.TU
public import LinearFiber.Restart
public import LinearFiber.Padding
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Transportation tables and network flows

Applications of the totally unimodular single-box theorem (`LinearFiber.TU`) and independent
restarts (`LinearFiber.Restart`) to two-way contingency tables and capacitated network flows.

* **Directed incidence matrices** (`IsDirectedIncidence`, `directedIncidence`): every directed
  incidence matrix (including networks with missing arcs) is totally unimodular
  (`IsDirectedIncidence.isTotallyUnimodular`, `isTotallyUnimodular_directedIncidence`).
* **Capacitated network flows** (`capFlowMat`, `capFlowRhs`, `capFlowSet`): shifting by the lower
  bound and adding complementary slacks yields a totally unimodular standard-form system whose
  relaxation is always bounded (`isTotallyUnimodular_capFlowMat`, `isBounded_relax_capFlowMat`),
  in bijection with the capacitated integer flows (`capFlowEquiv`). With missing arcs or capacities,
  the simple incident-margin formula `min(aᵢ, bⱼ)` for coordinate maxima can fail, so Procedure 1
  uses the true maxima `maxCoord` (`capFlow_single_box`).
* **Two-way contingency tables** (`tableMat`, `tableRhs`): for nonnegative margins `a, b` with
  equal totals, the table fiber is nonempty and bounded, and every cell achieves maximum
  `min(aᵢ, bⱼ)` (`table_feasible`, `maxCoord_tableMat`).
* **Spanning trees and leaf elimination** (`IsSpanningTree`, `leafElim_unique`,
  `leafElim_exists_unique`, `treeRecovery`): fixing the entries outside a spanning tree `T`
  uniquely determines the tree entries by successive elimination of leaves, yielding an integral
  recovery.
* **Maximum-weight spanning tree and selection rule** (`IsMaxWeightSpanningTree`,
  `maxWeightTree_compl_eq_select`): the complement of any maximum-weight spanning tree is the
  greedy selection `Order.select` for a weight-sorted order of the cells.
* **Tree sampler** (`tree_single_box_density`, `treeTrial`, `treeTrial_succProb_ge`,
  `treeTrial_uniform`, `treeTrial_halts`): for `d = (r - 1)(c - 1) > 0`, the outer box has valid
  fraction at least `(6 m d) ^ (-d)`, and the fair-bit restart sampler has single-trial success
  probability at least `(12 m d) ^ (-d)`, halts almost surely, and outputs a uniform table.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal

namespace LinearFiber

namespace Tree

open _root_.LinearFiber.Order _root_.LinearFiber.Vertices _root_.LinearFiber.Center
  _root_.LinearFiber.Inner _root_.LinearFiber.TU

/-! ## Directed incidence matrices and total unimodularity -/

section DirectedIncidence

/-- A matrix is directed-incidence-like if every column has entries in `{0, 1, -1}`, with at most
one `1` and at most one `-1`. -/
def IsDirectedIncidence {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℤ) : Prop :=
  ∀ j : Fin m,
    (∀ i : Fin k, B i j = 0 ∨ B i j = 1 ∨ B i j = -1) ∧
    (∀ i₁ i₂ : Fin k, B i₁ j = 1 → B i₂ j = 1 → i₁ = i₂) ∧
    (∀ i₁ i₂ : Fin k, B i₁ j = -1 → B i₂ j = -1 → i₁ = i₂)

/-- An injective row selection preserves `IsDirectedIncidence`. -/
theorem IsDirectedIncidence.submatrix_of_inj {k m n l : ℕ} {B : Matrix (Fin k) (Fin m) ℤ}
    (hB : IsDirectedIncidence B) {r : Fin n → Fin k} (hr : Function.Injective r)
    (c : Fin l → Fin m) : IsDirectedIncidence (B.submatrix r c) := by
  intro j
  obtain ⟨hval, hpos, hneg⟩ := hB (c j)
  refine ⟨fun i => hval (r i), fun i₁ i₂ h₁ h₂ => hr (hpos _ _ h₁ h₂),
    fun i₁ i₂ h₁ h₂ => hr (hneg _ _ h₁ h₂)⟩

/-- Every square directed-incidence-like matrix has determinant `0`, `1`, or `-1`. -/
private theorem IsDirectedIncidence.det_mem {n : ℕ} :
    ∀ {A : Matrix (Fin n) (Fin n) ℤ}, IsDirectedIncidence A →
      A.det = 0 ∨ A.det = 1 ∨ A.det = -1 := by
  induction n with
  | zero =>
    intro A _
    exact Or.inr (Or.inl Matrix.det_isEmpty)
  | succ n ih =>
    intro A hA
    by_cases hzero : ∃ j : Fin (n + 1), ∀ i, A i j = 0
    · obtain ⟨j, hj⟩ := hzero
      exact Or.inl (Matrix.det_eq_zero_of_column_eq_zero j hj)
    · by_cases hone : ∃ (j : Fin (n + 1)) (i₀ : Fin (n + 1)), ∀ i, i ≠ i₀ → A i j = 0
      · obtain ⟨j, i₀, hi₀⟩ := hone
        rw [Matrix.det_succ_column A j]
        rw [Finset.sum_eq_single i₀]
        · have hsub : IsDirectedIncidence (A.submatrix i₀.succAbove j.succAbove) :=
            hA.submatrix_of_inj i₀.succAbove_right_injective j.succAbove
          have hdet := ih hsub
          have hent : A i₀ j = 0 ∨ A i₀ j = 1 ∨ A i₀ j = -1 := (hA j).1 i₀
          have hsign : (-1 : ℤ) ^ ((i₀ : ℕ) + (j : ℕ)) = 1 ∨
              (-1 : ℤ) ^ ((i₀ : ℕ) + (j : ℕ)) = -1 := neg_one_pow_eq_or ℤ _
          rcases hsign with hs | hs <;> rcases hent with he | he | he <;>
            rcases hdet with hd | hd | hd <;> simp [hs, he, hd]
        · intro i _ hne
          simp [hi₀ i hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · -- Every column has at least two nonzero entries, hence one `1` and one `-1`, so all column
        -- sums vanish and `Aᵀ *ᵥ 1 = 0`.
        have hcolsum : ∀ j : Fin (n + 1), ∑ i : Fin (n + 1), A i j = 0 := by
          intro j
          push Not at hzero hone
          obtain ⟨i₁, hi₁⟩ := hzero j
          obtain ⟨i₂, hne, hi₂⟩ := hone j i₁
          have hv₁ := (hA j).1 i₁
          have hv₂ := (hA j).1 i₂
          have hpair : (A i₁ j = 1 ∧ A i₂ j = -1) ∨ (A i₁ j = -1 ∧ A i₂ j = 1) := by
            rcases hv₁ with h | h | h
            · exact (hi₁ h).elim
            · rcases hv₂ with h' | h' | h'
              · exact (hi₂ h').elim
              · exact (hne ((hA j).2.1 i₂ i₁ h' h)).elim
              · exact Or.inl ⟨h, h'⟩
            · rcases hv₂ with h' | h' | h'
              · exact (hi₂ h').elim
              · exact Or.inr ⟨h, h'⟩
              · exact (hne ((hA j).2.2 i₂ i₁ h' h)).elim
          have hother : ∀ i : Fin (n + 1), i ≠ i₁ → i ≠ i₂ → A i j = 0 := by
            intro i h1 h2
            rcases (hA j).1 i with h | h | h
            · exact h
            · rcases hpair with ⟨hp, _⟩ | ⟨_, hp⟩
              · exact (h1 ((hA j).2.1 i i₁ h hp)).elim
              · exact (h2 ((hA j).2.1 i i₂ h hp)).elim
            · rcases hpair with ⟨_, hn⟩ | ⟨hn, _⟩
              · exact (h2 ((hA j).2.2 i i₂ h hn)).elim
              · exact (h1 ((hA j).2.2 i i₁ h hn)).elim
          have hsum : ∑ i : Fin (n + 1), A i j = A i₁ j + A i₂ j := by
            rw [← Finset.sum_subset (s₁ := {i₁, i₂}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair hne.symm]
            · intro i _ hi
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              exact hother i hi.1 hi.2
          rw [hsum]
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        -- `det A = det Aᵀ = 0` since `Aᵀ *ᵥ (fun _ => 1) = 0` over `ℚ`.
        have hdetQ : ((A.map (Int.cast : ℤ → ℚ)).det) = 0 := by
          rw [← Matrix.det_transpose]
          have hmul : (A.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ (fun _ => (1 : ℚ)) = 0 := by
            funext j
            simp only [mulVec, dotProduct, transpose_apply, map_apply, mul_one, Pi.zero_apply]
            have h := congrArg (Int.cast : ℤ → ℚ) (hcolsum j)
            simpa using h
          have hne0 : (fun _ : Fin (n + 1) => (1 : ℚ)) ≠ 0 := by
            intro h
            have := congrFun h 0
            simp at this
          exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hne0, hmul⟩
        have hcast : ((A.det : ℤ) : ℚ) = 0 := by
          have hmap := RingHom.map_det (Int.castRingHom ℚ) A
          simpa using hmap.trans hdetQ
        exact Or.inl (Int.cast_eq_zero.1 hcast)

/-- Every directed-incidence-like matrix is totally unimodular. -/
theorem IsDirectedIncidence.isTotallyUnimodular {k m : ℕ} {B : Matrix (Fin k) (Fin m) ℤ}
    (hB : IsDirectedIncidence B) : IsTotallyUnimodular B := by
  intro n r c
  by_cases hr : Function.Injective r
  · exact (hB.submatrix_of_inj hr c).det_mem
  · unfold Function.Injective at hr
    push Not at hr
    obtain ⟨i₁, i₂, hreq, hne⟩ := hr
    have hrow : (B.submatrix r c) i₁ = (B.submatrix r c) i₂ := by
      funext j
      simp [Matrix.submatrix_apply, hreq]
    exact Or.inl (Matrix.det_zero_of_row_eq hne hrow)

/-- The directed incidence matrix of a directed graph with `m` arcs on `k` vertices:
arc `j` has `+1` at `tail j` and `-1` at `head j` (and `0` if `tail j = head j`). -/
def directedIncidence {k m : ℕ} (tail head : Fin m → Fin k) : Matrix (Fin k) (Fin m) ℤ :=
  Matrix.of fun i j => (if i = tail j then 1 else 0) - (if i = head j then 1 else 0)

theorem isDirectedIncidence_directedIncidence {k m : ℕ} (tail head : Fin m → Fin k) :
    IsDirectedIncidence (directedIncidence tail head) := by
  intro j
  refine ⟨fun i => ?_, fun i₁ i₂ h₁ h₂ => ?_, fun i₁ i₂ h₁ h₂ => ?_⟩
  · simp only [directedIncidence, Matrix.of_apply]
    split_ifs <;> omega
  · simp only [directedIncidence, Matrix.of_apply] at h₁ h₂
    split_ifs at h₁ h₂ <;> omega
  · simp only [directedIncidence, Matrix.of_apply] at h₁ h₂
    split_ifs at h₁ h₂ <;> omega

/-- Every directed graph incidence matrix (including graphs with missing arcs) is totally
unimodular. -/
theorem isTotallyUnimodular_directedIncidence {k m : ℕ} (tail head : Fin m → Fin k) :
    IsTotallyUnimodular (directedIncidence tail head) :=
  (isDirectedIncidence_directedIncidence tail head).isTotallyUnimodular

end DirectedIncidence

/-! ## Capacitated network flows and missing arcs -/

section CapacitatedFlows

variable {k m : ℕ}

/-- The augmented matrix `[[B, 0], [I, I]]` for capacitated network flows `B z = b - B l`,
`z + s = u - l`, `z, s ≥ 0`. -/
def capFlowMat (B : Matrix (Fin k) (Fin m) ℤ) : Matrix (Fin (k + m)) (Fin (m + m)) ℤ :=
  stackCols (stackRows B (1 : Matrix (Fin m) (Fin m) ℤ))
    (stackRows (0 : Matrix (Fin k) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ))

/-- Right-hand side `(b - B l, u - l)` for the shifted capacitated flow system. -/
def capFlowRhs (B : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) (lo hi : Fin m → ℤ) :
    Fin (k + m) → ℤ :=
  Fin.append (b - B *ᵥ lo) (hi - lo)

/-- The set of integer flows `{x ∈ ℤ^m : B x = b, lo ≤ x ≤ hi}`. -/
def capFlowSet (B : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) (lo hi : Fin m → ℤ) :
    Set (Fin m → ℤ) :=
  {x | B *ᵥ x = b ∧ ∀ j, lo j ≤ x j ∧ x j ≤ hi j}

/-- Appending capacity slacks preserves total unimodularity. -/
theorem isTotallyUnimodular_capFlowMat {B : Matrix (Fin k) (Fin m) ℤ}
    (hB : IsTotallyUnimodular B) : IsTotallyUnimodular (capFlowMat B) := by
  have h1 : IsTotallyUnimodular (stackRows B (1 : Matrix (Fin m) (Fin m) ℤ)) :=
    hB.append_unit_rows (1 : Matrix (Fin m) (Fin m) ℤ) fun i => ⟨i, fun j => by
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]⟩
  exact h1.append_unit_cols (stackRows (0 : Matrix (Fin k) (Fin m) ℤ) 1) fun j =>
    ⟨Fin.natAdd k j, fun i => by
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · rw [stackRows_castAdd]
        have hne : Fin.castAdd m i₁ ≠ Fin.natAdd k j := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      · rw [stackRows_natAdd]
        by_cases hij : i₂ = j
        · subst hij; simp
        · have hne : Fin.natAdd k i₂ ≠ Fin.natAdd k j := fun h =>
            hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          simp [hij, hne]⟩

theorem capFlowMat_mulVec (B : Matrix (Fin k) (Fin m) ℤ) (z s : Fin m → ℤ) :
    capFlowMat B *ᵥ Fin.append z s = Fin.append (B *ᵥ z) (z + s) := by
  funext i
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
  · simp only [mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      capFlowMat, stackCols_castAdd, stackCols_natAdd, stackRows_castAdd, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero]
  · simp only [mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      capFlowMat, stackCols_castAdd, stackCols_natAdd, stackRows_natAdd, Pi.add_apply]
    have h1 : ∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℤ) i₂ j * z j = z i₂ := by
      rw [Finset.sum_eq_single i₂]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h2 : ∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℤ) i₂ j * s j = s i₂ := by
      rw [Finset.sum_eq_single i₂]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1, h2]

/-- Membership in `fiber (capFlowMat B) (capFlowRhs B b lo hi)` in terms of `z` and `s`. -/
theorem mem_fiber_capFlowMat {B : Matrix (Fin k) (Fin m) ℤ} {b : Fin k → ℤ} {lo hi : Fin m → ℤ}
    {w : Fin (m + m) → ℕ} :
    w ∈ fiber (capFlowMat B) (capFlowRhs B b lo hi) ↔
      B *ᵥ (fun j => (w (Fin.castAdd m j) : ℤ)) = b - B *ᵥ lo ∧
        ∀ j : Fin m, (w (Fin.castAdd m j) : ℤ) + (w (Fin.natAdd m j) : ℤ) = hi j - lo j := by
  have hw : (fun j : Fin (m + m) => (w j : ℤ)) =
      Fin.append (fun j => (w (Fin.castAdd m j) : ℤ)) (fun j => (w (Fin.natAdd m j) : ℤ)) := by
    funext j; refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simp
    · rw [Fin.append_right]
  rw [mem_fiber, hw, capFlowMat_mulVec, capFlowRhs]
  constructor
  · intro h
    refine ⟨?_, fun j => ?_⟩
    · funext i
      have hi' := congrFun h (Fin.castAdd m i)
      simpa using hi'
    · have hj' := congrFun h (Fin.natAdd k j)
      simpa using hj'
  · rintro ⟨h1, h2⟩
    funext i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simpa using congrFun h1 i₁
    · simpa using h2 i₂

/-- Bijection between integer flows `capFlowSet B b lo hi` and the standard-form fiber
`fiber (capFlowMat B) (capFlowRhs B b lo hi)`. -/
def capFlowEquiv (B : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) (lo hi : Fin m → ℤ) :
    capFlowSet B b lo hi ≃ fiber (capFlowMat B) (capFlowRhs B b lo hi) where
  toFun x :=
    ⟨Fin.append (fun j => (x.1 j - lo j).toNat) (fun j => (hi j - x.1 j).toNat), by
      rw [mem_fiber_capFlowMat]
      have hz : ∀ j, (((x.1 j - lo j).toNat : ℕ) : ℤ) = x.1 j - lo j := fun j =>
        Int.toNat_of_nonneg (sub_nonneg.2 (x.2.2 j).1)
      have hs : ∀ j, (((hi j - x.1 j).toNat : ℕ) : ℤ) = hi j - x.1 j := fun j =>
        Int.toNat_of_nonneg (sub_nonneg.2 (x.2.2 j).2)
      simp only [Fin.append_left, Fin.append_right, hz, hs]
      refine ⟨?_, fun j => by ring⟩
      have : (fun j => x.1 j - lo j) = x.1 - lo := rfl
      rw [this, mulVec_sub, x.2.1]⟩
  invFun w :=
    ⟨fun j => lo j + (w.1 (Fin.castAdd m j) : ℤ), by
      have hw := mem_fiber_capFlowMat.1 w.2
      refine ⟨?_, fun j => ⟨by dsimp; omega, ?_⟩⟩
      · have : (fun j => lo j + (w.1 (Fin.castAdd m j) : ℤ)) =
            lo + (fun j => (w.1 (Fin.castAdd m j) : ℤ)) := rfl
        rw [this, mulVec_add, hw.1, add_sub_cancel]
      · dsimp; have hj := hw.2 j; omega⟩
  left_inv x := by
    ext j
    simp only [Fin.append_left]
    have hnn : 0 ≤ x.1 j - lo j := sub_nonneg.2 (x.2.2 j).1
    rw [Int.toNat_of_nonneg hnn]
    ring
  right_inv w := by
    ext j
    have hw := mem_fiber_capFlowMat.1 w.2
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simp only [Fin.append_left, add_sub_cancel_left, Int.toNat_natCast]
    · simp only [Fin.append_right]
      have hj := hw.2 j₂
      have heq : hi j₂ - (lo j₂ + (w.1 (Fin.castAdd m j₂) : ℤ)) =
          (w.1 (Fin.natAdd m j₂) : ℤ) := by omega
      rw [heq, Int.toNat_natCast]

/-- The real relaxation of the capacitated flow system is always bounded. -/
theorem isBounded_relax_capFlowMat (B : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)
    (lo hi : Fin m → ℤ) :
    Bornology.IsBounded (relax (capFlowMat B) (capFlowRhs B b lo hi)) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨∑ j : Fin m, |(hi j - lo j : ℝ)|, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  intro idx
  rw [Real.norm_eq_abs, abs_of_nonneg (hx.2 idx)]
  have hrow : ∀ j : Fin m, x (Fin.castAdd m j) + x (Fin.natAdd m j) = (hi j - lo j : ℝ) := by
    intro j
    have h := congrFun hx.1 (Fin.natAdd k j)
    simp only [mulVec, dotProduct, Fin.sum_univ_add, Matrix.map_apply, capFlowMat,
      stackCols_castAdd, stackCols_natAdd, stackRows_natAdd, capFlowRhs, Fin.append_right] at h
    have h1 : ∑ t : Fin m, ((1 : Matrix (Fin m) (Fin m) ℤ) j t : ℝ) * x (Fin.castAdd m t) =
        x (Fin.castAdd m j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have h2 : ∑ t : Fin m, ((1 : Matrix (Fin m) (Fin m) ℤ) j t : ℝ) * x (Fin.natAdd m t) =
        x (Fin.natAdd m j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    rw [h1, h2] at h
    simpa [Pi.sub_apply, Int.cast_sub] using h
  refine Fin.addCases (fun j => ?_) (fun j => ?_) idx
  · have hle : x (Fin.castAdd m j) ≤ |(hi j - lo j : ℝ)| := by
      have := hrow j
      have hnn := hx.2 (Fin.natAdd m j)
      have h1 : x (Fin.castAdd m j) ≤ (hi j - lo j : ℝ) := by linarith
      exact h1.trans (le_abs_self _)
    exact hle.trans (Finset.single_le_sum (f := fun t => |(hi t - lo t : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  · have hle : x (Fin.natAdd m j) ≤ |(hi j - lo j : ℝ)| := by
      have := hrow j
      have hnn := hx.2 (Fin.castAdd m j)
      have h1 : x (Fin.natAdd m j) ≤ (hi j - lo j : ℝ) := by linarith
      exact h1.trans (le_abs_self _)
    exact hle.trans (Finset.single_le_sum (f := fun t => |(hi t - lo t : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

/-- For any directed graph (possibly with missing arcs) and capacities `lo ≤ x ≤ hi`, the single
box of `TU.single_box_default` and `TU.single_box_binary_default` represents the capacitated flow
fiber with density bounds `(6 (2 m) d) ^ (-d)` and `(12 (2 m) d) ^ (-d)` using the true coordinate
maxima `maxCoord`. -/
theorem capFlow_single_box {tail head : Fin m → Fin k} {b : Fin k → ℤ} {lo hi : Fin m → ℤ}
    (hne : (relax (capFlowMat (directedIncidence tail head))
      (capFlowRhs (directedIncidence tail head) b lo hi)).Nonempty)
    (P : Recovery (cmat ℚ (capFlowMat (directedIncidence tail head)))
      (select (cmat ℚ (capFlowMat (directedIncidence tail head)))
        (order (maxCoord ℚ (capFlowMat (directedIncidence tail head))
          (capFlowRhs (directedIncidence tail head) b lo hi)))).get)
    (hd : 0 < (select (cmat ℚ (capFlowMat (directedIncidence tail head)))
      (order (maxCoord ℚ (capFlowMat (directedIncidence tail head))
        (capFlowRhs (directedIncidence tail head) b lo hi)))).length) :
    let E := capFlowMat (directedIncidence tail head)
    let h := capFlowRhs (directedIncidence tail head) b lo hi
    let d := (select (cmat ℚ E) (order (maxCoord ℚ E h))).length
    Box.Represents [(outerAffineBox P h).toBox] (fiber E h) ∧
      Box.DensityBound [(outerAffineBox P h).toBox]
        ((6 * ((m + m : ℕ) : ℝ) * (d : ℝ)) ^ (-(d : ℤ))) ∧
      Box.Represents [(binaryOuterAffineBox P h).toBox] (fiber E h) ∧
      Box.DensityBound [(binaryOuterAffineBox P h).toBox]
        ((12 * ((m + m : ℕ) : ℝ) * (d : ℝ)) ^ (-(d : ℤ))) := by
  have hTU := isTotallyUnimodular_capFlowMat (isTotallyUnimodular_directedIncidence tail head)
  have hb := isBounded_relax_capFlowMat (directedIncidence tail head) b lo hi
  obtain ⟨h1, h2⟩ := single_box_default hTU hb hne P hd
  obtain ⟨h3, h4⟩ := single_box_binary_default hTU hb hne P hd
  exact ⟨h1, h2, h3, h4⟩

end CapacitatedFlows

/-! ## Two-way contingency tables -/

section ContingencyTables

/-- Row vertex `i` in `Fin (r + c)`. -/
def rowVert {r c : ℕ} (i : Fin r) : Fin (r + c) := finSumFinEquiv (Sum.inl i)

/-- Column vertex `j` in `Fin (r + c)`. -/
def colVert {r c : ℕ} (j : Fin c) : Fin (r + c) := finSumFinEquiv (Sum.inr j)

/-- Cell `(i, j)` encoded as an edge index in `Fin (r * c)`. -/
def cell {r c : ℕ} (i : Fin r) (j : Fin c) : Fin (r * c) := finProdFinEquiv (i, j)

/-- Row index of a cell `e : Fin (r * c)`. -/
def cellRow {r c : ℕ} (e : Fin (r * c)) : Fin r := (finProdFinEquiv.symm e).1

/-- Column index of a cell `e : Fin (r * c)`. -/
def cellCol {r c : ℕ} (e : Fin (r * c)) : Fin c := (finProdFinEquiv.symm e).2

@[simp] theorem cellRow_cell {r c : ℕ} (i : Fin r) (j : Fin c) : cellRow (cell i j) = i := by
  simp [cellRow, cell]

@[simp] theorem cellCol_cell {r c : ℕ} (i : Fin r) (j : Fin c) : cellCol (cell i j) = j := by
  simp [cellCol, cell]

@[simp] theorem cell_cellRow_cellCol {r c : ℕ} (e : Fin (r * c)) :
    cell (cellRow e) (cellCol e) = e := by
  exact finProdFinEquiv.apply_symm_apply e

theorem rowVert_ne_colVert {r c : ℕ} (i : Fin r) (j : Fin c) :
    rowVert i ≠ colVert j := by
  intro h
  have := finSumFinEquiv.injective h
  simp at this

theorem rowVert_injective {r c : ℕ} : Function.Injective (@rowVert r c) :=
  finSumFinEquiv.injective.comp Sum.inl_injective

theorem colVert_injective {r c : ℕ} : Function.Injective (@colVert r c) :=
  finSumFinEquiv.injective.comp Sum.inr_injective

/-- Directed incidence matrix of the complete bipartite graph `K_{r,c}`: row sums have `+1` and
column sums have `-1`. -/
def tableMat (r c : ℕ) : Matrix (Fin (r + c)) (Fin (r * c)) ℤ :=
  directedIncidence (fun e : Fin (r * c) => rowVert (cellRow e))
    (fun e : Fin (r * c) => colVert (cellCol e))

/-- The transportation-table incidence matrix is totally unimodular. -/
theorem isTotallyUnimodular_tableMat (r c : ℕ) : IsTotallyUnimodular (tableMat r c) :=
  isTotallyUnimodular_directedIncidence _ _

/-- Right-hand side `(a, -b)` for row sums `a` and column sums `b`. -/
def tableRhs {r c : ℕ} (a : Fin r → ℕ) (b : Fin c → ℕ) : Fin (r + c) → ℤ :=
  fun v => match finSumFinEquiv.symm v with
    | Sum.inl i => (a i : ℤ)
    | Sum.inr j => -(b j : ℤ)

@[simp] theorem tableRhs_rowVert {r c : ℕ} (a : Fin r → ℕ) (b : Fin c → ℕ) (i : Fin r) :
    tableRhs a b (rowVert i) = (a i : ℤ) := by
  simp [tableRhs, rowVert]

@[simp] theorem tableRhs_colVert {r c : ℕ} (a : Fin r → ℕ) (b : Fin c → ℕ) (j : Fin c) :
    tableRhs a b (colVert j) = -(b j : ℤ) := by
  simp [tableRhs, colVert]

theorem tableMat_rowVert {r c : ℕ} (i : Fin r) (e : Fin (r * c)) :
    tableMat r c (rowVert i) e = if cellRow e = i then 1 else 0 := by
  simp only [tableMat, directedIncidence, Matrix.of_apply]
  have hne : rowVert i ≠ colVert (cellCol e) := rowVert_ne_colVert i (cellCol e)
  rw [ite_eq_right hne, sub_zero]
  by_cases h : cellRow e = i
  · simp [h]
  · simp [h, show rowVert i ≠ rowVert (cellRow e) from fun heq => h (rowVert_injective heq).symm]

theorem tableMat_colVert {r c : ℕ} (j : Fin c) (e : Fin (r * c)) :
    tableMat r c (colVert j) e = if cellCol e = j then -1 else 0 := by
  simp only [tableMat, directedIncidence, Matrix.of_apply]
  have hne : colVert j ≠ rowVert (cellRow e) := (rowVert_ne_colVert (cellRow e) j).symm
  rw [ite_eq_right hne, zero_sub]
  by_cases h : cellCol e = j
  · simp [h]
  · simp [h, show colVert j ≠ colVert (cellCol e) from fun heq => h (colVert_injective heq).symm]

theorem tableMat_mulVec_rowVert {R : Type*} [CommRing R] {r c : ℕ} (x : Fin (r * c) → R)
    (i : Fin r) :
    ((tableMat r c).map (Int.cast : ℤ → R) *ᵥ x) (rowVert i) = ∑ j : Fin c, x (cell i j) := by
  simp only [mulVec, dotProduct, Matrix.map_apply, tableMat_rowVert]
  rw [← finProdFinEquiv.sum_comp]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    change ((if cellRow (cell i j) = i then (1 : ℤ) else 0 : ℤ) : R) * x (cell i j) = x (cell i j)
    simp
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j _ => ?_
    change ((if cellRow (cell i' j) = i then (1 : ℤ) else 0 : ℤ) : R) * x (cell i' j) = 0
    simp [hi']
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem tableMat_mulVec_colVert {R : Type*} [CommRing R] {r c : ℕ} (x : Fin (r * c) → R)
    (j : Fin c) :
    ((tableMat r c).map (Int.cast : ℤ → R) *ᵥ x) (colVert j) = -∑ i : Fin r, x (cell i j) := by
  simp only [mulVec, dotProduct, Matrix.map_apply, tableMat_colVert]
  rw [← finProdFinEquiv.sum_comp]
  rw [Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single j]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((if cellCol (cell i j) = j then (-1 : ℤ) else 0 : ℤ) : R) * x (cell i j) = -x (cell i j)
    simp
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun i _ => ?_
    change ((if cellCol (cell i j') = j then (-1 : ℤ) else 0 : ℤ) : R) * x (cell i j') = 0
    simp [hj']
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem tableMat_mulVec_int_rowVert {r c : ℕ} (x : Fin (r * c) → ℤ) (i : Fin r) :
    (tableMat r c *ᵥ x) (rowVert i) = ∑ j : Fin c, x (cell i j) := by
  have h := tableMat_mulVec_rowVert (R := ℤ) x i
  have hm : (tableMat r c).map (Int.cast : ℤ → ℤ) = tableMat r c := by ext a b; simp
  rwa [hm] at h

theorem tableMat_mulVec_int_colVert {r c : ℕ} (x : Fin (r * c) → ℤ) (j : Fin c) :
    (tableMat r c *ᵥ x) (colVert j) = -∑ i : Fin r, x (cell i j) := by
  have h := tableMat_mulVec_colVert (R := ℤ) x j
  have hm : (tableMat r c).map (Int.cast : ℤ → ℤ) = tableMat r c := by ext a b; simp
  rwa [hm] at h

/-- A natural vector lies in `fiber (tableMat r c) (tableRhs a b)` iff its row sums are `a` and
its column sums are `b`. -/
theorem mem_fiber_tableMat {r c : ℕ} {a : Fin r → ℕ} {b : Fin c → ℕ} {x : Fin (r * c) → ℕ} :
    x ∈ fiber (tableMat r c) (tableRhs a b) ↔
      (∀ i : Fin r, ∑ j : Fin c, x (cell i j) = a i) ∧
        (∀ j : Fin c, ∑ i : Fin r, x (cell i j) = b j) := by
  rw [mem_fiber]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hi := congrFun h (rowVert i)
      rw [tableMat_mulVec_int_rowVert, tableRhs_rowVert] at hi
      exact_mod_cast hi
    · have hj := congrFun h (colVert j)
      rw [tableMat_mulVec_int_colVert, tableRhs_colVert] at hj
      have hj' : (∑ i : Fin r, (x (cell i j) : ℤ)) = (b j : ℤ) := by omega
      exact_mod_cast hj'
  · rintro ⟨ha, hb⟩
    funext v
    rcases finSumFinEquiv.surjective v with ⟨i | j, rfl⟩
    · change (tableMat r c *ᵥ fun e => (x e : ℤ)) (rowVert i) = tableRhs a b (rowVert i)
      rw [tableMat_mulVec_int_rowVert, tableRhs_rowVert]
      exact_mod_cast ha i
    · change (tableMat r c *ᵥ fun e => (x e : ℤ)) (colVert j) = tableRhs a b (colVert j)
      rw [tableMat_mulVec_int_colVert, tableRhs_colVert]
      have : (∑ i : Fin r, (x (cell i j) : ℤ)) = (b j : ℤ) := by exact_mod_cast hb j
      omega

/-- The real relaxation of a transportation table is always bounded. -/
theorem isBounded_relax_tableMat {r c : ℕ} (a : Fin r → ℕ) (b : Fin c → ℕ) :
    Bornology.IsBounded (relax (tableMat r c) (tableRhs a b)) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨∑ i : Fin r, (a i : ℝ), fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
  intro e
  rw [Real.norm_eq_abs, abs_of_nonneg (hx.2 e)]
  have hi := congrFun hx.1 (rowVert (cellRow e))
  rw [tableMat_mulVec_rowVert, tableRhs_rowVert] at hi
  have hle : x e ≤ (a (cellRow e) : ℝ) := by
    have h1 : x (cell (cellRow e) (cellCol e)) ≤ ∑ j : Fin c, x (cell (cellRow e) j) :=
      Finset.single_le_sum (fun j _ => hx.2 (cell (cellRow e) j)) (Finset.mem_univ _)
    rw [cell_cellRow_cellCol] at h1
    simpa [hi] using h1
  exact hle.trans (Finset.single_le_sum (fun i _ => Nat.cast_nonneg (a i)) (Finset.mem_univ _))

/-- Feasibility of a complete two-way table with equal row and column totals. -/
theorem table_feasible {r c : ℕ} (a : Fin r → ℕ) (b : Fin c → ℕ)
    (htot : ∑ i : Fin r, a i = ∑ j : Fin c, b j) :
    (fiber (tableMat r c) (tableRhs a b)).Nonempty := by
  -- Strong induction on the total `N = ∑ i, a i`.
  suffices h : ∀ N : ℕ, ∀ (a : Fin r → ℕ) (b : Fin c → ℕ),
      ∑ i, a i = N → ∑ j, b j = N → (fiber (tableMat r c) (tableRhs a b)).Nonempty from
    h (∑ i, a i) a b rfl htot.symm
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b ha hb
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · refine ⟨fun _ => 0, mem_fiber_tableMat.2 ⟨fun i => ?_, fun j => ?_⟩⟩
      · have : a i = 0 := by
          have := Finset.sum_eq_zero_iff.1 ha i (Finset.mem_univ i)
          exact this
        simp [this]
      · have : b j = 0 := by
          have := Finset.sum_eq_zero_iff.1 hb j (Finset.mem_univ j)
          exact this
        simp [this]
    · have hex_i : ∃ i : Fin r, 0 < a i := by
        by_contra hall
        push Not at hall
        have : ∑ i, a i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
        omega
      have hex_j : ∃ j : Fin c, 0 < b j := by
        by_contra hall
        push Not at hall
        have : ∑ j, b j = 0 := Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
        omega
      obtain ⟨i₀, hi₀⟩ := hex_i
      obtain ⟨j₀, hj₀⟩ := hex_j
      set δ := min (a i₀) (b j₀)
      have hδ_pos : 0 < δ := lt_min hi₀ hj₀
      have hδ_a : δ ≤ a i₀ := min_le_left _ _
      have hδ_b : δ ≤ b j₀ := min_le_right _ _
      let a' : Fin r → ℕ := fun i => if i = i₀ then a i₀ - δ else a i
      let b' : Fin c → ℕ := fun j => if j = j₀ then b j₀ - δ else b j
      have ha' : ∑ i, a' i = N - δ := by
        have h1 : ∑ i, a' i + δ = ∑ i, a i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ a (Finset.mem_univ i₀)]
          have hrest : ∑ i ∈ Finset.univ.erase i₀, a' i = ∑ i ∈ Finset.univ.erase i₀, a i :=
            Finset.sum_congr rfl fun i hi => by simp [a', Finset.ne_of_mem_erase hi]
          simp only [a', ite_true, hrest]
          omega
        omega
      have hb' : ∑ j, b' j = N - δ := by
        have h1 : ∑ j, b' j + δ = ∑ j, b j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
            ← Finset.add_sum_erase _ b (Finset.mem_univ j₀)]
          have hrest : ∑ j ∈ Finset.univ.erase j₀, b' j = ∑ j ∈ Finset.univ.erase j₀, b j :=
            Finset.sum_congr rfl fun j hj => by simp [b', Finset.ne_of_mem_erase hj]
          simp only [b', ite_true, hrest]
          omega
        omega
      obtain ⟨x', hx'⟩ := ih (N - δ) (by omega) a' b' ha' hb'
      obtain ⟨hx'a, hx'b⟩ := mem_fiber_tableMat.1 hx'
      refine ⟨fun e => x' e + if e = cell i₀ j₀ then δ else 0, mem_fiber_tableMat.2 ⟨?_, ?_⟩⟩
      · intro i
        rw [Finset.sum_add_distrib, hx'a i]
        by_cases hi : i = i₀
        · subst hi
          have hsum : ∑ j : Fin c, (if cell i j = cell i j₀ then δ else 0) = δ := by
            rw [Finset.sum_eq_single j₀]
            · simp
            · intro j _ hj
              rw [ite_eq_right (fun heq => hj (by simpa using congrArg cellCol heq))]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hsum]
          simp only [a', ite_true]
          omega
        · have hsum : ∑ j : Fin c, (if cell i j = cell i₀ j₀ then δ else 0) = 0 :=
            Finset.sum_eq_zero fun j _ =>
              ite_eq_right (fun heq => hi (by simpa using congrArg cellRow heq))
          rw [hsum, add_zero]
          simp [a', hi]
      · intro j
        rw [Finset.sum_add_distrib, hx'b j]
        by_cases hj : j = j₀
        · subst hj
          have hsum : ∑ i : Fin r, (if cell i j = cell i₀ j then δ else 0) = δ := by
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro i _ hi
              rw [ite_eq_right (fun heq => hi (by simpa using congrArg cellRow heq))]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hsum]
          simp only [b', ite_true]
          omega
        · have hsum : ∑ i : Fin r, (if cell i j = cell i₀ j₀ then δ else 0) = 0 :=
            Finset.sum_eq_zero fun i _ =>
              ite_eq_right (fun heq => hj (by simpa using congrArg cellCol heq))
          rw [hsum, add_zero]
          simp [b', hj]

/-- For a complete two-way table with equal totals, the maximum value of cell `(i, j)` over the
real relaxation (and integer fiber) is `min(a i, b j)`. -/
theorem maxCoord_tableMat {r c : ℕ} {a : Fin r → ℕ} {b : Fin c → ℕ}
    (htot : ∑ i : Fin r, a i = ∑ j : Fin c, b j) (i₀ : Fin r) (j₀ : Fin c) :
    maxCoord ℚ (tableMat r c) (tableRhs a b) (cell i₀ j₀) = (min (a i₀) (b j₀) : ℚ) := by
  obtain ⟨x₀, hx₀⟩ := table_feasible a b htot
  have hne : (relax (tableMat r c) (tableRhs a b)).Nonempty := ⟨_, cast_mem_relax hx₀⟩
  have hb := isBounded_relax_tableMat a b
  have hgr := relax_isGreatest_maxCoord hb hne (cell i₀ j₀)
  -- Upper bound: every `x ∈ relax` satisfies `x (cell i₀ j₀) ≤ min (a i₀) (b j₀)`.
  have hle : (maxCoord ℚ (tableMat r c) (tableRhs a b) (cell i₀ j₀) : ℝ) ≤
      ((min (a i₀) (b j₀) : ℕ) : ℝ) := by
    obtain ⟨x, hx, hxval⟩ := hgr.1
    rw [← hxval]
    have ha' := congrFun hx.1 (rowVert i₀)
    rw [tableMat_mulVec_rowVert, tableRhs_rowVert] at ha'
    have hb' := congrFun hx.1 (colVert j₀)
    rw [tableMat_mulVec_colVert, tableRhs_colVert] at hb'
    have h1 : x (cell i₀ j₀) ≤ (a i₀ : ℝ) := by
      have := Finset.single_le_sum (fun j _ => hx.2 (cell i₀ j)) (Finset.mem_univ j₀)
      rw [Int.cast_natCast] at ha'
      linarith
    have h2 : x (cell i₀ j₀) ≤ (b j₀ : ℝ) := by
      have := Finset.single_le_sum (fun i _ => hx.2 (cell i j₀)) (Finset.mem_univ i₀)
      rw [Int.cast_neg, Int.cast_natCast] at hb'
      linarith
    rw [Nat.cast_min]
    exact le_min h1 h2
  -- Lower bound: construct an integer table attaining `x (cell i₀ j₀) = min (a i₀) (b j₀)`.
  have hge : ((min (a i₀) (b j₀) : ℕ) : ℝ) ≤
      (maxCoord ℚ (tableMat r c) (tableRhs a b) (cell i₀ j₀) : ℝ) := by
    set δ := min (a i₀) (b j₀)
    let a' : Fin r → ℕ := fun i => if i = i₀ then a i₀ - δ else a i
    let b' : Fin c → ℕ := fun j => if j = j₀ then b j₀ - δ else b j
    have hδ_a : δ ≤ a i₀ := min_le_left _ _
    have hδ_b : δ ≤ b j₀ := min_le_right _ _
    have htot' : ∑ i, a' i = ∑ j, b' j := by
      have h1 : ∑ i, a' i + δ = ∑ i, a i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ a (Finset.mem_univ i₀)]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, a' i = ∑ i ∈ Finset.univ.erase i₀, a i :=
          Finset.sum_congr rfl fun i hi => by simp [a', Finset.ne_of_mem_erase hi]
        simp only [a', ite_true, hrest]
        omega
      have h2 : ∑ j, b' j + δ = ∑ j, b j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ b (Finset.mem_univ j₀)]
        have hrest : ∑ j ∈ Finset.univ.erase j₀, b' j = ∑ j ∈ Finset.univ.erase j₀, b j :=
          Finset.sum_congr rfl fun j hj => by simp [b', Finset.ne_of_mem_erase hj]
        simp only [b', ite_true, hrest]
        omega
      omega
    obtain ⟨x', hx'⟩ := table_feasible a' b' htot'
    obtain ⟨hx'a, hx'b⟩ := mem_fiber_tableMat.1 hx'
    let x : Fin (r * c) → ℕ := fun e => x' e + if e = cell i₀ j₀ then δ else 0
    have hx : x ∈ fiber (tableMat r c) (tableRhs a b) := by
      rw [mem_fiber_tableMat]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · simp only [x, Finset.sum_add_distrib, hx'a i]
        by_cases hi : i = i₀
        · subst hi
          have hsum : ∑ j : Fin c, (if cell i j = cell i j₀ then δ else 0) = δ := by
            rw [Finset.sum_eq_single j₀]
            · simp
            · intro j _ hj; exact ite_eq_right (fun heq => hj (by simpa using congrArg cellCol heq))
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hsum]; simp only [a', ite_true]; omega
        · have hsum : ∑ j : Fin c, (if cell i j = cell i₀ j₀ then δ else 0) = 0 :=
            Finset.sum_eq_zero fun j _ =>
              ite_eq_right (fun heq => hi (by simpa using congrArg cellRow heq))
          rw [hsum, add_zero]; simp [a', hi]
      · simp only [x, Finset.sum_add_distrib, hx'b j]
        by_cases hj : j = j₀
        · subst hj
          have hsum : ∑ i : Fin r, (if cell i j = cell i₀ j then δ else 0) = δ := by
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro i _ hi; exact ite_eq_right (fun heq => hi (by simpa using congrArg cellRow heq))
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hsum]; simp only [b', ite_true]; omega
        · have hsum : ∑ i : Fin r, (if cell i j = cell i₀ j₀ then δ else 0) = 0 :=
            Finset.sum_eq_zero fun i _ =>
              ite_eq_right (fun heq => hj (by simpa using congrArg cellCol heq))
          rw [hsum, add_zero]; simp [b', hj]
    have hxmem : (x (cell i₀ j₀) : ℝ) ≤
        (maxCoord ℚ (tableMat r c) (tableRhs a b) (cell i₀ j₀) : ℝ) :=
      hgr.2 ⟨_, cast_mem_relax hx, rfl⟩
    have hδle : (δ : ℝ) ≤ (x (cell i₀ j₀) : ℝ) := by
      simp only [x, ite_true, Nat.cast_add]
      linarith [Nat.cast_nonneg (α := ℝ) (x' (cell i₀ j₀))]
    exact hδle.trans hxmem
  have heqR : (maxCoord ℚ (tableMat r c) (tableRhs a b) (cell i₀ j₀) : ℝ) =
      ((min (a i₀) (b j₀) : ℕ) : ℝ) := le_antisymm hle hge
  exact_mod_cast heqR

end ContingencyTables

/-! ## Spanning trees and leaf elimination -/

section SpanningTree

/-- Endpoints of an edge `e : Fin (r * c)` in `K_{r,c}`: `u` and `v` are the row and column
vertices of `e` (in either order). -/
def edgeEndpoints {r c : ℕ} (e : Fin (r * c)) : Sym2 (Fin (r + c)) :=
  s(rowVert (cellRow e), colVert (cellCol e))

theorem edgeEndpoints_injective {r c : ℕ} : Function.Injective (@edgeEndpoints r c) := by
  intro e₁ e₂ h
  simp only [edgeEndpoints, Sym2.eq_iff] at h
  rcases h with ⟨hr, hc⟩ | ⟨hbad, _⟩
  · have hr' := rowVert_injective hr
    have hc' := colVert_injective hc
    rw [← cell_cellRow_cellCol e₁, ← cell_cellRow_cellCol e₂, hr', hc']
  · exact (rowVert_ne_colVert _ _ hbad).elim

/-- The simple graph on `Fin (r + c)` with edge set `T ⊆ Fin (r * c)`. -/
def edgeGraph {r c : ℕ} (T : Finset (Fin (r * c))) : SimpleGraph (Fin (r + c)) where
  Adj u v := ∃ e ∈ T, (u = rowVert (cellRow e) ∧ v = colVert (cellCol e)) ∨
    (u = colVert (cellCol e) ∧ v = rowVert (cellRow e))
  symm := ⟨fun _ _ ⟨e, he, h⟩ => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun u ⟨e, _, h⟩ => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact rowVert_ne_colVert _ _ (h1.symm.trans h2)
    · exact rowVert_ne_colVert _ _ (h2.symm.trans h1)⟩

instance {r c : ℕ} (T : Finset (Fin (r * c))) : DecidableRel (edgeGraph T).Adj := by
  intro u v
  unfold edgeGraph
  infer_instance

/-- `T ⊆ Fin (r * c)` is a spanning tree of `K_{r,c}` if `edgeGraph T` is a tree. -/
def IsSpanningTree {r c : ℕ} (T : Finset (Fin (r * c))) : Prop :=
  (edgeGraph T).IsTree

theorem edgeFinset_edgeGraph {r c : ℕ} (T : Finset (Fin (r * c))) :
    (edgeGraph T).edgeFinset = T.image edgeEndpoints := by
  ext s
  induction s using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    simp only [Finset.mem_image, edgeGraph, edgeEndpoints, Sym2.eq_iff]
    constructor
    · rintro ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨e, he, Or.inl ⟨h1.symm, h2.symm⟩⟩
      · exact ⟨e, he, Or.inr ⟨h2.symm, h1.symm⟩⟩

theorem card_edgeFinset_edgeGraph {r c : ℕ} (T : Finset (Fin (r * c))) :
    (edgeGraph T).edgeFinset.card = T.card := by
  rw [edgeFinset_edgeGraph, Finset.card_image_of_injective T edgeEndpoints_injective]

theorem isSpanningTree_iff {r c : ℕ} (T : Finset (Fin (r * c))) :
    IsSpanningTree T ↔ (edgeGraph T).Connected ∧ T.card + 1 = r + c := by
  unfold IsSpanningTree
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have h1 : Nat.card ↑(edgeGraph T).edgeSet = T.card := by
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      card_edgeFinset_edgeGraph]
  have h2 : Nat.card (Fin (r + c)) = r + c := by simp
  rw [h1, h2]

theorem IsSpanningTree.card {r c : ℕ} {T : Finset (Fin (r * c))} (hT : IsSpanningTree T) :
    T.card + 1 = r + c :=
  ((isSpanningTree_iff T).1 hT).2

theorem IsSpanningTree.card_compl {r c : ℕ} (hr : 0 < r) (hc : 0 < c)
    {T : Finset (Fin (r * c))} (hT : IsSpanningTree T) :
    Tᶜ.card = (r - 1) * (c - 1) := by
  have hcard := hT.card
  have htot : T.card + Tᶜ.card = r * c := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hmul : (r - 1) * (c - 1) + (r + c - 1) = r * c := by
    cases r with
    | zero => omega
    | succ r' =>
      cases c with
      | zero => omega
      | succ c' =>
        simp only [Nat.add_sub_cancel]
        ring_nf
        omega
  omega

/-- Every column of `tableMat r c` sums to zero. -/
theorem sum_tableMat_col {R : Type*} [CommRing R] {r c : ℕ} (e : Fin (r * c)) :
    ∑ v : Fin (r + c), ((tableMat r c v e : ℤ) : R) = 0 := by
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have h1 : ∑ i : Fin r, ((tableMat r c (rowVert i) e : ℤ) : R) = 1 := by
    rw [Finset.sum_eq_single (cellRow e)]
    · simp [tableMat_rowVert]
    · intro i _ hi; simp [tableMat_rowVert, hi.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 : ∑ j : Fin c, ((tableMat r c (colVert j) e : ℤ) : R) = -1 := by
    rw [Finset.sum_eq_single (cellCol e)]
    · simp [tableMat_colVert]
    · intro j _ hj; simp [tableMat_colVert, hj.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  change (∑ i : Fin r, ((tableMat r c (rowVert i) e : ℤ) : R)) +
      (∑ j : Fin c, ((tableMat r c (colVert j) e : ℤ) : R)) = 0
  rw [h1, h2, add_neg_cancel]

/-- Every vector in the column space of `tableMat r c` has zero coordinate sum. -/
theorem sum_tableMat_mulVec {R : Type*} [CommRing R] {r c : ℕ} (x : Fin (r * c) → R) :
    ∑ v : Fin (r + c), ((tableMat r c).map (Int.cast : ℤ → R) *ᵥ x) v = 0 := by
  simp only [mulVec, dotProduct, Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [← Finset.sum_mul, sum_tableMat_col, zero_mul]

/-- The matrix entry `tableMat r c v e` is nonzero iff `v` is an endpoint of `e`, and in that case
its square is `1`. -/
theorem tableMat_entry_sq_eq_one {r c : ℕ} {v : Fin (r + c)} {e : Fin (r * c)}
    (hv : v = rowVert (cellRow e) ∨ v = colVert (cellCol e)) :
    tableMat r c v e * tableMat r c v e = 1 := by
  rcases hv with rfl | rfl
  · simp [tableMat_rowVert]
  · simp [tableMat_colVert]

theorem tableMat_entry_eq_zero_of_not_endpoint {r c : ℕ} {v : Fin (r + c)} {e : Fin (r * c)}
    (h1 : v ≠ rowVert (cellRow e)) (h2 : v ≠ colVert (cellCol e)) :
    tableMat r c v e = 0 := by
  simp [tableMat, directedIncidence, h1, h2]

/-- **Single-step leaf forcing**: if `u` is incident to a unique edge `e ∈ T` (a leaf of `T`),
then for any `x` supported on `T` solving `tableMat r c *ᵥ x = bal`, the value `x e` is uniquely
forced to be `(tableMat r c u e) * bal u`. -/
theorem leaf_forced_val {R : Type*} [CommRing R] {r c : ℕ} {T : Finset (Fin (r * c))}
    {u : Fin (r + c)} {e : Fin (r * c)} (_heT : e ∈ T)
    (hu_end : u = rowVert (cellRow e) ∨ u = colVert (cellCol e))
    (huniq : ∀ e' ∈ T, u = rowVert (cellRow e') ∨ u = colVert (cellCol e') → e' = e)
    {x : Fin (r * c) → R} (hsupp : ∀ e', e' ∉ T → x e' = 0)
    {bal : Fin (r + c) → R} (hbal : (tableMat r c).map (Int.cast : ℤ → R) *ᵥ x = bal) :
    x e = ((tableMat r c u e : ℤ) : R) * bal u := by
  have hu := congrFun hbal u
  simp only [mulVec, dotProduct, Matrix.map_apply] at hu
  rw [Finset.sum_eq_single e] at hu
  · have hsq : ((tableMat r c u e : ℤ) : R) * ((tableMat r c u e : ℤ) : R) = 1 := by
      rw [← Int.cast_mul, tableMat_entry_sq_eq_one hu_end, Int.cast_one]
    calc x e = 1 * x e := (one_mul _).symm
      _ = (((tableMat r c u e : ℤ) : R) * ((tableMat r c u e : ℤ) : R)) * x e := by rw [hsq]
      _ = ((tableMat r c u e : ℤ) : R) * (((tableMat r c u e : ℤ) : R) * x e) := by ring
      _ = ((tableMat r c u e : ℤ) : R) * bal u := by rw [hu]
  · intro e' _ he'
    by_cases hmem : e' ∈ T
    · have hnot : ¬(u = rowVert (cellRow e') ∨ u = colVert (cellCol e')) := fun h =>
        he' (huniq e' hmem h)
      push Not at hnot
      rw [tableMat_entry_eq_zero_of_not_endpoint hnot.1 hnot.2]
      simp
    · rw [hsupp e' hmem, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- A subtree `(U, T)`: all edges of `T` lie inside `U` and the induced graph on `U` is a tree. -/
private def TreeOn {r c : ℕ} (U : Finset (Fin (r + c))) (T : Finset (Fin (r * c))) : Prop :=
  (∀ e ∈ T, rowVert (cellRow e) ∈ U ∧ colVert (cellCol e) ∈ U) ∧
    ((edgeGraph T).induce (U : Set (Fin (r + c)))).IsTree

private theorem card_edgeFinset_induce {r c : ℕ} {U : Finset (Fin (r + c))}
    {T : Finset (Fin (r * c))}
    (hsub : ∀ e ∈ T, rowVert (cellRow e) ∈ U ∧ colVert (cellCol e) ∈ U) :
    Nat.card ↑((edgeGraph T).induce (U : Set (Fin (r + c)))).edgeSet = T.card := by
  classical
  let G := (edgeGraph T).induce (U : Set (Fin (r + c)))
  have himg : G.edgeFinset =
      T.attach.image (fun e => s((⟨rowVert (cellRow e.1), (hsub e.1 e.2).1⟩ : U),
        (⟨colVert (cellCol e.1), (hsub e.1 e.2).2⟩ : U))) := by
    ext s
    induction s using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Sym2.eq_iff, G,
        SimpleGraph.induce_adj, edgeGraph, Subtype.ext_iff]
      constructor
      · rintro ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨e, he, Or.inl ⟨h1.symm, h2.symm⟩⟩
        · exact ⟨e, he, Or.inr ⟨h2.symm, h1.symm⟩⟩
      · rintro ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨e, he, Or.inl ⟨h1.symm, h2.symm⟩⟩
        · exact ⟨e, he, Or.inr ⟨h2.symm, h1.symm⟩⟩
  have hinj : Function.Injective (fun e : {x // x ∈ T} =>
      s((⟨rowVert (cellRow e.1), (hsub e.1 e.2).1⟩ : U),
        (⟨colVert (cellCol e.1), (hsub e.1 e.2).2⟩ : U))) := by
    intro e₁ e₂ h
    simp only [Sym2.eq_iff, Subtype.ext_iff] at h
    apply Subtype.ext
    rcases h with ⟨h1, h2⟩ | ⟨hbad, _⟩
    · rw [← cell_cellRow_cellCol e₁.1, ← cell_cellRow_cellCol e₂.1,
        rowVert_injective h1, colVert_injective h2]
    · exact (rowVert_ne_colVert _ _ hbad).elim
  rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, himg,
    Finset.card_image_of_injective _ hinj, Finset.card_attach]

/-- Removing a degree-1 vertex from a connected finite graph leaves a connected graph. -/
private theorem connected_erase_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {u : V} (hdeg : G.degree u = 1) (hne : Nonempty {v : V // v ≠ u}) :
    (G.induce {v : V | v ≠ u}).Connected := by
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨p⟩ := hconn a.1 b.1
  let q := p.toPath
  have hu_not : u ∉ q.1.support := by
    intro hu
    have hnodup := q.2.support_nodup
    set p₁ := q.1.takeUntil u hu
    set p₂ := q.1.dropUntil u hu
    have hp₁_ne : ¬p₁.Nil := by
      intro hnil
      exact a.2 (SimpleGraph.Walk.Nil.eq hnil)
    have hp₂_ne : ¬p₂.Nil := by
      intro hnil
      exact b.2 (SimpleGraph.Walk.Nil.eq hnil).symm
    have hrev_ne : ¬p₁.reverse.Nil := by
      simpa using hp₁_ne
    let w₁ : V := p₁.reverse.snd
    let w₂ : V := p₂.snd
    have hadj₁ : G.Adj u w₁ := p₁.reverse.adj_snd hrev_ne
    have hadj₂ : G.Adj u w₂ := p₂.adj_snd hp₂_ne
    have walk_snd_mem : ∀ {x y : V} (w : G.Walk x y), ¬w.Nil → w.snd ∈ w.support.tail := by
      intro x y w
      cases w with
      | nil => intro h; exact (h SimpleGraph.Walk.Nil.nil).elim
      | cons _ rest => intro _; simp [SimpleGraph.Walk.start_mem_support]
    have hw₁_mem : w₁ ∈ p₁.support := by
      have hmem : w₁ ∈ p₁.reverse.support := List.mem_of_mem_tail (walk_snd_mem p₁.reverse hrev_ne)
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
    have hw₂_mem : w₂ ∈ p₂.support.tail := walk_snd_mem p₂ hp₂_ne
    have hspec : q.1.support = p₁.support ++ p₂.support.tail := by
      have hcat := SimpleGraph.Walk.take_spec q.1 hu
      have hsup := congrArg SimpleGraph.Walk.support hcat
      rw [SimpleGraph.Walk.support_append] at hsup
      exact hsup.symm
    have hne_w : w₁ ≠ w₂ := by
      rw [hspec] at hnodup
      have hdisj := (List.nodup_append.1 hnodup).2.2
      exact hdisj w₁ hw₁_mem w₂ hw₂_mem
    have hcard : 2 ≤ (G.neighborFinset u).card := by
      have hsub : ({w₁, w₂} : Finset V) ⊆ G.neighborFinset u := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (G.mem_neighborFinset u w₁).2 hadj₁
        · exact (G.mem_neighborFinset u w₂).2 hadj₂
      calc 2 = ({w₁, w₂} : Finset V).card := (Finset.card_pair hne_w).symm
        _ ≤ (G.neighborFinset u).card := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
    omega
  -- Lift `q.1` into `G.induce {v | v ≠ u}`.
  have hlift : ∀ {x y : V} (w : G.Walk x y), (∀ z ∈ w.support, z ≠ u) →
      (hx : x ≠ u) → (hy : y ≠ u) →
      (G.induce {v : V | v ≠ u}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y w
    induction w with
    | nil =>
      intro _ hx hy
      exact SimpleGraph.Reachable.refl _
    | @cons x y z hadj rest ih =>
      intro hmem hx hz
      have hy : y ≠ u := hmem y (by simp [SimpleGraph.Walk.start_mem_support])
      have hstep : (G.induce {v : V | v ≠ u}).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
      have hrest := ih (fun v hv => hmem v (by simp [hv])) hy hz
      exact hstep.reachable.trans hrest
  exact hlift q.1 (fun z hz hzu => hu_not (hzu ▸ hz)) a.2 b.2

/-- **Leaf elimination (existence and uniqueness)**: on any subtree `(U, T)` and any balance vector
`bal` supported on `U` with `∑ v ∈ U, bal v = 0`, there is a unique vector `x` supported on `T`
solving `tableMat r c *ᵥ x = bal` (over any commutative ring `R`, in particular `ℤ` and `ℚ`). -/
private theorem leafElim_subtree {R : Type*} [CommRing R] {r c : ℕ} :
    ∀ n : ℕ, ∀ (U : Finset (Fin (r + c))) (T : Finset (Fin (r * c))),
      U.card = n → TreeOn U T →
      ∀ bal : Fin (r + c) → R,
        (∀ v, v ∉ U → bal v = 0) →
        ∑ v ∈ U, bal v = 0 →
        ∃! x : Fin (r * c) → R,
          (∀ e, e ∉ T → x e = 0) ∧ (tableMat r c).map (Int.cast : ℤ → R) *ᵥ x = bal := by
  intro n
  induction n with
  | zero =>
    intro U T hU hTree
    have hempty : U = ∅ := Finset.card_eq_zero.1 hU
    have hnonempty : Nonempty (U : Set (Fin (r + c))) :=
      (SimpleGraph.isTree_iff_connected_and_card.1 hTree.2).1.nonempty
    obtain ⟨⟨v, hv⟩⟩ := hnonempty
    rw [hempty] at hv
    simp at hv
  | succ n ih =>
    intro U T hU hTree bal hbal_supp hbal_sum
    cases n with
    | zero =>
      -- Single vertex `U = {v₀}`, so `T = ∅` and `bal = 0`.
      obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.1 hU
      have hTempty : T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨h1, h2⟩ := hTree.1 e he
        simp only [Finset.mem_singleton] at h1 h2
        exact rowVert_ne_colVert _ _ (h1.trans h2.symm)
      subst hTempty
      have hbal0 : bal = 0 := by
        funext v
        by_cases hv : v = v₀
        · subst hv; simpa using hbal_sum
        · exact hbal_supp v (by simp [hv])
      refine ⟨0, ⟨fun _ _ => rfl, ?_⟩, fun y hy => ?_⟩
      · simp [hbal0]
      · funext e; exact hy.1 e (by simp)
    | succ m =>
      classical
      let G := (edgeGraph T).induce (U : Set (Fin (r + c)))
      have hnt : Nontrivial (U : Set (Fin (r + c))) := by
        rw [← Fintype.one_lt_card_iff_nontrivial]
        have hcardU : Fintype.card (U : Set (Fin (r + c))) = U.card := Fintype.card_coe U
        omega
      obtain ⟨u, hdeg⟩ := hTree.2.exists_vert_degree_one_of_nontrivial
      -- Extract the unique neighbor `w` of `u` in `G` and the unique edge `e ∈ T` incident to `u`.
      have hcard_nb : (G.neighborFinset u).card = 1 := by
        rwa [SimpleGraph.card_neighborFinset_eq_degree]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.1 hcard_nb
      have huw_adj : G.Adj u w := (G.mem_neighborFinset u w).1 (hw_eq ▸ Finset.mem_singleton_self w)
      have ⟨e, heT, he_end⟩ := huw_adj
      have hu_end : u.1 = rowVert (cellRow e) ∨ u.1 = colVert (cellCol e) := by
        rcases he_end with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr h1
      have huniq_e : ∀ e' ∈ T, u.1 = rowVert (cellRow e') ∨ u.1 = colVert (cellCol e') → e' = e := by
        intro e' he'T hu'
        -- The other endpoint of `e'` is a neighbor of `u` in `G`, hence must equal `w`.
        rcases hu' with h1 | h1
        · let w' : U := ⟨colVert (cellCol e'), (hTree.1 e' he'T).2⟩
          have hadj' : G.Adj u w' := ⟨e', he'T, Or.inl ⟨h1, rfl⟩⟩
          have hw'_eq : w' = w := by
            have := (G.mem_neighborFinset u w').2 hadj'
            rw [hw_eq, Finset.mem_singleton] at this
            exact this
          have hcol : colVert (cellCol e') = w.1 := congrArg Subtype.val hw'_eq
          rcases he_end with ⟨hr, hc⟩ | ⟨hbad, _⟩
          · rw [← cell_cellRow_cellCol e', ← cell_cellRow_cellCol e,
              rowVert_injective (h1.symm.trans hr), colVert_injective (hcol.trans hc)]
          · exact (rowVert_ne_colVert _ _ (h1.symm.trans hbad)).elim
        · let w' : U := ⟨rowVert (cellRow e'), (hTree.1 e' he'T).1⟩
          have hadj' : G.Adj u w' := ⟨e', he'T, Or.inr ⟨h1, rfl⟩⟩
          have hw'_eq : w' = w := by
            have := (G.mem_neighborFinset u w').2 hadj'
            rw [hw_eq, Finset.mem_singleton] at this
            exact this
          have hrow : rowVert (cellRow e') = w.1 := congrArg Subtype.val hw'_eq
          rcases he_end with ⟨hbad, _⟩ | ⟨hc, hr⟩
          · exact (rowVert_ne_colVert _ _ (hbad.symm.trans h1)).elim
          · rw [← cell_cellRow_cellCol e', ← cell_cellRow_cellCol e,
              rowVert_injective (hrow.trans hr), colVert_injective (h1.symm.trans hc)]
      -- Remove leaf `u` and edge `e`.
      let U' := U.erase u.1
      let T' := T.erase e
      have hU'card : U'.card = m + 1 := by
        rw [Finset.card_erase_of_mem u.2, hU]; omega
      have hsub' : ∀ e' ∈ T', rowVert (cellRow e') ∈ U' ∧ colVert (cellCol e') ∈ U' := by
        intro e' he'
        have he'T : e' ∈ T := Finset.mem_of_mem_erase he'
        have he'ne : e' ≠ e := Finset.ne_of_mem_erase he'
        have h1 : rowVert (cellRow e') ≠ u.1 := fun h =>
          he'ne (huniq_e e' he'T (Or.inl h.symm))
        have h2 : colVert (cellCol e') ≠ u.1 := fun h =>
          he'ne (huniq_e e' he'T (Or.inr h.symm))
        exact ⟨Finset.mem_erase.2 ⟨h1, (hTree.1 e' he'T).1⟩,
          Finset.mem_erase.2 ⟨h2, (hTree.1 e' he'T).2⟩⟩
      have hTree' : TreeOn U' T' := by
        refine ⟨hsub', ?_⟩
        rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨?_, ?_⟩
        · -- `edgeGraph T'` induced on `U'` is isomorphic to `G` induced on `{v : U | v ≠ u}`.
          have hne_u : Nonempty {v : U // v ≠ u} := ⟨⟨w, (G.ne_of_adj huw_adj).symm⟩⟩
          have hconn_er := connected_erase_leaf
            (SimpleGraph.isTree_iff_connected_and_card.1 hTree.2).1 hdeg hne_u
          let φ : (G.induce {v : U | v ≠ u}) ≃g
              ((edgeGraph T').induce (U' : Set (Fin (r + c)))) :=
            { toFun := fun v => ⟨v.1.1, Finset.mem_erase.2 ⟨fun h => v.2 (Subtype.ext h), v.1.2⟩⟩
              invFun := fun v => ⟨⟨v.1, Finset.mem_of_mem_erase v.2⟩,
                fun h => (Finset.ne_of_mem_erase v.2) (congrArg Subtype.val h)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := by
                intro a b
                simp only [SimpleGraph.induce_adj, edgeGraph, G, Finset.mem_erase, T']
                constructor
                · rintro ⟨e', ⟨_, he'T⟩, h⟩
                  exact ⟨e', he'T, h⟩
                · rintro ⟨e', he'T, h⟩
                  refine ⟨e', ⟨fun heq => ?_, he'T⟩, h⟩
                  subst heq
                  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · rcases he_end with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact a.2 (Subtype.ext (ha.trans h1.symm))
                    · exact b.2 (Subtype.ext (hb.trans h1.symm))
                  · rcases he_end with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact b.2 (Subtype.ext (hb.trans h1.symm))
                    · exact a.2 (Subtype.ext (ha.trans h1.symm)) }
          exact hconn_er.map φ.toHom (by exact φ.surjective)
        · rw [card_edgeFinset_induce hsub']
          have hTcard : T.card + 1 = U.card := by
            have hc := (SimpleGraph.isTree_iff_connected_and_card.1 hTree.2).2
            rw [card_edgeFinset_induce hTree.1] at hc
            simpa using hc
          have hT'card : T'.card = T.card - 1 := Finset.card_erase_of_mem heT
          have hU'c : Nat.card (U' : Set (Fin (r + c))) = U'.card := by simp
          rw [hU'c, hT'card, hU'card]
          omega
      -- Forced value on `e` and reduced balance `bal'`.
      let val : R := ((tableMat r c u.1 e : ℤ) : R) * bal u.1
      let bal' : Fin (r + c) → R :=
        bal - (tableMat r c).map (Int.cast : ℤ → R) *ᵥ Pi.single e val
      have hbal'_supp : ∀ v, v ∉ U' → bal' v = 0 := by
        intro v hv
        have hsing : ((tableMat r c).map (Int.cast : ℤ → R) *ᵥ Pi.single e val) v =
            ((tableMat r c v e : ℤ) : R) * val := by
          simp only [mulVec, dotProduct, Matrix.map_apply]
          rw [Finset.sum_eq_single e]
          · simp
          · intro e' _ he'; simp [Pi.single_eq_of_ne he']
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp only [bal', Pi.sub_apply, hsing]
        by_cases hvu : v = u.1
        · subst hvu
          have hsq : ((tableMat r c u.1 e : ℤ) : R) * ((tableMat r c u.1 e : ℤ) : R) = 1 := by
            rw [← Int.cast_mul, tableMat_entry_sq_eq_one hu_end, Int.cast_one]
          dsimp only [val]
          have hmul : ((tableMat r c u.1 e : ℤ) : R) *
              (((tableMat r c u.1 e : ℤ) : R) * bal u.1) = bal u.1 := by
            calc ((tableMat r c u.1 e : ℤ) : R) * (((tableMat r c u.1 e : ℤ) : R) * bal u.1)
                = (((tableMat r c u.1 e : ℤ) : R) * ((tableMat r c u.1 e : ℤ) : R)) * bal u.1 :=
                  by ring
              _ = bal u.1 := by rw [hsq, one_mul]
          rw [hmul, sub_self]
        · have hvU : v ∉ U := fun hmem => hv (Finset.mem_erase.2 ⟨hvu, hmem⟩)
          rw [hbal_supp v hvU]
          have h1 : v ≠ rowVert (cellRow e) := fun h => hvU (h ▸ (hTree.1 e heT).1)
          have h2 : v ≠ colVert (cellCol e) := fun h => hvU (h ▸ (hTree.1 e heT).2)
          rw [tableMat_entry_eq_zero_of_not_endpoint h1 h2]
          simp
      have hbal'_sum : ∑ v ∈ U', bal' v = 0 := by
        have h1 : ∑ v ∈ U', bal' v = ∑ v : Fin (r + c), bal' v :=
          Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hbal'_supp v hv
        rw [h1]
        simp only [bal', Pi.sub_apply, Finset.sum_sub_distrib, sum_tableMat_mulVec, sub_zero]
        rw [← Finset.sum_subset (Finset.subset_univ U) (fun v _ hv => hbal_supp v hv)]
        exact hbal_sum
      obtain ⟨x', ⟨hx'_supp, hx'_sol⟩, hx'_uniq⟩ :=
        ih U' T' hU'card hTree' bal' hbal'_supp hbal'_sum
      refine ⟨x' + Pi.single e val, ⟨?_, ?_⟩, ?_⟩
      · intro e' he'
        simp only [Pi.add_apply]
        have he'ne : e' ≠ e := fun h => he' (h ▸ heT)
        rw [hx'_supp e' (by simp [T', he', he'ne]), Pi.single_eq_of_ne he'ne, add_zero]
      · rw [mulVec_add, hx'_sol]
        simp [bal']
      · intro y ⟨hy_supp, hy_sol⟩
        have hye : y e = val := leaf_forced_val heT hu_end huniq_e hy_supp hy_sol
        have hy' : y - Pi.single e val = x' := by
          refine hx'_uniq (y - Pi.single e val) ⟨?_, ?_⟩
          · intro e' he'
            simp only [Pi.sub_apply]
            by_cases heq : e' = e
            · subst heq; simp [hye]
            · have he'T : e' ∉ T := fun h => he' (Finset.mem_erase.2 ⟨heq, h⟩)
              rw [hy_supp e' he'T, Pi.single_eq_of_ne heq, sub_zero]
          · rw [mulVec_sub, hy_sol]
        funext e'
        have := congrFun hy' e'
        simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
        linear_combination this

/-- **Uniqueness and existence of leaf elimination on a spanning tree**: for any spanning tree `T`
and any zero-sum vertex balance `bal : Fin (r + c) → R`, there is a unique `x` supported on `T`
with `tableMat r c *ᵥ x = bal`. -/
theorem leafElim_exists_unique {R : Type*} [CommRing R] {r c : ℕ} {T : Finset (Fin (r * c))}
    (hT : IsSpanningTree T) (bal : Fin (r + c) → R) (hsum : ∑ v, bal v = 0) :
    ∃! x : Fin (r * c) → R,
      (∀ e, e ∉ T → x e = 0) ∧ (tableMat r c).map (Int.cast : ℤ → R) *ᵥ x = bal := by
  have hTree : TreeOn Finset.univ T := by
    refine ⟨fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    let φ : edgeGraph T ≃g (edgeGraph T).induce ((Finset.univ : Finset (Fin (r + c))) : Set (Fin (r + c))) :=
      { toFun := fun v => ⟨v, Finset.mem_coe.2 (Finset.mem_univ v)⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨((isSpanningTree_iff T).1 hT).1.map φ.toHom φ.surjective, ?_⟩
    rw [card_edgeFinset_induce (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)]
    simpa using hT.card
  exact leafElim_subtree (Finset.univ.card) Finset.univ T rfl hTree bal
    (fun v hv => (hv (Finset.mem_univ v)).elim) hsum

/-- **Uniqueness of leaf elimination**: two solutions supported on a spanning tree `T` with the
same vertex balances are equal. -/
theorem leafElim_unique {R : Type*} [CommRing R] {r c : ℕ} {T : Finset (Fin (r * c))}
    (hT : IsSpanningTree T) {x₁ x₂ : Fin (r * c) → R}
    (h₁ : ∀ e, e ∉ T → x₁ e = 0) (h₂ : ∀ e, e ∉ T → x₂ e = 0)
    (heq : (tableMat r c).map (Int.cast : ℤ → R) *ᵥ x₁ =
      (tableMat r c).map (Int.cast : ℤ → R) *ᵥ x₂) : x₁ = x₂ := by
  obtain ⟨x, _, huniq⟩ := leafElim_exists_unique hT
    ((tableMat r c).map (Int.cast : ℤ → R) *ᵥ x₁) (sum_tableMat_mulVec x₁)
  exact (huniq x₁ ⟨h₁, rfl⟩).trans (huniq x₂ ⟨h₂, heq.symm⟩).symm

/-- **Unique integral completion from off-tree entries**: given a spanning tree `T`, integer
balances `bal` with zero sum, and arbitrary integer values `y` on the off-tree edges `Tᶜ`, there is
a unique integer vector `x` agreeing with `y` outside `T` and satisfying `tableMat r c *ᵥ x = bal`. -/
theorem tree_complete_exists_unique {r c : ℕ} {T : Finset (Fin (r * c))} (hT : IsSpanningTree T)
    (bal : Fin (r + c) → ℤ) (hsum : ∑ v, bal v = 0) (y : Fin (r * c) → ℤ) :
    ∃! x : Fin (r * c) → ℤ,
      (∀ e, e ∉ T → x e = y e) ∧ tableMat r c *ᵥ x = bal := by
  let yOff : Fin (r * c) → ℤ := fun e => if e ∈ T then 0 else y e
  have hmap : (tableMat r c).map (Int.cast : ℤ → ℤ) = tableMat r c := by ext a b; simp
  have hsum' : ∑ v, (bal - tableMat r c *ᵥ yOff) v = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum, zero_sub, neg_eq_zero]
    simpa [hmap] using sum_tableMat_mulVec (R := ℤ) yOff
  obtain ⟨z, ⟨hz_supp, hz_sol⟩, hz_uniq⟩ :=
    leafElim_exists_unique (R := ℤ) hT (bal - tableMat r c *ᵥ yOff) hsum'
  rw [hmap] at hz_sol
  refine ⟨z + yOff, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    simp [hz_supp e he, yOff, he]
  · rw [mulVec_add, hz_sol, sub_add_cancel]
  · intro x ⟨hx_off, hx_sol⟩
    have hzx : x - yOff = z := by
      refine hz_uniq (x - yOff) ⟨?_, ?_⟩
      · intro e he
        simp [hx_off e he, yOff, he]
      · rw [hmap, mulVec_sub, hx_sol]
    funext e
    have := congrFun hzx e
    simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
    omega

/-- The unique tree-supported solution over `ℚ` to `tableMat r c *ᵥ x = bal` when `∑ bal = 0`. -/
noncomputable def treeSolve {r c : ℕ} {T : Finset (Fin (r * c))} (hT : IsSpanningTree T)
    (bal : Fin (r + c) → ℚ) (hsum : ∑ v, bal v = 0) : Fin (r * c) → ℚ :=
  (leafElim_exists_unique (R := ℚ) hT bal hsum).choose

theorem treeSolve_supp {r c : ℕ} {T : Finset (Fin (r * c))} (hT : IsSpanningTree T)
    (bal : Fin (r + c) → ℚ) (hsum : ∑ v, bal v = 0) {e : Fin (r * c)} (he : e ∉ T) :
    treeSolve hT bal hsum e = 0 :=
  (leafElim_exists_unique (R := ℚ) hT bal hsum).choose_spec.1.1 e he

theorem treeSolve_mulVec {r c : ℕ} {T : Finset (Fin (r * c))} (hT : IsSpanningTree T)
    (bal : Fin (r + c) → ℚ) (hsum : ∑ v, bal v = 0) :
    cmat ℚ (tableMat r c) *ᵥ treeSolve hT bal hsum = bal :=
  (leafElim_exists_unique (R := ℚ) hT bal hsum).choose_spec.1.2

theorem treeSolve_unique {r c : ℕ} {T : Finset (Fin (r * c))} (hT : IsSpanningTree T)
    {bal : Fin (r + c) → ℚ} (hsum : ∑ v, bal v = 0) {x : Fin (r * c) → ℚ}
    (hsupp : ∀ e, e ∉ T → x e = 0) (hsol : cmat ℚ (tableMat r c) *ᵥ x = bal) :
    x = treeSolve hT bal hsum :=
  (leafElim_exists_unique (R := ℚ) hT bal hsum).choose_spec.2 x ⟨hsupp, hsol⟩

theorem sum_cmat_mulVec {r c : ℕ} (x : Fin (r * c) → ℚ) :
    ∑ v : Fin (r + c), (cmat ℚ (tableMat r c) *ᵥ x) v = 0 :=
  sum_tableMat_mulVec x

/-- **Recovery map induced by a spanning tree `T`**: for any injective enumeration `sel : Fin d → Fin (r * c)`
whose range is `Tᶜ`, leaf elimination yields a `Recovery (cmat ℚ (tableMat r c)) sel`. -/
noncomputable def treeRecovery {r c d : ℕ} {T : Finset (Fin (r * c))} (hT : IsSpanningTree T)
    (sel : Fin d → Fin (r * c)) (hinj : Function.Injective sel)
    (hrange : ∀ e, e ∉ T ↔ ∃ t : Fin d, sel t = e) :
    Recovery (cmat ℚ (tableMat r c)) sel := by
  have hneV : Nonempty (Fin (r + c)) := ((isSpanningTree_iff T).1 hT).1.nonempty
  let v₀ : Fin (r + c) := Classical.arbitrary (Fin (r + c))
  -- Project any `g : Fin (r + c) → ℚ` onto `{g' | ∑ v, g' v = 0}` linearly.
  let proj : (Fin (r + c) → ℚ) → (Fin (r + c) → ℚ) :=
    fun g v => if v = v₀ then -∑ w ∈ Finset.univ.erase v₀, g w else g v
  have hproj_sum : ∀ g, ∑ v, proj g v = 0 := by
    intro g
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
    have hrest : ∑ w ∈ Finset.univ.erase v₀, proj g w = ∑ w ∈ Finset.univ.erase v₀, g w :=
      Finset.sum_congr rfl fun w hw => by simp [proj, Finset.ne_of_mem_erase hw]
    rw [hrest]
    simp [proj]
  have hproj_eq : ∀ g, ∑ v, g v = 0 → proj g = g := by
    intro g hg
    funext v
    by_cases hv : v = v₀
    · subst hv
      simp only [proj, ite_true]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)] at hg
      linarith
    · simp [proj, hv]
  let baseFun : (Fin (r + c) → ℚ) → (Fin (r * c) → ℚ) :=
    fun g => treeSolve hT (proj g) (hproj_sum g)
  have hbase_lin : ∀ (a b : ℚ) (g₁ g₂ : Fin (r + c) → ℚ),
      baseFun (a • g₁ + b • g₂) = a • baseFun g₁ + b • baseFun g₂ := by
    intro a b g₁ g₂
    symm
    refine treeSolve_unique hT (hproj_sum _) ?_ ?_
    · intro e he
      simp [baseFun, treeSolve_supp hT _ _ he]
    · rw [mulVec_add, mulVec_smul, mulVec_smul, treeSolve_mulVec, treeSolve_mulVec]
      funext v
      by_cases hv : v = v₀
      · subst hv
        simp only [proj, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        ring
      · simp [proj, hv]
  let baseMat : Matrix (Fin (r * c)) (Fin (r + c)) ℚ :=
    Matrix.of fun e v => baseFun (Pi.single v 1) e
  have hbaseMat_mulVec : ∀ g, baseMat *ᵥ g = baseFun g := by
    intro g
    let L : (Fin (r + c) → ℚ) →ₗ[ℚ] (Fin (r * c) → ℚ) :=
      { toFun := baseFun
        map_add' := fun g₁ g₂ => by simpa using hbase_lin 1 1 g₁ g₂
        map_smul' := fun a g => by simpa using hbase_lin a 0 g 0 }
    have hL : baseMat = LinearMap.toMatrix' L := by
      ext e v; simp [baseMat, LinearMap.toMatrix'_apply, L]
    rw [hL, LinearMap.toMatrix'_mulVec]
    rfl
  let extY : (Fin d → ℚ) → (Fin (r * c) → ℚ) := fun y e =>
    if h : ∃ t : Fin d, sel t = e then y h.choose else 0
  have hextY_sel : ∀ y t, extY y (sel t) = y t := by
    intro y t
    have hex : ∃ t' : Fin d, sel t' = sel t := ⟨t, rfl⟩
    simp only [extY, dite_eq_left hex]
    congr 1
    exact hinj hex.choose_spec
  have hextY_tree : ∀ y e, e ∈ T → extY y e = 0 := by
    intro y e he
    have hno : ¬∃ t : Fin d, sel t = e := fun h => ((hrange e).2 h) he
    simp [extY, hno]
  let coefFun : (Fin d → ℚ) → (Fin (r * c) → ℚ) := fun y =>
    extY y - treeSolve hT (cmat ℚ (tableMat r c) *ᵥ extY y) (sum_cmat_mulVec _)
  have hcoef_lin : ∀ (a b : ℚ) (y₁ y₂ : Fin d → ℚ),
      coefFun (a • y₁ + b • y₂) = a • coefFun y₁ + b • coefFun y₂ := by
    intro a b y₁ y₂
    have hext_lin : extY (a • y₁ + b • y₂) = a • extY y₁ + b • extY y₂ := by
      funext e
      by_cases h : ∃ t : Fin d, sel t = e
      · obtain ⟨t, rfl⟩ := h
        simp [hextY_sel]
      · simp [extY, h]
    have hts : treeSolve hT (cmat ℚ (tableMat r c) *ᵥ extY (a • y₁ + b • y₂))
        (sum_cmat_mulVec _) =
        a • treeSolve hT (cmat ℚ (tableMat r c) *ᵥ extY y₁) (sum_cmat_mulVec _) +
        b • treeSolve hT (cmat ℚ (tableMat r c) *ᵥ extY y₂) (sum_cmat_mulVec _) := by
      symm
      refine treeSolve_unique hT (sum_cmat_mulVec _) ?_ ?_
      · intro e he
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          treeSolve_supp hT _ _ he, mul_zero, add_zero]
      · rw [mulVec_add, mulVec_smul, mulVec_smul, treeSolve_mulVec, treeSolve_mulVec,
          hext_lin, mulVec_add, mulVec_smul, mulVec_smul]
    simp only [coefFun, hext_lin, hts]
    funext e; simp; ring
  let coefMat : Matrix (Fin (r * c)) (Fin d) ℚ :=
    Matrix.of fun e t => coefFun (Pi.single t 1) e
  have hcoefMat_mulVec : ∀ y, coefMat *ᵥ y = coefFun y := by
    intro y
    let L : (Fin d → ℚ) →ₗ[ℚ] (Fin (r * c) → ℚ) :=
      { toFun := coefFun
        map_add' := fun y₁ y₂ => by simpa using hcoef_lin 1 1 y₁ y₂
        map_smul' := fun a y => by simpa using hcoef_lin a 0 y 0 }
    have hL : coefMat = LinearMap.toMatrix' L := by
      ext e t; simp [coefMat, LinearMap.toMatrix'_apply, L]
    rw [hL, LinearMap.toMatrix'_mulVec]
    rfl
  refine
    { base := baseMat
      coef := coefMat
      base_mul_add := matrix_ext_mulVec fun x => ?_
      mul_coef := matrix_ext_mulVec fun y => ?_
      selMat_mul_coef := matrix_ext_mulVec fun y => ?_ }
  · rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, one_mulVec, selMat_mulVec,
      hbaseMat_mulVec, hcoefMat_mulVec]
    have hprojG : proj (cmat ℚ (tableMat r c) *ᵥ x) = cmat ℚ (tableMat r c) *ᵥ x :=
      hproj_eq _ (sum_cmat_mulVec x)
    have hsum_ts : treeSolve hT (proj (cmat ℚ (tableMat r c) *ᵥ x)) (hproj_sum _) =
        (x - extY (x ∘ sel)) +
          treeSolve hT (cmat ℚ (tableMat r c) *ᵥ extY (x ∘ sel)) (sum_cmat_mulVec _) := by
      symm
      refine treeSolve_unique hT (hproj_sum _) ?_ ?_
      · intro e he
        obtain ⟨t, rfl⟩ := (hrange e).1 he
        simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply,
          hextY_sel, sub_self, treeSolve_supp hT _ _ he, add_zero]
      · rw [mulVec_add, treeSolve_mulVec, mulVec_sub, sub_add_cancel, hprojG]
    simp only [baseFun, coefFun, hsum_ts]
    funext e; simp
  · rw [← mulVec_mulVec, hcoefMat_mulVec, zero_mulVec]
    simp only [coefFun, mulVec_sub, treeSolve_mulVec, sub_self]
  · rw [← mulVec_mulVec, selMat_mulVec, hcoefMat_mulVec, one_mulVec]
    funext t
    have hnot : sel t ∉ T := (hrange (sel t)).2 ⟨t, rfl⟩
    simp only [Function.comp_apply, coefFun, Pi.sub_apply, hextY_sel,
      treeSolve_supp hT _ _ hnot, sub_zero]

/-- A canonical spanning tree of `K_{r,c}` when `0 < r` and `0 < c`: row 0 and column 0. -/
def starSpanningTree {r c : ℕ} (hr : 0 < r) (hc : 0 < c) : Finset (Fin (r * c)) :=
  Finset.univ.filter fun e => cellRow e = ⟨0, hr⟩ ∨ cellCol e = ⟨0, hc⟩

theorem isSpanningTree_star {r c : ℕ} (hr : 0 < r) (hc : 0 < c) :
    IsSpanningTree (starSpanningTree hr hc) := by
  rw [isSpanningTree_iff]
  let i0 : Fin r := ⟨0, hr⟩
  let j0 : Fin c := ⟨0, hc⟩
  refine ⟨?_, ?_⟩
  · -- Connected: every vertex reaches `rowVert i0` in at most 2 steps.
    have hreach : ∀ v : Fin (r + c), (edgeGraph (starSpanningTree hr hc)).Reachable v (rowVert i0) := by
      intro v
      rcases finSumFinEquiv.surjective v with ⟨i | j, rfl⟩
      · have h1 : (edgeGraph (starSpanningTree hr hc)).Adj (rowVert i) (colVert j0) :=
          ⟨cell i j0, by simp [starSpanningTree, j0], Or.inl ⟨by simp, by simp⟩⟩
        have h2 : (edgeGraph (starSpanningTree hr hc)).Adj (colVert j0) (rowVert i0) :=
          ⟨cell i0 j0, by simp [starSpanningTree, i0], Or.inr ⟨by simp, by simp⟩⟩
        exact h1.reachable.trans h2.reachable
      · have h1 : (edgeGraph (starSpanningTree hr hc)).Adj (colVert j) (rowVert i0) :=
          ⟨cell i0 j, by simp [starSpanningTree, i0], Or.inr ⟨by simp, by simp⟩⟩
        exact h1.reachable
    have : Nonempty (Fin (r + c)) := ⟨rowVert i0⟩
    refine SimpleGraph.Connected.mk fun u v => (hreach u).trans (hreach v).symm
  · -- Cardinality: `r + c - 1`.
    have hcard : (starSpanningTree hr hc).card =
        (Finset.univ.filter fun p : Fin r × Fin c => p.1 = i0 ∨ p.2 = j0).card := by
      refine Finset.card_bij (fun e _ => finProdFinEquiv.symm e) ?_ ?_ ?_
      · intro e he
        simp only [starSpanningTree, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact he
      · intro e₁ _ e₂ _ h; exact finProdFinEquiv.symm.injective h
      · intro p hp
        refine ⟨cell p.1 p.2, ?_, by simp [cell]⟩
        simp only [starSpanningTree, Finset.mem_filter, Finset.mem_univ, true_and,
          cellRow_cell, cellCol_cell] at hp ⊢
        exact hp
    rw [hcard]
    have hsplit : (Finset.univ.filter fun p : Fin r × Fin c => p.1 = i0 ∨ p.2 = j0) =
        (Finset.univ.image fun j : Fin c => (i0, j)) ∪
          (Finset.univ.image fun i : Fin r => (i, j0)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
        Prod.mk.injEq, exists_eq_right, exists_eq_left]
      tauto
    have hinter : (Finset.univ.image fun j : Fin c => (i0, j)) ∩
        (Finset.univ.image fun i : Fin r => (i, j0)) = {(i0, j0)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
        exists_eq_right, exists_eq_left, Finset.mem_singleton]
      tauto
    have hu := Finset.card_union_add_card_inter
      (Finset.univ.image fun j : Fin c => (i0, j))
      (Finset.univ.image fun i : Fin r => (i, j0))
    rw [← hsplit, hinter, Finset.card_singleton] at hu
    have hc1 : (Finset.univ.image fun j : Fin c => (i0, j)).card = c := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]; simp
    have hc2 : (Finset.univ.image fun i : Fin r => (i, j0)).card = r := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]; simp
    omega

end SpanningTree

/-! ## Maximum-weight spanning tree and the greedy selection rule -/

section MaxWeightTree

/-- `T` is a maximum-weight spanning tree of `K_{r,c}` for weight function `w`. -/
def IsMaxWeightSpanningTree {r c : ℕ} (w : Fin (r * c) → ℚ)
    (T : Finset (Fin (r * c))) : Prop :=
  IsSpanningTree T ∧ ∀ T', IsSpanningTree T' → ∑ e ∈ T', w e ≤ ∑ e ∈ T, w e

/-- A maximum-weight spanning tree always exists when `0 < r` and `0 < c`. -/
theorem exists_maxWeightSpanningTree {r c : ℕ} (hr : 0 < r) (hc : 0 < c)
    (w : Fin (r * c) → ℚ) : ∃ T, IsMaxWeightSpanningTree w T := by
  classical
  let S : Finset (Finset (Fin (r * c))) := Finset.univ.filter IsSpanningTree
  have hne : S.Nonempty := ⟨starSpanningTree hr hc,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, isSpanningTree_star hr hc⟩⟩
  obtain ⟨T, hTS, hmax⟩ := S.exists_max_image (fun T => ∑ e ∈ T, w e) hne
  exact ⟨T, (Finset.mem_filter.1 hTS).2, fun T' hT' =>
    hmax T' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hT'⟩)⟩

/-- **Cut-cycle exchange property**: if `e ∈ T` depends on off-tree edge `sel t` in the tree
recovery (`P.coef e t ≠ 0`), then replacing `e` by `sel t` yields another spanning tree. -/
theorem treeRecovery_exchange {r c d : ℕ} {T : Finset (Fin (r * c))} (hT : IsSpanningTree T)
    {sel : Fin d → Fin (r * c)} (hinj : Function.Injective sel)
    (hrange : ∀ e, e ∉ T ↔ ∃ t : Fin d, sel t = e)
    {e : Fin (r * c)} (heT : e ∈ T) {t : Fin d}
    (hcoef : (treeRecovery hT sel hinj hrange).coef e t ≠ 0) :
    IsSpanningTree (insert (sel t) (T.erase e)) := by
  set P := treeRecovery hT sel hinj hrange
  set f := sel t
  have hfT : f ∉ T := (hrange f).2 ⟨t, rfl⟩
  set T' := insert f (T.erase e)
  rw [isSpanningTree_iff]
  refine ⟨?_, ?_⟩
  · -- Prove `(edgeGraph T').Connected` by contradiction using a cut across a component.
    by_contra hnot
    have hconnT : (edgeGraph T).Connected := ((isSpanningTree_iff T).1 hT).1
    have : Nonempty (Fin (r + c)) := hconnT.nonempty
    obtain ⟨u₀⟩ := hconnT.nonempty
    -- Let `A` be the set of vertices reachable from `u₀` in `edgeGraph T'`.
    classical
    let A : Finset (Fin (r + c)) :=
      Finset.univ.filter fun v => (edgeGraph T').Reachable u₀ v
    have hu₀A : u₀ ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
    have hnot_all : ∃ v₀, v₀ ∉ A := by
      by_contra hall
      push Not at hall
      apply hnot
      refine SimpleGraph.Connected.mk fun u v => ?_
      have hu := (Finset.mem_filter.1 (hall u)).2
      have hv := (Finset.mem_filter.1 (hall v)).2
      exact hu.symm.trans hv
    -- No edge of `T'` crosses between `A` and `Aᶜ`.
    have hno_cross : ∀ g ∈ T',
        (rowVert (cellRow g) ∈ A ↔ colVert (cellCol g) ∈ A) := by
      intro g hg
      have hadj : (edgeGraph T').Adj (rowVert (cellRow g)) (colVert (cellCol g)) :=
        ⟨g, hg, Or.inl ⟨rfl, rfl⟩⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
    -- For any edge `g` not crossing `A`, `∑ v ∈ A, tableMat r c v g = 0`.
    have hsum_edge_zero : ∀ g : Fin (r * c),
        (rowVert (cellRow g) ∈ A ↔ colVert (cellCol g) ∈ A) →
        ∑ v ∈ A, ((tableMat r c v g : ℤ) : ℚ) = 0 := by
      intro g hiff
      by_cases hrA : rowVert (cellRow g) ∈ A
      · have hcA : colVert (cellCol g) ∈ A := hiff.1 hrA
        have hsub : ({rowVert (cellRow g), colVert (cellCol g)} : Finset (Fin (r + c))) ⊆ A := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> assumption
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (rowVert_ne_colVert _ _)]
          simp [tableMat_rowVert, tableMat_colVert]
        · intro v _ hv
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          rw [tableMat_entry_eq_zero_of_not_endpoint hv.1 hv.2]
          simp
      · have hcA : colVert (cellCol g) ∉ A := fun h => hrA (hiff.2 h)
        refine Finset.sum_eq_zero fun v hv => ?_
        have h1 : v ≠ rowVert (cellRow g) := fun h => hrA (h ▸ hv)
        have h2 : v ≠ colVert (cellCol g) := fun h => hcA (h ▸ hv)
        rw [tableMat_entry_eq_zero_of_not_endpoint h1 h2]
        simp
    -- `e` MUST cross `A` because `T ⊆ T' ∪ {e}` is connected and `A` is a proper nonempty subset.
    have he_cross : ¬(rowVert (cellRow e) ∈ A ↔ colVert (cellCol e) ∈ A) := by
      intro hiff
      obtain ⟨v₀, hv₀⟩ := hnot_all
      obtain ⟨w⟩ := hconnT u₀ v₀
      -- Along any walk in `edgeGraph T`, membership in `A` is invariant!
      have hinv : ∀ {x y : Fin (r + c)} (p : (edgeGraph T).Walk x y), x ∈ A → y ∈ A := by
        intro x y p
        induction p with
        | nil => exact id
        | @cons x y z hadj _ ih =>
          intro hx
          apply ih
          obtain ⟨g, hgT, hg⟩ := hadj
          have hgiff : rowVert (cellRow g) ∈ A ↔ colVert (cellCol g) ∈ A := by
            by_cases hge : g = e
            · subst hge; exact hiff
            · exact hno_cross g (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hge, hgT⟩))
          rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hgiff.1 hx
          · exact hgiff.2 hx
      exact hv₀ (hinv w hu₀A)
    -- Therefore `∑ v ∈ A, tableMat r c v e ≠ 0` (it is `±1`).
    have hsum_e_ne : ∑ v ∈ A, ((tableMat r c v e : ℤ) : ℚ) ≠ 0 := by
      by_cases hrA : rowVert (cellRow e) ∈ A
      · have hcA : colVert (cellCol e) ∉ A := fun h => he_cross ⟨fun _ => h, fun _ => hrA⟩
        rw [Finset.sum_eq_single (rowVert (cellRow e))]
        · simp [tableMat_rowVert]
        · intro v hv hne
          have h2 : v ≠ colVert (cellCol e) := fun h => hcA (h ▸ hv)
          rw [tableMat_entry_eq_zero_of_not_endpoint hne h2]; simp
        · intro h; exact (h hrA).elim
      · have hcA : colVert (cellCol e) ∈ A := by
          by_contra hnc; exact he_cross ⟨fun h => (hrA h).elim, fun h => (hnc h).elim⟩
        rw [Finset.sum_eq_single (colVert (cellCol e))]
        · simp [tableMat_colVert]
        · intro v hv hne
          have h1 : v ≠ rowVert (cellRow e) := fun h => hrA (h ▸ hv)
          rw [tableMat_entry_eq_zero_of_not_endpoint h1 hne]; simp
        · intro h; exact (h hcA).elim
    -- Now sum `(cmat ℚ (tableMat r c) *ᵥ col_t) v` over `v ∈ A`: it is `0`, yet equals
    -- `(∑ v ∈ A, tableMat v e) * P.coef e t`.
    let col_t : Fin (r * c) → ℚ := fun g => P.coef g t
    have hker : cmat ℚ (tableMat r c) *ᵥ col_t = 0 := by
      have := P.mulVec_coef (Pi.single t 1)
      rwa [mulVec_single_one] at this
    have hsum0 : ∑ v ∈ A, (cmat ℚ (tableMat r c) *ᵥ col_t) v = 0 := by
      simp [hker]
    simp only [mulVec, dotProduct, cmat, Matrix.map_apply] at hsum0
    rw [Finset.sum_comm] at hsum0
    rw [Finset.sum_eq_single e] at hsum0
    · rw [← Finset.sum_mul] at hsum0
      exact hcoef ((mul_eq_zero.1 hsum0).resolve_left hsum_e_ne)
    · intro g _ hge
      rw [← Finset.sum_mul]
      by_cases hgT' : g ∈ T'
      · rw [hsum_edge_zero g (hno_cross g hgT'), zero_mul]
      · -- `g ∉ T'` and `g ≠ e`, so `g ∉ T` and `g ≠ f`, hence `col_t g = 0`.
        have hgnotT : g ∉ T := fun hgT =>
          hgT' (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hge, hgT⟩))
        have hgnf : g ≠ f := fun h => hgT' (h ▸ Finset.mem_insert_self f _)
        obtain ⟨t', rfl⟩ := (hrange g).1 hgnotT
        have ht'ne : t' ≠ t := fun h => hgnf (by rw [h])
        have hc0 : col_t (sel t') = 0 := by
          dsimp only [col_t]
          rw [P.coef_sel t' t, ite_eq_right ht'ne]
        rw [hc0, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · -- Cardinality of `T'` equals cardinality of `T`.
    have hnot : f ∉ T.erase e := fun h => hfT (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem heT]
    have hcard := hT.card
    have hpos : 0 < T.card := Finset.card_pos.2 ⟨e, heT⟩
    omega

/-- **Weight monotonicity**: for a maximum-weight spanning tree `T`, if `P.coef e t ≠ 0`, then
`w (sel t) ≤ w e`. -/
theorem maxWeightTree_coef_le {r c d : ℕ} {w : Fin (r * c) → ℚ}
    {T : Finset (Fin (r * c))} (hmax : IsMaxWeightSpanningTree w T)
    {sel : Fin d → Fin (r * c)} (hinj : Function.Injective sel)
    (hrange : ∀ e, e ∉ T ↔ ∃ t : Fin d, sel t = e)
    {e : Fin (r * c)} {t : Fin d}
    (hcoef : (treeRecovery hmax.1 sel hinj hrange).coef e t ≠ 0) :
    w (sel t) ≤ w e := by
  by_cases heT : e ∈ T
  · have hT' := treeRecovery_exchange hmax.1 hinj hrange heT hcoef
    have hle := hmax.2 _ hT'
    have hfT : sel t ∉ T := (hrange (sel t)).2 ⟨t, rfl⟩
    have hfnot : sel t ∉ T.erase e := fun h => hfT (Finset.mem_of_mem_erase h)
    rw [Finset.sum_insert hfnot] at hle
    have hadd := Finset.add_sum_erase T w heT
    linarith
  · obtain ⟨t', rfl⟩ := (hrange e).1 heT
    rw [(treeRecovery hmax.1 sel hinj hrange).coef_sel t' t] at hcoef
    by_cases ht : t' = t
    · subst ht; exact le_rfl
    · simp [ht] at hcoef

/-- **Maximum-weight spanning tree satisfies the greedy selection rule**: for any maximum-weight
spanning tree `T` with respect to `w`, there is a `w`-sorted list `l` of all cells such that
`Order.select (cmat ℚ (tableMat r c)) l` consists of precisely the non-tree edges `Tᶜ`. -/
theorem maxWeightTree_compl_eq_select {r c : ℕ} {w : Fin (r * c) → ℚ}
    {T : Finset (Fin (r * c))} (hmax : IsMaxWeightSpanningTree w T) :
    ∃ l : List (Fin (r * c)),
      (∀ e, e ∈ l) ∧
      l.Nodup ∧
      (l.Pairwise fun a b => w a ≤ w b) ∧
      (∀ e, e ∈ select (cmat ℚ (tableMat r c)) l ↔ e ∉ T) := by
  classical
  -- Order cells by `(w e, decide (e ∈ T), e.val)` so non-tree edges precede tree edges on ties.
  let key : Fin (r * c) → ℚ ×ₗ Bool ×ₗ ℕ :=
    fun e => toLex (w e, toLex (decide (e ∈ T), e.val))
  have hkey_inj : Function.Injective key := by
    intro a b h
    have h1 := congrArg (fun x => (ofLex (ofLex x).2).2) h
    exact Fin.ext h1
  let l : List (Fin (r * c)) := (List.finRange (r * c)).mergeSort (fun a b => decide (key a ≤ key b))
  have hl_perm : l.Perm (List.finRange (r * c)) := List.mergeSort_perm _ _
  have hl_mem : ∀ e, e ∈ l := fun e => hl_perm.mem_iff.2 (List.mem_finRange e)
  have hl_nodup : l.Nodup := hl_perm.nodup_iff.2 (List.nodup_finRange _)
  have hl_sorted_key : l.Pairwise fun a b => key a ≤ key b := by
    have hp := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
      (by intro a b c hab hbc; exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (by intro a b; rcases le_total (key a) (key b) with h | h <;> simp [h])
      (List.finRange (r * c))
    exact hp.imp fun h => of_decide_eq_true h
  have hl_sorted_w : l.Pairwise fun a b => w a ≤ w b := by
    refine hl_sorted_key.imp fun {a b} h => ?_
    rcases (Prod.Lex.le_iff.1 h) with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  -- Construct a `Recovery` from `T` using the off-tree sublist `l_off = l.filter (· ∉ T)`.
  let l_off : List (Fin (r * c)) := l.filter (fun e => decide (e ∉ T))
  have hl_off_mem : ∀ e, e ∈ l_off ↔ e ∉ T := fun e => by
    dsimp only [l_off]
    rw [List.mem_filter]
    exact ⟨fun h => of_decide_eq_true h.2, fun h => ⟨hl_mem e, decide_eq_true h⟩⟩
  have hl_off_nodup : l_off.Nodup := hl_nodup.filter _
  let sel : Fin l_off.length → Fin (r * c) := l_off.get
  have hsel_inj : Function.Injective sel := fun i j h => (List.Nodup.get_inj_iff hl_off_nodup).1 h
  have hsel_range : ∀ e, e ∉ T ↔ ∃ t : Fin l_off.length, sel t = e := by
    intro e
    rw [← hl_off_mem e, List.mem_iff_get]
  let P := treeRecovery hmax.1 sel hsel_inj hsel_range
  -- Show that `select` on `l` keeps precisely the elements of `Tᶜ`:
  -- First, `coordFun` on `Tᶜ` is linearly independent.
  have hlin_off : LinearIndependent ℚ (fun t : Fin l_off.length =>
      coordFun (cmat ℚ (tableMat r c)) (sel t)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    -- Evaluate `∑ s, g s • λ_{sel s}` at the `t`-th column of `P.coef` (which is in `kernel`).
    let v : kernel (cmat ℚ (tableMat r c)) :=
      ⟨fun e => P.coef e t, by
        rw [mem_kernel]
        have := P.mulVec_coef (Pi.single t 1)
        rwa [mulVec_single_one] at this⟩
    have hv := congrArg (fun f => f v) hg
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, coordFun_apply,
      LinearMap.zero_apply, smul_eq_mul] at hv
    rw [Finset.sum_eq_single t] at hv
    · have h1 : P.coef (sel t) t = 1 := by simp [P.coef_sel]
      simpa [v, h1] using hv
    · intro s _ hst
      have h0 : P.coef (sel s) t = 0 := by simp [P.coef_sel, hst]
      simp [v, h0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Induct on prefixes of `l`: `l₁.foldl (step G) [] = l₁.filter (· ∉ T)` for every prefix `l₁`
  -- of `l`!
  have hfold : ∀ l₁ l₂ : List (Fin (r * c)), l = l₁ ++ l₂ →
      l₁.foldl (step (cmat ℚ (tableMat r c))) [] = l₁.filter (fun e => decide (e ∉ T)) := by
    intro l₁
    induction l₁ using List.reverseRecOn with
    | nil => intro _ _; rfl
    | append_singleton l₁ e ih =>
      intro l₂ hl_eq
      have hpref := ih (e :: l₂) (by simpa [List.append_assoc] using hl_eq)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hpref,
        List.filter_append, List.filter_cons, List.filter_nil]
      simp only [step]
      by_cases heT : e ∈ T
      · -- `e ∈ T`: express `coordFun e` as a linear combination of `coordFun (sel t)` for `t`
        -- with `P.coef e t ≠ 0`, and show every such `sel t` already appeared in `l₁`.
        have hspan : coordFun (cmat ℚ (tableMat r c)) e ∈
            Submodule.span ℚ (coordFun (cmat ℚ (tableMat r c)) ''
              {j | j ∈ l₁.filter (fun x => decide (x ∉ T))}) := by
          have heq_fun : coordFun (cmat ℚ (tableMat r c)) e =
              ∑ t : Fin l_off.length, P.coef e t • coordFun (cmat ℚ (tableMat r c)) (sel t) := by
            ext ⟨v, hv⟩
            simp only [coordFun_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
            have hrec := congrFun (P.eq_point v) e
            rw [mem_kernel] at hv
            simp only [Recovery.point, hv, mulVec_zero, zero_add, mulVec, dotProduct,
              Function.comp_apply] at hrec
            exact hrec
          rw [heq_fun]
          refine Submodule.sum_mem _ fun t _ => ?_
          by_cases hc0 : P.coef e t = 0
          · simp [hc0]
          · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
            refine ⟨sel t, ?_, rfl⟩
            have hwle : w (sel t) ≤ w e := maxWeightTree_coef_le hmax hsel_inj hsel_range hc0
            have hst_notT : sel t ∉ T := (hsel_range (sel t)).2 ⟨t, rfl⟩
            have hkey_lt : key (sel t) < key e := by
              rw [Prod.Lex.lt_iff]
              rcases lt_or_eq_of_le hwle with hlt | heqw
              · exact Or.inl hlt
              · refine Or.inr ⟨heqw, ?_⟩
                rw [Prod.Lex.lt_iff]
                refine Or.inl ?_
                change decide (sel t ∈ T) < decide (e ∈ T)
                rw [decide_eq_false hst_notT, decide_eq_true heT]
                decide
            -- Since `l = l₁ ++ [e] ++ l₂` is sorted by `key`, `sel t ∈ l` and `key (sel t) < key e`
            -- forces `sel t ∈ l₁`!
            have hst_l : sel t ∈ l₁ ++ [e] ++ l₂ := hl_eq ▸ hl_mem (sel t)
            have hpw : (l₁ ++ [e] ++ l₂).Pairwise fun a b => key a ≤ key b :=
              hl_eq ▸ hl_sorted_key
            simp only [List.mem_append, List.mem_singleton] at hst_l
            have hst_l₁ : sel t ∈ l₁ := by
              rcases hst_l with (h1 | h2) | h3
              · exact h1
              · subst h2; exact (lt_irrefl _ hkey_lt).elim
              · rw [List.append_assoc, List.pairwise_append] at hpw
                have hle := (List.pairwise_cons.1 hpw.2.1).1 (sel t) h3
                exact (not_le_of_gt hkey_lt hle).elim
            exact List.mem_filter.2 ⟨hst_l₁, decide_eq_true hst_notT⟩
        rw [ite_eq_left hspan, ite_eq_right (by simp [heT]), List.append_nil]
      · -- `e ∉ T`: `coordFun e` is NOT in the span of earlier off-tree edges by `hlin_off`.
        have hnot_span : coordFun (cmat ℚ (tableMat r c)) e ∉
            Submodule.span ℚ (coordFun (cmat ℚ (tableMat r c)) ''
              {j | j ∈ l₁.filter (fun x => decide (x ∉ T))}) := by
          obtain ⟨t₀, ht₀⟩ := (hsel_range e).1 heT
          intro hmem
          have hsub : (coordFun (cmat ℚ (tableMat r c)) ''
              {j | j ∈ l₁.filter (fun x => decide (x ∉ T))}) ⊆
              (fun t : Fin l_off.length => coordFun (cmat ℚ (tableMat r c)) (sel t)) ''
                ({t₀}ᶜ : Set (Fin l_off.length)) := by
            rintro _ ⟨j, hj, rfl⟩
            have hj_mem := List.mem_filter.1 hj
            have hj_notT : j ∉ T := of_decide_eq_true hj_mem.2
            obtain ⟨t, rfl⟩ := (hsel_range j).1 hj_notT
            refine ⟨t, ?_, rfl⟩
            intro hteq
            simp only [Set.mem_singleton_iff] at hteq
            subst hteq
            rw [ht₀] at hj_mem
            have hnd : (l₁ ++ [e] ++ l₂).Nodup := hl_eq ▸ hl_nodup
            rw [List.append_assoc, List.nodup_append] at hnd
            exact hnd.2.2 e hj_mem.1 e List.mem_cons_self rfl
          have hmem' := Submodule.span_mono hsub hmem
          rw [← ht₀] at hmem'
          exact hlin_off.notMem_span_image (by simp) hmem'
        rw [ite_eq_right hnot_span, ite_eq_left (by simp [heT])]
  refine ⟨l, hl_mem, hl_nodup, hl_sorted_w, fun e => ?_⟩
  have hsel_eq : select (cmat ℚ (tableMat r c)) l = l.filter (fun x => decide (x ∉ T)) :=
    hfold l [] (List.append_nil l).symm
  rw [hsel_eq]
  simp [hl_mem e]

end MaxWeightTree

/-! ## Single-box fair-bit trials and the tree sampler (Corollary `tree`) -/

section TreeSampler

/-- Fair-bit trial for a single box `B`, using `Padding.decode [B]`. -/
def singleBoxTrial {α : Type*} (B : Box α) (cost : List Bool → ℕ := fun _ => 0) : Trial α :=
  Trial.ofWord (Padding.wordLen [B]) (Padding.decode [B]) cost

theorem wordLen_singleton {α : Type*} (B : Box α) :
    Padding.wordLen [B] = Padding.boxLen B := by
  simp [Padding.wordLen, Padding.headerLen, Padding.payloadLen, Padding.fieldLen]

open Classical in
theorem singleBoxTrial_result_eq {α : Type*} {B : Box α} {S : Set α}
    (hrep : Box.Represents [B] S) (cost : List Bool → ℕ) (x : α) :
    fairBits {ω | (singleBoxTrial B cost).result ω = some x} =
      if x ∈ S then (2⁻¹ : ℝ≥0∞) ^ Padding.wordLen [B] else 0 := by
  have h := Bits.fairBits_ofWord_result (Padding.wordLen [B]) (Padding.decode [B]) cost {some x}
  simp only [Set.mem_singleton_iff] at h
  change fairBits {ω | (Trial.ofWord (Padding.wordLen [B]) (Padding.decode [B]) cost).result ω = some x} = _
  rw [h]
  by_cases hx : x ∈ S
  · rw [Padding.card_decode_eq_some hrep hx]
    simp [hx]
  · rw [Padding.card_decode_eq_some_of_notMem hrep hx]
    simp [hx]

theorem singleBoxTrial_succProb {α : Type*} {B : Box α} {S : Set α}
    (hrep : Box.Represents [B] S) (cost : List Bool → ℕ) :
    (singleBoxTrial B cost).succProb = (S.ncard : ℝ≥0∞) * 2⁻¹ ^ Padding.wordLen [B] := by
  classical
  have h := Bits.fairBits_ofWord_result (Padding.wordLen [B]) (Padding.decode [B]) cost {r | r.isSome}
  have hset : {ω | (singleBoxTrial B cost).result ω ≠ none} =
      {ω | (Trial.ofWord (Padding.wordLen [B]) (Padding.decode [B]) cost).result ω ∈ {r | r.isSome}} := by
    ext ω
    simp [singleBoxTrial, Option.isSome_iff_ne_none]
  rw [Trial.succProb, hset, h]
  simp only [Set.mem_ofPred_eq]
  rw [Padding.card_decode_isSome hrep]

/-- Exact uniformity of the restarted single-box fair-bit sampler. -/
theorem singleBoxTrial_uniform {α : Type*} {B : Box α} {S : Set α}
    (hrep : Box.Represents [B] S) (cost : List Bool → ℕ) :
    UniformOutput fairBits (singleBoxTrial B cost).output S := by
  have hc0 : (2⁻¹ : ℝ≥0∞) ^ Padding.wordLen [B] ≠ 0 :=
    pow_ne_zero _ (ENNReal.inv_ne_zero.2 (by simp))
  have hct : (2⁻¹ : ℝ≥0∞) ^ Padding.wordLen [B] ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by simp))
  exact (singleBoxTrial B cost).uniformOutput_output
    (singleBoxTrial_result_eq hrep cost) (singleBoxTrial_succProb hrep cost) hc0 hct

/-- Almost sure termination of the restarted single-box fair-bit sampler on a nonempty set. -/
theorem singleBoxTrial_halts {α : Type*} {B : Box α} {S : Set α}
    (hrep : Box.Represents [B] S) (hne : S.Nonempty) (cost : List Bool → ℕ) :
    fairBits {ω | (singleBoxTrial B cost).output ω = none} = 0 := by
  apply (singleBoxTrial B cost).fairBits_output_none
  rw [singleBoxTrial_succProb hrep cost]
  have hcard : 0 < S.ncard := (Set.ncard_pos hrep.finite).2 hne
  exact mul_ne_zero (Nat.cast_ne_zero.2 hcard.ne')
    (pow_ne_zero _ (ENNReal.inv_ne_zero.2 (by simp)))

/-- Lower bound on `succProb` from a box density bound: each side length at most doubles when
padded to a power of two, so `η / 2^dim ≤ succProb`. -/
theorem singleBoxTrial_succProb_ge {α : Type*} {B : Box α} {S : Set α}
    (hrep : Box.Represents [B] S) {η : ℝ} (hη : 0 ≤ η)
    (hdens : η * (B.size : ℝ) ≤ (B.validCount : ℝ)) (cost : List Bool → ℕ) :
    ENNReal.ofReal (η / (2 : ℝ) ^ B.dim) ≤ (singleBoxTrial B cost).succProb := by
  rw [singleBoxTrial_succProb hrep cost, wordLen_singleton]
  have hncard : S.ncard = B.validCount := by
    have h := hrep.ncard_eq
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    exact h
  rw [hncard, Bits.two_inv_pow]
  have hpow : (2 ^ Padding.boxLen B : ℕ) ≤ 2 ^ B.dim * B.size := Padding.two_pow_boxLen_le B
  have hpowR : ((2 : ℝ) ^ Padding.boxLen B) ≤ (2 : ℝ) ^ B.dim * (B.size : ℝ) := by
    exact_mod_cast hpow
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ Padding.boxLen B := by positivity
  have hposd : (0 : ℝ) < (2 : ℝ) ^ B.dim := by positivity
  have hposW : (0 : ℝ) < (B.size : ℝ) := by exact_mod_cast B.size_pos
  have hreal : η / (2 : ℝ) ^ B.dim ≤ (B.validCount : ℝ) / (2 : ℝ) ^ Padding.boxLen B := by
    rw [div_le_div_iff₀ hposd hpos2]
    calc η * (2 : ℝ) ^ Padding.boxLen B
        ≤ η * ((2 : ℝ) ^ B.dim * (B.size : ℝ)) := mul_le_mul_of_nonneg_left hpowR hη
      _ = (2 : ℝ) ^ B.dim * (η * (B.size : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ B.dim * (B.validCount : ℝ) := mul_le_mul_of_nonneg_left hdens hposd.le
      _ = (B.validCount : ℝ) * (2 : ℝ) ^ B.dim := by ring
  calc ENNReal.ofReal (η / (2 : ℝ) ^ B.dim)
      ≤ ENNReal.ofReal ((B.validCount : ℝ) / (2 : ℝ) ^ Padding.boxLen B) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = (B.validCount : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ Padding.boxLen B)⁻¹ := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_inv_of_pos hpos2, ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat]

/-- **Corollary (`tree`, outer box & fair-bit tree sampler)**: For any `r × c` table with equal
totals `∑ a = ∑ b`, `d = (r - 1) * (c - 1) > 0`, and any maximum-weight spanning tree `T` for the
cell maxima `M_{ij} = min(a i, b j)`:
1. There is a `Box` whose `d` free coordinates are the non-tree edges `Tᶜ`, with side lengths
   `min(a i, b j) + 1` (so `size = ∏_{e ∈ Tᶜ} (min(a i, b j) + 1)`), representing the table fiber.
2. The outer box valid fraction is at least `(6 m d) ^ (-d)` where `m = r * c`.
3. The fair-bit restart sampler `singleBoxTrial B` has single-trial success probability at least
   `(12 m d) ^ (-d)`, halts almost surely, and outputs a uniformly distributed table. -/
theorem tree_sampler {r c : ℕ} (hr : 0 < r) (hc : 0 < c)
    (a : Fin r → ℕ) (b : Fin c → ℕ) (htot : ∑ i, a i = ∑ j, b j)
    {T : Finset (Fin (r * c))}
    (hmax : IsMaxWeightSpanningTree (maxCoord ℚ (tableMat r c) (tableRhs a b)) T)
    (hd : 0 < (r - 1) * (c - 1)) (cost : List Bool → ℕ := fun _ => 0) :
    ∃ B : Box (Fin (r * c) → ℕ),
      Box.Represents [B] (fiber (tableMat r c) (tableRhs a b)) ∧
      B.dim = (r - 1) * (c - 1) ∧
      B.size = ∏ e ∈ Tᶜ, (min (a (cellRow e)) (b (cellCol e)) + 1) ∧
      ((6 * ((r * c : ℕ) : ℝ) * (((r - 1) * (c - 1) : ℕ) : ℝ))⁻¹) ^ ((r - 1) * (c - 1)) *
          (B.size : ℝ) ≤ (B.validCount : ℝ) ∧
      ENNReal.ofReal (((12 * ((r * c : ℕ) : ℝ) * (((r - 1) * (c - 1) : ℕ) : ℝ))⁻¹) ^
          ((r - 1) * (c - 1))) ≤ (singleBoxTrial B cost).succProb ∧
      UniformOutput fairBits (singleBoxTrial B cost).output (fiber (tableMat r c) (tableRhs a b)) ∧
      fairBits {ω | (singleBoxTrial B cost).output ω = none} = 0 := by
  obtain ⟨l, hl_mem, _, hl_sorted, hsel_mem⟩ := maxWeightTree_compl_eq_select hmax
  set s := select (cmat ℚ (tableMat r c)) l
  have hs_nodup : s.Nodup := nodup_select (cmat ℚ (tableMat r c)) l
  have hs_len : s.length = (r - 1) * (c - 1) := by
    have htoFinset : s.toFinset = Tᶜ := by
      ext e
      simp [List.mem_toFinset, hsel_mem e]
    rw [← List.toFinset_card_of_nodup hs_nodup, htoFinset, hmax.1.card_compl hr hc]
  let P := recovery (cmat ℚ (tableMat r c)) hl_mem
  let B := (outerAffineBox P (tableRhs a b)).toBox
  obtain ⟨x₀, hx₀⟩ := table_feasible a b htot
  have hne : (relax (tableMat r c) (tableRhs a b)).Nonempty := ⟨_, cast_mem_relax hx₀⟩
  have hb := isBounded_relax_tableMat a b
  have hds : 0 < s.length := hs_len ▸ hd
  obtain ⟨hrep, hdens⟩ := single_box_density (isTotallyUnimodular_tableMat r c) hb hne
    hl_mem hl_sorted P hds
  have hdim : B.dim = (r - 1) * (c - 1) := hs_len
  have hsize : B.size = ∏ e ∈ Tᶜ, (min (a (cellRow e)) (b (cellCol e)) + 1) := by
    have hbij : ∏ t : Fin s.length, (⌊maxCoord ℚ (tableMat r c) (tableRhs a b) (s.get t)⌋₊ + 1) =
        ∏ e ∈ Tᶜ, (⌊maxCoord ℚ (tableMat r c) (tableRhs a b) e⌋₊ + 1) := by
      refine Finset.prod_bij (fun (t : Fin s.length) _ => s.get t) ?_ ?_ ?_ ?_
      · intro t _
        simp only [Finset.mem_compl]
        exact (hsel_mem (s.get t)).1 (List.get_mem s t)
      · intro t₁ _ t₂ _ h
        exact (List.Nodup.get_inj_iff hs_nodup).1 h
      · intro e he
        have he_s : e ∈ s := (hsel_mem e).2 (Finset.mem_compl.1 he)
        obtain ⟨t, ht⟩ := List.mem_iff_get.1 he_s
        exact ⟨t, Finset.mem_univ t, ht⟩
      · intro _ _; rfl
    change ∏ t : Fin s.length, (⌊maxCoord ℚ (tableMat r c) (tableRhs a b) (s.get t)⌋₊ + 1) = _
    rw [hbij]
    refine Finset.prod_congr rfl fun e _ => ?_
    have hM := maxCoord_tableMat htot (cellRow e) (cellCol e)
    rw [cell_cellRow_cellCol] at hM
    rw [hM, ← Nat.cast_min, Nat.floor_natCast]
  have hdens' : ((6 * ((r * c : ℕ) : ℝ) * (((r - 1) * (c - 1) : ℕ) : ℝ))⁻¹) ^ ((r - 1) * (c - 1)) *
      (B.size : ℝ) ≤ (B.validCount : ℝ) := by
    have hdens1 : ((6 * ((r * c : ℕ) : ℝ) * (s.length : ℝ))⁻¹) ^ s.length *
        (B.size : ℝ) ≤ (B.validCount : ℝ) := hdens
    simpa only [hs_len] using hdens1
  have hsucc : ENNReal.ofReal (((12 * ((r * c : ℕ) : ℝ) * (((r - 1) * (c - 1) : ℕ) : ℝ))⁻¹) ^
      ((r - 1) * (c - 1))) ≤ (singleBoxTrial B cost).succProb := by
    have hge := singleBoxTrial_succProb_ge hrep (by positivity) hdens' cost
    have heq : ((6 * ((r * c : ℕ) : ℝ) * (((r - 1) * (c - 1) : ℕ) : ℝ))⁻¹) ^ ((r - 1) * (c - 1)) /
        (2 : ℝ) ^ B.dim =
        ((12 * ((r * c : ℕ) : ℝ) * (((r - 1) * (c - 1) : ℕ) : ℝ))⁻¹) ^ ((r - 1) * (c - 1)) := by
      rw [hdim, div_eq_mul_inv, ← inv_pow, ← mul_pow]
      congr 1
      have hm0 : ((r * c : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos hr hc).ne'
      have hd0 : (((r - 1) * (c - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
      field_simp
      ring
    rwa [heq] at hge
  exact ⟨B, hrep, hdim, hsize, hdens', hsucc,
    singleBoxTrial_uniform hrep cost,
    singleBoxTrial_halts hrep ⟨x₀, hx₀⟩ cost⟩

/-- The degenerate case `d = (r - 1) * (c - 1) = 0` (`r = 1` or `c = 1`): the table is unique,
the zero-dimensional box has `size = validCount = 1`, and `singleBoxTrial` succeeds with
probability `1`. -/
theorem tree_sampler_dim_zero {r c : ℕ} (hr : 0 < r) (hc : 0 < c)
    (a : Fin r → ℕ) (b : Fin c → ℕ) (htot : ∑ i, a i = ∑ j, b j)
    {T : Finset (Fin (r * c))}
    (hmax : IsMaxWeightSpanningTree (maxCoord ℚ (tableMat r c) (tableRhs a b)) T)
    (hd0 : (r - 1) * (c - 1) = 0) (cost : List Bool → ℕ := fun _ => 0) :
    ∃ B : Box (Fin (r * c) → ℕ),
      Box.Represents [B] (fiber (tableMat r c) (tableRhs a b)) ∧
      B.size = 1 ∧
      B.validCount = 1 ∧
      (singleBoxTrial B cost).succProb = 1 ∧
      UniformOutput fairBits (singleBoxTrial B cost).output (fiber (tableMat r c) (tableRhs a b)) ∧
      fairBits {ω | (singleBoxTrial B cost).output ω = none} = 0 := by
  obtain ⟨l, hl_mem, _, _, hsel_mem⟩ := maxWeightTree_compl_eq_select hmax
  set s := select (cmat ℚ (tableMat r c)) l
  have hs_nodup : s.Nodup := nodup_select (cmat ℚ (tableMat r c)) l
  have hs_len : s.length = 0 := by
    have htoFinset : s.toFinset = Tᶜ := by
      ext e; simp [List.mem_toFinset, hsel_mem e]
    rw [← List.toFinset_card_of_nodup hs_nodup, htoFinset, hmax.1.card_compl hr hc, hd0]
  let P0 : Recovery (cmat ℚ (tableMat r c)) (Fin.elim0 : Fin 0 → Fin (r * c)) :=
    treeRecovery hmax.1 Fin.elim0 (fun i => i.elim0) (fun e => by
      have hTcard : Tᶜ.card = 0 := by rw [hmax.1.card_compl hr hc, hd0]
      have hTc : Tᶜ = ∅ := Finset.card_eq_zero.1 hTcard
      have heT : e ∈ T := by
        by_contra hnot
        have : e ∈ Tᶜ := Finset.mem_compl.2 hnot
        rw [hTc] at this; exact Finset.notMem_empty e this
      simp [heT])
  obtain ⟨x₀, hx₀⟩ := table_feasible a b htot
  have hne : (relax (tableMat r c) (tableRhs a b)).Nonempty := ⟨_, cast_mem_relax hx₀⟩
  obtain ⟨hrep, hsize, hvalid⟩ :=
    single_box_dim_zero (isTotallyUnimodular_tableMat r c) hne P0
  let B := (outerAffineBox P0 (tableRhs a b)).toBox
  have hsucc : (singleBoxTrial B cost).succProb = 1 := by
    rw [singleBoxTrial_succProb hrep cost, wordLen_singleton]
    have hncard : (fiber (tableMat r c) (tableRhs a b)).ncard = 1 := by
      have h := hrep.ncard_eq
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
      rw [h, hvalid]
    have hbl : Padding.boxLen B = 0 := by
      simp [Padding.boxLen, B, outerAffineBox, AffineBox.toBox, Recovery.affineBox]
    rw [hncard, hbl]
    simp
  exact ⟨B, hrep, hsize, hvalid, hsucc,
    singleBoxTrial_uniform hrep cost,
    singleBoxTrial_halts hrep ⟨x₀, hx₀⟩ cost⟩

end TreeSampler

/-! ## Boundary examples -/

section Examples

/-- `1 × 3` table (`d = 0`): unique feasible table, `size = validCount = 1`, `succProb = 1`. -/
example :
    let a : Fin 1 → ℕ := ![6]
    let b : Fin 3 → ℕ := ![1, 2, 3]
    ∃ B : Box (Fin (1 * 3) → ℕ),
      Box.Represents [B] (fiber (tableMat 1 3) (tableRhs a b)) ∧
      B.size = 1 ∧ B.validCount = 1 ∧
      (singleBoxTrial B).succProb = 1 ∧
      UniformOutput fairBits (singleBoxTrial B).output (fiber (tableMat 1 3) (tableRhs a b)) := by
  intro a b
  have htot : ∑ i, a i = ∑ j, b j := by decide
  obtain ⟨T, hmax⟩ := exists_maxWeightSpanningTree (by decide : 0 < 1) (by decide : 0 < 3)
    (maxCoord ℚ (tableMat 1 3) (tableRhs a b))
  obtain ⟨B, hrep, hs, hv, hp, hu, _⟩ :=
    tree_sampler_dim_zero (by decide) (by decide) a b htot hmax (by decide)
  exact ⟨B, hrep, hs, hv, hp, hu⟩

/-- `2 × 2` table with a zero margin (`a = ![3, 0]`, `b = ![1, 2]`): `M_{1,0} = M_{1,1} = 0`,
feasible, and `tree_sampler` applies with `d = 1` and `m = 4`. -/
example :
    let a : Fin 2 → ℕ := ![3, 0]
    let b : Fin 2 → ℕ := ![1, 2]
    maxCoord ℚ (tableMat 2 2) (tableRhs a b) (cell 1 0) = 0 ∧
      maxCoord ℚ (tableMat 2 2) (tableRhs a b) (cell 0 1) = 2 ∧
      (fiber (tableMat 2 2) (tableRhs a b)).Nonempty := by
  intro a b
  have htot : ∑ i, a i = ∑ j, b j := by decide
  refine ⟨?_, ?_, table_feasible a b htot⟩
  · rw [maxCoord_tableMat htot]; norm_num [a, b]
  · rw [maxCoord_tableMat htot]; norm_num [a, b]

/-- `3 × 3` table from the paper (`a = ![8, 1, 1]`, `b = ![6, 2, 2]`): the star tree (first row
and first column) is a spanning tree whose four off-tree cells all have `M_{ij} = 1`, giving
outer box size `16` (`2^4`), and `tree_sampler` guarantees uniformity and almost sure halting. -/
example :
    let a : Fin 3 → ℕ := ![8, 1, 1]
    let b : Fin 3 → ℕ := ![6, 2, 2]
    let T := starSpanningTree (by decide : 0 < 3) (by decide : 0 < 3)
    IsSpanningTree T ∧
      (∏ e ∈ Tᶜ, (min (a (cellRow e)) (b (cellCol e)) + 1)) = 16 ∧
      (∃ B : Box (Fin (3 * 3) → ℕ),
        Box.Represents [B] (fiber (tableMat 3 3) (tableRhs a b)) ∧
        B.dim = 4 ∧
        UniformOutput fairBits (singleBoxTrial B).output (fiber (tableMat 3 3) (tableRhs a b)) ∧
        fairBits {ω | (singleBoxTrial B).output ω = none} = 0) := by
  intro a b T
  have htot : ∑ i, a i = ∑ j, b j := by decide
  have hprod : (∏ e ∈ Tᶜ, (min (a (cellRow e)) (b (cellCol e)) + 1)) = 16 := by decide
  obtain ⟨T', hmax⟩ := exists_maxWeightSpanningTree (by decide : 0 < 3) (by decide : 0 < 3)
    (maxCoord ℚ (tableMat 3 3) (tableRhs a b))
  obtain ⟨B, hrep, hdim, _, _, _, hu, hhalt⟩ :=
    tree_sampler (by decide) (by decide) a b htot hmax (by decide)
  exact ⟨isSpanningTree_star _ _, hprod, ⟨B, hrep, hdim, hu, hhalt⟩⟩

/-- Capacities / missing arcs caveat: on a `2 × 2` table with `a = ![2, 2]`, `b = ![2, 2]` and
upper bound `u_{0,0} = 0` (a missing arc), the incident-margin formula gives `min(a₀, b₀) = 2`,
whereas every feasible capacitated flow has `x_{0,0} = 0 < 2`. The capacitated system
`capFlowMat (tableMat 2 2)` remains totally unimodular and bounded, so Procedure 1 (`TU`) uses the
true `maxCoord`. -/
example :
    let B := tableMat 2 2
    let rhs := tableRhs (![2, 2] : Fin 2 → ℕ) (![2, 2] : Fin 2 → ℕ)
    let lo : Fin 4 → ℤ := 0
    let hi : Fin 4 → ℤ := ![0, 2, 2, 2]
    IsTotallyUnimodular (capFlowMat B) ∧
      Bornology.IsBounded (relax (capFlowMat B) (capFlowRhs B rhs lo hi)) ∧
      (∀ x ∈ capFlowSet B rhs lo hi, x (cell 0 0) = 0) := by
  intro B rhs lo hi
  refine ⟨isTotallyUnimodular_capFlowMat (isTotallyUnimodular_tableMat 2 2),
    isBounded_relax_capFlowMat B rhs lo hi, fun x hx => ?_⟩
  have h0 := hx.2 (cell 0 0)
  have hc0 : cell (0 : Fin 2) (0 : Fin 2) = 0 := by decide
  rw [hc0] at h0 ⊢
  simp only [lo, hi, Pi.zero_apply, Matrix.cons_val_zero] at h0
  omega

end Examples

end Tree

end LinearFiber
