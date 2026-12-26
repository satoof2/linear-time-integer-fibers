import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic

/-! The pinned mathlib provides the main notions used by the library. -/

example (A : Matrix (Fin 1) (Fin 2) ℤ) (x : Fin 2 → ℕ) :
    A.mulVec (fun i => (x i : ℤ)) 0 = A 0 0 * x 0 + A 0 1 * x 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

example : MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin 4)) {0} = 4⁻¹ := by
  simp [MeasureTheory.Measure.uniformOfFinset_apply_singleton]

example (a b : ℤ) (h : a ≡ b [ZMOD 6]) : a ≡ b [ZMOD 3] := h.of_dvd (by norm_num)

example (s : Set (Fin 2 → ℝ)) (hs : IsCompact s) (hne : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, y 0 ≤ x 0 :=
  hs.exists_isMaxOn hne (continuous_apply 0).continuousOn
