module

public import LinearFiber.EndToEndBank
import Mathlib.Tactic

/-!
# Fixed data of the main machine: what is computed from the matrix

`EndToEndBank.code A n` first branches on `Cone.fiberTrivial A`. This file collects the facts
about the fixed data of both branches that can be proved without changing the shared modules.

* Cone test (both branches). `fiberTrivial A` is an ordinary `Bool` computed by Fourier–Motzkin
  elimination from `A` alone. `fiberTrivial_iff_finite_zero`, `fiberTrivial_iff_forall_finite`
  give its meaning: it is true exactly when the homogeneous fiber `fiber A 0` is finite, exactly
  when every fiber is finite. `code_of_trivial`, `code_of_nontrivial` unfold the branch.
* Nontrivial cone. The auxiliary system `x + y = B·1` uses `Main.auxMat A` (an ordinary
  definition) and the bound `Main.pow2Bound A b = 2^(size c_A + L) - 1`, where
  `c_A = Witness.witnessConst A` is an ordinary definition built from adjugates and sums
  (`witnessConst` evaluates in the kernel, see the examples). `aux_nonempty_iff` is the
  equivalence used by the machine, `aux_le` bounds each coordinate by `B`, and
  `auxMat_fiberTrivial` shows that the auxiliary matrix always has a trivial cone.
  `Main.padConst A` and the track count of `Main.auxStage A` additionally contain
  `Prepare.headroom (auxMat A)` and `Prepare.W (auxMat A)`, which depend on the chosen
  `Partition.uniformDen`.
* Padding bound with an arbitrary comparison constant. `fits_of_compare` proves
  `Fits A b (d * (C + fieldLen U + 1))` from a comparison `boxLen Y ≤ boxLen X + d C` of any two
  prepared boxes and a bound `U` on their denominators; `d` is `Branches.kernelDim A`.
  `fits_of_partition` takes the comparison on `Partition.partitionBoxes A b`. The old bound
  `BaselineBound.padBound A` is the instance `C = alignedConst A`, `U = uniformDen A`
  (`padBound_eq`, `fits_old`). `fits_mono` and `forPadding_of_fits` pass any such uniform
  bound to `EarlyRestart.forPadding_spec`.

* Choices. `codeOfPair_prog`, `codeOfPair_prep`: the `Classical.choose` in `Bounded.codeOfPair`
  fixes only a time constant, not the program. `coef_unique`, `base_mul_unique`: the coefficient
  matrix of an `Order.Recovery` and `base * G` do not depend on the chosen left inverse.
  `den_depends_on_choice`: the denominator `Recovery.den`, which enters `shapeOfPair_den` and
  `Partition.uniformDen`, does depend on it (column `(1, 1)ᵀ`).

Nothing here identifies a value fixed by `Classical.choose` (such as `Partition.uniformDen`) with
a computable one; such values have no provable closed form.
-/

@[expose] public section

namespace LinearFiber.EffectivePreprocessing

open LinearFiber.Padding LinearFiber.Fair LinearFiber.Fair.Tape LinearFiber.FairIntegration
open LinearFiber.EarlyControl LinearFiber.EarlyControl.Directory

variable {k m : ℕ}

/-! ## 1. The cone test -/

section Cone

variable (A : Matrix (Fin k) (Fin m) ℤ)

theorem zero_mem_fiber : (0 : Fin m → ℕ) ∈ fiber A 0 := by
  rw [mem_fiber]
  have : (fun j => ((0 : Fin m → ℕ) j : ℤ)) = 0 := funext fun _ => by simp
  rw [this, Matrix.mulVec_zero]

/-- **Meaning of the cone test.** The Boolean computed from `A` alone is true exactly when the
homogeneous fiber is finite. -/
theorem fiberTrivial_iff_finite_zero : Cone.fiberTrivial A = true ↔ (fiber A 0).Finite := by
  refine ⟨fun h => Cone.fiber_finite h, fun h => ?_⟩
  by_contra hc
  exact ((Cone.fiber_infinite_iff ⟨0, zero_mem_fiber A⟩).2 (Bool.eq_false_iff.2 hc)) h

/-- The cone test is true exactly when every fiber is finite. -/
theorem fiberTrivial_iff_forall_finite :
    Cone.fiberTrivial A = true ↔ ∀ b, (fiber A b).Finite :=
  ⟨fun h _ => Cone.fiber_finite h, fun h => (fiberTrivial_iff_finite_zero A).2 (h 0)⟩

/-- On a nontrivial cone a nonempty fiber is infinite. -/
theorem infinite_of_nontrivial (hc : Cone.fiberTrivial A = false) {b : Fin k → ℤ}
    (hne : (fiber A b).Nonempty) : (fiber A b).Infinite :=
  (Cone.fiber_infinite_iff hne).2 hc

example : Cone.fiberTrivial !![(1 : ℤ), 2] = true := by decide +kernel
example : Cone.fiberTrivial !![(1 : ℤ), -2] = false := by decide +kernel

/-- The branch of `code A n` is selected by the cone test only. -/
theorem code_of_trivial (hc : Cone.fiberTrivial A = true) (n : ℕ) :
    EndToEndBank.code A n = ⟨_, .seq (EndToEndBank.decisionLift (OrdinaryFairOutput.ordStdProg A))
      (.branch (fun q _ => q.1.2) (EndToEndBank.samplerLift k _ (EndToEndBank.repeatCode A n))
        .skip)⟩ := by
  rw [EndToEndBank.code, ite_eq_left hc]

theorem code_of_nontrivial (hc : Cone.fiberTrivial A = false) (n : ℕ) :
    EndToEndBank.code A n =
      ⟨_, EndToEndBank.decisionLift (AlignmentBounds.alignAuxProg A)⟩ := by
  rw [EndToEndBank.code, ite_eq_right (by simp [hc])]

/-- The trial program of the trivial branch is the early-rejection directory with the fixed
headroom `BaselineBound.padBound A`. -/
theorem trialCode_eq :
    EndToEndBank.trialCode A =
      (letI : Directory.Headroom A := ⟨BaselineBound.padBound A⟩; Directory.fixed A) := rfl

end Cone

/-! ## 2. The auxiliary system of the nontrivial cone -/

section Aux

variable (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)

/-- The bound written on the slack tracks is at least the small-solution bound. -/
theorem witnessBound_le : Witness.witnessBound A b ≤ Main.pow2Bound A b :=
  Main.witnessBound_le_pow2Bound A b

/-- **Equivalence used by the nontrivial branch.** With `B = pow2Bound A b`, the auxiliary
system `A x = b, x + y = B·1` has a solution exactly when `A x = b` has one. -/
theorem aux_nonempty_iff :
    (fiber (Main.auxMat A) (Main.auxRhs b (Main.pow2Bound A b))).Nonempty ↔
      (fiber A b).Nonempty :=
  Main.auxFiber_nonempty_iff (witnessBound_le A b)

/-- Every coordinate of an auxiliary solution is at most `B`. -/
theorem aux_le {B : ℕ} {y : Fin (m + m) → ℕ}
    (hy : y ∈ fiber (Main.auxMat A) (Main.auxRhs b B)) (j : Fin (m + m)) : y j ≤ B := by
  have hs := (Main.mem_auxFiber.1 hy).2
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have := hs i; omega
  · have := hs i; omega

/-- The projection of an auxiliary solution solves the original system. -/
theorem aux_proj {B : ℕ} {y : Fin (m + m) → ℕ}
    (hy : y ∈ fiber (Main.auxMat A) (Main.auxRhs b B)) :
    (fun j => y (Fin.castAdd m j)) ∈ fiber A b :=
  (Main.mem_auxFiber.1 hy).1

/-- The auxiliary matrix always has a trivial cone: the auxiliary system lies on the trivial
branch of the cone test, for every `A`. -/
theorem auxMat_fiberTrivial : Cone.fiberTrivial (Main.auxMat A) = true := by
  have e : (0 : Fin (k + m) → ℤ) = Main.auxRhs (m := m) (0 : Fin k → ℤ) 0 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Main.auxRhs]
  rw [fiberTrivial_iff_finite_zero, e]
  refine (Set.finite_singleton (0 : Fin (m + m) → ℕ)).subset fun y hy => ?_
  exact funext fun j => Nat.le_zero.1 (aux_le A 0 hy j)

/-- `pow2Bound` reads only `witnessConst A` and the input length. -/
theorem pow2Bound_eq :
    Main.pow2Bound A b = 2 ^ ((Witness.witnessConst A).size + inputLen b) - 1 := rfl

end Aux

/-- `witnessConst` is an ordinary definition and evaluates in the kernel. -/
example : Witness.witnessConst !![(1 : ℤ)] = 9 := by decide +kernel
example : Witness.witnessConst !![(1 : ℤ), -1] = 57 := by decide +kernel
example : Main.pow2Bound !![(1 : ℤ), -1] ![3] = 2 ^ (6 + inputLen ![(3 : ℤ)]) - 1 := by
  decide +kernel

/-! ## 3. The padding bound for an arbitrary comparison constant -/

section Padding

variable {A : Matrix (Fin k) (Fin m) ℤ} {b : Fin k → ℤ}

theorem fits_mono {H H' : ℕ} (h : Fits A b H) (hle : H ≤ H') : Fits A b H' :=
  fun p hp => (h p hp).trans hle

/-- Baselines of two prepared boxes from a comparison constant `C` and a denominator bound `U`. -/
theorem baseline_le_of {C U : ℕ}
    (hC : ∀ X ∈ stdFairBoxes A b, ∀ Y ∈ stdFairBoxes A b,
      boxLen Y.affine.toBox ≤ boxLen X.affine.toBox + Branches.kernelDim A * C)
    (hU : ∀ X ∈ stdFairBoxes A b, X.F.den ≤ U)
    {X Y : FairBox m} (hX : X ∈ stdFairBoxes A b) (hY : Y ∈ stdFairBoxes A b) :
    baseline Y ≤ baseline X + Branches.kernelDim A * (C + fieldLen U) := by
  have h1 := BaselineBound.baseline_le_boxLen Y
  have h2 := hC X hX Y hY
  have h3 := BaselineBound.boxLen_le_baseline X (hU X hX)
  have h4 : X.d * fieldLen U ≤ Branches.kernelDim A * fieldLen U :=
    Nat.mul_le_mul_right _ (stdFairBoxes_dim_le A hX)
  rw [Nat.mul_add]
  omega

/-- **Padding bound.** From the comparison and denominator bounds every branch needs at most
`d (C + fieldLen U + 1)` padding marks. The empty branch list and `d = 0` are included. -/
theorem fits_of_compare {C U : ℕ}
    (hC : ∀ X ∈ stdFairBoxes A b, ∀ Y ∈ stdFairBoxes A b,
      boxLen Y.affine.toBox ≤ boxLen X.affine.toBox + Branches.kernelDim A * C)
    (hU : ∀ X ∈ stdFairBoxes A b, X.F.den ≤ U) :
    Fits A b (Branches.kernelDim A * (C + fieldLen U + 1)) := by
  intro p hp
  rw [pad_formula _ hp]
  apply BaselineBound.foldr_max_le
  intro a ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
  have g := baseline_le_of hC hU (mem_pairsOf hp) (mem_pairsOf hq)
  have d := (deficit_spec p).2.trans (stdFairBoxes_dim_le A (mem_pairsOf hp))
  have e : Branches.kernelDim A * (C + fieldLen U + 1) =
      Branches.kernelDim A * (C + fieldLen U) + Branches.kernelDim A := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [e]
  omega

/-- The same with the comparison stated on the partition boxes. -/
theorem fits_of_partition {C U : ℕ}
    (hC : ∀ B₁ ∈ Partition.partitionBoxes A b, ∀ B₂ ∈ Partition.partitionBoxes A b,
      boxLen B₁ ≤ boxLen B₂ + Branches.kernelDim A * C)
    (hU : ∀ X ∈ stdFairBoxes A b, X.F.den ≤ U) :
    Fits A b (Branches.kernelDim A * (C + fieldLen U + 1)) :=
  fits_of_compare (fun _ hX _ hY =>
    hC _ (BaselineBound.toBox_mem hY) _ (BaselineBound.toBox_mem hX)) hU

variable (A) in
/-- The old constant is the instance `C = alignedConst A`, `U = uniformDen A`. -/
theorem padBound_eq : BaselineBound.padBound A = Branches.kernelDim A *
    (AlignedWidths.alignedConst A + fieldLen (Partition.uniformDen A) + 1) := rfl

/-- `BaselineBound.fits` recovered from `fits_of_partition`. -/
theorem fits_old (hb : Bornology.IsBounded (relax A b)) : Fits A b (BaselineBound.padBound A) := by
  rw [padBound_eq]
  exact fits_of_partition (fun _ h₁ _ h₂ => BaselineBound.boxLen_le A b hb h₁ h₂)
    (fun _ hX => BaselineBound.den_le hX)

variable (A) in
/-- **Passing a uniform bound to the early-rejection program.** Any `H` that bounds the padding
on every finite nonempty fiber gives the guarantees of `forPadding A H`; `K`, `D` are chosen
before `b`. -/
theorem forPadding_of_fits {H : ℕ}
    (hH : ∀ b, (fiber A b).Finite → (fiber A b).Nonempty → Fits A b H) :
    ∃ (K : ℕ) (D : ℝ), ∀ b, (fiber A b).Finite → (fiber A b).Nonempty →
      EarlyRestart.Guarantees A b (EarlyRestart.forPadding A H) K D := by
  obtain ⟨K, D, h⟩ := EarlyRestart.forPadding_spec A H
  exact ⟨K, D, fun b hf hn => h b (hH b hf hn) hf hn⟩

variable (A) in
/-- Uniform comparison and denominator constants give a padding bound fixed before `b`. -/
theorem forPadding_of_compare {C U : ℕ}
    (hC : ∀ b, (fiber A b).Finite → (fiber A b).Nonempty →
      ∀ X ∈ stdFairBoxes A b, ∀ Y ∈ stdFairBoxes A b,
        boxLen Y.affine.toBox ≤ boxLen X.affine.toBox + Branches.kernelDim A * C)
    (hU : ∀ b, (fiber A b).Finite → (fiber A b).Nonempty → ∀ X ∈ stdFairBoxes A b, X.F.den ≤ U) :
    ∃ (K : ℕ) (D : ℝ), ∀ b, (fiber A b).Finite → (fiber A b).Nonempty →
      EarlyRestart.Guarantees A b
        (EarlyRestart.forPadding A (Branches.kernelDim A * (C + fieldLen U + 1))) K D :=
  forPadding_of_fits A fun b hf hn => fits_of_compare (hC b hf hn) (hU b hf hn)

end Padding

/-! ## 4. Choices that fix only proof constants, and the determined part of a recovery -/

section Choices

variable (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m)) (l : List (Fin m)) (hl : ∀ i, i ∈ l)

/-- The branch code of a pair runs the fixed trial program: the `Classical.choose` in
`Bounded.codeOfPair` fixes only the time constant `K`. -/
theorem codeOfPair_prog :
    (Bounded.codeOfPair E S l hl).prog =
      TrialCost.trial (Bounded.canonLayout _ m) (Bounded.shapeOfPair E S l hl) := rfl

theorem codeOfPair_prep :
    (Bounded.codeOfPair E S l hl).prep =
      TrialCost.prepL (Bounded.canonLayout _ m) (List.finRange _) := rfl

/-- The shape of a pair stores the numerators and the denominator of `Order.recovery`. The
denominator includes the entries of `base`, a value of the chosen left inverse `Order.leftInv`. -/
theorem shapeOfPair_den :
    (Bounded.shapeOfPair E S l hl).den =
      (Order.recovery (Vertices.cmat ℚ (Branches.augMat E S)) hl).den := rfl

end Choices

section Recovery

variable {R : Type*} [CommRing R] {k' m' d : ℕ} {G : Matrix (Fin k') (Fin m') R}
  {sel : Fin d → Fin m'}

/-- The coefficient matrix of a recovery does not depend on the choice. -/
theorem coef_unique (P Q : Order.Recovery G sel) : P.coef = Q.coef := by
  calc P.coef = P.coef * ((Order.selMat sel : Matrix (Fin d) (Fin m') R) * Q.coef) := by
        rw [Q.selMat_mul_coef, Matrix.mul_one]
    _ = (P.base * G + P.coef * (Order.selMat sel : Matrix (Fin d) (Fin m') R)) * Q.coef := by
        rw [Matrix.add_mul, Matrix.mul_assoc, Q.mul_coef, Matrix.mul_zero, zero_add,
          Matrix.mul_assoc]
    _ = Q.coef := by rw [P.base_mul_add, Matrix.one_mul]

/-- The product `base * G` does not depend on the choice; `base` itself is determined only on
the column space of `G`. -/
theorem base_mul_unique (P Q : Order.Recovery G sel) : P.base * G = Q.base * G := by
  have hP := P.base_mul_add
  have hQ := Q.base_mul_add
  rw [coef_unique P Q] at hP
  exact add_right_cancel (hP.trans hQ.symm)

end Recovery

/-! A rank-deficient matrix has recoveries with different denominators: the column `(1, 1)ᵀ`
with no free coordinate admits `base = (1, 0)` (denominator 1) and `base = (1/2, 1/2)`
(denominator 4). So `Recovery.den`, and with it `Partition.uniformDen`, is not determined by the
specification of `Order.recovery` alone. -/
section ChoiceExample

open Matrix

/-- The column `(1, 1)ᵀ`. -/
abbrev col : Matrix (Fin 2) (Fin 1) ℤ := !![1; 1]

def recFirst : Order.Recovery (col.map (Int.cast : ℤ → ℚ)) (Fin.elim0 : Fin 0 → Fin 1) where
  base := !![1, 0]
  coef := 0
  base_mul_add := by
    ext i j; fin_cases i; fin_cases j; simp [col, vecMul, dotProduct, Fin.sum_univ_two]
  mul_coef := by ext i j; exact Fin.elim0 j
  selMat_mul_coef := by ext i j; exact Fin.elim0 j

def recHalf : Order.Recovery (col.map (Int.cast : ℤ → ℚ)) (Fin.elim0 : Fin 0 → Fin 1) where
  base := !![1/2, 1/2]
  coef := 0
  base_mul_add := by
    ext i j; fin_cases i; fin_cases j; simp [col, vecMul, dotProduct, Fin.sum_univ_two]; norm_num
  mul_coef := by ext i j; exact Fin.elim0 j
  selMat_mul_coef := by ext i j; exact Fin.elim0 j

theorem den_depends_on_choice : recFirst.den = 1 ∧ recHalf.den = 4 := by
  constructor <;> simp [Order.Recovery.den, recFirst, recHalf, Fin.prod_univ_two]

end ChoiceExample

end LinearFiber.EffectivePreprocessing
