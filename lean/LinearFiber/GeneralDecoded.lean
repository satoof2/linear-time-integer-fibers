module

public import LinearFiber.DecodedFamily
public import LinearFiber.AlignedPadding

/-!
# Fixed-header decoded execution in general dimension for trivial cones

For any integer matrix `E` with a trivial standard-form recession cone
(`Cone.fiberTrivial E = true`), every relaxation `relax E h` is bounded (`Cone.isBounded_relax`).
Hence `AlignedPadding.padProgs` provides `FamilyProgram.PadProgs E` with no restriction on
`Branches.kernelDim E`, and `DecodedFamily.decoded_family` gives a single fixed program
`fullProg (padProgs E hc)` on `Bounded.prepInput E h` whose left-track decoding (`DecodedFamily.dec`)
is uniform on every nonempty fiber, halts almost surely, consumes `refTrial.totalUsed` bits on
every halting run, stops with register `false` and `0` bits on empty fibers, and runs in expected
linear time `O_E(inputLen h)`.

This module does not cover ordinary binary input encoding, physical writing of the sample to an
output tape, or `FairBitSpec`. As a concrete `kernelDim = 3` specialization without a dominating
slot, we prove `Cone.fiberTrivial SlotWidths.CrossExample.crossMat = true` and instantiate the
main theorem (including an empty right-hand side example).
-/

@[expose] public section

namespace LinearFiber.GeneralDecoded

open MeasureTheory
open scoped ENNReal
open LinearFiber.Cost LinearFiber.Cost.Unary LinearFiber.Arithmetic
open LinearFiber.TrialRewind LinearFiber.DecodedFamily
open LinearFiber.Bounded (prepInput stdOut)

variable {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)

/-! ## 1. Padding programs and main theorem for trivial cones -/

/-- Padding programs for any matrix with a trivial standard-form cone, with no kernel-dimension
restriction. The programs and time constant depend only on `E`. -/
noncomputable def padProgs (hc : Cone.fiberTrivial E = true) : FamilyProgram.PadProgs E :=
  AlignedPadding.padProgs E (fun _ => Cone.isBounded_relax hc)

theorem padProgs_prog (hc : Cone.fiberTrivial E = true) :
    (padProgs E hc).prog = AlignedPadding.padProg E := rfl

theorem padProgs_K (hc : Cone.fiberTrivial E = true) :
    (padProgs E hc).K = AlignedPadding.padConst E := rfl

/-- **Fixed-header decoded execution for any matrix with a trivial cone.**
No restriction on `Branches.kernelDim E` and no per-input boundedness assumption:
* On an empty fiber, `fullProg Q` halts deterministically in `cleanPrepTime E h + 1` steps with
  register `false`, `0` bits read, and `runOutput = none`.
* On a nonempty fiber, the fiber is finite, `runOutput` is exactly uniform on the fiber, the
  program halts almost surely, and every halting run ends with register `true`, decoded output
  matching `runOutput`, and bit consumption equal to `(FamilyProgram.refTrial E h).totalUsed ω`.
* A single constant `C` independent of `h` bounds both the preparation time on all inputs and the
  expected total time on all nonempty fibers by `C * inputLen h`. -/
theorem decoded_family_trivial (hc : Cone.fiberTrivial E = true) :
    let Q := padProgs E hc
    (∀ h : Fin k → ℤ, fiber E h = ∅ → ∀ ω,
      Runs (fullProg Q) (prepInput E h) ω ⟨rest (stdOut E h) [], [], false⟩ 0
        (cleanPrepTime E h + 1) ∧ runOutput Q h ω = none) ∧
    (∀ h : Fin k → ℤ, (fiber E h).Nonempty →
      (fiber E h).Finite ∧ UniformOutput fairBits (runOutput Q h) (fiber E h) ∧
      fairBits {ω | runOutput Q h ω = none} = 0 ∧
      ∀ ω t n c, Runs (fullProg Q) (prepInput E h) ω t n c →
        t.bit = true ∧ runOutput Q h ω = some (dec E t) ∧
        (n : ℝ≥0∞) = (FamilyProgram.refTrial E h).totalUsed ω) ∧
    (∃ C : ℕ, ∀ h : Fin k → ℤ, cleanPrepTime E h + 1 ≤ C * inputLen h ∧
      ((fiber E h).Nonempty →
        ∫⁻ ω, runTime Q h ω ∂fairBits ≤ ((C * inputLen h : ℕ) : ℝ≥0∞))) := by
  have hE : ∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) := fun _ => Cone.isBounded_relax hc
  obtain ⟨⟨C₁, h₁⟩, h₂, h₃, ⟨C₄, h₄⟩⟩ := DecodedFamily.decoded_family (padProgs E hc)
  refine ⟨fun h => h₂ h (hE h), fun h => h₃ h (hE h),
    ⟨C₁ + C₄, fun h => ⟨?_, fun hne => ?_⟩⟩⟩
  · exact (h₁ h).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · refine (h₄ h (hE h) hne).trans ?_
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

/-! ## 2. Specialization to the `kernelDim = 3` matrix `CrossExample.crossMat` -/

section CrossSpecialization

open SlotWidths.CrossExample

/-- Every nonnegative rational vector in the kernel of `crossMat` is zero, since the first two
rows sum disjoint nonnegative coordinates (`v 0 + v 2 + v 4 = 0` and `v 1 + v 3 + v 5 = 0`). -/
theorem fiberTrivial_crossMat : Cone.fiberTrivial crossMat = true := by
  rw [Cone.fiberTrivial, Cone.coneTrivial_iff_coneIn (F := ℚ)]
  ext v
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hA, hH⟩
    rw [Cone.negOne_map_mulVec] at hH
    have hnn : ∀ j : Fin 6, (0 : ℚ) ≤ v j := fun j => neg_nonpos.1 (hH j)
    have hr0 : v 0 + v 2 + v 4 = 0 := by
      have := congrFun hA 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six, crossMat] using this
    have hr1 : v 1 + v 3 + v 5 = 0 := by
      have := congrFun hA 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six, crossMat] using this
    have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2
    have h3 := hnn 3; have h4 := hnn 4; have h5 := hnn 5
    funext j
    fin_cases j <;> dsimp <;> linarith
  · rintro rfl
    exact Cone.zero_mem_coneIn

/-- Specialization of `decoded_family_trivial` to `crossMat` (`Branches.kernelDim crossMat = 3`,
which has no dominating slot on inputs `crossRhs (2 ^ a) (2 ^ b)`). -/
theorem decoded_family_crossMat :
    let Q := padProgs crossMat fiberTrivial_crossMat
    (∀ h : Fin 3 → ℤ, fiber crossMat h = ∅ → ∀ ω,
      Runs (fullProg Q) (prepInput crossMat h) ω ⟨rest (stdOut crossMat h) [], [], false⟩ 0
        (cleanPrepTime crossMat h + 1) ∧ runOutput Q h ω = none) ∧
    (∀ h : Fin 3 → ℤ, (fiber crossMat h).Nonempty →
      (fiber crossMat h).Finite ∧ UniformOutput fairBits (runOutput Q h) (fiber crossMat h) ∧
      fairBits {ω | runOutput Q h ω = none} = 0 ∧
      ∀ ω t n c, Runs (fullProg Q) (prepInput crossMat h) ω t n c →
        t.bit = true ∧ runOutput Q h ω = some (dec crossMat t) ∧
        (n : ℝ≥0∞) = (FamilyProgram.refTrial crossMat h).totalUsed ω) ∧
    (∃ C : ℕ, ∀ h : Fin 3 → ℤ, cleanPrepTime crossMat h + 1 ≤ C * inputLen h ∧
      ((fiber crossMat h).Nonempty →
        ∫⁻ ω, runTime Q h ω ∂fairBits ≤ ((C * inputLen h : ℕ) : ℝ≥0∞))) :=
  decoded_family_trivial crossMat fiberTrivial_crossMat

/-- An empty-fiber right-hand side for `crossMat`: `x₀ + x₂ + x₄ = -1` has no nonnegative integer
solution. -/
def emptyCrossRhs : Fin 3 → ℤ := ![-1, 0, 0]

theorem fiber_crossMat_empty : fiber crossMat emptyCrossRhs = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false, mem_fiber]
  intro hx
  have h0 := congrFun hx 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, crossMat, emptyCrossRhs,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val, one_mul, zero_mul, add_zero] at h0
  omega

/-- On `emptyCrossRhs`, `fullProg` stops after preparation with register `false`, `0` bits read,
and `runOutput = none`. -/
theorem crossMat_empty_example (ω : Stream) :
    let Q := padProgs crossMat fiberTrivial_crossMat
    Runs (fullProg Q) (prepInput crossMat emptyCrossRhs) ω
      ⟨rest (stdOut crossMat emptyCrossRhs) [], [], false⟩ 0
      (cleanPrepTime crossMat emptyCrossRhs + 1) ∧
    runOutput Q emptyCrossRhs ω = none :=
  (decoded_family_crossMat).1 emptyCrossRhs fiber_crossMat_empty ω

/-- For any `a, b : ℕ`, `crossRhs (2 ^ a) (2 ^ b)` has a nonempty fiber (witnessed by
`(2 ^ a - 1, 2 ^ b, 1, 0, 0, 0)`). -/
theorem fiber_crossMat_pow_nonempty (a b : ℕ) :
    (fiber crossMat (crossRhs (2 ^ a) (2 ^ b))).Nonempty := by
  refine ⟨![2 ^ a - 1, 2 ^ b, 1, 0, 0, 0], ?_⟩
  rw [mem_fiber]
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  funext r
  fin_cases r <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, crossMat, crossRhs,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      one_mul, zero_mul, add_zero, zero_add] <;> omega

/-- On the no-dominant-slot inputs `crossRhs (2 ^ a) (2 ^ b)`, `decoded_family_crossMat` still
yields finiteness, exact uniformity, almost-sure halting, and matching bit consumption. -/
theorem crossMat_pow_example (a b : ℕ) :
    let Q := padProgs crossMat fiberTrivial_crossMat
    let h := crossRhs (2 ^ a) (2 ^ b)
    (fiber crossMat h).Finite ∧ UniformOutput fairBits (runOutput Q h) (fiber crossMat h) ∧
    fairBits {ω | runOutput Q h ω = none} = 0 ∧
    ∀ ω t n c, Runs (fullProg Q) (prepInput crossMat h) ω t n c →
      t.bit = true ∧ runOutput Q h ω = some (dec crossMat t) ∧
      (n : ℝ≥0∞) = (FamilyProgram.refTrial crossMat h).totalUsed ω :=
  (decoded_family_crossMat).2.1 (crossRhs (2 ^ a) (2 ^ b)) (fiber_crossMat_pow_nonempty a b)

end CrossSpecialization

end LinearFiber.GeneralDecoded
