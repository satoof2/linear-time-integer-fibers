module

public import LinearFiber.TrialRewind
public import LinearFiber.DecodedRestart

/-!
# Expected time of the decoded restart loop for the fixed-header sampler

Let `T = rewindSampler E (cleanSlots E h)` be the reference trial of the fixed-header execution
with in-place restoration. For any attempt `a` related to `T` by `Decodes a T D` whose single run
takes linear time, this module bounds the expected time of the restart program `restartProg p`
by a linear function of `inputLen h`, with a constant that depends only on `E` and on the
constants of the single-attempt bound.

* `succProb_ne_zero`, `succProb_inv_le`: on bounded instances with a nonempty fiber, the success
  probability of `T` is positive and `T.succProb⁻¹ ≤ Uniform.trialFactor E`.
* `lintegral_cost_le`: the expected cost of one trial of `T` is at most `K_E * inputLen h`.
* `restartTime_linear`: if every attempt takes at most `K * (inputLen h + 1)` steps, then the
  expected time of `restartProg p` is at most `C * inputLen h`, where `C` depends only on `E` and
  `K`. No lower bound on the trial cost is needed.
* `restartTime_linear_of_cost`: the same conclusion under the weaker single-attempt bound
  `a.time v ≤ A * T.cost v + K * (inputLen h + 1)`.

The existence of a concrete attempt satisfying these hypotheses is not shown here; it remains a
hypothesis of every theorem. The preparation cost is not included.
-/

@[expose] public section

namespace LinearFiber.RestartBound

open LinearFiber.Cost LinearFiber.TrialCost LinearFiber.TrialCost.Family
open LinearFiber.TrialRewind LinearFiber.DecodedRestart
open MeasureTheory
open scoped ENNReal

variable {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)

/-- The reference trial of the fixed-header execution on input `h`. -/
noncomputable abbrev refTrial (h : Fin k → ℤ) : Trial (Fin m → ℕ) :=
  rewindSampler E (cleanSlots E h)

/-- On bounded instances with a nonempty fiber, the success probability of the reference trial is
at least the fixed constant `Uniform.minSuccProb E`. -/
theorem minSuccProb_le_succProb {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    (hne : (fiber E h).Nonempty) :
    ENNReal.ofReal (Uniform.minSuccProb E) ≤ (refTrial E h).succProb := by
  have hrep : Box.Represents ((cleanSlots E h).map Ready.box) (fiber E h) := by
    rw [cleanSlots_map_box]; exact Bounded.stdSlots_represents E hb
  have hsb := Bounded.stdSlots_sizeBound E hb hne
  rw [← cleanSlots_map_box] at hsb
  have hdim := Bounded.stdSlots_maxDim_le E h
  rw [← cleanSlots_map_box] at hdim
  have h1 := Uniform.succProb_ge_of_sizeBound_le hrep hne
    (inv_pos.2 (Partition.minDensity_pos E)) hsb hdim
    (by show ((cleanSlots E h).map Ready.box).length ≤ Partition.maxBoxCount E; simp [cleanSlots])
    (fun ω => (rewindSampler_spec E (cleanSlots E h) ω).2)
  have heq : ((2 : ℝ) ^ (Branches.kernelDim E + 1) * (Partition.maxBoxCount E : ℝ) *
      (Partition.minDensity E)⁻¹)⁻¹ = Uniform.minSuccProb E := by
    unfold Uniform.minSuccProb
    rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  rwa [heq] at h1

theorem succProb_ne_zero {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    (hne : (fiber E h).Nonempty) : (refTrial E h).succProb ≠ 0 :=
  ne_bot_of_le_ne_bot (Uniform.ofReal_minSuccProb_ne_zero E) (minSuccProb_le_succProb E hb hne)

/-- The expected number of trials is at most `Uniform.trialFactor E`, a natural number depending
only on `E`. -/
theorem succProb_inv_le {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    (hne : (fiber E h).Nonempty) :
    (refTrial E h).succProb⁻¹ ≤ (Uniform.trialFactor E : ℝ≥0∞) := by
  calc (refTrial E h).succProb⁻¹
      ≤ (ENNReal.ofReal (Uniform.minSuccProb E))⁻¹ :=
        ENNReal.inv_le_inv.2 (minSuccProb_le_succProb E hb hne)
    _ = ENNReal.ofReal (Uniform.minSuccProb E)⁻¹ :=
        (ENNReal.ofReal_inv_of_pos (Uniform.minSuccProb_pos E)).symm
    _ ≤ ENNReal.ofReal (⌈(Uniform.minSuccProb E)⁻¹⌉₊ : ℝ) :=
        ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
    _ = (Uniform.trialFactor E : ℝ≥0∞) := by simp [Uniform.trialFactor]

/-- The expected cost of one reference trial is linear in `inputLen h`, uniformly in `h`. -/
theorem lintegral_cost_le :
    ∃ K : ℕ, ∀ h : Fin k → ℤ,
      ∫⁻ ω, ((refTrial E h).cost ω : ℝ≥0∞) ∂fairBits ≤ ((K * inputLen h : ℕ) : ℝ≥0∞) := by
  obtain ⟨K, hK⟩ := cleanSlots_cost_le E
  refine ⟨K, fun h => ?_⟩
  calc ∫⁻ ω, ((refTrial E h).cost ω : ℝ≥0∞) ∂fairBits
      ≤ ∫⁻ _ω, ((K * inputLen h : ℕ) : ℝ≥0∞) ∂fairBits :=
        lintegral_mono fun ω => by exact_mod_cast hK h ω
    _ = ((K * inputLen h : ℕ) : ℝ≥0∞) := by simp

/-- Arithmetic: absorb the additive terms into a multiple of `L ≥ 1`. -/
theorem absorb_nat (K F L : ℕ) (hL : 1 ≤ L) :
    (K * (L + 1) + 4) * F + 1 ≤ ((2 * K + 4) * F + 1) * L := by
  have h1 : K * (L + 1) + 4 ≤ (2 * K + 4) * L := by nlinarith
  have h2 : (K * (L + 1) + 4) * F ≤ (2 * K + 4) * L * F := Nat.mul_le_mul_right _ h1
  nlinarith

/-- **Expected time of the decoded restart loop under a linear single-attempt bound.**
For every `K` there is `C`, depending only on `E` and `K`, such that for every bounded instance
`h` with a nonempty fiber and every attempt `a` decoded into the reference trial whose runs all
take at most `K * (inputLen h + 1)` steps, the expected time of `restartProg p` is at most
`C * inputLen h`. -/
theorem restartTime_linear (K : ℕ) :
    ∃ C : ℕ, ∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) → (fiber E h).Nonempty →
      ∀ {p : Prog} {s : Tape} (a : Attempt p s) (D : Tape → (Fin m → ℕ)),
        Decodes a (refTrial E h) D → (∀ v, a.time v ≤ K * (inputLen h + 1)) →
        ∫⁻ ω, restartTime a ω ∂fairBits ≤ ((C * inputLen h : ℕ) : ℝ≥0∞) := by
  refine ⟨(2 * K + 4) * Uniform.trialFactor E + 1, fun h hb hne p s a D hd ht => ?_⟩
  have hcost : ∀ v, a.time v ≤ 0 * (refTrial E h).cost v + K * (inputLen h + 1) := by
    intro v; simpa using ht v
  refine (hd.lintegral_restartTime_le hcost).trans ?_
  rw [Nat.cast_zero, zero_mul, zero_add]
  have hF := succProb_inv_le E hb hne
  calc ((K * (inputLen h + 1) : ℕ) + 4 : ℝ≥0∞) * (refTrial E h).succProb⁻¹ + 1
      ≤ ((K * (inputLen h + 1) : ℕ) + 4 : ℝ≥0∞) * (Uniform.trialFactor E : ℝ≥0∞) + 1 := by
        gcongr
    _ = (((K * (inputLen h + 1) + 4) * Uniform.trialFactor E + 1 : ℕ) : ℝ≥0∞) := by
        push_cast; ring
    _ ≤ ((((2 * K + 4) * Uniform.trialFactor E + 1) * inputLen h : ℕ) : ℝ≥0∞) := by
        exact_mod_cast absorb_nat K _ _ (one_le_inputLen h)

/-- **Expected time under a single-attempt bound proportional to the trial cost.**
For every `A` and `K` there is `C`, depending only on `E`, `A` and `K`, such that the conclusion of
`restartTime_linear` holds when each attempt takes at most `A * T.cost v + K * (inputLen h + 1)`
steps, `T` the reference trial. -/
theorem restartTime_linear_of_cost (A K : ℕ) :
    ∃ C : ℕ, ∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) → (fiber E h).Nonempty →
      ∀ {p : Prog} {s : Tape} (a : Attempt p s) (D : Tape → (Fin m → ℕ)),
        Decodes a (refTrial E h) D →
        (∀ v, a.time v ≤ A * (refTrial E h).cost v + K * (inputLen h + 1)) →
        ∫⁻ ω, restartTime a ω ∂fairBits ≤ ((C * inputLen h : ℕ) : ℝ≥0∞) := by
  obtain ⟨Kc, hKc⟩ := lintegral_cost_le E
  refine ⟨A * Kc * Uniform.trialFactor E + ((2 * K + 4) * Uniform.trialFactor E + 1),
    fun h hb hne p s a D hd ht => ?_⟩
  refine (hd.lintegral_restartTime_le ht).trans ?_
  have hF := succProb_inv_le E hb hne
  have hI := hKc h
  have h1 : (A : ℝ≥0∞) * ((∫⁻ ω, ((refTrial E h).cost ω : ℝ≥0∞) ∂fairBits) /
      (refTrial E h).succProb) ≤ ((A * Kc * Uniform.trialFactor E * inputLen h : ℕ) : ℝ≥0∞) := by
    rw [div_eq_mul_inv]
    calc (A : ℝ≥0∞) * ((∫⁻ ω, ((refTrial E h).cost ω : ℝ≥0∞) ∂fairBits) *
          (refTrial E h).succProb⁻¹)
        ≤ (A : ℝ≥0∞) * (((Kc * inputLen h : ℕ) : ℝ≥0∞) * (Uniform.trialFactor E : ℝ≥0∞)) := by
          gcongr
      _ = ((A * Kc * Uniform.trialFactor E * inputLen h : ℕ) : ℝ≥0∞) := by push_cast; ring
  have h2 : ((K * (inputLen h + 1) : ℕ) + 4 : ℝ≥0∞) * (refTrial E h).succProb⁻¹ + 1 ≤
      ((((2 * K + 4) * Uniform.trialFactor E + 1) * inputLen h : ℕ) : ℝ≥0∞) := by
    calc ((K * (inputLen h + 1) : ℕ) + 4 : ℝ≥0∞) * (refTrial E h).succProb⁻¹ + 1
        ≤ ((K * (inputLen h + 1) : ℕ) + 4 : ℝ≥0∞) * (Uniform.trialFactor E : ℝ≥0∞) + 1 := by
          gcongr
      _ = (((K * (inputLen h + 1) + 4) * Uniform.trialFactor E + 1 : ℕ) : ℝ≥0∞) := by
          push_cast; ring
      _ ≤ ((((2 * K + 4) * Uniform.trialFactor E + 1) * inputLen h : ℕ) : ℝ≥0∞) := by
          exact_mod_cast absorb_nat K _ _ (one_le_inputLen h)
  calc (A : ℝ≥0∞) * ((∫⁻ ω, ((refTrial E h).cost ω : ℝ≥0∞) ∂fairBits) /
        (refTrial E h).succProb) + ((K * (inputLen h + 1) : ℕ) + 4 : ℝ≥0∞) *
        (refTrial E h).succProb⁻¹ + 1
      = (A : ℝ≥0∞) * ((∫⁻ ω, ((refTrial E h).cost ω : ℝ≥0∞) ∂fairBits) /
        (refTrial E h).succProb) + (((K * (inputLen h + 1) : ℕ) + 4 : ℝ≥0∞) *
        (refTrial E h).succProb⁻¹ + 1) := by rw [add_assoc]
    _ ≤ ((A * Kc * Uniform.trialFactor E * inputLen h : ℕ) : ℝ≥0∞) +
        ((((2 * K + 4) * Uniform.trialFactor E + 1) * inputLen h : ℕ) : ℝ≥0∞) := add_le_add h1 h2
    _ = (((A * Kc * Uniform.trialFactor E + ((2 * K + 4) * Uniform.trialFactor E + 1)) *
          inputLen h : ℕ) : ℝ≥0∞) := by push_cast; ring

end LinearFiber.RestartBound
