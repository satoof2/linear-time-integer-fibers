module

public import LinearFiber.Partition
public import LinearFiber.Padding
public import LinearFiber.Restart

/-!
# Uniform output and acceptance probability

Connects the common-length encoding (`Padding`), independent restarts (`Restart`), and the box
partition of a bounded integer fiber (`Partition`) to prove Proposition `success`:

* **Single-trial mass and success probability**: for any `Box.Represents bs S` and any trial `T`
  whose result agrees with `Padding.decode bs` on the first `q = Padding.wordLen bs` bits (in
  particular `padTrial bs cost := Trial.ofWord q (Padding.decode bs) cost`), every `x ∈ S` has
  single-trial probability `2⁻¹ ^ q`, every `x ∉ S` has probability `0`, and the single-trial
  success probability is `p = |S| * 2⁻¹ ^ q`.
* **Positive lower bound on `p`**: under `Box.SizeBound bs C₀ S` (or `Box.DensityBound bs η`) and
  `S.Nonempty`, the padding bound yields `p ≥ (2 ^ (d₀ + 1) * s * C₀)⁻¹ > 0` (respectively
  `p ≥ η / (2 ^ (d₀ + 1) * s) > 0`), and the same bound holds when `d₀` and `s` are replaced by
  upper bounds.
* **Restarted output law, stopping, and trials**: for nonempty `S`, restarting `T` on fresh bits
  stops almost surely, yields the exact uniform law on `S` (`UniformOutput fairBits T.output S`),
  has trial tail `Pr(J > j) = (1 - p) ^ j` and mean `E J = p⁻¹`.
* **Specialization to `Partition.partitionBoxes E h`**: defines the fixed positive lower bound
  `minSuccProb E = minDensity E / (2 ^ (kernelDim E + 1) * maxBoxCount E)` depending only on `E`,
  proves `minSuccProb E ≤ p` for every bounded nonempty fiber `fiber E h`, and deduces uniform
  output, almost sure stopping, and the fixed-factor expected trial and cost bounds.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace LinearFiber.Uniform

/-! ## Trials using the padded encoding -/

/-- The fixed-length trial reading `Padding.wordLen bs` bits and decoding with `Padding.decode bs`.
-/
def padTrial {α : Type*} (bs : List (Box α)) (cost : List Bool → ℕ) : Trial α :=
  Trial.ofWord (Padding.wordLen bs) (Padding.decode bs) cost

theorem padTrial_result {α : Type*} (bs : List (Box α)) (cost : List Bool → ℕ) (ω : ℕ → Bool) :
    (padTrial bs cost).result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs)) :=
  rfl

/-! ## Single-trial output mass and success probability -/

section SingleTrial

variable {α : Type*} {bs : List (Box α)} {S : Set α}

open Classical in
/-- Each point of `S` is produced by one padded word with probability `2⁻¹ ^ q`, and points
outside `S` have probability `0`. -/
theorem fairBits_decode_eq_some (h : Box.Represents bs S) (x : α) :
    fairBits {ω | Padding.decode bs (takeBits ω (Padding.wordLen bs)) = some x} =
      if x ∈ S then (2⁻¹ : ℝ≥0∞) ^ Padding.wordLen bs else 0 := by
  classical
  rw [Bits.fairBits_takeBits_mem (Padding.wordLen bs) (fun u => Padding.decode bs u = some x)]
  split_ifs with hx
  · rw [Padding.card_decode_eq_some h hx, Nat.cast_one, one_mul]
  · rw [Padding.card_decode_eq_some_of_notMem h hx, Nat.cast_zero, zero_mul]

/-- One padded word succeeds with probability `|S| * 2⁻¹ ^ q`. -/
theorem fairBits_decode_ne_none (h : Box.Represents bs S) :
    fairBits {ω | Padding.decode bs (takeBits ω (Padding.wordLen bs)) ≠ none} =
      (S.ncard : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ Padding.wordLen bs := by
  have heq : {ω | Padding.decode bs (takeBits ω (Padding.wordLen bs)) ≠ none} =
      {ω | (Padding.decode bs (takeBits ω (Padding.wordLen bs))).isSome = true} := by
    ext ω
    simp [Option.isSome_iff_ne_none]
  rw [heq, Bits.fairBits_takeBits_mem (Padding.wordLen bs)
    (fun u => (Padding.decode bs u).isSome = true)]
  simp [Padding.card_decode_isSome h]

open Classical in
/-- Single-trial output mass for any trial whose result agrees with `Padding.decode bs`. -/
theorem fairBits_result_eq_some (h : Box.Represents bs S) {T : Trial α}
    (hT : ∀ ω, T.result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs))) (x : α) :
    fairBits {ω | T.result ω = some x} =
      if x ∈ S then (2⁻¹ : ℝ≥0∞) ^ Padding.wordLen bs else 0 := by
  simp_rw [hT]
  exact fairBits_decode_eq_some h x

/-- Single-trial success probability `p = |S| * 2⁻¹ ^ q` for any trial whose result agrees with
`Padding.decode bs`. -/
theorem succProb_eq (h : Box.Represents bs S) {T : Trial α}
    (hT : ∀ ω, T.result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs))) :
    T.succProb = (S.ncard : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ Padding.wordLen bs := by
  unfold Trial.succProb
  simp_rw [hT]
  exact fairBits_decode_ne_none h

/-- Real-valued form of the success probability: `p = |S| * 2 ^ (-q)`. -/
theorem succProb_toReal_eq (h : Box.Represents bs S) {T : Trial α}
    (hT : ∀ ω, T.result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs))) :
    T.succProb.toReal = (S.ncard : ℝ) * (2 : ℝ) ^ (-(Padding.wordLen bs : ℤ)) := by
  rw [succProb_eq h hT, ENNReal.toReal_mul, ENNReal.toReal_natCast, Bits.two_inv_pow_toReal]

/-- Equivalent division form `p = |S| / 2 ^ q` in `ℝ`. -/
theorem succProb_toReal_eq_div (h : Box.Represents bs S) {T : Trial α}
    (hT : ∀ ω, T.result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs))) :
    T.succProb.toReal = (S.ncard : ℝ) / (2 : ℝ) ^ Padding.wordLen bs := by
  rw [succProb_toReal_eq h hT, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- When `S` is nonempty, the single-trial success probability is nonzero. -/
theorem succProb_ne_zero (h : Box.Represents bs S) (hS : S.Nonempty) {T : Trial α}
    (hT : ∀ ω, T.result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs))) :
    T.succProb ≠ 0 := by
  rw [succProb_eq h hT]
  have hcard : S.ncard ≠ 0 := (Set.ncard_pos h.finite).2 hS |>.ne'
  refine mul_ne_zero (Nat.cast_ne_zero.2 hcard) ?_
  exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)

/-- When `S` is nonempty, the single-trial success probability is positive. -/
theorem succProb_pos (h : Box.Represents bs S) (hS : S.Nonempty) {T : Trial α}
    (hT : ∀ ω, T.result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs))) :
    0 < T.succProb :=
  pos_iff_ne_zero.2 (succProb_ne_zero h hS hT)

end SingleTrial

/-! ## Positive lower bounds on the success probability -/

section LowerBounds

variable {α : Type*} {bs : List (Box α)} {S : Set α}

/-- Real lower bound from `SizeBound`: `p ≥ (2 ^ (d₀ + 1) * s * C₀)⁻¹`. -/
theorem succProb_ge_of_sizeBound_real (h : Box.Represents bs S) (hS : S.Nonempty) {C₀ : ℝ}
    (hC0 : 0 < C₀) (hC : Box.SizeBound bs C₀ S) {T : Trial α}
    (hT : ∀ ω, T.result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs))) :
    ((2 : ℝ) ^ (Box.maxDim bs + 1) * bs.length * C₀)⁻¹ ≤ T.succProb.toReal := by
  have hs : bs ≠ [] := fun h0 => hS.ne_empty (Box.represents_nil.1 (h0 ▸ h))
  have hslen : (0 : ℝ) < bs.length := by exact_mod_cast List.length_pos_iff.2 hs
  have hcard : (0 : ℝ) < S.ncard := by exact_mod_cast (Set.ncard_pos h.finite).2 hS
  have hden : (0 : ℝ) < (2 : ℝ) ^ (Box.maxDim bs + 1) * bs.length * C₀ := by positivity
  have hq : (0 : ℝ) < (2 : ℝ) ^ Padding.wordLen bs := by positivity
  have hpad : (2 : ℝ) ^ Padding.wordLen bs ≤
      (2 : ℝ) ^ (Box.maxDim bs + 1) * bs.length * C₀ * S.ncard :=
    (Padding.pad_of_nonempty h hS hC).2
  rw [succProb_toReal_eq_div h hT, inv_eq_one_div, div_le_div_iff₀ hden hq, one_mul]
  linarith

/-- `ℝ≥0∞` lower bound from `SizeBound`: `ENNReal.ofReal (2 ^ (d₀ + 1) * s * C₀)⁻¹ ≤ T.succProb`.
-/
theorem succProb_ge_of_sizeBound (h : Box.Represents bs S) (hS : S.Nonempty) {C₀ : ℝ}
    (hC0 : 0 < C₀) (hC : Box.SizeBound bs C₀ S) {T : Trial α}
    (hT : ∀ ω, T.result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs))) :
    ENNReal.ofReal ((2 : ℝ) ^ (Box.maxDim bs + 1) * bs.length * C₀)⁻¹ ≤ T.succProb := by
  rw [← ENNReal.ofReal_toReal T.succProb_ne_top]
  exact ENNReal.ofReal_le_ofReal (succProb_ge_of_sizeBound_real h hS hC0 hC hT)

/-- Monotonicity form of the `SizeBound` lower bound with fixed upper bounds `d₀` on dimension and
`s₀` on the number of boxes. -/
theorem succProb_ge_of_sizeBound_le (h : Box.Represents bs S) (hS : S.Nonempty) {C₀ : ℝ}
    (hC0 : 0 < C₀) (hC : Box.SizeBound bs C₀ S) {d₀ s₀ : ℕ} (hd : Box.maxDim bs ≤ d₀)
    (hs : bs.length ≤ s₀) {T : Trial α}
    (hT : ∀ ω, T.result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs))) :
    ENNReal.ofReal ((2 : ℝ) ^ (d₀ + 1) * s₀ * C₀)⁻¹ ≤ T.succProb := by
  have hne : bs ≠ [] := fun h0 => hS.ne_empty (Box.represents_nil.1 (h0 ▸ h))
  have hslen : (0 : ℝ) < bs.length := by exact_mod_cast List.length_pos_iff.2 hne
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (Box.maxDim bs + 1) * bs.length * C₀ := by positivity
  have hmono : (2 : ℝ) ^ (Box.maxDim bs + 1) * bs.length * C₀ ≤
      (2 : ℝ) ^ (d₀ + 1) * s₀ * C₀ := by
    have h1 : (2 : ℝ) ^ (Box.maxDim bs + 1) ≤ (2 : ℝ) ^ (d₀ + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hd 1)
    have h2 : (bs.length : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs
    gcongr
  exact (ENNReal.ofReal_le_ofReal (inv_anti₀ hpos hmono)).trans
    (succProb_ge_of_sizeBound h hS hC0 hC hT)

/-- Real lower bound from `DensityBound`: `η / (2 ^ (d₀ + 1) * s) ≤ p`. -/
theorem succProb_ge_of_densityBound_real (h : Box.Represents bs S) (hS : S.Nonempty) {η : ℝ}
    (hη : 0 < η) (hden : Box.DensityBound bs η) {T : Trial α}
    (hT : ∀ ω, T.result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs))) :
    η / ((2 : ℝ) ^ (Box.maxDim bs + 1) * bs.length) ≤ T.succProb.toReal := by
  have hsb := hden.sizeBound hη h
  have h1 := succProb_ge_of_sizeBound_real h hS (inv_pos.2 hη) hsb hT
  have heq : ((2 : ℝ) ^ (Box.maxDim bs + 1) * bs.length * η⁻¹)⁻¹ =
      η / ((2 : ℝ) ^ (Box.maxDim bs + 1) * bs.length) := by
    rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  rwa [heq] at h1

/-- `ℝ≥0∞` lower bound from `DensityBound` with fixed upper bounds `d₀` and `s₀`. -/
theorem succProb_ge_of_densityBound_le (h : Box.Represents bs S) (hS : S.Nonempty) {η : ℝ}
    (hη : 0 < η) (hden : Box.DensityBound bs η) {d₀ s₀ : ℕ} (hd : Box.maxDim bs ≤ d₀)
    (hs : bs.length ≤ s₀) {T : Trial α}
    (hT : ∀ ω, T.result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs))) :
    ENNReal.ofReal (η / ((2 : ℝ) ^ (d₀ + 1) * s₀)) ≤ T.succProb := by
  have hsb := hden.sizeBound hη h
  have h1 := succProb_ge_of_sizeBound_le h hS (inv_pos.2 hη) hsb hd hs hT
  have heq : ((2 : ℝ) ^ (d₀ + 1) * s₀ * η⁻¹)⁻¹ = η / ((2 : ℝ) ^ (d₀ + 1) * s₀) := by
    rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  rwa [heq] at h1

end LowerBounds

/-! ## Restarted output law, stopping, and trials (Proposition `success`) -/

section Restarted

variable {α : Type*} {bs : List (Box α)} {S : Set α}

/-- After independent restarts on fresh fair bits, the output law is exactly uniform on `S`. -/
theorem uniformOutput_of_decode (h : Box.Represents bs S) {T : Trial α}
    (hT : ∀ ω, T.result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs))) :
    UniformOutput fairBits T.output S :=
  T.uniformOutput_output
    (fairBits_result_eq_some h hT)
    (succProb_eq h hT)
    (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by norm_num)))

open Classical in
/-- Pointwise output probability after restarts: `1 / |S|` for `x ∈ S` and `0` otherwise. -/
theorem fairBits_output_eq_of_decode (h : Box.Represents bs S) {T : Trial α}
    (hT : ∀ ω, T.result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs))) (x : α) :
    fairBits {ω | T.output ω = some x} = if x ∈ S then ((S.ncard : ℝ≥0∞))⁻¹ else 0 :=
  uniformOutput_of_decode h hT x

/-- Almost sure termination when `S` is nonempty. -/
theorem halts_of_decode (h : Box.Represents bs S) (hS : S.Nonempty) {T : Trial α}
    (hT : ∀ ω, T.result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs))) :
    fairBits {ω | T.output ω = none} = 0 :=
  T.fairBits_output_none (succProb_ne_zero h hS hT)

/-- `Execution.ofTrial` has uniform output on `S`. -/
theorem ofTrial_uniform_of_decode (d : FiberClass) (k : ℕ) (h : Box.Represents bs S) {T : Trial α}
    (hT : ∀ ω, T.result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs))) :
    UniformOutput fairBits (Execution.ofTrial d k T).sample S :=
  uniformOutput_of_decode h hT

/-- `Execution.ofTrial` halts almost surely when `S` is nonempty. -/
theorem ofTrial_halts_of_decode (d : FiberClass) (k : ℕ) (h : Box.Represents bs S) (hS : S.Nonempty)
    {T : Trial α} (hT : ∀ ω, T.result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs))) :
    fairBits {ω | (Execution.ofTrial d k T).sample ω = none} = 0 :=
  halts_of_decode h hS hT

/-- Expected number of trials bounded by `2 ^ (d₀ + 1) * s₀ * C₀` under `SizeBound`. -/
theorem lintegral_trials_le_of_sizeBound (h : Box.Represents bs S) (hS : S.Nonempty) {C₀ : ℝ}
    (hC0 : 0 < C₀) (hC : Box.SizeBound bs C₀ S) {d₀ s₀ : ℕ} (hd : Box.maxDim bs ≤ d₀)
    (hs : bs.length ≤ s₀) {T : Trial α}
    (hT : ∀ ω, T.result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs))) :
    ∫⁻ ω, (T.trials ω : ℝ≥0∞) ∂fairBits ≤ ENNReal.ofReal ((2 : ℝ) ^ (d₀ + 1) * s₀ * C₀) := by
  have hne : bs ≠ [] := fun h0 => hS.ne_empty (Box.represents_nil.1 (h0 ▸ h))
  have hs0 : (0 : ℝ) < s₀ := by
    have : 0 < bs.length := List.length_pos_iff.2 hne
    exact_mod_cast lt_of_lt_of_le this hs
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (d₀ + 1) * s₀ * C₀ := by positivity
  rw [T.lintegral_trials]
  have hp := succProb_ge_of_sizeBound_le h hS hC0 hC hd hs hT
  have hinv := ENNReal.inv_le_inv.2 hp
  rw [ENNReal.ofReal_inv_of_pos hpos, inv_inv] at hinv
  exact hinv

/-- **Proposition `success` (Acceptance and stopping)**:
for any finite nonempty set `S` represented by `bs` with `SizeBound bs C₀ S` (`C₀ > 0`) and any
trial `T` whose result agrees with `Padding.decode bs`:
1. `T.succProb = |S| * 2⁻¹ ^ q`,
2. `T.succProb ≥ (2 ^ (maxDim bs + 1) * bs.length * C₀)⁻¹`,
3. restarting `T` yields the exact uniform law on `S`,
4. restarting `T` stops almost surely,
5. the number of trials `J` has mean `1 / p`, and
6. `Pr(J > j) = (1 - p) ^ j` for all `j : ℕ`. -/
theorem proposition_success (h : Box.Represents bs S) (hS : S.Nonempty) {C₀ : ℝ} (hC0 : 0 < C₀)
    (hC : Box.SizeBound bs C₀ S) {T : Trial α}
    (hT : ∀ ω, T.result ω = Padding.decode bs (takeBits ω (Padding.wordLen bs))) :
    T.succProb = (S.ncard : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ Padding.wordLen bs ∧
      ENNReal.ofReal ((2 : ℝ) ^ (Box.maxDim bs + 1) * bs.length * C₀)⁻¹ ≤ T.succProb ∧
      UniformOutput fairBits T.output S ∧
      fairBits {ω | T.output ω = none} = 0 ∧
      ∫⁻ ω, (T.trials ω : ℝ≥0∞) ∂fairBits = T.succProb⁻¹ ∧
      ∀ j : ℕ, fairBits {ω | (j : ℕ∞) < T.trials ω} = (1 - T.succProb) ^ j :=
  ⟨succProb_eq h hT,
   succProb_ge_of_sizeBound h hS hC0 hC hT,
   uniformOutput_of_decode h hT,
   halts_of_decode h hS hT,
   T.lintegral_trials,
   T.fairBits_lt_trials⟩

/-- Specialization of `proposition_success` to `padTrial bs cost`. -/
theorem padTrial_success (h : Box.Represents bs S) (hS : S.Nonempty) {C₀ : ℝ} (hC0 : 0 < C₀)
    (hC : Box.SizeBound bs C₀ S) (cost : List Bool → ℕ) :
    let T := padTrial bs cost
    T.succProb = (S.ncard : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ Padding.wordLen bs ∧
      ENNReal.ofReal ((2 : ℝ) ^ (Box.maxDim bs + 1) * bs.length * C₀)⁻¹ ≤ T.succProb ∧
      UniformOutput fairBits T.output S ∧
      fairBits {ω | T.output ω = none} = 0 ∧
      ∫⁻ ω, (T.trials ω : ℝ≥0∞) ∂fairBits = T.succProb⁻¹ ∧
      ∀ j : ℕ, fairBits {ω | (j : ℕ∞) < T.trials ω} = (1 - T.succProb) ^ j :=
  proposition_success h hS hC0 hC (padTrial_result bs cost)

end Restarted

/-! ## Specialization to the box partition of a bounded fiber (`Partition`) -/

section PartitionUniform

variable {k m : ℕ}

/-- Fixed positive lower bound on the single-trial success probability for `Partition.partitionBoxes`,
depending only on the matrix `E`: `p_E = η_E / (2 ^ (dim ker E + 1) * s_E)`. -/
noncomputable def minSuccProb (E : Matrix (Fin k) (Fin m) ℤ) : ℝ :=
  Partition.minDensity E /
    ((2 : ℝ) ^ (Branches.kernelDim E + 1) * (Partition.maxBoxCount E : ℝ))

/-- Upper bound `⌈p_E⁻¹⌉₊` on the expected number of trials, as a natural number depending only on
`E`. -/
noncomputable def trialFactor (E : Matrix (Fin k) (Fin m) ℤ) : ℕ :=
  ⌈(minSuccProb E)⁻¹⌉₊

theorem maxBoxCount_pos (E : Matrix (Fin k) (Fin m) ℤ) : 0 < Partition.maxBoxCount E := by
  unfold Partition.maxBoxCount
  exact pow_pos (lt_of_lt_of_le zero_lt_one (Partition.one_le_uniformThreshold E)) _

theorem minSuccProb_pos (E : Matrix (Fin k) (Fin m) ℤ) : 0 < minSuccProb E := by
  unfold minSuccProb
  have hη : 0 < Partition.minDensity E := Partition.minDensity_pos E
  have hs : (0 : ℝ) < Partition.maxBoxCount E := by exact_mod_cast maxBoxCount_pos E
  positivity

theorem ofReal_minSuccProb_ne_zero (E : Matrix (Fin k) (Fin m) ℤ) :
    ENNReal.ofReal (minSuccProb E) ≠ 0 :=
  (ENNReal.ofReal_pos.2 (minSuccProb_pos E)).ne'

theorem inv_minSuccProb_le_trialFactor (E : Matrix (Fin k) (Fin m) ℤ) :
    (minSuccProb E)⁻¹ ≤ (trialFactor E : ℝ) :=
  Nat.le_ceil _

theorem one_le_trialFactor (E : Matrix (Fin k) (Fin m) ℤ) : 1 ≤ trialFactor E := by
  have hpos : 0 < (minSuccProb E)⁻¹ := inv_pos.2 (minSuccProb_pos E)
  exact Nat.ceil_pos.2 hpos

theorem minSuccProb_eq_half_of_kernelDim_zero {E : Matrix (Fin k) (Fin m) ℤ}
    (h : Branches.kernelDim E = 0) : minSuccProb E = 2⁻¹ := by
  rw [minSuccProb, Partition.minDensity_eq_one_of_kernelDim_zero h,
    Partition.maxBoxCount_eq_one_of_kernelDim_zero h, h]
  norm_num

open Classical in
/-- Single-trial output mass for `Partition.partitionBoxes E h`. -/
theorem partition_fairBits_result_eq_some {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax E h)) {T : Trial (Fin m → ℕ)}
    (hT : ∀ ω, T.result ω =
      Padding.decode (Partition.partitionBoxes E h)
        (takeBits ω (Padding.wordLen (Partition.partitionBoxes E h))))
    (x : Fin m → ℕ) :
    fairBits {ω | T.result ω = some x} =
      if x ∈ fiber E h then
        (2⁻¹ : ℝ≥0∞) ^ Padding.wordLen (Partition.partitionBoxes E h)
      else 0 :=
  fairBits_result_eq_some (Partition.partitionBoxes_represents hb) hT x

/-- Single-trial success probability `p = |F_E(h)| * 2⁻¹ ^ q` for `Partition.partitionBoxes E h`. -/
theorem partition_succProb_eq {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax E h)) {T : Trial (Fin m → ℕ)}
    (hT : ∀ ω, T.result ω =
      Padding.decode (Partition.partitionBoxes E h)
        (takeBits ω (Padding.wordLen (Partition.partitionBoxes E h)))) :
    T.succProb =
      ((fiber E h).ncard : ℝ≥0∞) *
        (2⁻¹ : ℝ≥0∞) ^ Padding.wordLen (Partition.partitionBoxes E h) :=
  succProb_eq (Partition.partitionBoxes_represents hb) hT

/-- Fixed positive lower bound `minSuccProb E ≤ p` for every bounded nonempty fiber `fiber E h`. -/
theorem partition_minSuccProb_le {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax E h)) (hne : (fiber E h).Nonempty) {T : Trial (Fin m → ℕ)}
    (hT : ∀ ω, T.result ω =
      Padding.decode (Partition.partitionBoxes E h)
        (takeBits ω (Padding.wordLen (Partition.partitionBoxes E h)))) :
    ENNReal.ofReal (minSuccProb E) ≤ T.succProb :=
  succProb_ge_of_densityBound_le
    (Partition.partitionBoxes_represents hb)
    hne
    (Partition.minDensity_pos E)
    (Partition.partitionBoxes_densityBound hb)
    (Partition.partitionBoxes_maxDim_le E h)
    (Partition.partitionBoxes_length_le E h)
    hT

/-- Real-valued form `minSuccProb E ≤ T.succProb.toReal`. -/
theorem partition_minSuccProb_le_toReal {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax E h)) (hne : (fiber E h).Nonempty) {T : Trial (Fin m → ℕ)}
    (hT : ∀ ω, T.result ω =
      Padding.decode (Partition.partitionBoxes E h)
        (takeBits ω (Padding.wordLen (Partition.partitionBoxes E h)))) :
    minSuccProb E ≤ T.succProb.toReal := by
  have h1 := partition_minSuccProb_le hb hne hT
  have h2 := ENNReal.toReal_mono T.succProb_ne_top h1
  rwa [ENNReal.toReal_ofReal (minSuccProb_pos E).le] at h2

/-- Exact uniform output on `fiber E h` after independent restarts. -/
theorem partition_uniformOutput {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax E h)) {T : Trial (Fin m → ℕ)}
    (hT : ∀ ω, T.result ω =
      Padding.decode (Partition.partitionBoxes E h)
        (takeBits ω (Padding.wordLen (Partition.partitionBoxes E h)))) :
    UniformOutput fairBits T.output (fiber E h) :=
  uniformOutput_of_decode (Partition.partitionBoxes_represents hb) hT

/-- Almost sure stopping for every bounded nonempty fiber `fiber E h`. -/
theorem partition_halts {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax E h)) (hne : (fiber E h).Nonempty) {T : Trial (Fin m → ℕ)}
    (hT : ∀ ω, T.result ω =
      Padding.decode (Partition.partitionBoxes E h)
        (takeBits ω (Padding.wordLen (Partition.partitionBoxes E h)))) :
    fairBits {ω | T.output ω = none} = 0 :=
  halts_of_decode (Partition.partitionBoxes_represents hb) hne hT

/-- Fixed upper bound `E J ≤ (minSuccProb E)⁻¹` on the expected number of trials. -/
theorem partition_lintegral_trials_le {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax E h)) (hne : (fiber E h).Nonempty) {T : Trial (Fin m → ℕ)}
    (hT : ∀ ω, T.result ω =
      Padding.decode (Partition.partitionBoxes E h)
        (takeBits ω (Padding.wordLen (Partition.partitionBoxes E h)))) :
    ∫⁻ ω, (T.trials ω : ℝ≥0∞) ∂fairBits ≤ ENNReal.ofReal (minSuccProb E)⁻¹ := by
  rw [T.lintegral_trials]
  have hinv := ENNReal.inv_le_inv.2 (partition_minSuccProb_le hb hne hT)
  rwa [ENNReal.ofReal_inv_of_pos (minSuccProb_pos E)]

/-- Expected total cost bound: if one trial costs at most `K` in expectation, then restarting until
success has expected total cost at most `trialFactor E * K`. -/
theorem partition_lintegral_totalCost_le {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax E h)) (hne : (fiber E h).Nonempty) {T : Trial (Fin m → ℕ)}
    (hT : ∀ ω, T.result ω =
      Padding.decode (Partition.partitionBoxes E h)
        (takeBits ω (Padding.wordLen (Partition.partitionBoxes E h))))
    {K : ℝ≥0∞} (hK : ∫⁻ ω, (T.cost ω : ℝ≥0∞) ∂fairBits ≤ K) :
    ∫⁻ ω, T.totalCost ω ∂fairBits ≤ (trialFactor E : ℝ≥0∞) * K := by
  have hp := partition_minSuccProb_le hb hne hT
  have h1 : ∫⁻ ω, T.totalCost ω ∂fairBits ≤ K / ENNReal.ofReal (minSuccProb E) :=
    T.lintegral_restartSum_le (T.determined_cost.comp _).measurable hK hp
  refine h1.trans ?_
  rw [div_eq_mul_inv, mul_comm, ← ENNReal.ofReal_inv_of_pos (minSuccProb_pos E)]
  refine mul_le_mul_left ?_ K
  have hle := ENNReal.ofReal_le_ofReal (inv_minSuccProb_le_trialFactor E)
  simpa using hle

/-- Natural-number per-trial bound version: if `T.cost ω ≤ K` pointwise, then the expected total
cost is at most `(trialFactor E * K : ℕ)`. -/
theorem partition_lintegral_totalCost_le_nat {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax E h)) (hne : (fiber E h).Nonempty) {T : Trial (Fin m → ℕ)}
    (hT : ∀ ω, T.result ω =
      Padding.decode (Partition.partitionBoxes E h)
        (takeBits ω (Padding.wordLen (Partition.partitionBoxes E h))))
    {K : ℕ} (hK : ∀ ω, T.cost ω ≤ K) :
    ∫⁻ ω, T.totalCost ω ∂fairBits ≤ ((trialFactor E * K : ℕ) : ℝ≥0∞) := by
  have hE : ∫⁻ ω, (T.cost ω : ℝ≥0∞) ∂fairBits ≤ (K : ℝ≥0∞) := by
    calc ∫⁻ ω, (T.cost ω : ℝ≥0∞) ∂fairBits
        ≤ ∫⁻ _ω, (K : ℝ≥0∞) ∂fairBits := lintegral_mono fun ω => by exact_mod_cast hK ω
      _ = (K : ℝ≥0∞) := by simp
  simpa [Nat.cast_mul] using partition_lintegral_totalCost_le hb hne hT hE

/-- Packaged uniform sampling theorem for `Partition.partitionBoxes E h`:
for fixed `E`, there is a positive constant `p_E > 0` (`minSuccProb E`) such that for every `h`
with bounded nonempty `fiber E h` and every trial `T` whose result agrees with `Padding.decode` on
`Partition.partitionBoxes E h`, one trial succeeds with probability `p = |F_E(h)| * 2⁻¹ ^ q ≥ p_E`,
restarting produces the exact uniform distribution on `fiber E h`, halts almost surely, and has
mean trial count `p⁻¹ ≤ p_E⁻¹`. -/
theorem partition_uniform_sampling (E : Matrix (Fin k) (Fin m) ℤ) :
    ∃ p_E : ℝ, 0 < p_E ∧
      ∀ (h : Fin k → ℤ), Bornology.IsBounded (relax E h) → (fiber E h).Nonempty →
        ∀ (T : Trial (Fin m → ℕ)),
          (∀ ω, T.result ω =
            Padding.decode (Partition.partitionBoxes E h)
              (takeBits ω (Padding.wordLen (Partition.partitionBoxes E h)))) →
          T.succProb =
            ((fiber E h).ncard : ℝ≥0∞) *
              (2⁻¹ : ℝ≥0∞) ^ Padding.wordLen (Partition.partitionBoxes E h) ∧
          ENNReal.ofReal p_E ≤ T.succProb ∧
          UniformOutput fairBits T.output (fiber E h) ∧
          fairBits {ω | T.output ω = none} = 0 ∧
          ∫⁻ ω, (T.trials ω : ℝ≥0∞) ∂fairBits = T.succProb⁻¹ ∧
          ∫⁻ ω, (T.trials ω : ℝ≥0∞) ∂fairBits ≤ ENNReal.ofReal p_E⁻¹ :=
  ⟨minSuccProb E, minSuccProb_pos E, fun _ hb hne _ hT =>
    ⟨partition_succProb_eq hb hT,
     partition_minSuccProb_le hb hne hT,
     partition_uniformOutput hb hT,
     partition_halts hb hne hT,
     Trial.lintegral_trials _,
     partition_lintegral_trials_le hb hne hT⟩⟩

end PartitionUniform

/-! ## Boundary examples -/

section Examples

/-- Single point `[Box.point 7]`: `q = 0`, single-trial success probability `p = 1`, uniform output
on `{7}`, almost sure stopping, and `E J = 1`. -/
example :
    let T := padTrial [Box.point 7] (fun _ => 0)
    T.succProb = 1 ∧
      UniformOutput fairBits T.output {7} ∧
      fairBits {ω | T.output ω = none} = 0 ∧
      ∫⁻ ω, (T.trials ω : ℝ≥0∞) ∂fairBits = 1 := by
  intro T
  have hrep : Box.Represents [Box.point 7] {7} := Box.represents_point 7
  have hne : ({7} : Set ℕ).Nonempty := ⟨7, rfl⟩
  have hq : Padding.wordLen [Box.point 7] = 0 := by decide
  have hp : T.succProb = 1 := by
    rw [succProb_eq hrep (padTrial_result _ _), hq, pow_zero, mul_one, Set.ncard_singleton,
      Nat.cast_one]
  refine ⟨hp, uniformOutput_of_decode hrep (padTrial_result _ _),
    halts_of_decode hrep hne (padTrial_result _ _), ?_⟩
  rw [T.lintegral_trials, hp, inv_one]

/-- Empty list `[]` representing `∅`: `q = 0`, `p = 0`, and restarting never stops. -/
example :
    let T := padTrial ([] : List (Box ℕ)) (fun _ => 0)
    T.succProb = 0 ∧ fairBits {ω | T.output ω = none} = 1 := by
  intro T
  have hrep : Box.Represents ([] : List (Box ℕ)) ∅ := Box.represents_nil.2 rfl
  have hp : T.succProb = 0 := by
    rw [succProb_eq hrep (padTrial_result _ _), Set.ncard_empty, Nat.cast_zero, zero_mul]
  refine ⟨hp, ?_⟩
  rw [T.fairBits_output_none_eq, hp, ENNReal.zero_div, tsub_zero]

/-- Paper's three-branch example (`Padding.exBranches`): `q = 5`, 12 valid words out of 32, so
`p = 12 * 2⁻¹ ^ 5 = 3 / 8` and `E J = 8 / 3`. -/
example :
    let T := padTrial Padding.exBranches (fun _ => 0)
    T.succProb = 12 * (2⁻¹ : ℝ≥0∞) ^ 5 := by
  intro T
  have hq : Padding.wordLen Padding.exBranches = 5 := by decide
  have hcard : (Finset.univ.filter fun w : Fin 5 → Bool =>
      (Padding.decode Padding.exBranches (List.ofFn w)).isSome).card = 12 := by decide
  unfold Trial.succProb
  have heq : {ω | T.result ω ≠ none} =
      {ω | (Padding.decode Padding.exBranches (takeBits ω 5)).isSome = true} := by
    ext ω
    simp [T, padTrial, Trial.ofWord, hq, Option.isSome_iff_ne_none]
  rw [heq, Bits.fairBits_takeBits_mem 5
    (fun u => (Padding.decode Padding.exBranches u).isSome = true)]
  simpa using congrArg (fun n : ℕ => (n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 5) hcard

/-- Zero columns (`m = 0`, `E = 0`, `h = ![0]`): `minSuccProb E = 1 / 2`, and `padTrial` on
`Partition.partitionBoxes E h` has uniform output and halts almost surely. -/
example :
    let E : Matrix (Fin 1) (Fin 0) ℤ := 0
    let h : Fin 1 → ℤ := ![0]
    let T := padTrial (Partition.partitionBoxes E h) (fun _ => 0)
    minSuccProb E = 2⁻¹ ∧
      ENNReal.ofReal (minSuccProb E) ≤ T.succProb ∧
      UniformOutput fairBits T.output (fiber E h) ∧
      fairBits {ω | T.output ω = none} = 0 := by
  intro E h T
  have hdim : Branches.kernelDim E = 0 := Nat.eq_zero_of_le_zero (Partition.kernelDim_le E)
  have hb : Bornology.IsBounded (relax E h) :=
    (Bornology.isBounded_singleton (x := (Fin.elim0 : Fin 0 → ℝ))).subset
      fun x _ => Set.mem_singleton_iff.2 (Subsingleton.elim x _)
  have hne : (fiber E h).Nonempty :=
    ⟨Fin.elim0, by funext i; fin_cases i; simp [E, h, Matrix.mulVec, dotProduct]⟩
  exact ⟨minSuccProb_eq_half_of_kernelDim_zero hdim,
    partition_minSuccProb_le hb hne (padTrial_result _ _),
    partition_uniformOutput hb (padTrial_result _ _),
    partition_halts hb hne (padTrial_result _ _)⟩

/-- Positive-dimensional bounded system (`x₀ + x₁ = 5`): `0 < minSuccProb E ≤ p`, exact uniform
output on `fiber E h`, and almost sure stopping. -/
example :
    let E : Matrix (Fin 1) (Fin 2) ℤ := !![1, 1]
    let h : Fin 1 → ℤ := ![5]
    let T := padTrial (Partition.partitionBoxes E h) (fun _ => 0)
    0 < minSuccProb E ∧
      ENNReal.ofReal (minSuccProb E) ≤ T.succProb ∧
      UniformOutput fairBits T.output (fiber E h) ∧
      fairBits {ω | T.output ω = none} = 0 := by
  intro E h T
  have hb : Bornology.IsBounded (relax E h) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨5, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    have h0 := congrFun hx.1 0
    simp [E, h, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    have hnn0 := hx.2 0; have hnn1 := hx.2 1
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.2 j)]
    fin_cases j <;> dsimp <;> linarith
  have hne : (fiber E h).Nonempty := by
    refine ⟨![5, 0], ?_⟩
    funext i; fin_cases i; simp [E, h, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨minSuccProb_pos E,
    partition_minSuccProb_le hb hne (padTrial_result _ _),
    partition_uniformOutput hb (padTrial_result _ _),
    partition_halts hb hne (padTrial_result _ _)⟩

end Examples

end LinearFiber.Uniform
