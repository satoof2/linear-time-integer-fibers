module

public import LinearFiber.Bits
public import Mathlib.Basic.Real.ENatENNReal

/-!
# Entropy lower bound for fair-bit samplers

An algorithm that reads independent fair bits is modelled by a stopping rule `τ` (it stops after
`τ ω = n` bits, or never: `τ ω = ⊤`) and an output `out` that is known when it stops
(`OutputKnown`). The words at which it stops (`leaves τ`) form a prefix-free set, and a leaf `u`
has probability `2⁻¹ ^ |u|`.

* `lintegral_eq`: the expected number of bits read is `∑_{leaves u} |u| 2^{-|u|}`, plus `∞` if the
  rule fails to stop with positive probability.
* `two_inv_pow_le_outLaw`: a leaf has probability at most the probability of its output, since
  `outLaw τ out y = ∑_{leaves u with output y} 2^{-|u|}` (`outLaw_eq_tsum`). Hence its length is at
  least the information `-log₂ p(y)` of its output (`info_le_length`).
* `tsum_outLaw_mul_info_le`: grouping the leaves by output gives the entropy bound
  `∑_y p(y) (-log₂ p(y)) ≤ E[τ]`.
* For an exactly uniform output on a finite nonempty set `F`, every leaf has length at least
  `log₂ |F|` (`logb_ncard_le_length`), so every run reads at least `log₂ |F|` bits
  (`logb_ncard_le_stop`) and `log₂ |F| ≤ E[τ]` (`logb_ncard_le_lintegral`), even when `E[τ] = ∞`.
  The version `logb_ncard_le_lintegral_of_halts` assumes, as in the paper, that the algorithm halts
  almost surely and allows an arbitrary output on non-stopping runs; the version
  `logb_ncard_le_lintegral` needs no halting assumption but no output without stopping.
* `ReadsBits` ties these statements to `Execution`: the bits read are those of a stopping rule
  and the sample is known when it stops. Then the fair-bit bound `FairBitSpec` is tight up to its
  constant (`ReadsBits.logb_ncard_le_lintegral_bitsRead`, `samplerSpec_logb_ncard_le_bitsRead`,
  `fairBitSpec_bitsRead_mem`).
* Restarting a `Trial` until success is such a stopping rule (`Retry.stopAt`, the bits read until
  the first success), its output is known when it stops and its bit count is `Trial.totalUsed`
  (`Retry.readsBits_ofTrial`). So `Execution.ofTrial` meets `ReadsBits` without further
  assumptions, and an exactly uniform restarted trial reads at least `log₂ |F|` bits in expectation
  (`Retry.logb_ncard_le_totalUsed`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace LinearFiber.Lower

open Bits
open Reuse (cyl)

variable {β : Type*} {τ : (ℕ → Bool) → ℕ∞} {out : (ℕ → Bool) → β}

/-! ## Leaves and their outputs -/

/-- The output is known when the rule stops: it depends only on the bits read. -/
def OutputKnown (τ : (ℕ → Bool) → ℕ∞) (out : (ℕ → Bool) → β) : Prop :=
  ∀ ω ω' (n : ℕ), τ ω = n → (∀ i < n, ω i = ω' i) → out ω' = out ω

/-- The leaves of the rule: words `u` such that the rule stops exactly at the end of `u` on every
stream starting with `u`. They form a prefix-free set (`isPrefixFree_leaves`). -/
abbrev leaves (τ : (ℕ → Bool) → ℕ∞) : Set (List Bool) := stopWords τ univ

theorem isPrefixFree_leaves (τ : (ℕ → Bool) → ℕ∞) :
    InformationTheory.IsPrefixFree (leaves τ) :=
  isPrefixFree_stopWords τ univ

/-- A stream starting with the word `u`. -/
def fill (u : List Bool) : ℕ → Bool := fun i => u.getD i false

theorem fill_mem_cyl (u : List Bool) : fill u ∈ cyl u := fun i h => by
  simp [fill, List.getElem?_eq_getElem h]

/-- The output at the leaf `u`. -/
def leafOut (out : (ℕ → Bool) → β) (u : List Bool) : β := out (fill u)

theorem out_eq_leafOut (hout : OutputKnown τ out) {u : List Bool} (hu : u ∈ leaves τ)
    {ω : ℕ → Bool} (hω : ω ∈ cyl u) : out ω = leafOut out u := by
  have hag : ∀ i < u.length, fill u i = ω i := fun i hi => by
    rw [fill_mem_cyl u i hi, hω i hi]
  exact hout (fill u) ω u.length (hu (fill u) (fill_mem_cyl u)).1 hag

theorem leaf_of_stop (hτ : IsStoppingRule τ) {ω : ℕ → Bool} {n : ℕ} (hn : τ ω = n) :
    takeBits ω n ∈ leaves τ :=
  takeBits_mem_stopWords hτ (isKnownAt_univ τ) hn trivial

theorem isKnownAt_out (hout : OutputKnown τ out) (y : β) : IsKnownAt τ {ω | out ω = y} :=
  fun ω ω' n hn h (hω : out ω = y) => (hout ω ω' n hn h).trans hω

theorem stopWords_out (hout : OutputKnown τ out) (y : β) :
    stopWords τ {ω | out ω = y} = leaves τ ∩ {u | leafOut out u = y} := by
  ext u
  constructor
  · intro hu
    have hl : u ∈ leaves τ := fun ω hω => ⟨(hu ω hω).1, trivial⟩
    exact ⟨hl, (hu (fill u) (fill_mem_cyl u)).2⟩
  · rintro ⟨hu, hy⟩ ω hω
    exact ⟨(hu ω hω).1, (out_eq_leafOut hout hu hω).trans hy⟩

/-! ## The law of the output -/

/-- Probability that the rule stops with output `y`. -/
noncomputable def outLaw (τ : (ℕ → Bool) → ℕ∞) (out : (ℕ → Bool) → β) (y : β) : ℝ≥0∞ :=
  fairBits {ω | ∃ n : ℕ, τ ω = n ∧ out ω = y}

theorem measurableSet_outLaw (hτ : IsStoppingRule τ) (hout : OutputKnown τ out) (y : β) :
    MeasurableSet {ω | ∃ n : ℕ, τ ω = n ∧ out ω = y} :=
  measurableSet_stop' hτ (isKnownAt_out hout y)

/-- **Aggregation to outputs.** The probability of the output `y` is the total probability of the
leaves with output `y`. -/
theorem outLaw_eq_tsum (hτ : IsStoppingRule τ) (hout : OutputKnown τ out) (y : β) :
    outLaw τ out y = ∑' u : ↥(leaves τ ∩ {u | leafOut out u = y}), 2⁻¹ ^ u.1.length := by
  rw [outLaw, ← stopWords_out hout y]
  exact fairBits_stop hτ (isKnownAt_out hout y)

open Classical in
theorem outLaw_eq_tsum_ite (hτ : IsStoppingRule τ) (hout : OutputKnown τ out) (y : β) :
    outLaw τ out y =
      ∑' u, if u ∈ leaves τ ∧ leafOut out u = y then (2⁻¹ : ℝ≥0∞) ^ u.length else 0 := by
  rw [outLaw_eq_tsum hτ hout,
    tsum_subtype (leaves τ ∩ {u | leafOut out u = y}) fun u : List Bool => (2⁻¹ : ℝ≥0∞) ^ u.length]
  refine tsum_congr fun u => ?_
  simp only [Set.indicator_apply, mem_inter_iff, mem_ofPred_eq]

/-- **Leaf bound.** A leaf has probability at most the probability of its output. -/
theorem two_inv_pow_le_outLaw (hout : OutputKnown τ out) {u : List Bool} (hu : u ∈ leaves τ) :
    2⁻¹ ^ u.length ≤ outLaw τ out (leafOut out u) := by
  rw [← Reuse.bits_cyl u]
  exact measure_mono fun ω hω => ⟨u.length, (hu ω hω).1, out_eq_leafOut hout hu hω⟩

/-! ## Expected length -/

theorem not_exists_natCast_eq_iff {a : ℕ∞} : (¬∃ n : ℕ, a = n) ↔ a = ⊤ := by
  induction a using ENat.recTopCoe <;> simp

theorem measurableSet_top (hτ : IsStoppingRule τ) : MeasurableSet {ω | τ ω = ⊤} := by
  have h := (measurableSet_stop' hτ (isKnownAt_univ τ)).compl
  convert h using 1
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, mem_univ, and_true]
  exact not_exists_natCast_eq_iff.symm

/-- **Mean length.** The expected number of bits read is the sum of `|u| 2^{-|u|}` over the
leaves, plus `∞` times the probability of never stopping. -/
theorem lintegral_eq (hτ : IsStoppingRule τ) :
    ∫⁻ ω, (τ ω : ℝ≥0∞) ∂fairBits =
      (∑' u : leaves τ, (u.1.length : ℝ≥0∞) * 2⁻¹ ^ u.1.length) +
        ∞ * fairBits {ω | τ ω = ⊤} := by
  have hS : MeasurableSet {ω | ∃ n : ℕ, τ ω = n ∧ ω ∈ (univ : Set (ℕ → Bool))} :=
    measurableSet_stop' hτ (isKnownAt_univ τ)
  have hSc : {ω | ∃ n : ℕ, τ ω = n ∧ ω ∈ (univ : Set (ℕ → Bool))}ᶜ = {ω | τ ω = ⊤} := by
    ext ω
    simp only [mem_compl_iff, mem_ofPred_eq, mem_univ, and_true]
    exact not_exists_natCast_eq_iff
  rw [← lintegral_add_compl _ hS, hSc, stop_eq_biUnion_cyl' hτ (isKnownAt_univ τ),
    biUnion_eq_iUnion]
  congr 1
  · rw [lintegral_iUnion (fun u => Reuse.measurableSet_cyl _)
      (fun (a b : leaves τ) hab => Reuse.pairwiseDisjoint_cyl (isPrefixFree_leaves τ) a.2 b.2
        (Subtype.coe_injective.ne hab))]
    refine tsum_congr fun u => ?_
    rw [setLIntegral_congr_fun (Reuse.measurableSet_cyl _)
        (g := fun _ => (u.1.length : ℝ≥0∞)) fun ω hω => by
          simp only [(u.2 ω hω).1, ENat.toENNReal_coe],
      setLIntegral_const, fairBits_eq_bits, Reuse.bits_cyl]
  · rw [setLIntegral_congr_fun (measurableSet_top hτ) (g := fun _ => ∞)
        fun ω (hω : τ ω = ⊤) => by simp [hω],
      setLIntegral_const]

theorem tsum_leaves_le_lintegral (hτ : IsStoppingRule τ) :
    ∑' u : leaves τ, (u.1.length : ℝ≥0∞) * 2⁻¹ ^ u.1.length ≤ ∫⁻ ω, (τ ω : ℝ≥0∞) ∂fairBits := by
  rw [lintegral_eq hτ]
  exact le_self_add

/-- If the rule stops almost surely, the expected length is the sum over the leaves. -/
theorem lintegral_eq_of_halts (hτ : IsStoppingRule τ) (hhalt : fairBits {ω | τ ω = ⊤} = 0) :
    ∫⁻ ω, (τ ω : ℝ≥0∞) ∂fairBits = ∑' u : leaves τ, (u.1.length : ℝ≥0∞) * 2⁻¹ ^ u.1.length := by
  rw [lintegral_eq hτ, hhalt, mul_zero, add_zero]

/-- If the rule fails to stop with positive probability, the expected length is infinite. -/
theorem lintegral_eq_top (hτ : IsStoppingRule τ) (h : fairBits {ω | τ ω = ⊤} ≠ 0) :
    ∫⁻ ω, (τ ω : ℝ≥0∞) ∂fairBits = ∞ := by
  rw [lintegral_eq hτ, ENNReal.top_mul h, add_top]

/-! ## Entropy bound -/

/-- The information `-log₂ p` of an event of probability `p`, as an extended real (`0` at `p = 0`
by the convention `log 0 = 0`; this does not matter below, since it is weighted by `p`). -/
noncomputable def info (p : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal (-Real.logb 2 p.toReal)

/-- An event containing a cylinder of length `n` has information at most `n`. -/
theorem info_le_of_two_inv_pow_le {p : ℝ≥0∞} {n : ℕ} (h : 2⁻¹ ^ n ≤ p) : info p ≤ n := by
  rcases eq_or_ne p ∞ with rfl | hp
  · simp [info]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  rw [ENNReal.toReal_natCast, neg_le]
  have h' : (2 : ℝ) ^ (-(n : ℝ)) ≤ p.toReal := by
    have := (ENNReal.toReal_le_toReal (by simp) hp).mpr h
    rwa [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow,
      ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)] at this
  exact (Real.le_logb_iff_rpow_le (by norm_num) ((Real.rpow_pos_of_pos (by norm_num) _).trans_le
    h')).mpr h'

/-- The length of a leaf is at least the information of its output. -/
theorem info_le_length (hout : OutputKnown τ out) {u : List Bool} (hu : u ∈ leaves τ) :
    info (outLaw τ out (leafOut out u)) ≤ u.length :=
  info_le_of_two_inv_pow_le (two_inv_pow_le_outLaw hout hu)

/-- **Entropy bound.** The entropy `∑_y p(y) (-log₂ p(y))` of the output law is at most the
expected number of bits read. The output law may have total mass below `1` if the rule does not
stop almost surely; the expectation may be infinite. -/
theorem tsum_outLaw_mul_info_le (hτ : IsStoppingRule τ) (hout : OutputKnown τ out) :
    ∑' y, outLaw τ out y * info (outLaw τ out y) ≤ ∫⁻ ω, (τ ω : ℝ≥0∞) ∂fairBits := by
  classical
  calc ∑' y, outLaw τ out y * info (outLaw τ out y)
      = ∑' y, ∑' u, if leafOut out u = y then
          (if u ∈ leaves τ then 2⁻¹ ^ u.length * info (outLaw τ out (leafOut out u)) else 0) else 0 := by
        refine tsum_congr fun y => ?_
        conv_lhs => enter [1]; rw [outLaw_eq_tsum_ite hτ hout]
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun u => ?_
        by_cases hy : leafOut out u = y
        · subst hy
          by_cases hu : u ∈ leaves τ <;> simp [hu]
        · simp [hy]
    _ = ∑' u, if u ∈ leaves τ then 2⁻¹ ^ u.length * info (outLaw τ out (leafOut out u)) else 0 := by
        rw [tsum_comm]
        refine tsum_congr fun u => ?_
        simp_rw [eq_comm (a := leafOut out u)]
        exact tsum_ite_eq _ _
    _ ≤ ∑' u, if u ∈ leaves τ then (u.length : ℝ≥0∞) * 2⁻¹ ^ u.length else 0 := by
        refine tsum_le_tsum fun u => ?_
        split_ifs with hu
        · rw [mul_comm]
          exact mul_le_mul_left (info_le_length hout hu) _
        · exact le_rfl
    _ = ∑' u : leaves τ, (u.1.length : ℝ≥0∞) * 2⁻¹ ^ u.1.length := by
        rw [tsum_subtype (leaves τ) fun u : List Bool => (u.length : ℝ≥0∞) * 2⁻¹ ^ u.length]
        refine tsum_congr fun u => ?_
        simp only [Set.indicator_apply]
    _ ≤ ∫⁻ ω, (τ ω : ℝ≥0∞) ∂fairBits := tsum_leaves_le_lintegral hτ

/-! ## Uniform output -/

section Uniform

variable {α : Type*} {out : (ℕ → Bool) → Option α} {F : Set α}

/-- Outputs are produced only after stopping. -/
def Silent (τ : (ℕ → Bool) → ℕ∞) (out : (ℕ → Bool) → Option α) : Prop :=
  ∀ ω, τ ω = ⊤ → out ω = none

theorem outLaw_some (hsilent : Silent τ out) (x : α) :
    outLaw τ out (some x) = fairBits (out ⁻¹' {some x}) := by
  unfold outLaw
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
  refine ⟨fun ⟨_, _, h⟩ => h, fun h => ?_⟩
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp fun ht => by simp [hsilent ω ht] at h
  exact ⟨n, hn.symm, h⟩

/-- **Uniform leaf bound.** If the output is exactly uniform on a finite nonempty set `F`, every
leaf has length at least `log₂ |F|`. -/
theorem logb_ncard_le_length (hτ : IsStoppingRule τ) (hout : OutputKnown τ out)
    (hsilent : Silent τ out) (hF : F.Finite) (hne : F.Nonempty)
    (hU : UniformOutput fairBits out F) {u : List Bool} (hu : u ∈ leaves τ) :
    Real.logb 2 F.ncard ≤ u.length := by
  have hleaf := two_inv_pow_le_outLaw hout hu
  have hpos : (0 : ℝ≥0∞) < 2⁻¹ ^ u.length := ENNReal.pow_pos (by simp) _
  cases ho : leafOut out u with
  | none =>
    exfalso
    have hm : ∀ x, MeasurableSet (out ⁻¹' {some x}) := fun x => by
      have := measurableSet_outLaw hτ hout (some x)
      convert this using 1
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      refine ⟨fun h => ?_, fun ⟨_, _, h⟩ => h⟩
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp fun ht => by simp [hsilent ω ht] at h
      exact ⟨n, hn.symm, h⟩
    have h0 := hU.measure_none hF hne hm
    have : outLaw τ out none ≤ 0 :=
      h0 ▸ measure_mono fun ω ⟨_, _, h⟩ => (h : out ω = none)
    rw [ho] at hleaf
    exact absurd (hleaf.trans this) (not_le.mpr hpos)
  | some x =>
    rw [ho, outLaw_some hsilent, hU x] at hleaf
    split_ifs at hleaf with hx
    · have hcard : 0 < F.ncard := (Set.ncard_pos hF).mpr hne
      have hle : F.ncard ≤ 2 ^ u.length := by
        rw [← ENNReal.inv_pow, ENNReal.inv_le_inv] at hleaf
        exact_mod_cast hleaf
      calc Real.logb 2 F.ncard ≤ Real.logb 2 ((2 : ℝ) ^ u.length) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hcard) (by exact_mod_cast hle)
        _ = u.length := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    · exact absurd hleaf (not_le.mpr hpos)

/-- Every run of an exactly uniform sampler reads at least `log₂ |F|` bits (`∞` if it does not
stop). -/
theorem logb_ncard_le_stop (hτ : IsStoppingRule τ) (hout : OutputKnown τ out)
    (hsilent : Silent τ out) (hF : F.Finite) (hne : F.Nonempty)
    (hU : UniformOutput fairBits out F) (ω : ℕ → Bool) :
    ENNReal.ofReal (Real.logb 2 F.ncard) ≤ (τ ω : ℝ≥0∞) := by
  by_cases ht : τ ω = ⊤
  · simp [ht]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ht
  have h := logb_ncard_le_length hτ hout hsilent hF hne hU (leaf_of_stop hτ hn.symm)
  rw [takeBits_length] at h
  rw [← hn, ENat.toENNReal_coe]
  exact ENNReal.ofReal_le_of_le_toReal (by simpa using h)

/-- **Entropy lower bound, uniform case.** An exactly uniform sampler on a finite nonempty set `F`
reads at least `log₂ |F|` fair bits in expectation. No halting assumption is needed: if it does not
stop almost surely, the expectation is `∞`. -/
theorem logb_ncard_le_lintegral (hτ : IsStoppingRule τ) (hout : OutputKnown τ out)
    (hsilent : Silent τ out) (hF : F.Finite) (hne : F.Nonempty)
    (hU : UniformOutput fairBits out F) :
    ENNReal.ofReal (Real.logb 2 F.ncard) ≤ ∫⁻ ω, (τ ω : ℝ≥0∞) ∂fairBits := by
  calc ENNReal.ofReal (Real.logb 2 F.ncard)
      = ∫⁻ _, ENNReal.ofReal (Real.logb 2 F.ncard) ∂fairBits := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono fun ω => logb_ncard_le_stop hτ hout hsilent hF hne hU ω

/-- The output with non-stopping runs sent to `none`. -/
def silence (τ : (ℕ → Bool) → ℕ∞) (out : (ℕ → Bool) → Option α) : (ℕ → Bool) → Option α :=
  fun ω => if τ ω = ⊤ then none else out ω

theorem silent_silence (τ : (ℕ → Bool) → ℕ∞) (out : (ℕ → Bool) → Option α) :
    Silent τ (silence τ out) := fun ω h => by simp [silence, h]

theorem outputKnown_silence (hτ : IsStoppingRule τ) (hout : OutputKnown τ out) :
    OutputKnown τ (silence τ out) := by
  intro ω ω' n hn h
  simp only [silence, hn, hτ ω ω' n hn h, ENat.natCast_ne_top, ite_false]
  exact hout ω ω' n hn h

theorem uniformOutput_silence (hhalt : fairBits {ω | τ ω = ⊤} = 0)
    (hU : UniformOutput fairBits out F) : UniformOutput fairBits (silence τ out) F := by
  intro x
  rw [← hU x, ← measure_sdiff_null (s := silence τ out ⁻¹' _) hhalt,
    ← measure_sdiff_null (s := out ⁻¹' _) hhalt]
  congr 1
  ext ω
  simp only [mem_sdiff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, silence]
  constructor <;> rintro ⟨h, ht⟩ <;> simp_all

/-- **Entropy lower bound, uniform case, as in the paper.** An exactly uniform sampler on a finite
nonempty set `F` that halts almost surely reads at least `log₂ |F|` fair bits in expectation. -/
theorem logb_ncard_le_lintegral_of_halts (hτ : IsStoppingRule τ) (hout : OutputKnown τ out)
    (hhalt : fairBits {ω | τ ω = ⊤} = 0) (hF : F.Finite) (hne : F.Nonempty)
    (hU : UniformOutput fairBits out F) :
    ENNReal.ofReal (Real.logb 2 F.ncard) ≤ ∫⁻ ω, (τ ω : ℝ≥0∞) ∂fairBits :=
  logb_ncard_le_lintegral hτ (outputKnown_silence hτ hout) (silent_silence τ out) hF hne
    (uniformOutput_silence hhalt hU)

end Uniform

/-! ## Executions -/

/-- The random phase of `run` reads the bits of the stopping rule `τ`, its sample is known when
`τ` stops, and it returns no sample when `τ` does not stop. -/
structure ReadsBits {α : Type*} (run : Execution α) (τ : (ℕ → Bool) → ℕ∞) : Prop where
  stopping : IsStoppingRule τ
  bitsRead_eq : ∀ ω, run.bitsRead ω = τ ω
  known : OutputKnown τ run.sample
  silent : Silent τ run.sample

theorem ReadsBits.logb_ncard_le_lintegral_bitsRead {α : Type*} {run : Execution α}
    {τ : (ℕ → Bool) → ℕ∞} (h : ReadsBits run τ) {F : Set α} (hF : F.Finite) (hne : F.Nonempty)
    (hU : UniformOutput fairBits run.sample F) :
    ENNReal.ofReal (Real.logb 2 F.ncard) ≤ ∫⁻ ω, run.bitsRead ω ∂fairBits := by
  simp_rw [h.bitsRead_eq]
  exact logb_ncard_le_lintegral h.stopping h.known h.silent hF hne hU

/-- For a sampler meeting `SamplerSpec` whose executions read fair bits through stopping rules, the
expected number of fair bits is at least `log₂ |F i|`, so the bound `FairBitSpec` is optimal up to
its additive constant. -/
theorem samplerSpec_logb_ncard_le_bitsRead {ι α : Type*} {F : ι → Set α} {len : ι → ℕ}
    {run : ι → Execution α} (hS : SamplerSpec F len run)
    (hR : ∀ i, ∃ τ, ReadsBits (run i) τ) (i : ι) (hF : (F i).Finite) (hne : (F i).Nonempty) :
    ENNReal.ofReal (Real.logb 2 (F i).ncard) ≤ ∫⁻ ω, (run i).bitsRead ω ∂fairBits := by
  obtain ⟨τ, hτ⟩ := hR i
  exact hτ.logb_ncard_le_lintegral_bitsRead hF hne (hS.uniform i hF hne)

/-- Lower and upper bound together: under `FairBitSpec` the expected number of fair bits lies
between `log₂ |F i|` and `log₂ |F i| + C`. -/
theorem fairBitSpec_bitsRead_mem {ι α : Type*} {F : ι → Set α} {len : ι → ℕ}
    {run : ι → Execution α} (hS : SamplerSpec F len run) (hB : FairBitSpec F run)
    (hR : ∀ i, ∃ τ, ReadsBits (run i) τ) :
    ∃ C : ℝ, ∀ i, (F i).Finite → (F i).Nonempty →
      ENNReal.ofReal (Real.logb 2 (F i).ncard) ≤ ∫⁻ ω, (run i).bitsRead ω ∂fairBits ∧
        ∫⁻ ω, (run i).bitsRead ω ∂fairBits ≤ ENNReal.ofReal (Real.logb 2 (F i).ncard + C) := by
  obtain ⟨C, hC⟩ := hB
  exact ⟨C, fun i hF hne => ⟨samplerSpec_logb_ncard_le_bitsRead hS hR i hF hne, hC i hF hne⟩⟩

/-! ## Restarted trials -/

/-- `ℕ∞ → ℝ≥0∞` commutes with suprema of natural numbers. -/
theorem toENNReal_iSup_natCast (a : ℕ → ℕ) :
    ((⨆ m, (a m : ℕ∞) : ℕ∞) : ℝ≥0∞) = ⨆ m, (a m : ℝ≥0∞) := by
  refine le_antisymm ?_ (iSup_le fun m => ?_)
  · rcases lt_or_eq_of_le (le_top : ⨆ m, (a m : ℕ∞) ≤ ⊤) with h | h
    · obtain ⟨j, hj⟩ := ENat.exists_eq_iSup_of_lt_top h
      rw [← hj, ENat.toENNReal_coe]
      exact le_iSup (fun m => (a m : ℝ≥0∞)) j
    · have hb := ENat.iSup_natCast_eq_top.mp h
      rw [h, ENat.toENNReal_top, ← ENNReal.iSup_natCast]
      refine iSup_le fun N => ?_
      obtain ⟨_, ⟨m, rfl⟩, hm⟩ := not_bddAbove_iff.mp hb N
      exact le_iSup_of_le m (by exact_mod_cast hm.le)
  · rw [← ENat.toENNReal_coe]
    exact ENat.toENNReal_mono (le_iSup (fun m => (a m : ℕ∞)) m)

namespace Retry


variable {α : Type*} (T : LinearFiber.Trial α)

theorem start_succ (ω : ℕ → Bool) (j : ℕ) :
    T.start ω (j + 1) = T.start ω j + T.used (T.attempt ω j) := rfl

theorem start_mono (ω : ℕ → Bool) : Monotone (T.start ω) :=
  monotone_nat_of_le_succ fun j => by rw [start_succ]; exact Nat.le_add_right _ _

/-- Streams agreeing on the bits read by the first `j` attempts run these attempts identically. -/
theorem start_congr {ω ω' : ℕ → Bool} {j : ℕ} (h : ∀ i < T.start ω j, ω i = ω' i) :
    T.start ω' j = T.start ω j ∧
      ∀ k < j, T.result (T.attempt ω' k) = T.result (T.attempt ω k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨hs, hr⟩ := ih fun i hi => h i (hi.trans_le (start_mono T ω (Nat.le_succ j)))
    have hag : ∀ i < T.used (T.attempt ω j), T.attempt ω j i = T.attempt ω' j i := by
      intro i hi
      simp only [Trial.attempt, shiftBits, hs]
      exact h _ (by rw [start_succ]; exact Nat.add_lt_add_left hi _)
    obtain ⟨h1, h2, -⟩ := T.determined _ _ hag
    refine ⟨by rw [start_succ, start_succ, hs, h2], fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact hr k hk
    · exact h1

open Classical in
/-- Bits read by the attempts with index below `m` that actually run. -/
noncomputable def readUpTo (ω : ℕ → Bool) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, if ∀ i < j, T.Fails ω i then T.used (T.attempt ω j) else 0

/-- Bits read until the first success; the supremum of the bits read when every attempt fails
(possibly `⊤`, possibly finite when attempts read no bits). -/
noncomputable def stopAt (ω : ℕ → Bool) : ℕ∞ := ⨆ m, (readUpTo T ω m : ℕ∞)

theorem readUpTo_mono (ω : ℕ → Bool) : Monotone (readUpTo T ω) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem readUpTo_eq_start {ω : ℕ → Bool} {m : ℕ} (h : ∀ i, i + 1 < m → T.Fails ω i) :
    readUpTo T ω m = T.start ω m := by
  induction m with
  | zero => simp [readUpTo]
  | succ m ih =>
    have hall : ∀ i < m, T.Fails ω i := fun i hi => h i (by omega)
    rw [readUpTo, Finset.sum_range_succ, ← readUpTo, ih fun i hi => h i (by omega),
      ite_eq_left hall, start_succ]

theorem readUpTo_of_success {ω : ℕ → Bool} {J : ℕ} (hJ : ¬T.Fails ω J) {m : ℕ} (hm : J + 1 ≤ m) :
    readUpTo T ω m = readUpTo T ω (J + 1) := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [readUpTo, Finset.sum_range_succ, ← readUpTo, ih,
      ite_eq_right fun hall => hJ (hall J (by omega)), add_zero]

theorem stopAt_of_first {ω : ℕ → Bool} {J : ℕ} (hJ : ¬T.Fails ω J)
    (hpre : ∀ k < J, T.Fails ω k) : stopAt T ω = (T.start ω (J + 1) : ℕ) := by
  have hJ1 : readUpTo T ω (J + 1) = T.start ω (J + 1) :=
    readUpTo_eq_start T fun i hi => hpre i (by omega)
  refine le_antisymm (iSup_le fun m => ?_) (le_iSup_of_le (J + 1) (by rw [hJ1]))
  rw [← hJ1, ← readUpTo_of_success T hJ (le_max_right m (J + 1))]
  exact_mod_cast readUpTo_mono T ω (le_max_left m (J + 1))

theorem stopAt_of_fails {ω : ℕ → Bool} (h : ∀ j, T.Fails ω j) :
    stopAt T ω = ⨆ m, (T.start ω m : ℕ∞) :=
  iSup_congr fun m => by rw [readUpTo_eq_start T fun i _ => h i]

theorem output_of_first {ω : ℕ → Bool} {J : ℕ} (hJ : ¬T.Fails ω J)
    (hpre : ∀ k < J, T.Fails ω k) : T.output ω = T.result (T.attempt ω J) := by
  classical
  unfold Trial.output
  rw [dite_eq_left ⟨J, hJ⟩]
  congr
  exact (Nat.find_eq_iff _).mpr ⟨hJ, fun k hk => not_not.mpr (hpre k hk)⟩

theorem output_of_fails {ω : ℕ → Bool} (h : ∀ j, T.Fails ω j) : T.output ω = none := by
  unfold Trial.output
  rw [dite_eq_right (by push Not; exact h)]

/-- The number of bits read by restarting is `totalUsed`. -/
theorem stopAt_eq_totalUsed (ω : ℕ → Bool) : (stopAt T ω : ℝ≥0∞) = T.totalUsed ω := by
  classical
  rw [stopAt, toENNReal_iSup_natCast, Trial.totalUsed, ENNReal.tsum_eq_iSup_nat]
  refine iSup_congr fun m => ?_
  rw [readUpTo, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- **Restarting is a stopping rule with a known output.** If the restarted trial has read `n` bits
on `ω`, it reads the same `n` bits and returns the same output on every stream agreeing with `ω`
on them. -/
theorem stopAt_congr {ω ω' : ℕ → Bool} {n : ℕ} (hn : stopAt T ω = n)
    (h : ∀ i < n, ω i = ω' i) : stopAt T ω' = n ∧ T.output ω' = T.output ω := by
  by_cases hs : ∃ j, ¬T.Fails ω j
  · classical
    set J := Nat.find hs
    have hJ : ¬T.Fails ω J := Nat.find_spec hs
    have hpre : ∀ k < J, T.Fails ω k := fun k hk => not_not.mp (Nat.find_min hs hk)
    rw [stopAt_of_first T hJ hpre] at hn
    have hn' : T.start ω (J + 1) = n := by exact_mod_cast hn
    obtain ⟨hst, hr⟩ := start_congr T (j := J + 1) (hn' ▸ h)
    have hF : ∀ k ≤ J, (T.Fails ω' k ↔ T.Fails ω k) := fun k hk => by
      simp only [Trial.Fails, hr k (Nat.lt_succ_of_le hk)]
    have hJ' : ¬T.Fails ω' J := (hF J le_rfl).not.mpr hJ
    have hpre' : ∀ k < J, T.Fails ω' k := fun k hk => (hF k hk.le).mpr (hpre k hk)
    refine ⟨by rw [stopAt_of_first T hJ' hpre', hst, hn'], ?_⟩
    rw [output_of_first T hJ' hpre', output_of_first T hJ hpre, hr J (Nat.lt_succ_self J)]
  · push Not at hs
    rw [stopAt_of_fails T hs] at hn
    have hle : ∀ m, T.start ω m ≤ n := fun m => by
      have := le_iSup (fun m => (T.start ω m : ℕ∞)) m
      rw [hn] at this
      exact_mod_cast this
    have hcon := fun m => start_congr T (j := m) fun i hi => h i (hi.trans_le (hle m))
    have hs' : ∀ j, T.Fails ω' j := fun j => by
      simp only [Trial.Fails, (hcon (j + 1)).2 j (Nat.lt_succ_self j)]
      exact hs j
    refine ⟨?_, by rw [output_of_fails T hs', output_of_fails T hs]⟩
    rw [stopAt_of_fails T hs', ← hn]
    exact iSup_congr fun m => by rw [(hcon m).1]

theorem isStoppingRule_stopAt : IsStoppingRule (stopAt T) :=
  fun _ _ _ hn h => (stopAt_congr T hn h).1

theorem outputKnown_output : OutputKnown (stopAt T) T.output :=
  fun _ _ _ hn h => (stopAt_congr T hn h).2

theorem silent_output : Silent (stopAt T) T.output := by
  intro ω ht
  by_cases hs : ∃ j, ¬T.Fails ω j
  · classical
    exfalso
    rw [stopAt_of_first T (Nat.find_spec hs) fun k hk => not_not.mp (Nat.find_min hs hk)] at ht
    exact ENat.natCast_ne_top _ ht
  · push Not at hs
    exact output_of_fails T hs

/-- Restarting a trial reads fair bits through the stopping rule `stopAt`. -/
theorem readsBits_ofTrial (decision : FiberClass) (decideCost : ℕ) :
    ReadsBits (Execution.ofTrial decision decideCost T) (stopAt T) where
  stopping := isStoppingRule_stopAt T
  bitsRead_eq ω := (stopAt_eq_totalUsed T ω).symm
  known := outputKnown_output T
  silent := silent_output T

/-- **Entropy lower bound for restarted trials.** If restarting `T` until success samples exactly
uniformly from a finite nonempty set `F`, its expected number of bits is at least `log₂ |F|`. -/
theorem logb_ncard_le_totalUsed {F : Set α} (hF : F.Finite) (hne : F.Nonempty)
    (hU : UniformOutput fairBits T.output F) :
    ENNReal.ofReal (Real.logb 2 F.ncard) ≤ ∫⁻ ω, T.totalUsed ω ∂fairBits :=
  (readsBits_ofTrial T .empty 0).logb_ncard_le_lintegral_bitsRead hF hne hU

end Retry

/-! ## Boundary examples -/

section Examples

/-- A rule that never stops has no leaves and infinite expected length. -/
example : leaves (fun _ => (⊤ : ℕ∞)) = ∅ :=
  eq_empty_of_forall_notMem fun u hu => by
    simpa using (hu (fill u) (fill_mem_cyl u)).1

example : ∫⁻ ω, ((fun _ => (⊤ : ℕ∞)) ω : ℝ≥0∞) ∂fairBits = ∞ :=
  lintegral_eq_top (fun _ _ n h _ => absurd h (ENat.top_ne_natCast n)) (by simp)

/-- A rule stopping immediately reads no bits. -/
example : ∫⁻ ω, ((fun _ => ((0 : ℕ) : ℕ∞)) ω : ℝ≥0∞) ∂fairBits = 0 := by simp

/-- Stopping after one bit, except that a first bit `true` makes the rule run forever: the expected
length is `∞` although the rule stops with probability `1/2`. -/
def halfStop (ω : ℕ → Bool) : ℕ∞ := if ω 0 then ⊤ else ((1 : ℕ) : ℕ∞)

theorem isStoppingRule_halfStop : IsStoppingRule halfStop := by
  intro ω ω' n hn h
  unfold halfStop at hn ⊢
  have h0 := h 0
  split_ifs at hn with hω
  · exact absurd hn (ENat.top_ne_natCast n)
  · have : n = 1 := by exact_mod_cast hn.symm
    subst this
    simp [← h0 (by norm_num), hω]

example : ∫⁻ ω, (halfStop ω : ℝ≥0∞) ∂fairBits = ∞ := by
  refine lintegral_eq_top isStoppingRule_halfStop ?_
  have : {ω : ℕ → Bool | halfStop ω = ⊤} = {ω | takeBits ω [true].length = [true]} := by
    ext ω
    simp [halfStop, takeBits, List.ofFn_succ]
  rw [this, fairBits_takeBits_eq]
  simp

/-- The information of probabilities `0`, `1/2` and `1`. -/
example : info 0 = 0 := by simp [info]
example : info 1 = 0 := by simp [info]
example : info 2⁻¹ = 1 := by
  simp [info, Real.logb_inv, Real.logb_self_eq_one]

/-- One fair bit as a uniform sampler on `Bool`: the bound `log₂ 2 = 1` is attained. -/
def coin (ω : ℕ → Bool) : Option Bool := some (ω 0)

theorem isStoppingRule_one : IsStoppingRule fun _ => ((1 : ℕ) : ℕ∞) :=
  fun _ _ _ h _ => h

theorem outputKnown_coin : OutputKnown (fun _ => ((1 : ℕ) : ℕ∞)) coin := by
  intro ω ω' n hn h
  simp only at hn
  have : n = 1 := by exact_mod_cast hn.symm
  subst this
  simp [coin, h 0 (by norm_num)]

theorem uniformOutput_coin : UniformOutput fairBits coin univ := by
  intro x
  have : coin ⁻¹' {some x} = {ω | takeBits ω [x].length = [x]} := by
    ext ω
    simp [coin, takeBits, List.ofFn_succ]
  rw [this, fairBits_takeBits_eq]
  simp

example : ENNReal.ofReal (Real.logb 2 (univ : Set Bool).ncard) ≤
    ∫⁻ ω, ((fun _ => ((1 : ℕ) : ℕ∞)) ω : ℝ≥0∞) ∂fairBits :=
  logb_ncard_le_lintegral isStoppingRule_one outputKnown_coin (fun _ h => by simp at h)
    finite_univ univ_nonempty uniformOutput_coin

example : ENNReal.ofReal (Real.logb 2 (univ : Set Bool).ncard) = 1 := by
  simp [Real.logb_self_eq_one]

example : ∫⁻ ω, ((fun _ => ((1 : ℕ) : ℕ∞)) ω : ℝ≥0∞) ∂fairBits = 1 := by simp

/-- A point mass on a singleton is uniform and the bound is `log₂ 1 = 0`. -/
example (a : Bool) : ENNReal.ofReal (Real.logb 2 ({a} : Set Bool).ncard) = 0 := by simp

/-- A trial failing without reading bits: restarting reads `0` bits in total and returns nothing
(the rule stops, with no output). -/
example (ω : ℕ → Bool) :
    Retry.stopAt (Trial.ofWord 0 (fun _ => (none : Option Bool)) fun _ => 0) ω = 0 := by
  rw [Retry.stopAt_of_fails (Trial.ofWord 0 (fun _ => (none : Option Bool)) fun _ => 0)
    (ω := ω) fun _ => rfl]
  have : ∀ m, (Trial.ofWord 0 (fun _ => (none : Option Bool)) fun _ => 0).start ω m = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Retry.start_succ, ih]; rfl
  simp [this]

/-- Restarting the one-bit trial `ω ↦ some (ω 0)` is uniform on `Bool`: at least one bit is read
in expectation. -/
example : ENNReal.ofReal (Real.logb 2 (univ : Set Bool).ncard) ≤
    ∫⁻ ω, (Trial.ofWord 1 (fun w => w.head?) fun _ => 0).totalUsed ω ∂fairBits := by
  refine Retry.logb_ncard_le_totalUsed _ finite_univ univ_nonempty ?_
  have hout : ∀ ω, (Trial.ofWord 1 (fun w => w.head?) fun _ => 0).output ω = coin ω := by
    intro ω
    rw [Retry.output_of_first _ (J := 0) (by simp [Trial.Fails, Trial.ofWord, takeBits])
      (by simp), Trial.attempt_zero]
    simp [Trial.ofWord, takeBits, coin]
  simp_rw [funext hout]
  exact uniformOutput_coin

end Examples

end LinearFiber.Lower
