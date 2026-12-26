module

public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Reused probability lemmas: fair bit streams and renewal sums

This module collects the externally sourced facts the library relies on, stated over mathlib only.

* Fair bit streams: the law `bits` of an infinite sequence of independent fair bits, cylinders
  `cyl u` of streams beginning with a finite word `u`, `bits (cyl u) = 2⁻¹ ^ u.length` (the empty
  word included), and freshness of the unread suffix after a fixed prefix (`bits_suffix`) or after
  a prefix-free stopping rule (`bits_biUnion_cyl_inter_shift`).
* Renewal sums: the expected total cost of independent trials up to and including the first
  success, `E[T] / ν(acc)`, with no independence assumed between a trial's cost and its outcome
  (`lintegral_trialTotalCost`); executed-round accounting where round `p ≥ 1` is weighted by
  `μ {p ≤ D}` (`lintegral_round_sum`).

## Provenance and license

The declarations up to `bits_suffix_cond`, and `trialTotalCost`, `lintegral_trialTotalCost`,
`finset_Icc_sum_eq_tsum` and `lintegral_round_sum`, are adapted from EntropyFiber
(<https://github.com/satoof2/entropy-efficient-integer-fibers>, commit
`360f70795891ec0407cdb954a14972c231ef929f`, files `lean/EntropyFiber/Streams.lean` and
`lean/EntropyFiber/Renewal.lean`), whose Lean sources are licensed under the Apache License 2.0
(<https://www.apache.org/licenses/LICENSE-2.0>). Changes: moved into the namespace
`LinearFiber.Reuse`, imports reduced to mathlib, unrelated declarations omitted, and statements
and proofs otherwise kept. The declarations from `cyl_ofFn` on, except the renewal ones named
above, are new.

That project depends on Formal Papers
(<https://github.com/google-deepmind/formal-papers>, commit
`a3e4347d2b7bb56d2ce731b661b1faa28e080304`); nothing here imports it, and this library requires
mathlib only.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace LinearFiber.Reuse

/-! ## Fair bits and cylinders -/

/-- The law of one fair bit. -/
noncomputable def fair : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

instance : IsProbabilityMeasure fair := ⟨by simp [fair, ENNReal.inv_two_add_inv_two]⟩

theorem fair_singleton (c : Bool) : fair {c} = 2⁻¹ := by
  cases c <;> simp [fair]

/-- One infinite stream of independent fair bits. -/
noncomputable def bits : Measure (ℕ → Bool) := Measure.infinitePi fun _ => fair

instance : IsProbabilityMeasure bits := by unfold bits; infer_instance

/-- Streams starting with the word `u`. -/
def cyl (u : List Bool) : Set (ℕ → Bool) := {ω | ∀ i (h : i < u.length), ω i = u[i]}

/-- The stream after its first `n` bits. -/
def shift (n : ℕ) (ω : ℕ → Bool) : ℕ → Bool := fun m => ω (n + m)

/-- The word of the first `n` bits. -/
def word (ω : ℕ → Bool) (n : ℕ) : List Bool := List.ofFn fun i : Fin n => ω i

@[simp] theorem word_length (ω : ℕ → Bool) (n : ℕ) : (word ω n).length = n := List.length_ofFn

theorem word_get (ω : ℕ → Bool) (n i : ℕ) (h : i < (word ω n).length) : (word ω n)[i] = ω i :=
  List.getElem_ofFn h

theorem mem_word (ω : ℕ → Bool) (n : ℕ) : ω ∈ cyl (word ω n) :=
  fun i h => (word_get ω n i h).symm

@[simp] theorem cyl_nil : cyl [] = univ := by ext; simp [cyl]

theorem mem_cyl_cons {b : Bool} {u : List Bool} {ω : ℕ → Bool} :
    ω ∈ cyl (b :: u) ↔ ω 0 = b ∧ shift 1 ω ∈ cyl u := by
  constructor
  · intro h
    exact ⟨h 0 (by simp), fun i hi => by
      have := h (i + 1) (by simpa using hi)
      simpa [shift, add_comm] using this⟩
  · rintro ⟨h₀, h⟩ i hi
    cases i with
    | zero => exact h₀
    | succ i =>
      have := h i (by simpa using hi)
      simpa [shift, add_comm] using this

@[simp] theorem shift_zero (ω : ℕ → Bool) : shift 0 ω = ω := by funext m; simp [shift]

theorem mem_cyl_append {u v : List Bool} : ∀ {ω : ℕ → Bool},
    ω ∈ cyl (u ++ v) ↔ ω ∈ cyl u ∧ shift u.length ω ∈ cyl v := by
  induction u with
  | nil => intro ω; simp
  | cons b u ih =>
    intro ω
    have : shift u.length (shift 1 ω) = shift (b :: u).length ω := by
      funext m; simp only [shift, List.length_cons]; congr 1; omega
    rw [List.cons_append, mem_cyl_cons, mem_cyl_cons, ih, this, and_assoc]

theorem prefix_of_mem {u v : List Bool} {ω : ℕ → Bool} (hu : ω ∈ cyl u) (hv : ω ∈ cyl v)
    (h : u.length ≤ v.length) : u <+: v := by
  rw [List.prefix_iff_eq_take]
  exact List.ext_getElem (by simp [h]) fun i h₁ _ => by
    rw [List.getElem_take, ← hu i h₁, ← hv i (h₁.trans_le h)]

theorem measurableSet_cyl (u : List Bool) : MeasurableSet (cyl u) := by
  have : cyl u = ⋂ i : Fin u.length, (fun ω : ℕ → Bool => ω i) ⁻¹' {u[i]} := by
    ext ω; simp [cyl, Fin.forall_iff]
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply _ (measurableSet_singleton _)

theorem measurable_shift (n : ℕ) : Measurable (shift n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem isPiSystem_cyl : IsPiSystem (range cyl) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ ⟨ω, hu, hv⟩
  have key : ∀ {u v : List Bool}, ω ∈ cyl u → ω ∈ cyl v → u.length ≤ v.length →
      cyl u ∩ cyl v = cyl v := by
    intro u v hu hv h
    obtain ⟨w, rfl⟩ := prefix_of_mem hu hv h
    exact inter_eq_right.mpr fun η h => (mem_cyl_append.mp h).1
  rcases le_total u.length v.length with h | h
  · exact ⟨v, (key hu hv h).symm⟩
  · exact ⟨u, by rw [inter_comm, key hv hu h]⟩

theorem generateFrom_cyl :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) = MeasurableSpace.generateFrom (range cyl) := by
  refine le_antisymm (iSup_le fun i => ?_) (MeasurableSpace.generateFrom_le ?_)
  · rintro _ ⟨s, -, rfl⟩
    have : (fun ω : ℕ → Bool => ω i) ⁻¹' s =
        ⋃ u ∈ {u : List Bool | ∃ h : i < u.length, u[i] ∈ s}, cyl u := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · intro h
        exact ⟨word ω (i + 1), ⟨by simp, by rwa [word_get]⟩, mem_word _ _⟩
      · rintro ⟨u, ⟨hi, h⟩, hω⟩
        rwa [hω i hi]
    rw [this]
    exact MeasurableSet.biUnion (to_countable _) fun u _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨u, rfl⟩
  · rintro _ ⟨u, rfl⟩
    exact measurableSet_cyl u

/-- Finite words determine the law of a stream. -/
theorem ext_cyl {μ ν : Measure (ℕ → Bool)} [IsFiniteMeasure μ]
    (h : ∀ u, μ (cyl u) = ν (cyl u)) : μ = ν :=
  ext_of_generate_finite _ generateFrom_cyl isPiSystem_cyl (by rintro _ ⟨u, rfl⟩; exact h u)
    (by simpa using h [])

/-- A word of length `q` has probability `2⁻¹ ^ q`; the empty word has probability one. -/
theorem bits_cyl (u : List Bool) : bits (cyl u) = 2⁻¹ ^ u.length := by
  have hs : cyl u = Set.pi (Finset.range u.length) fun i => {u.getD i false} := by
    ext ω
    simp only [cyl, mem_ofPred_eq, Set.mem_pi, Finset.coe_range, mem_Iio, mem_singleton_iff]
    exact forall₂_congr fun i h => by simp [h]
  rw [hs, bits, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
  simp [fair_singleton]

/-- The unread suffix after the word `u` is again a fair stream, independent of reading `u`. -/
theorem bits_suffix (u : List Bool) {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    bits (cyl u ∩ shift u.length ⁻¹' B) = 2⁻¹ ^ u.length * bits B := by
  have hu : bits (cyl u) ≠ 0 := by rw [bits_cyl]; simp
  let μ := ((bits (cyl u))⁻¹ • (bits.restrict (cyl u))).map (shift u.length)
  have hμ : ∀ {B}, MeasurableSet B →
      μ B = (bits (cyl u))⁻¹ * bits (cyl u ∩ shift u.length ⁻¹' B) := by
    intro B hB
    rw [Measure.map_apply (measurable_shift _) hB, smul_apply,
      Measure.restrict_apply (measurable_shift _ hB), smul_eq_mul, inter_comm]
  have cancel := ENNReal.inv_mul_cancel hu (measure_ne_top bits _)
  have : IsProbabilityMeasure μ := ⟨by rw [hμ MeasurableSet.univ]; simpa using cancel⟩
  have law : μ = bits := ext_cyl fun v => by
    have : cyl u ∩ shift u.length ⁻¹' cyl v = cyl (u ++ v) := by ext; exact mem_cyl_append.symm
    rw [hμ (measurableSet_cyl v), this, bits_cyl (u ++ v), List.length_append, pow_add,
      ← bits_cyl u, ← mul_assoc, cancel, one_mul, bits_cyl]
  have h := hμ hB
  rw [law] at h
  rw [h, ← bits_cyl, ← mul_assoc, mul_comm (bits _), cancel, one_mul]

theorem bits_suffix_cond (u : List Bool) {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    ProbabilityTheory.cond bits (cyl u) (shift u.length ⁻¹' B) = bits B := by
  have h0 : bits (cyl u) ≠ 0 := by rw [bits_cyl]; simp
  rw [ProbabilityTheory.cond_apply (measurableSet_cyl u), bits_suffix u hB, ← bits_cyl,
    ← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]

/-! ## Words indexed by `Fin q` and prefix-free stopping rules -/

/-- Cylinders of words given as functions on `Fin q`. -/
theorem cyl_ofFn {q : ℕ} (w : Fin q → Bool) : cyl (List.ofFn w) = {ω | ∀ i : Fin q, ω i = w i} := by
  ext ω
  simp only [cyl, List.length_ofFn, List.getElem_ofFn, mem_ofPred_eq]
  exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩

theorem bits_cyl_ofFn {q : ℕ} (w : Fin q → Bool) : bits (cyl (List.ofFn w)) = 2⁻¹ ^ q := by
  rw [bits_cyl, List.length_ofFn]

/-- Two cylinders meet only if one word is a prefix of the other. -/
theorem prefix_or_prefix_of_mem {u v : List Bool} {ω : ℕ → Bool} (hu : ω ∈ cyl u)
    (hv : ω ∈ cyl v) : u <+: v ∨ v <+: u := by
  rcases le_total u.length v.length with h | h
  · exact .inl (prefix_of_mem hu hv h)
  · exact .inr (prefix_of_mem hv hu h)

/-- The cylinders of a prefix-free set of words are pairwise disjoint. -/
theorem pairwiseDisjoint_cyl {S : Set (List Bool)} (hS : InformationTheory.IsPrefixFree S) :
    S.PairwiseDisjoint cyl := by
  intro u hu v hv huv
  refine Set.disjoint_left.mpr fun ω hωu hωv => huv ?_
  rcases prefix_or_prefix_of_mem hωu hωv with h | h
  · exact hS u hu v hv h
  · exact (hS v hv u hu h).symm

/-- A prefix-free stopping rule: after the stopping word `u ∈ S` the unread suffix is fresh.
The continuation event `B u` may depend on the stopping word. -/
theorem bits_biUnion_cyl_inter_shift {S : Set (List Bool)} (hS : InformationTheory.IsPrefixFree S)
    {B : List Bool → Set (ℕ → Bool)} (hB : ∀ u ∈ S, MeasurableSet (B u)) :
    bits (⋃ u ∈ S, cyl u ∩ shift u.length ⁻¹' B u) = ∑' u : S, 2⁻¹ ^ u.1.length * bits (B u) := by
  rw [measure_biUnion (Set.to_countable S)
    ((pairwiseDisjoint_cyl hS).mono fun u => inter_subset_left)
    fun u hu => (measurableSet_cyl u).inter (measurable_shift _ (hB u hu))]
  exact tsum_congr fun u => bits_suffix u.1 (hB u.1 u.2)

/-- The probability that a prefix-free stopping rule stops: `∑_{u ∈ S} 2⁻¹ ^ |u|`. -/
theorem bits_biUnion_cyl {S : Set (List Bool)} (hS : InformationTheory.IsPrefixFree S) :
    bits (⋃ u ∈ S, cyl u) = ∑' u : S, 2⁻¹ ^ u.1.length := by
  simpa using bits_biUnion_cyl_inter_shift hS (B := fun _ => univ) fun _ _ => MeasurableSet.univ

/-- After a prefix-free stopping rule, the unread suffix has the law `bits`, independently of
stopping: `P(stop, suffix ∈ B) = P(stop) * P(B)`. -/
theorem bits_biUnion_cyl_inter_shift_const {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S) {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    bits (⋃ u ∈ S, cyl u ∩ shift u.length ⁻¹' B) = bits (⋃ u ∈ S, cyl u) * bits B := by
  rw [bits_biUnion_cyl_inter_shift hS fun _ _ => hB, bits_biUnion_cyl hS, ENNReal.tsum_mul_right]

/-! ## Renewal on an infinite sequence of independent trials -/

section AbstractRenewal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Total nonnegative cost of an infinite sequence of trials up to and including the first trial
in `acc` (0-indexed: trial `i` is executed iff all earlier trials `j < i` failed). -/
noncomputable def trialTotalCost (acc : Set Ω) (T : Ω → ℝ≥0∞) (ω : ℕ → Ω) : ℝ≥0∞ :=
  ∑' i : ℕ, ({ω' : ℕ → Ω | ∀ j < i, ω' j ∉ acc}).indicator (fun ω' => T (ω' i)) ω

/-- Renewal identity: on independent identical trials with law `ν`, acceptance event `acc` and an
arbitrary measurable cost `T` (no independence between `T` and `acc` assumed),
`E[∑_{i ≤ τ} T_i] = E[T] / ν(acc)`. When `ν acc = 0` the right side is `⊤` unless `E[T] = 0`. -/
theorem lintegral_trialTotalCost (ν : Measure Ω) [IsProbabilityMeasure ν]
    {acc : Set Ω} (hacc : MeasurableSet acc)
    {T : Ω → ℝ≥0∞} (hT : Measurable T) :
    ∫⁻ ω, trialTotalCost acc T ω ∂(Measure.infinitePi fun _ : ℕ => ν) =
      (∫⁻ x, T x ∂ν) / ν acc := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  have hprefix_meas : ∀ i : ℕ, MeasurableSet {ω : ℕ → Ω | ∀ j < i, ω j ∉ acc} := fun i => by
    have : {ω : ℕ → Ω | ∀ j < i, ω j ∉ acc} =
        ⋂ j : Fin i, (fun ω : ℕ → Ω => ω j) ⁻¹' accᶜ := by
      ext ω; simp [Fin.forall_iff]
    rw [this]
    exact MeasurableSet.iInter fun j => measurable_pi_apply _ hacc.compl
  have hterm : ∀ i : ℕ,
      ∫⁻ ω, ({ω' : ℕ → Ω | ∀ j < i, ω' j ∉ acc}).indicator (fun ω' => T (ω' i)) ω ∂μ =
        (ν accᶜ) ^ i * ∫⁻ x, T x ∂ν := by
    intro i
    let A : Set (ℕ → Ω) := {ω | ∀ j < i, ω j ∉ acc}
    have hA_eq : A = Set.pi (Finset.range i) (fun _ => accᶜ) := by
      ext ω; simp [A, Set.mem_pi]
    have hind : ProbabilityTheory.IndepFun (A.indicator (fun _ => (1 : ℝ≥0∞)))
        (fun ω : ℕ → Ω => T (ω i)) μ := by
      let S₁ : Finset ℕ := Finset.range i
      let S₂ : Finset ℕ := {i}
      have hdisj : Disjoint S₁ S₂ := by simp [S₁, S₂]
      have hiIndep : ProbabilityTheory.iIndepFun (fun (k : ℕ) (ω : ℕ → Ω) => ω k) μ :=
        ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : Ω) => x) (fun _ => measurable_id)
      have hIndepSets := hiIndep.indepFun_finset S₁ S₂ hdisj (fun k => measurable_pi_apply k)
      have hf1 : Measurable (fun f : S₁ → Ω =>
          (Set.pi Set.univ (fun _ : S₁ => accᶜ)).indicator (fun _ => (1 : ℝ≥0∞)) f) :=
        measurable_const.indicator
          (MeasurableSet.univ_pi fun _ => hacc.compl)
      have hf2 : Measurable (fun f : S₂ → Ω => T (f ⟨i, Finset.mem_singleton_self i⟩)) :=
        hT.comp (measurable_pi_apply _)
      have hcomp := hIndepSets.comp hf1 hf2
      have hfun1 : (fun ω : ℕ → Ω =>
            (Set.pi Set.univ (fun _ : S₁ => accᶜ)).indicator (fun _ => (1 : ℝ≥0∞))
              (fun j : S₁ => ω j.1)) = A.indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext ω
        by_cases hω : ω ∈ A
        · have hω' : (fun j : S₁ => ω j.1) ∈ Set.pi Set.univ (fun _ : S₁ => accᶜ) := by
            intro j _; exact hω j.1 (Finset.mem_range.mp j.2)
          rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω]
        · have hω' : (fun j : S₁ => ω j.1) ∉ Set.pi Set.univ (fun _ : S₁ => accᶜ) := by
            intro hm; apply hω; intro j hj; exact hm ⟨j, Finset.mem_range.mpr hj⟩ (Set.mem_univ _)
          rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω]
      have hfun2 : (fun ω : ℕ → Ω => T (ω i)) =
          (fun f : S₂ → Ω => T (f ⟨i, Finset.mem_singleton_self i⟩)) ∘ (fun ω j => ω j.1) := rfl
      rw [← hfun1, hfun2]
      exact hcomp
    have hmul : ∀ ω, A.indicator (fun ω' => T (ω' i)) ω =
        A.indicator (fun _ => (1 : ℝ≥0∞)) ω * T (ω i) := fun ω => by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, one_mul]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
    change ∫⁻ ω, A.indicator (fun ω' => T (ω' i)) ω ∂μ = (ν accᶜ) ^ i * ∫⁻ x, T x ∂ν
    simp_rw [hmul]
    have hfact := ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (f := A.indicator (fun _ => (1 : ℝ≥0∞))) (g := fun ω : ℕ → Ω => T (ω i))
      (measurable_const.indicator (hprefix_meas i))
      (hT.comp (measurable_pi_apply i)) hind
    change ∫⁻ ω, ((A.indicator (fun _ => (1 : ℝ≥0∞))) * (fun ω' : ℕ → Ω => T (ω' i))) ω ∂μ =
      (ν accᶜ) ^ i * ∫⁻ x, T x ∂ν
    rw [hfact, lintegral_indicator_const (hprefix_meas i), one_mul]
    have hμA : μ A = (ν accᶜ) ^ i := by
      rw [hA_eq, Measure.infinitePi_pi _ (fun _ _ => hacc.compl), Finset.prod_const,
        Finset.card_range]
    have hμT : ∫⁻ ω, T (ω i) ∂μ = ∫⁻ x, T x ∂ν := by
      have hmap : μ.map (fun ω : ℕ → Ω => ω i) = ν :=
        Measure.infinitePi_map_eval (fun _ : ℕ => ν) i
      rw [← hmap, lintegral_map hT (measurable_pi_apply i)]
    rw [hμA, hμT]
  change ∫⁻ ω, trialTotalCost acc T ω ∂μ = (∫⁻ x, T x ∂ν) / ν acc
  unfold trialTotalCost
  rw [lintegral_tsum (f := fun i ω =>
      ({ω' : ℕ → Ω | ∀ j < i, ω' j ∉ acc}).indicator (fun ω' => T (ω' i)) ω)
    (fun i => ((hT.comp (measurable_pi_apply i)).indicator (hprefix_meas i)).aemeasurable)]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_comm, div_eq_mul_inv]
  congr 2
  rw [prob_compl_eq_one_sub hacc, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

end AbstractRenewal

/-! ## Executed rounds -/

/-- Pointwise sum over executed rounds `1 ≤ p ≤ D` written as a `tsum` over `{p ≤ D}`. -/
theorem finset_Icc_sum_eq_tsum (D : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑ p ∈ Finset.Icc 1 D, f p = ∑' p : ℕ, if 1 ≤ p ∧ p ≤ D then f p else 0 := by
  rw [tsum_eq_sum (s := Finset.Icc 1 D)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_Icc] at hp
    simp [hp]
  · intro p hp
    rw [Finset.mem_Icc] at hp
    simp [hp]

/-- The expected sum of per-round costs `f p` over executed rounds `1 ≤ p ≤ D` weights round `p`
by `μ {p ≤ D}` (not `μ {p < D}`). -/
theorem lintegral_round_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {D : Ω → ℕ} (hD : Measurable D) (f : ℕ → ℝ≥0∞) :
    ∫⁻ ω, (∑ p ∈ Finset.Icc 1 (D ω), f p) ∂μ =
      ∑' p : ℕ, if 1 ≤ p then f p * μ {ω | p ≤ D ω} else 0 := by
  have hcongr : (fun ω => ∑ p ∈ Finset.Icc 1 (D ω), f p) =
      fun ω => ∑' p : ℕ, ({ω' | 1 ≤ p ∧ p ≤ D ω'}).indicator (fun _ => f p) ω := by
    funext ω
    rw [finset_Icc_sum_eq_tsum]
    refine tsum_congr fun p => ?_
    by_cases h : 1 ≤ p ∧ p ≤ D ω <;> simp [h]
  rw [hcongr, lintegral_tsum]
  · refine tsum_congr fun p => ?_
    by_cases hp : 1 ≤ p
    · have hset : {ω' | 1 ≤ p ∧ p ≤ D ω'} = {ω' | p ≤ D ω'} := by ext ω'; simp [hp]
      rw [ite_eq_left hp, hset,
        lintegral_indicator_const (measurableSet_le (measurable_const (a := p)) hD)]
    · have hset : {ω' | 1 ≤ p ∧ p ≤ D ω'} = ∅ := by ext ω'; simp [hp]
      rw [ite_eq_right hp, hset, Set.indicator_empty, lintegral_zero]
  · intro p
    have hm : MeasurableSet {ω' | 1 ≤ p ∧ p ≤ D ω'} := by
      by_cases hp : 1 ≤ p
      · convert measurableSet_le (measurable_const (a := p)) hD using 1; ext ω'; simp [hp]
      · convert MeasurableSet.empty using 1; ext ω'; simp [hp]
    exact (measurable_const.indicator hm).aemeasurable

end LinearFiber.Reuse
