module

public import LinearFiber.Bits

/-!
# Restarting a trial on fresh bits

A `Trial` reads a finite prefix of a fair stream and succeeds or fails. `Trial.output` restarts it
on the unread part of the stream until the first success. With success probability
`p = T.succProb` of one trial:

* Restart structure: attempt `j + 1` on `ω` is attempt `j` on the stream `T.rest ω` left after
  the first attempt (`attempt_succ`), and that stream is a fresh fair stream independent of every
  event known after the first attempt (`map_restrict_rest`, `fairBits_inter_rest`).
* `n` failures in a row have probability `(1 - p) ^ n` (`fairBits_forall_fails`), the number of
  attempts `J` satisfies `Pr(n < J) = (1 - p) ^ n` (`fairBits_lt_trials`) and `E J = 1 / p`
  (`lintegral_trials`).
* Output law: `Pr(output ∈ E) = Pr(result ∈ E) / p` (`fairBits_output_mem`, `fairBits_output_eq`),
  jointly with the number of attempts (`fairBits_trials_output`), and a uniform trial gives a
  uniform output (`uniformOutput_output`).
* Almost sure stopping exactly when `p ≠ 0` (`fairBits_output_none_iff`, `ae_output_ne_none`,
  `fairBits_trials_top`), with finite total cost and bits read (`ae_totalCost_lt_top`,
  `ae_totalUsed_lt_top`).
* Expected total cost: for any measurable `c : (ℕ → Bool) → ℝ≥0∞` charged to every attempt up to
  and including the first success, `E[∑ c] = E[c] / p` (`lintegral_restartSum`). Nothing is
  assumed about the joint law of `c` and success, and `c` may even look at bits after the attempt.
  Instances: `lintegral_totalCost`, `lintegral_totalUsed`, `lintegral_trials`, and the fields of
  `Execution.ofTrial` (`ofTrial_halts`, `ofTrial_uniform`, `ofTrial_lintegral_sampleCost`,
  `ofTrial_lintegral_bitsRead`).

The identities hold for every `p`, with `a / 0 = ⊤` for `a ≠ 0` and `0 / 0 = 0` in `ℝ≥0∞`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace LinearFiber

namespace Trial

variable {α : Type*} (T : Trial α)

open Classical

/-! ## The stream after the first attempt -/

theorem shiftBits_zero' (ω : ℕ → Bool) : shiftBits 0 ω = ω := by
  funext i
  simp [shiftBits]

theorem shiftBits_shiftBits (a b : ℕ) (ω : ℕ → Bool) :
    shiftBits a (shiftBits b ω) = shiftBits (b + a) ω := by
  funext i
  simp [shiftBits, Nat.add_assoc]

theorem measurable_shiftBits (n : ℕ) : Measurable (shiftBits n) :=
  Measurable.of_eval fun i => measurable_pi_apply (n + i)

/-- The stream left after the first attempt. -/
def rest (ω : ℕ → Bool) : ℕ → Bool := shiftBits (T.used ω) ω

theorem start_succ' (ω : ℕ → Bool) (j : ℕ) :
    T.start ω (j + 1) = T.used ω + T.start (T.rest ω) j := by
  induction j with
  | zero => simp [start, shiftBits_zero']
  | succ j ih =>
    change T.start ω (j + 1) + T.used (shiftBits (T.start ω (j + 1)) ω) =
      T.used ω + (T.start (T.rest ω) j + T.used (shiftBits (T.start (T.rest ω) j) (T.rest ω)))
    rw [ih, rest, shiftBits_shiftBits, Nat.add_assoc]

/-- Attempt `j + 1` is attempt `j` restarted on the stream left after the first attempt. -/
theorem attempt_succ (ω : ℕ → Bool) (j : ℕ) : T.attempt ω (j + 1) = T.attempt (T.rest ω) j := by
  simp only [attempt, start_succ']
  exact (shiftBits_shiftBits _ _ _).symm

theorem fails_zero (ω : ℕ → Bool) : T.Fails ω 0 ↔ T.result ω = none := by
  simp [Fails]

theorem fails_succ (ω : ℕ → Bool) (j : ℕ) : T.Fails ω (j + 1) ↔ T.Fails (T.rest ω) j := by
  rw [Fails, Fails, attempt_succ]

theorem forall_fails_succ (ω : ℕ → Bool) (n : ℕ) :
    (∀ i < n + 1, T.Fails ω i) ↔ T.result ω = none ∧ ∀ i < n, T.Fails (T.rest ω) i := by
  constructor
  · intro h
    exact ⟨(T.fails_zero ω).1 (h 0 (Nat.succ_pos _)),
      fun i hi => (T.fails_succ ω i).1 (h (i + 1) (by omega))⟩
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => exact (T.fails_zero ω).2 h0
    | succ i => exact (T.fails_succ ω i).2 (h i (by omega))

/-! ## Quantities determined by the bits read -/

/-- A quantity determined by the bits that the trial reads. -/
def Determined {β : Type*} (c : (ℕ → Bool) → β) : Prop :=
  ∀ ω ω', (∀ i < T.used ω, ω i = ω' i) → c ω' = c ω

theorem determined_result : T.Determined T.result := fun ω ω' h => (T.determined ω ω' h).1

theorem determined_used : T.Determined T.used := fun ω ω' h => (T.determined ω ω' h).2.1

theorem determined_cost : T.Determined T.cost := fun ω ω' h => (T.determined ω ω' h).2.2

theorem Determined.comp {β γ : Type*} {T : Trial α} {c : (ℕ → Bool) → β} (hc : T.Determined c)
    (f : β → γ) : T.Determined fun ω => f (c ω) := fun ω ω' h => by
  simp only [hc ω ω' h]

theorem measurableSet_determined {β : Type*} {c : (ℕ → Bool) → β} (hc : T.Determined c)
    (s : Set β) : MeasurableSet (c ⁻¹' s) :=
  Bits.measurableSet_of_isKnownAfter (Bits.isStoppingTime_used T) fun ω ω' h hω => by
    change c ω' ∈ s
    rw [hc ω ω' h]
    exact hω

/-- A quantity determined by the bits read is measurable, whatever its values. -/
theorem Determined.measurable {β : Type*} [MeasurableSpace β] {T : Trial α}
    {c : (ℕ → Bool) → β} (hc : T.Determined c) : Measurable c :=
  fun s _ => T.measurableSet_determined hc s

theorem isKnownAfter_fails : Bits.IsKnownAfter T.used {ω | T.result ω = none} :=
  Bits.isKnownAfter_trial T fun r _ _ => r = none

theorem measurableSet_fails : MeasurableSet {ω | T.result ω = none} :=
  T.measurableSet_determined T.determined_result {none}

theorem measurableSet_succeeds : MeasurableSet {ω | T.result ω ≠ none} :=
  T.measurableSet_determined T.determined_result {none}ᶜ

/-! ## Freshness of the restarted stream -/

theorem measurable_rest : Measurable T.rest := by
  intro B hB
  have h : T.rest ⁻¹' B = ⋃ n : ℕ, T.used ⁻¹' {n} ∩ shiftBits n ⁻¹' B := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    refine ⟨fun h => ⟨_, rfl, h⟩, ?_⟩
    rintro ⟨n, hn, h⟩
    subst hn
    exact h
  rw [h]
  exact MeasurableSet.iUnion fun n =>
    (T.measurableSet_determined T.determined_used _).inter (measurable_shiftBits n hB)

/-- The stream after the first attempt is fair and independent of an event known after it. -/
theorem fairBits_inter_rest {A : Set (ℕ → Bool)} (hA : Bits.IsKnownAfter T.used A)
    {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    fairBits (A ∩ T.rest ⁻¹' B) = fairBits A * fairBits B :=
  Bits.fairBits_inter_shiftBits_total (Bits.isStoppingTime_used T) hA hB

/-- The law of the restarted stream on an event known after the first attempt. -/
theorem map_restrict_rest {A : Set (ℕ → Bool)} (hA : Bits.IsKnownAfter T.used A) :
    (fairBits.restrict A).map T.rest = fairBits A • fairBits := by
  ext B hB
  rw [Measure.map_apply T.measurable_rest hB, Measure.restrict_apply (T.measurable_rest hB),
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, inter_comm, T.fairBits_inter_rest hA hB]

theorem setLIntegral_rest {A : Set (ℕ → Bool)} (hA : Bits.IsKnownAfter T.used A)
    {g : (ℕ → Bool) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in A, g (T.rest ω) ∂fairBits = fairBits A * ∫⁻ ω, g ω ∂fairBits := by
  rw [← lintegral_map hg T.measurable_rest, T.map_restrict_rest hA, lintegral_smul_measure,
    smul_eq_mul]

/-! ## Success probability and failures in a row -/

/-- The success probability of one trial. -/
noncomputable def succProb : ℝ≥0∞ := fairBits {ω | T.result ω ≠ none}

theorem succProb_le_one : T.succProb ≤ 1 := prob_le_one

theorem succProb_ne_top : T.succProb ≠ ⊤ := measure_ne_top _ _

theorem fairBits_fails : fairBits {ω | T.result ω = none} = 1 - T.succProb := by
  have h : {ω | T.result ω = none} = {ω | T.result ω ≠ none}ᶜ := by
    ext ω
    simp
  rw [h, prob_compl_eq_one_sub T.measurableSet_succeeds, succProb]

theorem one_sub_fairBits_fails : 1 - fairBits {ω | T.result ω = none} = T.succProb := by
  rw [fairBits_fails, ENNReal.sub_sub_cancel ENNReal.one_ne_top T.succProb_le_one]

theorem forall_fails_succ_eq (n : ℕ) :
    {ω | ∀ i < n + 1, T.Fails ω i} =
      {ω | T.result ω = none} ∩ T.rest ⁻¹' {ω | ∀ i < n, T.Fails ω i} := by
  ext ω
  exact T.forall_fails_succ ω n

theorem forall_fails_zero_eq : {ω | ∀ i < 0, T.Fails ω i} = univ := by
  ext ω
  simp

theorem measurableSet_forall_fails (n : ℕ) : MeasurableSet {ω | ∀ i < n, T.Fails ω i} := by
  induction n with
  | zero => rw [forall_fails_zero_eq]; exact MeasurableSet.univ
  | succ n ih =>
    rw [forall_fails_succ_eq]
    exact T.measurableSet_fails.inter (T.measurable_rest ih)

/-- **`n` failures in a row** have probability `(1 - p) ^ n`, `n = 0` included. -/
theorem fairBits_forall_fails (n : ℕ) :
    fairBits {ω | ∀ i < n, T.Fails ω i} = (1 - T.succProb) ^ n := by
  induction n with
  | zero => rw [forall_fails_zero_eq, measure_univ, pow_zero]
  | succ n ih =>
    rw [forall_fails_succ_eq, T.fairBits_inter_rest T.isKnownAfter_fails
      (T.measurableSet_forall_fails n), ih, fairBits_fails, pow_succ']

/-! ## Costs summed over the attempts -/

open Classical in
/-- The cost `c` of attempt `j`, counted when all earlier attempts fail. -/
noncomputable def restartTerm (c : (ℕ → Bool) → ℝ≥0∞) (j : ℕ) (ω : ℕ → Bool) : ℝ≥0∞ :=
  if ∀ i < j, T.Fails ω i then c (T.attempt ω j) else 0

/-- The cost `c` summed over all attempts up to and including the first success. -/
noncomputable def restartSum (c : (ℕ → Bool) → ℝ≥0∞) (ω : ℕ → Bool) : ℝ≥0∞ :=
  ∑' j, T.restartTerm c j ω

theorem restartTerm_zero (c : (ℕ → Bool) → ℝ≥0∞) : T.restartTerm c 0 = c := by
  funext ω
  simp [restartTerm]

theorem restartTerm_succ (c : (ℕ → Bool) → ℝ≥0∞) (j : ℕ) :
    T.restartTerm c (j + 1) =
      {ω | T.result ω = none}.indicator fun ω => T.restartTerm c j (T.rest ω) := by
  funext ω
  simp only [restartTerm, attempt_succ]
  by_cases h0 : T.result ω = none
  · rw [indicator_of_mem (show ω ∈ {ω | T.result ω = none} from h0)]
    exact if_congr ((T.forall_fails_succ ω j).trans (and_iff_right h0)) rfl rfl
  · rw [indicator_of_notMem (show ω ∉ {ω | T.result ω = none} from h0), ite_eq_right]
    exact fun h => h0 ((T.forall_fails_succ ω j).1 h).1

theorem measurable_restartTerm {c : (ℕ → Bool) → ℝ≥0∞} (hc : Measurable c) (j : ℕ) :
    Measurable (T.restartTerm c j) := by
  induction j with
  | zero => rwa [restartTerm_zero]
  | succ j ih =>
    rw [restartTerm_succ]
    exact (ih.comp T.measurable_rest).indicator T.measurableSet_fails

theorem measurable_restartSum {c : (ℕ → Bool) → ℝ≥0∞} (hc : Measurable c) :
    Measurable (T.restartSum c) :=
  Measurable.tsum fun j => T.measurable_restartTerm hc j

/-- Attempt `j` contributes `(1 - p) ^ j * E[c]`, whatever the dependence between `c` and
success. -/
theorem lintegral_restartTerm {c : (ℕ → Bool) → ℝ≥0∞} (hc : Measurable c) (j : ℕ) :
    ∫⁻ ω, T.restartTerm c j ω ∂fairBits = (1 - T.succProb) ^ j * ∫⁻ ω, c ω ∂fairBits := by
  induction j with
  | zero => rw [restartTerm_zero, pow_zero, one_mul]
  | succ j ih =>
    rw [restartTerm_succ, lintegral_indicator T.measurableSet_fails,
      T.setLIntegral_rest T.isKnownAfter_fails (T.measurable_restartTerm hc j), ih,
      fairBits_fails, pow_succ', mul_assoc]

/-- **Expected total cost.** A measurable nonnegative cost `c` paid by every attempt up to and
including the first success has total expectation `E[c] / p`. No independence between `c` and
success is assumed. -/
theorem lintegral_restartSum {c : (ℕ → Bool) → ℝ≥0∞} (hc : Measurable c) :
    ∫⁻ ω, T.restartSum c ω ∂fairBits = (∫⁻ ω, c ω ∂fairBits) / T.succProb := by
  unfold restartSum
  rw [lintegral_tsum fun j => (T.measurable_restartTerm hc j).aemeasurable]
  simp_rw [T.lintegral_restartTerm hc]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top T.succProb_le_one, div_eq_mul_inv, mul_comm]

/-- Upper bound form: `E[c] ≤ K` and `p₀ ≤ p` give `E[∑ c] ≤ K / p₀`. -/
theorem lintegral_restartSum_le {c : (ℕ → Bool) → ℝ≥0∞} (hc : Measurable c) {K p₀ : ℝ≥0∞}
    (hK : ∫⁻ ω, c ω ∂fairBits ≤ K) (hp : p₀ ≤ T.succProb) :
    ∫⁻ ω, T.restartSum c ω ∂fairBits ≤ K / p₀ := by
  rw [T.lintegral_restartSum hc]
  exact ENNReal.div_le_div hK hp

/-! ## The total cost, bits read and number of attempts -/

theorem totalCost_eq : T.totalCost = T.restartSum fun ω => (T.cost ω : ℝ≥0∞) := rfl

theorem totalUsed_eq : T.totalUsed = T.restartSum fun ω => (T.used ω : ℝ≥0∞) := rfl

/-- **Expected total cost** of restarting until success: `E[cost] / p`. -/
theorem lintegral_totalCost :
    ∫⁻ ω, T.totalCost ω ∂fairBits = (∫⁻ ω, (T.cost ω : ℝ≥0∞) ∂fairBits) / T.succProb := by
  rw [totalCost_eq, T.lintegral_restartSum (T.determined_cost.comp _).measurable]

/-- Expected total number of bits read: `E[used] / p`. -/
theorem lintegral_totalUsed :
    ∫⁻ ω, T.totalUsed ω ∂fairBits = (∫⁻ ω, (T.used ω : ℝ≥0∞) ∂fairBits) / T.succProb := by
  rw [totalUsed_eq, T.lintegral_restartSum (T.determined_used.comp _).measurable]

theorem lt_trials_iff (ω : ℕ → Bool) (j : ℕ) : (j : ℕ∞) < T.trials ω ↔ ∀ i < j, T.Fails ω i := by
  unfold trials
  split_ifs with h
  · rw [Nat.cast_lt, Nat.lt_succ_iff, Nat.le_find_iff]
    simp only [not_not]
  · push Not at h
    simp [h]

/-- **Tail of the number of attempts**: `Pr(j < J) = (1 - p) ^ j`. -/
theorem fairBits_lt_trials (j : ℕ) :
    fairBits {ω | (j : ℕ∞) < T.trials ω} = (1 - T.succProb) ^ j := by
  simp_rw [lt_trials_iff]
  exact T.fairBits_forall_fails j

theorem tsum_ite_lt (t : ℕ∞) : ∑' j : ℕ, (if (j : ℕ∞) < t then 1 else 0 : ℝ≥0∞) = t := by
  induction t using ENat.recTopCoe with
  | top =>
    simp only [ENat.natCast_lt_top, ↓reduceIte, ENat.toENNReal_top]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  | coe n =>
    rw [tsum_eq_sum (s := Finset.range n)]
    · rw [Finset.sum_congr rfl fun j hj => ite_eq_left (Nat.cast_lt.2 (Finset.mem_range.1 hj))]
      simp
    · intro j hj
      rw [ite_eq_right]
      simpa using hj

theorem trials_eq_restartSum (ω : ℕ → Bool) : (T.trials ω : ℝ≥0∞) = T.restartSum 1 ω := by
  rw [← tsum_ite_lt]
  refine tsum_congr fun j => ?_
  simp only [restartTerm, Pi.one_apply]
  exact if_congr (T.lt_trials_iff ω j) rfl rfl

/-- **Expected number of attempts**: `E J = 1 / p`. -/
theorem lintegral_trials : ∫⁻ ω, (T.trials ω : ℝ≥0∞) ∂fairBits = T.succProb⁻¹ := by
  simp_rw [trials_eq_restartSum]
  rw [T.lintegral_restartSum (c := 1) measurable_one]
  simp

/-! ## The output law -/

theorem output_eq_none_iff (ω : ℕ → Bool) : T.output ω = none ↔ ∀ j, T.Fails ω j := by
  unfold output
  split_ifs with h
  · exact ⟨fun hn => absurd hn (Nat.find_spec h), fun hall => absurd (hall _) (Nat.find_spec h)⟩
  · push Not at h
    simp [h]

theorem trials_eq_top_iff (ω : ℕ → Bool) : T.trials ω = ⊤ ↔ ∀ j, T.Fails ω j := by
  unfold trials
  split_ifs with h
  · exact ⟨fun hn => absurd hn (ENat.natCast_ne_top _),
      fun hall => absurd (hall _) (Nat.find_spec h)⟩
  · push Not at h
    simp [h]

/-- The first success is attempt `j` and outputs `x`. -/
theorem trials_output_iff (ω : ℕ → Bool) (j : ℕ) (x : α) :
    T.trials ω = (j + 1 : ℕ) ∧ T.output ω = some x ↔
      (∀ i < j, T.Fails ω i) ∧ T.result (T.attempt ω j) = some x := by
  constructor
  · rintro ⟨ht, ho⟩
    by_cases h : ∃ j, ¬T.Fails ω j
    · have ht' : T.trials ω = ((Nat.find h + 1 : ℕ) : ℕ∞) := by
        unfold trials
        rw [dite_eq_left h]
      have ho' : T.output ω = T.result (T.attempt ω (Nat.find h)) := by
        unfold output
        rw [dite_eq_left h]
      have hj : Nat.find h = j := by
        rw [ht'] at ht
        have := ENat.natCast_inj.1 ht
        omega
      subst hj
      exact ⟨fun i hi => not_not.1 (Nat.find_min h hi), ho'.symm.trans ho⟩
    · have ht' : T.trials ω = ⊤ := by
        unfold trials
        rw [dite_eq_right h]
      rw [ht'] at ht
      exact absurd ht (ENat.top_ne_natCast _)
  · rintro ⟨hf, hx⟩
    have h : ∃ j, ¬T.Fails ω j := ⟨j, by simp [Fails, hx]⟩
    have hj : Nat.find h = j :=
      (Nat.find_eq_iff h).2 ⟨by simp [Fails, hx], fun i hi => not_not.2 (hf i hi)⟩
    unfold trials output
    rw [dite_eq_left h, dite_eq_left h, hj]
    exact ⟨rfl, hx⟩

theorem trials_output_mem_iff (ω : ℕ → Bool) (j : ℕ) (E : Set α) :
    (T.trials ω = (j + 1 : ℕ) ∧ ∃ x ∈ E, T.output ω = some x) ↔
      (∀ i < j, T.Fails ω i) ∧ ∃ x ∈ E, T.result (T.attempt ω j) = some x := by
  constructor
  · rintro ⟨ht, x, hx, ho⟩
    exact ⟨((T.trials_output_iff ω j x).1 ⟨ht, ho⟩).1, x, hx,
      ((T.trials_output_iff ω j x).1 ⟨ht, ho⟩).2⟩
  · rintro ⟨hf, x, hx, hr⟩
    exact ⟨((T.trials_output_iff ω j x).2 ⟨hf, hr⟩).1, x, hx,
      ((T.trials_output_iff ω j x).2 ⟨hf, hr⟩).2⟩

theorem measurableSet_result_mem (E : Set α) :
    MeasurableSet {ω | ∃ x ∈ E, T.result ω = some x} :=
  T.measurableSet_determined T.determined_result {r | ∃ x ∈ E, r = some x}

theorem restartTerm_indicator (E : Set α) (j : ℕ) (ω : ℕ → Bool) :
    T.restartTerm ({ω | ∃ x ∈ E, T.result ω = some x}.indicator 1) j ω =
      {ω | T.trials ω = (j + 1 : ℕ) ∧ ∃ x ∈ E, T.output ω = some x}.indicator 1 ω := by
  have hiff := T.trials_output_mem_iff ω j E
  unfold restartTerm
  by_cases hf : ∀ i < j, T.Fails ω i
  · rw [ite_eq_left hf]
    by_cases hr : ∃ x ∈ E, T.result (T.attempt ω j) = some x
    · have h₁ : T.attempt ω j ∈ {ω | ∃ x ∈ E, T.result ω = some x} := hr
      have h₂ : ω ∈ {ω | T.trials ω = (j + 1 : ℕ) ∧ ∃ x ∈ E, T.output ω = some x} :=
        hiff.2 ⟨hf, hr⟩
      exact (indicator_of_mem h₁ 1).trans (indicator_of_mem h₂ 1).symm
    · have h₁ : T.attempt ω j ∉ {ω | ∃ x ∈ E, T.result ω = some x} := hr
      have h₂ : ω ∉ {ω | T.trials ω = (j + 1 : ℕ) ∧ ∃ x ∈ E, T.output ω = some x} :=
        fun h => hr (hiff.1 h).2
      rw [indicator_of_notMem h₁, indicator_of_notMem h₂]
  · have h₂ : ω ∉ {ω | T.trials ω = (j + 1 : ℕ) ∧ ∃ x ∈ E, T.output ω = some x} :=
      fun h => hf (hiff.1 h).1
    rw [ite_eq_right hf, indicator_of_notMem h₂]

theorem restartSum_indicator (E : Set α) (ω : ℕ → Bool) :
    T.restartSum ({ω | ∃ x ∈ E, T.result ω = some x}.indicator 1) ω =
      {ω | ∃ x ∈ E, T.output ω = some x}.indicator 1 ω := by
  simp only [restartSum, restartTerm_indicator]
  by_cases h : ∃ x ∈ E, T.output ω = some x
  · obtain ⟨x, hx, ho⟩ := h
    have hn : T.output ω ≠ none := by simp [ho]
    rw [Ne, output_eq_none_iff] at hn
    push Not at hn
    have ht : T.trials ω = (Nat.find hn + 1 : ℕ) := by
      unfold trials
      rw [dite_eq_left hn]
    rw [tsum_eq_single (Nat.find hn)]
    · have h₁ : ω ∈ {ω | T.trials ω = (Nat.find hn + 1 : ℕ) ∧ ∃ x ∈ E, T.output ω = some x} :=
        ⟨ht, x, hx, ho⟩
      have h₂ : ω ∈ {ω | ∃ x ∈ E, T.output ω = some x} := ⟨x, hx, ho⟩
      exact (indicator_of_mem h₁ 1).trans (indicator_of_mem h₂ 1).symm
    · intro j hj
      rw [indicator_of_notMem]
      rintro ⟨hj', -⟩
      rw [ht] at hj'
      exact hj (Nat.succ_injective (ENat.natCast_inj.1 hj')).symm
  · rw [indicator_of_notMem h]
    refine tsum_eq_zero_iff.2 fun j => indicator_of_notMem ?_ _
    rintro ⟨-, hx⟩
    exact h hx

theorem measurableSet_output_mem (E : Set α) :
    MeasurableSet {ω | ∃ x ∈ E, T.output ω = some x} := by
  have hm := T.measurable_restartSum
    (measurable_one.indicator (T.measurableSet_result_mem E) :
      Measurable ({ω | ∃ x ∈ E, T.result ω = some x}.indicator (1 : (ℕ → Bool) → ℝ≥0∞)))
  have h : {ω | ∃ x ∈ E, T.output ω = some x} =
      T.restartSum ({ω | ∃ x ∈ E, T.result ω = some x}.indicator 1) ⁻¹' {1} := by
    ext ω
    rw [mem_preimage, restartSum_indicator, mem_singleton_iff]
    by_cases h : ω ∈ {ω | ∃ x ∈ E, T.output ω = some x}
    · rw [indicator_of_mem h]
      exact iff_of_true h rfl
    · rw [indicator_of_notMem h]
      exact iff_of_false h zero_ne_one
  rw [h]
  exact hm (measurableSet_singleton 1)

theorem measurableSet_trials_output_mem (j : ℕ) (E : Set α) :
    MeasurableSet {ω | T.trials ω = (j + 1 : ℕ) ∧ ∃ x ∈ E, T.output ω = some x} := by
  have hm := T.measurable_restartTerm
    (measurable_one.indicator (T.measurableSet_result_mem E) :
      Measurable ({ω | ∃ x ∈ E, T.result ω = some x}.indicator (1 : (ℕ → Bool) → ℝ≥0∞))) j
  have h : {ω | T.trials ω = (j + 1 : ℕ) ∧ ∃ x ∈ E, T.output ω = some x} =
      T.restartTerm ({ω | ∃ x ∈ E, T.result ω = some x}.indicator 1) j ⁻¹' {1} := by
    ext ω
    rw [mem_preimage, restartTerm_indicator, mem_singleton_iff]
    by_cases h : ω ∈ {ω | T.trials ω = (j + 1 : ℕ) ∧ ∃ x ∈ E, T.output ω = some x}
    · rw [indicator_of_mem h]
      exact iff_of_true h rfl
    · rw [indicator_of_notMem h]
      exact iff_of_false h zero_ne_one
  rw [h]
  exact hm (measurableSet_singleton 1)

/-- **Output law**: `Pr(output ∈ E) = Pr(result ∈ E) / p`. -/
theorem fairBits_output_mem (E : Set α) :
    fairBits {ω | ∃ x ∈ E, T.output ω = some x} =
      fairBits {ω | ∃ x ∈ E, T.result ω = some x} / T.succProb := by
  have hc : Measurable ({ω | ∃ x ∈ E, T.result ω = some x}.indicator (1 : (ℕ → Bool) → ℝ≥0∞)) :=
    measurable_one.indicator (T.measurableSet_result_mem E)
  rw [← lintegral_indicator_one (T.measurableSet_output_mem E), ← lintegral_indicator_one
    (T.measurableSet_result_mem E), ← T.lintegral_restartSum hc]
  simp_rw [restartSum_indicator]

theorem fairBits_output_eq (x : α) :
    fairBits {ω | T.output ω = some x} = fairBits {ω | T.result ω = some x} / T.succProb := by
  simpa using T.fairBits_output_mem {x}

/-- **The output does not depend on the number of attempts**: the first success is attempt `j`
and outputs a member of `E` with probability `(1 - p) ^ j * Pr(result ∈ E)`. -/
theorem fairBits_trials_output (j : ℕ) (E : Set α) :
    fairBits {ω | T.trials ω = (j + 1 : ℕ) ∧ ∃ x ∈ E, T.output ω = some x} =
      (1 - T.succProb) ^ j * fairBits {ω | ∃ x ∈ E, T.result ω = some x} := by
  have hc : Measurable ({ω | ∃ x ∈ E, T.result ω = some x}.indicator (1 : (ℕ → Bool) → ℝ≥0∞)) :=
    measurable_one.indicator (T.measurableSet_result_mem E)
  rw [← lintegral_indicator_one (T.measurableSet_trials_output_mem j E), ← lintegral_indicator_one
    (T.measurableSet_result_mem E), ← T.lintegral_restartTerm hc]
  simp_rw [restartTerm_indicator]

/-- A trial whose successful results are uniform on `S` gives a uniform output on `S`. -/
theorem uniformOutput_output {S : Set α} {c : ℝ≥0∞}
    (hres : ∀ x, fairBits {ω | T.result ω = some x} = if x ∈ S then c else 0)
    (hp : T.succProb = S.ncard * c) (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    UniformOutput fairBits T.output S := by
  intro x
  change fairBits {ω | T.output ω = some x} = _
  rw [T.fairBits_output_eq, hres, hp]
  split_ifs with hx
  · rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inr hct) (Or.inl (ENNReal.natCast_ne_top _)),
      mul_assoc, ENNReal.inv_mul_cancel hc0 hct, mul_one]
  · exact ENNReal.zero_div

/-! ## Stopping -/

theorem fairBits_output_ne_none :
    fairBits {ω | T.output ω ≠ none} = T.succProb / T.succProb := by
  have h := T.fairBits_output_mem univ
  have h₁ : {ω | ∃ x ∈ univ, T.output ω = some x} = {ω | T.output ω ≠ none} := by
    ext ω
    simp [Option.ne_none_iff_exists']
  have h₂ : {ω | ∃ x ∈ univ, T.result ω = some x} = {ω | T.result ω ≠ none} := by
    ext ω
    simp [Option.ne_none_iff_exists']
  rwa [h₁, h₂] at h

theorem measurableSet_output_ne_none : MeasurableSet {ω | T.output ω ≠ none} := by
  have h := T.measurableSet_output_mem univ
  have h₁ : {ω | ∃ x ∈ univ, T.output ω = some x} = {ω | T.output ω ≠ none} := by
    ext ω
    simp [Option.ne_none_iff_exists']
  rwa [h₁] at h

theorem fairBits_output_none_eq :
    fairBits {ω | T.output ω = none} = 1 - T.succProb / T.succProb := by
  have h : {ω | T.output ω = none} = {ω | T.output ω ≠ none}ᶜ := by
    ext ω
    simp
  rw [h, prob_compl_eq_one_sub T.measurableSet_output_ne_none, fairBits_output_ne_none]

/-- **Almost sure stopping** when one trial succeeds with positive probability. -/
theorem fairBits_output_none (hp : T.succProb ≠ 0) : fairBits {ω | T.output ω = none} = 0 := by
  rw [fairBits_output_none_eq, ENNReal.div_self hp T.succProb_ne_top, tsub_self]

/-- Restarting stops almost surely exactly when one trial can succeed. -/
theorem fairBits_output_none_iff : fairBits {ω | T.output ω = none} = 0 ↔ T.succProb ≠ 0 := by
  refine ⟨fun h hp => ?_, T.fairBits_output_none⟩
  rw [fairBits_output_none_eq, hp, ENNReal.zero_div, tsub_zero] at h
  exact one_ne_zero h

theorem ae_output_ne_none (hp : T.succProb ≠ 0) : ∀ᵐ ω ∂fairBits, T.output ω ≠ none := by
  rw [ae_iff]
  simpa using T.fairBits_output_none hp

/-- The number of attempts is finite almost surely. -/
theorem fairBits_trials_top (hp : T.succProb ≠ 0) : fairBits {ω | T.trials ω = ⊤} = 0 := by
  simp_rw [trials_eq_top_iff, ← output_eq_none_iff]
  exact T.fairBits_output_none hp

theorem restartSum_ne_top {c : (ℕ → Bool) → ℝ≥0∞} (hc : ∀ ω, c ω ≠ ⊤) {ω : ℕ → Bool}
    (h : T.output ω ≠ none) : T.restartSum c ω ≠ ⊤ := by
  rw [Ne, output_eq_none_iff] at h
  push Not at h
  obtain ⟨k, hk⟩ := h
  rw [restartSum, tsum_eq_sum (s := Finset.range (k + 1))]
  · refine ENNReal.sum_ne_top.2 fun j _ => ?_
    unfold restartTerm
    split_ifs
    · exact hc _
    · exact ENNReal.zero_ne_top
  · intro j hj
    rw [Finset.mem_range, not_lt] at hj
    unfold restartTerm
    rw [ite_eq_right]
    intro hf
    exact hk (hf k (by omega))

/-- The total cost is finite almost surely when `p ≠ 0`. -/
theorem ae_totalCost_lt_top (hp : T.succProb ≠ 0) : ∀ᵐ ω ∂fairBits, T.totalCost ω < ⊤ :=
  (T.ae_output_ne_none hp).mono fun _ h =>
    (T.restartSum_ne_top (fun _ => ENNReal.natCast_ne_top _) h).lt_top

/-- The total number of bits read is finite almost surely when `p ≠ 0`. -/
theorem ae_totalUsed_lt_top (hp : T.succProb ≠ 0) : ∀ᵐ ω ∂fairBits, T.totalUsed ω < ⊤ :=
  (T.ae_output_ne_none hp).mono fun _ h =>
    (T.restartSum_ne_top (fun _ => ENNReal.natCast_ne_top _) h).lt_top

/-! ## The random phase of `Execution.ofTrial` -/

theorem ofTrial_halts (d : FiberClass) (k : ℕ) (hp : T.succProb ≠ 0) :
    fairBits {ω | (Execution.ofTrial d k T).sample ω = none} = 0 :=
  T.fairBits_output_none hp

theorem ofTrial_uniform (d : FiberClass) (k : ℕ) {S : Set α} {c : ℝ≥0∞}
    (hres : ∀ x, fairBits {ω | T.result ω = some x} = if x ∈ S then c else 0)
    (hp : T.succProb = S.ncard * c) (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    UniformOutput fairBits (Execution.ofTrial d k T).sample S :=
  T.uniformOutput_output hres hp hc0 hct

theorem ofTrial_lintegral_sampleCost (d : FiberClass) (k : ℕ) :
    ∫⁻ ω, (Execution.ofTrial d k T).sampleCost ω ∂fairBits =
      (∫⁻ ω, (T.cost ω : ℝ≥0∞) ∂fairBits) / T.succProb :=
  T.lintegral_totalCost

theorem ofTrial_lintegral_bitsRead (d : FiberClass) (k : ℕ) :
    ∫⁻ ω, (Execution.ofTrial d k T).bitsRead ω ∂fairBits =
      (∫⁻ ω, (T.used ω : ℝ≥0∞) ∂fairBits) / T.succProb :=
  T.lintegral_totalUsed

end Trial

/-! ## Boundary cases -/

section Examples

open Trial

/-- No failure yet: zero attempts fail with probability one. -/
example {α : Type*} (T : Trial α) : fairBits {ω | ∀ i < 0, T.Fails ω i} = 1 := by
  rw [T.fairBits_forall_fails, pow_zero]

/-- A trial that always fails without reading a bit (`p = 0`): restarting never stops and the
expected cost of a positive cost per attempt is infinite. -/
example : (Trial.ofWord 0 (fun _ => (none : Option Unit)) fun _ => 1).succProb = 0 := by
  simp [succProb, Trial.ofWord]

example : fairBits {ω | (Trial.ofWord 0 (fun _ => (none : Option Unit)) fun _ => 1).output ω =
    none} = 1 := by
  have h : (Trial.ofWord 0 (fun _ => (none : Option Unit)) fun _ => 1).succProb = 0 := by
    simp [succProb, Trial.ofWord]
  rw [fairBits_output_none_eq, h, ENNReal.zero_div, tsub_zero]

example : ∫⁻ ω, (Trial.ofWord 0 (fun _ => (none : Option Unit)) fun _ => 1).totalCost ω
    ∂fairBits = ⊤ := by
  have h : (Trial.ofWord 0 (fun _ => (none : Option Unit)) fun _ => 1).succProb = 0 := by
    simp [succProb, Trial.ofWord]
  rw [lintegral_totalCost, h]
  simp [Trial.ofWord]

/-- A trial that always succeeds (`p = 1`): one attempt, output law equal to the result law. -/
example : (Trial.ofWord 0 (fun _ => some ()) fun _ => 0).succProb = 1 := by
  simp [succProb, Trial.ofWord]

example : ∫⁻ ω, ((Trial.ofWord 0 (fun _ => some ()) fun _ => 0).trials ω : ℝ≥0∞) ∂fairBits = 1 := by
  have h : (Trial.ofWord 0 (fun _ => some ()) fun _ => 0).succProb = 1 := by
    simp [succProb, Trial.ofWord]
  rw [lintegral_trials, h, inv_one]

/-- One bit, success on `true`. The cost "1 on failure, 0 on success" is not independent of
success; its total is the number of failed attempts, with expectation `(1 - p) / p = 1`. -/
example : ∫⁻ ω, (Trial.ofWord 1 (fun u => if u = [true] then some () else none)
      fun _ => 0).restartSum
      ({ω | (Trial.ofWord 1 (fun u => if u = [true] then some () else none)
        fun _ => 0).result ω = none}.indicator 1) ω ∂fairBits = 1 := by
  set T := Trial.ofWord 1 (fun u => if u = [true] then some () else none) fun _ => 0
  have hs : {ω | T.result ω ≠ none} = {ω | takeBits ω [true].length = [true]} := by
    ext ω
    simp [T, Trial.ofWord]
  have hp : T.succProb = 2⁻¹ := by
    rw [succProb, hs, Bits.fairBits_takeBits_eq]
    simp
  rw [T.lintegral_restartSum (measurable_one.indicator T.measurableSet_fails),
    lintegral_indicator_one T.measurableSet_fails, fairBits_fails, hp, ENNReal.one_sub_inv_two,
    ENNReal.div_self (by simp) (by simp)]

end Examples

end LinearFiber
