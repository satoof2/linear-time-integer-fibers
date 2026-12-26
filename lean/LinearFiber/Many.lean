module

public import LinearFiber.Restart
public import LinearFiber.Main
public import LinearFiber.Signed
public import LinearFiber.Presburger
public import LinearFiber.Fair
public import LinearFiber.FairIntegration
import Mathlib.Tactic

/-!
# Independent repeated outputs

Corollary `results:many`: after a single deterministic preparation, `k` outputs drawn one after
the other from a single stream of fair bits are independent and exactly uniform, their total
expected cost is `O((k + 1) L)` and their expected number of fair bits is `k log₂ |F| + O(k)`.

* `StopSampler`: the random phase of an algorithm that reads its stream up to a stopping point
  `stop ω` (`⊤` exactly when it does not stop), whose output, cost and number of bits read are
  determined by the bits before that point, and whose number of bits read is the stopping point.
* `StopSampler.many k`: the first output on `ω`, then the next `k - 1` outputs on the stream left
  after the stopping point (`rest`). `manySum c k` adds a per-run quantity `c` over the `k` runs;
  `manyCost` and `manyBits` are the instances for cost and bits read.
* Freshness (`map_restrict_rest`, `setLIntegral_rest`): conditioned on stopping, the remaining
  stream is again `fairBits`, independent of every event known at the stopping point.
* Product law (`fairBits_manyMem`): `Pr(xᵢ ∈ Eᵢ for all i) = ∏ᵢ Pr(x ∈ Eᵢ)` for arbitrary sets
  `Eᵢ`, so the `k` outputs are independent with the law of one output. A uniform output on `F`
  gives a uniform tuple on `Fᵏ` (`uniformOutput_many`), and almost sure stopping is preserved
  (`fairBits_many_none`).
* Expectations (`lintegral_manySum`): `E[∑ c] = E[c] · ∑_{j<k} Pr(stop)ʲ`, hence `≤ k E[c]`, with
  equality when the sampler stops almost surely.
* Restarting a `Trial` until success is a `StopSampler` (`Restarted.toStopSampler`), with stopping
  point the start of the attempt after the first success, cost `totalCost` and bits `totalUsed`.
  Executions whose random phase is given by a stop sampler (`Describes`) include
  `Execution.ofTrial`, executions that never sample, and `Main.mainExec`.
* `manyExec e S k`: the deterministic phase of `e` once, then `k` runs of `S`.
  `many_samplerSpec` derives the time and law part of the corollary from `SamplerSpec`, and
  `many_fairBitSpec` the bit part from `FairBitSpec`.
* The stop sampler of an execution is unique as far as the repetition is concerned
  (`Describes.stop_eq`, `Describes.many_eq`), so `manyRun e k` uses any one (`samplerOf`).
  `many_statement` gives the whole corollary for one family satisfying both `SamplerSpec` and
  `FairBitSpec`.
* Instances for law and time: `many_main` (fixed integer matrix, `Main.mainExec`), `many_ineq`
  (fixed linear constraints, `Signed.signedExec`) and `many_pres` (fixed Presburger formula,
  `Presburger.presExec`).
* Instances for the refined trial of the fair-bit refinement: `many_fair_normalized` on
  normalized codes and `many_fair_bounded` on the bounded standard form (`fairBoundedExec`:
  linear-time classification once, then law, bits `n log₂ |F| + O(n)` and expected trial cost
  `O(n)`). The trial cost there counts comparisons, not yet bit operations of a program.
* Instances for the fair-bit executions of all three main theorems (law, `O((k + 1) L)` expected
  bit time and `k log₂ |F| + O(k)` expected fair bits on the same execution):
  `many_fair_main` (`FairIntegration.fairMainExec`), `many_fair_ineq`
  (`FairIntegration.fairSignedExec`) and `many_fair_pres` (`FairIntegration.fairPresExec`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace LinearFiber.Many

/-! ## Samplers that stop on the stream -/

/-- The random phase of an algorithm on one input: it reads the stream `ω` up to the stopping
point `stop ω` (`⊤` exactly when it never stops, i.e. when the output is `none`). Output, stopping
point, cost and bits read are determined by the bits before the stopping point, and the number of
bits read is the stopping point. -/
structure StopSampler (α : Type*) where
  /-- The output, `none` if the sampler does not stop. -/
  out : (ℕ → Bool) → Option α
  /-- The number of bits read before stopping, `⊤` if it does not stop. -/
  stop : (ℕ → Bool) → ℕ∞
  /-- The cost in bit operations. -/
  cost : (ℕ → Bool) → ℝ≥0∞
  /-- The number of fair bits read. -/
  bits : (ℕ → Bool) → ℝ≥0∞
  stop_eq_top : ∀ ω, stop ω = ⊤ ↔ out ω = none
  determined : ∀ ω ω' (n : ℕ), stop ω = n → (∀ i < n, ω i = ω' i) →
    stop ω' = n ∧ out ω' = out ω ∧ cost ω' = cost ω
  bits_eq : ∀ ω (n : ℕ), stop ω = n → bits ω = n
  measurable_cost : Measurable cost
  measurable_bits : Measurable bits

namespace StopSampler

variable {α : Type*} (S : StopSampler α)

theorem isStoppingRule : Bits.IsStoppingRule S.stop :=
  fun ω ω' n hn h => (S.determined ω ω' n hn h).1

/-- Events of the output are known at the stopping point. -/
theorem isKnownAt_out (P : Option α → Prop) : Bits.IsKnownAt S.stop {ω | P (S.out ω)} := by
  intro ω ω' n hn h hω
  change P (S.out ω')
  rw [(S.determined ω ω' n hn h).2.1]
  exact hω

theorem exists_stop_iff (ω : ℕ → Bool) : (∃ n : ℕ, S.stop ω = n) ↔ S.out ω ≠ none := by
  rw [ne_eq, ← S.stop_eq_top, ← ne_eq, ENat.ne_top_iff_exists]
  exact ⟨fun ⟨n, hn⟩ => ⟨n, hn.symm⟩, fun ⟨n, hn⟩ => ⟨n, hn.symm⟩⟩

/-- The stream left after the stopping point; the whole stream if the sampler does not stop. -/
def rest (ω : ℕ → Bool) : ℕ → Bool := shiftBits (S.stop ω).toNat ω

theorem rest_of_stop {ω : ℕ → Bool} {n : ℕ} (h : S.stop ω = n) : S.rest ω = shiftBits n ω := by
  rw [rest, h, ENat.toNat_natCast]

theorem rest_of_none {ω : ℕ → Bool} (h : S.out ω = none) : S.rest ω = ω := by
  rw [rest, (S.stop_eq_top ω).2 h, ENat.toNat_top]
  funext i
  simp [shiftBits]

/-- Stopping inside `A` with the remaining stream in `B`. -/
theorem stop_set_eq (A B : Set (ℕ → Bool)) :
    {ω | ∃ n : ℕ, S.stop ω = n ∧ ω ∈ A ∧ shiftBits n ω ∈ B} =
      {ω | S.out ω ≠ none ∧ ω ∈ A ∧ S.rest ω ∈ B} := by
  ext ω
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, hA, hB⟩
    exact ⟨(S.exists_stop_iff ω).1 ⟨n, hn⟩, hA, by rwa [S.rest_of_stop hn]⟩
  · rintro ⟨h, hA, hB⟩
    obtain ⟨n, hn⟩ := (S.exists_stop_iff ω).2 h
    exact ⟨n, hn, hA, by rwa [← S.rest_of_stop hn]⟩

theorem stop_set_eq' (A : Set (ℕ → Bool)) :
    {ω | ∃ n : ℕ, S.stop ω = n ∧ ω ∈ A} = {ω | S.out ω ≠ none ∧ ω ∈ A} := by
  ext ω
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, hA⟩
    exact ⟨(S.exists_stop_iff ω).1 ⟨n, hn⟩, hA⟩
  · rintro ⟨h, hA⟩
    obtain ⟨n, hn⟩ := (S.exists_stop_iff ω).2 h
    exact ⟨n, hn, hA⟩

theorem measurableSet_stops_inter {A : Set (ℕ → Bool)} (hA : Bits.IsKnownAt S.stop A)
    {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    MeasurableSet {ω | S.out ω ≠ none ∧ ω ∈ A ∧ S.rest ω ∈ B} := by
  rw [← S.stop_set_eq]
  exact Bits.measurableSet_stop S.isStoppingRule hA fun _ => hB

theorem measurableSet_out (P : Option α → Prop) : MeasurableSet {ω | P (S.out ω)} := by
  have h1 : {ω | P (S.out ω)} =
      {ω | S.out ω ≠ none ∧ ω ∈ {ω | P (S.out ω)} ∧ S.rest ω ∈ univ} ∪
        ({ω | S.out ω = none} ∩ {ω | P none}) := by
    ext ω
    by_cases h : S.out ω = none <;> simp [h]
  have h2 : {ω | S.out ω = none} =
      {ω | S.out ω ≠ none ∧ ω ∈ univ ∧ S.rest ω ∈ univ}ᶜ := by
    ext ω; simp
  rw [h1, h2]
  refine (S.measurableSet_stops_inter (S.isKnownAt_out P) MeasurableSet.univ).union
    ((S.measurableSet_stops_inter (Bits.isKnownAt_univ _) MeasurableSet.univ).compl.inter ?_)
  by_cases hP : P none
  · simp [hP]
  · simp [hP]

theorem measurable_rest : Measurable S.rest := by
  intro B hB
  have h : S.rest ⁻¹' B = {ω | S.out ω ≠ none ∧ ω ∈ univ ∧ S.rest ω ∈ B} ∪
      ({ω | S.out ω = none} ∩ B) := by
    ext ω
    by_cases h : S.out ω = none <;> simp [h, S.rest_of_none]
  rw [h]
  exact (S.measurableSet_stops_inter (Bits.isKnownAt_univ _) hB).union
    ((S.measurableSet_out fun o => o = none).inter hB)

/-- **Freshness after stopping.** The remaining stream is a fair stream independent of stopping
inside an event known at the stopping point. -/
theorem fairBits_stops_inter {A : Set (ℕ → Bool)} (hA : Bits.IsKnownAt S.stop A)
    {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    fairBits {ω | S.out ω ≠ none ∧ ω ∈ A ∧ S.rest ω ∈ B} =
      fairBits {ω | S.out ω ≠ none ∧ ω ∈ A} * fairBits B := by
  rw [← S.stop_set_eq, ← S.stop_set_eq']
  exact Bits.fairBits_stop_inter_shift S.isStoppingRule hA hB

/-- The probability of stopping. -/
noncomputable def stopProb : ℝ≥0∞ := fairBits {ω | S.out ω ≠ none}

theorem stopProb_le_one : S.stopProb ≤ 1 := prob_le_one

theorem stopProb_eq_one_iff : S.stopProb = 1 ↔ fairBits {ω | S.out ω = none} = 0 := by
  have h : {ω | S.out ω = none} = {ω | S.out ω ≠ none}ᶜ := by ext ω; simp
  rw [h, prob_compl_eq_zero_iff (S.measurableSet_out fun o => o ≠ none), stopProb]

theorem map_restrict_rest :
    (fairBits.restrict {ω | S.out ω ≠ none}).map S.rest = S.stopProb • fairBits := by
  ext B hB
  rw [Measure.map_apply S.measurable_rest hB, Measure.restrict_apply (S.measurable_rest hB)]
  have h := S.fairBits_stops_inter (Bits.isKnownAt_univ _) hB
  have e1 : {ω | S.out ω ≠ none ∧ ω ∈ univ ∧ S.rest ω ∈ B} =
      S.rest ⁻¹' B ∩ {ω | S.out ω ≠ none} := by
    ext ω; simp [and_comm]
  have e2 : {ω | S.out ω ≠ none ∧ ω ∈ (univ : Set (ℕ → Bool))} = {ω | S.out ω ≠ none} := by
    ext ω; simp
  rw [e1, e2] at h
  rw [h, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, stopProb]

/-- Expectation of a function of the remaining stream on stopping. -/
theorem setLIntegral_rest {g : (ℕ → Bool) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in {ω | S.out ω ≠ none}, g (S.rest ω) ∂fairBits = S.stopProb * ∫⁻ ω, g ω ∂fairBits := by
  rw [← lintegral_map hg S.measurable_rest, S.map_restrict_rest, lintegral_smul_measure,
    smul_eq_mul]

/-! ## Repetition on the remaining stream -/

/-- `k` outputs from one stream: the first on `ω`, the others on the stream left after the first
stopping point. `none` if one of the runs does not stop. -/
def many : (k : ℕ) → (ℕ → Bool) → Option (Fin k → α)
  | 0, _ => some Fin.elim0
  | k + 1, ω => (S.out ω).bind fun x => (many k (S.rest ω)).map (Fin.cons x)

/-- A per-run quantity `c` added over the `k` runs; runs after one that does not stop contribute
nothing. -/
noncomputable def manySum (c : (ℕ → Bool) → ℝ≥0∞) : ℕ → (ℕ → Bool) → ℝ≥0∞
  | 0, _ => 0
  | k + 1, ω => c ω + {ω | S.out ω ≠ none}.indicator (fun ω => manySum c k (S.rest ω)) ω

/-- Total cost of `k` runs. -/
noncomputable def manyCost (k : ℕ) : (ℕ → Bool) → ℝ≥0∞ := S.manySum S.cost k

/-- Total number of fair bits read by `k` runs. -/
noncomputable def manyBits (k : ℕ) : (ℕ → Bool) → ℝ≥0∞ := S.manySum S.bits k

@[simp] theorem many_zero (ω : ℕ → Bool) : S.many 0 ω = some Fin.elim0 := rfl

theorem many_succ (k : ℕ) (ω : ℕ → Bool) :
    S.many (k + 1) ω = (S.out ω).bind fun x => (S.many k (S.rest ω)).map (Fin.cons x) := rfl

theorem many_one (ω : ℕ → Bool) : S.many 1 ω = (S.out ω).map fun x => fun _ => x := by
  rw [many_succ, many_zero]
  cases S.out ω with
  | none => rfl
  | some x =>
    simp only [Option.bind_some, Option.map_some, Option.some.injEq]
    funext i
    fin_cases i
    rfl

theorem many_succ_eq_some {k : ℕ} {ω : ℕ → Bool} {xs : Fin (k + 1) → α} :
    S.many (k + 1) ω = some xs ↔
      S.out ω = some (xs 0) ∧ S.many k (S.rest ω) = some (Fin.tail xs) := by
  rw [many_succ]
  constructor
  · intro h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨by simpa using hx, by simpa using hys⟩
  · rintro ⟨h1, h2⟩
    rw [h1, Option.bind_some, h2, Option.map_some, Fin.cons_self_tail]

/-- The event that the `k` outputs exist and output `i` lies in `E i`. -/
def manyMem (k : ℕ) (E : Fin k → Set α) : Set (ℕ → Bool) :=
  {ω | ∃ xs, S.many k ω = some xs ∧ ∀ i, xs i ∈ E i}

theorem manyMem_zero (E : Fin 0 → Set α) : S.manyMem 0 E = univ := by
  ext ω
  simp only [manyMem, many_zero, Option.some.injEq, mem_ofPred_eq, mem_univ, iff_true]
  exact ⟨_, rfl, fun i => i.elim0⟩

theorem manyMem_succ (k : ℕ) (E : Fin (k + 1) → Set α) :
    S.manyMem (k + 1) E = {ω | S.out ω ≠ none ∧ ω ∈ {ω | ∃ x ∈ E 0, S.out ω = some x} ∧
      S.rest ω ∈ S.manyMem k fun i => E i.succ} := by
  ext ω
  simp only [manyMem, mem_ofPred_eq]
  constructor
  · rintro ⟨xs, hxs, hE⟩
    obtain ⟨h1, h2⟩ := S.many_succ_eq_some.1 hxs
    exact ⟨by simp [h1], ⟨xs 0, hE 0, h1⟩, Fin.tail xs, h2, fun i => hE i.succ⟩
  · rintro ⟨-, ⟨x, hx, h1⟩, ys, h2, hE⟩
    refine ⟨Fin.cons x ys, S.many_succ_eq_some.2 ⟨by simpa using h1, by simpa using h2⟩, ?_⟩
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hx
    · simpa using hE i

theorem measurableSet_manyMem (k : ℕ) (E : Fin k → Set α) : MeasurableSet (S.manyMem k E) := by
  induction k with
  | zero => rw [manyMem_zero]; exact MeasurableSet.univ
  | succ k ih =>
    rw [manyMem_succ]
    exact S.measurableSet_stops_inter (S.isKnownAt_out fun o => ∃ x ∈ E 0, o = some x) (ih _)

/-- **Product law.** The `k` outputs drawn from one stream are independent, each with the law of
a single output: `Pr(xᵢ ∈ Eᵢ for all i) = ∏ᵢ Pr(x ∈ Eᵢ)`, for arbitrary sets `Eᵢ`. -/
theorem fairBits_manyMem (k : ℕ) (E : Fin k → Set α) :
    fairBits (S.manyMem k E) = ∏ i, fairBits {ω | ∃ x ∈ E i, S.out ω = some x} := by
  induction k with
  | zero => rw [manyMem_zero, measure_univ, Finset.univ_eq_empty, Finset.prod_empty]
  | succ k ih =>
    rw [manyMem_succ, S.fairBits_stops_inter (S.isKnownAt_out fun o => ∃ x ∈ E 0, o = some x)
      (S.measurableSet_manyMem k _), ih, Fin.prod_univ_succ]
    congr 2
    ext ω
    simp only [mem_ofPred_eq, and_iff_right_iff_imp]
    rintro ⟨x, -, hx⟩
    simp [hx]

theorem preimage_many_some (k : ℕ) (xs : Fin k → α) :
    S.many k ⁻¹' {some xs} = S.manyMem k fun i => {xs i} := by
  ext ω
  simp only [mem_preimage, mem_singleton_iff, manyMem, mem_ofPred_eq]
  constructor
  · intro h; exact ⟨xs, h, fun i => rfl⟩
  · rintro ⟨ys, h, hys⟩
    rw [h, show ys = xs from funext hys]

/-- Joint law of the `k` outputs: the product of the laws of single outputs. -/
theorem fairBits_many_eq (k : ℕ) (xs : Fin k → α) :
    fairBits {ω | S.many k ω = some xs} = ∏ i, fairBits {ω | S.out ω = some (xs i)} := by
  rw [show {ω | S.many k ω = some xs} = S.many k ⁻¹' {some xs} from rfl, preimage_many_some,
    fairBits_manyMem]
  simp only [mem_singleton_iff, exists_eq_left]

theorem many_eq_none_iff (k : ℕ) (ω : ℕ → Bool) :
    S.many k ω = none ↔ ω ∈ (S.manyMem k fun _ => univ)ᶜ := by
  simp only [manyMem, mem_compl_iff, mem_ofPred_eq, mem_univ, implies_true, and_true, not_exists]
  constructor
  · intro h xs h'; rw [h] at h'; cases h'
  · intro h
    cases h' : S.many k ω with
    | none => rfl
    | some xs => exact absurd h' (h xs)

/-- The `k` runs all stop with probability `Pr(stop) ^ k`. -/
theorem fairBits_many_ne_none (k : ℕ) :
    fairBits {ω | S.many k ω ≠ none} = S.stopProb ^ k := by
  have h := S.fairBits_manyMem k fun _ => univ
  have e : S.manyMem k (fun _ => univ) = {ω | S.many k ω ≠ none} := by
    ext ω
    have := S.many_eq_none_iff k ω
    simp only [mem_compl_iff] at this
    simp only [mem_ofPred_eq, ne_eq, this, not_not]
  have e' : {ω | ∃ x ∈ (univ : Set α), S.out ω = some x} = {ω | S.out ω ≠ none} := by
    ext ω
    simp [Option.ne_none_iff_exists']
  rw [e, e'] at h
  rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, stopProb]

/-- **Almost sure stopping is preserved.** -/
theorem fairBits_many_none (h : fairBits {ω | S.out ω = none} = 0) (k : ℕ) :
    fairBits {ω | S.many k ω = none} = 0 := by
  have e : {ω | S.many k ω = none} = (S.manyMem k fun _ => univ)ᶜ := by
    ext ω; exact S.many_eq_none_iff k ω
  rw [e, prob_compl_eq_zero_iff (S.measurableSet_manyMem k _)]
  have e' : S.manyMem k (fun _ => univ) = {ω | S.many k ω ≠ none} := by
    ext ω
    have := S.many_eq_none_iff k ω
    simp only [mem_compl_iff] at this
    simp only [mem_ofPred_eq, ne_eq, this, not_not]
  rw [e', fairBits_many_ne_none, (S.stopProb_eq_one_iff).2 h, one_pow]

theorem ncard_pi_const {β : Type*} {F : Set β} (hF : F.Finite) (k : ℕ) :
    (Set.univ.pi fun _ : Fin k => F).ncard = F.ncard ^ k := by
  rw [Set.ncard, encard_pi_eq_prod_encard, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← hF.cast_ncard_eq]
  norm_cast

/-- **Uniform tuples.** If one output is exactly uniform on a finite set `F`, the `k` outputs are
exactly uniform on `Fᵏ`, i.e. independent and each uniform on `F`. -/
theorem uniformOutput_many {F : Set α} (hF : F.Finite) (h : UniformOutput fairBits S.out F)
    (k : ℕ) : UniformOutput fairBits (S.many k) (Set.univ.pi fun _ => F) := by
  classical
  intro xs
  have hx : ∀ x, fairBits {ω | S.out ω = some x} = if x ∈ F then (F.ncard : ℝ≥0∞)⁻¹ else 0 :=
    fun x => h x
  rw [preimage_many_some, S.fairBits_manyMem]
  simp only [mem_singleton_iff, exists_eq_left]
  simp_rw [hx]
  split_ifs with hxs
  · rw [Set.mem_univ_pi] at hxs
    simp only [hxs, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ncard_pi_const hF, Nat.cast_pow, ENNReal.inv_pow]
  · rw [Set.mem_univ_pi] at hxs
    push Not at hxs
    obtain ⟨i, hi⟩ := hxs
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-! ## Expected totals -/

theorem measurable_manySum {c : (ℕ → Bool) → ℝ≥0∞} (hc : Measurable c) (k : ℕ) :
    Measurable (S.manySum c k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact hc.add ((ih.comp S.measurable_rest).indicator (S.measurableSet_out fun o => o ≠ none))

theorem lintegral_manySum_succ {c : (ℕ → Bool) → ℝ≥0∞} (hc : Measurable c) (k : ℕ) :
    ∫⁻ ω, S.manySum c (k + 1) ω ∂fairBits =
      ∫⁻ ω, c ω ∂fairBits + S.stopProb * ∫⁻ ω, S.manySum c k ω ∂fairBits := by
  change ∫⁻ ω, (c ω + {ω | S.out ω ≠ none}.indicator (fun ω => S.manySum c k (S.rest ω)) ω)
    ∂fairBits = _
  rw [lintegral_add_left hc, lintegral_indicator (S.measurableSet_out fun o => o ≠ none),
    S.setLIntegral_rest (S.measurable_manySum hc k)]

/-- **Expected total of `k` runs**: `E[c] · ∑_{j<k} Pr(stop)ʲ`. -/
theorem lintegral_manySum {c : (ℕ → Bool) → ℝ≥0∞} (hc : Measurable c) (k : ℕ) :
    ∫⁻ ω, S.manySum c k ω ∂fairBits =
      (∑ j ∈ Finset.range k, S.stopProb ^ j) * ∫⁻ ω, c ω ∂fairBits := by
  induction k with
  | zero => simp [manySum]
  | succ k ih =>
    rw [S.lintegral_manySum_succ hc, ih, Finset.sum_range_succ', pow_zero, add_mul, one_mul,
      add_comm, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ', mul_assoc]

theorem sum_stopProb_le (k : ℕ) : ∑ j ∈ Finset.range k, S.stopProb ^ j ≤ k := by
  calc ∑ j ∈ Finset.range k, S.stopProb ^ j ≤ ∑ _j ∈ Finset.range k, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun j _ => pow_le_one₀ bot_le S.stopProb_le_one
    _ = k := by simp

/-- `E[∑ c] ≤ k E[c]` in general. -/
theorem lintegral_manySum_le {c : (ℕ → Bool) → ℝ≥0∞} (hc : Measurable c) (k : ℕ) :
    ∫⁻ ω, S.manySum c k ω ∂fairBits ≤ k * ∫⁻ ω, c ω ∂fairBits := by
  rw [S.lintegral_manySum hc]
  gcongr
  exact S.sum_stopProb_le k

/-- `E[∑ c] = k E[c]` when the sampler stops almost surely. -/
theorem lintegral_manySum_eq {c : (ℕ → Bool) → ℝ≥0∞} (hc : Measurable c)
    (h : fairBits {ω | S.out ω = none} = 0) (k : ℕ) :
    ∫⁻ ω, S.manySum c k ω ∂fairBits = k * ∫⁻ ω, c ω ∂fairBits := by
  rw [S.lintegral_manySum hc, (S.stopProb_eq_one_iff).2 h]
  simp

theorem lintegral_manyCost_le (k : ℕ) :
    ∫⁻ ω, S.manyCost k ω ∂fairBits ≤ k * ∫⁻ ω, S.cost ω ∂fairBits :=
  S.lintegral_manySum_le S.measurable_cost k

theorem lintegral_manyBits_le (k : ℕ) :
    ∫⁻ ω, S.manyBits k ω ∂fairBits ≤ k * ∫⁻ ω, S.bits ω ∂fairBits :=
  S.lintegral_manySum_le S.measurable_bits k

/-- The total number of bits read by `k` runs that all stop is the position where the last one
stops; the next run would start on the stream after it. -/
theorem manyBits_eq_of_many (k : ℕ) {ω : ℕ → Bool} (h : S.many k ω ≠ none) :
    ∃ n : ℕ, S.manyBits k ω = n := by
  induction k generalizing ω with
  | zero => exact ⟨0, by simp [manyBits, manySum]⟩
  | succ k ih =>
    have hout : S.out ω ≠ none := by
      intro h0; apply h; rw [many_succ, h0]; rfl
    have hrest : S.many k (S.rest ω) ≠ none := by
      intro h0; apply h; rw [many_succ, h0]; cases S.out ω <;> rfl
    obtain ⟨n, hn⟩ := (S.exists_stop_iff ω).2 hout
    obtain ⟨m, hm⟩ := ih hrest
    refine ⟨n + m, ?_⟩
    change S.bits ω + {ω | S.out ω ≠ none}.indicator (fun ω => S.manySum S.bits k (S.rest ω)) ω
      = _
    rw [indicator_of_mem (show ω ∈ {ω | S.out ω ≠ none} from hout)]
    change S.bits ω + S.manyBits k (S.rest ω) = _
    rw [S.bits_eq ω n hn, hm]
    push_cast; rfl

end StopSampler

/-! ## Restarting a trial is a stop sampler -/

namespace Restarted

open Classical LinearFiber.Trial

variable {α : Type*} (T : LinearFiber.Trial α)

/-- Position after the first successful attempt, `⊤` if every attempt fails. -/
noncomputable def stopPos (ω : ℕ → Bool) : ℕ∞ :=
  if h : ∃ j, ¬T.Fails ω j then (T.start ω (Nat.find h + 1) : ℕ∞) else ⊤

theorem start_mono (ω : ℕ → Bool) : Monotone (T.start ω) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

theorem start_eq_sum (ω : ℕ → Bool) (n : ℕ) :
    T.start ω n = ∑ j ∈ Finset.range n, T.used (T.attempt ω j) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- Two streams agreeing before the end of attempt `J` have the same first `J + 1` attempts. -/
theorem attempts_congr {ω ω' : ℕ → Bool} {J : ℕ}
    (h : ∀ i < T.start ω (J + 1), ω i = ω' i) :
    ∀ j ≤ J + 1, T.start ω' j = T.start ω j ∧
      (j ≤ J → T.result (T.attempt ω' j) = T.result (T.attempt ω j) ∧
        T.used (T.attempt ω' j) = T.used (T.attempt ω j) ∧
        T.cost (T.attempt ω' j) = T.cost (T.attempt ω j)) := by
  intro j hj
  induction j with
  | zero =>
    refine ⟨rfl, fun _ => ?_⟩
    simp only [attempt_zero]
    have h0 : ∀ i < T.used ω, ω i = ω' i := fun i hi =>
      h i (lt_of_lt_of_le (show i < T.start ω 1 by simpa [start, shiftBits_zero'] using hi)
        ((start_mono T) ω (Nat.succ_le_succ (Nat.zero_le J))))
    obtain ⟨a, b, c⟩ := T.determined ω ω' h0
    exact ⟨a, b, c⟩
  | succ j ih =>
    obtain ⟨hs, ha⟩ := ih (Nat.le_of_succ_le hj)
    have hjJ : j ≤ J := Nat.le_of_succ_le_succ hj
    -- attempt `j` reads only bits before `start (j + 1) ≤ start (J + 1)`.
    have hread : ∀ i < T.used (T.attempt ω j),
        T.attempt ω j i = T.attempt ω' j i := by
      intro i hi
      simp only [attempt, shiftBits, hs]
      refine h _ (lt_of_lt_of_le ?_ ((start_mono T) ω (Nat.succ_le_succ hjJ)))
      show T.start ω j + i < T.start ω j + T.used (shiftBits (T.start ω j) ω)
      exact Nat.add_lt_add_left hi _
    obtain ⟨a, b, c⟩ := T.determined _ _ hread
    have hs' : T.start ω' (j + 1) = T.start ω (j + 1) := by
      change T.start ω' j + T.used (T.attempt ω' j) = T.start ω j + T.used (T.attempt ω j)
      rw [hs, b]
    refine ⟨hs', fun hj' => ?_⟩
    have hread' : ∀ i < T.used (T.attempt ω (j + 1)),
        T.attempt ω (j + 1) i = T.attempt ω' (j + 1) i := by
      intro i hi
      simp only [attempt, shiftBits, hs']
      refine h _ (lt_of_lt_of_le ?_ ((start_mono T) ω (Nat.succ_le_succ hj')))
      show T.start ω (j + 1) + i < T.start ω (j + 1) + T.used (shiftBits (T.start ω (j + 1)) ω)
      exact Nat.add_lt_add_left hi _
    obtain ⟨a', b', c'⟩ := T.determined _ _ hread'
    exact ⟨a', b', c'⟩

theorem stopPos_eq_top_iff (ω : ℕ → Bool) : (stopPos T) ω = ⊤ ↔ T.output ω = none := by
  rw [output_eq_none_iff, stopPos]
  split_ifs with h
  · simp only [ENat.natCast_ne_top, false_iff, not_forall]
    exact h
  · push Not at h
    simpa using h

/-- Agreement before the stopping point gives the same first success. -/
theorem stopPos_congr {ω ω' : ℕ → Bool} {n : ℕ} (hn : (stopPos T) ω = n)
    (h : ∀ i < n, ω i = ω' i) :
    ∃ J, (∀ j < J, T.Fails ω j) ∧ ¬T.Fails ω J ∧ (∀ j < J, T.Fails ω' j) ∧ ¬T.Fails ω' J ∧
      T.start ω (J + 1) = n ∧ T.start ω' (J + 1) = n ∧
      ∀ j ≤ J, T.result (T.attempt ω' j) = T.result (T.attempt ω j) ∧
        T.used (T.attempt ω' j) = T.used (T.attempt ω j) ∧
        T.cost (T.attempt ω' j) = T.cost (T.attempt ω j) := by
  unfold stopPos at hn
  split_ifs at hn with hex
  · have hn' : T.start ω (Nat.find hex + 1) = n := by exact_mod_cast hn
    set J := Nat.find hex
    have hagree := attempts_congr T (J := J) (by rw [hn']; exact h)
    have hfail : ∀ j < J, T.Fails ω j := fun j hj => not_not.1 (Nat.find_min hex hj)
    have hsucc : ¬T.Fails ω J := Nat.find_spec hex
    have hF : ∀ j ≤ J, (T.Fails ω' j ↔ T.Fails ω j) := fun j hj => by
      simp only [Fails, ((hagree j (by omega)).2 hj).1]
    refine ⟨J, hfail, hsucc, fun j hj => (hF j hj.le).2 (hfail j hj),
      fun h' => hsucc ((hF J le_rfl).1 h'), hn', ?_, fun j hj => (hagree j (by omega)).2 hj⟩
    rw [(hagree (J + 1) le_rfl).1, hn']
  · exact absurd hn (ENat.top_ne_natCast n)

theorem stopPos_of_first {ω : ℕ → Bool} {J : ℕ} (hf : ∀ j < J, T.Fails ω j)
    (hs : ¬T.Fails ω J) : (stopPos T) ω = T.start ω (J + 1) := by
  have hex : ∃ j, ¬T.Fails ω j := ⟨J, hs⟩
  have hJ : Nat.find hex = J :=
    le_antisymm (Nat.find_min' hex hs) (not_lt.1 fun hlt => Nat.find_spec hex (hf _ hlt))
  simp [stopPos, hex, hJ]

theorem output_of_first {ω : ℕ → Bool} {J : ℕ} (hf : ∀ j < J, T.Fails ω j)
    (hs : ¬T.Fails ω J) : T.output ω = T.result (T.attempt ω J) := by
  have hex : ∃ j, ¬T.Fails ω j := ⟨J, hs⟩
  have hJ : Nat.find hex = J :=
    le_antisymm (Nat.find_min' hex hs) (not_lt.1 fun hlt => Nat.find_spec hex (hf _ hlt))
  simp [output, hex, hJ]

/-- A restart sum up to the first success `J` is a finite sum. -/
theorem restartSum_of_first (c : ℕ → ℝ≥0∞) {ω : ℕ → Bool} {J : ℕ} (hf : ∀ j < J, T.Fails ω j)
    (hs : ¬T.Fails ω J) :
    (∑' j, if ∀ i < j, T.Fails ω i then c j else 0) = ∑ j ∈ Finset.range (J + 1), c j := by
  rw [tsum_eq_sum (s := Finset.range (J + 1))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_left fun i hi => hf i (by simp at hj; omega)]
  · intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [ite_eq_right fun h => hs (h J (by omega))]

theorem totalCost_of_first {ω : ℕ → Bool} {J : ℕ} (hf : ∀ j < J, T.Fails ω j)
    (hs : ¬T.Fails ω J) :
    T.totalCost ω = ∑ j ∈ Finset.range (J + 1), (T.cost (T.attempt ω j) : ℝ≥0∞) :=
  (restartSum_of_first T) (fun j => (T.cost (T.attempt ω j) : ℝ≥0∞)) hf hs

theorem totalUsed_of_first {ω : ℕ → Bool} {J : ℕ} (hf : ∀ j < J, T.Fails ω j)
    (hs : ¬T.Fails ω J) : T.totalUsed ω = T.start ω (J + 1) := by
  rw [totalUsed, (restartSum_of_first T) (fun j => (T.used (T.attempt ω j) : ℝ≥0∞)) hf hs,
    start_eq_sum]
  push_cast; rfl

/-- **Restarting until success** as a stop sampler: output `T.output`, stopping point after the
first successful attempt, cost `T.totalCost`, bits `T.totalUsed`. -/
noncomputable def toStopSampler : Many.StopSampler α where
  out := T.output
  stop := (stopPos T)
  cost := T.totalCost
  bits := T.totalUsed
  stop_eq_top := (stopPos_eq_top_iff T)
  determined ω ω' n hn h := by
    obtain ⟨J, hf, hs, hf', hs', h1, h1', hagree⟩ := (stopPos_congr T) hn h
    refine ⟨?_, ?_, ?_⟩
    · rw [(stopPos_of_first T) hf' hs', h1']
    · rw [(output_of_first T) hf' hs', (output_of_first T) hf hs, (hagree J le_rfl).1]
    · rw [(totalCost_of_first T) hf' hs', (totalCost_of_first T) hf hs]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(hagree j (by simp at hj; omega)).2.2]
  bits_eq ω n hn := by
    unfold stopPos at hn
    split_ifs at hn with hex
    · have hf : ∀ j < Nat.find hex, T.Fails ω j := fun j hj => not_not.1 (Nat.find_min hex hj)
      rw [(totalUsed_of_first T) hf (Nat.find_spec hex)]
      exact_mod_cast hn
    · exact absurd hn (ENat.top_ne_natCast n)
  measurable_cost := T.measurable_restartSum (T.determined_cost.comp _).measurable
  measurable_bits := T.measurable_restartSum (T.determined_used.comp _).measurable

@[simp] theorem toStopSampler_out : (toStopSampler T).out = T.output := rfl
@[simp] theorem toStopSampler_cost : (toStopSampler T).cost = T.totalCost := rfl
@[simp] theorem toStopSampler_bits : (toStopSampler T).bits = T.totalUsed := rfl

end Restarted

/-! ## Executions -/

/-- The sampler that never stops: the random phase of an execution that does not sample. -/
def StopSampler.never (α : Type*) : StopSampler α where
  out _ := none
  stop _ := ⊤
  cost _ := 0
  bits _ := 0
  stop_eq_top _ := by simp
  determined _ _ n hn _ := absurd hn (ENat.top_ne_natCast n)
  bits_eq _ n hn := absurd hn (ENat.top_ne_natCast n)
  measurable_cost := measurable_const
  measurable_bits := measurable_const

/-- The random phase of the execution `e` is the stop sampler `S`. -/
structure Describes {α : Type*} (S : StopSampler α) (e : Execution α) : Prop where
  sample : e.sample = S.out
  sampleCost : e.sampleCost = S.cost
  bitsRead : e.bitsRead = S.bits

theorem describes_ofTrial {α : Type*} (d : FiberClass) (c : ℕ) (T : LinearFiber.Trial α) :
    Describes (Restarted.toStopSampler T) (Execution.ofTrial d c T) := ⟨rfl, rfl, rfl⟩

theorem describes_never {α : Type*} {e : Execution α} (h1 : ∀ ω, e.sample ω = none)
    (h2 : ∀ ω, e.sampleCost ω = 0) (h3 : ∀ ω, e.bitsRead ω = 0) :
    Describes (StopSampler.never α) e :=
  ⟨funext h1, funext h2, funext h3⟩

/-- The execution that runs the deterministic phase of `e` once and then `k` runs of `S` on one
stream, each on the bits left by the previous one. -/
noncomputable def manyExec {α : Type*} (e : Execution α) (S : StopSampler α) (k : ℕ) :
    Execution (Fin k → α) where
  decision := e.decision
  decideCost := e.decideCost
  sample := S.many k
  sampleCost := S.manyCost k
  bitsRead := S.manyBits k

theorem lintegral_totalTime_manyExec {α : Type*} (e : Execution α) (S : StopSampler α) (k : ℕ) :
    ∫⁻ ω, Bounded.totalTime (manyExec e S k) ω ∂fairBits =
      e.decideCost + ∫⁻ ω, S.manyCost k ω ∂fairBits := by
  simp only [Bounded.totalTime, manyExec]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

/-- **Corollary (independent outputs), law and time** (`results:many`). For a family of
executions satisfying `SamplerSpec` whose random phases are stop samplers, on every finite
nonempty `F i` and for every `k`: the `k` outputs drawn from one stream are exactly uniform on
`(F i)ᵏ` (hence independent and each uniform), they all exist almost surely, the decision is the
correct classification, and the expected total time, with the deterministic phase counted once,
is at most `C (k + 1) len i`. -/
theorem many_samplerSpec {ι α : Type*} {F : ι → Set α} {len : ι → ℕ} {run : ι → Execution α}
    (S : ι → StopSampler α) (hS : ∀ i, Describes (S i) (run i)) (h : SamplerSpec F len run) :
    ∃ C : ℕ, ∀ i, (F i).Finite → (F i).Nonempty → ∀ k : ℕ,
      ClassifiesAs (F i) (manyExec (run i) (S i) k).decision ∧
      UniformOutput fairBits (manyExec (run i) (S i) k).sample (Set.univ.pi fun _ => F i) ∧
      fairBits {ω | (manyExec (run i) (S i) k).sample ω = none} = 0 ∧
      ∫⁻ ω, Bounded.totalTime (manyExec (run i) (S i) k) ω ∂fairBits ≤
        ((C * ((k + 1) * len i) : ℕ) : ℝ≥0∞) := by
  obtain ⟨C₁, hC₁⟩ := h.decide_linear
  obtain ⟨C₂, hC₂⟩ := h.sample_linear
  refine ⟨max C₁ C₂, fun i hf hne k => ⟨h.classify i, ?_, ?_, ?_⟩⟩
  · have hu := h.uniform i hf hne
    rw [(hS i).sample] at hu
    exact (S i).uniformOutput_many hf hu k
  · have hh := h.halts i hf hne
    rw [(hS i).sample] at hh
    exact (S i).fairBits_many_none hh k
  · rw [lintegral_totalTime_manyExec]
    have h1 : ((run i).decideCost : ℝ≥0∞) ≤ ((max C₁ C₂ * len i : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (hC₁ i).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    have h2 : ∫⁻ ω, (S i).manyCost k ω ∂fairBits ≤ ((k * (max C₂ C₁ * len i) : ℕ) : ℝ≥0∞) := by
      refine ((S i).lintegral_manyCost_le k).trans ?_
      rw [← (hS i).sampleCost, Nat.cast_mul]
      gcongr
      refine (hC₂ i hf hne).trans ?_
      exact_mod_cast Nat.mul_le_mul_right _ (le_max_left _ _)
    calc ((run i).decideCost : ℝ≥0∞) + ∫⁻ ω, (S i).manyCost k ω ∂fairBits
        ≤ ((max C₁ C₂ * len i : ℕ) : ℝ≥0∞) + ((k * (max C₂ C₁ * len i) : ℕ) : ℝ≥0∞) :=
          add_le_add h1 h2
      _ = ((max C₁ C₂ * ((k + 1) * len i) : ℕ) : ℝ≥0∞) := by
          rw [max_comm C₂ C₁]
          norm_cast
          ring

/-- **Corollary (independent outputs), fair bits** (`results:many`). Under `FairBitSpec`, the `k`
outputs read at most `k log₂ |F i| + C k` fair bits in expectation. -/
theorem many_fairBitSpec {ι α : Type*} {F : ι → Set α} {run : ι → Execution α}
    (S : ι → StopSampler α) (hS : ∀ i, Describes (S i) (run i)) (h : FairBitSpec F run) :
    ∃ C : ℝ, ∀ i, (F i).Finite → (F i).Nonempty → ∀ k : ℕ,
      ∫⁻ ω, (manyExec (run i) (S i) k).bitsRead ω ∂fairBits ≤
        ENNReal.ofReal (k * Real.logb 2 (F i).ncard + k * C) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun i hf hne k => ?_⟩
  refine ((S i).lintegral_manyBits_le k).trans ?_
  rw [← (hS i).bitsRead, ← mul_add, ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
  gcongr
  exact hC i hf hne

/-! ## The stop sampler of an execution is unique -/

section Canonical

variable {α : Type*}

/-- Two stop samplers describing the same execution have the same stopping point: it is `⊤`
exactly when there is no output and otherwise the number of bits read. -/
theorem Describes.stop_eq {S S' : StopSampler α} {e : Execution α} (h : Describes S e)
    (h' : Describes S' e) : S.stop = S'.stop := by
  funext ω
  by_cases hn : e.sample ω = none
  · rw [(S.stop_eq_top ω).2 (by rw [← h.sample]; exact hn),
      (S'.stop_eq_top ω).2 (by rw [← h'.sample]; exact hn)]
  · obtain ⟨n, hn1⟩ := (S.exists_stop_iff ω).2 (by rw [← h.sample]; exact hn)
    obtain ⟨n', hn2⟩ := (S'.exists_stop_iff ω).2 (by rw [← h'.sample]; exact hn)
    have e1 := S.bits_eq ω n hn1
    have e2 := S'.bits_eq ω n' hn2
    rw [← h.bitsRead] at e1
    rw [← h'.bitsRead, e1] at e2
    rw [hn1, hn2, show n = n' by exact_mod_cast e2]

/-- Hence the `k` outputs drawn from one stream are determined by the execution. -/
theorem Describes.many_eq {S S' : StopSampler α} {e : Execution α} (h : Describes S e)
    (h' : Describes S' e) (k : ℕ) : S.many k = S'.many k := by
  have hst := h.stop_eq h'
  have hout : S.out = S'.out := h.sample.symm.trans h'.sample
  have hrest : S.rest = S'.rest := by
    funext ω; simp only [StopSampler.rest, hst]
  induction k with
  | zero => rfl
  | succ k ih =>
    funext ω
    rw [StopSampler.many_succ, StopSampler.many_succ, hout, hrest, ih]

theorem Describes.manySum_eq {S S' : StopSampler α} {e : Execution α} (h : Describes S e)
    (h' : Describes S' e) (c : (ℕ → Bool) → ℝ≥0∞) (k : ℕ) : S.manySum c k = S'.manySum c k := by
  have hst := h.stop_eq h'
  have hout : S.out = S'.out := h.sample.symm.trans h'.sample
  have hrest : S.rest = S'.rest := by
    funext ω; simp only [StopSampler.rest, hst]
  induction k with
  | zero => rfl
  | succ k ih =>
    funext ω
    simp only [StopSampler.manySum, hout, hrest, ih]

/-- The random phase of `e` is given by some stop sampler. -/
def HasStopSampler (e : Execution α) : Prop := ∃ S : StopSampler α, Describes S e

open Classical in
/-- The stop sampler of an execution (`StopSampler.never` if there is none). By
`Describes.stop_eq` and `Describes.many_eq` the choice does not matter. -/
noncomputable def samplerOf (e : Execution α) : StopSampler α :=
  if h : HasStopSampler e then h.choose else StopSampler.never α

theorem describes_samplerOf {e : Execution α} (h : HasStopSampler e) :
    Describes (samplerOf e) e := by
  rw [samplerOf, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- The deterministic phase of `e` once, then `k` runs of its random phase on one stream. -/
noncomputable def manyRun (e : Execution α) (k : ℕ) : Execution (Fin k → α) :=
  manyExec e (samplerOf e) k

theorem hasStopSampler_ofTrial (d : FiberClass) (c : ℕ) (T : LinearFiber.Trial α) :
    HasStopSampler (Execution.ofTrial d c T) :=
  ⟨_, describes_ofTrial d c T⟩

theorem hasStopSampler_of_null {e : Execution α} (h1 : ∀ ω, e.sample ω = none)
    (h2 : ∀ ω, e.sampleCost ω = 0) (h3 : ∀ ω, e.bitsRead ω = 0) : HasStopSampler e :=
  ⟨_, describes_never h1 h2 h3⟩

/-- **Corollary (independent outputs)** (`results:many`) for one family of executions satisfying
both `SamplerSpec` and `FairBitSpec`: on every finite nonempty `F i` and for every `k`, after one
deterministic phase the `k` outputs are correctly classified, exactly uniform on `(F i)ᵏ`, exist
almost surely, cost at most `C (k + 1) len i` in expectation and read at most
`k log₂ |F i| + k D` fair bits in expectation. -/
theorem many_statement {ι : Type*} {F : ι → Set α} {len : ι → ℕ} {run : ι → Execution α}
    (hS : ∀ i, HasStopSampler (run i)) (h : SamplerSpec F len run) (hb : FairBitSpec F run) :
    ∃ (C : ℕ) (D : ℝ), ∀ i, (F i).Finite → (F i).Nonempty → ∀ k : ℕ,
      ClassifiesAs (F i) (manyRun (run i) k).decision ∧
      UniformOutput fairBits (manyRun (run i) k).sample (Set.univ.pi fun _ => F i) ∧
      fairBits {ω | (manyRun (run i) k).sample ω = none} = 0 ∧
      ∫⁻ ω, Bounded.totalTime (manyRun (run i) k) ω ∂fairBits ≤
        ((C * ((k + 1) * len i) : ℕ) : ℝ≥0∞) ∧
      ∫⁻ ω, (manyRun (run i) k).bitsRead ω ∂fairBits ≤
        ENNReal.ofReal (k * Real.logb 2 (F i).ncard + k * D) := by
  have hd : ∀ i, Describes (samplerOf (run i)) (run i) := fun i => describes_samplerOf (hS i)
  obtain ⟨C, hC⟩ := many_samplerSpec (fun i => samplerOf (run i)) hd h
  obtain ⟨D, hD⟩ := many_fairBitSpec (fun i => samplerOf (run i)) hd hb
  exact ⟨C, D, fun i hf hne k => ⟨(hC i hf hne k).1, (hC i hf hne k).2.1, (hC i hf hne k).2.2.1,
    (hC i hf hne k).2.2.2, hD i hf hne k⟩⟩

/-- The law and time part alone, from `SamplerSpec`. -/
theorem many_statement_time {ι : Type*} {F : ι → Set α} {len : ι → ℕ} {run : ι → Execution α}
    (hS : ∀ i, HasStopSampler (run i)) (h : SamplerSpec F len run) :
    ∃ C : ℕ, ∀ i, (F i).Finite → (F i).Nonempty → ∀ k : ℕ,
      ClassifiesAs (F i) (manyRun (run i) k).decision ∧
      UniformOutput fairBits (manyRun (run i) k).sample (Set.univ.pi fun _ => F i) ∧
      fairBits {ω | (manyRun (run i) k).sample ω = none} = 0 ∧
      ∫⁻ ω, Bounded.totalTime (manyRun (run i) k) ω ∂fairBits ≤
        ((C * ((k + 1) * len i) : ℕ) : ℝ≥0∞) :=
  many_samplerSpec (fun i => samplerOf (run i)) (fun i => describes_samplerOf (hS i)) h

end Canonical

/-! ## The theorem on a fixed integer matrix -/

section Main

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)

open Classical in
/-- The random phase of `Main.mainExec A b` as a stop sampler. -/
noncomputable def mainSampler (b : Fin k → ℤ) : StopSampler (Fin m → ℕ) :=
  if Cone.fiberTrivial A then
    if (Bounded.standardFamily A).branches b = [] then StopSampler.never _
    else Restarted.toStopSampler (TrialCost.Family.sampler ((Bounded.standardFamily A).branches b))
  else StopSampler.never _

theorem describes_mainSampler (b : Fin k → ℤ) : Describes (mainSampler A b) (Main.mainExec A b) := by
  unfold mainSampler
  cases hc : Cone.fiberTrivial A
  · rw [Main.mainExec_of_nontrivial hc]
    exact describes_never (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · rw [Main.mainExec_of_trivial hc]
    simp only [ite_true]
    unfold Bounded.PreparedFamily.exec
    split_ifs with hnil
    · rw [hnil]
      exact describes_never (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    · rw [Bounded.boundedExecution_of_ne_nil _ hnil]
      exact describes_ofTrial _ _ _

/-- **Corollary (independent outputs) for a fixed integer matrix, law and time.** One
deterministic phase of `Main.mainExec A b`, then `k` outputs from one stream: correct
classification, exactly uniform and independent outputs on a finite nonempty fiber, almost sure
termination, expected total time at most `C (k + 1) L` with `C` depending only on `A`. -/
theorem many_main :
    ∃ C : ℕ, ∀ b : Fin k → ℤ, (fiber A b).Finite → (fiber A b).Nonempty → ∀ n : ℕ,
      ClassifiesAs (fiber A b) (manyExec (Main.mainExec A b) (mainSampler A b) n).decision ∧
      UniformOutput fairBits (manyExec (Main.mainExec A b) (mainSampler A b) n).sample
        (Set.univ.pi fun _ => fiber A b) ∧
      fairBits {ω | (manyExec (Main.mainExec A b) (mainSampler A b) n).sample ω = none} = 0 ∧
      ∫⁻ ω, Bounded.totalTime (manyExec (Main.mainExec A b) (mainSampler A b) n) ω ∂fairBits ≤
        ((C * ((n + 1) * inputLen b) : ℕ) : ℝ≥0∞) :=
  many_samplerSpec (mainSampler A) (describes_mainSampler A) (Main.fiberStatement_mainExec A)

end Main

/-! ## The theorem on fixed linear constraints -/

section Ineq

variable {k l m : ℕ}

theorem hasStopSampler_mergedExec {N : ℕ} {α : Type*} (f : (Fin N → ℕ) → α) (inf : Bool)
    (cost : ℕ) (rs : List (TrialCost.Family.Ready N)) :
    HasStopSampler (Signed.mergedExec f inf cost rs) := by
  unfold Signed.mergedExec
  split_ifs
  · exact hasStopSampler_of_null (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · exact hasStopSampler_of_null (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · exact hasStopSampler_ofTrial _ _ _

theorem hasStopSampler_signedExec (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)
    (p : (Fin k → ℤ) × (Fin l → ℤ)) : HasStopSampler (Signed.signedExec A H p) :=
  hasStopSampler_mergedExec _ _ _ _

/-- **Corollary (independent outputs) for fixed linear constraints, law and time.** One
deterministic phase of `Signed.signedExec A H (b, h)`, then `n` outputs from one stream: correct
classification, exactly uniform and independent outputs on a finite nonempty set, almost sure
termination, expected total time at most `C (n + 1) L` with `C` depending only on `A, H`. -/
theorem many_ineq (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ) :
    ∃ C : ℕ, ∀ p : (Fin k → ℤ) × (Fin l → ℤ), (ineqSet A H p.1 p.2).Finite →
      (ineqSet A H p.1 p.2).Nonempty → ∀ n : ℕ,
      ClassifiesAs (ineqSet A H p.1 p.2) (manyRun (Signed.signedExec A H p) n).decision ∧
      UniformOutput fairBits (manyRun (Signed.signedExec A H p) n).sample
        (Set.univ.pi fun _ => ineqSet A H p.1 p.2) ∧
      fairBits {ω | (manyRun (Signed.signedExec A H p) n).sample ω = none} = 0 ∧
      ∫⁻ ω, Bounded.totalTime (manyRun (Signed.signedExec A H p) n) ω ∂fairBits ≤
        ((C * ((n + 1) * inputLen (Fin.append p.1 p.2)) : ℕ) : ℝ≥0∞) :=
  many_statement_time (hasStopSampler_signedExec A H) (Signed.ineqStatement_signedExec A H)

end Ineq

/-! ## The theorem on a fixed Presburger formula -/

section Pres

theorem hasStopSampler_presExec (n p : ℕ) (φ : Elimination.Formula) (t : Fin p → ℤ) :
    HasStopSampler (Presburger.presExec n p φ t) :=
  hasStopSampler_mergedExec _ _ _ _

/-- **Corollary (independent outputs) for a fixed Presburger formula, law and time.** One
deterministic phase of `Presburger.presExec n p φ t`, then `k` outputs from one stream: correct
classification, exactly uniform and independent outputs on a finite nonempty `F_t`, almost sure
termination, expected total time at most `C (k + 1) L` with `C` depending only on `φ`. -/
theorem many_pres (n p : ℕ) (φ : Elimination.Formula) :
    ∃ C : ℕ, ∀ t : Fin p → ℤ, (Presburger.solSet n φ t).Finite →
      (Presburger.solSet n φ t).Nonempty → ∀ k : ℕ,
      ClassifiesAs (Presburger.solSet n φ t) (manyRun (Presburger.presExec n p φ t) k).decision ∧
      UniformOutput fairBits (manyRun (Presburger.presExec n p φ t) k).sample
        (Set.univ.pi fun _ => Presburger.solSet n φ t) ∧
      fairBits {ω | (manyRun (Presburger.presExec n p φ t) k).sample ω = none} = 0 ∧
      ∫⁻ ω, Bounded.totalTime (manyRun (Presburger.presExec n p φ t) k) ω ∂fairBits ≤
        ((C * ((k + 1) * inputLen t) : ℕ) : ℝ≥0∞) :=
  many_statement_time (hasStopSampler_presExec n p φ) (Presburger.presStatement φ)

end Pres

/-! ## The refined trial on normalized codes -/

section FairCodes

variable {m : ℕ}

/-- **Corollary (independent outputs) for the refined trial**, from the current statement of the
fair-bit refinement on normalized codes: after a deterministic phase of cost `dc i`, the `n`
outputs drawn from one stream are exactly uniform on `(F i)ⁿ`, exist almost surely, read at most
`n log₂ |F i| + n D` fair bits and cost at most `dc i + n C` in expectation, with `C, D`
depending only on `s, K, d₀, M, m, C₀`. -/
theorem many_fair_normalized {ι : Type*} (F : ι → Set (Fin m → ℕ))
    (ps : ι → List (AffineBox m)) {s K d₀ M : ℕ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hrep : ∀ i, Box.Represents ((ps i).map AffineBox.toBox) (F i))
    (hsize : ∀ i, Box.SizeBound ((ps i).map AffineBox.toBox) C₀ (F i))
    (hlen : ∀ i, (ps i).length ≤ s) (hden : ∀ i, ∀ P ∈ ps i, P.den ^ P.dim ≤ K)
    (hdim : ∀ i, ∀ P ∈ ps i, P.dim ≤ d₀) (hcoef : ∀ i, ∀ P ∈ ps i, Fair.coefBound P ≤ M)
    (dec : ι → FiberClass) (dc : ι → ℕ) :
    ∃ C D : ℝ, ∀ i, (F i).Nonempty → ∀ n : ℕ,
      let e := Execution.ofTrial (dec i) (dc i) (Fair.fairTrial (Fair.normCode (ps i)))
      UniformOutput fairBits (manyRun e n).sample (Set.univ.pi fun _ => F i) ∧
      fairBits {ω | (manyRun e n).sample ω = none} = 0 ∧
      ∫⁻ ω, (manyRun e n).bitsRead ω ∂fairBits ≤
        ENNReal.ofReal (n * Real.logb 2 (F i).ncard + n * D) ∧
      ∫⁻ ω, Bounded.totalTime (manyRun e n) ω ∂fairBits ≤ dc i + ENNReal.ofReal (n * C) := by
  obtain ⟨hb, ⟨C, hC⟩, -, hu⟩ :=
    Fair.fair_normalized_family F ps hC₀ hrep hsize hlen hden hdim hcoef dec dc
  set run := fun i => Execution.ofTrial (dec i) (dc i) (Fair.fairTrial (Fair.normCode (ps i)))
  have hS : ∀ i, Describes (samplerOf (run i)) (run i) :=
    fun i => describes_samplerOf (hasStopSampler_ofTrial _ _ _)
  obtain ⟨D, hD⟩ := many_fairBitSpec (fun i => samplerOf (run i)) hS hb
  refine ⟨C, D, fun i hne n => ?_⟩
  have hf : (F i).Finite := (hrep i).finite
  obtain ⟨hu1, hu2⟩ := hu i hne
  rw [(hS i).sample] at hu1 hu2
  refine ⟨(samplerOf (run i)).uniformOutput_many hf hu1 n,
    (samplerOf (run i)).fairBits_many_none hu2 n, hD i hf hne n, ?_⟩
  change ∫⁻ ω, Bounded.totalTime (manyExec (run i) (samplerOf (run i)) n) ω ∂fairBits ≤ _
  rw [lintegral_totalTime_manyExec]
  gcongr
  · exact le_rfl
  · refine ((samplerOf (run i)).lintegral_manyCost_le n).trans ?_
    rw [← (hS i).sampleCost, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    gcongr
    exact hC i hne

end FairCodes

/-! ## The refined trial on the bounded standard form -/

section FairBounded

variable {k m : ℕ}

/-- The execution of the fair-bit refinement on the bounded standard form: the deterministic
phase of `Bounded.standardFamily E` (classification in linear time), then restarts of the refined
trial on the normalized code of the retained boxes. -/
noncomputable def fairBoundedExec (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) :
    Execution (Fin m → ℕ) :=
  Execution.ofTrial ((Bounded.standardFamily E).exec h).decision
    ((Bounded.standardFamily E).exec h).decideCost
    (Fair.fairTrial (Fair.normCode (Partition.partitionAffineBoxes E h)))

/-- **Corollary (independent outputs) for the refined trial on the bounded standard form.** For a
fixed matrix `E` and every right-hand side `h` with a bounded relaxation and a nonempty fiber,
after one deterministic phase (linear time, correct classification) the `n` outputs drawn from one
stream are exactly uniform on `(fiber E h)ⁿ`, exist almost surely, read at most
`n log₂ |fiber E h| + n D` fair bits in expectation, and the expected total of the deterministic
time and the trial costs is at most `C L + n C'`, with `C, C', D` depending only on `E`.

The cost of a trial here is the `cost` field of `Fair.fairTrial`, the number of comparisons of rows
with extrema, not yet the bit-operation cost of a program. -/
theorem many_fair_bounded (E : Matrix (Fin k) (Fin m) ℤ) :
    ∃ (C : ℕ) (C' D : ℝ), ∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) →
      (fiber E h).Nonempty → ∀ n : ℕ,
      ClassifiesAs (fiber E h) (manyRun (fairBoundedExec E h) n).decision ∧
      UniformOutput fairBits (manyRun (fairBoundedExec E h) n).sample
        (Set.univ.pi fun _ => fiber E h) ∧
      fairBits {ω | (manyRun (fairBoundedExec E h) n).sample ω = none} = 0 ∧
      ∫⁻ ω, (manyRun (fairBoundedExec E h) n).bitsRead ω ∂fairBits ≤
        ENNReal.ofReal (n * Real.logb 2 (fiber E h).ncard + n * D) ∧
      ∫⁻ ω, Bounded.totalTime (manyRun (fairBoundedExec E h) n) ω ∂fairBits ≤
        ((C * inputLen h : ℕ) : ℝ≥0∞) + ENNReal.ofReal (n * C') := by
  obtain ⟨hb, ⟨C', hC'⟩, -, hu⟩ := Fair.fair_bounded E
    (fun h => ((Bounded.standardFamily E).exec h.1).decision)
    (fun h => ((Bounded.standardFamily E).exec h.1).decideCost)
  set run := fun h : {h : Fin k → ℤ // Bornology.IsBounded (relax E h)} => fairBoundedExec E h.1
  have hS : ∀ h, Describes (samplerOf (run h)) (run h) :=
    fun h => describes_samplerOf (hasStopSampler_ofTrial _ _ _)
  obtain ⟨D, hD⟩ := many_fairBitSpec (fun h => samplerOf (run h)) hS hb
  refine ⟨(Bounded.standardFamily E).prepConst, C', D, fun h hbd hne n => ?_⟩
  set h' : {h : Fin k → ℤ // Bornology.IsBounded (relax E h)} := ⟨h, hbd⟩
  have hf : (fiber E h).Finite := (Partition.partitionBoxes_represents hbd).finite
  obtain ⟨hu1, hu2⟩ := hu h' hne
  change UniformOutput fairBits (run h').sample (fiber E h) at hu1
  change fairBits {ω | (run h').sample ω = none} = 0 at hu2
  rw [(hS h').sample] at hu1 hu2
  refine ⟨(Bounded.standardFamily E).classify hbd,
    (samplerOf (run h')).uniformOutput_many hf hu1 n,
    (samplerOf (run h')).fairBits_many_none hu2 n, hD h' hf hne n, ?_⟩
  change ∫⁻ ω, Bounded.totalTime (manyExec (run h') (samplerOf (run h')) n) ω ∂fairBits ≤ _
  rw [lintegral_totalTime_manyExec]
  gcongr
  · change ((Bounded.standardFamily E).exec h).decideCost ≤ _
    simp only [Bounded.PreparedFamily.exec, Bounded.boundedExecution_decideCost]
    exact (Bounded.standardFamily E).prepTime_le h
  · refine ((samplerOf (run h')).lintegral_manyCost_le n).trans ?_
    rw [← (hS h').sampleCost, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    gcongr
    exact hC' h' hne

end FairBounded

/-! ## The three main theorems with fair-bit refinement (`results:many` + `results:fair`) -/

section FairThree

open LinearFiber.FairIntegration

theorem hasStopSampler_fairMergedExec {N : ℕ} {α : Type*} (f : (Fin N → ℕ) → α) (inf : Bool)
    (cost : ℕ) (Xs : List (Fair.Tape.FairBox N)) :
    HasStopSampler (fairMergedExec f inf cost Xs) := by
  unfold fairMergedExec
  split_ifs
  · exact hasStopSampler_of_null (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · exact hasStopSampler_of_null (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · exact hasStopSampler_ofTrial _ _ _

theorem hasStopSampler_fairMainExec {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) :
    HasStopSampler (fairMainExec A b) := by
  unfold fairMainExec
  split_ifs
  · exact hasStopSampler_fairMergedExec _ _ _ _
  · exact hasStopSampler_of_null (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem hasStopSampler_fairSignedExec {k l m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)
    (H : Matrix (Fin l) (Fin m) ℤ) (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    HasStopSampler (fairSignedExec A H p) :=
  hasStopSampler_fairMergedExec _ _ _ _

theorem hasStopSampler_fairPresExec (n p : ℕ) (φ : Elimination.Formula) (t : Fin p → ℤ) :
    HasStopSampler (fairPresExec n p φ t) :=
  hasStopSampler_fairMergedExec _ _ _ _

/-- **Corollary (independent outputs) for a fixed integer matrix, time and fair bits.**
One deterministic phase of `fairMainExec A b`, then `n` outputs from one stream: correct
classification, exactly uniform and independent outputs on `(fiber A b)ⁿ`, almost sure
termination, expected total bit time `O_A((n + 1) L)` and expected fair bits
`n log₂ |fiber A b| + O_A(n)` on the same execution. -/
theorem many_fair_main {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) :
    ∃ (C : ℕ) (D : ℝ), ∀ b : Fin k → ℤ, (fiber A b).Finite → (fiber A b).Nonempty → ∀ n : ℕ,
      ClassifiesAs (fiber A b) (manyRun (fairMainExec A b) n).decision ∧
      UniformOutput fairBits (manyRun (fairMainExec A b) n).sample
        (Set.univ.pi fun _ => fiber A b) ∧
      fairBits {ω | (manyRun (fairMainExec A b) n).sample ω = none} = 0 ∧
      ∫⁻ ω, Bounded.totalTime (manyRun (fairMainExec A b) n) ω ∂fairBits ≤
        ((C * ((n + 1) * inputLen b) : ℕ) : ℝ≥0∞) ∧
      ∫⁻ ω, (manyRun (fairMainExec A b) n).bitsRead ω ∂fairBits ≤
        ENNReal.ofReal (n * Real.logb 2 (fiber A b).ncard + n * D) :=
  many_statement (hasStopSampler_fairMainExec A) (fairMain_spec A).1 (fairMain_spec A).2

/-- **Corollary (independent outputs) for fixed linear constraints, time and fair bits.**
One deterministic phase of `fairSignedExec A H (b, h)`, then `n` outputs from one stream: correct
classification, exactly uniform and independent outputs on `(ineqSet A H b h)ⁿ`, almost sure
termination, expected total bit time `O_{A,H}((n + 1) L)` and expected fair bits
`n log₂ |ineqSet A H b h| + O_{A,H}(n)` on the same execution. -/
theorem many_fair_ineq {k l m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)
    (H : Matrix (Fin l) (Fin m) ℤ) :
    ∃ (C : ℕ) (D : ℝ), ∀ p : (Fin k → ℤ) × (Fin l → ℤ), (ineqSet A H p.1 p.2).Finite →
      (ineqSet A H p.1 p.2).Nonempty → ∀ n : ℕ,
      ClassifiesAs (ineqSet A H p.1 p.2) (manyRun (fairSignedExec A H p) n).decision ∧
      UniformOutput fairBits (manyRun (fairSignedExec A H p) n).sample
        (Set.univ.pi fun _ => ineqSet A H p.1 p.2) ∧
      fairBits {ω | (manyRun (fairSignedExec A H p) n).sample ω = none} = 0 ∧
      ∫⁻ ω, Bounded.totalTime (manyRun (fairSignedExec A H p) n) ω ∂fairBits ≤
        ((C * ((n + 1) * inputLen (Fin.append p.1 p.2)) : ℕ) : ℝ≥0∞) ∧
      ∫⁻ ω, (manyRun (fairSignedExec A H p) n).bitsRead ω ∂fairBits ≤
        ENNReal.ofReal (n * Real.logb 2 (ineqSet A H p.1 p.2).ncard + n * D) :=
  many_statement (hasStopSampler_fairSignedExec A H) (fairSigned_spec A H).1 (fairSigned_spec A H).2

/-- **Corollary (independent outputs) for a fixed Presburger formula, time and fair bits.**
One deterministic phase of `fairPresExec n p φ t`, then `k` outputs from one stream: correct
classification, exactly uniform and independent outputs on `(solSet n φ t)ᵏ`, almost sure
termination, expected total bit time `O_φ((k + 1) L)` and expected fair bits
`k log₂ |solSet n φ t| + O_φ(k)` on the same execution. -/
theorem many_fair_pres (n p : ℕ) (φ : Elimination.Formula) :
    ∃ (C : ℕ) (D : ℝ), ∀ t : Fin p → ℤ, (Presburger.solSet n φ t).Finite →
      (Presburger.solSet n φ t).Nonempty → ∀ k : ℕ,
      ClassifiesAs (Presburger.solSet n φ t) (manyRun (fairPresExec n p φ t) k).decision ∧
      UniformOutput fairBits (manyRun (fairPresExec n p φ t) k).sample
        (Set.univ.pi fun _ => Presburger.solSet n φ t) ∧
      fairBits {ω | (manyRun (fairPresExec n p φ t) k).sample ω = none} = 0 ∧
      ∫⁻ ω, Bounded.totalTime (manyRun (fairPresExec n p φ t) k) ω ∂fairBits ≤
        ((C * ((k + 1) * inputLen t) : ℕ) : ℝ≥0∞) ∧
      ∫⁻ ω, (manyRun (fairPresExec n p φ t) k).bitsRead ω ∂fairBits ≤
        ENNReal.ofReal (k * Real.logb 2 (Presburger.solSet n φ t).ncard + k * D) :=
  many_statement (hasStopSampler_fairPresExec n p φ)
    (fairPres_spec (n := n) (p := p) φ).1 (fairPres_spec (n := n) (p := p) φ).2

end FairThree

/-! ## Boundary examples -/

section Examples

/-- `k = 0`: the empty tuple, no cost and no bits. -/
example {α : Type*} (S : StopSampler α) (ω : ℕ → Bool) :
    S.many 0 ω = some Fin.elim0 ∧ S.manyCost 0 ω = 0 ∧ S.manyBits 0 ω = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- `k = 1` is the sampler itself. -/
example {α : Type*} (S : StopSampler α) (ω : ℕ → Bool) (x : α) :
    S.many 1 ω = some (fun _ => x) ↔ S.out ω = some x := by
  rw [StopSampler.many_one]
  constructor
  · intro h
    cases hx : S.out ω with
    | none => rw [hx] at h; cases h
    | some y =>
      rw [hx] at h
      simp only [Option.map_some, Option.some.injEq] at h
      rw [congrFun h 0]
  · intro h; rw [h]; rfl

/-- The sampler that never stops gives no tuple for `k ≥ 1`, and costs nothing. -/
example (k : ℕ) (ω : ℕ → Bool) :
    (StopSampler.never ℕ).many (k + 1) ω = none ∧ (StopSampler.never ℕ).manyCost (k + 1) ω = 0 := by
  refine ⟨rfl, ?_⟩
  simp [StopSampler.manyCost, StopSampler.manySum, StopSampler.never]

/-- A trial that reads no bit and always succeeds stops at position `0`: the stream is not
consumed. -/
example (ω : ℕ → Bool) :
    (Restarted.toStopSampler (LinearFiber.Trial.ofWord 0 (fun _ => some ()) fun _ => 1)).stop ω = 0 := by
  have hs : ¬(LinearFiber.Trial.ofWord 0 (fun _ => some ()) fun _ => 1).Fails ω 0 := by
    simp [LinearFiber.Trial.Fails, LinearFiber.Trial.ofWord]
  change Restarted.stopPos _ ω = 0
  rw [Restarted.stopPos_of_first _ (J := 0) (fun j hj => absurd hj (Nat.not_lt_zero _)) hs]
  rfl

end Examples

end LinearFiber.Many
