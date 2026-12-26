module

public import LinearFiber.Core
public import LinearFiber.Reuse

/-!
# Fair bit strings

Facts about the stream `fairBits` of independent fair bits used by the sampling argument.

* Fixed-length words: the first `q` bits spell a given word with probability `2⁻¹ ^ q`
  (`fairBits_takeBits_eq`, `fairBits_cylFin`), the empty word `q = 0` included, so a predicate on
  words of length `q` holds with probability `#{good words} * 2⁻¹ ^ q` (`fairBits_takeBits_mem`).
* Variable-length stopping prefixes: a stopping rule `τ` reads the stream and stops after
  `τ ω = n` bits, or never (`τ ω = ⊤`); whether it stops after `n` bits depends on those bits only
  (`IsStoppingRule`). For an event `A` known when the rule stops (`IsKnownAt`), the unread suffix is
  again a fair stream, independent of `A` and of stopping (`fairBits_stop_inter_shift`,
  `cond_stop_shift`). The proof writes the stopped event as the disjoint union of the cylinders of
  a prefix-free set of stopping words (`stopWords`, `stop_eq_biUnion_cyl`).
* Total stopping times such as the length read by a `Trial` (`fairBits_inter_shiftBits_total`,
  `fairBits_trial_shiftBits`).

Nothing is assumed measurable: stopped events are countable unions of cylinders.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace LinearFiber.Bits

open Reuse (cyl)

/-! ## The stream and its cylinders -/

theorem fairBits_eq_bits : fairBits = Reuse.bits := rfl

theorem shiftBits_eq_shift : shiftBits = Reuse.shift := rfl

theorem takeBits_eq_word : takeBits = Reuse.word := rfl

@[simp] theorem takeBits_length (ω : ℕ → Bool) (n : ℕ) : (takeBits ω n).length = n :=
  List.length_ofFn

/-- `ω'` lies in the cylinder of the first `n` bits of `ω` iff both agree below `n`. -/
theorem mem_cyl_takeBits {ω ω' : ℕ → Bool} {n : ℕ} :
    ω' ∈ cyl (takeBits ω n) ↔ ∀ i < n, ω i = ω' i := by
  simp only [Reuse.cyl, takeBits, List.length_ofFn, List.getElem_ofFn, mem_ofPred_eq]
  exact forall₂_congr fun _ _ => eq_comm

/-- The first `|u|` bits spell `u` iff the stream lies in the cylinder of `u`. -/
theorem takeBits_eq_iff {ω : ℕ → Bool} {u : List Bool} :
    takeBits ω u.length = u ↔ ω ∈ cyl u := by
  constructor
  · rintro h
    rw [← h]
    exact Reuse.mem_word ω _
  · intro h
    exact List.ext_getElem (by simp) fun i _ h₂ => by simp [takeBits, h i h₂]

theorem nonempty_cyl (u : List Bool) : (cyl u).Nonempty :=
  ⟨fun i => u.getD i false, fun i h => by simp [List.getElem?_eq_getElem h]⟩

/-! ## Words of a fixed length -/

theorem two_inv_pow (q : ℕ) : (2⁻¹ : ℝ≥0∞) ^ q = ((2 : ℝ≥0∞) ^ q)⁻¹ := ENNReal.inv_pow.symm

theorem two_inv_pow_toReal (q : ℕ) : ((2⁻¹ : ℝ≥0∞) ^ q).toReal = (2 : ℝ) ^ (-(q : ℤ)) := by
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, zpow_neg, zpow_natCast, inv_pow]
  simp

/-- A word `u` of length `q` is read first with probability `2⁻¹ ^ q`; for `q = 0` this is `1`. -/
theorem fairBits_takeBits_eq (u : List Bool) :
    fairBits {ω | takeBits ω u.length = u} = 2⁻¹ ^ u.length := by
  have : {ω | takeBits ω u.length = u} = cyl u := Set.ext fun _ => takeBits_eq_iff
  rw [this]
  exact Reuse.bits_cyl u

/-- The law of the first `q` bits: uniform on the `2 ^ q` words of length `q`. -/
theorem fairBits_takeBits_eq' (q : ℕ) (u : List Bool) :
    fairBits {ω | takeBits ω q = u} = if u.length = q then 2⁻¹ ^ q else 0 := by
  split_ifs with h
  · subst h
    exact fairBits_takeBits_eq u
  · have : {ω | takeBits ω q = u} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω (hω : takeBits ω q = u) =>
        h (by rw [← hω, takeBits_length])
    rw [this, measure_empty]

/-- Words given as functions on `Fin q`. -/
theorem fairBits_cylFin {q : ℕ} (w : Fin q → Bool) :
    fairBits {ω | ∀ i : Fin q, ω i = w i} = 2⁻¹ ^ q := by
  rw [← Reuse.cyl_ofFn]
  exact Reuse.bits_cyl_ofFn w

theorem measurableSet_cylFin {q : ℕ} (w : Fin q → Bool) :
    MeasurableSet {ω : ℕ → Bool | ∀ i : Fin q, ω i = w i} := by
  rw [← Reuse.cyl_ofFn]
  exact Reuse.measurableSet_cyl _

/-- A predicate of the first `q` bits holds with probability `#{good words} * 2⁻¹ ^ q`. -/
theorem fairBits_takeBits_mem (q : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    fairBits {ω | P (takeBits ω q)} =
      ((Finset.univ.filter fun w : Fin q → Bool => P (List.ofFn w)).card : ℝ≥0∞) * 2⁻¹ ^ q := by
  set F := Finset.univ.filter fun w : Fin q → Bool => P (List.ofFn w)
  have hset : {ω | P (takeBits ω q)} = ⋃ w ∈ F, {ω : ℕ → Bool | ∀ i : Fin q, ω i = w i} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, F, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · intro h
      exact ⟨fun i => ω i, h, fun _ => rfl⟩
    · rintro ⟨w, hw, hω⟩
      have : takeBits ω q = List.ofFn w := by
        simp only [takeBits]
        congr 1
        funext i
        exact hω i
      rwa [this]
  rw [hset, measure_biUnion_finset]
  · simp [fairBits_cylFin]
  · intro w _ w' _ hne
    refine Set.disjoint_left.mpr fun ω h h' => hne ?_
    funext i
    rw [← (h : ∀ i : Fin q, ω i = w i) i, (h' : ∀ i : Fin q, ω i = w' i) i]
  · exact fun w _ => measurableSet_cylFin w

/-! ## Variable-length stopping prefixes -/

/-- A stopping rule reads the stream bit by bit and stops after the first `n` bits (`τ ω = n`) or
never (`τ ω = ⊤`). Whether it stops after `n` bits depends only on those `n` bits. -/
def IsStoppingRule (τ : (ℕ → Bool) → ℕ∞) : Prop :=
  ∀ ω ω' (n : ℕ), τ ω = n → (∀ i < n, ω i = ω' i) → τ ω' = n

/-- The event `A` is known when `τ` stops: on streams where `τ` stops after `n` bits, membership
in `A` depends only on those bits. -/
def IsKnownAt (τ : (ℕ → Bool) → ℕ∞) (A : Set (ℕ → Bool)) : Prop :=
  ∀ ω ω' (n : ℕ), τ ω = n → (∀ i < n, ω i = ω' i) → ω ∈ A → ω' ∈ A

theorem isKnownAt_univ (τ : (ℕ → Bool) → ℕ∞) : IsKnownAt τ univ := fun _ _ _ _ _ _ => trivial

theorem IsKnownAt.inter {τ : (ℕ → Bool) → ℕ∞} {A A' : Set (ℕ → Bool)} (hA : IsKnownAt τ A)
    (hA' : IsKnownAt τ A') : IsKnownAt τ (A ∩ A') :=
  fun ω ω' n hn h hω => ⟨hA ω ω' n hn h hω.1, hA' ω ω' n hn h hω.2⟩

/-- Events of the bits read before stopping are known when the rule stops. -/
theorem isKnownAt_takeBits {τ : (ℕ → Bool) → ℕ∞} (hτ : IsStoppingRule τ)
    (E : List Bool → Prop) : IsKnownAt τ {ω | ∃ n : ℕ, τ ω = n ∧ E (takeBits ω n)} := by
  rintro ω ω' n hn h ⟨k, hk, hE⟩
  have hkn : k = n := by exact_mod_cast hk.symm.trans hn
  subst hkn
  refine ⟨k, hτ ω ω' k hk h, ?_⟩
  rwa [← Trial.takeBits_congr h]

/-- Stopping words: the rule stops exactly at the end of `u` on every stream starting with `u`,
and every such stream lies in `A`. -/
def stopWords (τ : (ℕ → Bool) → ℕ∞) (A : Set (ℕ → Bool)) : Set (List Bool) :=
  {u | ∀ ω ∈ cyl u, τ ω = u.length ∧ ω ∈ A}

theorem isPrefixFree_stopWords (τ : (ℕ → Bool) → ℕ∞) (A : Set (ℕ → Bool)) :
    InformationTheory.IsPrefixFree (stopWords τ A) := by
  intro u hu v hv huv
  obtain ⟨ω, hω⟩ := nonempty_cyl v
  have hωu : ω ∈ cyl u := by
    obtain ⟨w, rfl⟩ := huv
    exact (Reuse.mem_cyl_append.mp hω).1
  have hlen : u.length = v.length := by exact_mod_cast ((hu ω hωu).1.symm.trans (hv ω hω).1)
  exact huv.eq_of_length hlen

/-- The first bits up to the stopping point form a stopping word. -/
theorem takeBits_mem_stopWords {τ : (ℕ → Bool) → ℕ∞} {A : Set (ℕ → Bool)}
    (hτ : IsStoppingRule τ) (hA : IsKnownAt τ A) {ω : ℕ → Bool} {n : ℕ} (hn : τ ω = n)
    (hω : ω ∈ A) : takeBits ω n ∈ stopWords τ A := by
  intro ω' hω'
  rw [takeBits_length]
  have h := mem_cyl_takeBits.mp hω'
  exact ⟨hτ ω ω' n hn h, hA ω ω' n hn h hω⟩

/-- The stopped event with a continuation event `B u` for the stopping word `u` is a disjoint
union of cylinders restricted on the suffix. -/
theorem stop_eq_biUnion_cyl {τ : (ℕ → Bool) → ℕ∞} {A : Set (ℕ → Bool)} (hτ : IsStoppingRule τ)
    (hA : IsKnownAt τ A) (B : List Bool → Set (ℕ → Bool)) :
    {ω | ∃ n : ℕ, τ ω = n ∧ ω ∈ A ∧ shiftBits n ω ∈ B (takeBits ω n)} =
      ⋃ u ∈ stopWords τ A, cyl u ∩ Reuse.shift u.length ⁻¹' B u := by
  ext ω
  simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, exists_prop]
  constructor
  · rintro ⟨n, hn, hω, hB⟩
    refine ⟨takeBits ω n, takeBits_mem_stopWords hτ hA hn hω, Reuse.mem_word ω n, ?_⟩
    rwa [takeBits_length]
  · rintro ⟨u, hu, hωu, hB⟩
    obtain ⟨hn, hω⟩ := hu ω hωu
    refine ⟨u.length, hn, hω, ?_⟩
    rwa [takeBits_eq_iff.mpr hωu]

theorem stop_eq_biUnion_cyl' {τ : (ℕ → Bool) → ℕ∞} {A : Set (ℕ → Bool)} (hτ : IsStoppingRule τ)
    (hA : IsKnownAt τ A) :
    {ω | ∃ n : ℕ, τ ω = n ∧ ω ∈ A} = ⋃ u ∈ stopWords τ A, cyl u := by
  have := stop_eq_biUnion_cyl hτ hA fun _ => univ
  simpa using this

theorem measurableSet_stop {τ : (ℕ → Bool) → ℕ∞} {A : Set (ℕ → Bool)} (hτ : IsStoppingRule τ)
    (hA : IsKnownAt τ A) {B : List Bool → Set (ℕ → Bool)} (hB : ∀ u, MeasurableSet (B u)) :
    MeasurableSet {ω | ∃ n : ℕ, τ ω = n ∧ ω ∈ A ∧ shiftBits n ω ∈ B (takeBits ω n)} := by
  rw [stop_eq_biUnion_cyl hτ hA B]
  exact MeasurableSet.biUnion (to_countable _) fun u _ =>
    (Reuse.measurableSet_cyl u).inter (Reuse.measurable_shift _ (hB u))

theorem measurableSet_stop' {τ : (ℕ → Bool) → ℕ∞} {A : Set (ℕ → Bool)} (hτ : IsStoppingRule τ)
    (hA : IsKnownAt τ A) : MeasurableSet {ω | ∃ n : ℕ, τ ω = n ∧ ω ∈ A} := by
  rw [stop_eq_biUnion_cyl' hτ hA]
  exact MeasurableSet.biUnion (to_countable _) fun u _ => Reuse.measurableSet_cyl u

/-- The probability of stopping inside `A` is `∑_{u} 2⁻¹ ^ |u|` over the stopping words. -/
theorem fairBits_stop {τ : (ℕ → Bool) → ℕ∞} {A : Set (ℕ → Bool)} (hτ : IsStoppingRule τ)
    (hA : IsKnownAt τ A) :
    fairBits {ω | ∃ n : ℕ, τ ω = n ∧ ω ∈ A} = ∑' u : stopWords τ A, 2⁻¹ ^ u.1.length := by
  rw [stop_eq_biUnion_cyl' hτ hA]
  exact Reuse.bits_biUnion_cyl (isPrefixFree_stopWords τ A)

/-- Joint law of the stopping word and the unread suffix: given the stopping word `u`, the suffix
is a fresh fair stream. -/
theorem fairBits_stop_inter_shift_word {τ : (ℕ → Bool) → ℕ∞} {A : Set (ℕ → Bool)}
    (hτ : IsStoppingRule τ) (hA : IsKnownAt τ A) {B : List Bool → Set (ℕ → Bool)}
    (hB : ∀ u, MeasurableSet (B u)) :
    fairBits {ω | ∃ n : ℕ, τ ω = n ∧ ω ∈ A ∧ shiftBits n ω ∈ B (takeBits ω n)} =
      ∑' u : stopWords τ A, 2⁻¹ ^ u.1.length * fairBits (B u) := by
  rw [stop_eq_biUnion_cyl hτ hA B]
  exact Reuse.bits_biUnion_cyl_inter_shift (isPrefixFree_stopWords τ A) fun u _ => hB u

/-- **Freshness after a variable-length stopping prefix.** The suffix after the stopping point is
a fair stream independent of stopping inside the event `A`. -/
theorem fairBits_stop_inter_shift {τ : (ℕ → Bool) → ℕ∞} {A : Set (ℕ → Bool)}
    (hτ : IsStoppingRule τ) (hA : IsKnownAt τ A) {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    fairBits {ω | ∃ n : ℕ, τ ω = n ∧ ω ∈ A ∧ shiftBits n ω ∈ B} =
      fairBits {ω | ∃ n : ℕ, τ ω = n ∧ ω ∈ A} * fairBits B := by
  have h : {ω | ∃ n : ℕ, τ ω = n ∧ ω ∈ A ∧ shiftBits n ω ∈ B} =
      ⋃ u ∈ stopWords τ A, cyl u ∩ Reuse.shift u.length ⁻¹' B :=
    stop_eq_biUnion_cyl hτ hA fun _ => B
  rw [h, stop_eq_biUnion_cyl' hτ hA]
  exact Reuse.bits_biUnion_cyl_inter_shift_const (isPrefixFree_stopWords τ A) hB

/-- Conditioned on stopping inside `A`, the suffix after the stopping point has the law
`fairBits`. -/
theorem cond_stop_shift {τ : (ℕ → Bool) → ℕ∞} {A : Set (ℕ → Bool)} (hτ : IsStoppingRule τ)
    (hA : IsKnownAt τ A) (h0 : fairBits {ω | ∃ n : ℕ, τ ω = n ∧ ω ∈ A} ≠ 0)
    {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    ProbabilityTheory.cond fairBits {ω | ∃ n : ℕ, τ ω = n ∧ ω ∈ A}
      {ω | ∃ n : ℕ, τ ω = n ∧ shiftBits n ω ∈ B} = fairBits B := by
  have hinter : {ω | ∃ n : ℕ, τ ω = n ∧ ω ∈ A} ∩ {ω | ∃ n : ℕ, τ ω = n ∧ shiftBits n ω ∈ B} =
      {ω | ∃ n : ℕ, τ ω = n ∧ ω ∈ A ∧ shiftBits n ω ∈ B} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨n, hn, hω⟩, ⟨k, hk, hB⟩⟩
      have : k = n := by exact_mod_cast hk.symm.trans hn
      subst this
      exact ⟨k, hn, hω, hB⟩
    · rintro ⟨n, hn, hω, hB⟩
      exact ⟨⟨n, hn, hω⟩, ⟨n, hn, hB⟩⟩
  rw [ProbabilityTheory.cond_apply (measurableSet_stop' hτ hA), hinter,
    fairBits_stop_inter_shift hτ hA hB, ← mul_assoc,
    ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]

/-! ## Total stopping times and trials -/

/-- A stopping time that always stops: the number of bits read depends only on those bits. -/
def IsStoppingTime (τ : (ℕ → Bool) → ℕ) : Prop :=
  ∀ ω ω', (∀ i < τ ω, ω i = ω' i) → τ ω' = τ ω

/-- An event known after reading the first `τ ω` bits. -/
def IsKnownAfter (τ : (ℕ → Bool) → ℕ) (A : Set (ℕ → Bool)) : Prop :=
  ∀ ω ω', (∀ i < τ ω, ω i = ω' i) → ω ∈ A → ω' ∈ A

theorem IsStoppingTime.isStoppingRule {τ : (ℕ → Bool) → ℕ} (hτ : IsStoppingTime τ) :
    IsStoppingRule fun ω => (τ ω : ℕ∞) := by
  intro ω ω' n hn h
  have hn' : τ ω = n := ENat.natCast_inj.mp hn
  subst hn'
  show (τ ω' : ℕ∞) = τ ω
  rw [hτ ω ω' h]

theorem IsKnownAfter.isKnownAt {τ : (ℕ → Bool) → ℕ} {A : Set (ℕ → Bool)}
    (hA : IsKnownAfter τ A) : IsKnownAt (fun ω => (τ ω : ℕ∞)) A := by
  intro ω ω' n hn h hω
  have hn' : τ ω = n := ENat.natCast_inj.mp hn
  subst hn'
  exact hA ω ω' h hω

theorem stop_total {τ : (ℕ → Bool) → ℕ} (A B : Set (ℕ → Bool)) :
    {ω | ∃ n : ℕ, (τ ω : ℕ∞) = n ∧ ω ∈ A ∧ shiftBits n ω ∈ B} =
      {ω | ω ∈ A ∧ shiftBits (τ ω) ω ∈ B} := by
  ext ω
  simp only [mem_ofPred_eq, Nat.cast_inj]
  exact ⟨fun ⟨n, hn, h⟩ => hn ▸ h, fun h => ⟨_, rfl, h⟩⟩

theorem stop_total' {τ : (ℕ → Bool) → ℕ} (A : Set (ℕ → Bool)) :
    {ω | ∃ n : ℕ, (τ ω : ℕ∞) = n ∧ ω ∈ A} = A := by
  ext ω
  simp only [mem_ofPred_eq, Nat.cast_inj]
  exact ⟨fun ⟨n, _, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩

theorem measurableSet_of_isKnownAfter {τ : (ℕ → Bool) → ℕ} {A : Set (ℕ → Bool)}
    (hτ : IsStoppingTime τ) (hA : IsKnownAfter τ A) : MeasurableSet A := by
  have h := measurableSet_stop' hτ.isStoppingRule hA.isKnownAt
  beta_reduce at h
  rwa [stop_total'] at h

/-- **Freshness after a total stopping time.** The suffix after the first `τ ω` bits is a fair
stream independent of every event known at that point. -/
theorem fairBits_inter_shiftBits_total {τ : (ℕ → Bool) → ℕ} {A : Set (ℕ → Bool)}
    (hτ : IsStoppingTime τ) (hA : IsKnownAfter τ A) {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    fairBits {ω | ω ∈ A ∧ shiftBits (τ ω) ω ∈ B} = fairBits A * fairBits B := by
  have h := fairBits_stop_inter_shift hτ.isStoppingRule hA.isKnownAt hB
  beta_reduce at h
  rwa [stop_total, stop_total'] at h

theorem isStoppingTime_used {α : Type*} (T : Trial α) : IsStoppingTime T.used :=
  fun ω ω' h => (T.determined ω ω' h).2.1

/-- Events of the result, the number of bits read and the cost of a trial are known once the
trial stops. -/
theorem isKnownAfter_trial {α : Type*} (T : Trial α) (P : Option α → ℕ → ℕ → Prop) :
    IsKnownAfter T.used {ω | P (T.result ω) (T.used ω) (T.cost ω)} := by
  intro ω ω' h hω
  obtain ⟨h₁, h₂, h₃⟩ := T.determined ω ω' h
  simpa only [mem_ofPred_eq, h₁, h₂, h₃] using hω

theorem measurableSet_trial {α : Type*} (T : Trial α) (P : Option α → ℕ → ℕ → Prop) :
    MeasurableSet {ω | P (T.result ω) (T.used ω) (T.cost ω)} :=
  measurableSet_of_isKnownAfter (isStoppingTime_used T) (isKnownAfter_trial T P)

/-- After a trial, the unread part of the stream is a fresh fair stream, independent of the
trial's result, length read and cost. -/
theorem fairBits_trial_shiftBits {α : Type*} (T : Trial α) (P : Option α → ℕ → ℕ → Prop)
    {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    fairBits {ω | P (T.result ω) (T.used ω) (T.cost ω) ∧ shiftBits (T.used ω) ω ∈ B} =
      fairBits {ω | P (T.result ω) (T.used ω) (T.cost ω)} * fairBits B :=
  fairBits_inter_shiftBits_total (isStoppingTime_used T) (isKnownAfter_trial T P) hB

/-- The result of a trial reading exactly `q` bits: an outcome `R` has probability
`#{words decoding into R} * 2⁻¹ ^ q`. -/
theorem fairBits_ofWord_result {α : Type*} (q : ℕ) (decode : List Bool → Option α)
    (cost : List Bool → ℕ) (R : Set (Option α)) [DecidablePred (· ∈ R)] :
    fairBits {ω | (Trial.ofWord q decode cost).result ω ∈ R} =
      ((Finset.univ.filter fun w : Fin q → Bool => decode (List.ofFn w) ∈ R).card : ℝ≥0∞) *
        2⁻¹ ^ q :=
  fairBits_takeBits_mem q fun u => decode u ∈ R

/-! ## Boundary cases -/

/-- The empty word: probability one. -/
example : fairBits {ω | takeBits ω 0 = []} = 1 := by
  simpa using fairBits_takeBits_eq []

example : fairBits {ω | takeBits ω 3 = [true, false, true]} = 8⁻¹ := by
  rw [show (3 : ℕ) = [true, false, true].length from rfl, fairBits_takeBits_eq]
  norm_num [two_inv_pow]

/-- A word of the wrong length has probability zero. -/
example : fairBits {ω | takeBits ω 2 = [true]} = 0 := by
  rw [fairBits_takeBits_eq']
  simp

/-- A predicate of zero bits: one word (`q = 0`), probability `0` or `1`. -/
example (P : List Bool → Prop) [DecidablePred P] :
    fairBits {ω | P (takeBits ω 0)} = if P [] then 1 else 0 := by
  rw [fairBits_takeBits_mem]
  split_ifs with h <;> simp [h]

/-- The rule that stops at once leaves the whole stream as the suffix. -/
example {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    fairBits {ω | ∃ n : ℕ, (0 : ℕ∞) = n ∧ ω ∈ univ ∧ shiftBits n ω ∈ B} = fairBits B := by
  rw [fairBits_stop_inter_shift (τ := fun _ => 0) (fun _ _ n hn _ => hn) (isKnownAt_univ _) hB]
  have : {ω : ℕ → Bool | ∃ n : ℕ, (0 : ℕ∞) = n ∧ ω ∈ univ} = univ := by
    ext ω
    simp only [mem_univ, and_true, mem_ofPred_eq, iff_true]
    exact ⟨0, rfl⟩
  rw [this, measure_univ, one_mul]

/-- The rule that never stops: stopping has probability zero and there are no stopping words. -/
example : stopWords (fun _ => ⊤) univ = ∅ := by
  ext u
  simp only [stopWords, mem_ofPred_eq, mem_univ, and_true, mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨ω, hω⟩ := nonempty_cyl u
  exact ENat.top_ne_natCast _ (h ω hω)

/-- A trial reading `q = 0` bits: its suffix is the whole stream. -/
example {α : Type*} (decode : List Bool → Option α) (cost : List Bool → ℕ) (P : Option α → Prop)
    {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    fairBits {ω | P ((Trial.ofWord 0 decode cost).result ω) ∧
      shiftBits ((Trial.ofWord 0 decode cost).used ω) ω ∈ B} =
      fairBits {ω | P ((Trial.ofWord 0 decode cost).result ω)} * fairBits B :=
  fairBits_trial_shiftBits (Trial.ofWord 0 decode cost) (fun r _ _ => P r) hB

end LinearFiber.Bits
