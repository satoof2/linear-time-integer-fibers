module

public import LinearFiber.TrialTape

/-!
# Fixed-length header slot selection

For a fixed integer matrix `E`, `Partition.maxBoxCount E` bounds the number of retained boxes
uniformly over all right-hand sides `h`. This file builds a fixed-length header dispatch program
(`fixedHeaderStage E` / `fixedHeaderProg E`) that depends only on `E`—not on `h`, the number of
retained leaves, or the contents of the prepared list:

1. **General fixed-length header dispatch**: for any slot count `s : ℕ`, `headerLen s = fieldLen s`
   bits are drawn by the binary decision tree `TrialCost.Family.dispatch`, without touching either
   stack. Codes below `s` branch directly to the corresponding slot stage; out-of-range codes
   (`≥ s`, including all streams when `s = 0`) reject immediately. When `s ≤ 1`, `headerLen s = 0`
   (zero-bit header).
2. **Matrix-fixed slot dispatch**: `fixedHeaderStage E` instantiates this with
   `s = Partition.maxBoxCount E` and `TrialTape.slotTrial E`. On the tape `Bounded.stdOut E h` left
   by `Bounded.stdProg E`, `fixedHeaderProg_runs` gives the exact `Cost.Runs` derivation,
   `fixedHeaderTrial_empty_slot` and `fixedHeaderTrial_out_of_range` prove rejection of empty slots
   and out-of-range header codes, and `fixedHeaderTrial_valid_slot` matches `r.sample` on valid
   slots with a linear per-trial cost bound depending only on `E`.
3. **Fairness, coverage, and fixed-factor effect**: after reading the header (and after the full
   trial), the unread suffix of the stream is an independent fair bit stream. The valid slot indices
   (`validSlots E h`) cover `Bounded.stdBranches E h` (and `Partition.partitionBoxes E h`) completely
   and without duplicates. The fixed header introduces a constant factor `2⁻¹ ^ fixedHeaderLen E`
   per slot (`> (2 * Partition.maxBoxCount E)⁻¹`), which preserves the uniform success-probability
   lower bound `Uniform.minSuccProb E` once per-box payloads are padded to the common payload length
   (`padded_fixedHeader_mass_and_succProb`).
4. **Unresolved input-dependent padding**: direct dispatch to `slotTrial E idx` does not insert the
   input-dependent zero padding `payloadLen - boxLen r.box` needed to equalize per-point weights
   across boxes of different field lengths; `padded_fixedHeader_mass_and_succProb` states the exact
   interface for connecting fixed-header selection with padded slot trials.
-/

@[expose] public section

namespace LinearFiber.FixedHeader

open MeasureTheory Set
open scoped ENNReal
open LinearFiber.Cost LinearFiber.Arithmetic LinearFiber.Padding LinearFiber.TrialCost
open LinearFiber.TrialTape
open LinearFiber.Bounded (WW stdOut slotReady stdBranches stdCodePool slotTrial outW selConst)

attribute [local instance] Bounded.neZero_add_right Family.Code.nz

/-! ## General fixed-length header -/

/-- Fixed header bit-length for `s` slots: `⌈log₂ s⌉` (and `0` for `s = 0` or `s = 1`). -/
def headerLen (s : ℕ) : ℕ := fieldLen s

@[simp] theorem headerLen_zero : headerLen 0 = 0 := by decide

@[simp] theorem headerLen_one : headerLen 1 = 0 := by decide

theorem le_two_pow_headerLen (s : ℕ) : s ≤ 2 ^ headerLen s :=
  le_two_pow_fieldLen s

theorem two_pow_headerLen_lt {s : ℕ} (hs : 0 < s) : 2 ^ headerLen s < 2 * s :=
  two_pow_fieldLen_lt hs

theorem headerLen_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) : headerLen s₁ ≤ headerLen s₂ :=
  fieldLen_le_iff.2 (h.trans (le_two_pow_headerLen s₂))

/-- Decode the first `headerLen s` bits of `ω` as a slot index in `Fin s`, or `none` if the code is
out of range (`≥ s`). -/
def headerPick (s : ℕ) (ω : Stream) : Option (Fin s) :=
  let i := ofBits (takeBits ω (headerLen s))
  if hi : i < s then some ⟨i, hi⟩ else none

@[simp] theorem headerPick_zero (ω : Stream) : headerPick 0 ω = none := by
  simp [headerPick]

@[simp] theorem headerPick_one (ω : Stream) : headerPick 1 ω = some ⟨0, Nat.zero_lt_one⟩ := by
  simp [headerPick, takeBits]

theorem headerPick_eq_some_iff (s : ℕ) (ω : Stream) (idx : Fin s) :
    headerPick s ω = some idx ↔ ofBits (takeBits ω (headerLen s)) = idx.val := by
  unfold headerPick
  by_cases hi : ofBits (takeBits ω (headerLen s)) < s
  · simp only [hi, ↓reduceDIte, Option.some.injEq, Fin.ext_iff]
  · simp only [hi, ↓reduceDIte, reduceCtorEq, false_iff]
    intro heq
    exact hi (heq ▸ idx.isLt)

theorem headerPick_eq_none_iff (s : ℕ) (ω : Stream) :
    headerPick s ω = none ↔ s ≤ ofBits (takeBits ω (headerLen s)) := by
  unfold headerPick
  by_cases hi : ofBits (takeBits ω (headerLen s)) < s
  · simp [hi, show ¬ s ≤ ofBits (takeBits ω (headerLen s)) by omega]
  · simp [hi, show s ≤ ofBits (takeBits ω (headerLen s)) by omega]

theorem headerPick_congr {s : ℕ} {ω ω' : Stream} (h : ∀ i < headerLen s, ω i = ω' i) :
    headerPick s ω = headerPick s ω' := by
  unfold headerPick
  rw [Trial.takeBits_congr h]

theorem isKnownAfter_headerPick (s : ℕ) (P : Option (Fin s) → Prop) :
    Bits.IsKnownAfter (fun _ => headerLen s) {ω | P (headerPick s ω)} := by
  intro ω ω' h hω
  simpa only [mem_ofPred_eq, ← headerPick_congr h] using hω

theorem measurableSet_headerPick (s : ℕ) (P : Option (Fin s) → Prop) :
    MeasurableSet {ω | P (headerPick s ω)} :=
  Bits.measurableSet_of_isKnownAfter (fun _ _ _ => rfl) (isKnownAfter_headerPick s P)

/-- Each slot `idx : Fin s` is selected by the fixed header with probability `2⁻¹ ^ headerLen s`. -/
theorem fairBits_headerPick_eq_some (s : ℕ) (idx : Fin s) :
    fairBits {ω | headerPick s ω = some idx} = (2⁻¹ : ℝ≥0∞) ^ headerLen s := by
  have hlt : idx.val < 2 ^ headerLen s := lt_of_lt_of_le idx.isLt (le_two_pow_headerLen s)
  have hset : {ω | headerPick s ω = some idx} =
      {ω | takeBits ω (headerLen s) = toBits (headerLen s) idx.val} := by
    ext ω
    simp only [mem_ofPred_eq, headerPick_eq_some_iff]
    constructor
    · intro h
      have htb := toBits_ofBits (takeBits ω (headerLen s))
      rw [Bits.takeBits_length, h] at htb
      exact htb.symm
    · intro h
      rw [h, ofBits_toBits_of_lt hlt]
  rw [hset]
  have h1 := Bits.fairBits_takeBits_eq (toBits (headerLen s) idx.val)
  rwa [length_toBits] at h1

/-- Out-of-range header codes (`≥ s`) occur with probability `(2 ^ headerLen s - s) * 2⁻¹ ^ headerLen s`. -/
theorem fairBits_headerPick_eq_none (s : ℕ) :
    fairBits {ω | headerPick s ω = none} =
      ((2 ^ headerLen s - s : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ headerLen s := by
  have hdisj : Pairwise fun a b : Fin s =>
      Disjoint {ω | headerPick s ω = some a} {ω | headerPick s ω = some b} := by
    intro a b hab
    refine Set.disjoint_left.2 fun ω ha hb => hab ?_
    exact Option.some.inj (ha.symm.trans hb)
  have hcompl : {ω | headerPick s ω = none} = (⋃ idx : Fin s, {ω | headerPick s ω = some idx})ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
    cases h : headerPick s ω <;> simp
  have hmeas : MeasurableSet (⋃ idx : Fin s, {ω | headerPick s ω = some idx}) :=
    MeasurableSet.iUnion fun idx => measurableSet_headerPick s (· = some idx)
  have hunion : fairBits (⋃ idx : Fin s, {ω | headerPick s ω = some idx}) =
      (s : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ headerLen s := by
    rw [measure_iUnion hdisj (fun idx => measurableSet_headerPick s (· = some idx))]
    simp [fairBits_headerPick_eq_some]
  have hpow : (2 ^ headerLen s : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ headerLen s = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  have hle : s ≤ 2 ^ headerLen s := le_two_pow_headerLen s
  rw [hcompl, measure_compl hmeas (measure_ne_top _ _), measure_univ, hunion]
  have hsum : ((2 ^ headerLen s - s : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ headerLen s +
      (s : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ headerLen s = 1 := by
    rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hle, Nat.cast_pow, Nat.cast_ofNat]
    exact hpow
  have hfin : (s : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ headerLen s ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top s)
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by norm_num)))
  rw [← hsum, ENNReal.add_sub_cancel_right hfin]

/-- After reading the fixed header of `headerLen s` bits, the unread suffix is an independent fair
bit stream. -/
theorem fairBits_headerPick_inter_shift (s : ℕ) (P : Option (Fin s) → Prop)
    {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    fairBits {ω | P (headerPick s ω) ∧ shiftBits (headerLen s) ω ∈ B} =
      fairBits {ω | P (headerPick s ω)} * fairBits B :=
  Bits.fairBits_inter_shiftBits_total (fun _ _ _ => rfl) (isKnownAfter_headerPick s P) hB

/-- Selecting slot `idx` and seeing event `B` on the unread suffix have joint probability
`2⁻¹ ^ headerLen s * fairBits B`. -/
theorem fairBits_headerPick_some_inter_shift (s : ℕ) (idx : Fin s)
    {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    fairBits {ω | headerPick s ω = some idx ∧ shiftBits (headerLen s) ω ∈ B} =
      (2⁻¹ : ℝ≥0∞) ^ headerLen s * fairBits B := by
  rw [fairBits_headerPick_inter_shift s (· = some idx) hB, fairBits_headerPick_eq_some]

/-! ## Executable fixed-header dispatch stage -/

section Dispatch

variable {w : ℕ} [NeZero w]

/-- Immediate rejection stage: leaves the tape unchanged, draws `0` bits, sets the register to
`false` in `3` steps. -/
def rejectStage : RStage w :=
  RStage.ofStage (Prepare.constBitStage false)

@[simp] theorem rejectStage_out (cs : List (Cell w)) (ω : Stream) :
    (rejectStage (w := w)).out cs ω = cs := rfl

@[simp] theorem rejectStage_bit (cs : List (Cell w)) (ω : Stream) :
    (rejectStage (w := w)).bit cs ω = false := rfl

@[simp] theorem rejectStage_used (cs : List (Cell w)) (ω : Stream) :
    (rejectStage (w := w)).used cs ω = 0 := rfl

@[simp] theorem rejectStage_time (cs : List (Cell w)) (ω : Stream) :
    (rejectStage (w := w)).time cs ω = 3 := rfl

/-- Fixed-depth header decision tree as an `RStage`: draws `n` bits in `2 * n` steps without
touching either stack, then runs `f (takeBits ω n)` on `shiftBits n ω`. -/
def dispatchStage (n : ℕ) (f : List Bool → RStage w) : RStage w where
  prog := Family.dispatch n (fun l => (f l).prog)
  out cs ω := (f (takeBits ω n)).out cs (shiftBits n ω)
  bit cs ω := (f (takeBits ω n)).bit cs (shiftBits n ω)
  used cs ω := n + (f (takeBits ω n)).used cs (shiftBits n ω)
  time cs ω := 2 * n + (f (takeBits ω n)).time cs (shiftBits n ω)
  marked cs ω h := (f (takeBits ω n)).marked cs (shiftBits n ω) h
  reach cs E ω h :=
    Family.dispatch_runs n (fun l => (f l).prog) ω ((f (takeBits ω n)).reach cs E (shiftBits n ω) h)

/-- Fixed-length header dispatch over `s` slots: reads `headerLen s` bits and branches directly to
`branch idx` when the decoded index is `< s`, or to `rejectStage` when out of range. -/
def fixedDispatch (s : ℕ) (branch : Fin s → RStage w) : RStage w :=
  dispatchStage (headerLen s) fun u =>
    if hi : ofBits u < s then branch ⟨ofBits u, hi⟩ else rejectStage

theorem fixedDispatch_of_some (s : ℕ) (branch : Fin s → RStage w) (cs : List (Cell w))
    {ω : Stream} {idx : Fin s} (hpick : headerPick s ω = some idx) :
    (fixedDispatch s branch).out cs ω = (branch idx).out cs (shiftBits (headerLen s) ω) ∧
    (fixedDispatch s branch).bit cs ω = (branch idx).bit cs (shiftBits (headerLen s) ω) ∧
    (fixedDispatch s branch).used cs ω =
      headerLen s + (branch idx).used cs (shiftBits (headerLen s) ω) ∧
    (fixedDispatch s branch).time cs ω =
      2 * headerLen s + (branch idx).time cs (shiftBits (headerLen s) ω) := by
  have hi : ofBits (takeBits ω (headerLen s)) = idx.val :=
    (headerPick_eq_some_iff s ω idx).1 hpick
  have hlt : ofBits (takeBits ω (headerLen s)) < s := hi ▸ idx.isLt
  have hfin : (⟨ofBits (takeBits ω (headerLen s)), hlt⟩ : Fin s) = idx := Fin.ext hi
  simp only [fixedDispatch, dispatchStage, hlt, ↓reduceDIte, hfin, and_self]

theorem fixedDispatch_of_none (s : ℕ) (branch : Fin s → RStage w) (cs : List (Cell w))
    {ω : Stream} (hpick : headerPick s ω = none) :
    (fixedDispatch s branch).out cs ω = cs ∧
    (fixedDispatch s branch).bit cs ω = false ∧
    (fixedDispatch s branch).used cs ω = headerLen s ∧
    (fixedDispatch s branch).time cs ω = 2 * headerLen s + 3 := by
  have hge : s ≤ ofBits (takeBits ω (headerLen s)) := (headerPick_eq_none_iff s ω).1 hpick
  have hnot : ¬ ofBits (takeBits ω (headerLen s)) < s := by omega
  simp only [fixedDispatch, dispatchStage, hnot, ↓reduceDIte, rejectStage_out, rejectStage_bit,
    rejectStage_used, rejectStage_time, Nat.add_zero, and_self]

/-- The `Trial` obtained from `fixedDispatch s branch` on a marked tape `cs`, reading outputs from
tracks `outT`. -/
def fixedDispatchTrial {m : ℕ} (s : ℕ) (branch : Fin s → RStage w) (outT : Fin m → Fin w)
    {cs : List (Cell w)} (hcs : Marked cs) : Trial (Fin m → ℕ) :=
  stageTrial (fixedDispatch s branch) outT hcs

theorem fixedDispatchTrial_of_some {m : ℕ} (s : ℕ) (branch : Fin s → RStage w)
    (outT : Fin m → Fin w) {cs : List (Cell w)} (hcs : Marked cs) {ω : Stream} {idx : Fin s}
    (hpick : headerPick s ω = some idx) :
    (fixedDispatchTrial s branch outT hcs).result ω =
      (stageTrial (branch idx) outT hcs).result (shiftBits (headerLen s) ω) ∧
    (fixedDispatchTrial s branch outT hcs).used ω =
      headerLen s + (stageTrial (branch idx) outT hcs).used (shiftBits (headerLen s) ω) ∧
    (fixedDispatchTrial s branch outT hcs).cost ω =
      2 * headerLen s + (stageTrial (branch idx) outT hcs).cost (shiftBits (headerLen s) ω) := by
  obtain ⟨h1, h2, h3, h4⟩ := fixedDispatch_of_some s branch cs hpick
  refine ⟨?_, h3, ?_⟩
  · simp only [fixedDispatchTrial, stageTrial, h1, h2]
  · simp only [fixedDispatchTrial, stageTrial, h4]
    omega

theorem fixedDispatchTrial_of_none {m : ℕ} (s : ℕ) (branch : Fin s → RStage w)
    (outT : Fin m → Fin w) {cs : List (Cell w)} (hcs : Marked cs) {ω : Stream}
    (hpick : headerPick s ω = none) :
    (fixedDispatchTrial s branch outT hcs).result ω = none ∧
    (fixedDispatchTrial s branch outT hcs).used ω = headerLen s ∧
    (fixedDispatchTrial s branch outT hcs).cost ω = 2 * headerLen s + 4 := by
  obtain ⟨-, h2, h3, h4⟩ := fixedDispatch_of_none s branch cs hpick
  refine ⟨?_, h3, ?_⟩
  · simp only [fixedDispatchTrial, stageTrial, h2, Bool.false_eq_true, ↓reduceIte]
  · simp only [fixedDispatchTrial, stageTrial, h4]

/-- Exact event probability for `fixedDispatchTrial` on any outcome set `R` not containing `none`:
sum over all `s` slots of `2⁻¹ ^ headerLen s` times the slot's event probability. -/
theorem fairBits_fixedDispatchTrial_mem {m : ℕ} (s : ℕ) (branch : Fin s → RStage w)
    (outT : Fin m → Fin w) {cs : List (Cell w)} (hcs : Marked cs)
    (R : Set (Option (Fin m → ℕ))) (hnone : none ∉ R) :
    fairBits {ω | (fixedDispatchTrial s branch outT hcs).result ω ∈ R} =
      ∑ idx : Fin s, (2⁻¹ : ℝ≥0∞) ^ headerLen s *
        fairBits {v | (stageTrial (branch idx) outT hcs).result v ∈ R} := by
  have hset : {ω | (fixedDispatchTrial s branch outT hcs).result ω ∈ R} =
      ⋃ idx : Fin s, {ω | headerPick s ω = some idx ∧
        shiftBits (headerLen s) ω ∈ {v | (stageTrial (branch idx) outT hcs).result v ∈ R}} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hR
      cases hp : headerPick s ω with
      | none =>
        rw [(fixedDispatchTrial_of_none s branch outT hcs hp).1] at hR
        exact absurd hR hnone
      | some idx =>
        refine ⟨idx, rfl, ?_⟩
        rwa [← (fixedDispatchTrial_of_some s branch outT hcs hp).1]
    · rintro ⟨idx, hp, hR⟩
      rwa [(fixedDispatchTrial_of_some s branch outT hcs hp).1]
  have hdisj : Pairwise fun a b : Fin s =>
      Disjoint
        {ω | headerPick s ω = some a ∧
          shiftBits (headerLen s) ω ∈ {v | (stageTrial (branch a) outT hcs).result v ∈ R}}
        {ω | headerPick s ω = some b ∧
          shiftBits (headerLen s) ω ∈ {v | (stageTrial (branch b) outT hcs).result v ∈ R}} := by
    intro a b hab
    refine Set.disjoint_left.2 fun ω ha hb => hab ?_
    exact Option.some.inj (ha.1.symm.trans hb.1)
  have hmeas : ∀ idx : Fin s,
      MeasurableSet {v | (stageTrial (branch idx) outT hcs).result v ∈ R} :=
    fun idx => Bits.measurableSet_trial (stageTrial (branch idx) outT hcs) (fun r _ _ => r ∈ R)
  have hmeas' : ∀ idx : Fin s, MeasurableSet
      {ω | headerPick s ω = some idx ∧
        shiftBits (headerLen s) ω ∈ {v | (stageTrial (branch idx) outT hcs).result v ∈ R}} := by
    intro idx
    exact (measurableSet_headerPick s (· = some idx)).inter
      (Reuse.measurable_shift (headerLen s) (hmeas idx))
  rw [hset, measure_iUnion hdisj hmeas']
  simp_rw [tsum_fintype, fairBits_headerPick_some_inter_shift s _ (hmeas _)]

end Dispatch

/-! ## Matrix-fixed header program for `slotTrial` -/

section MatrixFixed

variable {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)

/-- Fixed header bit-length determined solely by `E`: `⌈log₂ (Partition.maxBoxCount E)⌉`. -/
noncomputable def fixedHeaderLen : ℕ := headerLen (Partition.maxBoxCount E)

theorem maxBoxCount_le_two_pow_fixedHeaderLen :
    Partition.maxBoxCount E ≤ 2 ^ fixedHeaderLen E :=
  le_two_pow_headerLen (Partition.maxBoxCount E)

theorem two_pow_fixedHeaderLen_lt :
    2 ^ fixedHeaderLen E < 2 * Partition.maxBoxCount E :=
  two_pow_headerLen_lt (Uniform.maxBoxCount_pos E)

theorem fixedHeaderLen_eq_zero_of_kernelDim_zero (h : Branches.kernelDim E = 0) :
    fixedHeaderLen E = 0 := by
  rw [fixedHeaderLen, Partition.maxBoxCount_eq_one_of_kernelDim_zero h, headerLen_one]

/-- Fixed-header slot selection stage depending ONLY on `E`: reads `fixedHeaderLen E` bits and
branches directly to `TrialTape.slotTrial E idx`, or rejects out-of-range codes. -/
noncomputable def fixedHeaderStage : RStage (WW E) :=
  fixedDispatch (Partition.maxBoxCount E) (slotTrial E)

/-- The executable bit program of `fixedHeaderStage E`. Depends ONLY on `E` (not on the right-hand
side `h`, the number of retained leaves, or the contents of any branch list). -/
noncomputable def fixedHeaderProg : Prog :=
  (fixedHeaderStage E).prog

/-- The fixed-header trial run on the prepared tape `Bounded.stdOut E h`. -/
noncomputable def fixedHeaderTrial (h : Fin k → ℤ) : Trial (Fin m → ℕ) :=
  fixedDispatchTrial (Partition.maxBoxCount E) (slotTrial E) (outW E) (Bounded.marked_stdOut E h)

/-- Execution relation in `Cost.Runs` for `fixedHeaderProg E` on `Bounded.stdOut E h`. -/
theorem fixedHeaderProg_runs (h : Fin k → ℤ) (b : Bool) (ω : Stream) :
    Runs (fixedHeaderProg E) ⟨rest (stdOut E h) [], [], b⟩ ω
      ⟨rest ((fixedHeaderStage E).out (stdOut E h) ω) [], [],
        (fixedHeaderStage E).bit (stdOut E h) ω⟩
      ((fixedHeaderTrial E h).used ω)
      ((fixedHeaderStage E).time (stdOut E h) ω) :=
  (fixedHeaderStage E).runs (Bounded.marked_stdOut E h) [] b ω

/-- On any stream selecting slot `idx`, `fixedHeaderTrial E h` agrees with `slotTrialOf E idx`
on the unread suffix `shiftBits (fixedHeaderLen E) ω`. -/
theorem fixedHeaderTrial_of_some (h : Fin k → ℤ) {ω : Stream}
    {idx : Fin (Partition.maxBoxCount E)}
    (hpick : headerPick (Partition.maxBoxCount E) ω = some idx) :
    (fixedHeaderTrial E h).result ω =
      (slotTrialOf E idx (Bounded.marked_stdOut E h)).result (shiftBits (fixedHeaderLen E) ω) ∧
    (fixedHeaderTrial E h).used ω =
      fixedHeaderLen E +
        (slotTrialOf E idx (Bounded.marked_stdOut E h)).used (shiftBits (fixedHeaderLen E) ω) ∧
    (fixedHeaderTrial E h).cost ω =
      2 * fixedHeaderLen E +
        (slotTrialOf E idx (Bounded.marked_stdOut E h)).cost (shiftBits (fixedHeaderLen E) ω) :=
  fixedDispatchTrial_of_some (Partition.maxBoxCount E) (slotTrial E) (outW E)
    (Bounded.marked_stdOut E h) hpick

/-- **Out-of-range header code rejection.** If the header decodes to `≥ Partition.maxBoxCount E`,
`fixedHeaderTrial E h` rejects immediately after reading the header. -/
theorem fixedHeaderTrial_out_of_range (h : Fin k → ℤ) {ω : Stream}
    (hpick : headerPick (Partition.maxBoxCount E) ω = none) :
    (fixedHeaderTrial E h).result ω = none ∧
    (fixedHeaderTrial E h).used ω = fixedHeaderLen E ∧
    (fixedHeaderTrial E h).cost ω = 2 * fixedHeaderLen E + 4 :=
  fixedDispatchTrial_of_none (Partition.maxBoxCount E) (slotTrial E) (outW E)
    (Bounded.marked_stdOut E h) hpick

/-- **Empty slot rejection.** If the header selects an empty slot (`slotReady E h idx = none`),
`fixedHeaderTrial E h` reads no further bits and rejects, costing at most
`2 * fixedHeaderLen E + selConst E * (stdOut E h).length + 1`. -/
theorem fixedHeaderTrial_empty_slot (h : Fin k → ℤ) {ω : Stream}
    {idx : Fin (Partition.maxBoxCount E)}
    (hpick : headerPick (Partition.maxBoxCount E) ω = some idx)
    (hempty : slotReady E h idx = none) :
    (fixedHeaderTrial E h).result ω = none ∧
    (fixedHeaderTrial E h).used ω = fixedHeaderLen E ∧
    (fixedHeaderTrial E h).cost ω ≤
      2 * fixedHeaderLen E + selConst E * (stdOut E h).length + 1 := by
  obtain ⟨hr, hu, hc⟩ := fixedHeaderTrial_of_some E h hpick
  obtain ⟨hr0, hu0, hc0⟩ := slotTrialOf_none E h idx hempty (shiftBits (fixedHeaderLen E) ω)
  exact ⟨hr.trans hr0, by rw [hu, hu0, Nat.add_zero], by omega⟩

/-- **Valid slot execution.** If the header selects a valid slot (`slotReady E h idx = some r`),
`fixedHeaderTrial E h` runs `r.sample` on `shiftBits (fixedHeaderLen E) ω`, costing at most
`2 * fixedHeaderLen E + r.code.K * (stdOut E h).length + 1`. -/
theorem fixedHeaderTrial_valid_slot (h : Fin k → ℤ) {ω : Stream}
    {idx : Fin (Partition.maxBoxCount E)} {r : Family.Ready m}
    (hpick : headerPick (Partition.maxBoxCount E) ω = some idx)
    (hvalid : slotReady E h idx = some r) :
    (fixedHeaderTrial E h).result ω = r.sample.result (shiftBits (fixedHeaderLen E) ω) ∧
    (fixedHeaderTrial E h).used ω =
      fixedHeaderLen E + r.sample.used (shiftBits (fixedHeaderLen E) ω) ∧
    (fixedHeaderTrial E h).cost ω ≤
      2 * fixedHeaderLen E + r.code.K * (stdOut E h).length + 1 := by
  obtain ⟨hr, hu, hc⟩ := fixedHeaderTrial_of_some E h hpick
  obtain ⟨hr1, hu1⟩ := slotTrialOf_spec E h idx hvalid (shiftBits (fixedHeaderLen E) ω)
  have hc1 := slotTrialOf_cost_le E h idx hvalid (shiftBits (fixedHeaderLen E) ω)
  exact ⟨hr.trans hr1, by rw [hu, hu1], by omega⟩

/-! ### Uniform per-trial cost bound depending only on `E` -/

/-- Maximum per-cell cost constant among all slot codes in `Bounded.stdCodePool E`. -/
noncomputable def maxSlotCodeK : ℕ :=
  ((stdCodePool E).map Family.Code.K).foldr max 0

theorem code_K_le_maxSlotCodeK {h : Fin k → ℤ} {idx : Fin (Partition.maxBoxCount E)}
    {r : Family.Ready m} (hr : slotReady E h idx = some r) :
    r.code.K ≤ maxSlotCodeK E := by
  have hmem : r ∈ stdBranches E h := List.mem_filterMap.2 ⟨idx, List.mem_finRange idx, hr⟩
  have hcode : r.code ∈ stdCodePool E := (Bounded.standardFamily E).codes_mem h r hmem
  exact Bounded.le_foldr_max_of_mem (List.mem_map_of_mem hcode)

/-- Per-cell cost constant for `fixedHeaderTrial E h`, depending only on `E`. -/
noncomputable def fixedHeaderCellConst : ℕ :=
  2 * fixedHeaderLen E + selConst E + maxSlotCodeK E + 4

/-- Per-input-length cost constant for `fixedHeaderTrial E h`, depending only on `E`. -/
noncomputable def fixedHeaderCostConst : ℕ :=
  fixedHeaderCellConst E * (1 + Prepare.headroom E + (Bounded.slotMargin E + 1))

theorem fixedHeaderTrial_cost_le_len (h : Fin k → ℤ) (ω : Stream) :
    (fixedHeaderTrial E h).cost ω ≤ fixedHeaderCellConst E * (stdOut E h).length := by
  have hlen : 1 ≤ (stdOut E h).length :=
    Prepare.one_le_length_of_marked (Bounded.marked_stdOut E h)
  cases hp : headerPick (Partition.maxBoxCount E) ω with
  | none =>
    have hc := (fixedHeaderTrial_out_of_range E h hp).2.2
    unfold fixedHeaderCellConst
    nlinarith
  | some idx =>
    cases hs : slotReady E h idx with
    | none =>
      have hc := (fixedHeaderTrial_empty_slot E h hp hs).2.2
      unfold fixedHeaderCellConst
      nlinarith
    | some r =>
      have hc := (fixedHeaderTrial_valid_slot E h hp hs).2.2
      have hK := code_K_le_maxSlotCodeK E hs
      unfold fixedHeaderCellConst
      nlinarith

theorem fixedHeaderTrial_cost_le_inputLen (h : Fin k → ℤ) (ω : Stream) :
    (fixedHeaderTrial E h).cost ω ≤ fixedHeaderCostConst E * inputLen h := by
  have h1 := fixedHeaderTrial_cost_le_len E h ω
  have h2 : (stdOut E h).length ≤
      (1 + Prepare.headroom E + (Bounded.slotMargin E + 1)) * inputLen h := by
    rw [Bounded.length_stdOut]
    have hlin := Bounded.lin_aux (a := 0) (b := 1)
      (c := Prepare.headroom E + (Bounded.slotMargin E + 1)) (one_le_inputLen h)
    simp only [zero_add, one_mul] at hlin
    calc inputLen h + Prepare.headroom E + (Bounded.slotMargin E + 1)
        = inputLen h + (Prepare.headroom E + (Bounded.slotMargin E + 1)) := by ring
      _ ≤ (1 + (Prepare.headroom E + (Bounded.slotMargin E + 1))) * inputLen h := hlin
      _ = (1 + Prepare.headroom E + (Bounded.slotMargin E + 1)) * inputLen h := by ring
  unfold fixedHeaderCostConst
  calc (fixedHeaderTrial E h).cost ω
      ≤ fixedHeaderCellConst E * (stdOut E h).length := h1
    _ ≤ fixedHeaderCellConst E *
          ((1 + Prepare.headroom E + (Bounded.slotMargin E + 1)) * inputLen h) :=
        Nat.mul_le_mul_left _ h2
    _ = fixedHeaderCellConst E * (1 + Prepare.headroom E + (Bounded.slotMargin E + 1)) *
          inputLen h := by ring

/-! ### Complete, duplicate-free coverage of all valid branches -/

/-- The list of slot indices that hold a valid branch for right-hand side `h`, in slot order. -/
noncomputable def validSlots (h : Fin k → ℤ) : List (Fin (Partition.maxBoxCount E)) :=
  (List.finRange (Partition.maxBoxCount E)).filter fun idx => (slotReady E h idx).isSome

theorem validSlots_nodup (h : Fin k → ℤ) : (validSlots E h).Nodup :=
  (List.nodup_finRange _).filter _

theorem mem_validSlots_iff (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    idx ∈ validSlots E h ↔ (slotReady E h idx).isSome = true := by
  simp [validSlots]

private theorem filterMap_eq_map_filter {α β : Type*} (l : List α) (f : α → Option β) :
    (l.filter fun a => (f a).isSome).length = (l.filterMap f).length ∧
      ∀ (i : ℕ) (hi : i < (l.filter fun a => (f a).isSome).length)
        (hi' : i < (l.filterMap f).length),
        f ((l.filter fun a => (f a).isSome)[i]'hi) = some ((l.filterMap f)[i]'hi') := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hfa : f a with
    | none =>
      simpa [hfa] using ih
    | some b =>
      refine ⟨by simp [hfa, ih.1], fun i hi hi' => ?_⟩
      cases i with
      | zero => simp [hfa]
      | succ i =>
        simp only [List.filter_cons, hfa, Option.isSome_some, ↓reduceIte,
          List.getElem_cons_succ, List.filterMap_cons]
        exact ih.2 i (by simpa [hfa] using hi) (by simpa [hfa] using hi')

theorem validSlots_length (h : Fin k → ℤ) :
    (validSlots E h).length = (stdBranches E h).length :=
  (filterMap_eq_map_filter (List.finRange (Partition.maxBoxCount E)) (slotReady E h)).1

/-- Position `i` in `validSlots E h` holds exactly the `i`-th branch of `Bounded.stdBranches E h`. -/
theorem slotReady_validSlots_getElem (h : Fin k → ℤ) (i : ℕ)
    (hi : i < (validSlots E h).length) (hi' : i < (stdBranches E h).length) :
    slotReady E h ((validSlots E h)[i]'hi) = some ((stdBranches E h)[i]'hi') :=
  (filterMap_eq_map_filter (List.finRange (Partition.maxBoxCount E)) (slotReady E h)).2 i hi hi'

/-- Every valid branch `r ∈ Bounded.stdBranches E h` is realized by some slot in `validSlots E h`,
and conversely every slot in `validSlots E h` realizes a branch of `Bounded.stdBranches E h`. -/
theorem validSlots_cover (h : Fin k → ℤ) :
    (∀ r ∈ stdBranches E h, ∃ idx ∈ validSlots E h, slotReady E h idx = some r) ∧
    (∀ idx ∈ validSlots E h, ∃ r ∈ stdBranches E h, slotReady E h idx = some r) := by
  constructor
  · intro r hr
    obtain ⟨idx, -, hidx⟩ := List.mem_filterMap.1 hr
    exact ⟨idx, (mem_validSlots_iff E h idx).2 (by simp [hidx]), hidx⟩
  · intro idx hidx
    have hsome := (mem_validSlots_iff E h idx).1 hidx
    cases hr : slotReady E h idx with
    | none => simp [hr] at hsome
    | some r =>
      exact ⟨r, List.mem_filterMap.2 ⟨idx, List.mem_finRange idx, hr⟩, rfl⟩

/-! ### Remaining fair bits, output mass, and fixed-factor effect on success rate -/

/-- After reading the fixed header of `fixedHeaderLen E` bits, the unread suffix is an independent
fair bit stream. -/
theorem fairBits_fixedHeader_slot_inter_shift (idx : Fin (Partition.maxBoxCount E))
    {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    fairBits {ω | headerPick (Partition.maxBoxCount E) ω = some idx ∧
        shiftBits (fixedHeaderLen E) ω ∈ B} =
      (2⁻¹ : ℝ≥0∞) ^ fixedHeaderLen E * fairBits B :=
  fairBits_headerPick_some_inter_shift (Partition.maxBoxCount E) idx hB

/-- After running `fixedHeaderTrial E h`, the unread suffix is an independent fair bit stream. -/
theorem fairBits_fixedHeaderTrial_shiftBits (h : Fin k → ℤ)
    (P : Option (Fin m → ℕ) → ℕ → ℕ → Prop) {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    fairBits {ω | P ((fixedHeaderTrial E h).result ω) ((fixedHeaderTrial E h).used ω)
        ((fixedHeaderTrial E h).cost ω) ∧
        shiftBits ((fixedHeaderTrial E h).used ω) ω ∈ B} =
      fairBits {ω | P ((fixedHeaderTrial E h).result ω) ((fixedHeaderTrial E h).used ω)
        ((fixedHeaderTrial E h).cost ω)} * fairBits B :=
  Bits.fairBits_trial_shiftBits (fixedHeaderTrial E h) P hB

/-- Exact output mass of `fixedHeaderTrial E h` (direct dispatch without inter-box payload
padding): sum over all slots of `2⁻¹ ^ fixedHeaderLen E` times the slot's output mass. -/
theorem fairBits_fixedHeaderTrial_result_eq_some (h : Fin k → ℤ) (x : Fin m → ℕ) :
    fairBits {ω | (fixedHeaderTrial E h).result ω = some x} =
      ∑ idx : Fin (Partition.maxBoxCount E),
        (2⁻¹ : ℝ≥0∞) ^ fixedHeaderLen E *
          fairBits {v | (slotTrialOf E idx (Bounded.marked_stdOut E h)).result v = some x} :=
  fairBits_fixedDispatchTrial_mem (Partition.maxBoxCount E) (slotTrial E) (outW E)
    (Bounded.marked_stdOut E h) {some x} (by simp)

/-- Equivalent form restricting the sum to valid slots (`slotReady E h idx = some r`), since empty
slots contribute `0`. -/
theorem fairBits_fixedHeaderTrial_result_eq_some_branches (h : Fin k → ℤ) (x : Fin m → ℕ) :
    fairBits {ω | (fixedHeaderTrial E h).result ω = some x} =
      ∑ idx : Fin (Partition.maxBoxCount E),
        match slotReady E h idx with
        | none => 0
        | some r => (2⁻¹ : ℝ≥0∞) ^ fixedHeaderLen E * fairBits {v | r.sample.result v = some x} := by
  rw [fairBits_fixedHeaderTrial_result_eq_some]
  refine Finset.sum_congr rfl fun idx _ => ?_
  cases hs : slotReady E h idx with
  | none =>
    have h0 : {v | (slotTrialOf E idx (Bounded.marked_stdOut E h)).result v = some x} = ∅ := by
      ext v
      simp [(slotTrialOf_none E h idx hs v).1]
    simp [h0]
  | some r =>
    have heq : {v | (slotTrialOf E idx (Bounded.marked_stdOut E h)).result v = some x} =
        {v | r.sample.result v = some x} := by
      ext v
      simp [(slotTrialOf_spec E h idx hs v).1]
    simp [heq]

/-- Fixed-header length dominates the input-dependent position-header length
`Padding.headerLen (Partition.partitionBoxes E h)`. -/
theorem posHeaderLen_le_fixedHeaderLen (h : Fin k → ℤ) :
    Padding.headerLen (Partition.partitionBoxes E h) ≤ fixedHeaderLen E :=
  headerLen_mono (Partition.partitionBoxes_length_le E h)

/-- The fixed-header slot probability factor `2⁻¹ ^ fixedHeaderLen E` equals the position-header
factor multiplied by the fixed-bounded ratio `2⁻¹ ^ (fixedHeaderLen E - headerLen bs)`, and is
strictly greater than `(2 * Partition.maxBoxCount E)⁻¹`. -/
theorem fixedHeader_factor_bounds (h : Fin k → ℤ) :
    (2⁻¹ : ℝ≥0∞) ^ fixedHeaderLen E =
      (2⁻¹ : ℝ≥0∞) ^ (fixedHeaderLen E - Padding.headerLen (Partition.partitionBoxes E h)) *
        (2⁻¹ : ℝ≥0∞) ^ Padding.headerLen (Partition.partitionBoxes E h) ∧
    ((2 * Partition.maxBoxCount E : ℕ) : ℝ≥0∞)⁻¹ < (2⁻¹ : ℝ≥0∞) ^ fixedHeaderLen E := by
  constructor
  · rw [← pow_add, Nat.sub_add_cancel (posHeaderLen_le_fixedHeaderLen E h)]
  · rw [Bits.two_inv_pow]
    have hlt : (2 ^ fixedHeaderLen E : ℝ≥0∞) < ((2 * Partition.maxBoxCount E : ℕ) : ℝ≥0∞) := by
      exact_mod_cast two_pow_fixedHeaderLen_lt E
    exact ENNReal.inv_lt_inv.2 hlt

/-! ### Bridge to uniform sampling and success-rate bound with common payload padding -/

/-- Decomposition of `Padding.decode` into header selection and per-box `Padding.decodeBox`. -/
theorem fairBits_decode_eq_sum_decodeBox {α : Type*} (bs : List (Box α)) (x : α) :
    fairBits {ω | Padding.decode bs (takeBits ω (Padding.wordLen bs)) = some x} =
      (2⁻¹ : ℝ≥0∞) ^ Padding.headerLen bs *
        ∑ i : Fin bs.length,
          fairBits {v | Padding.decodeBox bs[i] (Padding.payloadLen bs)
            (takeBits v (Padding.payloadLen bs)) = some x} := by
  have hset : {ω | Padding.decode bs (takeBits ω (Padding.wordLen bs)) = some x} =
      ⋃ i : Fin bs.length, {ω | headerPick bs.length ω = some i ∧
        shiftBits (headerLen bs.length) ω ∈
          {v | Padding.decodeBox bs[i] (Padding.payloadLen bs)
            (takeBits v (Padding.payloadLen bs)) = some x}} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    have hsp := Family.split_prefix ω (Padding.headerLen bs) (Padding.payloadLen bs)
    have hdec : Padding.decode bs (takeBits ω (Padding.wordLen bs)) =
        match bs[ofBits (takeBits ω (Padding.headerLen bs))]? with
        | none => none
        | some B => Padding.decodeBox B (Padding.payloadLen bs)
            (takeBits (shiftBits (Padding.headerLen bs) ω) (Padding.payloadLen bs)) := by
      simp only [Padding.decode, Padding.wordLen, hsp.1, hsp.2]
      cases bs[ofBits (takeBits ω (Padding.headerLen bs))]? <;> rfl
    rw [hdec]
    change (match bs[ofBits (takeBits ω (headerLen bs.length))]? with
        | none => none
        | some B => Padding.decodeBox B (Padding.payloadLen bs)
            (takeBits (shiftBits (headerLen bs.length) ω) (Padding.payloadLen bs))) = some x ↔ _
    cases hp : headerPick bs.length ω with
    | none =>
      have hge := (headerPick_eq_none_iff bs.length ω).1 hp
      rw [List.getElem?_eq_none hge]
      simp
    | some i =>
      have heq := (headerPick_eq_some_iff bs.length ω i).1 hp
      rw [heq, List.getElem?_eq_getElem i.isLt]
      simp
  have hdisj : Pairwise fun a b : Fin bs.length =>
      Disjoint
        {ω | headerPick bs.length ω = some a ∧
          shiftBits (headerLen bs.length) ω ∈
            {v | Padding.decodeBox bs[a] (Padding.payloadLen bs)
              (takeBits v (Padding.payloadLen bs)) = some x}}
        {ω | headerPick bs.length ω = some b ∧
          shiftBits (headerLen bs.length) ω ∈
            {v | Padding.decodeBox bs[b] (Padding.payloadLen bs)
              (takeBits v (Padding.payloadLen bs)) = some x}} := by
    intro a b hab
    refine Set.disjoint_left.2 fun ω ha hb => hab ?_
    exact Option.some.inj (ha.1.symm.trans hb.1)
  have hmeas : ∀ i : Fin bs.length, MeasurableSet
      {v | Padding.decodeBox bs[i] (Padding.payloadLen bs)
        (takeBits v (Padding.payloadLen bs)) = some x} := fun i =>
    Bits.measurableSet_of_isKnownAfter (τ := fun _ => Padding.payloadLen bs)
      (fun _ _ _ => rfl) fun v v' h hv => by
        simpa only [mem_ofPred_eq, ← Trial.takeBits_congr h] using hv
  have hmeas' : ∀ i : Fin bs.length, MeasurableSet
      {ω | headerPick bs.length ω = some i ∧
        shiftBits (headerLen bs.length) ω ∈
          {v | Padding.decodeBox bs[i] (Padding.payloadLen bs)
            (takeBits v (Padding.payloadLen bs)) = some x}} := fun i =>
    (measurableSet_headerPick bs.length (· = some i)).inter
      (Reuse.measurable_shift (headerLen bs.length) (hmeas i))
  rw [hset, measure_iUnion hdisj hmeas']
  simp_rw [tsum_fintype, fairBits_headerPick_some_inter_shift bs.length _ (hmeas _)]
  rw [← Finset.mul_sum]
  rfl

open Classical in
/-- Sum of per-box padded output masses over a representing list `bs` equals `2⁻¹ ^ payloadLen bs`
on `S` and `0` outside `S`. -/
theorem sum_fairBits_decodeBox_eq {α : Type*} {bs : List (Box α)} {S : Set α}
    (h : Box.Represents bs S) (x : α) :
    ∑ i : Fin bs.length,
        fairBits {v | Padding.decodeBox bs[i] (Padding.payloadLen bs)
          (takeBits v (Padding.payloadLen bs)) = some x} =
      if x ∈ S then (2⁻¹ : ℝ≥0∞) ^ Padding.payloadLen bs else 0 := by
  have h1 := fairBits_decode_eq_sum_decodeBox bs x
  have h2 := Uniform.fairBits_decode_eq_some h x
  have hne0 : (2⁻¹ : ℝ≥0∞) ^ Padding.headerLen bs ≠ 0 :=
    pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  have hnetop : (2⁻¹ : ℝ≥0∞) ^ Padding.headerLen bs ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by norm_num))
  have h3 : (2⁻¹ : ℝ≥0∞) ^ Padding.headerLen bs *
      ∑ i : Fin bs.length,
        fairBits {v | Padding.decodeBox bs[i] (Padding.payloadLen bs)
          (takeBits v (Padding.payloadLen bs)) = some x} =
      (2⁻¹ : ℝ≥0∞) ^ Padding.headerLen bs *
        (if x ∈ S then (2⁻¹ : ℝ≥0∞) ^ Padding.payloadLen bs else 0) := by
    rw [← h1, h2]
    split_ifs <;> simp [Padding.wordLen, pow_add]
  exact (ENNReal.mul_right_inj hne0 hnetop).1 h3

private theorem sum_fin_eq_sum_validSlots (h : Fin k → ℤ)
    (g : Family.Ready m → ℝ≥0∞) :
    (∑ idx : Fin (Partition.maxBoxCount E),
      match slotReady E h idx with
      | none => 0
      | some r => g r) =
    ∑ i : Fin (stdBranches E h).length, g ((stdBranches E h)[i]) := by
  have hlen := validSlots_length E h
  have h1 : (∑ idx : Fin (Partition.maxBoxCount E),
      match slotReady E h idx with
      | none => 0
      | some r => g r) =
    ∑ idx ∈ (validSlots E h).toFinset,
      match slotReady E h idx with
      | none => 0
      | some r => g r := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot => ?_
    rw [List.mem_toFinset, mem_validSlots_iff] at hnot
    cases hs : slotReady E h idx with
    | none => rfl
    | some r => simp [hs] at hnot
  rw [h1, List.sum_toFinset _ (validSlots_nodup E h)]
  rw [← List.sum_ofFn (f := fun i : Fin (stdBranches E h).length => g ((stdBranches E h)[i]))]
  have hmap : ((validSlots E h).map fun idx =>
      match slotReady E h idx with
      | none => 0
      | some r => g r) =
    List.ofFn fun i : Fin (stdBranches E h).length => g ((stdBranches E h)[i]) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_map, List.getElem_ofFn]
    have hiV : i < (validSlots E h).length := by simpa using hi₁
    have hiB : i < (stdBranches E h).length := by simpa using hi₂
    simp [slotReady_validSlots_getElem E h i hiV hiB]
  rw [hmap]

open Classical in
/-- **Interface theorem for connecting fixed-header dispatch with padded slot trials.**
Suppose `T` is any trial on `stdOut E h` that reads the fixed header `headerPick (maxBoxCount E) ω`,
rejects out-of-range codes and empty slots, and on a valid slot `slotReady E h idx = some r` tests
`e - boxLen r.box` zero padding bits (where `e = Padding.payloadLen (Partition.partitionBoxes E h)`)
before running `slotTrialOf E idx` on the remaining fair stream. Then:
1. every point `x ∈ fiber E h` has exact single-trial output mass `2⁻¹ ^ (fixedHeaderLen E + e)`,
   and points outside `fiber E h` have mass `0`;
2. the single-trial success probability is `|fiber E h| * 2⁻¹ ^ (fixedHeaderLen E + e)`;
3. when `fiber E h` is nonempty, `Uniform.minSuccProb E ≤ T.succProb`—the fixed header preserves
   the exact same uniform lower bound `Uniform.minSuccProb E` without any loss of constant. -/
theorem padded_fixedHeader_mass_and_succProb (h : Fin k → ℤ)
    (hb : Bornology.IsBounded (relax E h)) {T : Trial (Fin m → ℕ)}
    (hnone : ∀ ω, headerPick (Partition.maxBoxCount E) ω = none → T.result ω = none)
    (hempty : ∀ ω idx, headerPick (Partition.maxBoxCount E) ω = some idx →
      slotReady E h idx = none → T.result ω = none)
    (hvalid : ∀ ω idx r, headerPick (Partition.maxBoxCount E) ω = some idx →
      slotReady E h idx = some r →
      T.result ω =
        let e := Padding.payloadLen (Partition.partitionBoxes E h)
        let p := e - Padding.boxLen r.box
        if takeBits (shiftBits (fixedHeaderLen E) ω) p = List.replicate p false then
          (slotTrialOf E idx (Bounded.marked_stdOut E h)).result
            (shiftBits (fixedHeaderLen E + p) ω)
        else none) :
    let e := Padding.payloadLen (Partition.partitionBoxes E h)
    (∀ x : Fin m → ℕ, fairBits {ω | T.result ω = some x} =
      if x ∈ fiber E h then (2⁻¹ : ℝ≥0∞) ^ (fixedHeaderLen E + e) else 0) ∧
    T.succProb = ((fiber E h).ncard : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (fixedHeaderLen E + e) ∧
    ((fiber E h).Nonempty → ENNReal.ofReal (Uniform.minSuccProb E) ≤ T.succProb) := by
  set bs := Partition.partitionBoxes E h with hbs
  intro e
  have he_eq : e = Padding.payloadLen bs := rfl
  have hboxes : (stdBranches E h).map Family.Ready.box = bs := Bounded.stdBranches_boxes E h
  have hlenB : (stdBranches E h).length = bs.length := by
    rw [← hboxes, List.length_map]
  have hrep : Box.Represents bs (fiber E h) := Partition.partitionBoxes_represents hb
  -- Step 1: exact per-point output mass
  have hmass : ∀ x : Fin m → ℕ, fairBits {ω | T.result ω = some x} =
      if x ∈ fiber E h then (2⁻¹ : ℝ≥0∞) ^ (fixedHeaderLen E + e) else 0 := by
    intro x
    have hset : {ω | T.result ω = some x} =
        ⋃ idx : Fin (Partition.maxBoxCount E),
          {ω | headerPick (Partition.maxBoxCount E) ω = some idx ∧
            shiftBits (fixedHeaderLen E) ω ∈
              match slotReady E h idx with
              | none => ∅
              | some r => {v | Padding.decodeBox r.box e (takeBits v e) = some x}} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hx
        cases hp : headerPick (Partition.maxBoxCount E) ω with
        | none =>
          rw [hnone ω hp] at hx
          cases hx
        | some idx =>
          cases hs : slotReady E h idx with
          | none =>
            rw [hempty ω idx hp hs] at hx
            cases hx
          | some r =>
            refine ⟨idx, rfl, ?_⟩
            simp only [hs, mem_ofPred_eq]
            have hr_mem : r ∈ stdBranches E h :=
              List.mem_filterMap.2 ⟨idx, List.mem_finRange idx, hs⟩
            have hle : Padding.boxLen r.box ≤ e :=
              Padding.boxLen_le_payloadLen (bs := bs) (hboxes ▸ List.mem_map_of_mem hr_mem)
            have hv := hvalid ω idx r hp hs
            rw [hv] at hx
            dsimp only at hx
            have hsp := Family.split_prefix (shiftBits (fixedHeaderLen E) ω)
              (e - Padding.boxLen r.box) (Padding.boxLen r.box)
            rw [Nat.sub_add_cancel hle] at hsp
            simp only [Padding.decodeBox, hsp.1, hsp.2, shiftBits_add_eq]
            split_ifs at hx with hpad
            have hspec := (slotTrialOf_spec E h idx hs
              (shiftBits (fixedHeaderLen E + (e - Padding.boxLen r.box)) ω)).1
            rw [hspec, (r.sample_spec _).2] at hx
            have hpad' : takeBits (shiftBits (fixedHeaderLen E) ω) (e - Padding.boxLen r.box) =
                List.replicate (e - Padding.boxLen r.box) false := hpad
            simp only [hpad', true_and]
            simpa [he_eq, Padding.decode, Padding.headerLen, Padding.payloadLen,
              Padding.decodeBox, Padding.ofBits] using hx
      · rintro ⟨idx, hp, hmem⟩
        cases hs : slotReady E h idx with
        | none =>
          simp [hs] at hmem
        | some r =>
          simp only [hs, mem_ofPred_eq] at hmem
          have hr_mem : r ∈ stdBranches E h :=
            List.mem_filterMap.2 ⟨idx, List.mem_finRange idx, hs⟩
          have hle : Padding.boxLen r.box ≤ e :=
            Padding.boxLen_le_payloadLen (bs := bs) (hboxes ▸ List.mem_map_of_mem hr_mem)
          have hsp := Family.split_prefix (shiftBits (fixedHeaderLen E) ω)
            (e - Padding.boxLen r.box) (Padding.boxLen r.box)
          rw [Nat.sub_add_cancel hle] at hsp
          simp only [Padding.decodeBox, hsp.1, hsp.2, shiftBits_add_eq] at hmem
          rw [hvalid ω idx r hp hs]
          dsimp only
          by_cases hpad : takeBits (shiftBits (fixedHeaderLen E) ω) (e - Padding.boxLen r.box) =
              List.replicate (e - Padding.boxLen r.box) false
          · rw [ite_eq_left hpad]
            have hspec := (slotTrialOf_spec E h idx hs
              (shiftBits (fixedHeaderLen E + (e - Padding.boxLen r.box)) ω)).1
            rw [hspec, (r.sample_spec _).2]
            simp only [hpad, true_and] at hmem
            simpa [he_eq, Padding.decode, Padding.headerLen, Padding.payloadLen,
              Padding.decodeBox, Padding.ofBits] using hmem
          · simp [hpad] at hmem
    have hdisj : Pairwise fun a b : Fin (Partition.maxBoxCount E) =>
        Disjoint
          {ω | headerPick (Partition.maxBoxCount E) ω = some a ∧
            shiftBits (fixedHeaderLen E) ω ∈
              match slotReady E h a with
              | none => ∅
              | some r => {v | Padding.decodeBox r.box e (takeBits v e) = some x}}
          {ω | headerPick (Partition.maxBoxCount E) ω = some b ∧
            shiftBits (fixedHeaderLen E) ω ∈
              match slotReady E h b with
              | none => ∅
              | some r => {v | Padding.decodeBox r.box e (takeBits v e) = some x}} := by
      intro a b hab
      refine Set.disjoint_left.2 fun ω ha hb => hab ?_
      exact Option.some.inj (ha.1.symm.trans hb.1)
    have hmeasB : ∀ idx : Fin (Partition.maxBoxCount E), MeasurableSet
        (match slotReady E h idx with
        | none => (∅ : Set (ℕ → Bool))
        | some r => {v | Padding.decodeBox r.box e (takeBits v e) = some x}) := by
      intro idx
      cases slotReady E h idx with
      | none => exact MeasurableSet.empty
      | some r =>
        exact Bits.measurableSet_of_isKnownAfter (τ := fun _ => e) (fun _ _ _ => rfl)
          fun v v' h' hv => by simpa only [mem_ofPred_eq, ← Trial.takeBits_congr h'] using hv
    have hmeas' : ∀ idx : Fin (Partition.maxBoxCount E), MeasurableSet
        {ω | headerPick (Partition.maxBoxCount E) ω = some idx ∧
          shiftBits (fixedHeaderLen E) ω ∈
            match slotReady E h idx with
            | none => ∅
            | some r => {v | Padding.decodeBox r.box e (takeBits v e) = some x}} := fun idx =>
      (measurableSet_headerPick (Partition.maxBoxCount E) (· = some idx)).inter
        (Reuse.measurable_shift (fixedHeaderLen E) (hmeasB idx))
    rw [hset, measure_iUnion hdisj hmeas']
    simp_rw [tsum_fintype, fairBits_fixedHeader_slot_inter_shift E _ (hmeasB _)]
    have hsum_eq : (∑ idx : Fin (Partition.maxBoxCount E),
        (2⁻¹ : ℝ≥0∞) ^ fixedHeaderLen E *
          fairBits (match slotReady E h idx with
          | none => ∅
          | some r => {v | Padding.decodeBox r.box e (takeBits v e) = some x})) =
        ∑ idx : Fin (Partition.maxBoxCount E),
          match slotReady E h idx with
          | none => 0
          | some r => (2⁻¹ : ℝ≥0∞) ^ fixedHeaderLen E *
              fairBits {v | Padding.decodeBox r.box e (takeBits v e) = some x} := by
      refine Finset.sum_congr rfl fun idx _ => ?_
      cases slotReady E h idx <;> simp
    rw [hsum_eq, sum_fin_eq_sum_validSlots E h (fun r =>
      (2⁻¹ : ℝ≥0∞) ^ fixedHeaderLen E *
        fairBits {v | Padding.decodeBox r.box e (takeBits v e) = some x})]
    rw [← Finset.mul_sum]
    have hidx : (∑ i : Fin (stdBranches E h).length,
        fairBits {v | Padding.decodeBox ((stdBranches E h)[i]).box e (takeBits v e) = some x}) =
      ∑ i : Fin bs.length,
        fairBits {v | Padding.decodeBox bs[i] e (takeBits v e) = some x} := by
      refine Fintype.sum_equiv (finCongr hlenB) _ _ fun i => ?_
      have hi' : i.val < bs.length := hlenB ▸ i.isLt
      have hbi : ((stdBranches E h)[i.val]'i.isLt).box = bs[i.val]'hi' := by
        have := congrArg (fun l => l[i.val]?) hboxes
        simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt,
          List.getElem?_eq_getElem hi', Option.map_some] at this
        exact Option.some.inj this
      simp [finCongr, hbi]
    rw [hidx, he_eq, sum_fairBits_decodeBox_eq hrep x]
    split_ifs <;> simp [pow_add]
  -- Step 2: success probability
  have hsucc : T.succProb =
      ((fiber E h).ncard : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (fixedHeaderLen E + e) := by
    have hfin : (fiber E h).Finite := hrep.finite
    let F : Finset (Fin m → ℕ) := hfin.toFinset
    have hne : {ω | T.result ω ≠ none} = ⋃ x ∈ F, {ω | T.result ω = some x} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, F, Set.Finite.mem_toFinset, exists_prop]
      constructor
      · intro hne
        cases hr : T.result ω with
        | none => exact absurd hr hne
        | some x =>
          refine ⟨x, ?_, rfl⟩
          by_contra hx
          have h0 : fairBits {ω' | T.result ω' = some x} = 0 := by rw [hmass x, ite_eq_right hx]
          have hcyl : Reuse.cyl (takeBits ω (T.used ω)) ⊆ {ω' | T.result ω' = some x} := by
            intro ω' hω'
            change T.result ω' = some x
            have hdet := (T.determined ω ω' (Bits.mem_cyl_takeBits.1 hω')).1
            rw [hdet, hr]
          have hpos : (0 : ℝ≥0∞) < fairBits (Reuse.cyl (takeBits ω (T.used ω))) := by
            rw [Bits.fairBits_eq_bits, Reuse.bits_cyl]
            exact pos_iff_ne_zero.2 (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))
          exact hpos.ne' (le_antisymm ((measure_mono hcyl).trans h0.le) bot_le)
      · rintro ⟨x, -, hx⟩
        simp [hx]
    have hdisj : Set.PairwiseDisjoint (F : Set (Fin m → ℕ))
        (fun x => {ω | T.result ω = some x}) := by
      intro x _ y _ hxy
      refine Set.disjoint_left.2 fun ω hx hy => hxy ?_
      exact Option.some.inj (hx.symm.trans hy)
    have hmeas : ∀ x ∈ F, MeasurableSet {ω | T.result ω = some x} :=
      fun x _ => Bits.measurableSet_trial T (fun r _ _ => r = some x)
    unfold Trial.succProb
    rw [hne, measure_biUnion_finset hdisj hmeas]
    have hsum : ∑ x ∈ F, fairBits {ω | T.result ω = some x} =
        ∑ _x ∈ F, (2⁻¹ : ℝ≥0∞) ^ (fixedHeaderLen E + e) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hmass x, ite_eq_left ((Set.Finite.mem_toFinset hfin).1 hx)]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfin]
  -- Step 3: uniform positive lower bound `Uniform.minSuccProb E ≤ T.succProb`
  refine ⟨hmass, hsucc, fun hne => ?_⟩
  rw [hsucc]
  have hbs_ne : bs ≠ [] := fun h0 => hne.ne_empty (Box.represents_nil.1 (h0 ▸ hrep))
  have hcard : (0 : ℝ) < (fiber E h).ncard := by
    exact_mod_cast (Set.ncard_pos hrep.finite).2 hne
  have hη : 0 < Partition.minDensity E := Partition.minDensity_pos E
  have hden := Partition.partitionBoxes_densityBound hb
  have hsb := hden.sizeBound hη hrep
  obtain ⟨B, hB, heB⟩ := Padding.exists_payloadLen_eq hbs_ne
  have he_le : 2 ^ e ≤ 2 ^ Box.maxDim bs * Padding.maxSize bs := by
    rw [show e = Padding.payloadLen bs from rfl, ← heB]
    exact (Padding.two_pow_boxLen_le B).trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (Box.dim_le_maxDim hB)) (Padding.size_le_maxSize hB))
  have hdim : Box.maxDim bs ≤ Branches.kernelDim E := Partition.partitionBoxes_maxDim_le E h
  obtain ⟨Bmax, hBmax, hWmax⟩ := Padding.exists_maxSize_eq hbs_ne
  have hW_real : (Padding.maxSize bs : ℝ) ≤ (Partition.minDensity E)⁻¹ * (fiber E h).ncard :=
    hWmax ▸ hsb Bmax hBmax
  have hq_real : (2 : ℝ) ^ (fixedHeaderLen E + e) ≤
      (2 : ℝ) ^ (Branches.kernelDim E + 1) * (Partition.maxBoxCount E : ℝ) *
        (Partition.minDensity E)⁻¹ * (fiber E h).ncard := by
    have h1 : (2 : ℝ) ^ fixedHeaderLen E ≤ 2 * (Partition.maxBoxCount E : ℝ) := by
      exact_mod_cast (two_pow_fixedHeaderLen_lt E).le
    have h2 : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ Branches.kernelDim E * (Padding.maxSize bs : ℝ) := by
      calc (2 : ℝ) ^ e ≤ ((2 ^ Box.maxDim bs * Padding.maxSize bs : ℕ) : ℝ) := by
            exact_mod_cast he_le
        _ = (2 : ℝ) ^ Box.maxDim bs * (Padding.maxSize bs : ℝ) := by push_cast; ring
        _ ≤ (2 : ℝ) ^ Branches.kernelDim E * (Padding.maxSize bs : ℝ) := by
            gcongr; norm_num
    calc (2 : ℝ) ^ (fixedHeaderLen E + e)
        = (2 : ℝ) ^ fixedHeaderLen E * (2 : ℝ) ^ e := by rw [pow_add]
      _ ≤ (2 * (Partition.maxBoxCount E : ℝ)) *
            ((2 : ℝ) ^ Branches.kernelDim E * (Padding.maxSize bs : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ (Branches.kernelDim E + 1) * (Partition.maxBoxCount E : ℝ) *
            (Padding.maxSize bs : ℝ) := by rw [pow_succ]; ring
      _ ≤ (2 : ℝ) ^ (Branches.kernelDim E + 1) * (Partition.maxBoxCount E : ℝ) *
            ((Partition.minDensity E)⁻¹ * (fiber E h).ncard) := by gcongr
      _ = (2 : ℝ) ^ (Branches.kernelDim E + 1) * (Partition.maxBoxCount E : ℝ) *
            (Partition.minDensity E)⁻¹ * (fiber E h).ncard := by ring
  have hpos_den : (0 : ℝ) < (2 : ℝ) ^ (Branches.kernelDim E + 1) * (Partition.maxBoxCount E : ℝ) := by
    have : (0 : ℝ) < Partition.maxBoxCount E := by exact_mod_cast Uniform.maxBoxCount_pos E
    positivity
  have hpos_q : (0 : ℝ) < (2 : ℝ) ^ (fixedHeaderLen E + e) := by positivity
  have hreal : Uniform.minSuccProb E ≤
      ((fiber E h).ncard : ℝ) * ((2 : ℝ) ^ (fixedHeaderLen E + e))⁻¹ := by
    rw [Uniform.minSuccProb, ← div_eq_mul_inv, div_le_div_iff₀ hpos_den hpos_q]
    have hmul := mul_le_mul_of_nonneg_left hq_real hη.le
    have hsimp : Partition.minDensity E *
        ((2 : ℝ) ^ (Branches.kernelDim E + 1) * (Partition.maxBoxCount E : ℝ) *
          (Partition.minDensity E)⁻¹ * (fiber E h).ncard) =
        (fiber E h).ncard *
          ((2 : ℝ) ^ (Branches.kernelDim E + 1) * (Partition.maxBoxCount E : ℝ)) := by
      field_simp [hη.ne']
    linarith
  have hcast : ENNReal.ofReal (((fiber E h).ncard : ℝ) * ((2 : ℝ) ^ (fixedHeaderLen E + e))⁻¹) =
      ((fiber E h).ncard : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (fixedHeaderLen E + e) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos hpos_q, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      Bits.two_inv_pow]
  rw [← hcast]
  exact ENNReal.ofReal_le_ofReal hreal

end MatrixFixed

/-! ## Boundary examples -/

namespace Examples

/-- Slot count `0`: zero-bit header, every stream is out of range and rejected with probability `1`. -/
example : headerLen 0 = 0 ∧
    (∀ ω, headerPick 0 ω = none) ∧
    fairBits {ω | headerPick 0 ω = none} = 1 := by
  refine ⟨headerLen_zero, headerPick_zero, ?_⟩
  rw [fairBits_headerPick_eq_none]
  simp

/-- Slot count `0` executable stage: draws `0` bits, returns `false` in `3` steps. -/
example {w : ℕ} [NeZero w] (branch : Fin 0 → RStage w) (cs : List (Cell w)) (ω : Stream) :
    (fixedDispatch 0 branch).bit cs ω = false ∧
    (fixedDispatch 0 branch).used cs ω = 0 ∧
    (fixedDispatch 0 branch).time cs ω = 3 := by
  obtain ⟨-, h2, h3, h4⟩ := fixedDispatch_of_none 0 branch cs (headerPick_zero ω)
  exact ⟨h2, by simpa using h3, by simpa using h4⟩

/-- Slot count `1`: zero-bit header, always selects slot `0` with probability `1` and `0`
out-of-range mass. -/
example : headerLen 1 = 0 ∧
    (∀ ω, headerPick 1 ω = some ⟨0, Nat.zero_lt_one⟩) ∧
    fairBits {ω | headerPick 1 ω = some ⟨0, Nat.zero_lt_one⟩} = 1 ∧
    fairBits {ω | headerPick 1 ω = none} = 0 := by
  refine ⟨headerLen_one, headerPick_one, ?_, ?_⟩
  · rw [fairBits_headerPick_eq_some]; simp
  · rw [fairBits_headerPick_eq_none]; simp

/-- Slot count `1` executable stage: runs `branch 0` directly with `0` header bits and `0` extra
steps. -/
example {w : ℕ} [NeZero w] (branch : Fin 1 → RStage w) (cs : List (Cell w)) (ω : Stream) :
    (fixedDispatch 1 branch).out cs ω = (branch ⟨0, Nat.zero_lt_one⟩).out cs ω ∧
    (fixedDispatch 1 branch).bit cs ω = (branch ⟨0, Nat.zero_lt_one⟩).bit cs ω ∧
    (fixedDispatch 1 branch).used cs ω = (branch ⟨0, Nat.zero_lt_one⟩).used cs ω ∧
    (fixedDispatch 1 branch).time cs ω = (branch ⟨0, Nat.zero_lt_one⟩).time cs ω := by
  obtain ⟨h1, h2, h3, h4⟩ := fixedDispatch_of_some 1 branch cs (headerPick_one ω)
  exact ⟨by simpa [headerLen_one, shiftBits_zero_eq] using h1,
    by simpa [headerLen_one, shiftBits_zero_eq] using h2,
    by simpa [headerLen_one, shiftBits_zero_eq] using h3,
    by simpa [headerLen_one, shiftBits_zero_eq] using h4⟩

/-- Non-power-of-two slot count `3`: 2-bit header, each of the 3 slots has probability `4⁻¹`, and
the out-of-range code `11` (`3 ≥ 3`) is rejected with probability `4⁻¹`. -/
example : headerLen 3 = 2 ∧
    (∀ idx : Fin 3, fairBits {ω | headerPick 3 ω = some idx} = 4⁻¹) ∧
    fairBits {ω | headerPick 3 ω = none} = 4⁻¹ := by
  have h2 : headerLen 3 = 2 := by decide
  refine ⟨h2, fun idx => ?_, ?_⟩
  · rw [fairBits_headerPick_eq_some, h2]
    norm_num [Bits.two_inv_pow]
  · rw [fairBits_headerPick_eq_none, h2]
    norm_num [Bits.two_inv_pow]

/-- Non-power-of-two slot count `3` on the out-of-range stream `fun _ => true` (`11` = 3): rejected
after reading 2 header bits in `2 * 2 + 3 = 7` steps. -/
example {w : ℕ} [NeZero w] (branch : Fin 3 → RStage w) (cs : List (Cell w)) :
    headerPick 3 (fun _ => true) = none ∧
    (fixedDispatch 3 branch).bit cs (fun _ => true) = false ∧
    (fixedDispatch 3 branch).used cs (fun _ => true) = 2 ∧
    (fixedDispatch 3 branch).time cs (fun _ => true) = 7 := by
  have hp : headerPick 3 (fun _ => true) = none := by
    rw [headerPick_eq_none_iff]
    decide
  obtain ⟨-, h2, h3, h4⟩ := fixedDispatch_of_none 3 branch cs hp
  exact ⟨hp, h2, h3, h4⟩

/-- Power-of-two slot count `4`: 2-bit header, no out-of-range codes (`0` rejection mass). -/
example : headerLen 4 = 2 ∧
    (∀ idx : Fin 4, fairBits {ω | headerPick 4 ω = some idx} = 4⁻¹) ∧
    fairBits {ω | headerPick 4 ω = none} = 0 := by
  have h2 : headerLen 4 = 2 := by decide
  refine ⟨h2, fun idx => ?_, ?_⟩
  · rw [fairBits_headerPick_eq_some, h2]
    norm_num [Bits.two_inv_pow]
  · rw [fairBits_headerPick_eq_none, h2]
    simp

/-- Matrix example with `kernelDim E = 0`: `fixedHeaderLen E = 0` (zero-bit header). -/
example {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ) (hk : Branches.kernelDim E = 0) :
    fixedHeaderLen E = 0 ∧
    (∀ ω, headerPick (Partition.maxBoxCount E) ω =
      some ⟨0, Uniform.maxBoxCount_pos E⟩) := by
  refine ⟨fixedHeaderLen_eq_zero_of_kernelDim_zero E hk, fun ω => ?_⟩
  rw [headerPick_eq_some_iff]
  simp [show headerLen (Partition.maxBoxCount E) = 0 from
    fixedHeaderLen_eq_zero_of_kernelDim_zero E hk, takeBits]

end Examples

end LinearFiber.FixedHeader
