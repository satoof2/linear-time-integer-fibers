module

public import LinearFiber.FixedMain
public import LinearFiber.TrialRewind

/-!
# Main theorem with `Cost.Runs`-verified in-place tape restoration

Integrates the in-place work-track restoration of `LinearFiber.TrialRewind`
(`TrialRewind.rewindFixedExec`, `TrialRewind.bounded_rewind_fixed_standard_form`) with the cone
branching of `LinearFiber.FixedMain` (`Cone.fiberTrivial A`), while keeping `Main.mainExec`,
`FixedMain.fixedMainExec`, and all existing modules unchanged:

* **Trivial cone** (`Cone.fiberTrivial A = true`): runs `TrialRewind.rewindFixedExec A b`.
  * Deterministic phase: `TrialRewind.cleanPrepProg A` on `Bounded.prepInput A b`, consuming `0`
    random bits in `TrialRewind.cleanPrepTime A b ≤ TrialRewind.cleanPrepConst A * inputLen b` bit
    steps, leaving `TrialRewind.cleanOut A b` when nonempty (and `Bounded.stdOut A b` with register
    `false` when empty).
  * Sampling phase: restarts `TrialRewind.rewindSampler A (TrialRewind.cleanSlots A b)`, with
    right-hand-side-independent slot count `Partition.maxBoxCount A`, code list
    `TrialRewind.rewindSlotCodes A`, and header length
    `Padding.fieldLen (Partition.maxBoxCount A)`.
  * In-place restoration without double-counting: every slot `idx` runs
    `TrialRewind.slotPrepReset A idx` (mask preparation followed by `resetWorkStage A`) and
    `TrialRewind.slotTrialRewind A idx` (a genuine `Cost.Attempt`, restoring `cleanOut A b` and the
    head position `⟨rest (cleanOut A b) [], [], false⟩` bit-for-bit on failure with `0` extra
    random bits). `TrialRewind.rewindReadyWork` replaces the unproved `(8 * WW A + 8) * L` copy
    reserve in `TrialCost.Family.Ready.work` one-for-one with `stageTime (WW A) 1 L`, avoiding
    double counting.
* **Nontrivial cone** (`Cone.fiberTrivial A = false`): reuses `Main.coneExec A b` without
  duplication (`Main.auxProg A` on `Main.mainInput A b`, zero random bits, `.infinite` or
  `.empty`).

## Relationship to `FixedMain.fixedMainExec` and model scope

* `rewindMainExec A b` agrees identically with `FixedMain.fixedMainExec A b` on `decision`,
  `sample`, and `bitsRead` (`rewindMainExec_eq_fixedMainExec_outputs`), while replacing the
  unproved copy/rewind reserve in the cost accounting with `Cost.Runs`-verified in-place work-track
  restoration (`cleanPrepProg`, `resetWorkStage`, `slotPrepReset`, `slotTrialRewind`,
  `multi_reject_runs`).
* **Hybrid model scope**: the deterministic phases (`cleanPrepProg A`, `Main.auxProg A`), single-
  pass work-track restoration (`resetWorkStage A`), per-slot mask preparation with reset
  (`slotPrepReset A idx`), per-slot trial with conditional failure restoration
  (`slotTrialRewind A idx`), and finite multi-rejection sequences (`multi_reject_runs`) are proved
  directly in `Cost.Runs`. The auxiliary unary stack operations (`Cost.Unary.collect`, `scan`,
  `zeros`) and outer restart loop (`Execution.ofTrial`) remain in the hybrid model of
  `TrialCost.Family` and are not compiled into a single pure `Cost.Prog`.
* **Input encoding**: follows the pre-arranged track layout (`Bounded.prepInput A b` on a trivial
  cone; `Main.mainInput A b` on a nontrivial cone).
-/

@[expose] public section

open Matrix Set MeasureTheory
open scoped ENNReal

namespace LinearFiber.RewindMain

open LinearFiber.Cost LinearFiber.Arithmetic LinearFiber.Arithmetic.Transducer
open LinearFiber.TrialCost LinearFiber.TrialCost.Family
open LinearFiber.TrialRewind

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)

/-! ## 1. Main execution with in-place tape restoration -/

/-- **The main execution with `Cost.Runs`-verified in-place work-track restoration.**
The branch depends only on `A`: on a trivial cone it runs `TrialRewind.rewindFixedExec A` (input
`Bounded.prepInput A b`), and on a nontrivial cone it runs `Main.coneExec A` (input
`Main.mainInput A b`). -/
noncomputable def rewindMainExec (b : Fin k → ℤ) : Execution (Fin m → ℕ) :=
  if Cone.fiberTrivial A then rewindFixedExec A b else Main.coneExec A b

theorem rewindMainExec_of_trivial {A : Matrix (Fin k) (Fin m) ℤ}
    (hc : Cone.fiberTrivial A = true) (b : Fin k → ℤ) :
    rewindMainExec A b = rewindFixedExec A b := by
  simp [rewindMainExec, hc]

theorem rewindMainExec_of_nontrivial {A : Matrix (Fin k) (Fin m) ℤ}
    (hc : Cone.fiberTrivial A = false) (b : Fin k → ℤ) :
    rewindMainExec A b = Main.coneExec A b := by
  simp [rewindMainExec, hc]

/-! ## 2. Classification and deterministic phase (`Cost.Runs` and linear time) -/

/-- Correct three-way deterministic classification of every fiber `fiber A b`. -/
theorem rewindMainExec_classify (b : Fin k → ℤ) :
    ClassifiesAs (fiber A b) (rewindMainExec A b).decision := by
  cases hc : Cone.fiberTrivial A
  · rw [rewindMainExec_of_nontrivial hc]
    exact Main.coneExec_classify hc b
  · rw [rewindMainExec_of_trivial hc]
    exact rewindFixedExec_classify A (Cone.isBounded_relax hc)

/-- The deterministic phase of `rewindMainExec A` runs one fixed bit program determined by `A`
alone (`cleanPrepProg A` on a trivial cone; `Main.auxProg A` on a nontrivial cone), consuming zero
random bits and encoding the decision in the register bit. -/
theorem rewindMainExec_runs (b : Fin k → ℤ) (ω : Cost.Stream) :
    (Cone.fiberTrivial A = true →
      Runs (cleanPrepProg A) (Bounded.prepInput A b) ω
        ⟨rest (if Partition.partitionBoxes A b ≠ [] then cleanOut A b else Bounded.stdOut A b) [],
          [], decide ((rewindMainExec A b).decision ≠ .empty)⟩
        0 (rewindMainExec A b).decideCost) ∧
    (Cone.fiberTrivial A = false →
      Runs (Main.auxProg A) (Main.mainInput A b) ω
        ⟨rest ((Main.auxStage A).out (Main.inputTape A b)) [], [],
          decide ((rewindMainExec A b).decision = .infinite)⟩
        0 (rewindMainExec A b).decideCost) := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨_, _, h⟩ := bounded_rewind_fixed_standard_form A
    rw [rewindMainExec_of_trivial hc]
    exact (h b (Cone.isBounded_relax hc)).1 ω
  · rw [rewindMainExec_of_nontrivial hc, Main.decide_coneExec_decision]
    exact Main.auxProg_runs A b ω

/-- The deterministic decision phase of `rewindMainExec A` runs in linear bit time `O_A(L)`. -/
theorem rewindMainExec_decideCost_le :
    ∃ C : ℕ, ∀ b : Fin k → ℤ, (rewindMainExec A b).decideCost ≤ C * inputLen b := by
  cases hc : Cone.fiberTrivial A
  · obtain ⟨C, hC⟩ := Main.auxTime_le A
    exact ⟨C, fun b => by rw [rewindMainExec_of_nontrivial hc]; exact hC b⟩
  · exact ⟨cleanPrepConst A, fun b => by
      rw [rewindMainExec_of_trivial hc, rewindFixedExec_decideCost]
      exact cleanPrepTime_le A b⟩

/-! ## 3. Fixed header, in-place restoration, remaining stream, and non-duplicated costs -/

/-- On a trivial cone, the slot count, rewind-equipped branch code list, and header bit-length
depend only on `A` (never on `b`), and every slot reads the canonical cleaned tape `cleanOut A b`. -/
theorem rewindMainExec_header_and_control (b : Fin k → ℤ) :
    (cleanSlots A b).length = Partition.maxBoxCount A ∧
    (cleanSlots A b).map Ready.code = rewindSlotCodes A ∧
    header (cleanSlots A b) = Padding.fieldLen (Partition.maxBoxCount A) ∧
    ∀ r ∈ cleanSlots A b, r.code.w = Bounded.WW A ∧ HEq r.cs (cleanOut A b) :=
  ⟨by simp [cleanSlots], cleanSlots_map_code A b, cleanSlots_header A b,
    fun _ hr => cleanSlots_cs A hr⟩

/-- Every slot `idx` runs mask preparation followed by in-place work-track restoration in
`Cost.Runs` with `0` random bits, restoring the tape and head position bit-for-bit to
`⟨rest (cleanOut A b) [], [], false⟩`. -/
theorem rewindMainExec_slot_prep_reset (b : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount A))
    (reg : Bool) (ω : Cost.Stream) :
    Runs (slotPrepReset A idx).prog ⟨rest (cleanOut A b) [], [], reg⟩ ω
      ⟨rest (cleanOut A b) [], [], false⟩ 0
      ((Bounded.slotPrep A idx).time (cleanOut A b) +
        stageTime (Bounded.WW A) 1 (Bounded.stdOut A b).length) :=
  slotPrepReset_runs A b idx reg ω

/-- Every slot `idx` runs `slotTrialRewind A idx` in `Cost.Runs` from
`⟨rest (cleanOut A b) [], [], false⟩`, consumes `(r.sample.used ω)` random bits (zero extra bits
for restoration), and on failure (`bit = false`) restores the tape and head position bit-for-bit
to `⟨rest (cleanOut A b) [], [], false⟩` (forming a `Cost.Attempt`). -/
theorem rewindMainExec_slot_trial_rewind (b : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount A))
    (ω : Cost.Stream) :
    let r := cleanSlotReadyFull A b idx
    r.code = rewindSlotCode A idx ∧
    Runs (slotTrialRewind A idx).prog ⟨rest (cleanOut A b) [], [], false⟩ ω
      ⟨rest ((slotTrialRewind A idx).out (cleanOut A b) ω) [], [],
        (slotTrialRewind A idx).bit (cleanOut A b) ω⟩
      (r.sample.used ω) ((slotTrialRewind A idx).time (cleanOut A b) ω) ∧
    ((slotTrialRewind A idx).bit (cleanOut A b) ω = false →
      (⟨rest ((slotTrialRewind A idx).out (cleanOut A b) ω) [], [],
        (slotTrialRewind A idx).bit (cleanOut A b) ω⟩ : Tape) =
        ⟨rest (cleanOut A b) [], [], false⟩) ∧
    (Bounded.slotReady A b idx = none → r.sample.result ω = none ∧ r.sample.used ω = 0) := by
  intro r
  have hcode : r.code = rewindSlotCode A idx := cleanSlotReadyFull_code A b idx
  have hused : (slotTrialRewind A idx).used (cleanOut A b) ω = r.sample.used ω := by
    simp only [r, cleanSlotReadyFull]
    split <;> rfl
  refine ⟨hcode, ?_, fun hfail => (slotTrialAttempt A b idx).restore ω hfail, fun hnone => ?_⟩
  · rw [← hused]
    exact (slotTrialAttempt A b idx).runs ω
  · have hsel := (Bounded.slotReady_none_iff_slotSel_none A b idx).1 hnone
    have hsp := (cleanSlotReadyFull A b idx).sample_spec ω
    have hbox : (cleanSlotReadyFull A b idx).box = emptyBox m := by
      unfold cleanSlotReadyFull
      split
      · rfl
      · rename_i q hTag; rw [hsel] at hTag; cases hTag
    rw [hbox, boxLen_emptyBox, takeBits, List.ofFn_zero, decode_emptyBox] at hsp
    exact ⟨hsp.2, hsp.1⟩

/-- Any finite sequence of consecutive rejected trials across arbitrary slots runs in `Cost.Runs`
from `⟨rest (cleanOut A b) [], [], false⟩` and returns bit-for-bit to
`⟨rest (cleanOut A b) [], [], false⟩`, leaving the shifted stream `shiftBits (seqRewindUsed …) ω`. -/
theorem rewindMainExec_multi_reject_runs (b : Fin k → ℤ)
    (idxs : List (Fin (Partition.maxBoxCount A))) (ω : Cost.Stream)
    (hrej : AllReject A b idxs ω) :
    Runs (seqRewindTrials A idxs) ⟨rest (cleanOut A b) [], [], false⟩ ω
      ⟨rest (cleanOut A b) [], [], false⟩
      (seqRewindUsed A b idxs ω) (seqRewindTime A b idxs ω) :=
  multi_reject_runs A b idxs ω hrej

/-- **Remaining random stream after a trial (including after rejection).**
One trial of `rewindSampler A (cleanSlots A b)` reads exactly
`q = Padding.wordLen ((cleanSlots A b).map Ready.box)` bits (with `0` extra random bits for
restoration), and the remaining stream `shiftBits q ω` is independent of rejection and distributed
as `fairBits`. -/
theorem rewindMainExec_remaining_stream_fair (b : Fin k → ℤ) {S : Set (ℕ → Bool)}
    (hS : MeasurableSet S) :
    let T := rewindSampler A (cleanSlots A b)
    (∀ ω, T.used ω = Padding.wordLen ((cleanSlots A b).map Ready.box)) ∧
    fairBits {ω | T.result ω = none ∧ shiftBits (T.used ω) ω ∈ S} =
      fairBits {ω | T.result ω = none} * fairBits S :=
  ⟨fun ω => (rewindSampler_spec A (cleanSlots A b) ω).1,
    Bits.fairBits_trial_shiftBits (rewindSampler A (cleanSlots A b)) (fun r _ _ => r = none) hS⟩

/-- **Non-duplicated cost accounting.**
1. In setup, `rewindReadyWork A r` removes the unproved copy/rewind reserve
   `(8 * Bounded.WW A + 8) * L` from `Ready.work` and replaces it one-for-one with the
   `Cost.Runs`-verified restoration cost `stageTime (Bounded.WW A) 1 L`.
2. In each slot trial, `slotTrialRewind A idx` charges `0` restoration steps on success and
   `stageTime (Bounded.WW A) 1 L` on failure (plus `1` branch step). -/
theorem rewindMainExec_cost_no_double_count (b : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount A))
    (ω : Cost.Stream) :
    let r := cleanSlotReadyFull A b idx
    rewindReadyWork A r + (8 * Bounded.WW A + 8) * r.cs.length =
      r.work + stageTime (Bounded.WW A) 1 r.cs.length ∧
    (slotTrialRewind A idx).time (cleanOut A b) ω =
      (Bounded.slotTrial A idx).time (cleanOut A b) ω +
        (if (Bounded.slotTrial A idx).bit (cleanOut A b) ω then 0
         else stageTime (Bounded.WW A) 1 (Bounded.stdOut A b).length) + 1 := by
  intro r
  have hw : r.code.w = Bounded.WW A := (cleanSlotReadyFull_cs A b idx).1
  constructor
  · unfold rewindReadyWork Ready.work Ready.prep
    have hmul : 8 * r.code.w + 8 = 8 * Bounded.WW A + 8 := by rw [hw]
    rw [hmul]
    ring
  · have hlen : ((Bounded.slotTrial A idx).out (cleanOut A b) ω).length =
        (Bounded.stdOut A b).length := by
      rw [(slotTrial_preservesData A idx (marked_cleanOut A b) ω).1, length_cleanOut]
    simp only [slotTrialRewind, resetWorkStage_time, hlen]

/-- When the fixed header selects an inactive slot (`slotReady A b idx = none`), `rewindSampler`
rejects (`result ω = none`). -/
theorem rewindMainExec_empty_slot_rejects (b : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount A))
    (hnone : Bounded.slotReady A b idx = none) (ω : Cost.Stream)
    (hpick : Padding.ofBits (takeBits ω (Padding.fieldLen (Partition.maxBoxCount A))) = idx.val) :
    (rewindSampler A (cleanSlots A b)).result ω = none := by
  have hp : pick (cleanSlots A b) ω = some (cleanSlotReadyFull A b idx) := by
    unfold pick
    rw [cleanSlots_header, hpick]
    simp [cleanSlots]
  change body (longest (cleanSlots A b)) (pick (cleanSlots A b) ω)
    (shiftBits (header (cleanSlots A b)) ω) = none
  rw [hp]
  dsimp only [body]
  split_ifs
  · exact ((rewindMainExec_slot_trial_rewind A b idx _).2.2.2 hnone).1
  · rfl

/-- When the fixed header decodes to an out-of-range index (`≥ Partition.maxBoxCount A`),
`rewindSampler` rejects (`result ω = none`). -/
theorem rewindMainExec_out_of_range_rejects (b : Fin k → ℤ) (ω : Cost.Stream)
    (hge : Partition.maxBoxCount A ≤
      Padding.ofBits (takeBits ω (Padding.fieldLen (Partition.maxBoxCount A)))) :
    (rewindSampler A (cleanSlots A b)).result ω = none := by
  have hp : pick (cleanSlots A b) ω = none := by
    unfold pick
    rw [cleanSlots_header]
    exact List.getElem?_eq_none (by simp [cleanSlots, hge])
  change body (longest (cleanSlots A b)) (pick (cleanSlots A b) ω)
    (shiftBits (header (cleanSlots A b)) ω) = none
  rw [hp]
  rfl

/-- On a trivial cone with nonempty fiber, `rewindSampler A (cleanSlots A b)` retains the uniform
positive success-probability lower bound `Uniform.minSuccProb A`. -/
theorem rewindMainExec_succProb_ge {A : Matrix (Fin k) (Fin m) ℤ}
    (hc : Cone.fiberTrivial A = true) {b : Fin k → ℤ} (hne : (fiber A b).Nonempty) :
    ENNReal.ofReal (Uniform.minSuccProb A) ≤ (rewindSampler A (cleanSlots A b)).succProb := by
  have hb := Cone.isBounded_relax hc (b := b)
  have hrep : Box.Represents ((cleanSlots A b).map Ready.box) (fiber A b) := by
    rw [cleanSlots_map_box]; exact Bounded.stdSlots_represents A hb
  have hsb := Bounded.stdSlots_sizeBound A hb hne
  rw [← cleanSlots_map_box] at hsb
  have hdim := Bounded.stdSlots_maxDim_le A b
  rw [← cleanSlots_map_box] at hdim
  have h1 := Uniform.succProb_ge_of_sizeBound_le hrep hne
    (inv_pos.2 (Partition.minDensity_pos A)) hsb hdim
    (by show ((cleanSlots A b).map Ready.box).length ≤ Partition.maxBoxCount A; simp [cleanSlots])
    (fun ω => (rewindSampler_spec A (cleanSlots A b) ω).2)
  have heq : ((2 : ℝ) ^ (Branches.kernelDim A + 1) * (Partition.maxBoxCount A : ℝ) *
      (Partition.minDensity A)⁻¹)⁻¹ = Uniform.minSuccProb A := by
    unfold Uniform.minSuccProb
    rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  rwa [heq] at h1

/-! ## 4. Relationship to `FixedMain.fixedMainExec` -/

open Classical in
private theorem trial_same_output_and_used {α : Type*} {T₁ T₂ : Trial α}
    (hres : ∀ ω, T₁.result ω = T₂.result ω) (hused : ∀ ω, T₁.used ω = T₂.used ω) :
    (∀ ω, T₁.output ω = T₂.output ω) ∧ (∀ ω, T₁.totalUsed ω = T₂.totalUsed ω) := by
  have hstart : ∀ ω j, T₁.start ω j = T₂.start ω j := by
    intro ω j
    induction j with
    | zero => rfl
    | succ j ih => simp only [Trial.start, ih, hused]
  have hatt : ∀ ω j, T₁.attempt ω j = T₂.attempt ω j := by
    intro ω j; simp only [Trial.attempt, hstart]
  have hfail : ∀ ω j, T₁.Fails ω j ↔ T₂.Fails ω j := by
    intro ω j; simp only [Trial.Fails, hatt, hres]
  refine ⟨fun ω => ?_, fun ω => ?_⟩
  · unfold Trial.output
    have hex : (∃ j, ¬T₁.Fails ω j) ↔ (∃ j, ¬T₂.Fails ω j) :=
      exists_congr fun j => not_congr (hfail ω j)
    by_cases h₁ : ∃ j, ¬T₁.Fails ω j
    · have h₂ : ∃ j, ¬T₂.Fails ω j := hex.1 h₁
      rw [dite_eq_left h₁, dite_eq_left h₂]
      have hf : Nat.find h₁ = Nat.find h₂ :=
        Nat.find_congr' (not_congr (hfail ω _))
      rw [hf, hatt, hres]
    · have h₂ : ¬∃ j, ¬T₂.Fails ω j := fun h => h₁ (hex.2 h)
      rw [dite_eq_right h₁, dite_eq_right h₂]
  · unfold Trial.totalUsed
    congr 1; funext j
    have hall : (∀ i < j, T₁.Fails ω i) ↔ (∀ i < j, T₂.Fails ω i) :=
      forall_congr' fun i => imp_congr_right fun _ => hfail ω i
    by_cases h : ∀ i < j, T₁.Fails ω i
    · rw [ite_eq_left h, ite_eq_left (hall.1 h), hatt, hused]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hall.2 h'))]

/-- **Exact output equivalence with `FixedMain.fixedMainExec`.**
For every right-hand side `b` and every bit stream `ω`, `rewindMainExec A b` produces the exact
same classification decision, sample output, and bit count as `FixedMain.fixedMainExec A b`. The
two executions differ only in their cost accounting (`cleanPrepProg` / `resetWorkStage` /
`slotTrialRewind` replacing the unproved copy reserve). -/
theorem rewindMainExec_eq_fixedMainExec_outputs (b : Fin k → ℤ) :
    (rewindMainExec A b).decision = (FixedMain.fixedMainExec A b).decision ∧
    (∀ ω, (rewindMainExec A b).sample ω = (FixedMain.fixedMainExec A b).sample ω) ∧
    (∀ ω, (rewindMainExec A b).bitsRead ω = (FixedMain.fixedMainExec A b).bitsRead ω) := by
  cases hc : Cone.fiberTrivial A
  · rw [rewindMainExec_of_nontrivial hc, FixedMain.fixedMainExec_of_nontrivial hc]
    exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  · rw [rewindMainExec_of_trivial hc, FixedMain.fixedMainExec_of_trivial hc]
    unfold rewindFixedExec Bounded.fixedStandardExec
    split_ifs with h0
    · exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    · have hres : ∀ ω, (rewindSampler A (cleanSlots A b)).result ω =
          (sampler (Bounded.stdSlots A b)).result ω := fun ω => by
        rw [(rewindSampler_spec A (cleanSlots A b) ω).2,
          (sampler_spec (Bounded.stdSlots A b) ω).2, cleanSlots_map_box]
      have hused : ∀ ω, (rewindSampler A (cleanSlots A b)).used ω =
          (sampler (Bounded.stdSlots A b)).used ω := fun ω => by
        rw [(rewindSampler_spec A (cleanSlots A b) ω).1,
          (sampler_spec (Bounded.stdSlots A b) ω).1, cleanSlots_map_box]
      obtain ⟨hs, hb⟩ := trial_same_output_and_used hres hused
      exact ⟨rfl, hs, hb⟩

/-! ## 5. Main theorems for `rewindMainExec A` -/

/-- **Theorem (fixed integer matrix, fixed-header + in-place tape restoration version).**
For every right-hand side `b`, `rewindMainExec A` classifies `fiber A b` as empty, finite nonempty,
or infinite in deterministic `O_A(L)` bit time (`rewindMainExec_runs`); on a finite nonempty fiber
it outputs an exactly uniform member, terminates almost surely, and has expected sampling time
`O_A(L)` (with `Cost.Runs`-verified in-place work-track restoration and no double counting). -/
theorem fiberStatement_rewindMainExec : FiberStatement A (rewindMainExec A) := by
  unfold FiberStatement
  cases hc : Cone.fiberTrivial A
  · exact
      { classify := rewindMainExec_classify A
        decide_linear := rewindMainExec_decideCost_le A
        uniform := fun b hf hne => absurd hf ((Cone.fiber_infinite_iff hne).2 hc)
        halts := fun b hf hne => absurd hf ((Cone.fiber_infinite_iff hne).2 hc)
        sample_linear := ⟨0, fun b hf hne => absurd hf ((Cone.fiber_infinite_iff hne).2 hc)⟩ }
  · obtain ⟨C, hC⟩ := rewindFixedExec_sample_linear A
    exact
      { classify := rewindMainExec_classify A
        decide_linear := rewindMainExec_decideCost_le A
        uniform := fun b _ hne => by
          rw [rewindMainExec_of_trivial hc]
          exact rewindFixedExec_uniform A (Cone.isBounded_relax hc) hne
        halts := fun b _ hne => by
          rw [rewindMainExec_of_trivial hc]
          exact rewindFixedExec_halts A (Cone.isBounded_relax hc) hne
        sample_linear := ⟨C, fun b _ hne => by
          rw [rewindMainExec_of_trivial hc]
          exact hC b (Cone.isBounded_relax hc) hne⟩ }

/-- Expected total time of `rewindMainExec A` (deterministic preparation and in-place restoration
included) is `O_A(L)` for every right-hand side. -/
theorem totalTime_rewindMainExec_linear :
    ∃ C : ℕ, ∀ b : Fin k → ℤ,
      ∫⁻ ω, Bounded.totalTime (rewindMainExec A b) ω ∂fairBits ≤
        ((C * inputLen b : ℕ) : ℝ≥0∞) := by
  cases hc : Cone.fiberTrivial A
  · obtain ⟨C, hC⟩ := Main.auxTime_le A
    refine ⟨C, fun b => ?_⟩
    rw [rewindMainExec_of_nontrivial hc]
    have h : ∀ ω, Bounded.totalTime (Main.coneExec A b) ω = (Main.auxTime A b : ℝ≥0∞) :=
      fun ω => by simp [Bounded.totalTime, Main.coneExec]
    simp_rw [h]
    rw [lintegral_const, measure_univ, mul_one]
    exact_mod_cast hC b
  · obtain ⟨C, hC⟩ := rewindFixedExec_totalTime_linear A
    exact ⟨C, fun b => by
      rw [rewindMainExec_of_trivial hc]
      exact hC b (Cone.isBounded_relax hc)⟩

/-- On an infinite answer the fixed nonzero integer direction generates distinct points from any
point of the fiber. -/
theorem rewindMainExec_infinite_direction {A : Matrix (Fin k) (Fin m) ℤ} {b : Fin k → ℤ}
    (h : (rewindMainExec A b).decision = .infinite) :
    Cone.fiberDirection A ≠ 0 ∧
      ∀ x ∈ fiber A b, ∀ t : ℕ, x + t • Cone.fiberDirection A ∈ fiber A b := by
  have hinf : (fiber A b).Infinite := by
    have := rewindMainExec_classify A b
    rw [h] at this
    exact this
  have hc := (Cone.fiber_infinite_iff hinf.nonempty).1 hinf
  exact ⟨Cone.fiberDirection_ne_zero_iff.2 hc, fun x hx t => Cone.add_smul_mem_fiber hx t⟩

/-- Empty and infinite answers read no random bits and incur zero sampling cost after the
deterministic phase. -/
theorem rewindMainExec_random_of_ne_finite {A : Matrix (Fin k) (Fin m) ℤ} {b : Fin k → ℤ}
    (h : (rewindMainExec A b).decision ≠ .finite) :
    ∀ ω, (rewindMainExec A b).sample ω = none ∧ (rewindMainExec A b).sampleCost ω = 0 ∧
      (rewindMainExec A b).bitsRead ω = 0 := by
  intro ω
  cases hc : Cone.fiberTrivial A
  · rw [rewindMainExec_of_nontrivial hc]
    exact ⟨rfl, rfl, rfl⟩
  · rw [rewindMainExec_of_trivial hc] at h ⊢
    unfold rewindFixedExec at h ⊢
    split_ifs at h ⊢ with h0
    · exact ⟨rfl, rfl, rfl⟩
    · exact absurd rfl h

/-- **Bundled main theorem with `Cost.Runs`-verified in-place tape restoration for the single
execution `rewindMainExec A`.**
Collects in one statement, for the same execution `e := rewindMainExec A b`:
1. deterministic `Cost.Runs` (`cleanPrepProg A` or `Main.auxProg A`, zero random bits) and linear
   decision time `≤ C_dec * inputLen b`;
2. three-way classification `ClassifiesAs (fiber A b) e.decision`;
3. on a trivial cone: fixed code list `rewindSlotCodes A`, fixed header length
   `Padding.fieldLen (Partition.maxBoxCount A)`, per-slot `Cost.Runs` for `slotPrepReset` and
   `slotTrialRewind` on `cleanOut A b` with exact tape/head restoration on failure, zero extra
   random bits for restoration, empty-slot rejection, and non-duplicated setup cost accounting;
4. on a finite nonempty fiber: exact uniformity and almost-sure termination;
5. expected total time (preparation and restoration included, without double counting)
   `≤ C_time * inputLen b`;
6. zero random bits and zero sampling cost whenever `e.decision ≠ .finite`. -/
theorem rewind_main_theorem :
    ∃ C_dec C_time : ℕ, ∀ b : Fin k → ℤ,
      let e := rewindMainExec A b
      (∀ ω,
        (Cone.fiberTrivial A = true →
          Runs (cleanPrepProg A) (Bounded.prepInput A b) ω
            ⟨rest (if Partition.partitionBoxes A b ≠ [] then cleanOut A b else Bounded.stdOut A b)
              [], [], decide (e.decision ≠ .empty)⟩
            0 e.decideCost) ∧
        (Cone.fiberTrivial A = false →
          Runs (Main.auxProg A) (Main.mainInput A b) ω
            ⟨rest ((Main.auxStage A).out (Main.inputTape A b)) [], [],
              decide (e.decision = .infinite)⟩
            0 e.decideCost)) ∧
      e.decideCost ≤ C_dec * inputLen b ∧
      ClassifiesAs (fiber A b) e.decision ∧
      (Cone.fiberTrivial A = true →
        (cleanSlots A b).map Ready.code = rewindSlotCodes A ∧
        header (cleanSlots A b) = Padding.fieldLen (Partition.maxBoxCount A) ∧
        (∀ (idx : Fin (Partition.maxBoxCount A)) (reg : Bool) (ω : Cost.Stream),
          let r := cleanSlotReadyFull A b idx
          r.code = rewindSlotCode A idx ∧
          Runs (slotPrepReset A idx).prog ⟨rest (cleanOut A b) [], [], reg⟩ ω
            ⟨rest (cleanOut A b) [], [], false⟩ 0
            ((Bounded.slotPrep A idx).time (cleanOut A b) +
              stageTime (Bounded.WW A) 1 (Bounded.stdOut A b).length) ∧
          Runs (slotTrialRewind A idx).prog ⟨rest (cleanOut A b) [], [], false⟩ ω
            ⟨rest ((slotTrialRewind A idx).out (cleanOut A b) ω) [], [],
              (slotTrialRewind A idx).bit (cleanOut A b) ω⟩
            (r.sample.used ω) ((slotTrialRewind A idx).time (cleanOut A b) ω) ∧
          ((slotTrialRewind A idx).bit (cleanOut A b) ω = false →
            (⟨rest ((slotTrialRewind A idx).out (cleanOut A b) ω) [], [],
              (slotTrialRewind A idx).bit (cleanOut A b) ω⟩ : Tape) =
              ⟨rest (cleanOut A b) [], [], false⟩) ∧
          (Bounded.slotReady A b idx = none → r.sample.result ω = none ∧ r.sample.used ω = 0) ∧
          rewindReadyWork A r + (8 * Bounded.WW A + 8) * r.cs.length =
            r.work + stageTime (Bounded.WW A) 1 r.cs.length)) ∧
      ((fiber A b).Finite → (fiber A b).Nonempty →
        UniformOutput fairBits e.sample (fiber A b) ∧
          fairBits {ω | e.sample ω = none} = 0) ∧
      ∫⁻ ω, Bounded.totalTime e ω ∂fairBits ≤ ((C_time * inputLen b : ℕ) : ℝ≥0∞) ∧
      (e.decision ≠ .finite → ∀ ω, e.sample ω = none ∧ e.sampleCost ω = 0 ∧ e.bitsRead ω = 0) := by
  obtain ⟨C_dec, hD⟩ := rewindMainExec_decideCost_le A
  obtain ⟨C_time, hT⟩ := totalTime_rewindMainExec_linear A
  have hF := fiberStatement_rewindMainExec A
  refine ⟨C_dec, C_time, fun b => ?_⟩
  intro e
  refine ⟨fun ω => rewindMainExec_runs A b ω, hD b, rewindMainExec_classify A b, fun _ => ?_,
    fun hf hne => ⟨hF.uniform b hf hne, hF.halts b hf hne⟩, hT b,
    fun hne => rewindMainExec_random_of_ne_finite hne⟩
  refine ⟨cleanSlots_map_code A b, cleanSlots_header A b, fun idx reg ω => ?_⟩
  obtain ⟨hc, htr, hrest, hnone⟩ := rewindMainExec_slot_trial_rewind A b idx ω
  exact ⟨hc, rewindMainExec_slot_prep_reset A b idx reg ω, htr, hrest, hnone,
    (rewindMainExec_cost_no_double_count A b idx ω).1⟩

/-! ## 6. Boundary examples: empty, point, empty slot, consecutive rejections, cone cases -/

section Examples

/-- Nontrivial cone, nonempty (`x₁ - x₂ = 0`): delegates to `Main.coneExec` and answers
`.infinite`. -/
example :
    rewindMainExec !![(1 : ℤ), -1] ![0] = Main.coneExec !![(1 : ℤ), -1] ![0] ∧
      (rewindMainExec !![(1 : ℤ), -1] ![0]).decision = .infinite := by
  have hc : Cone.fiberTrivial !![(1 : ℤ), -1] = false := by decide +kernel
  have hinf : (fiber !![(1 : ℤ), -1] ![0]).Infinite :=
    (Cone.fiber_infinite_iff ⟨0, by simp [mem_fiber]⟩).2 hc
  exact ⟨rewindMainExec_of_nontrivial hc _,
    (rewindMainExec_classify !![(1 : ℤ), -1] ![0]).unique hinf⟩

/-- Nontrivial cone, empty (`2 x₁ - 2 x₂ = 1`): answers `.empty` without reading random bits. -/
example :
    (rewindMainExec !![(2 : ℤ), -2] ![1]).decision = .empty ∧
      ∀ ω, (rewindMainExec !![(2 : ℤ), -2] ![1]).bitsRead ω = 0 := by
  have hd : (rewindMainExec !![(2 : ℤ), -2] ![1]).decision = .empty :=
    (rewindMainExec_classify !![(2 : ℤ), -2] ![1]).unique (c' := .empty)
      Main.fiber_two_neg_two_one
  exact ⟨hd, fun ω =>
    (rewindMainExec_random_of_ne_finite (A := !![(2 : ℤ), -2]) (by rw [hd]; decide) ω).2.2⟩

/-- Trivial cone, empty (`x₁ + x₂ = -1`): uses `rewindFixedExec` and answers `.empty` with zero
sampling cost and zero random bits. -/
example :
    rewindMainExec !![(1 : ℤ), 1] ![-1] = rewindFixedExec !![(1 : ℤ), 1] ![-1] ∧
      (rewindMainExec !![(1 : ℤ), 1] ![-1]).decision = .empty ∧
      (∀ ω, (rewindMainExec !![(1 : ℤ), 1] ![-1]).sampleCost ω = 0) ∧
      (∀ ω, (rewindMainExec !![(1 : ℤ), 1] ![-1]).bitsRead ω = 0) := by
  have hc : Cone.fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
  have hemp : fiber !![(1 : ℤ), 1] ![-1] = ∅ := by
    ext x
    simp only [mem_fiber, Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 := congrFun h 0
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h0
    omega
  have hd : (rewindMainExec !![(1 : ℤ), 1] ![-1]).decision = .empty :=
    (rewindMainExec_classify !![(1 : ℤ), 1] ![-1]).unique (c' := .empty) hemp
  exact ⟨rewindMainExec_of_trivial hc _, hd,
    fun ω => (rewindMainExec_random_of_ne_finite (A := !![(1 : ℤ), 1]) (by rw [hd]; decide) ω).2.1,
    fun ω => (rewindMainExec_random_of_ne_finite (A := !![(1 : ℤ), 1]) (by rw [hd]; decide) ω).2.2⟩

/-- Point fiber (`x₁ + x₂ = 0`, `fiber = {![0, 0]}`): classifies as `.finite`, outputs `![0, 0]`
uniformly, and halts almost surely. -/
example :
    let e := rewindMainExec !![(1 : ℤ), 1] ![0]
    fiber !![(1 : ℤ), 1] ![0] = {![0, 0]} ∧
      e.decision = .finite ∧
      UniformOutput fairBits e.sample {![0, 0]} ∧
      fairBits {ω | e.sample ω = none} = 0 := by
  intro e
  have hc : Cone.fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
  have hfib : fiber !![(1 : ℤ), 1] ![0] = {![0, 0]} := by
    ext x
    simp only [mem_fiber, Set.mem_singleton_iff]
    constructor
    · intro hx
      have h0 := congrFun hx 0
      simp [mulVec, dotProduct, Fin.sum_univ_two] at h0
      funext i; fin_cases i <;> simp <;> omega
    · rintro rfl
      funext i; fin_cases i
      simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hf : (fiber !![(1 : ℤ), 1] ![0]).Finite := Cone.fiber_finite hc
  have hne : (fiber !![(1 : ℤ), 1] ![0]).Nonempty := by rw [hfib]; exact Set.singleton_nonempty _
  have hF := fiberStatement_rewindMainExec !![(1 : ℤ), 1]
  have hunif := hF.uniform ![0] hf hne
  rw [hfib] at hunif
  exact ⟨hfib,
    (rewindMainExec_classify !![(1 : ℤ), 1] ![0]).unique (c' := .finite) ⟨hf, hne⟩,
    hunif, hF.halts ![0] hf hne⟩

/-- Trivial cone, finite nonempty (`x₁ + x₂ = 2`): answers `.finite`, outputs uniformly on the
fiber, and halts almost surely. -/
example :
    let e := rewindMainExec !![(1 : ℤ), 1] ![2]
    e.decision = .finite ∧
      UniformOutput fairBits e.sample (fiber !![(1 : ℤ), 1] ![2]) ∧
      fairBits {ω | e.sample ω = none} = 0 := by
  intro e
  have hc : Cone.fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
  have hf : (fiber !![(1 : ℤ), 1] ![2]).Finite := Cone.fiber_finite hc
  have hne : (fiber !![(1 : ℤ), 1] ![2]).Nonempty := ⟨![1, 1], by rw [mem_fiber]; decide⟩
  have hF := fiberStatement_rewindMainExec !![(1 : ℤ), 1]
  exact ⟨(rewindMainExec_classify !![(1 : ℤ), 1] ![2]).unique (c' := .finite) ⟨hf, hne⟩,
    hF.uniform ![2] hf hne, hF.halts ![2] hf hne⟩

/-- Empty slot rejection and `n` consecutive rejections: on any inactive slot `idx`, the fixed-header
sampler rejects (`result ω = none`) and `n` consecutive `slotTrialRewind` runs restore the tape and
head position bit-for-bit to `⟨rest (cleanOut A b) [], [], false⟩` in `Cost.Runs`. -/
theorem example_empty_slot_and_consecutive_rejections (b : Fin k → ℤ)
    (idx : Fin (Partition.maxBoxCount A)) (hnone : Bounded.slotReady A b idx = none)
    (n : ℕ) (ω : Cost.Stream)
    (hpick : Padding.ofBits (takeBits ω (Padding.fieldLen (Partition.maxBoxCount A))) = idx.val) :
    (rewindSampler A (cleanSlots A b)).result ω = none ∧
    Runs (seqRewindTrials A (List.replicate n idx)) ⟨rest (cleanOut A b) [], [], false⟩ ω
      ⟨rest (cleanOut A b) [], [], false⟩ 0
      (seqRewindTime A b (List.replicate n idx) ω) :=
  ⟨rewindMainExec_empty_slot_rejects A b idx hnone ω hpick,
    example_multi_reject_inactive A b idx hnone n ω⟩

/-- No columns (`0 : Matrix (Fin 1) (Fin 0) ℤ`): trivial cone; `b = 0` gives `.finite`, `b = 1`
gives `.empty`. -/
example :
    (rewindMainExec (0 : Matrix (Fin 1) (Fin 0) ℤ) ![0]).decision = .finite ∧
      (rewindMainExec (0 : Matrix (Fin 1) (Fin 0) ℤ) ![1]).decision = .empty := by
  have hc : Cone.fiberTrivial (0 : Matrix (Fin 1) (Fin 0) ℤ) = true := rfl
  refine ⟨(rewindMainExec_classify (0 : Matrix (Fin 1) (Fin 0) ℤ) ![0]).unique (c' := .finite)
    ⟨Cone.fiber_finite hc, ⟨![], by rw [mem_fiber]; decide⟩⟩,
    (rewindMainExec_classify (0 : Matrix (Fin 1) (Fin 0) ℤ) ![1]).unique (c' := .empty) ?_⟩
  ext x
  simp only [mem_fiber, Set.mem_empty_iff_false, iff_false]
  intro h
  have h0 := congrFun h 0
  simp [mulVec] at h0

/-- No rows and one column (`0 : Matrix (Fin 0) (Fin 1) ℤ`): nontrivial cone; answers `.infinite`. -/
example :
    (rewindMainExec (0 : Matrix (Fin 0) (Fin 1) ℤ) ![]).decision = .infinite := by
  have hc : Cone.fiberTrivial (0 : Matrix (Fin 0) (Fin 1) ℤ) = false := by decide +kernel
  exact (rewindMainExec_classify (0 : Matrix (Fin 0) (Fin 1) ℤ) ![]).unique (c' := .infinite)
    ((Cone.fiber_infinite_iff ⟨0, by simp [mem_fiber]⟩).2 hc)

end Examples

end LinearFiber.RewindMain
