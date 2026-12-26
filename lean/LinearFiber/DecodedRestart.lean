module

public import LinearFiber.UnaryModel

/-!
# Restarting an attempt whose output is decoded from its final tape

An attempt with loops cannot leave an output of unbounded length on its right stack
(`UnaryModel.attempt_right_short_or_fast`), so a sampler writes its output elsewhere on the tape
and a fixed decoder `D : Tape → α` reads it after the run. This module transfers the guarantees of
a reference `Trial` to the single program `restartProg p`, for any `Attempt p s` and any trial `T`
related to it by `Decodes a T D`:

* the result of `T` on every stream is the decoded final tape when the register signals success
  and `none` otherwise, and
* `T` reads exactly as many bits as the attempt.

The decoder sees only the final tape: it receives neither the random stream nor the intended
answer. Nothing is assumed about the joint law of success and running time.

Main results, under `s.right = []`, `(a.final v).right = []` and the bound
`a.time v ≤ A * T.cost v + B` on one attempt:

* `Decodes.attempt_eq`, `Decodes.fails_iff`: the attempts read the same streams, and fail on the
  same streams, as the attempts of `T`. In particular they share the first success.
* `Decodes.runs_of_success`: on every stream on which some attempt succeeds, `restartProg p` halts,
  `D` of its final tape is `T.output`, it reads exactly `T.totalUsed` bits and takes at most
  `A * T.totalCost + (B + 4) * T.trials + 1` steps.
* `Decodes.of_runs`: the same facts for every halting run, since
  `restartProg_not_runs_of_forall_fails` shows that the program never halts when every attempt
  fails. No finite run is required on such streams.
* `Decodes.time_le_absorb`: when `1 ≤ T.cost` the additive term is absorbed,
  `(A + B + 4) * T.totalCost + 1`.
* Laws under fair bits: `Decodes.ae_runs` (almost sure halting when `T.succProb ≠ 0`),
  `Decodes.runs_decode_mem_eq` and `Decodes.fairBits_runs_decode_mem` (the decoded output has the
  law of `T.output`), and `Decodes.lintegral_restartTime_le` (expected time of the program). The
  time `restartTime a` is the exact step count of the halting run and `⊤` when there is none.

Existence of a concrete attempt for a family of boxes is not shown here.
-/

@[expose] public section

namespace LinearFiber.DecodedRestart

open LinearFiber.Cost LinearFiber.UnaryModel
open MeasureTheory Set
open scoped ENNReal

variable {α : Type*} {p : Prog} {s : Tape}

/-! ## 1. Programs that never halt when every attempt fails -/

private theorem loop_not_runs {l : List Bool} {b : Bool} (a : Attempt p ⟨l, [], b⟩) :
    ∀ (c : ℕ) (ω : Stream) (t : Tape) (n : ℕ),
      (∀ j, (a.final (a.trial.attempt ω j)).bit = false) →
      ¬ Runs (.scan (restartBody p)) ⟨l, [true], b⟩ ω t n c := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro ω t n hall hr
    cases hr with
    | done e => simp at e
    | more _ hbody hrest =>
      cases hbody with
      | seq hpop hinner =>
        cases hpop
        cases hinner with
        | seq hp hbr =>
          rw [shiftBits_zero_fun] at hp
          change Runs p ⟨l, [], b⟩ ω _ _ _ at hp
          obtain ⟨rfl, rfl, rfl⟩ := (a.runs ω).unique hp
          have hf0 : (a.final ω).bit = false := by
            have := hall 0
            rwa [Trial.attempt_zero] at this
          have hres : a.final ω = ⟨l, [], b⟩ := a.restore ω hf0
          cases hbr with
          | branch hh =>
            simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hh
            cases hh
            rw [hres, show 0 + (a.used ω + 0) = a.used ω by omega] at hrest
            refine ih _ (by omega) _ _ _ (fun j => ?_) hrest
            rw [← attempt_trial_attempt_succ]
            exact hall (j + 1)

/-- **No halting run when every attempt fails.** The loop exits only after a success. -/
theorem restartProg_not_runs_of_forall_fails (a : Attempt p s) (hsr : s.right = []) (ω : Stream)
    (hall : ∀ j, (a.final (a.trial.attempt ω j)).bit = false) {t : Tape} {n c : ℕ} :
    ¬ Runs (restartProg p) s ω t n c := by
  obtain ⟨l, r, b⟩ := s
  simp only at hsr
  subst hsr
  intro hr
  cases hr with
  | seq hpush hloop =>
    cases hpush
    rw [shiftBits_zero_fun] at hloop
    exact loop_not_runs a _ ω _ _ hall hloop

/-! ## 2. The decoding hypotheses -/

/-- `T` is the attempt `a` read through the fixed decoder `D`: same result on success, failure
exactly when the register is clear, same number of bits read. -/
structure Decodes (a : Attempt p s) (T : Trial α) (D : Tape → α) : Prop where
  result : ∀ v, T.result v = if (a.final v).bit then some (D (a.final v)) else none
  used : ∀ v, T.used v = a.used v

/-- The reference trial obtained from an attempt and a decoder. -/
def decodedTrial (a : Attempt p s) (D : Tape → α) : Trial α where
  result v := if (a.final v).bit then some (D (a.final v)) else none
  used := a.used
  cost := a.trial.cost
  determined w v e := by
    obtain ⟨h, i, j⟩ := ((a.runs w).replay e).unique (a.runs v)
    simp only [h, i, Attempt.trial, j, and_self]

theorem decodes_decodedTrial (a : Attempt p s) (D : Tape → α) :
    Decodes a (decodedTrial a D) D :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Exact time of the program: the steps of its halting run, `⊤` when every attempt fails. -/
noncomputable def restartTime (a : Attempt p s) (ω : Stream) : ℝ≥0∞ :=
  open Classical in
  if h : ∃ j, ¬ a.trial.Fails ω j then ((attemptLoopTime a ω (Nat.find h) + 1 : ℕ) : ℝ≥0∞)
  else ⊤

namespace Decodes

variable {a : Attempt p s} {T : Trial α} {D : Tape → α}

theorem start_eq (h : Decodes a T D) (ω : Stream) (j : ℕ) : T.start ω j = a.trial.start ω j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show T.start ω j + T.used (shiftBits (T.start ω j) ω) =
      a.trial.start ω j + a.used (shiftBits (a.trial.start ω j) ω)
    rw [ih, h.used]

theorem attempt_eq (h : Decodes a T D) (ω : Stream) (j : ℕ) :
    T.attempt ω j = a.trial.attempt ω j := by
  unfold Trial.attempt
  rw [h.start_eq]

theorem fails_iff (h : Decodes a T D) (ω : Stream) (j : ℕ) :
    T.Fails ω j ↔ (a.final (a.trial.attempt ω j)).bit = false := by
  unfold Trial.Fails
  rw [h.attempt_eq, h.result]
  cases (a.final (a.trial.attempt ω j)).bit <;> simp

theorem fails_iff_trial (h : Decodes a T D) (ω : Stream) (j : ℕ) :
    T.Fails ω j ↔ a.trial.Fails ω j := by
  rw [h.fails_iff, attempt_fails_iff]

theorem totalUsed_eq (h : Decodes a T D) (ω : Stream) : T.totalUsed ω = a.trial.totalUsed ω := by
  classical
  unfold Trial.totalUsed
  refine tsum_congr fun j => ?_
  simp only [h.fails_iff_trial, h.attempt_eq, h.used]
  rfl

/-- On a stream whose first success is attempt `k`, a restart sum has `k + 1` terms. -/
theorem restartSum_eq_sum (T : Trial α) {ω : Stream} {k : ℕ} (hfail : ∀ i < k, T.Fails ω i)
    (hsucc : ¬ T.Fails ω k) (c : Stream → ℝ≥0∞) :
    T.restartSum c ω = ∑ j ∈ Finset.range (k + 1), c (T.attempt ω j) := by
  classical
  unfold Trial.restartSum
  rw [tsum_eq_sum (s := Finset.range (k + 1))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    unfold Trial.restartTerm
    rw [ite_eq_left fun i hi => hfail i (by omega)]
  · intro j hj
    have hjk : k < j := by
      by_contra hc
      exact hj (Finset.mem_range.2 (by omega))
    unfold Trial.restartTerm
    rw [ite_eq_right fun hall => hsucc (hall k hjk)]

theorem trials_eq (T : Trial α) {ω : Stream} {k : ℕ} (hfail : ∀ i < k, T.Fails ω i)
    (hsucc : ¬ T.Fails ω k) : (T.trials ω : ℝ≥0∞) = (k + 1 : ℕ) := by
  rw [Trial.trials_eq_restartSum, restartSum_eq_sum T hfail hsucc]
  simp

/-- With `1 ≤ T.cost`, every attempt costs at least one, so `T.trials ≤ T.totalCost`. -/
theorem trials_le_totalCost (T : Trial α) (hpos : ∀ v, 1 ≤ T.cost v) (ω : Stream) :
    (T.trials ω : ℝ≥0∞) ≤ T.totalCost ω := by
  classical
  rw [Trial.trials_eq_restartSum, Trial.totalCost_eq]
  refine tsum_le_tsum fun j => ?_
  unfold Trial.restartTerm
  split_ifs
  · simp only [Pi.one_apply]
    exact_mod_cast hpos _
  · exact le_rfl

section FirstSuccess

variable (h : Decodes a T D) {ω : Stream} {k : ℕ}
  (hfail : ∀ i < k, T.Fails ω i) (hsucc : ¬ T.Fails ω k)
include h hfail hsucc

omit hsucc in
theorem bit_fail : ∀ i < k, (a.final (a.trial.attempt ω i)).bit = false :=
  fun i hi => (h.fails_iff ω i).1 (hfail i hi)

omit hfail in
theorem bit_succ : (a.final (a.trial.attempt ω k)).bit = true := by
  have := mt (h.fails_iff ω k).2 hsucc
  simpa using this

/-- The output of `T` is the decoded tape of the first successful attempt. -/
theorem output_eq : T.output ω = some (D (a.final (a.trial.attempt ω k))) := by
  classical
  have hex : ∃ j, ¬ T.Fails ω j := ⟨k, hsucc⟩
  have hk : Nat.find hex = k :=
    (Nat.find_eq_iff hex).2 ⟨hsucc, fun n hn => not_not.2 (hfail n hn)⟩
  unfold Trial.output
  rw [dite_eq_left hex, hk, h.attempt_eq, h.result, bit_succ h hsucc]
  rfl

theorem used_eq : ((attemptUsedThrough a ω k : ℕ) : ℝ≥0∞) = T.totalUsed ω := by
  rw [h.totalUsed_eq]
  exact (attempt_cost_and_used_match a ω k (bit_fail h hfail) (bit_succ h hsucc)).1

omit hfail hsucc in
theorem time_le_nat {A B : ℕ} (hcost : ∀ v, a.time v ≤ A * T.cost v + B) :
    attemptLoopTime a ω k ≤
      A * ∑ j ∈ Finset.range (k + 1), T.cost (T.attempt ω j) + (B + 4) * (k + 1) := by
  rw [attemptLoopTime_eq_sum, Finset.mul_sum,
    show (B + 4) * (k + 1) = ∑ _j ∈ Finset.range (k + 1), (B + 4) by simp [mul_comm],
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [h.attempt_eq]
  have := hcost (a.trial.attempt ω j)
  omega

/-- Time of the restart loop when one attempt takes at most `A * T.cost + B` steps. The
additive term is charged once per attempt. -/
theorem time_le {A B : ℕ} (hcost : ∀ v, a.time v ≤ A * T.cost v + B) :
    ((attemptLoopTime a ω k + 1 : ℕ) : ℝ≥0∞) ≤
      A * T.totalCost ω + (B + 4) * (T.trials ω : ℝ≥0∞) + 1 := by
  rw [Trial.totalCost_eq, restartSum_eq_sum T hfail hsucc, trials_eq T hfail hsucc]
  have hN := time_le_nat h (ω := ω) (k := k) hcost
  calc ((attemptLoopTime a ω k + 1 : ℕ) : ℝ≥0∞)
      ≤ ((A * ∑ j ∈ Finset.range (k + 1), T.cost (T.attempt ω j) + (B + 4) * (k + 1) + 1 : ℕ)
          : ℝ≥0∞) := by exact_mod_cast Nat.add_le_add_right hN 1
    _ = _ := by push_cast; ring

theorem time_le_absorb {A B : ℕ} (hcost : ∀ v, a.time v ≤ A * T.cost v + B)
    (hpos : ∀ v, 1 ≤ T.cost v) :
    ((attemptLoopTime a ω k + 1 : ℕ) : ℝ≥0∞) ≤ (A + B + 4) * T.totalCost ω + 1 := by
  refine (time_le h hfail hsucc hcost).trans ?_
  have htr := trials_le_totalCost T hpos ω
  calc (A : ℝ≥0∞) * T.totalCost ω + (B + 4) * (T.trials ω : ℝ≥0∞) + 1
      ≤ A * T.totalCost ω + (B + 4) * T.totalCost ω + 1 := by gcongr
    _ = (A + B + 4) * T.totalCost ω + 1 := by ring

end FirstSuccess

/-! ## 3. Every stream with a success, and every halting run -/

/-- **Decoded restart on one stream.** Whenever some attempt succeeds, `restartProg p` halts,
the decoded final tape is `T.output`, the bits read are `T.totalUsed`, and the steps are
`restartTime a ω`. -/
theorem runs_of_success (h : Decodes a T D) (hsr : s.right = []) (hfr : ∀ v, (a.final v).right = [])
    (ω : Stream) (hex : ∃ j, ¬ T.Fails ω j) :
    ∃ t n c, Runs (restartProg p) s ω t n c ∧ T.output ω = some (D t) ∧
      (n : ℝ≥0∞) = T.totalUsed ω ∧ restartTime a ω = c := by
  classical
  set k := Nat.find hex
  have hsucc : ¬ T.Fails ω k := Nat.find_spec hex
  have hfail : ∀ i < k, T.Fails ω i := fun i hi => not_not.1 (Nat.find_min hex hi)
  refine ⟨_, _, _, restartProg_runs_of_attempt a hsr hfr k ω (bit_fail h hfail)
    (bit_succ h hsucc), output_eq h hfail hsucc, used_eq h hfail hsucc, ?_⟩
  have hex' : ∃ j, ¬ a.trial.Fails ω j := ⟨k, by rwa [← h.fails_iff_trial]⟩
  have hk : Nat.find hex' = k := by
    refine (Nat.find_eq_iff hex').2 ⟨by rwa [← h.fails_iff_trial], fun n hn => ?_⟩
    rw [← h.fails_iff_trial, not_not]
    exact hfail n hn
  unfold restartTime
  rw [dite_eq_left hex', hk]

/-- The time bound holds on every stream, with `⊤ ≤ ⊤` when every attempt fails. -/
theorem restartTime_le (h : Decodes a T D) {A B : ℕ} (hcost : ∀ v, a.time v ≤ A * T.cost v + B)
    (ω : Stream) :
    restartTime a ω ≤ A * T.totalCost ω + (B + 4) * (T.trials ω : ℝ≥0∞) + 1 := by
  classical
  by_cases hex : ∃ j, ¬ T.Fails ω j
  · set k := Nat.find hex
    have hsucc : ¬ T.Fails ω k := Nat.find_spec hex
    have hfail : ∀ i < k, T.Fails ω i := fun i hi => not_not.1 (Nat.find_min hex hi)
    have hex' : ∃ j, ¬ a.trial.Fails ω j := ⟨k, by rwa [← h.fails_iff_trial]⟩
    have hk : Nat.find hex' = k := by
      refine (Nat.find_eq_iff hex').2 ⟨by rwa [← h.fails_iff_trial], fun n hn => ?_⟩
      rw [← h.fails_iff_trial, not_not]
      exact hfail n hn
    unfold restartTime
    rw [dite_eq_left hex', hk]
    exact time_le h hfail hsucc hcost
  · push Not at hex
    have htop : T.trials ω = ⊤ := (Trial.trials_eq_top_iff T ω).2 hex
    rw [htop]
    have : ((B : ℝ≥0∞) + 4) * ((⊤ : ℕ∞) : ℝ≥0∞) = ⊤ := by
      rw [ENat.toENNReal_top]
      exact ENNReal.mul_top (by positivity)
    rw [this, add_top, top_add]
    exact le_top

/-- With `1 ≤ T.cost` the per-attempt constant is absorbed into the total cost. -/
theorem restartTime_le_absorb (h : Decodes a T D) {A B : ℕ}
    (hcost : ∀ v, a.time v ≤ A * T.cost v + B) (hpos : ∀ v, 1 ≤ T.cost v) (ω : Stream) :
    restartTime a ω ≤ (A + B + 4) * T.totalCost ω + 1 := by
  refine (h.restartTime_le hcost ω).trans ?_
  have htr := trials_le_totalCost T hpos ω
  calc (A : ℝ≥0∞) * T.totalCost ω + (B + 4) * (T.trials ω : ℝ≥0∞) + 1
      ≤ A * T.totalCost ω + (B + 4) * T.totalCost ω + 1 := by gcongr
    _ = (A + B + 4) * T.totalCost ω + 1 := by ring

/-- **Every halting run** of `restartProg p` has the decoded output, bits and time of
`runs_of_success`; there is none when every attempt fails. -/
theorem of_runs (h : Decodes a T D) (hsr : s.right = []) (hfr : ∀ v, (a.final v).right = [])
    {ω : Stream} {t : Tape} {n c : ℕ} (hr : Runs (restartProg p) s ω t n c) :
    T.output ω = some (D t) ∧ (n : ℝ≥0∞) = T.totalUsed ω ∧ restartTime a ω = c := by
  by_cases hex : ∃ j, ¬ T.Fails ω j
  · obtain ⟨t', n', c', hr', ho, hn, ht⟩ := h.runs_of_success hsr hfr ω hex
    obtain ⟨rfl, rfl, rfl⟩ := hr'.unique hr
    exact ⟨ho, hn, ht⟩
  · push Not at hex
    exact absurd hr (restartProg_not_runs_of_forall_fails a hsr ω
      fun j => (h.fails_iff ω j).1 (hex j))

/-- Time of every halting run under the bound `A * T.cost + B` on one attempt. -/
theorem of_runs_time (h : Decodes a T D) (hsr : s.right = []) (hfr : ∀ v, (a.final v).right = [])
    {A B : ℕ} (hcost : ∀ v, a.time v ≤ A * T.cost v + B) {ω : Stream} {t : Tape} {n c : ℕ}
    (hr : Runs (restartProg p) s ω t n c) :
    (c : ℝ≥0∞) ≤ A * T.totalCost ω + (B + 4) * (T.trials ω : ℝ≥0∞) + 1 := by
  rw [← (h.of_runs hsr hfr hr).2.2]
  exact h.restartTime_le hcost ω

theorem output_eq_none_iff_not_runs (h : Decodes a T D) (hsr : s.right = [])
    (hfr : ∀ v, (a.final v).right = []) (ω : Stream) :
    T.output ω = none ↔ ¬ ∃ t n c, Runs (restartProg p) s ω t n c := by
  rw [Trial.output_eq_none_iff]
  constructor
  · rintro hall ⟨t, n, c, hr⟩
    exact restartProg_not_runs_of_forall_fails a hsr ω (fun j => (h.fails_iff ω j).1 (hall j)) hr
  · intro hno
    by_contra hex
    push Not at hex
    obtain ⟨t, n, c, hr, -⟩ := h.runs_of_success hsr hfr ω hex
    exact hno ⟨t, n, c, hr⟩

/-! ## 4. Laws under fair bits -/

/-- **Almost sure halting** with the decoded output, bits and time. -/
theorem ae_runs (h : Decodes a T D) (hsr : s.right = []) (hfr : ∀ v, (a.final v).right = [])
    {A B : ℕ} (hcost : ∀ v, a.time v ≤ A * T.cost v + B) (hp : T.succProb ≠ 0) :
    ∀ᵐ ω ∂fairBits, ∃ t n c, Runs (restartProg p) s ω t n c ∧ T.output ω = some (D t) ∧
      (n : ℝ≥0∞) = T.totalUsed ω ∧
      (c : ℝ≥0∞) ≤ A * T.totalCost ω + (B + 4) * (T.trials ω : ℝ≥0∞) + 1 := by
  filter_upwards [T.ae_output_ne_none hp] with ω hω
  have hex : ∃ j, ¬ T.Fails ω j := by
    by_contra hno
    push Not at hno
    exact hω ((Trial.output_eq_none_iff T ω).2 hno)
  obtain ⟨t, n, c, hr, ho, hn, hc⟩ := h.runs_of_success hsr hfr ω hex
  exact ⟨t, n, c, hr, ho, hn, hc ▸ h.restartTime_le hcost ω⟩

/-- The decoded outputs of halting runs are exactly the outputs of `T`. -/
theorem runs_decode_mem_eq (h : Decodes a T D) (hsr : s.right = [])
    (hfr : ∀ v, (a.final v).right = []) (E : Set α) :
    {ω | ∃ t n c, Runs (restartProg p) s ω t n c ∧ D t ∈ E} =
      {ω | ∃ x ∈ E, T.output ω = some x} := by
  ext ω
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨t, n, c, hr, hE⟩
    exact ⟨D t, hE, (h.of_runs hsr hfr hr).1⟩
  · rintro ⟨x, hE, hx⟩
    have hex : ∃ j, ¬ T.Fails ω j := by
      by_contra hno
      push Not at hno
      rw [(Trial.output_eq_none_iff T ω).2 hno] at hx
      cases hx
    obtain ⟨t, n, c, hr, ho, -⟩ := h.runs_of_success hsr hfr ω hex
    rw [ho, Option.some.injEq] at hx
    exact ⟨t, n, c, hr, hx ▸ hE⟩

/-- **Output law** of the decoded program: `Pr(D t ∈ E) = Pr(T.result ∈ E) / p`. -/
theorem fairBits_runs_decode_mem (h : Decodes a T D) (hsr : s.right = [])
    (hfr : ∀ v, (a.final v).right = []) (E : Set α) :
    fairBits {ω | ∃ t n c, Runs (restartProg p) s ω t n c ∧ D t ∈ E} =
      fairBits {ω | ∃ x ∈ E, T.result ω = some x} / T.succProb := by
  rw [h.runs_decode_mem_eq hsr hfr, T.fairBits_output_mem]

/-- **Expected time** of the decoded program:
`E[time] ≤ A * E[T.cost] / p + (B + 4) / p + 1`. -/
theorem lintegral_restartTime_le (h : Decodes a T D) {A B : ℕ}
    (hcost : ∀ v, a.time v ≤ A * T.cost v + B) :
    ∫⁻ ω, restartTime a ω ∂fairBits ≤
      A * ((∫⁻ ω, (T.cost ω : ℝ≥0∞) ∂fairBits) / T.succProb) + (B + 4) * T.succProb⁻¹ + 1 := by
  have hC : Measurable T.totalCost :=
    T.measurable_restartSum (T.determined_cost.comp _).measurable
  have hJ : Measurable fun ω => (T.trials ω : ℝ≥0∞) := by
    simp_rw [Trial.trials_eq_restartSum]
    exact T.measurable_restartSum measurable_one
  refine (lintegral_mono (h.restartTime_le hcost)).trans (le_of_eq ?_)
  rw [lintegral_add_right _ measurable_const, lintegral_add_left (hC.const_mul _),
    lintegral_const_mul _ hC, lintegral_const_mul _ hJ, T.lintegral_totalCost, T.lintegral_trials]
  simp

end Decodes

/-! ## 5. Examples: first success, two rejections, every attempt failing

The attempt draws one bit; on a one it writes a mark on the left stack and signals success, on a
zero it leaves the tape unchanged. The reference trial is defined separately from the attempt,
by reading one bit, and the decoder counts the marks on the left stack. -/

section Examples

/-- Draw a bit; on a one, push a mark and move it to the left stack. -/
def markProg : Prog := .seq .draw (.branch (.seq (.step (.push true)) (.step .right)) .skip)

def markAttempt : Attempt markProg ⟨[], [], false⟩ where
  final v := ⟨if v 0 then [true] else [], [], v 0⟩
  used _ := 1
  time v := if v 0 then 4 else 2
  runs v := by
    cases hv : v 0
    · show Runs markProg ⟨[], [], false⟩ v ⟨[], [], false⟩ 1 2
      have hd : Runs .draw ⟨[], [], false⟩ v ⟨[], [], false⟩ 1 1 :=
        runs_cast (Runs.draw (s := ⟨[], [], false⟩) (ω := v)) (by rw [hv]) rfl rfl
      have hb : Runs (.branch (.seq (.step (.push true)) (.step .right)) .skip) ⟨[], [], false⟩
          (shiftBits 1 v) ⟨[], [], false⟩ 0 1 :=
        runs_branch' (show Runs .skip _ _ _ 0 0 from Runs.skip) rfl
      exact runs_seq' hd hb rfl rfl
    · show Runs markProg ⟨[], [], false⟩ v ⟨[true], [], true⟩ 1 4
      have hd : Runs .draw ⟨[], [], false⟩ v ⟨[], [], true⟩ 1 1 :=
        runs_cast (Runs.draw (s := ⟨[], [], false⟩) (ω := v)) (by rw [hv]) rfl rfl
      have hw : Runs (.seq (.step (.push true)) (.step .right)) ⟨[], [], true⟩ (shiftBits 1 v)
          ⟨[true], [], true⟩ 0 2 :=
        runs_seq' (runs_step' rfl) (runs_step' rfl) rfl rfl
      have hb : Runs (.branch (.seq (.step (.push true)) (.step .right)) .skip) ⟨[], [], true⟩
          (shiftBits 1 v) ⟨[true], [], true⟩ 0 3 :=
        runs_branch' hw rfl
      exact runs_seq' hd hb rfl rfl
  restore v hb := by
    simp only at hb
    simp [hb]

/-- The decoder reads the number of marks on the left stack. -/
def markDecode (t : Tape) : ℕ := t.left.length

/-- The reference trial: read one bit, output `1` on a one. -/
def markTrial : Trial ℕ :=
  Trial.ofWord 1 (fun w => if w.headD false then some 1 else none) (fun _ => 5)

theorem markDecodes : Decodes markAttempt markTrial markDecode where
  result v := by
    have : takeBits v 1 = [v 0] := by simp [takeBits]
    cases hv : v 0 <;> simp [markTrial, Trial.ofWord, this, hv, markAttempt, markDecode]
  used _ := rfl

theorem markAttempt_cost (v : Stream) : markAttempt.time v ≤ 1 * markTrial.cost v + 0 := by
  show (if v 0 then 4 else 2) ≤ 1 * 5 + 0
  split_ifs <;> omega

theorem markAttempt_start (ω : Stream) (n : ℕ) : markAttempt.trial.start ω n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show markAttempt.trial.start ω n + 1 = n + 1
    rw [ih]

theorem markAttempt_attempt (ω : Stream) (i : ℕ) : markAttempt.trial.attempt ω i 0 = ω i := by
  show shiftBits (markAttempt.trial.start ω i) ω 0 = ω i
  simp [shiftBits, markAttempt_start]

theorem markAttempt_bit (ω : Stream) (i : ℕ) :
    (markAttempt.final (markAttempt.trial.attempt ω i)).bit = ω i :=
  markAttempt_attempt ω i

theorem markAttempt_time (ω : Stream) (i : ℕ) :
    markAttempt.time (markAttempt.trial.attempt ω i) = if ω i then 4 else 2 := by
  show (if markAttempt.trial.attempt ω i 0 then 4 else 2) = _
  rw [markAttempt_attempt]

/-- Success on the first attempt: one bit, `4 + 4 + 1` steps, output `1`. -/
theorem example_first_success :
    Runs (restartProg markProg) ⟨[], [], false⟩ (fun _ => true) ⟨[true], [], true⟩ 1 9 ∧
      markTrial.output (fun _ => true) = some 1 ∧
      restartTime markAttempt (fun _ => true) = 9 := by
  have hr := restartProg_runs_of_attempt markAttempt rfl (fun _ => rfl) 0 (fun _ => true)
    (fun i hi => absurd hi (Nat.not_lt_zero i)) (markAttempt_bit _ 0)
  have hr' : Runs (restartProg markProg) ⟨[], [], false⟩ (fun _ => true) ⟨[true], [], true⟩ 1 9 :=
    runs_cast hr (by simp [markAttempt]) rfl rfl
  obtain ⟨ho, -, ht⟩ := markDecodes.of_runs rfl (fun _ => rfl) hr'
  exact ⟨hr', ho, ht⟩

/-- Two rejections, then success on attempt `2`: three bits, `(2 + 4) + (2 + 4) + (4 + 4) + 1`
steps, output `1`. -/
theorem example_two_rejections :
    Runs (restartProg markProg) ⟨[], [], false⟩ (fun i => decide (i = 2)) ⟨[true], [], true⟩ 3 21 ∧
      markTrial.output (fun i => decide (i = 2)) = some 1 ∧
      restartTime markAttempt (fun i => decide (i = 2)) = 21 := by
  have hfail : ∀ i < 2,
      (markAttempt.final (markAttempt.trial.attempt (fun i => decide (i = 2)) i)).bit = false := by
    intro i hi
    rw [markAttempt_bit]
    simp only [decide_eq_false_iff_not]
    omega
  have hr := restartProg_runs_of_attempt markAttempt rfl (fun _ => rfl) 2 _ hfail
    (markAttempt_bit _ 2)
  have hu : attemptUsedThrough markAttempt (fun i => decide (i = 2)) 2 = 3 := by
    rw [attemptUsedThrough_eq_sum]
    rfl
  have hc : attemptLoopTime markAttempt (fun i => decide (i = 2)) 2 + 1 = 21 := by
    rw [attemptLoopTime_eq_sum]
    simp [Finset.sum_range_succ, markAttempt_time]
  have hr' : Runs (restartProg markProg) ⟨[], [], false⟩ (fun i => decide (i = 2))
      ⟨[true], [], true⟩ 3 21 := by
    refine runs_cast hr ?_ hu hc
    have hb : markAttempt.trial.attempt (fun i => decide (i = 2)) 2 0 = true := by
      rw [markAttempt_attempt]; rfl
    show (⟨if _ then [true] else [], [], _⟩ : Tape) = _
    rw [hb]
    rfl
  obtain ⟨ho, -, ht⟩ := markDecodes.of_runs rfl (fun _ => rfl) hr'
  exact ⟨hr', ho, ht⟩

/-- Every attempt fails: no halting run, no output and infinite time, without any finite run
being required. -/
theorem example_all_fail :
    (¬ ∃ t n c, Runs (restartProg markProg) ⟨[], [], false⟩ (fun _ => false) t n c) ∧
      markTrial.output (fun _ => false) = none ∧
      restartTime markAttempt (fun _ => false) = ⊤ := by
  have hall : ∀ j, (markAttempt.final (markAttempt.trial.attempt (fun _ => false) j)).bit = false :=
    fun j => markAttempt_bit _ j
  have hno : ¬ ∃ t n c, Runs (restartProg markProg) ⟨[], [], false⟩ (fun _ => false) t n c :=
    fun ⟨_, _, _, hr⟩ => restartProg_not_runs_of_forall_fails markAttempt rfl _ hall hr
  refine ⟨hno, (markDecodes.output_eq_none_iff_not_runs rfl (fun _ => rfl) _).2 hno, ?_⟩
  have hex : ¬ ∃ j, ¬ markAttempt.trial.Fails (fun _ => false) j := by
    rintro ⟨j, hj⟩
    exact hj ((attempt_fails_iff _ _ j).2 (hall j))
  unfold restartTime
  rw [dite_eq_right hex]

/-- The expected time of the example, from the generic bound with `A = 1`, `B = 0`. -/
example : ∫⁻ ω, restartTime markAttempt ω ∂fairBits ≤
    (1 : ℕ) * ((∫⁻ ω, (markTrial.cost ω : ℝ≥0∞) ∂fairBits) / markTrial.succProb) +
      ((0 : ℕ) + 4) * markTrial.succProb⁻¹ + 1 :=
  markDecodes.lintegral_restartTime_le markAttempt_cost

end Examples

end LinearFiber.DecodedRestart
