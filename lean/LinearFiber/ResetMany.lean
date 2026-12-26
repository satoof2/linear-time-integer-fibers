module

public import LinearFiber.FairReset
public import LinearFiber.Many
public import LinearFiber.ResetSigned
public import LinearFiber.ResetPres
import Mathlib.Tactic

/-!
# Restoration after an accepted sample, for repeated sampling

`FairReset.resetT` restores the prepared tape after every rejecting branch, but not after the
accepting one: the output stays on the output tracks. Drawing a further sample from the same
prepared tape needs that restoration too, after the output has been read. `Many.manyRun` adds the
sampling costs of the runs and has no such step. This module charges it.

* `withSucc T r`: the trial `T` with `r ω` added to the cost of a successful attempt.
  `withSucc_totalCost`: the total cost of the restarts is that of `T` plus `succExtra T r`, the
  extra cost of the successful attempt, charged once; `succExtra_le` bounds it.
* `acceptT ps = withSucc (resetT ps) (postCost ps)`: on an accepting attempt, the restoration stage
  of the chosen branch runs after the output is read. `acceptT_runs`: the output is the value of
  the output tracks of the tape left by the accepting branch, read before the restoration; the
  branch with restoration followed by the restoration stage is one `Cost.Runs` from the prepared
  tape back to the prepared tape, with no further bit. `postCost_le`: at most `restoreConst · n`.
* `acceptMergedExec`, `acceptMainExec`: as `resetMergedExec` and `resetMainExec`, with `acceptT`.
  Same decision, decision cost, output and bits read (`acceptMainExec_eq_fair`); the sampling cost
  is that of `resetMainExec` plus the measured restoration `mainRestore`
  (`acceptMainExec_sampleCost`), at most `restoreBranchConst A · L` (`mainRestore_le`).
* `samplerSpec_of_le`, `fairBitSpec_of_eq`: transfer of `SamplerSpec` and `FairBitSpec` to an
  execution with the same decision and output whose sampling cost exceeds by at most `R · len`.
  `acceptMain_spec`: `FiberStatement` and `FairBitSpec` for `acceptMainExec A`.
* Repeated samples. `manyRun_sampleCost_eq`: `n` samples of `acceptMainExec` cost `n` samples of
  `resetMainExec` plus the measured restorations `manyRestore A b n`, the sum of `mainRestore` over
  the samples (`manyAccept_sampleCost`). `manyRestore_le`: on every stream at most the reservation
  `n · restoreBranchConst A · L`; `manyRestore_pred_le`: restoring only between samples costs no
  more. The deterministic phase is charged once (`manyAccept_decideCost`), and the outputs and
  bits are those of `n` samples of `fairMainExec` (`manyAccept_eq_fair`).
* `many_accept_main`: independent exactly uniform outputs on `(fiber A b)ⁿ`, almost sure stopping,
  expected total time `O_A((n + 1) L)` and expected bits `n log₂ |fiber A b| + O_A(n)` on the same
  execution, with the cost split above. `many_accept_ineq` and `many_accept_pres`: the same for
  `ResetSigned.resetSignedExec` and `ResetPres.resetPresExec`.

## Model and remaining assumptions

* Every restoration is charged, including the one after the last sample, so `n` samples carry `n`
  restorations after acceptance. A convention that restores only between samples costs less.
* As in `FairReset`, the header and the padding are read one step per bit without a tape program,
  and the restart loop and the loop over samples are `Execution.ofTrial` and `Many.manyRun`.
* For constraints and formulas, the prepared tapes of all sign patterns and accepted pieces are
  laid out when sampling starts, as in `ResetSigned` and `ResetPres`; the quantifier elimination of
  a fixed formula is not charged.
-/

@[expose] public section

open Matrix Set MeasureTheory
open scoped ENNReal

namespace LinearFiber.ResetMany

open LinearFiber.Cost LinearFiber.Arithmetic LinearFiber.TrialCost
open LinearFiber.Fair LinearFiber.Fair.Tape LinearFiber.FairReset

/-! ## 1. A cost charged on the successful attempt only -/

section succCost

variable {α : Type*} (T : Trial α)

/-- `T` with `r ω` added to the cost of every successful attempt. `r` needs to be determined by
the bits that a successful attempt reads. -/
def withSucc (r : (ℕ → Bool) → ℕ)
    (hr : ∀ ω ω', T.result ω ≠ none → (∀ i < T.used ω, ω i = ω' i) → r ω' = r ω) : Trial α where
  result := T.result
  used := T.used
  cost ω := T.cost ω + if T.result ω = none then 0 else r ω
  determined ω ω' h := by
    obtain ⟨h1, h2, h3⟩ := T.determined ω ω' h
    refine ⟨h1, h2, ?_⟩
    rw [h1, h3]
    split_ifs with hn
    · rfl
    · rw [hr ω ω' hn h]

open Classical in
/-- The extra cost on the successful attempt of the restarts of `T`, `0` if none succeeds. -/
noncomputable def succExtra (r : (ℕ → Bool) → ℕ) (ω : ℕ → Bool) : ℝ≥0∞ :=
  if h : ∃ j, ¬T.Fails ω j then (r (T.attempt ω (Nat.find h)) : ℝ≥0∞) else 0

variable (r : (ℕ → Bool) → ℕ)
  (hr : ∀ ω ω', T.result ω ≠ none → (∀ i < T.used ω, ω i = ω' i) → r ω' = r ω)

theorem withSucc_start (ω : ℕ → Bool) (j : ℕ) : (withSucc T r hr).start ω j = T.start ω j :=
  (start_congr (T := withSucc T r hr) (T' := T) rfl ω j)

theorem withSucc_attempt (ω : ℕ → Bool) (j : ℕ) :
    (withSucc T r hr).attempt ω j = T.attempt ω j := by
  simp only [Trial.attempt, withSucc_start]

theorem withSucc_fails (ω : ℕ → Bool) (j : ℕ) : (withSucc T r hr).Fails ω j ↔ T.Fails ω j := by
  simp only [Trial.Fails, withSucc_attempt]; rfl

theorem withSucc_output : (withSucc T r hr).output = T.output :=
  output_congr (T := withSucc T r hr) (T' := T) rfl rfl

theorem withSucc_totalUsed : (withSucc T r hr).totalUsed = T.totalUsed :=
  totalUsed_congr (T := withSucc T r hr) (T' := T) rfl rfl

/-- **Measured cost of the restarts.** The total cost is that of `T` plus the extra cost of the
successful attempt, charged once. -/
theorem withSucc_totalCost (ω : ℕ → Bool) :
    (withSucc T r hr).totalCost ω = T.totalCost ω + succExtra T r ω := by
  classical
  have hterm : ∀ j, (if ∀ i < j, (withSucc T r hr).Fails ω i then
      (((withSucc T r hr).cost ((withSucc T r hr).attempt ω j) : ℕ) : ℝ≥0∞) else 0) =
      (if ∀ i < j, T.Fails ω i then ((T.cost (T.attempt ω j) : ℕ) : ℝ≥0∞) else 0) +
      (if (∀ i < j, T.Fails ω i) ∧ ¬T.Fails ω j then ((r (T.attempt ω j) : ℕ) : ℝ≥0∞)
        else 0) := by
    intro j
    simp only [withSucc_fails, withSucc_attempt]
    have hc : (withSucc T r hr).cost (T.attempt ω j) = T.cost (T.attempt ω j) +
        (if T.result (T.attempt ω j) = none then 0 else r (T.attempt ω j)) := rfl
    rw [hc]
    clear hc
    by_cases hp : ∀ i < j, T.Fails ω i
    · by_cases hf : T.Fails ω j
      · have hf' : T.result (T.attempt ω j) = none := hf
        have e1 : (if ∀ i < j, T.Fails ω i then
            (((T.cost (T.attempt ω j) + if T.result (T.attempt ω j) = none then 0
              else r (T.attempt ω j) : ℕ)) : ℝ≥0∞) else 0) = T.cost (T.attempt ω j) := by
          rw [ite_eq_left hp, ite_eq_left hf', Nat.add_zero]
        rw [e1, ite_eq_left hp,
          ite_eq_right (fun h : (∀ i < j, T.Fails ω i) ∧ ¬T.Fails ω j => h.2 hf), add_zero]
      · have hf' : ¬T.result (T.attempt ω j) = none := hf
        rw [ite_eq_left hp, ite_eq_right hf', ite_eq_left hp, ite_eq_left ⟨hp, hf⟩]
        push_cast; rfl
    · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right
        (fun h : (∀ i < j, T.Fails ω i) ∧ ¬T.Fails ω j => hp h.1), add_zero]
  unfold Trial.totalCost
  simp_rw [hterm]
  rw [tsum_add]
  congr 1
  unfold succExtra
  split_ifs with h
  · rw [tsum_eq_single (Nat.find h)]
    · have h1 : ∀ i < Nat.find h, T.Fails ω i := fun i hi => not_not.1 (Nat.find_min h hi)
      rw [ite_eq_left ⟨h1, Nat.find_spec h⟩]
    · intro j hj
      refine ite_eq_right ?_
      rintro ⟨hp, hf⟩
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · exact Nat.find_min h hlt hf
      · exact Nat.find_spec h (hp _ hgt)
  · refine tsum_eq_zero_iff.2 fun j => ite_eq_right fun hj => h ⟨j, hj.2⟩

/-- The extra cost is at most `R` when it is at most `R` on every successful attempt. -/
theorem succExtra_le {R : ℕ} (hR : ∀ ω, T.result ω ≠ none → r ω ≤ R) (ω : ℕ → Bool) :
    succExtra T r ω ≤ R := by
  classical
  unfold succExtra
  split_ifs with h
  · exact_mod_cast hR _ (Nat.find_spec h)
  · exact zero_le

end succCost

/-! ## 2. The trial with restoration after acceptance -/

section accept

open Padding Prefix Boundary

variable {m : ℕ} (ps : List (Pair m))

/-- Steps of the restoration of the chosen branch, run on the tape that `FairBox.rewind` leaves.
It is charged only on an accepting attempt, after the output has been read. -/
def postCost (ω : ℕ → Bool) : ℕ :=
  match ps[hdr (rowsOf ps) ω]? with
  | none => 0
  | some p => (FairBox.restore p.1).time ((FairBox.rewind p.1 p.2).out p.1.cs (bstream ps p ω))

/-- An accepting attempt: a used header index, no `1` in the padding, an accepting branch. -/
theorem resetT_accepts {ω : ℕ → Bool} (h : (resetT ps).result ω ≠ none) :
    ∃ p, ps[hdr (rowsOf ps) ω]? = some p ∧ padOne (rowsOf ps) p.row ω = none ∧
      (p.1.prog p.2).bit p.1.cs (bstream ps p ω) = true := by
  cases hp : ps[hdr (rowsOf ps) ω]? with
  | none => simp [resetT, hp] at h
  | some p =>
    cases ht : padOne (rowsOf ps) p.row ω with
    | some t => simp [resetT, hp, ht] at h
    | none =>
      refine ⟨p, rfl, ht, ?_⟩
      by_contra hb
      simp only [Bool.not_eq_true] at hb
      simp [resetT, hp, ht, FairBox.rewind_bit, hb] at h

/-- On an accepting attempt the restoration is determined by the bits the attempt reads. -/
theorem postCost_determined (ω ω' : ℕ → Bool) (hn : (resetT ps).result ω ≠ none)
    (h : ∀ i < (resetT ps).used ω, ω i = ω' i) : postCost ps ω' = postCost ps ω := by
  obtain ⟨p, hp, ht, -⟩ := resetT_accepts ps hn
  have hu : (resetT ps).used ω = hdrLen (rowsOf ps) + padLen (rowsOf ps) p.row +
      (FairBox.rewind p.1 p.2).used p.1.cs (bstream ps p ω) := by
    simp [resetT, hp, ht]
  rw [hu] at h
  have hh : hdr (rowsOf ps) ω' = hdr (rowsOf ps) ω := hdr_congr _ fun i hi => h i (by omega)
  have hb : ∀ i < (FairBox.rewind p.1 p.2).used p.1.cs (bstream ps p ω),
      bstream ps p ω i = bstream ps p ω' i := fun i hi => h _ (by omega)
  obtain ⟨d₁, -, -, -⟩ := rstage_determined (FairBox.rewind p.1 p.2) p.1.enc.marked hb
  simp only [postCost, hh, hp, d₁]

/-- **The trial with restoration after acceptance.** `FairReset.resetT`, and on an accepting
attempt, once the output has been read from the output tracks, the restoration stage of the chosen
branch, which gives back the prepared tape for the next sample. -/
def acceptT : Trial (Fin m → ℕ) :=
  withSucc (resetT ps) (postCost ps) (postCost_determined ps)

theorem acceptT_result : (acceptT ps).result = (resetT ps).result := rfl

theorem acceptT_used : (acceptT ps).used = (resetT ps).used := rfl

theorem acceptT_cost (ω : ℕ → Bool) :
    (acceptT ps).cost ω =
      (resetT ps).cost ω + if (resetT ps).result ω = none then 0 else postCost ps ω := rfl

/-- On an accepting attempt the restoration runs on the tape left by the branch program. -/
theorem postCost_of_accept {ω : ℕ → Bool} {p : Pair m} (hp : ps[hdr (rowsOf ps) ω]? = some p)
    (hb : (p.1.prog p.2).bit p.1.cs (bstream ps p ω) = true) :
    postCost ps ω = (FairBox.restore p.1).time ((p.1.prog p.2).out p.1.cs (bstream ps p ω)) := by
  simp only [postCost, hp, FairBox.rewind_out_of_accept _ _ _ hb]

/-- **Bound on the measured restoration**: at most `restoreConst · n` steps on an accepting
attempt, `n` the length of the prepared tape of the chosen branch. -/
theorem postCost_le {R : ℕ}
    (hR : ∀ p ∈ ps, restoreConst (w := p.1.w) (extCells p.1.F) * p.1.cs.length ≤ R)
    {ω : ℕ → Bool} (hn : (resetT ps).result ω ≠ none) : postCost ps ω ≤ R := by
  obtain ⟨p, hp, -, hb⟩ := resetT_accepts ps hn
  rw [postCost_of_accept ps hp hb]
  exact (FairBox.restore_time_le p.1 p.2 _).trans (hR p (List.mem_of_getElem? hp))

/-- The output tracks of a prepared tape with clear work tracks are clear. -/
theorem FairBox.clean_out {X : FairBox m} (hX : FairBox.Clean X) (r : Fin m) :
    ∀ c ∈ X.cs, c (X.Λ.idx (.out r)) = false :=
  hX _ (workP_out X.Λ r)

/-- **An accepting attempt on the tape.** The output is the value of the output tracks of the tape
left by the accepting branch, read before the restoration. Then the restoration runs: the branch
with restoration followed by the restoration stage is one `Cost.Runs` from the prepared tape back
to the prepared tape, with the bits of the branch and `postCost` further steps. The restored tape
is the prepared tape `p.1.cs` whatever the stream, so it does not carry the output. -/
theorem acceptT_runs {ω : ℕ → Bool} {p : Pair m} (hp : ps[hdr (rowsOf ps) ω]? = some p)
    (ht : padOne (rowsOf ps) p.row ω = none)
    (hb : (p.1.prog p.2).bit p.1.cs (bstream ps p ω) = true) (hX : FairBox.Clean p.1)
    (E : List Bool) (bit : Bool) :
    (acceptT ps).result ω = some (fun i =>
        (num (p.1.Λ.idx (.out i)) ((p.1.prog p.2).out p.1.cs (bstream ps p ω))).toNat) ∧
      Cost.Runs (.seq (FairBox.rewind p.1 p.2).prog (FairBox.restore p.1).prog)
        ⟨rest p.1.cs E, [], bit⟩ (bstream ps p ω) ⟨rest p.1.cs E, [], false⟩
        ((p.1.prog p.2).used p.1.cs (bstream ps p ω) + 0)
        ((FairBox.rewind p.1 p.2).time p.1.cs (bstream ps p ω) + postCost ps ω) := by
  refine ⟨?_, ?_⟩
  · simp only [acceptT_result, resetT, hp, ht, FairBox.rewind_bit, hb, ↓reduceIte,
      FairBox.rewind_out_of_accept _ _ _ hb]
  · have r₁ := FairBox.rewind_runs_accept p.1 p.2 (bstream ps p ω) hb E bit
    have r₂ := (RStage.ofStage (FairBox.restore p.1)).runs
      (FairBox.marked_prog_out p.1 p.2 (bstream ps p ω)) E true
      (shiftBits ((p.1.prog p.2).used p.1.cs (bstream ps p ω)) (bstream ps p ω))
    simp only [RStage.ofStage] at r₂
    rw [FairBox.restore_prog p.1 hX p.2 (bstream ps p ω)] at r₂
    rw [postCost_of_accept ps hp hb]
    exact Cost.Runs.seq r₁ r₂

end accept

/-! ## 3. The execution with restoration after acceptance -/

section exec

open FairIntegration

variable {N : ℕ} {α : Type*}

/-- As `FairReset.resetMergedExec`, with the trial `acceptT`: after an accepting attempt the
prepared tape is restored too, ready for the next sample. -/
noncomputable def acceptMergedExec (f : (Fin N → ℕ) → α) (inf : Bool) (cost : ℕ)
    (Xs : List (FairBox N)) : Execution α :=
  if inf then
    { decision := .infinite
      decideCost := cost
      sample := fun _ => none
      sampleCost := fun _ => 0
      bitsRead := fun _ => 0 }
  else if Xs.isEmpty then
    { decision := .empty
      decideCost := cost
      sample := fun _ => none
      sampleCost := fun _ => 0
      bitsRead := fun _ => 0 }
  else
    Execution.ofTrial .finite cost (Signed.mapTrial (acceptT (pairsOf Xs)) f)

/-- The measured restoration after the accepted attempt of one sample: `0` when nothing is
sampled. -/
noncomputable def postRestore (inf : Bool) (Xs : List (FairBox N)) (ω : ℕ → Bool) : ℝ≥0∞ :=
  if inf then 0 else if Xs.isEmpty then 0 else
    succExtra (resetT (pairsOf Xs)) (postCost (pairsOf Xs)) ω

variable (f : (Fin N → ℕ) → α) (inf : Bool) (cost : ℕ) (Xs : List (FairBox N))

/-- Same decision, decision cost, output and bits read as `resetMergedExec`. -/
theorem acceptMergedExec_eq :
    (acceptMergedExec f inf cost Xs).decision = (resetMergedExec f inf cost Xs).decision ∧
      (acceptMergedExec f inf cost Xs).decideCost = (resetMergedExec f inf cost Xs).decideCost ∧
      (acceptMergedExec f inf cost Xs).sample = (resetMergedExec f inf cost Xs).sample ∧
      (acceptMergedExec f inf cost Xs).bitsRead = (resetMergedExec f inf cost Xs).bitsRead := by
  unfold acceptMergedExec resetMergedExec
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, output_congr rfl rfl, totalUsed_congr rfl rfl⟩

/-- **Measured sampling cost**: that of `resetMergedExec` plus the restoration after the accepted
attempt. -/
theorem acceptMergedExec_sampleCost (ω : ℕ → Bool) :
    (acceptMergedExec f inf cost Xs).sampleCost ω =
      (resetMergedExec f inf cost Xs).sampleCost ω + postRestore inf Xs ω := by
  unfold acceptMergedExec resetMergedExec postRestore
  split_ifs
  · simp
  · simp
  · simp only [Execution.ofTrial, Signed.mapTrial_totalCost]
    exact withSucc_totalCost _ _ _ ω

/-- **Reservation**: one restoration is at most `R` steps when `R` bounds `restoreConst · n` on
every branch. -/
theorem postRestore_le {R : ℕ}
    (hR : ∀ X ∈ Xs, restoreConst (w := X.w) (extCells X.F) * X.cs.length ≤ R) (ω : ℕ → Bool) :
    postRestore inf Xs ω ≤ R := by
  unfold postRestore
  split_ifs
  · exact zero_le
  · exact zero_le
  · exact succExtra_le _ _ (fun _ hn => postCost_le _ (fun p hp => hR p.1 (mem_pairsOf hp)) hn) ω

/-- Nothing is restored after acceptance on a stream where no sample is produced. -/
theorem postRestore_of_none {ω : ℕ → Bool} (h : (resetMergedExec f inf cost Xs).sample ω = none) :
    postRestore inf Xs ω = 0 := by
  classical
  unfold postRestore
  unfold resetMergedExec at h
  split_ifs at h ⊢ with h₁ h₂
  · rfl
  · rfl
  · simp only [Execution.ofTrial, Signed.mapTrial_output, Option.map_eq_none_iff] at h
    unfold succExtra
    refine dite_eq_right fun hj => ?_
    unfold Trial.output at h
    rw [dite_eq_left hj] at h
    exact absurd h (Nat.find_spec hj)

theorem hasStopSampler_acceptMergedExec : Many.HasStopSampler (acceptMergedExec f inf cost Xs) := by
  unfold acceptMergedExec
  split_ifs
  · exact Many.hasStopSampler_of_null (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · exact Many.hasStopSampler_of_null (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · exact Many.hasStopSampler_ofTrial _ _ _

theorem hasStopSampler_resetMergedExec : Many.HasStopSampler (resetMergedExec f inf cost Xs) := by
  unfold resetMergedExec
  split_ifs
  · exact Many.hasStopSampler_of_null (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · exact Many.hasStopSampler_of_null (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · exact Many.hasStopSampler_ofTrial _ _ _

end exec

/-! ## 4. Transfer of the guarantees to a costlier execution -/

section transfer

variable {ι α : Type*} {F : ι → Set α} {len : ι → ℕ} {run run' : ι → Execution α}

/-- **Cost transfer.** An execution with the same decision, decision cost and output, whose
sampling cost exceeds that of `run i` by at most `R · len i` on every stream, satisfies
`SamplerSpec` as well. -/
theorem samplerSpec_of_le (h : SamplerSpec F len run)
    (hd : ∀ i, (run' i).decision = (run i).decision)
    (hdc : ∀ i, (run' i).decideCost = (run i).decideCost)
    (hs : ∀ i, (run' i).sample = (run i).sample) (R : ℕ)
    (hc : ∀ i ω, (run' i).sampleCost ω ≤ (run i).sampleCost ω + ((R * len i : ℕ) : ℝ≥0∞)) :
    SamplerSpec F len run' := by
  obtain ⟨C₁, hC₁⟩ := h.decide_linear
  obtain ⟨C₂, hC₂⟩ := h.sample_linear
  refine ⟨fun i => by rw [hd]; exact h.classify i, ⟨C₁, fun i => by rw [hdc]; exact hC₁ i⟩,
    fun i hf hne => by rw [hs]; exact h.uniform i hf hne,
    fun i hf hne => by rw [hs]; exact h.halts i hf hne, ⟨C₂ + R, fun i hf hne => ?_⟩⟩
  calc ∫⁻ ω, (run' i).sampleCost ω ∂fairBits
      ≤ ∫⁻ ω, ((run i).sampleCost ω + ((R * len i : ℕ) : ℝ≥0∞)) ∂fairBits := lintegral_mono (hc i)
    _ = ∫⁻ ω, (run i).sampleCost ω ∂fairBits + ((R * len i : ℕ) : ℝ≥0∞) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ((C₂ * len i : ℕ) : ℝ≥0∞) + ((R * len i : ℕ) : ℝ≥0∞) := by gcongr; exact hC₂ i hf hne
    _ = (((C₂ + R) * len i : ℕ) : ℝ≥0∞) := by push_cast; ring

theorem fairBitSpec_of_eq (h : FairBitSpec F run) (hb : ∀ i, (run' i).bitsRead = (run i).bitsRead) :
    FairBitSpec F run' := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun i hf hne => by rw [hb]; exact hC i hf hne⟩

end transfer

/-! ## 5. Repeated samples: measured cost and reservation -/

section Repeat

open Many

variable {α : Type*}

namespace StopSamplerLemmas

variable (S : StopSampler α)

/-- The sum over `k` runs is additive in the per-run quantity. -/
theorem manySum_add (c d : (ℕ → Bool) → ℝ≥0∞) :
    ∀ (k : ℕ) (ω : ℕ → Bool), S.manySum (c + d) k ω = S.manySum c k ω + S.manySum d k ω
  | 0, _ => by simp [StopSampler.manySum]
  | k + 1, ω => by
    simp only [StopSampler.manySum, Pi.add_apply]
    by_cases h : ω ∈ {ω | S.out ω ≠ none}
    · simp only [Set.indicator_of_mem h, manySum_add c d k]
      ring
    · simp only [Set.indicator_of_notMem h, add_zero]

/-- **Pointwise reservation**: if one run adds at most `R`, `k` runs add at most `k R`, on every
stream. -/
theorem manySum_le {c : (ℕ → Bool) → ℝ≥0∞} {R : ℝ≥0∞} (hc : ∀ ω, c ω ≤ R) :
    ∀ (k : ℕ) (ω : ℕ → Bool), S.manySum c k ω ≤ k * R
  | 0, _ => by simp [StopSampler.manySum]
  | k + 1, ω => by
    simp only [StopSampler.manySum]
    have h1 : {ω | S.out ω ≠ none}.indicator (fun ω => S.manySum c k (S.rest ω)) ω ≤ k * R :=
      (Set.indicator_le_self _ _ ω).trans (manySum_le hc k _)
    calc c ω + {ω | S.out ω ≠ none}.indicator (fun ω => S.manySum c k (S.rest ω)) ω
        ≤ R + k * R := add_le_add (hc ω) h1
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * R := by push_cast; ring

/-- Fewer runs, smaller sum: charging `k + 1` restorations covers a convention that restores only
between samples. -/
theorem manySum_le_succ (c : (ℕ → Bool) → ℝ≥0∞) :
    ∀ (k : ℕ) (ω : ℕ → Bool), S.manySum c k ω ≤ S.manySum c (k + 1) ω
  | 0, _ => by simp [StopSampler.manySum]
  | k + 1, ω => by
    simp only [StopSampler.manySum]
    refine add_le_add le_rfl ?_
    by_cases h : ω ∈ {ω | S.out ω ≠ none}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      exact manySum_le_succ c k _
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]

theorem manySum_congr {S' : StopSampler α} (hout : S.out = S'.out) (hst : S.stop = S'.stop)
    (c : (ℕ → Bool) → ℝ≥0∞) (k : ℕ) : S.manySum c k = S'.manySum c k := by
  have hrest : S.rest = S'.rest := by
    funext ω; simp only [StopSampler.rest, hst]
  induction k with
  | zero => rfl
  | succ k ih =>
    funext ω
    simp only [StopSampler.manySum, hout, hrest, ih]

theorem many_congr {S' : StopSampler α} (hout : S.out = S'.out) (hst : S.stop = S'.stop)
    (k : ℕ) : S.many k = S'.many k := by
  have hrest : S.rest = S'.rest := by
    funext ω; simp only [StopSampler.rest, hst]
  induction k with
  | zero => rfl
  | succ k ih =>
    funext ω
    rw [StopSampler.many_succ, StopSampler.many_succ, hout, hrest, ih]

end StopSamplerLemmas

open StopSamplerLemmas

/-- Stop samplers of two executions with the same output and the same bits read have the same
stopping point. -/
theorem stop_eq_of_describes {S S' : StopSampler α} {e e' : Execution α} (h : Describes S e)
    (h' : Describes S' e') (hs : e.sample = e'.sample) (hb : e.bitsRead = e'.bitsRead) :
    S.stop = S'.stop := by
  funext ω
  by_cases hn : e.sample ω = none
  · rw [(S.stop_eq_top ω).2 (by rw [← h.sample]; exact hn),
      (S'.stop_eq_top ω).2 (by rw [← h'.sample, ← hs]; exact hn)]
  · obtain ⟨n, hn1⟩ := (S.exists_stop_iff ω).2 (by rw [← h.sample]; exact hn)
    obtain ⟨n', hn2⟩ := (S'.exists_stop_iff ω).2 (by rw [← h'.sample, ← hs]; exact hn)
    have e1 := S.bits_eq ω n hn1
    have e2 := S'.bits_eq ω n' hn2
    rw [← h.bitsRead] at e1
    rw [← h'.bitsRead, ← hb, e1] at e2
    rw [hn1, hn2, show n = n' by exact_mod_cast e2]

variable {e e' : Execution α} (he : HasStopSampler e) (he' : HasStopSampler e')
  (hs : e'.sample = e.sample) (hb : e'.bitsRead = e.bitsRead)
include he he' hs hb

/-- The `k` outputs of two executions with the same output and bits are the same. -/
theorem manyRun_sample_eq (k : ℕ) : (manyRun e' k).sample = (manyRun e k).sample :=
  many_congr _
    ((describes_samplerOf he').sample.symm.trans (hs.trans (describes_samplerOf he).sample))
    (stop_eq_of_describes (describes_samplerOf he') (describes_samplerOf he) hs hb) k

theorem manyRun_bitsRead_eq (k : ℕ) : (manyRun e' k).bitsRead = (manyRun e k).bitsRead := by
  have hd := describes_samplerOf he
  have hd' := describes_samplerOf he'
  change (samplerOf e').manySum (samplerOf e').bits k = (samplerOf e).manySum (samplerOf e).bits k
  rw [← hd.bitsRead, ← hd'.bitsRead, hb]
  exact manySum_congr _ (hd'.sample.symm.trans (hs.trans hd.sample))
    (stop_eq_of_describes hd' hd hs hb) _ k

/-- **Measured cost of `k` samples.** If one sample of `e'` costs that of `e` plus `r`, then `k`
samples of `e'` cost those of `e` plus `r` summed over the `k` samples of `e`. -/
theorem manyRun_sampleCost_eq {r : (ℕ → Bool) → ℝ≥0∞}
    (hr : ∀ ω, e'.sampleCost ω = e.sampleCost ω + r ω) (k : ℕ) (ω : ℕ → Bool) :
    (manyRun e' k).sampleCost ω = (manyRun e k).sampleCost ω + (samplerOf e).manySum r k ω := by
  have hd := describes_samplerOf he
  have hd' := describes_samplerOf he'
  change (samplerOf e').manySum (samplerOf e').cost k ω =
    (samplerOf e).manySum (samplerOf e).cost k ω + _
  have hc : (samplerOf e').cost = (samplerOf e).cost + r := by
    funext ω; rw [← hd.sampleCost, ← hd'.sampleCost, hr]; rfl
  rw [hc, manySum_congr _ (hd'.sample.symm.trans (hs.trans hd.sample))
    (stop_eq_of_describes hd' hd hs hb), manySum_add]

end Repeat

/-! ## 6. Theorem `main`: one sample with restoration after acceptance -/

section AcceptMain

open FairIntegration Bounded Main Many

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)

/-- **The fair-bit algorithm for a fixed integer matrix, ready for the next sample.** As
`FairReset.resetMainExec`, with the trial `acceptT`: the prepared tape is restored after every
rejecting branch and, once the output has been read, after the accepting one. -/
noncomputable def acceptMainExec (b : Fin k → ℤ) : Execution (Fin m → ℕ) :=
  if Cone.fiberTrivial A then
    acceptMergedExec id false (stdTime A b) (stdFairBoxes A b)
  else
    coneExec A b

/-- The measured restoration after the accepted attempt of one sample. -/
noncomputable def mainRestore (b : Fin k → ℤ) (ω : ℕ → Bool) : ℝ≥0∞ :=
  if Cone.fiberTrivial A then postRestore false (stdFairBoxes A b) ω else 0

variable {A}

/-- Same decision, decision cost, output and bits read as `resetMainExec`. -/
theorem acceptMainExec_eq (b : Fin k → ℤ) :
    (acceptMainExec A b).decision = (resetMainExec A b).decision ∧
      (acceptMainExec A b).decideCost = (resetMainExec A b).decideCost ∧
      (acceptMainExec A b).sample = (resetMainExec A b).sample ∧
      (acceptMainExec A b).bitsRead = (resetMainExec A b).bitsRead := by
  cases hc : Cone.fiberTrivial A
  · simp [acceptMainExec, resetMainExec, hc]
  · simp only [acceptMainExec, resetMainExec, hc, ↓reduceIte]
    exact acceptMergedExec_eq _ _ _ _

/-- And hence the same as `FairIntegration.fairMainExec`. -/
theorem acceptMainExec_eq_fair (b : Fin k → ℤ) :
    (acceptMainExec A b).decision = (fairMainExec A b).decision ∧
      (acceptMainExec A b).decideCost = (fairMainExec A b).decideCost ∧
      (acceptMainExec A b).sample = (fairMainExec A b).sample ∧
      (acceptMainExec A b).bitsRead = (fairMainExec A b).bitsRead := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := acceptMainExec_eq (A := A) b
  obtain ⟨r₁, r₂, r₃, r₄⟩ := resetMainExec_eq (A := A) b
  exact ⟨a₁.trans r₁, a₂.trans r₂, a₃.trans r₃, a₄.trans r₄⟩

/-- **Measured sampling cost of one sample**: that of `resetMainExec` plus the restoration after
the accepted attempt. -/
theorem acceptMainExec_sampleCost (b : Fin k → ℤ) (ω : ℕ → Bool) :
    (acceptMainExec A b).sampleCost ω = (resetMainExec A b).sampleCost ω + mainRestore A b ω := by
  cases hc : Cone.fiberTrivial A
  · simp [acceptMainExec, resetMainExec, mainRestore, hc]
  · simp only [acceptMainExec, resetMainExec, mainRestore, hc, ↓reduceIte]
    exact acceptMergedExec_sampleCost _ _ _ _ ω

/-- **Reservation for one sample**: the restoration after acceptance takes at most
`restoreBranchConst A · L` steps, on every stream. -/
theorem mainRestore_le (b : Fin k → ℤ) (ω : ℕ → Bool) :
    mainRestore A b ω ≤ ((restoreBranchConst A * inputLen b : ℕ) : ℝ≥0∞) := by
  unfold mainRestore
  split_ifs
  · exact postRestore_le _ _ (fun X hX => by have := stdFairBoxes_restore_le A b hX; omega) ω
  · exact zero_le

/-- No restoration after acceptance when the fiber is not classified finite. -/
theorem mainRestore_of_ne_finite {b : Fin k → ℤ} (h : (acceptMainExec A b).decision ≠ .finite)
    (ω : ℕ → Bool) : mainRestore A b ω = 0 := by
  rw [(acceptMainExec_eq b).1] at h
  unfold mainRestore
  split_ifs with hc
  · rw [resetMainExec_of_trivial hc] at h
    exact postRestore_of_none id false _ _ (resetMergedExec_random_of_ne_finite _ _ _ _ h ω).1
  · rfl

theorem hasStopSampler_acceptMainExec (b : Fin k → ℤ) : HasStopSampler (acceptMainExec A b) := by
  unfold acceptMainExec
  split_ifs
  · exact hasStopSampler_acceptMergedExec _ _ _ _
  · exact hasStopSampler_of_null (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem hasStopSampler_resetMainExec (b : Fin k → ℤ) : HasStopSampler (resetMainExec A b) := by
  unfold resetMainExec
  split_ifs
  · exact hasStopSampler_resetMergedExec _ _ _ _
  · exact hasStopSampler_of_null (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

variable (A) in
/-- **Theorem (fixed integer matrix, restoration after every attempt).** `FiberStatement` and
`FairBitSpec` for `acceptMainExec A`: the expected sampling time counts the restoration after every
rejecting branch and the restoration after the accepting one. -/
theorem acceptMain_spec :
    FiberStatement A (acceptMainExec A) ∧ FairBitSpec (fiber A) (acceptMainExec A) := by
  obtain ⟨h₁, h₂⟩ := resetMain_spec A
  refine ⟨samplerSpec_of_le h₁ (fun b => (acceptMainExec_eq b).1)
    (fun b => (acceptMainExec_eq b).2.1) (fun b => (acceptMainExec_eq b).2.2.1)
    (restoreBranchConst A) (fun b ω => ?_),
    fairBitSpec_of_eq h₂ fun b => (acceptMainExec_eq b).2.2.2⟩
  rw [acceptMainExec_sampleCost]
  exact add_le_add le_rfl (mainRestore_le b ω)

/-! ## 7. Theorem `main`: repeated samples -/

variable (A) in
/-- The measured restorations after acceptance over `n` samples drawn from one stream. -/
noncomputable def manyRestore (b : Fin k → ℤ) (n : ℕ) : (ℕ → Bool) → ℝ≥0∞ :=
  (samplerOf (resetMainExec A b)).manySum (mainRestore A b) n

/-- The deterministic phase is charged once, whatever `n`. -/
theorem manyAccept_decideCost (b : Fin k → ℤ) (n : ℕ) :
    (manyRun (acceptMainExec A b) n).decideCost = (fairMainExec A b).decideCost :=
  (acceptMainExec_eq_fair b).2.1

/-- The `n` outputs and the bits read are those of `n` samples of `fairMainExec`. -/
theorem manyAccept_eq_fair (b : Fin k → ℤ) (n : ℕ) :
    (manyRun (acceptMainExec A b) n).sample = (manyRun (fairMainExec A b) n).sample ∧
      (manyRun (acceptMainExec A b) n).bitsRead = (manyRun (fairMainExec A b) n).bitsRead :=
  ⟨manyRun_sample_eq (hasStopSampler_fairMainExec A b) (hasStopSampler_acceptMainExec b)
      (acceptMainExec_eq_fair b).2.2.1 (acceptMainExec_eq_fair b).2.2.2 n,
    manyRun_bitsRead_eq (hasStopSampler_fairMainExec A b) (hasStopSampler_acceptMainExec b)
      (acceptMainExec_eq_fair b).2.2.1 (acceptMainExec_eq_fair b).2.2.2 n⟩

/-- **Measured cost of `n` samples**: the sampling cost of `n` samples of `resetMainExec`, which
has no restoration after acceptance, plus the measured restorations after acceptance. -/
theorem manyAccept_sampleCost (b : Fin k → ℤ) (n : ℕ) (ω : ℕ → Bool) :
    (manyRun (acceptMainExec A b) n).sampleCost ω =
      (manyRun (resetMainExec A b) n).sampleCost ω + manyRestore A b n ω :=
  manyRun_sampleCost_eq (hasStopSampler_resetMainExec b) (hasStopSampler_acceptMainExec b)
    (acceptMainExec_eq b).2.2.1 (acceptMainExec_eq b).2.2.2 (acceptMainExec_sampleCost b) n ω

/-- **Reservation for `n` samples**: on every stream, the measured restorations after acceptance
take at most `n · restoreBranchConst A · L` steps. -/
theorem manyRestore_le (b : Fin k → ℤ) (n : ℕ) (ω : ℕ → Bool) :
    manyRestore A b n ω ≤ n * ((restoreBranchConst A * inputLen b : ℕ) : ℝ≥0∞) :=
  StopSamplerLemmas.manySum_le _ (mainRestore_le b) n ω

/-- Restoring only between samples, `n - 1` times, costs no more than the `n` restorations
charged. -/
theorem manyRestore_pred_le (b : Fin k → ℤ) (n : ℕ) (ω : ℕ → Bool) :
    manyRestore A b (n - 1) ω ≤ manyRestore A b n ω := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact StopSamplerLemmas.manySum_le_succ _ _ n ω

theorem lintegral_manyRestore_le (b : Fin k → ℤ) (n : ℕ) :
    ∫⁻ ω, manyRestore A b n ω ∂fairBits ≤
      n * ((restoreBranchConst A * inputLen b : ℕ) : ℝ≥0∞) := by
  calc ∫⁻ ω, manyRestore A b n ω ∂fairBits
      ≤ ∫⁻ _ω, n * ((restoreBranchConst A * inputLen b : ℕ) : ℝ≥0∞) ∂fairBits :=
        lintegral_mono (manyRestore_le b n)
    _ = n * ((restoreBranchConst A * inputLen b : ℕ) : ℝ≥0∞) := by
        rw [lintegral_const, measure_univ, mul_one]

theorem manyRestore_of_ne_finite {b : Fin k → ℤ} (h : (acceptMainExec A b).decision ≠ .finite)
    (n : ℕ) (ω : ℕ → Bool) : manyRestore A b n ω = 0 := by
  have := StopSamplerLemmas.manySum_le (samplerOf (resetMainExec A b)) (R := 0)
    (fun ω => (mainRestore_of_ne_finite h ω).le) n ω
  rw [mul_zero] at this
  exact le_antisymm this zero_le

variable (A) in
/-- **Corollary (independent outputs) for a fixed integer matrix, every restoration charged.**
One deterministic phase of `acceptMainExec A b`, then `n` outputs from one stream, the prepared tape
restored after every attempt, accepted or not. On a finite nonempty fiber: correct classification,
exactly uniform and independent outputs on `(fiber A b)ⁿ`, almost sure termination, expected
total bit time `O_A((n + 1) L)` and expected fair bits `n log₂ |fiber A b| + O_A(n)`, on the same
execution. On every input and every stream, the sampling cost is the measured cost of `n` samples
without restoration after acceptance plus the measured restorations after acceptance, and these
are within the reservation `n · R_A · L`, `R_A = restoreBranchConst A`. -/
theorem many_accept_main :
    ∃ (C : ℕ) (D : ℝ), ∀ b : Fin k → ℤ,
      (∀ n ω, (manyRun (acceptMainExec A b) n).sampleCost ω =
        (manyRun (resetMainExec A b) n).sampleCost ω + manyRestore A b n ω) ∧
      (∀ n ω, manyRestore A b n ω ≤ n * ((restoreBranchConst A * inputLen b : ℕ) : ℝ≥0∞)) ∧
      ((fiber A b).Finite → (fiber A b).Nonempty → ∀ n : ℕ,
        ClassifiesAs (fiber A b) (manyRun (acceptMainExec A b) n).decision ∧
        UniformOutput fairBits (manyRun (acceptMainExec A b) n).sample
          (Set.univ.pi fun _ => fiber A b) ∧
        fairBits {ω | (manyRun (acceptMainExec A b) n).sample ω = none} = 0 ∧
        ∫⁻ ω, totalTime (manyRun (acceptMainExec A b) n) ω ∂fairBits ≤
          ((C * ((n + 1) * inputLen b) : ℕ) : ℝ≥0∞) ∧
        ∫⁻ ω, (manyRun (acceptMainExec A b) n).bitsRead ω ∂fairBits ≤
          ENNReal.ofReal (n * Real.logb 2 (fiber A b).ncard + n * D)) := by
  obtain ⟨C, D, h⟩ := many_statement (hasStopSampler_acceptMainExec (A := A)) (acceptMain_spec A).1
    (acceptMain_spec A).2
  exact ⟨C, D, fun b => ⟨manyAccept_sampleCost b, manyRestore_le b, h b⟩⟩

end AcceptMain

/-! ## 8. Fixed linear constraints -/

section AcceptSigned

open FairIntegration Bounded Signed Many

variable {k l m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)

/-- As `ResetSigned.resetSignedExec`, with the trial `acceptT`. -/
noncomputable def acceptSignedExec (p : (Fin k → ℤ) × (Fin l → ℤ)) : Execution (Fin m → ℤ) :=
  acceptMergedExec conv ((ingredients A H).anyInfinite p.1 p.2)
    ((ingredients A H).decideTime p.1 p.2) (signedFairBoxes A H p.1 p.2)

/-- The measured restoration after the accepted attempt of one sample. -/
noncomputable def signedRestore (p : (Fin k → ℤ) × (Fin l → ℤ)) : (ℕ → Bool) → ℝ≥0∞ :=
  postRestore ((ingredients A H).anyInfinite p.1 p.2) (signedFairBoxes A H p.1 p.2)

variable {A H}

theorem acceptSignedExec_eq (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    (acceptSignedExec A H p).decision = (ResetSigned.resetSignedExec A H p).decision ∧
      (acceptSignedExec A H p).decideCost = (ResetSigned.resetSignedExec A H p).decideCost ∧
      (acceptSignedExec A H p).sample = (ResetSigned.resetSignedExec A H p).sample ∧
      (acceptSignedExec A H p).bitsRead = (ResetSigned.resetSignedExec A H p).bitsRead :=
  acceptMergedExec_eq _ _ _ _

theorem acceptSignedExec_sampleCost (p : (Fin k → ℤ) × (Fin l → ℤ)) (ω : ℕ → Bool) :
    (acceptSignedExec A H p).sampleCost ω =
      (ResetSigned.resetSignedExec A H p).sampleCost ω + signedRestore A H p ω :=
  acceptMergedExec_sampleCost _ _ _ _ ω

theorem signedRestore_le (p : (Fin k → ℤ) × (Fin l → ℤ)) (ω : ℕ → Bool) :
    signedRestore A H p ω ≤
      ((ResetSigned.signedRestoreConst A H * inputLen (Fin.append p.1 p.2) : ℕ) : ℝ≥0∞) :=
  postRestore_le _ _ (fun X hX => by
    have := ResetSigned.signedFairBoxes_restore_le p.1 p.2 hX; omega) ω

theorem hasStopSampler_acceptSignedExec (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    HasStopSampler (acceptSignedExec A H p) :=
  hasStopSampler_acceptMergedExec _ _ _ _

variable (A H) in
/-- `IneqStatement` and `FairBitSpec` for `acceptSignedExec A H`, every restoration charged. -/
theorem acceptSigned_spec :
    IneqStatement A H (acceptSignedExec A H) ∧
      FairBitSpec (fun p => ineqSet A H p.1 p.2) (acceptSignedExec A H) := by
  obtain ⟨h₁, h₂⟩ := ResetSigned.resetSigned_spec A H
  refine ⟨samplerSpec_of_le h₁ (fun p => (acceptSignedExec_eq p).1)
    (fun p => (acceptSignedExec_eq p).2.1) (fun p => (acceptSignedExec_eq p).2.2.1)
    (ResetSigned.signedRestoreConst A H) (fun p ω => ?_),
    fairBitSpec_of_eq h₂ fun p => (acceptSignedExec_eq p).2.2.2⟩
  rw [acceptSignedExec_sampleCost]
  exact add_le_add le_rfl (signedRestore_le p ω)

variable (A H) in
/-- **Corollary (independent outputs) for fixed linear constraints, every restoration charged.**
As `many_accept_main`, for `acceptSignedExec A H`, with `L = inputLen (Fin.append b h)`. -/
theorem many_accept_ineq :
    ∃ (C : ℕ) (D : ℝ), ∀ p : (Fin k → ℤ) × (Fin l → ℤ),
      (∀ n ω, (manyRun (acceptSignedExec A H p) n).sampleCost ω =
        (manyRun (ResetSigned.resetSignedExec A H p) n).sampleCost ω +
          (samplerOf (ResetSigned.resetSignedExec A H p)).manySum (signedRestore A H p) n ω) ∧
      (∀ n ω, (samplerOf (ResetSigned.resetSignedExec A H p)).manySum (signedRestore A H p) n ω ≤
        n * ((ResetSigned.signedRestoreConst A H * inputLen (Fin.append p.1 p.2) : ℕ) : ℝ≥0∞)) ∧
      ((ineqSet A H p.1 p.2).Finite → (ineqSet A H p.1 p.2).Nonempty → ∀ n : ℕ,
        ClassifiesAs (ineqSet A H p.1 p.2) (manyRun (acceptSignedExec A H p) n).decision ∧
        UniformOutput fairBits (manyRun (acceptSignedExec A H p) n).sample
          (Set.univ.pi fun _ => ineqSet A H p.1 p.2) ∧
        fairBits {ω | (manyRun (acceptSignedExec A H p) n).sample ω = none} = 0 ∧
        ∫⁻ ω, totalTime (manyRun (acceptSignedExec A H p) n) ω ∂fairBits ≤
          ((C * ((n + 1) * inputLen (Fin.append p.1 p.2)) : ℕ) : ℝ≥0∞) ∧
        ∫⁻ ω, (manyRun (acceptSignedExec A H p) n).bitsRead ω ∂fairBits ≤
          ENNReal.ofReal (n * Real.logb 2 (ineqSet A H p.1 p.2).ncard + n * D)) := by
  obtain ⟨C, D, h⟩ := many_statement (hasStopSampler_acceptSignedExec (A := A) (H := H))
    (acceptSigned_spec A H).1 (acceptSigned_spec A H).2
  refine ⟨C, D, fun p => ⟨fun n ω => ?_, fun n ω => ?_, h p⟩⟩
  · exact manyRun_sampleCost_eq (hasStopSampler_resetMergedExec _ _ _ _)
      (hasStopSampler_acceptSignedExec p) (acceptSignedExec_eq p).2.2.1
      (acceptSignedExec_eq p).2.2.2 (acceptSignedExec_sampleCost p) n ω
  · exact StopSamplerLemmas.manySum_le _ (signedRestore_le p) n ω

end AcceptSigned

/-! ## 9. Fixed Presburger formulas -/

section AcceptPres

open FairIntegration Elimination Presburger Many

variable (n p : ℕ) {q : QF}

/-- As `ResetPres.resetQfExec`, with the trial `acceptT`. -/
noncomputable def acceptQfExec (q : QF) (t : Fin p → ℤ) : Execution (Fin n → ℤ) :=
  acceptMergedExec (presOut n p q) (presInf n p q t) (presTime n p q t) (presFairBoxes n p q t)

/-- As `ResetPres.resetPresExec`: eliminate the quantifiers (fixed syntax), then `acceptQfExec`. -/
noncomputable def acceptPresExec (φ : Formula) : (Fin p → ℤ) → Execution (Fin n → ℤ) :=
  acceptQfExec n p φ.qe

/-- The measured restoration after the accepted attempt of one sample. -/
noncomputable def qfRestore (q : QF) (t : Fin p → ℤ) : (ℕ → Bool) → ℝ≥0∞ :=
  postRestore (presInf n p q t) (presFairBoxes n p q t)

variable {n p}

theorem acceptQfExec_eq (t : Fin p → ℤ) :
    (acceptQfExec n p q t).decision = (ResetPres.resetQfExec n p q t).decision ∧
      (acceptQfExec n p q t).decideCost = (ResetPres.resetQfExec n p q t).decideCost ∧
      (acceptQfExec n p q t).sample = (ResetPres.resetQfExec n p q t).sample ∧
      (acceptQfExec n p q t).bitsRead = (ResetPres.resetQfExec n p q t).bitsRead :=
  acceptMergedExec_eq _ _ _ _

theorem acceptQfExec_sampleCost (t : Fin p → ℤ) (ω : ℕ → Bool) :
    (acceptQfExec n p q t).sampleCost ω =
      (ResetPres.resetQfExec n p q t).sampleCost ω + qfRestore n p q t ω :=
  acceptMergedExec_sampleCost _ _ _ _ ω

theorem qfRestore_le (t : Fin p → ℤ) (ω : ℕ → Bool) :
    qfRestore n p q t ω ≤ ((ResetPres.presRestoreConst n p q * inputLen t : ℕ) : ℝ≥0∞) :=
  postRestore_le _ _ (fun X hX => by
    have := ResetPres.presFairBoxes_restore_le t hX; omega) ω

theorem hasStopSampler_acceptQfExec (t : Fin p → ℤ) : HasStopSampler (acceptQfExec n p q t) :=
  hasStopSampler_acceptMergedExec _ _ _ _

/-- `SamplerSpec` and `FairBitSpec` for `acceptPresExec n p φ`, every restoration charged. -/
theorem acceptPres_spec (φ : Formula) :
    SamplerSpec (solSet n φ) inputLen (acceptPresExec n p φ) ∧
      FairBitSpec (solSet n φ) (acceptPresExec n p φ) := by
  obtain ⟨h₁, h₂⟩ := ResetPres.resetPres_spec (n := n) (p := p) φ
  refine ⟨samplerSpec_of_le h₁ (fun t => (acceptQfExec_eq t).1)
    (fun t => (acceptQfExec_eq t).2.1) (fun t => (acceptQfExec_eq t).2.2.1)
    (ResetPres.presRestoreConst n p φ.qe) (fun t ω => ?_),
    fairBitSpec_of_eq h₂ fun t => (acceptQfExec_eq t).2.2.2⟩
  change (acceptQfExec n p φ.qe t).sampleCost ω ≤ _
  rw [acceptQfExec_sampleCost]
  exact add_le_add le_rfl (qfRestore_le t ω)

/-- **Corollary (independent outputs) for a fixed Presburger formula, every restoration charged.**
As `many_accept_main`, for `acceptPresExec n p φ`, with `L = inputLen t`. -/
theorem many_accept_pres (φ : Formula) :
    ∃ (C : ℕ) (D : ℝ), ∀ t : Fin p → ℤ,
      (∀ k ω, (manyRun (acceptPresExec n p φ t) k).sampleCost ω =
        (manyRun (ResetPres.resetPresExec n p φ t) k).sampleCost ω +
          (samplerOf (ResetPres.resetPresExec n p φ t)).manySum (qfRestore n p φ.qe t) k ω) ∧
      (∀ k ω, (samplerOf (ResetPres.resetPresExec n p φ t)).manySum (qfRestore n p φ.qe t) k ω ≤
        k * ((ResetPres.presRestoreConst n p φ.qe * inputLen t : ℕ) : ℝ≥0∞)) ∧
      ((solSet n φ t).Finite → (solSet n φ t).Nonempty → ∀ k : ℕ,
        ClassifiesAs (solSet n φ t) (manyRun (acceptPresExec n p φ t) k).decision ∧
        UniformOutput fairBits (manyRun (acceptPresExec n p φ t) k).sample
          (Set.univ.pi fun _ => solSet n φ t) ∧
        fairBits {ω | (manyRun (acceptPresExec n p φ t) k).sample ω = none} = 0 ∧
        ∫⁻ ω, Bounded.totalTime (manyRun (acceptPresExec n p φ t) k) ω ∂fairBits ≤
          ((C * ((k + 1) * inputLen t) : ℕ) : ℝ≥0∞) ∧
        ∫⁻ ω, (manyRun (acceptPresExec n p φ t) k).bitsRead ω ∂fairBits ≤
          ENNReal.ofReal (k * Real.logb 2 (solSet n φ t).ncard + k * D)) := by
  obtain ⟨C, D, h⟩ := many_statement (hasStopSampler_acceptQfExec (n := n) (p := p) (q := φ.qe))
    (acceptPres_spec φ).1 (acceptPres_spec φ).2
  refine ⟨C, D, fun t => ⟨fun k ω => ?_, fun k ω => ?_, h t⟩⟩
  · exact manyRun_sampleCost_eq (hasStopSampler_resetMergedExec _ _ _ _)
      (hasStopSampler_acceptQfExec t) (acceptQfExec_eq t).2.2.1
      (acceptQfExec_eq t).2.2.2 (acceptQfExec_sampleCost t) k ω
  · exact StopSamplerLemmas.manySum_le _ (qfRestore_le t) k ω

end AcceptPres

/-! ## Boundary examples -/

section Examples

open FairIntegration Many

/-- No prepared box: `empty`, no random bits, no sampling cost and nothing to restore. -/
example (ω : ℕ → Bool) :
    (acceptMergedExec (id : (Fin 1 → ℕ) → Fin 1 → ℕ) false 0 []).decision = .empty ∧
      (acceptMergedExec (id : (Fin 1 → ℕ) → Fin 1 → ℕ) false 0 []).bitsRead ω = 0 ∧
      (acceptMergedExec (id : (Fin 1 → ℕ) → Fin 1 → ℕ) false 0 []).sampleCost ω = 0 ∧
      postRestore false ([] : List (FairBox 1)) ω = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

section counts

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) (ω : ℕ → Bool)

/-- `n = 0`: the empty tuple, no sampling cost and no restoration. -/
example : (manyRun (acceptMainExec A b) 0).sample ω = some Fin.elim0 ∧
    (manyRun (acceptMainExec A b) 0).sampleCost ω = 0 ∧ manyRestore A b 0 ω = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- `n = 1`: one sample, one measured restoration after acceptance, within `R_A · L`. -/
example : manyRestore A b 1 ω = mainRestore A b ω ∧
    manyRestore A b 1 ω ≤ ((restoreBranchConst A * inputLen b : ℕ) : ℝ≥0∞) := by
  have h1 : manyRestore A b 1 ω = mainRestore A b ω := by
    simp [manyRestore, StopSampler.manySum]
  exact ⟨h1, h1 ▸ mainRestore_le b ω⟩

/-- `n = 2`: the restoration after the first sample, then, if it stopped, the one after the second
sample on the rest of the stream; at most `2 R_A L`. Restoring only between the two samples costs
no more. -/
example : manyRestore A b 2 ω = mainRestore A b ω +
      {ω | (samplerOf (resetMainExec A b)).out ω ≠ none}.indicator
        (fun ω => mainRestore A b ((samplerOf (resetMainExec A b)).rest ω)) ω ∧
    manyRestore A b 2 ω ≤ 2 * ((restoreBranchConst A * inputLen b : ℕ) : ℝ≥0∞) ∧
    manyRestore A b 1 ω ≤ manyRestore A b 2 ω := by
  refine ⟨?_, by exact_mod_cast manyRestore_le b 2 ω, manyRestore_pred_le b 2 ω⟩
  simp only [manyRestore, StopSampler.manySum]
  congr 1
  by_cases h : ω ∈ {ω | (samplerOf (resetMainExec A b)).out ω ≠ none}
  · simp [Set.indicator_of_mem h]
  · simp only [Set.indicator_of_notMem h]

end counts

/-- Trivial cone, finite nonempty fiber (`x₁ + x₂ = 2`): `finite`. -/
example : (acceptMainExec !![(1 : ℤ), 1] ![2]).decision = .finite := by
  rw [(acceptMainExec_eq_fair ![2]).1, fairMainExec_decision_eq]
  have hc : Cone.fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
  exact (Main.mainExec_classify (A := !![(1 : ℤ), 1]) ![2]).unique (c' := .finite)
    ⟨Cone.fiber_finite hc, ⟨![1, 1], by rw [mem_fiber]; decide⟩⟩

/-- Trivial cone, empty fiber (`x₁ + x₂ = -1`): `empty`, and no restoration for any `n`. -/
example (n : ℕ) (ω : ℕ → Bool) :
    (acceptMainExec !![(1 : ℤ), 1] ![-1]).decision = .empty ∧
      manyRestore !![(1 : ℤ), 1] ![-1] n ω = 0 := by
  have hd : (acceptMainExec !![(1 : ℤ), 1] ![-1]).decision = .empty := by
    rw [(acceptMainExec_eq ![-1]).1]
    exact (resetMainExec_classify (A := !![(1 : ℤ), 1]) ![-1]).unique (c' := .empty)
      (Set.eq_empty_of_forall_notMem fun x hx => by
        rw [mem_fiber] at hx
        have := congrFun hx 0
        simp [Matrix.mulVec, dotProduct] at this
        omega)
  exact ⟨hd, manyRestore_of_ne_finite (by rw [hd]; decide) n ω⟩

/-- Nontrivial cone, empty fiber (`2 x₁ - 2 x₂ = 1`): `empty`, and no restoration for any `n`. -/
example (n : ℕ) (ω : ℕ → Bool) :
    (acceptMainExec !![(2 : ℤ), -2] ![1]).decision = .empty ∧
      manyRestore !![(2 : ℤ), -2] ![1] n ω = 0 := by
  have hd : (acceptMainExec !![(2 : ℤ), -2] ![1]).decision = .empty := by
    rw [(acceptMainExec_eq ![1]).1]
    exact (resetMainExec_classify (A := !![(2 : ℤ), -2]) ![1]).unique (c' := .empty)
      Main.fiber_two_neg_two_one
  exact ⟨hd, manyRestore_of_ne_finite (by rw [hd]; decide) n ω⟩

end Examples

end LinearFiber.ResetMany
