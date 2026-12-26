module

public import LinearFiber.Bounded

/-!
# Fixed tag-selecting slot programs and fixed-header dispatch

Connects the fixed per-slot preparation and trial programs (`Bounded.slotPrep`, `Bounded.slotTrial`,
`Bounded.slotCode`) with both `Bounded.standardFamily` and the fixed-header all-slots execution
`Bounded.fixedStandardExec`:

* Every slot `idx : Fin (Partition.maxBoxCount E)` has a single fixed branch code
  `Bounded.slotCode E idx` depending only on `E` and `idx` (neither on the right-hand side `h` nor
  on the shape of the box in the slot). Both mask preparation (`slotPrep E idx`) and trial execution
  (`slotTrial E idx`) read the tag written on `Bounded.stdOut E h` and select the shape dynamically.
* `standard_branch_runs` witnesses `Cost.Runs` of `(slotTrial E idx).prog` and
  `(slotPrep E idx).prog` directly on `Bounded.stdOut E h` for every active branch of
  `Bounded.standardFamily E`, with the selection cost already charged inside `Ready.work`,
  `Family.sampler.cost`, and `Bounded.bounded_standard_form`.
* `fixed_slot_runs` witnesses the same for every slot (active or inactive) of
  `Bounded.stdSlots E h` under the fixed-header all-slots execution `Bounded.fixedStandardExec E`
  (`Bounded.bounded_fixed_standard_form`), whose branch code list `Bounded.stdSlotCodes E` and
  header length `Padding.fieldLen (Partition.maxBoxCount E)` are completely independent of `h`.
-/

@[expose] public section

namespace LinearFiber.TrialTape

open LinearFiber.Cost LinearFiber.Arithmetic LinearFiber.TrialCost
open LinearFiber.Bounded (WW stdOut slotTrial slotPrep slotCode stdSlotCodes stdSlots
  slotReady slotReadyFull slotSel selConst outW slotTrial_spec slotTrial_rlinTime
  slotPrep_linTime shapeList_length_lt marked_stdOut slotReady_eq_some
  slotReady_none_iff_slotSel_none)

attribute [local instance] Bounded.neZero_add_right Family.Code.nz

variable {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)

/-- The trial of slot `idx` on a marked tape, as a procedure reading a prefix of the stream. -/
noncomputable def slotTrialOf (idx : Fin (Partition.maxBoxCount E)) {cs : List (Cell (WW E))}
    (hcs : Marked cs) : Trial (Fin m → ℕ) :=
  stageTrial (slotTrial E idx) (outW E) hcs

/-- **Empty slot.** If slot `idx` holds no box, its fixed trial program reads no bit and fails in
at most `selConst E * L + 1` steps. -/
theorem slotTrialOf_none (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (hr : slotReady E h idx = none) (ω : Stream) :
    (slotTrialOf E idx (marked_stdOut E h)).result ω = none ∧
    (slotTrialOf E idx (marked_stdOut E h)).used ω = 0 ∧
    (slotTrialOf E idx (marked_stdOut E h)).cost ω ≤
      selConst E * (stdOut E h).length + 1 := by
  have hs := slotTrial_spec E idx (marked_stdOut E h) (shapeList_length_lt E h)
  rw [(slotReady_none_iff_slotSel_none E h idx).1 hr] at hs
  obtain ⟨h1, h2, h3⟩ := hs ω
  refine ⟨by simp [slotTrialOf, stageTrial, h1], h2, ?_⟩
  show (slotTrial E idx).time _ ω + 1 ≤ _
  omega

/-- **Active slot.** If slot `idx` holds a prepared branch `r`, its fixed trial program on
`stdOut E h` agrees identically with `r.sample` in result, bits read, and cost. -/
theorem slotTrialOf_spec (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) {r : Family.Ready m}
    (hr : slotReady E h idx = some r) (ω : Stream) :
    (slotTrialOf E idx (marked_stdOut E h)).result ω = r.sample.result ω ∧
    (slotTrialOf E idx (marked_stdOut E h)).used ω = r.sample.used ω := by
  obtain ⟨S, l, hl, hmem, hTag, rfl⟩ := slotReady_eq_some E hr
  exact ⟨rfl, rfl⟩

/-- **Cost of selection plus trial.** On an active slot `idx` with shape `(S, l)`, the fixed trial
program costs at most `(selConst E + K_shape) * L + 1` steps (and unconditionally at most
`r.code.K * L + 1` steps, as charged in `Family.Ready.bounds`). -/
theorem slotTrialOf_cost_le (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    {r : Family.Ready m} (hr : slotReady E h idx = some r) (ω : Stream) :
    (slotTrialOf E idx (marked_stdOut E h)).cost ω ≤ r.code.K * (stdOut E h).length + 1 := by
  obtain ⟨S, l, hl, hmem, hTag, rfl⟩ := slotReady_eq_some E hr
  have ht := (slotTrial_rlinTime E idx (stdOut E h) ω (marked_stdOut E h)).1
  show (slotTrial E idx).time _ ω + 1 ≤ _
  exact Nat.add_le_add_right ht 1

/-- **Every prepared branch of `Bounded.standardFamily E` runs its fixed slot programs directly on
`stdOut E h`.** Both mask preparation `(slotPrep E idx).prog` and trial execution
`(slotTrial E idx).prog` depend only on `E` and `idx`, and their costs are included in the
expected-time bound of `Bounded.bounded_standard_form`. -/
theorem standard_branch_runs (h : Fin k → ℤ) {r : Family.Ready m}
    (hr : r ∈ (Bounded.standardFamily E).branches h) :
    ∃ idx : Fin (Partition.maxBoxCount E), slotReady E h idx = some r ∧
      r.code = slotCode E idx ∧ ∀ b ω,
      Runs (slotPrep E idx).prog ⟨rest (stdOut E h) [], [], b⟩ ω
        ⟨rest ((slotPrep E idx).out (stdOut E h)) [], [], (slotPrep E idx).bit (stdOut E h)⟩
        0 ((slotPrep E idx).time (stdOut E h)) ∧
      Runs (slotTrial E idx).prog ⟨rest (stdOut E h) [], [], b⟩ ω
        ⟨rest ((slotTrial E idx).out (stdOut E h) ω) [], [],
          (slotTrial E idx).bit (stdOut E h) ω⟩
        (r.sample.used ω) ((slotTrial E idx).time (stdOut E h) ω) ∧
      (slotTrialOf E idx (marked_stdOut E h)).result ω = r.sample.result ω ∧
      (slotTrialOf E idx (marked_stdOut E h)).cost ω ≤ r.code.K * (stdOut E h).length + 1 := by
  obtain ⟨idx, -, hidx⟩ := List.mem_filterMap.1 hr
  obtain ⟨S, l, hl, hmem, hTag, rfl⟩ := slotReady_eq_some E hidx
  refine ⟨idx, hidx, rfl, fun b ω => ⟨?_, ?_, rfl, slotTrialOf_cost_le E h idx hidx ω⟩⟩
  · exact (slotPrep E idx).runs (marked_stdOut E h) [] b ω
  · exact (slotTrial E idx).runs (marked_stdOut E h) [] b ω

/-- **Every slot of the fixed-header all-slots model `Bounded.stdSlots E h` runs its fixed
programs directly on `stdOut E h`.** The slot count `Partition.maxBoxCount E`, code list
`Bounded.stdSlotCodes E`, and header length `Padding.fieldLen (Partition.maxBoxCount E)` depend
only on `E`; inactive slots read zero bits and reject. -/
theorem fixed_slot_runs (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) (b : Bool)
    (ω : Stream) :
    let r := slotReadyFull E h idx
    r.code = slotCode E idx ∧
    Runs (slotPrep E idx).prog ⟨rest (stdOut E h) [], [], b⟩ ω
      ⟨rest ((slotPrep E idx).out (stdOut E h)) [], [], (slotPrep E idx).bit (stdOut E h)⟩
      0 ((slotPrep E idx).time (stdOut E h)) ∧
    Runs (slotTrial E idx).prog ⟨rest (stdOut E h) [], [], b⟩ ω
      ⟨rest ((slotTrial E idx).out (stdOut E h) ω) [], [],
        (slotTrial E idx).bit (stdOut E h) ω⟩
      (r.sample.used ω) ((slotTrial E idx).time (stdOut E h) ω) ∧
    (slotReady E h idx = none → r.sample.result ω = none ∧ r.sample.used ω = 0) := by
  intro r
  have hcode : r.code = slotCode E idx := Bounded.slotReadyFull_code E h idx
  have hused : (slotTrial E idx).used (stdOut E h) ω = r.sample.used ω := by
    simp only [r, slotReadyFull]
    split
    · rename_i r' hr'
      obtain ⟨S, l, hl, hmem, hTag, rfl⟩ := slotReady_eq_some E hr'
      rfl
    · rfl
  refine ⟨hcode, (slotPrep E idx).runs (marked_stdOut E h) [] b ω, ?_, fun hnone => ?_⟩
  · rw [← hused]
    exact (slotTrial E idx).runs (marked_stdOut E h) [] b ω
  · have hr' : r = Bounded.emptySlotReady E h idx
        ((slotReady_none_iff_slotSel_none E h idx).1 hnone) := by
      simp only [r, slotReadyFull]
      split
      · rename_i r' hr'
        rw [hnone] at hr'
        cases hr'
      · rfl
    rw [hr']
    have hspec := (Bounded.emptySlotReady E h idx
      ((slotReady_none_iff_slotSel_none E h idx).1 hnone)).sample_spec ω
    simp only [Bounded.emptySlotReady, Family.boxLen_emptyBox, takeBits, List.ofFn_zero,
      Family.decode_emptyBox] at hspec
    exact ⟨hspec.2, hspec.1⟩

end LinearFiber.TrialTape
