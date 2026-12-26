module

public import LinearFiber.TrialTape
import LinearFiber.Cone

/-!
# Slot-based trial family: uniformity, stopping, and expected linear time

Connects the fixed per-slot trial program `TrialTape.slotTrial E idx` (and its stream-level
specification `TrialTape.slotTrialOf_spec` and cost bound `TrialTape.slotTrialOf_cost_le`) to the
multi-box sampler and restart analysis, without modifying existing modules.

## Scope and model conventions

1. **Position-header dispatch with per-slot fixed trial programs (`slotSampler`, `slotExecution`)**:
   Preserves the existing position-header dispatch (`TrialCost.Family.header` / `pick` over the
   active branches `Bounded.stdBranches E h`), and replaces each active position's specification
   trial `r.sample` with the fixed slot trial `TrialTape.slotTrialOf E idx (Bounded.marked_stdOut E h)`.
   Every trial charges the actual tag-selection cost of `TrialTape.slotTrial E idx` on top of the
   box trial cost and the unary padding/setup cost.
2. **Same execution guarantees (`slotExecution_standard_form`)**:
   For the single execution `slotExecution E h`:
   - the deterministic phase runs `Bounded.stdProg E` in `Cost.Runs` with `0` random bits and
     exact step count `decideCost = Bounded.stdTime E h ≤ Bounded.stdConst E * inputLen h`,
     deciding emptiness without restarts when `fiber E h = ∅`;
   - when `fiber E h` is nonempty, every active branch runs `(TrialTape.slotTrial E idx).prog` in
     `Cost.Runs` on `Bounded.stdOut E h`, each output in `fiber E h` has single-trial mass
     `2⁻¹ ^ wordLen (Partition.partitionBoxes E h)`, the single-trial success probability has the
     fixed positive lower bound `Uniform.minSuccProb E`, restarts halt almost surely and produce
     the exact uniform distribution on `fiber E h`;
   - expected total time (preparation once plus restarts, with tag-selection cost charged on every
     trial) is `O_E(inputLen h)`, proved via `Trial.lintegral_restartSum_le` without assuming
     independence between per-trial cost and success.
3. **Copy/rewind convention**:
   As in `TrialCost.Family` and `Bounded`, every trial starts from the same prepared tape
   `Bounded.stdOut E h`, and the copy/rewind and unary-stack operations are accounted for in the
   cost model (`Ready.work` and `Cost.Unary`) rather than compiled into a single-tape physical
   copy.
4. **Distinction from a fully fixed-program sampler and bridge for fixed-header dispatch**:
   In `slotSampler`, the header length `slotHeader E h = fieldLen (stdBranches E h).length` and
   the position-to-slot table `activeEntries E h` still depend on `h`. Section
   `FixedHeaderBridge` exposes per-slot mass and uniform linear cost lemmas (`slotTrialOf_mass`,
   `slotTrialOf_mass_none`, `slotTrialOf_cost_le_uniform`) together with a generic execution and
   restart/uniformity/expected-time bridge (`executionOfSlotTrial`, `executionOfSlotTrial_spec`)
   so that a fixed-header trial over all `Partition.maxBoxCount E` slots can be connected to the
   same deterministic phase and expected-time guarantees.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace LinearFiber.SlotFamily

open LinearFiber.Cost LinearFiber.Cost.Unary LinearFiber.Arithmetic
open LinearFiber.TrialCost LinearFiber.TrialCost.Family
open LinearFiber.Bounded LinearFiber.TrialTape

variable {k m : ℕ}

/-! ## Active slot entries and position-header slot sampler -/

section SlotSampler

variable (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ)

/-- Active `(slot index, prepared branch)` pairs in slot order. -/
noncomputable def activeEntries : List (Fin (Partition.maxBoxCount E) × Ready m) :=
  (List.finRange (Partition.maxBoxCount E)).filterMap fun idx =>
    (slotReady E h idx).map fun r => (idx, r)

theorem activeEntries_map_snd : (activeEntries E h).map Prod.snd = stdBranches E h := by
  unfold activeEntries stdBranches
  rw [List.map_filterMap]
  refine List.filterMap_congr fun idx _ => ?_
  cases slotReady E h idx <;> rfl

theorem activeEntries_length : (activeEntries E h).length = (stdBranches E h).length := by
  rw [← activeEntries_map_snd E h, List.length_map]

theorem activeEntries_mem_slotReady {p : Fin (Partition.maxBoxCount E) × Ready m}
    (hp : p ∈ activeEntries E h) : slotReady E h p.1 = some p.2 := by
  unfold activeEntries at hp
  obtain ⟨idx, -, hmap⟩ := List.mem_filterMap.1 hp
  cases hr : slotReady E h idx with
  | none => simp [hr] at hmap
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq] at hmap
    rcases p with ⟨idx', r'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmap
    exact hr

theorem activeEntries_getElem?_map_snd (i : ℕ) :
    ((activeEntries E h)[i]?).map Prod.snd = (stdBranches E h)[i]? := by
  rw [← activeEntries_map_snd E h, List.getElem?_map]

theorem activeEntries_getElem?_slotReady {i : ℕ} {idx : Fin (Partition.maxBoxCount E)}
    {r : Ready m} (hi : (activeEntries E h)[i]? = some (idx, r)) :
    slotReady E h idx = some r := by
  have hmem : (idx, r) ∈ activeEntries E h := List.mem_of_getElem? hi
  exact activeEntries_mem_slotReady E h (p := (idx, r)) hmem

/-- Header bit length of the position-header dispatch on `activeEntries E h`. -/
noncomputable def slotHeader : ℕ := header (stdBranches E h)

/-- Select the `(slot, branch)` entry named by the position header, or `none` if out of range. -/
noncomputable def pickEntry (ω : Stream) : Option (Fin (Partition.maxBoxCount E) × Ready m) :=
  (activeEntries E h)[Padding.ofBits (takeBits ω (slotHeader E h))]?

theorem pickEntry_map_snd (ω : Stream) :
    (pickEntry E h ω).map Prod.snd = pick (stdBranches E h) ω :=
  activeEntries_getElem?_map_snd E h _

/-- Result of the selected branch using `TrialTape.slotTrialOf` on `stdOut E h`. -/
noncomputable def slotBranchResult (x : Stack) :
    Option (Fin (Partition.maxBoxCount E) × Ready m) → Stream → Option (Fin m → ℕ)
  | none, _ => none
  | some (idx, r), v =>
    if zeros (pad x (some r)) v then
      (slotTrialOf E idx (marked_stdOut E h)).result (shiftBits (pad x (some r)).length v)
    else none

/-- Random bits read by the selected branch using `TrialTape.slotTrialOf`. -/
noncomputable def slotBranchUsed (x : Stack) :
    Option (Fin (Partition.maxBoxCount E) × Ready m) → Stream → ℕ
  | none, _ => x.length
  | some (idx, r), v =>
    (pad x (some r)).length +
      (slotTrialOf E idx (marked_stdOut E h)).used (shiftBits (pad x (some r)).length v)

/-- Bit-operation time of the selected branch, charging the actual `slotTrialOf` cost
(which includes tag-based code selection on every trial). -/
noncomputable def slotBranchTime (x : Stack) :
    Option (Fin (Partition.maxBoxCount E) × Ready m) → Stream → ℕ
  | none, _ => drawTime x + 1
  | some (idx, r), v =>
    scanTime x r.marks + drawTime (pad x (some r)) +
      (slotTrialOf E idx (marked_stdOut E h)).cost (shiftBits (pad x (some r)).length v) + 1

/-- Total single-trial bit-operation time (unary setup + header dispatch + selected slot trial). -/
noncomputable def slotTrialTime (ω : Stream) : ℕ :=
  setupTime (stdBranches E h) + 2 * slotHeader E h +
    slotBranchTime E h (longest (stdBranches E h)) (pickEntry E h ω)
      (shiftBits (slotHeader E h) ω)

theorem slotBranchResult_eq_body (x : Stack) (ω : Stream) (v : Stream) :
    slotBranchResult E h x (pickEntry E h ω) v =
      body x (pick (stdBranches E h) ω) v := by
  rw [← pickEntry_map_snd E h ω]
  cases hp : pickEntry E h ω with
  | none => rfl
  | some p =>
    rcases p with ⟨idx, r⟩
    have hidx : slotReady E h idx = some r := activeEntries_getElem?_slotReady E h hp
    simp only [slotBranchResult, body, Option.map_some]
    rw [(slotTrialOf_spec E h idx hidx _).1]

theorem slotBranchUsed_eq_draws (x : Stack) (ω : Stream) (v : Stream) :
    slotBranchUsed E h x (pickEntry E h ω) v =
      draws x (pick (stdBranches E h) ω) v := by
  rw [← pickEntry_map_snd E h ω]
  cases hp : pickEntry E h ω with
  | none => rfl
  | some p =>
    rcases p with ⟨idx, r⟩
    have hidx : slotReady E h idx = some r := activeEntries_getElem?_slotReady E h hp
    simp only [slotBranchUsed, draws, Option.map_some]
    rw [(slotTrialOf_spec E h idx hidx _).2]

theorem slotTrial_spec_raw (ω : Stream) :
    slotHeader E h + slotBranchUsed E h (longest (stdBranches E h)) (pickEntry E h ω)
        (shiftBits (slotHeader E h) ω) =
      Padding.wordLen (Partition.partitionBoxes E h) ∧
    slotBranchResult E h (longest (stdBranches E h)) (pickEntry E h ω)
        (shiftBits (slotHeader E h) ω) =
      Padding.decode (Partition.partitionBoxes E h)
        (takeBits ω (Padding.wordLen (Partition.partitionBoxes E h))) := by
  rw [slotBranchUsed_eq_draws, slotBranchResult_eq_body, ← stdBranches_boxes E h]
  exact family_spec (stdBranches E h) ω

theorem slotTrialTime_congr (ω ω' : Stream)
    (heq : ∀ i < Padding.wordLen (Partition.partitionBoxes E h), ω i = ω' i) :
    slotTrialTime E h ω' = slotTrialTime E h ω := by
  have hw : Padding.wordLen (Partition.partitionBoxes E h) =
      slotHeader E h + (longest (stdBranches E h)).length := by
    rw [← stdBranches_boxes E h]
    simp [Padding.wordLen, Padding.headerLen, slotHeader, header, longest_length]
  rw [hw] at heq
  have hp : pickEntry E h ω' = pickEntry E h ω := by
    unfold pickEntry
    rw [Trial.takeBits_congr (ω := ω') (ω' := ω) (q := slotHeader E h)
      (fun i hi => (heq i (by omega)).symm)]
  unfold slotTrialTime
  rw [hp]
  cases ha : pickEntry E h ω with
  | none => rfl
  | some p =>
    rcases p with ⟨idx, r⟩
    have hidx : slotReady E h idx = some r := activeEntries_getElem?_slotReady E h ha
    have hpick : pick (stdBranches E h) ω = some r := by
      rw [← pickEntry_map_snd E h ω, ha]; rfl
    have hl := pick_le hpick
    simp only [slotBranchTime, pad_length, shiftBits_add_eq]
    congr 3
    refine ((slotTrialOf E idx (marked_stdOut E h)).determined _ _ ?_).2.2
    intro i hi
    rw [(slotTrialOf_spec E h idx hidx _).2, (r.sample_spec _).1] at hi
    unfold shiftBits
    apply heq
    omega

/-- **Position-header slot trial**: preserves the position-header dispatch of `Family.sampler`
on `stdBranches E h`, while executing the fixed program `TrialTape.slotTrial E idx` on
`stdOut E h` for every active slot `idx` and charging its actual selection + trial cost. -/
noncomputable def slotSampler : Trial (Fin m → ℕ) where
  result ω := slotBranchResult E h (longest (stdBranches E h)) (pickEntry E h ω)
    (shiftBits (slotHeader E h) ω)
  used ω := slotHeader E h + slotBranchUsed E h (longest (stdBranches E h)) (pickEntry E h ω)
    (shiftBits (slotHeader E h) ω)
  cost := slotTrialTime E h
  determined ω ω' heq := by
    rw [(slotTrial_spec_raw E h ω).1] at heq
    rw [(slotTrial_spec_raw E h ω').2, (slotTrial_spec_raw E h ω).2,
      (slotTrial_spec_raw E h ω').1, (slotTrial_spec_raw E h ω).1,
      Trial.takeBits_congr heq]
    exact ⟨rfl, rfl, slotTrialTime_congr E h ω ω' heq⟩

theorem slotSampler_spec (ω : Stream) :
    (slotSampler E h).used ω = Padding.wordLen (Partition.partitionBoxes E h) ∧
    (slotSampler E h).result ω =
      Padding.decode (Partition.partitionBoxes E h)
        (takeBits ω (Padding.wordLen (Partition.partitionBoxes E h))) :=
  slotTrial_spec_raw E h ω

/-- **Bit-level execution of the selected slot**: whenever the position header selects an active
entry `(idx, r)`, the fixed program `(TrialTape.slotTrial E idx).prog` (depending only on `E` and
`idx`) runs in `Cost.Runs` on `stdOut E h` with the remaining stream `v'`, reads `r.sample.used v'`
bits, returns the same result as `r.sample`, and its step count `+ 1` is charged directly inside
`(slotSampler E h).cost ω`. -/
theorem slotSampler_branch_runs (ω : Stream) {idx : Fin (Partition.maxBoxCount E)}
    {r : Ready m} (hp : pickEntry E h ω = some (idx, r)) (b : Bool) :
    let x := longest (stdBranches E h)
    let v := shiftBits (slotHeader E h) ω
    let v' := shiftBits (pad x (some r)).length v
    slotReady E h idx = some r ∧
      Runs (slotTrial E idx).prog ⟨rest (stdOut E h) [], [], b⟩ v'
        ⟨rest ((slotTrial E idx).out (stdOut E h) v') [], [],
          (slotTrial E idx).bit (stdOut E h) v'⟩
        (r.sample.used v') ((slotTrial E idx).time (stdOut E h) v') ∧
      (slotTrialOf E idx (marked_stdOut E h)).result v' = r.sample.result v' ∧
      (slotTrialOf E idx (marked_stdOut E h)).cost v' ≤
        r.code.K * (stdOut E h).length + 1 ∧
      (slotSampler E h).cost ω =
        setupTime (stdBranches E h) + 2 * slotHeader E h +
          (scanTime x r.marks + drawTime (pad x (some r)) +
            (slotTrialOf E idx (marked_stdOut E h)).cost v' + 1) := by
  intro x v v'
  have hidx := activeEntries_getElem?_slotReady E h hp
  refine ⟨hidx, ?_, (slotTrialOf_spec E h idx hidx v').1, slotTrialOf_cost_le E h idx hidx v', ?_⟩
  · have hrun := (slotTrial E idx).runs (marked_stdOut E h) [] b v'
    rwa [show (slotTrial E idx).used (stdOut E h) v' = r.sample.used v' from
      (slotTrialOf_spec E h idx hidx v').2] at hrun
  · show slotTrialTime E h ω = _
    unfold slotTrialTime
    rw [hp]
    rfl

end SlotSampler

/-! ## Per-trial linear cost bound including selection cost -/

section CostBounds

variable (E : Matrix (Fin k) (Fin m) ℤ)

/-- Linear length factor for `Bounded.stdOut E h`: `(stdOut E h).length ≤ stdLenConst E * inputLen h`. -/
noncomputable def stdLenConst : ℕ := 1 + Prepare.headroom E + (slotMargin E + 1)

theorem stdLenConst_pos : 0 < stdLenConst E := by
  unfold stdLenConst; omega

theorem length_stdOut_le (h : Fin k → ℤ) :
    (stdOut E h).length ≤ stdLenConst E * inputLen h := by
  rw [length_stdOut]
  have hL := one_le_inputLen h
  have haux := lin_aux (a := 0) (b := 1) (c := Prepare.headroom E + (slotMargin E + 1)) hL
  simp only [zero_add, one_mul] at haux
  calc inputLen h + Prepare.headroom E + (slotMargin E + 1)
      = inputLen h + (Prepare.headroom E + (slotMargin E + 1)) := by ring
    _ ≤ (1 + (Prepare.headroom E + (slotMargin E + 1))) * inputLen h := haux
    _ = stdLenConst E * inputLen h := by unfold stdLenConst; ring

/-- Per-cell constant for one trial of `slotSampler E h`, including the tag-selection cost
`TrialTape.selConst E`. Depends only on `E`. -/
noncomputable def slotPerCellConst : ℕ :=
  uniformTrialConst (poolMaxWeight (stdCodePool E)) (Partition.maxBoxCount E) + selConst E

/-- Per-input-bit constant for one trial of `slotSampler E h`. Depends only on `E`. -/
noncomputable def slotTrialCostConst : ℕ :=
  slotPerCellConst E * stdLenConst E

theorem slotSampler_cost_le_cells (h : Fin k → ℤ) (ω : Stream) :
    (slotSampler E h).cost ω ≤ slotPerCellConst E * (stdOut E h).length := by
  set rs := stdBranches E h
  set n := (stdOut E h).length
  have hn : 1 ≤ n := Prepare.one_le_length_of_marked (marked_stdOut E h)
  have hcs : ∀ r ∈ rs, r.cs.length ≤ n := fun r hr => by
    obtain ⟨idx, S, l, hl, hmem, hTag, rfl⟩ := mem_stdBranches E hr
    exact le_rfl
  have hlen : rs.length ≤ Partition.maxBoxCount E := (standardFamily E).branches_length_le h
  have hw : ∀ r ∈ rs, Ready.weight r.code ≤ poolMaxWeight (stdCodePool E) := fun r hr =>
    weight_le_poolMaxWeight ((standardFamily E).codes_mem h r hr)
  obtain ⟨ht, hl, hwt⟩ := setup_bound rs n hn hcs
  have hh := Nat.mul_le_mul_left (2 * header rs) hn
  have hbase : (slotSampler E h).cost ω ≤
      (12 * factor (rs.map Ready.code) + 2 * Padding.fieldLen (rs.map Ready.code).length + 6 +
        selConst E) * n := by
    change slotTrialTime E h ω ≤ _
    unfold slotTrialTime
    rw [List.length_map, ← show header rs = Padding.fieldLen rs.length from rfl]
    change setupTime rs + 2 * header rs +
      slotBranchTime E h (longest rs) (pickEntry E h ω) (shiftBits (header rs) ω) ≤ _
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 12]
    cases ha : pickEntry E h ω with
    | none =>
      rw [slotBranchTime, drawTime_eq]
      omega
    | some p =>
      rcases p with ⟨idx, r⟩
      have hidx : slotReady E h idx = some r := activeEntries_getElem?_slotReady E h ha
      have hpick : pick rs ω = some r := by
        rw [← pickEntry_map_snd E h ω, ha]; rfl
      have hm : r ∈ rs := List.mem_of_getElem? hpick
      have hcost := slotTrialOf_cost_le E h idx hidx
        (shiftBits (pad (longest rs) (some r)).length (shiftBits (header rs) ω))
      have hK_le : r.code.K ≤ Ready.weight r.code := by unfold Ready.weight; omega
      have hu : Ready.weight r.code * n ≤ factor (rs.map Ready.code) * n := hwt r hm
      have hKn : r.code.K * n ≤ factor (rs.map Ready.code) * n :=
        (Nat.mul_le_mul_right n hK_le).trans hu
      have hp := pick_le hpick
      have hd := pad_length (longest rs) r
      rw [slotBranchTime, drawTime_eq, (scan_spec _ _).2.2, Ready.marks_length, max_eq_left hp]
      have hcost' : (slotTrialOf E idx (marked_stdOut E h)).cost
          (shiftBits (pad (longest rs) (some r)).length (shiftBits (header rs) ω)) ≤
          r.code.K * n + 1 := hcost
      omega
  refine hbase.trans (Nat.mul_le_mul_right n ?_)
  have hf1 : factor (rs.map Ready.code) ≤
      factorBound (poolMaxWeight (stdCodePool E)) (rs.map Ready.code).length :=
    factor_le_factorBound fun c hc => by
      rcases List.mem_map.1 hc with ⟨r, hr, rfl⟩
      exact hw r hr
  have hf2 : factorBound (poolMaxWeight (stdCodePool E)) (rs.map Ready.code).length ≤
      factorBound (poolMaxWeight (stdCodePool E)) (Partition.maxBoxCount E) :=
    factorBound_mono _ (by simpa using hlen)
  have hfl : Padding.fieldLen (rs.map Ready.code).length ≤
      Padding.fieldLen (Partition.maxBoxCount E) := by
    rw [List.length_map]
    unfold Padding.fieldLen
    exact Nat.size_le_size (Nat.sub_le_sub_right hlen 1)
  unfold slotPerCellConst uniformTrialConst
  omega

/-- **Uniform single-trial linear cost bound** (including tag-selection cost on every trial). -/
theorem slotSampler_cost_le (h : Fin k → ℤ) (ω : Stream) :
    (slotSampler E h).cost ω ≤ slotTrialCostConst E * inputLen h := by
  calc (slotSampler E h).cost ω
      ≤ slotPerCellConst E * (stdOut E h).length := slotSampler_cost_le_cells E h ω
    _ ≤ slotPerCellConst E * (stdLenConst E * inputLen h) :=
        Nat.mul_le_mul_left _ (length_stdOut_le E h)
    _ = slotTrialCostConst E * inputLen h := by
        unfold slotTrialCostConst; ring

end CostBounds

/-! ## Combined execution: mass, acceptance bound, stopping, uniformity, expected linear time -/

section SlotExecution

variable (E : Matrix (Fin k) (Fin m) ℤ)

/-- **Combined execution using `TrialTape.slotTrialOf` for every active branch.**
Empty fibers are decided deterministically in `Bounded.stdProg E` (zero random bits, zero
sampling cost). Nonempty fibers restart `slotSampler E h` on fresh independent fair bits. -/
noncomputable def slotExecution (h : Fin k → ℤ) : Execution (Fin m → ℕ) :=
  if (stdBranches E h).isEmpty then
    { decision := .empty
      decideCost := stdTime E h
      sample := fun _ => none
      sampleCost := fun _ => 0
      bitsRead := fun _ => 0 }
  else
    Execution.ofTrial .finite (stdTime E h) (slotSampler E h)

theorem slotExecution_of_nil {h : Fin k → ℤ} (hnil : stdBranches E h = []) :
    slotExecution E h =
      { decision := .empty
        decideCost := stdTime E h
        sample := fun _ => none
        sampleCost := fun _ => 0
        bitsRead := fun _ => 0 } := by
  simp [slotExecution, hnil]

theorem slotExecution_of_ne_nil {h : Fin k → ℤ} (hne : stdBranches E h ≠ []) :
    slotExecution E h = Execution.ofTrial .finite (stdTime E h) (slotSampler E h) := by
  cases hbr : stdBranches E h with
  | nil => exact absurd hbr hne
  | cons r rs => simp [slotExecution, hbr]

@[simp] theorem slotExecution_decideCost (h : Fin k → ℤ) :
    (slotExecution E h).decideCost = stdTime E h := by
  cases hbr : stdBranches E h <;> simp [slotExecution, hbr, Execution.ofTrial]

theorem slotExecution_decision_eq_empty_iff (h : Fin k → ℤ) :
    (slotExecution E h).decision = .empty ↔ Partition.partitionBoxes E h = [] := by
  rw [← stdBranches_boxes E h]
  cases hbr : stdBranches E h <;> simp [slotExecution, hbr, Execution.ofTrial]

theorem slotExecution_bit (h : Fin k → ℤ) :
    decide ((slotExecution E h).decision ≠ .empty) =
      decide (Partition.partitionBoxes E h ≠ []) := by
  simp only [ne_eq, slotExecution_decision_eq_empty_iff]

/-- Deterministic classification correctness of `slotExecution E h`. -/
theorem slotExecution_classify {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h)) :
    ClassifiesAs (fiber E h) (slotExecution E h).decision := by
  have hrep := Partition.partitionBoxes_represents hb
  have hret := Partition.partitionBoxes_retained hb
  cases hbr : stdBranches E h with
  | nil =>
    rw [slotExecution_of_nil E hbr]
    change fiber E h = ∅
    have hpb : Partition.partitionBoxes E h = [] := by rw [← stdBranches_boxes E h, hbr]; rfl
    exact (Partition.partitionBoxes_eq_nil_iff hb).2 hpb
  | cons r rs =>
    rw [slotExecution_of_ne_nil E (by simp [hbr])]
    change (fiber E h).Finite ∧ (fiber E h).Nonempty
    refine ⟨hrep.finite, ?_⟩
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    have hpb : Partition.partitionBoxes E h = [] := (Partition.partitionBoxes_eq_nil_iff hb).1 hemp
    rw [← stdBranches_boxes E h, hbr] at hpb
    simp at hpb

/-- Emptiness is decided deterministically in `stdProg E`. -/
theorem slotExecution_decision_empty_iff {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h)) :
    (slotExecution E h).decision = .empty ↔ fiber E h = ∅ := by
  rw [slotExecution_decision_eq_empty_iff, Partition.partitionBoxes_eq_nil_iff hb]

open Classical in
/-- **Single-trial output mass** for `slotSampler E h`: every point in `fiber E h` has exact
probability `2⁻¹ ^ q`, and every point outside `fiber E h` has probability `0`. -/
theorem slotSampler_mass_some {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    (x : Fin m → ℕ) :
    fairBits {ω | (slotSampler E h).result ω = some x} =
      if x ∈ fiber E h then
        (2⁻¹ : ℝ≥0∞) ^ Padding.wordLen (Partition.partitionBoxes E h)
      else 0 :=
  Uniform.partition_fairBits_result_eq_some hb (fun ω => (slotSampler_spec E h ω).2) x

/-- **Single-trial success probability**: `p = |F_E(h)| * 2⁻¹ ^ q`. -/
theorem slotSampler_succProb {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h)) :
    (slotSampler E h).succProb =
      ((fiber E h).ncard : ℝ≥0∞) *
        (2⁻¹ : ℝ≥0∞) ^ Padding.wordLen (Partition.partitionBoxes E h) :=
  Uniform.partition_succProb_eq hb (fun ω => (slotSampler_spec E h ω).2)

/-- **Uniform positive lower bound on acceptance**: `Uniform.minSuccProb E ≤ p` for every bounded
nonempty fiber `fiber E h`, where `Uniform.minSuccProb E > 0` depends only on `E`. -/
theorem slotSampler_succProb_ge {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    (hne : (fiber E h).Nonempty) :
    ENNReal.ofReal (Uniform.minSuccProb E) ≤ (slotSampler E h).succProb :=
  Uniform.partition_minSuccProb_le hb hne (fun ω => (slotSampler_spec E h ω).2)

/-- **Exact uniform output** of `slotExecution E h` on every bounded nonempty fiber. -/
theorem slotExecution_uniform {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    (hne : (fiber E h).Nonempty) :
    UniformOutput fairBits (slotExecution E h).sample (fiber E h) := by
  have hne_br : stdBranches E h ≠ [] := by
    intro h0
    have hpb : Partition.partitionBoxes E h = [] := by rw [← stdBranches_boxes E h, h0]; rfl
    exact hne.ne_empty ((Partition.partitionBoxes_eq_nil_iff hb).2 hpb)
  rw [slotExecution_of_ne_nil E hne_br]
  exact Uniform.partition_uniformOutput hb (fun ω => (slotSampler_spec E h ω).2)

/-- **Almost sure termination** of `slotExecution E h` on every bounded nonempty fiber. -/
theorem slotExecution_halts {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    (hne : (fiber E h).Nonempty) :
    fairBits {ω | (slotExecution E h).sample ω = none} = 0 := by
  have hne_br : stdBranches E h ≠ [] := by
    intro h0
    have hpb : Partition.partitionBoxes E h = [] := by rw [← stdBranches_boxes E h, h0]; rfl
    exact hne.ne_empty ((Partition.partitionBoxes_eq_nil_iff hb).2 hpb)
  rw [slotExecution_of_ne_nil E hne_br]
  exact Uniform.partition_halts hb hne (fun ω => (slotSampler_spec E h ω).2)

/-- Fixed constant for the expected sampling cost of `slotExecution E h`. -/
noncomputable def slotSampleCostConst : ℕ :=
  Uniform.trialFactor E * slotTrialCostConst E

/-- Fixed constant for the expected total time (preparation once + sampling) of `slotExecution E h`. -/
noncomputable def slotTotalTimeConst : ℕ :=
  stdConst E + slotSampleCostConst E

/-- **Expected linear sampling time**, charging tag-selection cost on every trial, without assuming
independence between per-trial cost and success (`Trial.lintegral_restartSum_le`). -/
theorem slotExecution_sampleCost_linear {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    (hne : (fiber E h).Nonempty) :
    ∫⁻ ω, (slotExecution E h).sampleCost ω ∂fairBits ≤
      ((slotSampleCostConst E * inputLen h : ℕ) : ℝ≥0∞) := by
  have hne_br : stdBranches E h ≠ [] := by
    intro h0
    have hpb : Partition.partitionBoxes E h = [] := by rw [← stdBranches_boxes E h, h0]; rfl
    exact hne.ne_empty ((Partition.partitionBoxes_eq_nil_iff hb).2 hpb)
  rw [slotExecution_of_ne_nil E hne_br]
  dsimp only [Execution.ofTrial]
  have hbound := Uniform.partition_lintegral_totalCost_le_nat hb hne
    (fun ω => (slotSampler_spec E h ω).2) (slotSampler_cost_le E h)
  simpa [slotSampleCostConst, Nat.mul_assoc] using hbound

/-- **Expected linear total time** (deterministic preparation once + sampling restarts) for every
bounded fiber `fiber E h`, empty or nonempty. -/
theorem slotExecution_totalTime_linear {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h)) :
    ∫⁻ ω, totalTime (slotExecution E h) ω ∂fairBits ≤
      ((slotTotalTimeConst E * inputLen h : ℕ) : ℝ≥0∞) := by
  by_cases hne : (fiber E h).Nonempty
  · have h1 := lintegral_totalTime_le (slotExecution E h)
      (slotExecution_sampleCost_linear E hb hne)
    refine h1.trans ?_
    have hp : ((slotExecution E h).decideCost : ℝ≥0∞) ≤
        ((stdConst E * inputLen h : ℕ) : ℝ≥0∞) := by
      rw [slotExecution_decideCost]
      exact_mod_cast stdTime_le_stdConst E h
    calc ((slotExecution E h).decideCost : ℝ≥0∞) +
          ((slotSampleCostConst E * inputLen h : ℕ) : ℝ≥0∞)
        ≤ ((stdConst E * inputLen h : ℕ) : ℝ≥0∞) +
          ((slotSampleCostConst E * inputLen h : ℕ) : ℝ≥0∞) :=
          add_le_add_left hp _
      _ = ((slotTotalTimeConst E * inputLen h : ℕ) : ℝ≥0∞) := by
          rw [slotTotalTimeConst, Nat.add_mul, Nat.cast_add]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hnil : stdBranches E h = [] := by
      have hpb := (Partition.partitionBoxes_eq_nil_iff hb).1 hne
      rw [← stdBranches_boxes E h] at hpb
      exact List.map_eq_nil_iff.1 hpb
    have htot : ∀ ω, totalTime (slotExecution E h) ω = (stdTime E h : ℝ≥0∞) := fun ω => by
      simp [slotExecution_of_nil E hnil, totalTime]
    simp_rw [htot]
    rw [lintegral_const, measure_univ, mul_one]
    have hle : stdTime E h ≤ slotTotalTimeConst E * inputLen h :=
      (stdTime_le_stdConst E h).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    exact_mod_cast hle

open Classical in
/-- **Main packaged theorem for the position-header slot execution.**
For a fixed integer matrix `E`, there are constants `C_prep`, `C_time`, and `p_E > 0` depending
only on `E` such that for every `h` with `relax E h` bounded, the single execution
`e := slotExecution E h` satisfies:
1. deterministic phase runs `Bounded.stdProg E` in `Cost.Runs` with `0` random bits and
   `decideCost ≤ C_prep * inputLen h`, leaving `stdOut E h` and the emptiness bit;
2. every active branch is run by the fixed program `(TrialTape.slotTrial E idx).prog` on
   `stdOut E h`, with tag-selection cost charged in every trial;
3. classifies `fiber E h` correctly, deciding emptiness in the deterministic phase (`sampleCost = 0`
   when empty);
4. when `fiber E h` is nonempty: each output has single-trial mass `2⁻¹ ^ q`, acceptance
   probability satisfies `p_E ≤ (slotSampler E h).succProb`, restarts produce the exact uniform
   distribution on `fiber E h` and halt almost surely;
5. expected total time (preparation once plus restarts, with selection cost on every trial) is at
   most `C_time * inputLen h`, without assuming independence between cost and success. -/
theorem slotExecution_standard_form :
    ∃ (C_prep C_time : ℕ) (p_E : ℝ), 0 < p_E ∧
      ∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) →
        let e := slotExecution E h
        (∀ ω, Runs (stdProg E) (prepInput E h) ω
            ⟨rest (stdOut E h) [], [], decide (e.decision ≠ .empty)⟩ 0 e.decideCost) ∧
          e.decideCost ≤ C_prep * inputLen h ∧
          (∀ ω idx r b, pickEntry E h ω = some (idx, r) →
            Runs (slotTrial E idx).prog ⟨rest (stdOut E h) [], [], b⟩
              (shiftBits (pad (longest (stdBranches E h)) (some r)).length
                (shiftBits (slotHeader E h) ω))
              ⟨rest ((slotTrial E idx).out (stdOut E h)
                (shiftBits (pad (longest (stdBranches E h)) (some r)).length
                  (shiftBits (slotHeader E h) ω))) [], [],
                (slotTrial E idx).bit (stdOut E h)
                  (shiftBits (pad (longest (stdBranches E h)) (some r)).length
                    (shiftBits (slotHeader E h) ω))⟩
              (r.sample.used (shiftBits (pad (longest (stdBranches E h)) (some r)).length
                (shiftBits (slotHeader E h) ω)))
              ((slotTrial E idx).time (stdOut E h)
                (shiftBits (pad (longest (stdBranches E h)) (some r)).length
                  (shiftBits (slotHeader E h) ω)))) ∧
          ClassifiesAs (fiber E h) e.decision ∧
          (e.decision = .empty ↔ fiber E h = ∅) ∧
          ((fiber E h).Nonempty →
            (∀ x, fairBits {ω | (slotSampler E h).result ω = some x} =
              if x ∈ fiber E h then
                (2⁻¹ : ℝ≥0∞) ^ Padding.wordLen (Partition.partitionBoxes E h)
              else 0) ∧
            ENNReal.ofReal p_E ≤ (slotSampler E h).succProb ∧
            UniformOutput fairBits e.sample (fiber E h) ∧
            fairBits {ω | e.sample ω = none} = 0) ∧
          ∫⁻ ω, totalTime e ω ∂fairBits ≤ ((C_time * inputLen h : ℕ) : ℝ≥0∞) := by
  refine ⟨stdConst E, slotTotalTimeConst E, Uniform.minSuccProb E, Uniform.minSuccProb_pos E,
    fun h hb => ?_⟩
  intro e
  refine ⟨fun ω => ?_, ?_, fun ω idx r b hp => (slotSampler_branch_runs E h ω hp b).2.1,
    slotExecution_classify E hb, slotExecution_decision_empty_iff E hb,
    fun hne => ⟨slotSampler_mass_some E hb, slotSampler_succProb_ge E hb hne,
      slotExecution_uniform E hb hne, slotExecution_halts E hb hne⟩,
    slotExecution_totalTime_linear E hb⟩
  · rw [slotExecution_bit, slotExecution_decideCost]
    exact stdProg_runs E h ω
  · rw [slotExecution_decideCost]
    exact stdTime_le_stdConst E h

end SlotExecution

/-! ## Branch-level mass, cost, and restart bridge for fixed-header dispatch -/

section FixedHeaderBridge

variable (E : Matrix (Fin k) (Fin m) ℤ)

/-- Maximum code linear-time constant `Code.K` across `Bounded.stdCodePool E`. -/
noncomputable def maxSlotCodeK : ℕ :=
  ((stdCodePool E).map Code.K).foldr max 0

private theorem le_foldr_max_nat {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact le_max_left _ _
    · exact (ih ha').trans (le_max_right _ _)

theorem code_K_le_maxSlotCodeK {c : Code m} (hc : c ∈ stdCodePool E) :
    c.K ≤ maxSlotCodeK E :=
  le_foldr_max_nat (List.mem_map_of_mem hc)

/-- Uniform per-slot linear cost constant (in `inputLen h`) covering BOTH active and empty slots. -/
noncomputable def slotBranchCostConst : ℕ :=
  (selConst E + maxSlotCodeK E + 1) * stdLenConst E

/-- **Uniform per-slot cost bound** for `TrialTape.slotTrialOf` across every slot `idx` (active
or empty), every right-hand side `h`, and every stream `ω`. -/
theorem slotTrialOf_cost_le_uniform (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (ω : Stream) :
    (slotTrialOf E idx (marked_stdOut E h)).cost ω ≤ slotBranchCostConst E * inputLen h := by
  have h1 : 1 ≤ (stdOut E h).length := Prepare.one_le_length_of_marked (marked_stdOut E h)
  have hcell : (slotTrialOf E idx (marked_stdOut E h)).cost ω ≤
      (selConst E + maxSlotCodeK E + 1) * (stdOut E h).length := by
    cases hr : slotReady E h idx with
    | none =>
      have hnone := (slotTrialOf_none E h idx hr ω).2.2
      nlinarith
    | some r =>
      have hact := slotTrialOf_cost_le E h idx hr ω
      have hmem : r ∈ stdBranches E h := List.mem_filterMap.2 ⟨idx, List.mem_finRange _, hr⟩
      have hK : r.code.K ≤ maxSlotCodeK E :=
        code_K_le_maxSlotCodeK E ((standardFamily E).codes_mem h r hmem)
      nlinarith
  calc (slotTrialOf E idx (marked_stdOut E h)).cost ω
      ≤ (selConst E + maxSlotCodeK E + 1) * (stdOut E h).length := hcell
    _ ≤ (selConst E + maxSlotCodeK E + 1) * (stdLenConst E * inputLen h) :=
        Nat.mul_le_mul_left _ (length_stdOut_le E h)
    _ = slotBranchCostConst E * inputLen h := by unfold slotBranchCostConst; ring

/-- Per-slot used bits and result in terms of the slot's box `r.box`. -/
theorem slotTrialOf_used_and_result (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    {r : Ready m} (hr : slotReady E h idx = some r) (ω : Stream) :
    (slotTrialOf E idx (marked_stdOut E h)).used ω = Padding.boxLen r.box ∧
    (slotTrialOf E idx (marked_stdOut E h)).result ω =
      Padding.decode [r.box] (takeBits ω (Padding.boxLen r.box)) := by
  have hsp := slotTrialOf_spec E h idx hr ω
  exact ⟨hsp.2.trans (r.sample_spec ω).1, hsp.1.trans (r.sample_spec ω).2⟩

open Classical in
/-- **Per-slot output mass (active slot)**: if `slotReady E h idx = some r` and `r.box` is
injective on valid tuples (in particular for any bounded `relax E h`), then one run of
`slotTrialOf E idx` produces each `x ∈ r.box.image` with exact probability `2⁻¹ ^ boxLen r.box`,
and `0` outside `r.box.image`. -/
theorem slotTrialOf_mass {h : Fin k → ℤ} {idx : Fin (Partition.maxBoxCount E)} {r : Ready m}
    (hr : slotReady E h idx = some r)
    (hinj : Set.InjOn r.box.out r.box.validTuples) (x : Fin m → ℕ) :
    fairBits {ω | (slotTrialOf E idx (marked_stdOut E h)).result ω = some x} =
      if x ∈ r.box.image then (2⁻¹ : ℝ≥0∞) ^ Padding.boxLen r.box else 0 := by
  have hrep : Box.Represents [r.box] r.box.image := by
    refine ⟨?_, List.pairwise_singleton _ _, by simp⟩
    intro B hB
    simp only [List.mem_singleton] at hB
    exact hB ▸ hinj
  have hwl : Padding.wordLen [r.box] = Padding.boxLen r.box := by
    simp [Padding.wordLen, Padding.headerLen, Padding.payloadLen]
  have hT : ∀ ω, (slotTrialOf E idx (marked_stdOut E h)).result ω =
      Padding.decode [r.box] (takeBits ω (Padding.wordLen [r.box])) := fun ω => by
    rw [hwl]
    exact (slotTrialOf_used_and_result E h idx hr ω).2
  simpa [hwl] using Uniform.fairBits_result_eq_some hrep hT x

open Classical in
/-- **Per-slot output mass (active slot, bounded fiber)**: specializes `slotTrialOf_mass` using
the injectivity already guaranteed by `Partition.partitionBoxes_represents`. -/
theorem slotTrialOf_mass_bounded {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    {idx : Fin (Partition.maxBoxCount E)} {r : Ready m} (hr : slotReady E h idx = some r)
    (x : Fin m → ℕ) :
    fairBits {ω | (slotTrialOf E idx (marked_stdOut E h)).result ω = some x} =
      if x ∈ r.box.image then (2⁻¹ : ℝ≥0∞) ^ Padding.boxLen r.box else 0 := by
  have hmem : r.box ∈ Partition.partitionBoxes E h := by
    rw [← stdBranches_boxes E h]
    exact List.mem_map_of_mem (List.mem_filterMap.2 ⟨idx, List.mem_finRange _, hr⟩)
  exact slotTrialOf_mass E hr ((Partition.partitionBoxes_represents hb).injOn r.box hmem) x

/-- **Per-slot output mass (empty slot)**: an inactive slot produces no output and has zero
success probability. -/
theorem slotTrialOf_mass_none (h : Fin k → ℤ) {idx : Fin (Partition.maxBoxCount E)}
    (hr : slotReady E h idx = none) :
    (∀ x, fairBits {ω | (slotTrialOf E idx (marked_stdOut E h)).result ω = some x} = 0) ∧
    (slotTrialOf E idx (marked_stdOut E h)).succProb = 0 := by
  refine ⟨fun x => ?_, ?_⟩
  · have hemp : {ω | (slotTrialOf E idx (marked_stdOut E h)).result ω = some x} = ∅ := by
      ext ω
      simp [(slotTrialOf_none E h idx hr ω).1]
    simp [hemp]
  · unfold Trial.succProb
    have hemp : {ω | (slotTrialOf E idx (marked_stdOut E h)).result ω ≠ none} = ∅ := by
      ext ω
      simp [(slotTrialOf_none E h idx hr ω).1]
    simp [hemp]

/-- **Generic execution wrapper for any slot-based trial** (such as a fixed-header trial over all
`Partition.maxBoxCount E` slots): uses `Bounded.stdProg E` / `stdTime E h` for the deterministic
phase, returns `.empty` with zero sampling cost when `Partition.partitionBoxes E h = []`, and
otherwise restarts `T` on fresh fair bits. -/
noncomputable def executionOfSlotTrial (h : Fin k → ℤ) (T : Trial (Fin m → ℕ)) :
    Execution (Fin m → ℕ) :=
  if (stdBranches E h).isEmpty then
    { decision := .empty
      decideCost := stdTime E h
      sample := fun _ => none
      sampleCost := fun _ => 0
      bitsRead := fun _ => 0 }
  else
    Execution.ofTrial .finite (stdTime E h) T

@[simp] theorem executionOfSlotTrial_decideCost (h : Fin k → ℤ) (T : Trial (Fin m → ℕ)) :
    (executionOfSlotTrial E h T).decideCost = stdTime E h := by
  cases hbr : stdBranches E h <;> simp [executionOfSlotTrial, hbr, Execution.ofTrial]

theorem executionOfSlotTrial_decision_eq_empty_iff (h : Fin k → ℤ) (T : Trial (Fin m → ℕ)) :
    (executionOfSlotTrial E h T).decision = .empty ↔ Partition.partitionBoxes E h = [] := by
  rw [← stdBranches_boxes E h]
  cases hbr : stdBranches E h <;> simp [executionOfSlotTrial, hbr, Execution.ofTrial]

open Classical in
/-- **Restart, uniformity, stopping, and expected-time bridge for a fixed-header trial `T`.**
Given any `T : Trial (Fin m → ℕ)` for a bounded fiber `fiber E h` whose single-trial output mass
is uniform `c` on `fiber E h` (with `0 < c < ⊤`), success probability is `|F_E(h)| * c ≥ p₀ > 0`,
and expected single-trial cost is at most `K` (without assuming independence between `T.cost` and
success), `executionOfSlotTrial E h T` satisfies:
1. deterministic phase runs `stdProg E` with `decideCost = stdTime E h ≤ stdConst E * inputLen h`;
2. classifies `fiber E h` correctly;
3. when `fiber E h` is nonempty: exact uniform output, almost sure stopping, expected sampling
   cost `≤ ⌈p₀⁻¹⌉₊ * K`, and expected total time `≤ stdTime E h + ⌈p₀⁻¹⌉₊ * K` (preparation
   counted once). -/
theorem executionOfSlotTrial_spec {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    (T : Trial (Fin m → ℕ)) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hmass : ∀ x, fairBits {ω | T.result ω = some x} = if x ∈ fiber E h then c else 0)
    (hsucc : T.succProb = ((fiber E h).ncard : ℝ≥0∞) * c)
    {p₀ : ℝ} (hp0 : 0 < p₀) (hp : (fiber E h).Nonempty → ENNReal.ofReal p₀ ≤ T.succProb)
    {K : ℝ≥0∞} (hK : ∫⁻ ω, (T.cost ω : ℝ≥0∞) ∂fairBits ≤ K) :
    let e := executionOfSlotTrial E h T
    (∀ ω, Runs (stdProg E) (prepInput E h) ω
        ⟨rest (stdOut E h) [], [], decide (e.decision ≠ .empty)⟩ 0 e.decideCost) ∧
      ClassifiesAs (fiber E h) e.decision ∧
      (e.decision = .empty ↔ fiber E h = ∅) ∧
      ((fiber E h).Nonempty →
        UniformOutput fairBits e.sample (fiber E h) ∧
        fairBits {ω | e.sample ω = none} = 0 ∧
        ∫⁻ ω, e.sampleCost ω ∂fairBits ≤ (⌈p₀⁻¹⌉₊ : ℝ≥0∞) * K ∧
        ∫⁻ ω, totalTime e ω ∂fairBits ≤ (stdTime E h : ℝ≥0∞) + (⌈p₀⁻¹⌉₊ : ℝ≥0∞) * K) := by
  intro e
  have hbit : decide (e.decision ≠ .empty) = decide (Partition.partitionBoxes E h ≠ []) := by
    simp only [ne_eq, e, executionOfSlotTrial_decision_eq_empty_iff]
  have hclass : ClassifiesAs (fiber E h) e.decision := by
    have hrep := Partition.partitionBoxes_represents hb
    cases hbr : stdBranches E h with
    | nil =>
      simp only [e, executionOfSlotTrial, hbr, List.isEmpty_nil, ↓reduceIte, ClassifiesAs]
      have hpb : Partition.partitionBoxes E h = [] := by rw [← stdBranches_boxes E h, hbr]; rfl
      exact (Partition.partitionBoxes_eq_nil_iff hb).2 hpb
    | cons r rs =>
      simp only [e, executionOfSlotTrial, hbr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        Execution.ofTrial, ClassifiesAs]
      refine ⟨hrep.finite, ?_⟩
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      have hpb := (Partition.partitionBoxes_eq_nil_iff hb).1 hemp
      rw [← stdBranches_boxes E h, hbr] at hpb
      simp at hpb
  refine ⟨fun ω => ?_, hclass,
    (executionOfSlotTrial_decision_eq_empty_iff E h T).trans
      (Partition.partitionBoxes_eq_nil_iff hb).symm,
    fun hne => ?_⟩
  · rw [hbit, executionOfSlotTrial_decideCost]
    exact stdProg_runs E h ω
  · have hne_br : stdBranches E h ≠ [] := by
      intro h0
      have hpb : Partition.partitionBoxes E h = [] := by rw [← stdBranches_boxes E h, h0]; rfl
      exact hne.ne_empty ((Partition.partitionBoxes_eq_nil_iff hb).2 hpb)
    have he : e = Execution.ofTrial .finite (stdTime E h) T := by
      cases hbr : stdBranches E h with
      | nil => exact absurd hbr hne_br
      | cons r rs => simp [e, executionOfSlotTrial, hbr]
    have hp_ne : T.succProb ≠ 0 := by
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal p₀ := ENNReal.ofReal_pos.2 hp0
      exact (lt_of_lt_of_le hpos (hp hne)).ne'
    have hsamp : ∫⁻ ω, e.sampleCost ω ∂fairBits ≤ (⌈p₀⁻¹⌉₊ : ℝ≥0∞) * K := by
      rw [he]
      dsimp only [Execution.ofTrial]
      have h1 : ∫⁻ ω, T.totalCost ω ∂fairBits ≤ K / ENNReal.ofReal p₀ :=
        T.lintegral_restartSum_le (T.determined_cost.comp _).measurable hK (hp hne)
      refine h1.trans ?_
      rw [div_eq_mul_inv, mul_comm, ← ENNReal.ofReal_inv_of_pos hp0]
      refine mul_le_mul_left ?_ K
      have hle := ENNReal.ofReal_le_ofReal (Nat.le_ceil p₀⁻¹)
      simpa using hle
    refine ⟨?_, ?_, hsamp, ?_⟩
    · rw [he]
      exact T.ofTrial_uniform .finite (stdTime E h) hmass hsucc hc0 hct
    · rw [he]
      exact T.ofTrial_halts .finite (stdTime E h) hp_ne
    · have htot := lintegral_totalTime_le e hsamp
      rwa [executionOfSlotTrial_decideCost] at htot

end FixedHeaderBridge

/-! ## Boundary examples -/

section Examples

/-- Empty fiber (`x₀ + x₁ = -1`): handled deterministically in `stdProg E` with zero sampling
cost, zero bits read, and total time equal to `stdTime`. -/
example :
    let E : Matrix (Fin 1) (Fin 2) ℤ := !![1, 1]
    let h : Fin 1 → ℤ := ![-1]
    (slotExecution E h).decision = .empty ∧
      (∀ ω, (slotExecution E h).sampleCost ω = 0) ∧
      (∀ ω, totalTime (slotExecution E h) ω = (stdTime E h : ℝ≥0∞)) := by
  intro E h
  have hb : Bornology.IsBounded (relax E h) := Cone.isBounded_relax (by decide +kernel)
  have hemp : fiber E h = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false, mem_fiber, E, h]
    intro hx
    have h0 := congrFun hx 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    omega
  have hdec : (slotExecution E h).decision = .empty :=
    (slotExecution_decision_empty_iff E hb).2 hemp
  have hnil : stdBranches E h = [] := by
    have hpb := (Partition.partitionBoxes_eq_nil_iff hb).1 hemp
    rw [← stdBranches_boxes E h] at hpb
    exact List.map_eq_nil_iff.1 hpb
  exact ⟨hdec, fun ω => by simp [slotExecution_of_nil E hnil],
    fun ω => by simp [slotExecution_of_nil E hnil, totalTime]⟩

/-- Zero-dimensional fiber (`m = 0`, `E = 0`, `h = ![0]`): `fiber E h = {Fin.elim0}`, positive
acceptance lower bound `1 / 2`, exact uniform output, and almost sure stopping. -/
example :
    let E : Matrix (Fin 1) (Fin 0) ℤ := 0
    let h : Fin 1 → ℤ := ![0]
    Uniform.minSuccProb E = 2⁻¹ ∧
      ENNReal.ofReal (2⁻¹ : ℝ) ≤ (slotSampler E h).succProb ∧
      UniformOutput fairBits (slotExecution E h).sample (fiber E h) ∧
      fairBits {ω | (slotExecution E h).sample ω = none} = 0 := by
  intro E h
  have hdim : Branches.kernelDim E = 0 := Nat.eq_zero_of_le_zero (Partition.kernelDim_le E)
  have hb : Bornology.IsBounded (relax E h) :=
    (Bornology.isBounded_singleton (x := (Fin.elim0 : Fin 0 → ℝ))).subset
      fun x _ => Set.mem_singleton_iff.2 (Subsingleton.elim x _)
  have hne : (fiber E h).Nonempty :=
    ⟨Fin.elim0, by funext i; fin_cases i; simp [E, h, Matrix.mulVec, dotProduct]⟩
  have hmin : Uniform.minSuccProb E = 2⁻¹ :=
    Uniform.minSuccProb_eq_half_of_kernelDim_zero hdim
  refine ⟨hmin, ?_, slotExecution_uniform E hb hne, slotExecution_halts E hb hne⟩
  simpa [hmin] using slotSampler_succProb_ge E hb hne

/-- Multi-branch bounded system (`x₀ + x₁ + 2 x₂ = 5, x₂ + x₃ = 2`): bounded nonempty fiber
with multiple feasible points, exact uniform output, almost sure stopping, and expected linear
total time through `slotExecution_standard_form`. -/
example :
    let E : Matrix (Fin 2) (Fin 4) ℤ := !![1, 1, 2, 0; 0, 0, 1, 1]
    let h : Fin 2 → ℤ := ![5, 2]
    ENNReal.ofReal (Uniform.minSuccProb E) ≤ (slotSampler E h).succProb ∧
      UniformOutput fairBits (slotExecution E h).sample (fiber E h) ∧
      fairBits {ω | (slotExecution E h).sample ω = none} = 0 ∧
      ∫⁻ ω, totalTime (slotExecution E h) ω ∂fairBits ≤
        ((slotTotalTimeConst E * inputLen h : ℕ) : ℝ≥0∞) := by
  intro E h
  have hb : Bornology.IsBounded (relax E h) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨5, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    have h0 := congrFun hx.1 0
    have h1 := congrFun hx.1 1
    simp [E, h, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1
    have hx0 := hx.2 0; have hx1 := hx.2 1; have hx2 := hx.2 2; have hx3 := hx.2 3
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.2 j)]
    fin_cases j <;> dsimp <;> linarith
  have hne : (fiber E h).Nonempty := by
    refine ⟨![3, 0, 1, 1], ?_⟩
    funext i; fin_cases i <;> simp [E, h, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  exact ⟨slotSampler_succProb_ge E hb hne,
    slotExecution_uniform E hb hne,
    slotExecution_halts E hb hne,
    slotExecution_totalTime_linear E hb⟩

end Examples

end LinearFiber.SlotFamily
