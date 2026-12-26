module

public import LinearFiber.PaddedReset
public import LinearFiber.DecodedRestart
public import LinearFiber.LeftDecode

/-!
# One trial of the fixed-header family as a single `Cost.Attempt`

The reference trial `rewindSampler E (cleanSlots E h)` reads a fixed-length header, selects a slot
(or none, for an unused header code), reads the padding bits of the selected slot, and runs the slot
trial. This module composes these steps into one program `trialProg E Q`, fixed by `E` and by the
padding programs `Q`, and proves that it is a `Cost.Attempt` on the clean prepared tape whose
result, consumption and time match the reference trial.

The padding stage is a **hypothesis**: `PadProgs E` packages, for each header outcome
`i : Option (Fin (Partition.maxBoxCount E))`, a program `Q.prog i` that, on every input `h`, from the
clean tape with any register, draws exactly the bits of `padStack E h i`, leaves the zero test
`zeros (padStack E h i) v` in the register, restores the tape, and runs in time
`≤ Q.K * (inputLen h + 1)`. The existence of such programs is not shown here.

* `trialProg E Q = dispatch (hdr E) (fun l => Q.prog (slotOf E l) ; afterPad E (slotOf E l))`, where
  `afterPad E (some idx) = PaddedReset.padResetProg E idx` and `afterPad E none = setBit false`.
* `pick_cleanSlots`: the slot that `Family.pick` selects is the one the header word encodes.
* `leaf_runs`, `leaf_family`: the run of one leaf and its agreement with `Family.body` and
  `Family.draws`.
* `attempt E Q h`: the `Cost.Attempt` from `⟨rest (cleanOut E h) [], [], false⟩`.
* `attempt_right`, `attempt_final`, `attempt_result`, `attempt_used`: the final right stack is empty,
  the final left stack is `rest (attemptOut …) []`, the output tracks read the result of the
  reference trial, and the consumption equals that of the reference trial.
* `attempt_decodes`: with the fixed left decoder `LeftDecode.outDecode (outW E)`, the attempt
  satisfies `DecodedRestart.Decodes` for the reference trial.
* `attempt_time_le`: a uniform bound `≤ C * (inputLen h + 1)` with `C` depending only on `E` and
  `Q.K`.
* Boundary cases: `trialProg_hdr_zero` (one slot, no header bits), `attempt_outOfRange` (unused
  header code), `attempt_emptySlot` (inactive slot).

Halting, uniformity and expected cost of the restart loop, and the preparation stage, are not part of
this module.
-/

@[expose] public section

namespace LinearFiber.FamilyProgram

open LinearFiber.Cost LinearFiber.Cost.Unary LinearFiber.Arithmetic
open LinearFiber.TrialCost LinearFiber.TrialCost.Family LinearFiber.TrialRewind
open LinearFiber.UnaryModel LinearFiber.PaddedReset LinearFiber.DecodedRestart
open LinearFiber.Bounded (WW slotTrial outW slotTrialConst slotSel stdOut)

attribute [local instance] Bounded.neZero_add_right Code.nz

variable {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)

/-! ## 1. Header, padding stacks and the padding hypothesis -/

/-- Number of header bits; depends only on `E`. -/
noncomputable def hdr : ℕ := Padding.fieldLen (Partition.maxBoxCount E)

/-- The slot encoded by a header word, or `none` if the code is out of range. -/
noncomputable def slotOf (l : List Bool) : Option (Fin (Partition.maxBoxCount E)) :=
  if hl : Padding.ofBits l < Partition.maxBoxCount E then some ⟨Padding.ofBits l, hl⟩ else none

/-- The padding stack of the reference family for header outcome `i`. -/
noncomputable def padStack (h : Fin k → ℤ) (i : Option (Fin (Partition.maxBoxCount E))) : Stack :=
  pad (longest (cleanSlots E h)) (i.map (cleanSlotReadyFull E h))

/-- **Hypothesis: padding programs.** For each header outcome a fixed program, independent of the
input, that draws the padding bits and leaves the zero test in the register, restoring the clean
tape, in uniformly linear time. -/
structure PadProgs where
  prog : Option (Fin (Partition.maxBoxCount E)) → Prog
  time : (Fin k → ℤ) → Option (Fin (Partition.maxBoxCount E)) → Stream → ℕ
  K : ℕ
  runs : ∀ (h : Fin k → ℤ) (i : Option (Fin (Partition.maxBoxCount E))) (v : Stream) (b : Bool),
    Runs (prog i) ⟨rest (cleanOut E h) [], [], b⟩ v
      ⟨rest (cleanOut E h) [], [], zeros (padStack E h i) v⟩ (padStack E h i).length (time h i v)
  time_le : ∀ (h : Fin k → ℤ) (i : Option (Fin (Partition.maxBoxCount E))) (v : Stream),
    time h i v ≤ K * (inputLen h + 1)

/-! ## 2. The program -/

/-- After the padding test: the slot trial with restoration, or a register clear. -/
noncomputable def afterPad : Option (Fin (Partition.maxBoxCount E)) → Prog
  | none => setBit false
  | some idx => padResetProg E idx

variable {E}

/-- One leaf of the header tree. -/
noncomputable def leaf (Q : PadProgs E) (i : Option (Fin (Partition.maxBoxCount E))) : Prog :=
  .seq (Q.prog i) (afterPad E i)

/-- **The trial program.** Fixed by `E` and `Q`; it does not depend on the input. -/
noncomputable def trialProg (Q : PadProgs E) : Prog :=
  dispatch (hdr E) fun l => leaf Q (slotOf E l)

variable (E)

/-! ## 3. Leaves -/

/-- Final register of a leaf (`v` is the stream after the header). -/
noncomputable def leafBit (h : Fin k → ℤ) : Option (Fin (Partition.maxBoxCount E)) → Stream → Bool
  | none, _ => false
  | some idx, v => padResetBit E h idx (zeros (padStack E h (some idx)) v)
      (shiftBits (padStack E h (some idx)).length v)

/-- Final prepared tape of a leaf. -/
noncomputable def leafOut (h : Fin k → ℤ) :
    Option (Fin (Partition.maxBoxCount E)) → Stream → List (Cell (WW E))
  | none, _ => cleanOut E h
  | some idx, v => padResetOut E h idx (zeros (padStack E h (some idx)) v)
      (shiftBits (padStack E h (some idx)).length v)

/-- Bits drawn after the padding test. -/
noncomputable def afterUsed (h : Fin k → ℤ) :
    Option (Fin (Partition.maxBoxCount E)) → Stream → ℕ
  | none, _ => 0
  | some idx, v => (slotTrial E idx).used (cleanOut E h)
      (shiftBits (padStack E h (some idx)).length v)

/-- Steps after the padding test. -/
noncomputable def afterTime (h : Fin k → ℤ) :
    Option (Fin (Partition.maxBoxCount E)) → Stream → ℕ
  | none, _ => 3
  | some idx, v => padResetTime E h idx (zeros (padStack E h (some idx)) v)
      (shiftBits (padStack E h (some idx)).length v)

noncomputable def leafUsed (h : Fin k → ℤ) (i : Option (Fin (Partition.maxBoxCount E)))
    (v : Stream) : ℕ :=
  (padStack E h i).length + afterUsed E h i v

noncomputable def leafTime (Q : PadProgs E) (h : Fin k → ℤ)
    (i : Option (Fin (Partition.maxBoxCount E))) (v : Stream) : ℕ :=
  Q.time h i v + afterTime E h i v

theorem afterPad_runs (h : Fin k → ℤ) (i : Option (Fin (Partition.maxBoxCount E))) (v : Stream) :
    Runs (afterPad E i) ⟨rest (cleanOut E h) [], [], zeros (padStack E h i) v⟩
      (shiftBits (padStack E h i).length v)
      ⟨rest (leafOut E h i v) [], [], leafBit E h i v⟩ (afterUsed E h i v) (afterTime E h i v) := by
  cases i with
  | none => exact outOfRange_runs E h _ _
  | some idx => exact padReset_runs E h idx _ _

/-- **Run of one leaf** from the clean tape with any register. -/
theorem leaf_runs (Q : PadProgs E) (h : Fin k → ℤ) (i : Option (Fin (Partition.maxBoxCount E)))
    (v : Stream) (b : Bool) :
    Runs (leaf Q i) ⟨rest (cleanOut E h) [], [], b⟩ v
      ⟨rest (leafOut E h i v) [], [], leafBit E h i v⟩ (leafUsed E h i v) (leafTime E Q h i v) :=
  Runs.seq (Q.runs h i v b) (afterPad_runs E h i v)

/-- A leaf restores the clean tape whenever its final register is `false`. -/
theorem leaf_restore (h : Fin k → ℤ) (i : Option (Fin (Partition.maxBoxCount E))) (v : Stream)
    (hb : leafBit E h i v = false) : leafOut E h i v = cleanOut E h := by
  cases i with
  | none => rfl
  | some idx =>
    simp only [leafBit] at hb
    simp only [leafOut, padResetOut, hb, Bool.false_eq_true, ↓reduceIte]

/-- **A leaf against the reference family**: its output tracks read `Family.body` and its
consumption is `Family.draws`, for the payload stack `longest (cleanSlots E h)`. -/
theorem leaf_family (h : Fin k → ℤ) (i : Option (Fin (Partition.maxBoxCount E))) (v : Stream) :
    tapeOutput (outW E) (leafOut E h i v) (leafBit E h i v) =
        body (longest (cleanSlots E h)) (i.map (cleanSlotReadyFull E h)) v ∧
      leafUsed E h i v = draws (longest (cleanSlots E h)) (i.map (cleanSlotReadyFull E h)) v := by
  cases i with
  | none => exact ⟨rfl, rfl⟩
  | some idx =>
    obtain ⟨-, h2, h3⟩ := padReset_family E h idx (longest (cleanSlots E h)) v
    exact ⟨h2, h3⟩

/-! ## 4. Header selection -/

theorem hdr_eq_header (h : Fin k → ℤ) : header (cleanSlots E h) = hdr E :=
  cleanSlots_header E h

/-- **The selected slot is the one the header encodes.** -/
theorem pick_cleanSlots (h : Fin k → ℤ) (ω : Stream) :
    pick (cleanSlots E h) ω = (slotOf E (takeBits ω (hdr E))).map (cleanSlotReadyFull E h) := by
  unfold pick slotOf
  rw [hdr_eq_header]
  simp only [cleanSlots, List.getElem?_map]
  split_ifs with hl
  · rw [List.getElem?_eq_getElem (by simpa using hl)]
    simp
  · rw [List.getElem?_eq_none (by simp; omega)]

/-! ## 5. The attempt -/

/-- Header outcome of a stream. -/
noncomputable def sel (ω : Stream) : Option (Fin (Partition.maxBoxCount E)) :=
  slotOf E (takeBits ω (hdr E))

/-- Final prepared tape of the trial. -/
noncomputable def attemptOut (h : Fin k → ℤ) (ω : Stream) : List (Cell (WW E)) :=
  leafOut E h (sel E ω) (shiftBits (hdr E) ω)

/-- **The trial as a `Cost.Attempt`** on the clean prepared tape. -/
noncomputable def attempt (Q : PadProgs E) (h : Fin k → ℤ) :
    Attempt (trialProg Q) ⟨rest (cleanOut E h) [], [], false⟩ where
  final ω := ⟨rest (attemptOut E h ω) [], [], leafBit E h (sel E ω) (shiftBits (hdr E) ω)⟩
  used ω := hdr E + leafUsed E h (sel E ω) (shiftBits (hdr E) ω)
  time ω := 2 * hdr E + leafTime E Q h (sel E ω) (shiftBits (hdr E) ω)
  runs ω := by
    have hr := dispatch_runs (L := rest (cleanOut E h) []) (R := [])
      (P := fun t => t = ⟨rest (attemptOut E h ω) [], [],
        leafBit E h (sel E ω) (shiftBits (hdr E) ω)⟩)
      (hdr E) (fun l => leaf Q (slotOf E l)) ω
      (fun b => ⟨_, rfl, leaf_runs E Q h (sel E ω) (shiftBits (hdr E) ω) b⟩)
    obtain ⟨t, rfl, r⟩ := hr false
    exact r
  restore ω hb := by
    simp only at hb
    simp only [attemptOut, leaf_restore E h _ _ hb, hb]

variable (Q : PadProgs E) (h : Fin k → ℤ)

/-- The reference trial. -/
noncomputable abbrev refTrial : Trial (Fin m → ℕ) := rewindSampler E (cleanSlots E h)

theorem attempt_right (ω : Stream) : ((attempt E Q h).final ω).right = [] := rfl

theorem attempt_final (ω : Stream) :
    (attempt E Q h).final ω = ⟨rest (attemptOut E h ω) [], [], ((attempt E Q h).final ω).bit⟩ :=
  rfl

/-- **Output.** The output tracks of the final tape read the result of the reference trial. -/
theorem attempt_result (ω : Stream) :
    tapeOutput (outW E) (attemptOut E h ω) ((attempt E Q h).final ω).bit =
      (refTrial E h).result ω := by
  show tapeOutput (outW E) (leafOut E h (sel E ω) (shiftBits (hdr E) ω))
      (leafBit E h (sel E ω) (shiftBits (hdr E) ω)) = _
  rw [(leaf_family E h _ _).1]
  show _ = body (longest (cleanSlots E h)) (pick (cleanSlots E h) ω)
    (shiftBits (header (cleanSlots E h)) ω)
  rw [pick_cleanSlots, hdr_eq_header]
  rfl

/-- **Consumption** equals that of the reference trial. -/
theorem attempt_used (ω : Stream) : (attempt E Q h).used ω = (refTrial E h).used ω := by
  show hdr E + leafUsed E h (sel E ω) (shiftBits (hdr E) ω) = _
  rw [(leaf_family E h _ _).2]
  show _ = header (cleanSlots E h) + draws (longest (cleanSlots E h)) (pick (cleanSlots E h) ω)
    (shiftBits (header (cleanSlots E h)) ω)
  rw [pick_cleanSlots, hdr_eq_header]
  rfl

/-- The used bits are exactly the word length of the slot family. -/
theorem attempt_used_eq_wordLen (ω : Stream) :
    (attempt E Q h).used ω = Padding.wordLen ((cleanSlots E h).map Ready.box) := by
  rw [attempt_used]; exact (rewindSampler_spec E _ ω).1

/-- **Decoding.** With the fixed left decoder `outDecode (outW E)`, the attempt satisfies
`Decodes` for the reference trial. -/
theorem attempt_decodes :
    Decodes (attempt E Q h) (refTrial E h) (LeftDecode.outDecode (outW E)) where
  result v := by
    rw [LeftDecode.outDecode_eq (outW E) (attemptOut E h v) (attempt_final E Q h v),
      attempt_result]
  used v := (attempt_used E Q h v).symm

/-! ## 6. Uniform time bound -/

/-- Slope of the steps after the padding test, per unit of `inputLen h`; depends only on `E`. -/
noncomputable def afterConst : ℕ :=
  ((Finset.univ : Finset (Fin (Partition.maxBoxCount E))).sup (slotTrialConst E) +
    resetCellConst E) * (1 + Prepare.headroom E + (Bounded.slotMargin E + 1))

theorem afterTime_le (i : Option (Fin (Partition.maxBoxCount E))) (v : Stream) :
    afterTime E h i v ≤ afterConst E * inputLen h + 3 := by
  cases i with
  | none => exact Nat.le_add_left _ _
  | some idx =>
    have h1 := padReset_time_le E h idx (zeros (padStack E h (some idx)) v)
      (shiftBits (padStack E h (some idx)).length v)
    have h2 : slotTrialConst E idx ≤
        (Finset.univ : Finset (Fin (Partition.maxBoxCount E))).sup (slotTrialConst E) :=
      Finset.le_sup (f := slotTrialConst E) (Finset.mem_univ idx)
    have h3 := stdOut_len_le_inputLen E h
    have h4 : (slotTrialConst E idx + resetCellConst E) * (stdOut E h).length ≤
        afterConst E * inputLen h := by
      unfold afterConst
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.add_le_add_right h2 _) h3
    show padResetTime E h idx _ _ ≤ _
    omega

/-- Constant of the uniform time bound; depends only on `E` and `K`. -/
noncomputable def timeConst (K : ℕ) : ℕ := 2 * hdr E + K + afterConst E + 3

/-- **Uniform linear time of one trial.** -/
theorem attempt_time_le (ω : Stream) :
    (attempt E Q h).time ω ≤ timeConst E Q.K * (inputLen h + 1) := by
  show 2 * hdr E + (Q.time h _ _ + afterTime E h _ _) ≤ _
  have h1 := Q.time_le h (sel E ω) (shiftBits (hdr E) ω)
  have h2 := afterTime_le E h (sel E ω) (shiftBits (hdr E) ω)
  unfold timeConst
  simp only [Nat.add_mul]
  nlinarith

theorem exists_time_le (Q : PadProgs E) :
    ∃ C : ℕ, ∀ (h : Fin k → ℤ) (ω : Stream), (attempt E Q h).time ω ≤ C * (inputLen h + 1) :=
  ⟨timeConst E Q.K, fun h ω => attempt_time_le E Q h ω⟩

/-! ## 7. Boundary cases -/

/-- With at most one slot there are no header bits. -/
theorem hdr_eq_zero_of_le_one (hM : Partition.maxBoxCount E ≤ 1) : hdr E = 0 := by
  unfold hdr Padding.fieldLen
  rw [Nat.sub_eq_zero_of_le hM]
  rfl

/-- **No header bits**: the program is the leaf of the empty header word. -/
theorem trialProg_of_hdr_eq_zero (hH : hdr E = 0) : trialProg Q = leaf Q (slotOf E []) := by
  unfold trialProg; rw [hH]; rfl

theorem slotOf_nil (hpos : 0 < Partition.maxBoxCount E) : slotOf E [] = some ⟨0, hpos⟩ := by
  simp [slotOf, Padding.ofBits, hpos]

/-- **Unused header code**: the payload bits are drawn, the register is cleared, the tape is the
clean tape, and the reference trial rejects. -/
theorem attempt_outOfRange (ω : Stream) (hω : sel E ω = none) :
    (attempt E Q h).final ω = ⟨rest (cleanOut E h) [], [], false⟩ ∧
      (attempt E Q h).used ω = hdr E + (longest (cleanSlots E h)).length ∧
      (refTrial E h).result ω = none := by
  refine ⟨?_, ?_, ?_⟩
  · show (⟨rest (leafOut E h (sel E ω) _) [], [], leafBit E h (sel E ω) _⟩ : Tape) = _
    rw [hω]; rfl
  · show hdr E + leafUsed E h (sel E ω) _ = _
    rw [hω]; simp [leafUsed, afterUsed, padStack, pad]
  · rw [← attempt_result E Q h ω]
    show tapeOutput _ (leafOut E h (sel E ω) _) (leafBit E h (sel E ω) _) = _
    rw [hω]; rfl

/-- **Inactive slot**: the slot trial always fails, so the attempt restores the clean tape and the
reference trial rejects, whatever the padding bits. -/
theorem attempt_emptySlot (ω : Stream) {idx : Fin (Partition.maxBoxCount E)}
    (hω : sel E ω = some idx) (hTag : slotSel E idx (stdOut E h) = none) :
    (attempt E Q h).final ω = ⟨rest (cleanOut E h) [], [], false⟩ ∧
      (refTrial E h).result ω = none := by
  have hb : leafBit E h (sel E ω) (shiftBits (hdr E) ω) = false := by
    rw [hω]; exact (padReset_emptySlot E h idx hTag _ _).1
  have hf : (attempt E Q h).final ω = ⟨rest (cleanOut E h) [], [], false⟩ :=
    (attempt E Q h).restore ω hb
  refine ⟨hf, ?_⟩
  rw [← attempt_result E Q h ω]
  show tapeOutput _ _ ((attempt E Q h).final ω).bit = none
  rw [hf]; rfl

end LinearFiber.FamilyProgram
