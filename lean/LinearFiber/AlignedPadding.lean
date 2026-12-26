module

public import LinearFiber.AlignedWidths
public import LinearFiber.FamilyProgram

/-!
# Exact padding of the fixed-header family by a finite-state comparison

The reference trial draws `M - e_i` padding bits for a selected slot `i` and `M` bits for an unused
header code, where `e_j` is the number of marks of slot `j` and `M = max_j e_j`. This module builds,
for each header outcome, a program fixed by `E` that draws exactly these bits on the clean tape,
leaves their zero test in the register and restores the tape, in time linear in the input length.

* Bound. `rowLen_le`: for a bounded relaxation, every row is at most a positive row plus
  `H = radius E = kernelDim E * alignedConst E` (from `AlignedWidths.sum_sup_alignedField_le`).
  A positive row is a retained box (`mem_of_rowLen_pos`).
* Residues. With `P = 2H + 1`, `gap_mod`: the residues of two rows whose difference is at most `H`
  in absolute value give the positive part of the difference.
* Counter. On the paired cells of `MaskStorage.Paired` the transducer `counter` keeps, per slot,
  the residue modulo `P` of the marks read and whether a mark was read; it does not change the
  cells. `finalState_res`, `finalState_pos` identify the state after the whole tape.
* Control. `decideState f` reads the code of the final state bit by bit, one pass per bit, and runs
  `f` of the decoded state (`decideState_runs`).
* Leaves. A positive selected slot draws `need`, the largest decoded gap to a positive slot, which
  is at most `H` (`drawZ`). Otherwise the first positive slot that no positive slot exceeds is
  drawn in full by `MaskPadding.passProg` (`rowGroups`), or nothing if every row is zero.
* `padProg i = prepare ; decideState (leafProg i) ; restore`, `padProg_runs` (every input),
  `padDraws_eq` and `padProg_spec` (bounded relaxation: exactly `FamilyProgram.padStack E h i`),
  `padTime_le` (every input: `≤ padConst E * (inputLen h + 1)`).
* `padProgs hE : FamilyProgram.PadProgs E` when every relaxation of `E` is bounded.
* Boundary cases: `padDraws_of_zero` (all rows zero, any input), `padDraws_none` (unused header
  code), `padDraws_some_of_zero` (zero selected row), `padDraws_some_le`, `zeros_of_head`.

For an unbounded relaxation the run, its time bound and the restoration still hold
(`padProg_runs`, `padTime_le`), but the number of draws is not identified with the padding.
-/

@[expose] public section

namespace LinearFiber.AlignedPadding

open Cost Cost.Unary Arithmetic TrialCost TrialCost.Family TrialRewind MaskPadding
open Bounded (WW)

attribute [local instance] Bounded.neZero_add_right

variable {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)

/-! ## 1. Row lengths and their bounded differences -/

/-- Slot indices of the fixed family. -/
abbrev Slot := Fin (Partition.maxBoxCount E)

/-- `H = d · C_E`: bound on the difference between two positive rows. -/
noncomputable def radius : ℕ := Branches.kernelDim E * AlignedWidths.alignedConst E

/-- `P = 2H + 1`. -/
noncomputable def modulus : ℕ := 2 * radius E + 1

theorem modulus_pos : 0 < modulus E := Nat.succ_pos _

/-- Row length `e_j`: the number of marks of slot `j` over all components. -/
noncomputable def rowLen (h : Fin k → ℤ) (j : Slot E) : ℕ :=
  ∑ t, MaskStorage.fieldSize E j h t

theorem rowLen_eq (h : Fin k → ℤ) (j : Slot E) :
    rowLen E h j = Padding.boxLen (cleanSlotReadyFull E h j).box := by
  unfold rowLen
  simp only [SlotWidths.fieldSize_eq_slotField]
  exact (SlotWidths.sum_slotField E h j).1

theorem rowLen_eq_sum_aligned (h : Fin k → ℤ) (j : Slot E) :
    rowLen E h j = ∑ r, AlignedWidths.alignedField E h j r := by
  unfold rowLen
  simp only [SlotWidths.fieldSize_eq_slotField]
  exact (AlignedWidths.sum_alignedField E h j).symm

theorem boxLen_emptyBox : Padding.boxLen (Family.emptyBox m) = 0 := by
  simp [Padding.boxLen]

/-- A positive row is a retained box. -/
theorem mem_of_rowLen_pos {h : Fin k → ℤ} {j : Slot E} (hj : 0 < rowLen E h j) :
    (cleanSlotReadyFull E h j).box ∈ Partition.partitionBoxes E h := by
  rcases SlotWidths.cleanSlot_box_mem E h j with hm | he
  · exact hm
  · rw [rowLen_eq, he, boxLen_emptyBox] at hj
    exact absurd hj (lt_irrefl 0)

/-- **Bounded differences.** For a bounded relaxation, every row is at most a positive row
plus `H`. -/
theorem rowLen_le {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h)) {j : Slot E}
    (hj : 0 < rowLen E h j) (i : Slot E) : rowLen E h i ≤ rowLen E h j + radius E := by
  have key := AlignedWidths.sum_sup_alignedField_le E hb (mem_of_rowLen_pos E hj)
  have hi : rowLen E h i ≤
      ∑ r, Finset.univ.sup fun idx => AlignedWidths.alignedField E h idx r := by
    rw [rowLen_eq_sum_aligned]
    exact Finset.sum_le_sum fun r _ =>
      Finset.le_sup (f := fun idx => AlignedWidths.alignedField E h idx r) (Finset.mem_univ i)
  have hj' : ∑ t, SlotWidths.slotField E h j t = rowLen E h j := by
    unfold rowLen; simp only [SlotWidths.fieldSize_eq_slotField]
  rw [hj'] at key
  exact hi.trans key

/-! ## 2. Decoding a bounded difference from residues -/

/-- The positive part of `a - b`, read from the residues `ra = a % P`, `rb = b % P`. -/
def gap (P H ra rb : ℕ) : ℕ :=
  if (ra + (P - rb)) % P ≤ H then (ra + (P - rb)) % P else 0

theorem gap_mod {H a b : ℕ} (hab : a ≤ b + H) (hba : b ≤ a + H) :
    gap (2 * H + 1) H (a % (2 * H + 1)) (b % (2 * H + 1)) = a - b := by
  set P := 2 * H + 1 with hP
  have hPpos : 0 < P := by omega
  have hs : b % P < P := Nat.mod_lt _ hPpos
  have e1 : (a % P + (P - b % P)) % P = (a + (P - b % P)) % P := Nat.mod_add_mod _ _ _
  have hb := Nat.mod_add_div b P
  unfold gap
  rw [e1]
  generalize b % P = s at hs hb
  generalize hq : P * (b / P) = Q at hb
  by_cases hle : b ≤ a
  · have e2 : a + (P - s) = (a - b) + P * (b / P + 1) := by
      rw [Nat.mul_add, hq]; omega
    rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    simp only [show a - b ≤ H by omega, ↓reduceIte]
  · have e2 : a + (P - s) = (P - (b - a)) + P * (b / P) := by
      rw [hq]; omega
    rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    simp only [show ¬ P - (b - a) ≤ H by omega, ↓reduceIte]
    omega

/-! ## 3. A finite code for a finite type -/

/-- Binary code of an element of a finite type (index in a fixed enumeration). -/
noncomputable def encodeFin {S : Type} [Fintype S] (s : S) : List Bool :=
  Padding.toBits (Padding.fieldLen (Fintype.card S)) ((Fintype.equivFin S) s).val

theorem encodeFin_inj (S : Type) [Fintype S] : Function.Injective (encodeFin (S := S)) := by
  intro x y h
  apply (Fintype.equivFin S).injective
  apply Fin.ext
  have g := congrArg Padding.ofBits h
  unfold encodeFin at g
  rwa [Padding.ofBits_toBits_of_lt (((Fintype.equivFin S) x).isLt.trans_le
      (Padding.le_two_pow_fieldLen _)),
    Padding.ofBits_toBits_of_lt (((Fintype.equivFin S) y).isLt.trans_le
      (Padding.le_two_pow_fieldLen _))] at g

noncomputable def finCode (S : Type) [Fintype S] [Nonempty S] : Arithmetic.Code S where
  len := Padding.fieldLen (Fintype.card S)
  enc := encodeFin
  dec := Function.invFun encodeFin
  length_enc _ := Padding.length_toBits _ _
  enc_dec_enc _ := Function.invFun_eq ⟨_, rfl⟩

theorem finCode_dec_enc {S : Type} [Fintype S] [Nonempty S] (s : S) :
    (finCode S).dec ((finCode S).enc s) = s :=
  Function.leftInverse_invFun (encodeFin_inj S) s

/-! ## 4. The counting transducer on the paired cells

For each slot `j` the state keeps the residue of the number of marks of `j` read so far modulo
`P = modulus E`, and whether a mark of `j` was read. The cells are not changed. -/

/-- The paired cell width. -/
noncomputable abbrev PW := WW E + WW E

/-- Finite state: residue and positivity flag per slot. -/
abbrev State := Slot E → Fin (modulus E) × Bool

instance : NeZero (modulus E) := ⟨(modulus_pos E).ne'⟩

/-- Marks of slot `j` in one paired cell. -/
noncomputable def cellCount (j : Slot E) (c : Cell (PW E)) : ℕ :=
  ∑ t, if c (MaskStorage.Paired.address E j t) then 1 else 0

/-- Marks of slot `j` in a list of cells. -/
noncomputable def listCount (j : Slot E) (cs : List (Cell (PW E))) : ℕ :=
  (cs.map (cellCount E j)).sum

noncomputable def update (s : State E) (c : Cell (PW E)) : State E := fun j =>
  (⟨((s j).1.val + cellCount E j c) % modulus E, Nat.mod_lt _ (modulus_pos E)⟩,
    (s j).2 || decide (0 < cellCount E j c))

noncomputable def counter : Transducer (PW E) (State E) where
  code := finCode (State E)
  init := fun _ => (0, false)
  step s c := (update E s c, c)
  step_dec s c := by rw [finCode_dec_enc]

/-- The state after reading `cs` from `s`. -/
noncomputable def after (s : State E) (cs : List (Cell (PW E))) : State E := fun j =>
  (⟨((s j).1.val + listCount E j cs) % modulus E, Nat.mod_lt _ (modulus_pos E)⟩,
    (s j).2 || decide (0 < listCount E j cs))

theorem listCount_cons (j : Slot E) (c : Cell (PW E)) (cs : List (Cell (PW E))) :
    listCount E j (c :: cs) = cellCount E j c + listCount E j cs := by
  simp [listCount]

theorem counter_run (s : State E) (cs : List (Cell (PW E))) :
    (counter E).run s cs = (after E s cs, cs) := by
  induction cs generalizing s with
  | nil =>
    simp only [Transducer.run_nil, Prod.mk.injEq, and_true]
    funext j
    simp [after, listCount, Nat.mod_eq_of_lt (s j).1.isLt]
  | cons c cs ih =>
    rw [Transducer.run_cons]
    change (((counter E).run (update E s c) cs).1, c :: ((counter E).run (update E s c) cs).2) = _
    rw [ih]
    simp only [Prod.mk.injEq, and_true]
    funext j
    simp only [after, update, Prod.mk.injEq, listCount_cons]
    constructor
    · apply Fin.ext
      simp only
      rw [Nat.mod_add_mod, Nat.add_assoc]
    · rw [Bool.or_assoc]
      congr 1
      by_cases ha : 0 < cellCount E j c <;> by_cases hb : 0 < listCount E j cs <;>
        simp [ha, hb]

theorem listCount_eq (j : Slot E) (cs : List (Cell (PW E))) :
    listCount E j cs = ∑ t, (track (MaskStorage.Paired.address E j t) cs).count true := by
  induction cs with
  | nil => simp [listCount]
  | cons c cs ih =>
    rw [listCount_cons, ih, cellCount, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [track_cons, List.count_cons]
    cases c (MaskStorage.Paired.address E j t) <;> simp [Nat.add_comm]

theorem listCount_cells (h : Fin k → ℤ) (j : Slot E) :
    listCount E j (MaskStorage.Paired.cells E h) = rowLen E h j := by
  rw [listCount_eq, rowLen]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [MaskStorage.Paired.cells_prefix]
  simp [List.count_replicate]

/-- The state after the whole tape of paired cells. -/
noncomputable def finalState (h : Fin k → ℤ) : State E :=
  after E (counter E).init (MaskStorage.Paired.cells E h)

theorem finalState_res (h : Fin k → ℤ) (j : Slot E) :
    ((finalState E h j).1 : ℕ) = rowLen E h j % modulus E := by
  simp [finalState, after, counter, listCount_cells]

theorem finalState_pos (h : Fin k → ℤ) (j : Slot E) :
    (finalState E h j).2 = decide (0 < rowLen E h j) := by
  simp [finalState, after, counter, listCount_cells]

/-! ## 5. Reading the state into the control -/

/-- Bit `i` of the code of a state. -/
noncomputable def stateBit (i : ℕ) (s : State E) : Bool :=
  ((finCode (State E)).enc s)[i]?.getD false

/-- A pass of the counter that leaves bit `i` of the final state in the register. -/
noncomputable def query (i : ℕ) : Stage (PW E) :=
  (counter E).rightStage (stateBit E i) (fun s => by
    change stateBit E i ((finCode (State E)).dec ((finCode (State E)).enc s)) = _
    rw [finCode_dec_enc]) (fun _ _ => rfl)

/-- Steps of one query pass on `n` cells. -/
noncomputable def queryTime (n : ℕ) : ℕ :=
  Transducer.stageTime (PW E) ((finCode (State E)).len + 1) n

theorem query_runs (h : Fin k → ℤ) (i : ℕ) (saved : List Bool) (b : Bool) (ω : Stream) :
    Runs (query E i).prog ⟨rest (MaskStorage.Paired.cells E h) saved, [], b⟩ ω
      ⟨rest (MaskStorage.Paired.cells E h) saved, [], stateBit E i (finalState E h)⟩ 0
      (queryTime E (MaskStorage.Paired.cells E h).length) := by
  have r := (query E i).runs (MaskStorage.Paired.cells_marked E h) saved b ω
  have g := counter_run E (counter E).init (MaskStorage.Paired.cells E h)
  simp only [query, Transducer.rightStage, g] at r
  exact r

/-- Decision tree on the bits `is` of the state; the leaf runs `f` of the decoded state. -/
noncomputable def select (f : State E → Prog) : List ℕ → (List Bool → List Bool) → Prog
  | [], acc => f ((finCode (State E)).dec (acc []))
  | i :: is, acc => .seq (query E i).prog
      (.branch (select f is fun l => acc (true :: l)) (select f is fun l => acc (false :: l)))

theorem select_runs (h : Fin k → ℤ) (f : State E → Prog) (saved : List Bool) (ω : Stream)
    {t : Tape} {n c : ℕ} :
    ∀ (is : List ℕ) (acc : List Bool → List Bool),
      (∀ b, Runs (f ((finCode (State E)).dec
          (acc (is.map fun i => stateBit E i (finalState E h)))))
        ⟨rest (MaskStorage.Paired.cells E h) saved, [], b⟩ ω t n c) →
      ∀ b, Runs (select E f is acc) ⟨rest (MaskStorage.Paired.cells E h) saved, [], b⟩ ω t n
        (is.length * (queryTime E (MaskStorage.Paired.cells E h).length + 1) + c)
  | [], acc, hf, b => by simpa [select] using hf b
  | i :: is, acc, hf, b => by
    set bit := stateBit E i (finalState E h)
    have ih := select_runs h f saved ω is (fun l => acc (bit :: l)) (by simpa using hf) bit
    have q := query_runs E h i saved b ω
    have a : Runs (.branch (select E f is fun l => acc (true :: l))
        (select E f is fun l => acc (false :: l)))
        ⟨rest (MaskStorage.Paired.cells E h) saved, [], bit⟩ (shiftBits 0 ω) t n
        (is.length * (queryTime E (MaskStorage.Paired.cells E h).length + 1) + c + 1) := by
      rw [MaskPadding.shiftBits_zero]
      apply Runs.branch
      cases e : bit <;> rw [e] at ih <;> exact ih
    have := Runs.seq q a
    rw [Nat.zero_add] at this
    refine runs_congr this rfl ?_
    simp only [List.length_cons]
    ring

/-- The full decision tree, `L` passes. -/
noncomputable def decideState (f : State E → Prog) : Prog :=
  select E f (List.range (finCode (State E)).len) id

theorem decideState_runs (h : Fin k → ℤ) (f : State E → Prog) (saved : List Bool)
    (ω : Stream) {t : Tape} {n c : ℕ}
    (hf : ∀ b, Runs (f (finalState E h)) ⟨rest (MaskStorage.Paired.cells E h) saved, [], b⟩ ω t
      n c)
    (b : Bool) :
    Runs (decideState E f) ⟨rest (MaskStorage.Paired.cells E h) saved, [], b⟩ ω t n
      ((finCode (State E)).len * (queryTime E (MaskStorage.Paired.cells E h).length + 1) +
        c) := by
  have e : (List.range (finCode (State E)).len).map (fun i => stateBit E i (finalState E h)) =
      (finCode (State E)).enc (finalState E h) := by
    apply List.ext_getElem
    · simp [(finCode (State E)).length_enc]
    · intro i h₁ h₂
      simp [stateBit, List.getElem?_eq_getElem h₂]
  have := select_runs E h f saved ω (List.range (finCode (State E)).len) id
    (by simpa [e, finCode_dec_enc] using hf) b
  simpa [decideState] using this

/-! ## 6. Leaves: bounded draws, or a pass over the largest row -/

/-- `n` draws; the register ends with `z` and the zero test of the drawn bits. -/
def drawZ : ℕ → Bool → Prog
  | 0, z => setBit z
  | n + 1, z => .seq .draw (.branch (drawZ n false) (drawZ n z))

theorem drawZ_runs (L R : List Bool) : ∀ (n : ℕ) (z b : Bool) (v : Stream),
    Runs (drawZ n z) ⟨L, R, b⟩ v ⟨L, R, z && zeros (List.replicate n ()) v⟩ n (2 * n + 3)
  | 0, z, b, v => by
    obtain ⟨_, rfl, r⟩ := reach_setBit z L R b v
    simpa [zeros, drawZ] using r
  | n + 1, z, b, v => by
    have ih := drawZ_runs L R n (if v 0 then false else z) (v 0) (shiftBits 1 v)
    have rb : Runs (.branch (drawZ n false) (drawZ n z)) ⟨L, R, v 0⟩ (shiftBits 1 v)
        ⟨L, R, (if v 0 then false else z) && zeros (List.replicate n ()) (shiftBits 1 v)⟩ n
        (2 * n + 3 + 1) := by
      apply Runs.branch
      cases e : v 0 <;> simp only [e] at ih ⊢ <;> exact ih
    have := Runs.seq (Runs.draw (s := ⟨L, R, b⟩) (ω := v)) rb
    have e2 : ((if v 0 then false else z) && zeros (List.replicate n ()) (shiftBits 1 v)) =
        (z && zeros (List.replicate (n + 1) ()) v) := by
      rw [List.replicate_succ, zeros]; cases v 0 <;> simp
    rw [e2] at this
    exact runs_congr this (by omega) (by omega)

/-- Residue of slot `j` in a state. -/
def res (s : State E) (j : Slot E) : ℕ := (s j).1

/-- Decoded positive part of `e_a - e_b`. -/
noncomputable def gapAt (s : State E) (a b : Slot E) : ℕ :=
  gap (modulus E) (radius E) (res E s a) (res E s b)

theorem gapAt_le (s : State E) (a b : Slot E) : gapAt E s a b ≤ radius E := by
  unfold gapAt gap; split <;> omega

/-- Draws for a selected positive slot: the largest decoded gap to a positive slot. -/
noncomputable def need (s : State E) (i : Slot E) : ℕ :=
  Finset.univ.sup fun j => if (s j).2 then gapAt E s j i else 0

theorem need_le (s : State E) (i : Slot E) : need E s i ≤ radius E :=
  Finset.sup_le fun j _ => by split <;> simp [gapAt_le]

/-- A positive slot no positive slot exceeds. -/
def IsTop (s : State E) (j : Slot E) : Prop :=
  (s j).2 = true ∧ ∀ l, (s l).2 = true → gapAt E s l j = 0

noncomputable instance (s : State E) (j : Slot E) : Decidable (IsTop E s j) := by
  unfold IsTop; infer_instance

/-- The first top slot, if any. -/
noncomputable def top (s : State E) : Option (Slot E) :=
  (List.finRange (Partition.maxBoxCount E)).find? fun j => decide (IsTop E s j)

/-- One group per component of slot `j`; a pass draws once per mark of the row. -/
noncomputable def rowGroups (j : Slot E) : List (Group (PW E)) :=
  (List.finRange (Branches.kernelDim E)).map fun t => ⟨[MaskStorage.Paired.address E j t], none⟩

theorem cellDraws_rowGroups (j : Slot E) (c : Cell (PW E)) :
    cellDraws (rowGroups E j) c = cellCount E j c := by
  have gen : ∀ l : List (Fin (Branches.kernelDim E)),
      cellDraws (l.map fun t => (⟨[MaskStorage.Paired.address E j t], none⟩ : Group (PW E))) c =
        (l.map fun t => if c (MaskStorage.Paired.address E j t) then 1 else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons t l ih =>
      simp only [List.map_cons, cellDraws, List.sum_cons, ih]
      congr 1
      simp [Group.need, selBit]
  rw [rowGroups, gen, cellCount, Fin.sum_univ_def]

theorem passDraws_rowGroups (j : Slot E) (cs : List (Cell (PW E))) :
    passDraws (rowGroups E j) cs = listCount E j cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [passDraws, ih, listCount_cons, cellDraws_rowGroups]

/-- Full row pass: draw once per mark of the top slot, or nothing. -/
noncomputable def full (s : State E) : Prog :=
  match top E s with
  | none => setBit true
  | some j => passProg (rowGroups E j)

noncomputable def fullDraws (s : State E) (cs : List (Cell (PW E))) : ℕ :=
  match top E s with
  | none => 0
  | some j => passDraws (rowGroups E j) cs

noncomputable def fullTime (s : State E) (cs : List (Cell (PW E))) : ℕ :=
  match top E s with
  | none => 3
  | some j => passTime (PW E) cs.length (passDraws (rowGroups E j) cs)

/-- **The leaf.** A selected positive slot draws the decoded difference; otherwise the largest
row is drawn in full. -/
noncomputable def leafProg : Option (Slot E) → State E → Prog
  | some i, s => if (s i).2 then drawZ (need E s i) true else full E s
  | none, s => full E s

noncomputable def leafDraws : Option (Slot E) → State E → List (Cell (PW E)) → ℕ
  | some i, s, cs => if (s i).2 then need E s i else fullDraws E s cs
  | none, s, cs => fullDraws E s cs

noncomputable def leafTime : Option (Slot E) → State E → List (Cell (PW E)) → ℕ
  | some i, s, cs => if (s i).2 then 2 * need E s i + 3 else fullTime E s cs
  | none, s, cs => fullTime E s cs

theorem full_runs (s : State E) {cs : List (Cell (PW E))} (hcs : Marked cs) (saved : List Bool)
    (b : Bool) (v : Stream) :
    Runs (full E s) ⟨rest cs saved, [], b⟩ v
      ⟨rest cs saved, [], zeros (List.replicate (fullDraws E s cs) ()) v⟩ (fullDraws E s cs)
      (fullTime E s cs) := by
  unfold full fullDraws fullTime
  split
  · obtain ⟨_, rfl, r⟩ := reach_setBit true (rest cs saved) [] b v
    simpa [zeros] using r
  · exact passProg_runs _ hcs saved b v

theorem leaf_runs (i : Option (Slot E)) (s : State E) {cs : List (Cell (PW E))} (hcs : Marked cs)
    (saved : List Bool) (b : Bool) (v : Stream) :
    Runs (leafProg E i s) ⟨rest cs saved, [], b⟩ v
      ⟨rest cs saved, [], zeros (List.replicate (leafDraws E i s cs) ()) v⟩ (leafDraws E i s cs)
      (leafTime E i s cs) := by
  cases i with
  | none => exact full_runs E s hcs saved b v
  | some i =>
    simp only [leafProg, leafDraws, leafTime]
    split
    · simpa using drawZ_runs (rest cs saved) [] (need E s i) true b v
    · exact full_runs E s hcs saved b v

/-! ## 7. The padding program -/

/-- **Padding program** for header outcome `i`; fixed by `E` and `i`. Prepare the paired cells,
read the counter state through `L` passes, run the leaf, and restore the clean tape. -/
noncomputable def padProg (i : Option (Slot E)) : Prog :=
  .seq (MaskStorage.Paired.prepareProg E)
    (.seq (decideState E (leafProg E i)) (MaskStorage.Paired.restoreProg (WW E)))

noncomputable def padDraws (h : Fin k → ℤ) (i : Option (Slot E)) : ℕ :=
  leafDraws E i (finalState E h) (MaskStorage.Paired.cells E h)

noncomputable def padTime (h : Fin k → ℤ) (i : Option (Slot E)) : ℕ :=
  MaskStorage.Paired.prepareTime E h +
    (((finCode (State E)).len * (queryTime E (MaskStorage.Paired.cells E h).length + 1) +
      leafTime E i (finalState E h) (MaskStorage.Paired.cells E h)) +
    MaskStorage.Paired.restoreTime (WW E) (MaskStorage.Paired.cells E h).length)

/-- **Runs of the padding program** for every input, any register and stream; the number of draws
is `padDraws`, which `padDraws_eq` identifies for bounded relaxations. -/
theorem padProg_runs (h : Fin k → ℤ) (i : Option (Slot E)) (saved : List Bool) (b : Bool)
    (v : Stream) :
    Runs (padProg E i) ⟨rest (cleanOut E h) saved, [], b⟩ v
      ⟨rest (cleanOut E h) saved, [], zeros (List.replicate (padDraws E h i) ()) v⟩
      (padDraws E h i) (padTime E h i) := by
  have p := MaskStorage.Paired.prepare_runs E h saved b v
  have d := decideState_runs E h (leafProg E i) saved (shiftBits 0 v)
    (fun b' => leaf_runs E i (finalState E h) (MaskStorage.Paired.cells_marked E h) saved b'
      (shiftBits 0 v)) ((MaskStorage.Paired.build E).bit
        ((cleanOut E h).map MaskStorage.Paired.duplicate))
  have r := MaskStorage.Paired.restore_runs E h saved
    (zeros (List.replicate (padDraws E h i) ()) (shiftBits 0 v))
    (shiftBits (padDraws E h i) (shiftBits 0 v))
  have := p.seq (d.seq r)
  simp only [MaskPadding.shiftBits_zero, Nat.zero_add, Nat.add_zero] at this
  exact this

/-! ## 8. The number of draws is the padding of the reference family -/

section correctness

variable {E} {h : Fin k → ℤ}

theorem pos_finalState_iff (j : Slot E) : (finalState E h j).2 = true ↔ 0 < rowLen E h j := by
  simp [finalState_pos]

theorem gapAt_finalState (hb : Bornology.IsBounded (relax E h)) {a b : Slot E}
    (ha : 0 < rowLen E h a) (hb' : 0 < rowLen E h b) :
    gapAt E (finalState E h) a b = rowLen E h a - rowLen E h b := by
  unfold gapAt res
  rw [finalState_res, finalState_res]
  exact gap_mod (rowLen_le E hb hb' a) (rowLen_le E hb ha b)

variable (E h) in
/-- `M`: the padding length of an unused header code, the largest row length. -/
noncomputable def maxRow : ℕ := (FamilyProgram.padStack E h none).length

theorem maxRow_eq : maxRow E h = Padding.payloadLen ((cleanSlots E h).map Ready.box) := by
  simp [maxRow, FamilyProgram.padStack, Family.pad, longest_length]

theorem rowLen_le_maxRow (j : Slot E) : rowLen E h j ≤ maxRow E h := by
  rw [maxRow_eq, rowLen_eq]
  apply Padding.boxLen_le_payloadLen
  simp only [cleanSlots, List.map_map, List.mem_map]
  exact ⟨j, List.mem_finRange j, rfl⟩

theorem maxRow_attained : maxRow E h = 0 ∨ ∃ j, rowLen E h j = maxRow E h := by
  by_cases hs : (cleanSlots E h).map Ready.box = []
  · left; rw [maxRow_eq, hs]; rfl
  · right
    obtain ⟨B, hB, e⟩ := Padding.exists_payloadLen_eq hs
    simp only [cleanSlots, List.map_map, List.mem_map, Function.comp_apply] at hB
    obtain ⟨j, -, rfl⟩ := hB
    exact ⟨j, by rw [rowLen_eq, e, maxRow_eq]⟩

theorem padStack_some_length (i : Slot E) :
    (FamilyProgram.padStack E h (some i)).length = maxRow E h - rowLen E h i := by
  rw [FamilyProgram.padStack, Option.map_some, Family.pad_length, ← rowLen_eq, maxRow]
  simp [FamilyProgram.padStack, Family.pad]

theorem fullDraws_eq (hb : Bornology.IsBounded (relax E h)) :
    fullDraws E (finalState E h) (MaskStorage.Paired.cells E h) = maxRow E h := by
  unfold fullDraws
  split
  · rename_i heq
    rcases maxRow_attained (E := E) (h := h) with h0 | ⟨j, hj⟩
    · exact h0.symm
    · by_contra hne
      have hpos : 0 < rowLen E h j := by omega
      have htop : IsTop E (finalState E h) j := by
        refine ⟨(pos_finalState_iff j).2 hpos, fun l hl => ?_⟩
        rw [gapAt_finalState hb ((pos_finalState_iff l).1 hl) hpos]
        have := rowLen_le_maxRow (E := E) (h := h) l
        omega
      have := List.find?_eq_none.1 heq j (List.mem_finRange j)
      simp [htop] at this
  · rename_i j heq
    have htop : IsTop E (finalState E h) j := by simpa using List.find?_some heq
    rw [passDraws_rowGroups, listCount_cells]
    have hpos := (pos_finalState_iff j).1 htop.1
    refine le_antisymm (rowLen_le_maxRow j) ?_
    rcases maxRow_attained (E := E) (h := h) with h0 | ⟨j', hj'⟩
    · omega
    · by_cases hp' : 0 < rowLen E h j'
      · have g := htop.2 j' ((pos_finalState_iff j').2 hp')
        rw [gapAt_finalState hb hp' hpos] at g
        omega
      · omega

theorem need_eq (hb : Bornology.IsBounded (relax E h)) {i : Slot E} (hi : 0 < rowLen E h i) :
    need E (finalState E h) i = maxRow E h - rowLen E h i := by
  refine le_antisymm (Finset.sup_le fun j _ => ?_) ?_
  · split
    · rename_i hj
      rw [gapAt_finalState hb ((pos_finalState_iff j).1 hj) hi]
      have := rowLen_le_maxRow (E := E) (h := h) j
      omega
    · exact Nat.zero_le _
  · rcases maxRow_attained (E := E) (h := h) with h0 | ⟨j, hj⟩
    · omega
    · by_cases hp : 0 < rowLen E h j
      · have le := Finset.le_sup (f := fun j => if (finalState E h j).2 then
          gapAt E (finalState E h) j i else 0) (Finset.mem_univ j)
        simp only [(pos_finalState_iff j).2 hp, ↓reduceIte] at le
        rw [gapAt_finalState hb hp hi] at le
        unfold need
        omega
      · omega

/-- **Exact padding.** For a bounded relaxation the padding program draws exactly the padding
bits of the reference family, for every header outcome. -/
theorem padDraws_eq (hb : Bornology.IsBounded (relax E h)) (i : Option (Slot E)) :
    padDraws E h i = (FamilyProgram.padStack E h i).length := by
  unfold padDraws
  cases i with
  | none => exact fullDraws_eq hb
  | some i =>
    simp only [leafDraws]
    rw [padStack_some_length]
    split
    · rename_i hp
      exact need_eq hb ((pos_finalState_iff i).1 hp)
    · rename_i hp
      have : rowLen E h i = 0 := by
        by_contra hne; exact hp ((pos_finalState_iff i).2 (by omega))
      rw [this, fullDraws_eq hb]; rfl

end correctness

/-- **The padding run** in the form of `FamilyProgram.PadProgs.runs`, for a bounded relaxation. -/
theorem padProg_spec {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    (i : Option (Slot E)) (v : Stream) (b : Bool) :
    Runs (padProg E i) ⟨rest (cleanOut E h) [], [], b⟩ v
      ⟨rest (cleanOut E h) [], [], zeros (FamilyProgram.padStack E h i) v⟩
      (FamilyProgram.padStack E h i).length (padTime E h i) := by
  have r := padProg_runs E h i [] b v
  rw [padDraws_eq hb, MaskPadding.replicate_length_unit] at r
  exact r

/-! ## 9. Linear time -/

/-- Cells per unit of input length. -/
noncomputable def lenConst : ℕ := 1 + Prepare.headroom E + (Bounded.slotMargin E + 1)

/-- Per-cell cost of one query pass. -/
noncomputable def queryConst : ℕ := 18 * ((finCode (State E)).len + 1) + 11 * PW E + 6

/-- Per-cell cost of a full row pass. -/
noncomputable def rowConst : ℕ := 11 * PW E + 30 + 2 * Branches.kernelDim E

/-- The time constant; depends only on `E`. -/
noncomputable def padConst : ℕ :=
  MaskStorage.Paired.coefficient E 0 + (finCode (State E)).len * queryConst E * lenConst E +
    rowConst E * lenConst E + ((finCode (State E)).len + 2 * radius E + 3)

theorem cells_len_le (h : Fin k → ℤ) :
    (MaskStorage.Paired.cells E h).length ≤ lenConst E * inputLen h := by
  rw [MaskStorage.Paired.cells_length, length_cleanOut]
  exact stdOut_len_le_inputLen E h

theorem one_le_cells_len (h : Fin k → ℤ) : 1 ≤ (MaskStorage.Paired.cells E h).length := by
  obtain ⟨c, u, e, -⟩ := MaskStorage.Paired.cells_marked E h
  rw [e]; simp

theorem leafTime_le (h : Fin k → ℤ) (i : Option (Slot E)) :
    leafTime E i (finalState E h) (MaskStorage.Paired.cells E h) ≤
      2 * radius E + 3 + rowConst E * (MaskStorage.Paired.cells E h).length := by
  have hf : fullTime E (finalState E h) (MaskStorage.Paired.cells E h) ≤
      3 + rowConst E * (MaskStorage.Paired.cells E h).length := by
    unfold fullTime
    split
    · omega
    · rename_i j _
      have := passProg_time_le (rowGroups E j) (MaskStorage.Paired.cells_marked E h)
      have hlen : (rowGroups E j).length = Branches.kernelDim E := by simp [rowGroups]
      rw [hlen] at this
      unfold rowConst
      omega
  cases i with
  | none => simp only [leafTime]; omega
  | some i =>
    simp only [leafTime]
    split
    · have := need_le E (finalState E h) i; omega
    · omega

/-- **Uniform linear time** for every input and header outcome. -/
theorem padTime_le (h : Fin k → ℤ) (i : Option (Slot E)) :
    padTime E h i ≤ padConst E * (inputLen h + 1) := by
  have hn := cells_len_le E h
  have hn1 := one_le_cells_len E h
  have hIL := one_le_inputLen h
  -- preparation and restoration
  have hpr : MaskStorage.Paired.prepareTime E h +
      MaskStorage.Paired.restoreTime (WW E) (MaskStorage.Paired.cells E h).length ≤
      MaskStorage.Paired.coefficient E 0 * inputLen h := by
    have := MaskStorage.Paired.time_le E h []
    unfold MaskStorage.Paired.totalTime at this
    simp only [List.length_nil] at this
    omega
  -- query passes
  have hq : queryTime E (MaskStorage.Paired.cells E h).length ≤
      queryConst E * (lenConst E * inputLen h) :=
    (Transducer.stageTime_le hn1).trans (Nat.mul_le_mul_left _ hn)
  have hq' := Nat.mul_le_mul_left (finCode (State E)).len hq
  have e1 : (finCode (State E)).len * (queryConst E * (lenConst E * inputLen h)) =
      (finCode (State E)).len * queryConst E * lenConst E * inputLen h := by ring
  -- the leaf
  have hl := leafTime_le E h i
  have hl' : rowConst E * (MaskStorage.Paired.cells E h).length ≤
      rowConst E * lenConst E * inputLen h := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hn
  have hc : (finCode (State E)).len + 2 * radius E + 3 ≤
      ((finCode (State E)).len + 2 * radius E + 3) * inputLen h := Nat.le_mul_of_pos_right _ hIL
  have hgoal : padTime E h i ≤ MaskStorage.Paired.coefficient E 0 * inputLen h +
      (finCode (State E)).len * queryConst E * lenConst E * inputLen h +
      rowConst E * lenConst E * inputLen h +
      ((finCode (State E)).len + 2 * radius E + 3) := by
    unfold padTime
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine hgoal.trans ?_
  have e : padConst E * (inputLen h + 1) = MaskStorage.Paired.coefficient E 0 * inputLen h +
      (finCode (State E)).len * queryConst E * lenConst E * inputLen h +
      rowConst E * lenConst E * inputLen h +
      ((finCode (State E)).len + 2 * radius E + 3) * inputLen h + padConst E := by
    unfold padConst; ring
  rw [e]
  have : (finCode (State E)).len + 2 * radius E + 3 ≤ padConst E := by unfold padConst; omega
  omega

/-! ## 10. Connection to the family trial -/

/-- **Padding programs for the family trial** (`FamilyProgram.PadProgs`), for a matrix whose
relaxations are all bounded. The programs and the constant depend only on `E`. -/
noncomputable def padProgs (hE : ∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h)) :
    FamilyProgram.PadProgs E where
  prog := padProg E
  time h i _ := padTime E h i
  K := padConst E
  runs h i v b := padProg_spec E (hE h) i v b
  time_le h i _ := padTime_le E h i

/-! ## 11. Boundary cases -/

section boundary

variable {E} {h : Fin k → ℤ}

/-- No top slot when no row is positive. -/
theorem top_eq_none_of_zero (hz : ∀ j, rowLen E h j = 0) : top E (finalState E h) = none := by
  apply List.find?_eq_none.2
  intro j _ hj
  have := (pos_finalState_iff j).1 (of_decide_eq_true hj).1
  rw [hz j] at this
  exact absurd this (lt_irrefl 0)

/-- **All rows zero** (empty slots only, or zero-dimensional boxes): no draws, for every input,
without boundedness. -/
theorem padDraws_of_zero (hz : ∀ j, rowLen E h j = 0) (i : Option (Slot E)) :
    padDraws E h i = 0 := by
  have hf : fullDraws E (finalState E h) (MaskStorage.Paired.cells E h) = 0 := by
    unfold fullDraws; rw [top_eq_none_of_zero hz]
  unfold padDraws
  cases i with
  | none => exact hf
  | some i =>
    simp only [leafDraws]
    have : (finalState E h i).2 = false := by simp [finalState_pos, hz i]
    simp [this, hf]

/-- **Unused header code**: the whole largest row is drawn. -/
theorem padDraws_none (hb : Bornology.IsBounded (relax E h)) :
    padDraws E h none = maxRow E h := fullDraws_eq hb

/-- **Zero selected row** (an empty slot or a zero-dimensional box): also the whole largest row. -/
theorem padDraws_some_of_zero (hb : Bornology.IsBounded (relax E h)) {i : Slot E}
    (hi : rowLen E h i = 0) : padDraws E h (some i) = maxRow E h := by
  rw [padDraws_eq hb, padStack_some_length, hi, Nat.sub_zero]

/-- A selected positive row draws at most `H` bits, for every input. -/
theorem padDraws_some_le {i : Slot E} (hi : 0 < rowLen E h i) :
    padDraws E h (some i) ≤ radius E := by
  unfold padDraws
  simp only [leafDraws, (pos_finalState_iff i).2 hi, ↓reduceIte]
  exact need_le E _ i

/-- **A leading one** among the drawn bits rejects. -/
theorem zeros_of_head {x : Stack} (hx : x ≠ []) {v : Stream} (hv : v 0 = true) :
    zeros x v = false := by
  obtain ⟨a, x, rfl⟩ := List.exists_cons_of_ne_nil hx
  simp [zeros, hv]

end boundary

/-! Residue decoding on small cases: the gap `ℓ(K)` of the descending example of the unaligned
gap, and the two orders of the crossing example, with `H = 3`. -/

example : gap (2 * 3 + 1) 3 (9 % 7) (6 % 7) = 3 := by decide
example : gap (2 * 3 + 1) 3 (6 % 7) (9 % 7) = 0 := by decide
example : gap (2 * 3 + 1) 3 (14 % 7) (14 % 7) = 0 := by decide
example : gap (2 * 3 + 1) 3 (15 % 7) (14 % 7) = 1 := by decide
example : gap (2 * 3 + 1) 3 (14 % 7) (15 % 7) = 0 := by decide
example : gap (2 * 0 + 1) 0 (5 % 1) (5 % 1) = 0 := by decide

end LinearFiber.AlignedPadding
