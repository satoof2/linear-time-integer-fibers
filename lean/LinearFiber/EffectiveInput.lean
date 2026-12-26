module

public import LinearFiber.EffectiveTables
public import LinearFiber.SerialTracks
public import LinearFiber.AlignmentBounds
public import Mathlib.Data.List.DropRight
import Mathlib.Tactic

/-!
# From ordinary binary input to the generated prepared tape in linear time

`EffectiveTables.Execution.initial G b` starts the generated sampler on the left stack
`rest (Generation.output G b) []`. This file builds the deterministic preparation of that tape
from the ordinary binary input `SerialTracks.initial b`.

## Part 1. The target tape and its last passes

`Generation.output G b = Packing.tape G (valuesOf G b)` by definition (`output_eq`): the values
of the fields `fields G (assign G (inputs G b))` are written in two's complement on
`room.size + 1` cells. `clean_take` shows that any marked work tape whose box tracks hold these
values and which is long enough gives exactly this tape after keeping the first `room.size + 1`
cells and clearing every other track. The truncation (`dropStage`) and the clearing pass
(`cleanStage`) are stages of the bit machine.
-/

@[expose] public section

namespace LinearFiber.EffectiveInput

open Arithmetic
open EffectiveTables EffectiveTables.Selection EffectiveTables.Packing

section Target

variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)

/-- The fields written by the generated preparation. -/
abbrev fieldsOf : Fields G := fields G (assign G (Generation.inputs G b))

/-- The track values of the generated prepared tape. -/
abbrev valuesOf : Fin (tapeWidth G) → ℤ := values G (fieldsOf G b)

/-- The number of cells of the generated prepared tape, minus one. -/
abbrev roomBits : ℕ := (room (templates G) (valuesOf G b)).size

theorem output_eq : Generation.output G b = tape G (valuesOf G b) := rfl

theorem output_length : (Generation.output G b).length = roomBits G b + 1 := by
  simp [output_eq, tape, write]

/-- The box tracks in a fixed order: tag, widths and offsets of every slot. -/
def boxList : List (Fin (tapeWidth G)) :=
  (List.finRange (slotCount G)).flatMap fun i =>
    address G (.boxTag i) ::
      ((List.finRange (dimension G)).map (fun t => address G (.boxWid i t)) ++
        (List.finRange m).map (fun r => address G (.boxOff i r)))

/-- The tracks kept by the clearing pass. -/
def keep (j : Fin (tapeWidth G)) : Bool := decide (j = 0) || decide (j ∈ boxList G)

theorem keep_zero : keep G 0 = true := by simp [keep]

theorem mem_boxList_tag (i : Fin (slotCount G)) : address G (.boxTag i) ∈ boxList G := by
  simp only [boxList, List.mem_flatMap]
  exact ⟨i, List.mem_finRange _, List.mem_cons_self⟩

theorem mem_boxList_wid (i : Fin (slotCount G)) (t : Fin (dimension G)) :
    address G (.boxWid i t) ∈ boxList G := by
  simp only [boxList, List.mem_flatMap]
  exact ⟨i, List.mem_finRange _, List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_map.2 ⟨t, List.mem_finRange _, rfl⟩))⟩

theorem mem_boxList_off (i : Fin (slotCount G)) (r : Fin m) :
    address G (.boxOff i r) ∈ boxList G := by
  simp only [boxList, List.mem_flatMap]
  exact ⟨i, List.mem_finRange _, List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_map.2 ⟨r, List.mem_finRange _, rfl⟩))⟩

/-- Values vanish outside the box tracks. -/
theorem values_of_not_mem (x : Fields G) {j : Fin (tapeWidth G)} (hj : j ∉ boxList G) :
    values G x j = 0 := by
  unfold values
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : address G (.boxTag i) ≠ j := fun e => hj (e ▸ mem_boxList_tag G i)
  have h2 (t : Fin (dimension G)) : address G (.boxWid i t) ≠ j :=
    fun e => hj (e ▸ mem_boxList_wid G i t)
  have h3 (r : Fin m) : address G (.boxOff i r) ≠ j := fun e => hj (e ▸ mem_boxList_off G i r)
  simp [h1, h2, h3]

theorem values_zero (x : Fields G) : values G x 0 = 0 := by
  unfold values
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : address G (.boxTag i) ≠ 0 := address_ne G (by simp)
  have h2 (t : Fin (dimension G)) : address G (.boxWid i t) ≠ 0 := address_ne G (by simp)
  have h3 (r : Fin m) : address G (.boxOff i r) ≠ 0 := address_ne G (by simp)
  simp [h1, h2, h3]

/-- Clearing of one cell. -/
def clean (c : Cell (tapeWidth G)) : Cell (tapeWidth G) := fun j => keep G j && c j

/-- The low `n` bits of a track holding `z` on a longer tape. -/
theorem getD_track_low {w : ℕ} {cs : List (Cell w)} {j : Fin w} {z : ℤ}
    (hz : num j cs = z) {n i : ℕ} (hn : n ≤ cs.length) (hi : i < n) :
    (track j cs).getD i false = (tcBits n z).getD i false := by
  have hpos : 0 < cs.length := by omega
  have e := InputConversion.tcBits_eq_of_sval (length_track j cs) hpos hz
  rw [← e, show cs.length = n + (cs.length - n) by omega, InputEncoding.tcBits_add]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp; omega)]

theorem write_getElem {w : ℕ} [NeZero w] (z : Fin w → ℤ) (n i : ℕ) (hi : i < (write z n).length)
    (j : Fin w) :
    (write z n)[i] j = if j = 0 then decide (i = 0) else (tcBits (n + 1) (z j)).getD i false := by
  have e : write z n = List.ofFn (fun (i : Fin (n + 1)) (j : Fin w) =>
      if j = 0 then decide (i.val = 0) else (tcBits (n + 1) (z j)).getD i false) := rfl
  rw [List.getElem_of_eq e, List.getElem_ofFn]

/-- Generic form of `clean_take`, over any width and any set of kept tracks. -/
theorem take_map_write {w : ℕ} [NeZero w] (keep : Fin w → Bool) (hk0 : keep 0 = true)
    (z : Fin w → ℤ) (hz : ∀ j, keep j = false → z j = 0) (n : ℕ)
    {cs : List (Cell w)} (hm : Marked cs) (hlen : n + 1 ≤ cs.length)
    (hnum : ∀ j, j ≠ 0 → keep j = true → num j cs = z j) :
    (cs.take (n + 1)).map (fun c j => keep j && c j) = write z n := by
  obtain ⟨c₀, u, rfl, hc₀, hu⟩ := hm
  apply List.ext_getElem
  · simp only [List.length_map, List.length_take, write, List.length_ofFn]
    omega
  intro i h₁ h₂
  have hlt : i < n + 1 := by simpa [write] using h₂
  funext j
  simp only [List.getElem_map, List.getElem_take]
  rw [write_getElem]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [hk0, Bool.true_and, ↓reduceIte]
    cases i with
    | zero => simpa using hc₀
    | succ i => simpa using hu _ (List.getElem_mem _)
  simp only [hj0, ↓reduceIte]
  cases hk : keep j
  · rw [Bool.false_and, hz j hk, InputEncoding.tcBits_zero_right, List.getD_eq_getElem?_getD,
      List.getElem?_replicate]
    split <;> rfl
  · rw [Bool.true_and]
    have := getD_track_low (hnum j hj0 hk) (n := n + 1) hlen hlt
    simp only [track, List.getD_eq_getElem?_getD, List.getElem?_map] at this
    rw [List.getElem?_eq_getElem (show i < (c₀ :: u).length by omega)] at this
    simpa using this

/-- A long enough marked work tape whose box tracks hold the values of `x` gives `pack G x`
after truncation to `room.size + 1` cells and clearing. -/
theorem clean_take (x : Fields G) {cs : List (Cell (tapeWidth G))} (hm : Marked cs)
    (hlen : (room (templates G) (values G x)).size + 1 ≤ cs.length)
    (hnum : ∀ j ∈ boxList G, num j cs = values G x j) :
    (cs.take ((room (templates G) (values G x)).size + 1)).map (clean G) = pack G x := by
  refine take_map_write (keep G) (keep_zero G) (values G x) (fun j hj => ?_) _ hm hlen
    (fun j hj0 hk => hnum j ?_)
  · exact values_of_not_mem G x (by simp [keep] at hj; exact hj.2)
  · simpa [keep, hj0] using hk

end Target

/-! ### The clearing pass -/

section Clean

variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ)

def cleanT : Transducer (tapeWidth G) Bool where
  code := Code.bool
  init := false
  step s c := (s, clean G c)
  step_dec _ _ := rfl

theorem cleanT_run (s : Bool) (cs : List (Cell (tapeWidth G))) :
    ((cleanT G).run s cs).2 = cs.map (clean G) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => rw [Transducer.run_cons]; exact congrArg (clean G c :: ·) (ih _)

/-- Clear every track except the mark and the box tracks; the register is set to `false`. -/
def cleanStage : Stage (tapeWidth G) :=
  (cleanT G).rightStage (fun _ => false) (fun _ => rfl)
    (fun _ c => by simp [cleanT, clean, keep_zero])

theorem cleanStage_out (cs : List (Cell (tapeWidth G))) :
    (cleanStage G).out cs = cs.map (clean G) := cleanT_run G _ cs

theorem cleanStage_bit (cs : List (Cell (tapeWidth G))) : (cleanStage G).bit cs = false := rfl

end Clean

/-! ### Truncation

Delete cells at the end of the tape while a test holds. A sentinel bit on the right stack keeps
the loop running; the first kept cell is pushed back and the sentinel removed. -/

section Drop

variable {w : ℕ} [NeZero w]

def dropBody (p : Cell w → Bool) : Cost.Prog :=
  decodeL w fun l => if p (Cell.dec w l.reverse) then .skip else .seq (pushL l) (.step .pop)

def dropProg (p : Cell w → Bool) : Cost.Prog :=
  .seq (.step (.push true)) (.seq (.scan (dropBody p)) (setBit false))

/-- Cells dropped from the end. -/
def dropCount (p : Cell w → Bool) (cs : List (Cell w)) : ℕ := cs.length - (cs.rdropWhile p).length

omit [NeZero w] in
theorem reach_dropScan (p : Cell w → Bool) (E : List Bool) :
    ∀ (xs : List (Cell w)) (z : Cell w), (∀ c ∈ (xs ++ [z]).head?, p c = false) →
      Reach (.scan (dropBody p)) (rest (xs ++ [z]) E) [true]
        (At (rest ((xs ++ [z]).rdropWhile p) E) [])
        (dropCount p (xs ++ [z]) * (4 * w + 1) + (6 * w + 3)) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro z hz
    have hpz : p z = false := hz z (by simp)
    have hb : Reach (dropBody p) (rest [z] E) [true] (At (rest [z] E) []) (4 * w + (2 * w + 1)) := by
      unfold dropBody
      have e : rest [z] E = z.enc.reverse ++ E := by simp [rest]
      rw [e]
      refine reach_decodeL' (l := z.enc.reverse) (by simp) ?_
      simp only [List.reverse_reverse, Cell.dec_enc, hpz, Bool.false_eq_true, ↓reduceIte]
      refine ((reach_pushL _ _ _).seq (Reach.step .pop (L' := z.enc.reverse ++ E) (R' := [])
        (fun _ => ⟨rfl, rfl⟩))).mono (fun _ h => h) (by simp)
    have hr : [z].rdropWhile p = [z] := by rw [List.rdropWhile_singleton]; simp [hpz]
    have hd : dropCount p [z] = 0 := by simp [dropCount, hr]
    have := Reach.scan_more (by simp) hb (Reach.scan_done (dropBody p) (rest [z] E))
    rw [List.nil_append, hr, hd]
    exact this.mono (fun _ h => h) (by ring)
  | append_singleton xs y ih =>
    intro z hz
    have hz' : ∀ c ∈ (xs ++ [y]).head?, p c = false := by
      intro c hc
      apply hz c
      cases xs <;> simp_all
    by_cases hpz : p z
    · have hb : Reach (dropBody p) (rest (xs ++ [y] ++ [z]) E) [true]
          (At (rest (xs ++ [y]) E) [true]) (4 * w + 0) := by
        unfold dropBody
        have e : rest (xs ++ [y] ++ [z]) E = z.enc.reverse ++ rest (xs ++ [y]) E := by
          simp [rest]
        rw [e]
        refine reach_decodeL' (l := z.enc.reverse) (by simp) ?_
        simp only [List.reverse_reverse, Cell.dec_enc, hpz, ↓reduceIte]
        exact Reach.skip _ _
      have hs := Reach.scan_more (by simp) hb (ih y hz')
      have hd : dropCount p (xs ++ [y] ++ [z]) = dropCount p (xs ++ [y]) + 1 := by
        have : ((xs ++ [y]).rdropWhile p).length ≤ (xs ++ [y]).length :=
          (List.rdropWhile_prefix p _).length_le
        unfold dropCount
        rw [List.rdropWhile_concat_pos p (xs ++ [y]) z hpz]
        simp only [List.length_append, List.length_singleton] at this ⊢
        omega
      rw [List.rdropWhile_concat_pos p (xs ++ [y]) z hpz, hd]
      exact hs.mono (fun _ h => h) (by ring)
    · have hpz : p z = false := by simpa using hpz
      have hb : Reach (dropBody p) (rest (xs ++ [y] ++ [z]) E) [true]
          (At (rest (xs ++ [y] ++ [z]) E) []) (4 * w + (2 * w + 1)) := by
        unfold dropBody
        have e : rest (xs ++ [y] ++ [z]) E = z.enc.reverse ++ rest (xs ++ [y]) E := by
          simp [rest]
        rw [e]
        refine reach_decodeL' (l := z.enc.reverse) (by simp) ?_
        simp only [List.reverse_reverse, Cell.dec_enc, hpz, Bool.false_eq_true, ↓reduceIte]
        refine ((reach_pushL _ _ _).seq (Reach.step .pop (L' := z.enc.reverse ++ rest (xs ++ [y]) E)
          (R' := []) (fun _ => ⟨rfl, rfl⟩))).mono (fun _ h => h) (by simp)
      have hr : (xs ++ [y] ++ [z]).rdropWhile p = xs ++ [y] ++ [z] := by
        rw [List.rdropWhile_concat_neg p (xs ++ [y]) z (by simp [hpz])]
      have hd : dropCount p (xs ++ [y] ++ [z]) = 0 := by unfold dropCount; rw [hr]; simp
      have := Reach.scan_more (by simp) hb (Reach.scan_done (dropBody p) _)
      rw [hr, hd]
      exact this.mono (fun _ h => h) (by ring)

/-- Drop trailing cells satisfying `p`; the marked cell is never dropped. -/
def dropStage (p : Cell w → Bool) (hp : ∀ c, c 0 = true → p c = false) : Stage w where
  prog := dropProg p
  out cs := cs.rdropWhile p
  bit _ := false
  time cs := 1 + (dropCount p cs * (4 * w + 1) + (6 * w + 3) + 3)
  marked cs h := by
    obtain ⟨c₀, u, rfl, hc₀, hu⟩ := h
    have hpc : p c₀ = false := hp c₀ hc₀
    refine ⟨c₀, ((c₀ :: u).rdropWhile p).tail, ?_, hc₀, fun c hc => hu c ?_⟩
    · have hne : (c₀ :: u).rdropWhile p ≠ [] := by
        intro h
        have := (List.rdropWhile_eq_nil_iff (p := p) (l := c₀ :: u)).1 h c₀ (by simp)
        simp [hpc] at this
      obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil hne
      have hpre := List.rdropWhile_prefix p (c₀ :: u)
      rw [e] at hpre ⊢
      have : a = c₀ := by
        obtain ⟨t, ht⟩ := hpre
        simp only [List.cons_append, List.cons.injEq] at ht
        exact ht.1
      subst this
      rfl
    · have hpre := List.rdropWhile_prefix p (c₀ :: u)
      cases h' : (c₀ :: u).rdropWhile p with
      | nil => simp [h'] at hc
      | cons a l =>
        rw [h'] at hc hpre
        simp only [List.tail_cons] at hc
        obtain ⟨t, ht⟩ := hpre
        have : a :: (l ++ t) = c₀ :: u := by simpa using ht
        simp only [List.cons.injEq] at this
        rw [← this.2]
        exact List.mem_append_left _ hc
  reach cs E h := by
    obtain ⟨c₀, u, e, hc₀, -⟩ := id h
    obtain ⟨xs, z, e'⟩ := exists_append_singleton (l := cs) (by simp [e])
    subst e'
    have hhead : ∀ c ∈ (xs ++ [z]).head?, p c = false := by
      intro c hc
      rw [e] at hc
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
      subst hc
      exact hp _ hc₀
    have h₁ : Reach (.step (.push true)) (rest (xs ++ [z]) E) [] (At (rest (xs ++ [z]) E) [true]) 1 :=
      Reach.step _ fun _ => ⟨rfl, rfl⟩
    exact (h₁.seq ((reach_dropScan p E xs z hhead).seq (reach_setBit false _ []))).mono
      (fun _ h => h) rfl

theorem dropStage_out (p : Cell w → Bool) (hp : ∀ c, c 0 = true → p c = false)
    (cs : List (Cell w)) : (dropStage p hp).out cs = cs.rdropWhile p := rfl

omit [NeZero w] in
theorem dropCount_le (p : Cell w → Bool) (cs : List (Cell w)) : dropCount p cs ≤ cs.length :=
  Nat.sub_le _ _

theorem dropStage_time_le (p : Cell w → Bool) (hp : ∀ c, c 0 = true → p c = false)
    (cs : List (Cell w)) (hcs : 1 ≤ cs.length) :
    (dropStage p hp).time cs ≤ (10 * w + 8) * cs.length := by
  have := dropCount_le p cs
  show 1 + (dropCount p cs * (4 * w + 1) + (6 * w + 3) + 3) ≤ _
  nlinarith

/-- Trailing cells whose track `v` is zero form exactly the cells above the highest set bit. -/
theorem rdropWhile_track {cs : List (Cell w)} {v : Fin w} {s : ℕ} (hs : 1 ≤ s)
    (hlen : s ≤ cs.length)
    (hmark : ∀ (i : ℕ) (hi : i < cs.length), 0 < i → cs[i] 0 = false)
    (htop : ∀ (i : ℕ) (hi : i < cs.length), s ≤ i → cs[i] v = false)
    (hone : ∀ (hi : s - 1 < cs.length), cs[s - 1] v = true) :
    cs.rdropWhile (fun c => !c v && !c 0) = cs.take s := by
  induction cs using List.reverseRecOn with
  | nil => simp at hlen; omega
  | append_singleton xs z ih =>
    rw [List.rdropWhile_concat _ xs z]
    by_cases hs' : s = xs.length + 1
    · subst hs'
      have hz : z v = true := by
        have := hone (by simp)
        simpa [List.getElem_append_right] using this
      simp [hz]
    · have hlt : s ≤ xs.length := by simp at hlen; omega
      have hz : z v = false := by
        have := htop xs.length (by simp) hlt
        simpa using this
      have hz0 : z 0 = false := by
        have := hmark xs.length (by simp) (by omega)
        simpa using this
      have hp : (!z v && !z 0) = true := by simp [hz, hz0]
      simp only [hp, ↓reduceIte]
      rw [List.take_append_of_le_length hlt]
      apply ih hlt
      · intro i hi hi0
        have := hmark i (by simp; omega) hi0
        rwa [List.getElem_append_left hi] at this
      · intro i hi hsi
        have := htop i (by simp; omega) hsi
        rwa [List.getElem_append_left hi] at this
      · intro hi
        have := hone (by simp; omega)
        rwa [List.getElem_append_left hi] at this

end Drop

end LinearFiber.EffectiveInput

/-! ## Part 2. The generated branching tree on the work tape

A copy of the stages of `Prepare` with the generated constants: threshold `Selection.threshold`,
recovery `Selection.explicitRecovery` (no left inverse is chosen), coordinate order
`Selection.coordinates`, slot count `Selection.slotCount` and the work tape
`Selection.tapeWidth`, whose first `numTracks` tracks have the layout of `Prepare.Track`. The
leaves are written at the same sparse slots as in `Prepare` (slot `slot₀ + t * K ^ dim`); the
compaction to consecutive slots is Part 3. -/

namespace LinearFiber.EffectiveInput.Tree

open Matrix
open LinearFiber.Cost LinearFiber.Arithmetic
open LinearFiber.Vertices LinearFiber.Order LinearFiber.Branches LinearFiber.Density
  LinearFiber.Residue
open EffectiveTables.Selection EffectiveTables.Packing
open Prepare (LinTime Preserves Preserves.num_eq Preserves.mono LinTime.mono LinTime.seq
  Preserves.seq constBitStage linTime_constBit preserves_constBit branchStage LinTime.branch
  Preserves.branch notStage notStage_out notStage_bit LinTime.not Preserves.not seqList
  seqList_nil_out seqList_cons_out linTime_seqList preserves_seqList allStage linTime_allStage
  preserves_allStage allStage_bit_of_inv linTime_affine preserves_affine linTime_divide
  preserves_divide linTime_floor preserves_floor linTime_mod preserves_mod linTime_zero
  preserves_zero linTime_neg preserves_neg linTime_eqZero preserves_eqZero linTime_lt preserves_lt
  insertBranch sortBranch linTime_insertBranch linTime_sortBranch preserves_insertBranch
  preserves_sortBranch insertBranch_spec sortBranch_spec findFirstBranch linTime_findFirstBranch
  preserves_findFirstBranch findFirstBranch_spec matchNatFrom linTime_matchNatFrom
  preserves_matchNatFrom matchNatFrom_spec extendManyStage extendManyStage_length
  extendManyStage_num extendManyStage_time ne_nil_of_marked one_le_length_of_marked Track
  numTracks trackIdx trackIdx_injective trackIdx_ne_zero vertexDen vertexDen_pos
  vertexMap_den_dvd vertexNum map_vertexNum cast_vertexNum_mulVec resMat cast_resMat_mulVec
  cand_mem_poly_iff augCoef augConst mulVec_augRhs shapeList mem_shapeList shapeCode
  shapeCode_pos shapeCode_le getElem?_shapeList_shapeCode matRowBound
  row_sum_natAbs_le_matRowBound natAbs_mulVec_augRhs_le inRange_of_natAbs_lt
  intLen_le_of_natAbs_lt basesList mem_basesList_iff)

section Stages

variable {k m : ℕ}

section Layout
variable (E : Matrix (Fin k) (Fin m) ℤ)

/-- The tracks of the work tape, named as in `Prepare.Track`. -/
abbrev ix (t : Address E) : Fin (tapeWidth E) := address E t

theorem ix_inj : Function.Injective (ix E) := address_inj E

theorem ix_ne {t : Address E} (ht : t ≠ .mark) : ix E t ≠ 0 := address_ne E ht

theorem ix_val (t : Address E) : (ix E t).val = (trackIdx t).val := rfl

theorem one_le_threshold : 1 ≤ threshold E := (threshold_spec E).1

theorem den_le_commonDen (S : Finset (Fin m)) {l : List (Fin m)}
    (hl : l.Perm (List.finRange m)) (hall : ∀ i, i ∈ l) :
    (explicitRecovery (augMat E S) hall).den ≤ commonDen E :=
  Nat.le_of_dvd (commonDen_pos E) (shape_dvd E S hl hall)

theorem fix_lt' {n : Node m} {l : List (Fin m)} {j : Fin m}
    (hj : j ∈ coordinates (n.mat E) l) (t : ℕ) :
    kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) :=
  kernelDim_fix_lt (l := l) (by rw [coordinates_eq] at hj; exact hj) t

theorem insert_add_one' {n : Node m} {l : List (Fin m)} {j : Fin m}
    (hj : j ∈ coordinates (n.mat E) l) :
    kernelDim (augMat E (insert j n.fixed)) + 1 = kernelDim (n.mat E) :=
  kernelDim_insert_add_one (l := l) (by rw [coordinates_eq] at hj; exact hj)

/-- The leaf data of the generated tree, as in `Partition` with the explicit recovery. -/
noncomputable def gOrder (h : Fin k → ℤ) (n : Node m) : List (Fin m) :=
  order (maxCoord ℚ (n.mat E) (n.rhs h))

noncomputable def gRec (h : Fin k → ℤ) (n : Node m) :
    Recovery (cmat ℚ (n.mat E)) (coordinates (n.mat E) (gOrder E h n)).get :=
  explicitRecovery (n.mat E) (mem_order (maxCoord ℚ (n.mat E) (n.rhs h)))

noncomputable def gBox (h : Fin k → ℤ) (n : Node m) : AffineBox m :=
  outerAffineBox (gRec E h n) (n.rhs h)

/-- The tag and the box written for a retained leaf. -/
noncomputable def gItem (h : Fin k → ℤ) (n : Node m) : ℤ × AffineBox m :=
  (((shapeCode n.fixed (gOrder E h n) : ℕ) : ℤ), gBox E h n)

noncomputable def gHas (h : Fin k → ℤ) (n : Node m) : Bool :=
  decide (recResidues (gRec E h n) (n.rhs h)).Nonempty

theorem gHas_eq_true_iff (h : Fin k → ℤ) (n : Node m) :
    gHas E h n = true ↔ (recResidues (gRec E h n) (n.rhs h)).Nonempty := decide_eq_true_iff

/-- Coefficients reading a linear combination of the `rhs` tracks. -/
def rhsCoef (c : Fin k → ℤ) : Fin (tapeWidth E) → ℤ :=
  fun tr =>
    if tr = 0 then 0
    else if hlt : tr.val - 1 < k then c ⟨tr.val - 1, hlt⟩
    else 0

theorem affVal_rhsCoef (c : Fin k → ℤ) (d : ℤ)
    (cs : List (Cell (tapeWidth E))) (h : Fin k → ℤ)
    (hh : ∀ r : Fin k, num (ix E (Track.rhs r : Address E)) cs = h r) :
    affVal (rhsCoef E c) d cs = d + ∑ r : Fin k, c r * h r := by
  unfold affVal
  congr 1
  have hsupp : ∀ tr : Fin (tapeWidth E),
      tr ∉ Finset.univ.image (fun r : Fin k => ix E (Track.rhs r : Address E)) →
      rhsCoef E c tr * num tr cs = 0 := by
    intro tr htr
    unfold rhsCoef
    split_ifs with h0 hlt
    · simp
    · exfalso
      apply htr
      refine Finset.mem_image.2 ⟨⟨tr.val - 1, hlt⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      have hpos : 0 < tr.val := Nat.pos_of_ne_zero fun e => h0 (Fin.ext e)
      rw [ix_val]
      simp only [trackIdx]
      omega
    · simp
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun tr _ htr => hsupp tr htr)]
  rw [Finset.sum_image (fun a _ b _ hab => Track.rhs.inj (ix_inj E hab))]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hne : ix E (Track.rhs r : Address E) ≠ 0 := ix_ne E (by simp)
  rw [hh r]
  simp only [rhsCoef, hne, ↓reduceIte]
  have hv : (ix E (Track.rhs r : Address E)).val - 1 = r.val := by
    rw [ix_val]; simp only [trackIdx]; omega
  simp only [hv, r.isLt, ↓reduceDIte, Fin.eta]

theorem affVal_aug {p : ℕ} (M : Matrix (Fin p) (Fin (k + m)) ℤ) (n : Node m) (i : Fin p)
    (cs : List (Cell (tapeWidth E))) (h : Fin k → ℤ)
    (hh : ∀ r : Fin k, num (ix E (Track.rhs r : Address E)) cs = h r) :
    affVal (rhsCoef E (augCoef M i)) (augConst M n i) cs = (M *ᵥ n.rhs h) i := by
  rw [affVal_rhsCoef E _ _ cs h hh, mulVec_augRhs]

/-- Computable integer residual matrix, definitionally equal to `Prepare.resMat`. -/
def resMatComp (S B : Finset (Fin m)) : Matrix (Fin (k + m)) (Fin (k + m)) ℤ :=
  augMat E S * EffectiveTables.Generation.scaledVertex E S B -
    (EffectiveTables.Generation.vertexScale E : ℤ) •
      (1 : Matrix (Fin (k + m)) (Fin (k + m)) ℤ)

theorem vertexScale_eq : EffectiveTables.Generation.vertexScale E = vertexDen E := rfl

theorem scaledVertex_eq (S B : Finset (Fin m)) :
    EffectiveTables.Generation.scaledVertex E S B = vertexNum E S B := rfl

theorem resMatComp_eq (S B : Finset (Fin m)) : resMatComp E S B = resMat E S B := rfl

/-- Uniform bound on the row norms of all vertex, residual and recovery-offset matrices. -/
def maxMatBound : ℕ :=
  max (Finset.univ.sup fun S : Finset (Fin m) =>
        Finset.univ.sup fun B : Finset (Fin m) =>
          max (matRowBound (EffectiveTables.Generation.scaledVertex E S B))
              (matRowBound (resMatComp E S B)))
      (Finset.univ.sup fun S : Finset (Fin m) =>
        ((List.finRange m).permutations.map fun l =>
          if hl : ∀ i, i ∈ l then
            matRowBound (explicitRecovery (augMat E S) hl).baseNum
          else 0).foldr max 0)

theorem matRowBound_vertexNum_le (S B : Finset (Fin m)) :
    matRowBound (vertexNum E S B) ≤ maxMatBound E := by
  refine le_trans ?_ (le_max_left _ _)
  exact (le_max_left _ _).trans <|
    (Finset.le_sup (f := fun B => max (matRowBound (vertexNum E S B)) (matRowBound (resMat E S B)))
      (Finset.mem_univ B)).trans <|
    Finset.le_sup (f := fun S => Finset.univ.sup fun B =>
      max (matRowBound (vertexNum E S B)) (matRowBound (resMat E S B))) (Finset.mem_univ S)

theorem matRowBound_resMat_le (S B : Finset (Fin m)) :
    matRowBound (resMat E S B) ≤ maxMatBound E := by
  refine le_trans ?_ (le_max_left _ _)
  exact (le_max_right _ _).trans <|
    (Finset.le_sup (f := fun B => max (matRowBound (vertexNum E S B)) (matRowBound (resMat E S B)))
      (Finset.mem_univ B)).trans <|
    Finset.le_sup (f := fun S => Finset.univ.sup fun B =>
      max (matRowBound (vertexNum E S B)) (matRowBound (resMat E S B))) (Finset.mem_univ S)

omit E in
theorem le_foldr_max_of_mem {a : ℕ} {l : List ℕ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact le_max_left _ _
    · exact (ih ha').trans (le_max_right _ _)

theorem matRowBound_baseNum_le (S : Finset (Fin m))
    {l : List (Fin m)} (hl : l.Perm (List.finRange m)) (hall : ∀ i, i ∈ l) :
    matRowBound (explicitRecovery (augMat E S) hall).baseNum ≤ maxMatBound E := by
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (Finset.le_sup (f := fun S =>
    ((List.finRange m).permutations.map fun l =>
      if hl : ∀ i, i ∈ l then
        matRowBound (explicitRecovery (augMat E S) hl).baseNum
      else 0).foldr max 0) (Finset.mem_univ S))
  refine le_foldr_max_of_mem (List.mem_map.2 ⟨l, List.mem_permutations.2 hl, ?_⟩)
  simp [hall]

/-- Uniform scale constant depending only on `E`. -/
def scaleConst : ℕ :=
  2 * maxMatBound E * threshold E +
    EffectiveTables.Generation.vertexScale E * (threshold E + 2) +
    commonDen E + (shapeList m).length + 2

/-- Number of cells added to the input so that every intermediate value fits. -/
def headroom : ℕ := (scaleConst E).size + 2

theorem two_le_headroom : 2 ≤ headroom E := by
  unfold headroom; omega

variable {E} in
theorem scale_mul_two_pow_lt {h : Fin k → ℤ} {n : ℕ}
    (hn : inputLen h + headroom E ≤ n) :
    scaleConst E * 2 ^ inputLen h < 2 ^ (n - 1) := by
  have hlt : scaleConst E < 2 ^ (scaleConst E).size := Nat.lt_size_self _
  have h1 : scaleConst E * 2 ^ inputLen h < 2 ^ (scaleConst E).size * 2 ^ inputLen h :=
    Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by norm_num))
  have h2 : 2 ^ (scaleConst E).size * 2 ^ inputLen h = 2 ^ ((scaleConst E).size + inputLen h) :=
    (Nat.pow_add _ _ _).symm
  have h3 : (scaleConst E).size + inputLen h ≤ n - 1 := by
    unfold headroom at hn; omega
  exact h1.trans_le (h2 ▸ Nat.pow_le_pow_right (by norm_num) h3)

variable {E} in
theorem inRange_of_natAbs_le_scale {h : Fin k → ℤ} {n : ℕ}
    (hn : inputLen h + headroom E ≤ n) {x : ℤ}
    (hx : x.natAbs ≤ scaleConst E * 2 ^ inputLen h) : InRange n x :=
  inRange_of_natAbs_lt (hx.trans_lt (scale_mul_two_pow_lt hn))

/-- Decoding slot `idx` into an optional box, with the explicit recovery of its shape. -/
noncomputable def decodeSlot (cs : List (Cell (tapeWidth E))) (idx : Fin (slotCount E)) :
    Option (ℤ × AffineBox m) :=
  let tag := num (ix E (Track.boxTag idx : Address E)) cs
  if tag ≤ 0 then none
  else
    match (shapeList m)[tag.toNat - 1]? with
    | none => none
    | some (S, l) =>
      if hl : ∀ i, i ∈ l then
        let P := explicitRecovery (augMat E S) hl
        let sel := coordinates (augMat E S) l
        have hlen : sel.length ≤ dimension E := shape_dim_le E S l hl
        some (tag,
          { dim := sel.length
            width := fun t =>
              max 1 (num (ix E (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
                Address E)) cs).toNat
            width_pos := fun _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
            den := P.den
            den_pos := P.den_pos
            offset := fun i => num (ix E (Track.boxOff idx i : Address E)) cs
            linear := P.coefNum })
      else none

noncomputable def decodeBoxes (cs : List (Cell (tapeWidth E))) : List (ℤ × AffineBox m) :=
  (List.finRange (slotCount E)).filterMap (decodeSlot E cs)

theorem decodeSlot_congr {cs cs' : List (Cell (tapeWidth E))} (idx : Fin (slotCount E))
    (htag : num (ix E (Track.boxTag idx : Address E)) cs' =
            num (ix E (Track.boxTag idx : Address E)) cs)
    (hwid : ∀ t : Fin (dimension E),
            num (ix E (Track.boxWid idx t : Address E)) cs' =
            num (ix E (Track.boxWid idx t : Address E)) cs)
    (hoff : ∀ i : Fin m,
            num (ix E (Track.boxOff idx i : Address E)) cs' =
            num (ix E (Track.boxOff idx i : Address E)) cs) :
    decodeSlot E cs' idx = decodeSlot E cs idx := by
  dsimp only [decodeSlot]
  simp only [htag, hwid, hoff]

theorem decodeSlot_eq_none_of_tag_zero {cs : List (Cell (tapeWidth E))} (idx : Fin (slotCount E))
    (h0 : num (ix E (Track.boxTag idx : Address E)) cs = 0) :
    decodeSlot E cs idx = none := by
  simp [decodeSlot, h0]

/-- Computable list of the bases, as in `Prepare`. -/
def isSlotTrack {E : Matrix (Fin k) (Fin m) ℤ} (idx : Fin (slotCount E))
    (tr : Fin (tapeWidth E)) : Prop :=
  tr = ix E (Track.boxTag idx : Address E) ∨
  (∃ t : Fin (dimension E), tr = ix E (Track.boxWid idx t : Address E)) ∨
  (∃ i : Fin m, tr = ix E (Track.boxOff idx i : Address E))

def outsideRange {E : Matrix (Fin k) (Fin m) ℤ} (lo hi : ℕ) (tr : Fin (tapeWidth E)) : Prop :=
  (∃ r : Fin k, tr = ix E (Track.rhs r : Address E)) ∨
  (∃ idx : Fin (slotCount E), (idx.val < lo ∨ hi ≤ idx.val) ∧ isSlotTrack idx tr)

def persistentTrack {E : Matrix (Fin k) (Fin m) ℤ} (tr : Fin (tapeWidth E)) : Prop :=
  (∃ r : Fin k, tr = ix E (Track.rhs r : Address E)) ∨
  tr = ix E (Track.nonempty : Address E) ∨
  (∃ idx : Fin (slotCount E), isSlotTrack idx tr)

end Layout

section Private
variable {E : Matrix (Fin k) (Fin m) ℤ}

theorem outsideRange_imp_persistent {lo hi : ℕ} {tr : Fin (tapeWidth E)}
    (h : outsideRange lo hi tr) : persistentTrack tr := by
  rcases h with hr | ⟨idx, _, hs⟩
  · exact Or.inl hr
  · exact Or.inr (Or.inr ⟨idx, hs⟩)

theorem outsideRange_mono {lo hi lo' hi' : ℕ} (hlo : lo ≤ lo') (hhi : hi' ≤ hi)
    {tr : Fin (tapeWidth E)} (h : outsideRange lo hi tr) : outsideRange lo' hi' tr := by
  rcases h with hr | ⟨idx, hidx, hs⟩
  · exact Or.inl hr
  · exact Or.inr ⟨idx, by omega, hs⟩

theorem not_persistent_found :
    ¬ persistentTrack (ix E (Track.found : Address E)) := by
  rintro (⟨_, h⟩ | h | ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩) <;>
    exact absurd (ix_inj E h) (by simp)

theorem not_persistent_maxC (j : Fin m) :
    ¬ persistentTrack (ix E (Track.maxC j : Address E)) := by
  rintro (⟨_, h⟩ | h | ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩) <;>
    exact absurd (ix_inj E h) (by simp)

theorem not_persistent_scr0 :
    ¬ persistentTrack (ix E (Track.scr0 : Address E)) := by
  rintro (⟨_, h⟩ | h | ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩) <;>
    exact absurd (ix_inj E h) (by simp)

theorem not_persistent_scr1 :
    ¬ persistentTrack (ix E (Track.scr1 : Address E)) := by
  rintro (⟨_, h⟩ | h | ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩) <;>
    exact absurd (ix_inj E h) (by simp)

theorem not_persistent_scr2 :
    ¬ persistentTrack (ix E (Track.scr2 : Address E)) := by
  rintro (⟨_, h⟩ | h | ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩) <;>
    exact absurd (ix_inj E h) (by simp)

theorem not_outsideRange_nonempty {lo hi : ℕ} :
    ¬ outsideRange lo hi (ix E (Track.nonempty : Address E)) := by
  rintro (⟨_, h⟩ | ⟨_, _, h | ⟨_, h⟩ | ⟨_, h⟩⟩) <;>
    exact absurd (ix_inj E h) (by simp)

theorem not_outsideRange_slot {lo hi : ℕ} {idx : Fin (slotCount E)}
    (hlo : lo ≤ idx.val) (hhi : idx.val < hi) {tr : Fin (tapeWidth E)}
    (hs : isSlotTrack idx tr) : ¬ outsideRange lo hi tr := by
  rintro (⟨_, hr⟩ | ⟨idx', hidx', hs'⟩)
  · rcases hs with h | ⟨_, h⟩ | ⟨_, h⟩ <;>
      exact absurd (ix_inj E (hr.symm.trans h)) (by simp)
  · have heq : idx = idx' := by
      rcases hs with h | ⟨_, h⟩ | ⟨_, h⟩ <;>
      rcases hs' with h' | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
      have hti := ix_inj E (h.symm.trans h') <;>
      cases hti <;> rfl
    subst heq; omega

end Private

/-- Helper: every `LinTime` family over a finite list has a uniform constant. -/
theorem exists_uniform_linTime_list {w : ℕ} [NeZero w] {α : Type*}
    (l : List α) (f : α → Stage w) (h : ∀ a ∈ l, ∃ C, LinTime (f a) C) :
    ∃ C, ∀ a ∈ l, LinTime (f a) C := by
  induction l with
  | nil => exact ⟨0, fun _ ha => by simp at ha⟩
  | cons a as ih =>
    obtain ⟨C₁, hC₁⟩ := h a (by simp)
    obtain ⟨C₂, hC₂⟩ := ih fun b hb => h b (by simp [hb])
    refine ⟨max C₁ C₂, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact hC₁.mono (le_max_left _ _)
    · exact (hC₂ b hb').mono (le_max_right _ _)

variable (E : Matrix (Fin k) (Fin m) ℤ)


/-- Test whether candidate `B` at node `n` lies in `poly ℚ (n.mat E) (n.rhs h)`. -/
def feasibleCandStage (n : Node m) (B : Finset (Fin m)) : Stage (tapeWidth E) :=
  allStage
    (((List.finRange (k + m)).map fun r =>
        eqZeroStage (rhsCoef E (augCoef (resMatComp E n.fixed B) r))
          (augConst (resMatComp E n.fixed B) n r)
          (ix E (Track.scr1 : Address E))
          (ix_ne E (by simp))) ++
     ((List.finRange m).map fun i =>
        notStage (negStage (rhsCoef E (augCoef (EffectiveTables.Generation.scaledVertex E n.fixed B) i))
          (augConst (EffectiveTables.Generation.scaledVertex E n.fixed B) n i)
          (ix E (Track.scr1 : Address E))
          (ix_ne E (by simp)))))

theorem preserves_feasibleCandStage (n : Node m) (B : Finset (Fin m)) :
    Preserves (feasibleCandStage E n B)
      (fun tr => tr ≠ ix E (Track.scr1 : Address E)) := by
  refine preserves_allStage _ _ fun t ht => ?_
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at ht
  rcases ht with ⟨r, rfl⟩ | ⟨i, rfl⟩
  · exact preserves_eqZero _ _ _ _ _ (fun h => h rfl)
  · exact (preserves_neg _ _ _ _ _ (fun h => h rfl)).not

theorem linTime_feasibleCandStage (n : Node m) (B : Finset (Fin m)) :
    ∃ C, LinTime (feasibleCandStage E n B) C := by
  unfold feasibleCandStage
  obtain ⟨C, hC⟩ := exists_uniform_linTime_list (w := tapeWidth E)
    (((List.finRange (k + m)).map fun r =>
        eqZeroStage (rhsCoef E (augCoef (resMat E n.fixed B) r))
          (augConst (resMat E n.fixed B) n r)
          (ix E (Track.scr1 : Address E))
          (ix_ne E (by simp))) ++
     ((List.finRange m).map fun i =>
        notStage (negStage (rhsCoef E (augCoef (vertexNum E n.fixed B) i))
          (augConst (vertexNum E n.fixed B) n i)
          (ix E (Track.scr1 : Address E))
          (ix_ne E (by simp)))))
    id fun t ht => by
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at ht
    rcases ht with ⟨r, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨_, linTime_eqZero _ _ _ _⟩
    · exact ⟨_, (linTime_neg _ _ _ _).not⟩
  exact ⟨_, linTime_allStage _ C hC⟩

/-- If candidate `B` is feasible at node `n`, mark `found := 1` and update `maxC j` with
`max (maxC j) ((vertexNum *ᵥ n.rhs h) j)`. -/
def updateCandStage (n : Node m) (B : Finset (Fin m)) : Stage (tapeWidth E) :=
  branchStage (feasibleCandStage E n B)
    ((affineStage 0 1 (ix E (Track.found : Address E))
        (ix_ne E (by simp))).seq
      (seqList ((List.finRange m).map fun j =>
        (affineStage (rhsCoef E (augCoef (EffectiveTables.Generation.scaledVertex E n.fixed B) j))
            (augConst (EffectiveTables.Generation.scaledVertex E n.fixed B) n j)
            (ix E (Track.scr0 : Address E))
            (ix_ne E (by simp))).seq
          (branchStage
            (ltStage
              (ix E (Track.scr0 : Address E))
              (ix E (Track.maxC j : Address E))
              (ix E (Track.scr1 : Address E))
              (ix_ne E (by simp)))
            (affineStage
              (Pi.single (ix E (Track.scr0 : Address E)) 1)
              0 (ix E (Track.maxC j : Address E))
              (ix_ne E (by simp)))
            (constBitStage false)))))
    (constBitStage false)

theorem preserves_updateCandStage (n : Node m) (B : Finset (Fin m)) :
    Preserves (updateCandStage E n B) persistentTrack := by
  refine ((preserves_feasibleCandStage E n B).mono fun _ h e =>
    not_persistent_scr1 (e ▸ h)).branch ?_ (preserves_constBit false _)
  refine (preserves_affine _ _ _ _ _ not_persistent_found).seq ?_
  refine preserves_seqList _ _ fun S hS => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
  refine (preserves_affine _ _ _ _ _ not_persistent_scr0).seq ?_
  exact (preserves_lt _ _ _ _ _ not_persistent_scr1).branch
    (preserves_affine _ _ _ _ _ (not_persistent_maxC j))
    (preserves_constBit false _)

theorem linTime_updateCandStage (n : Node m) (B : Finset (Fin m)) :
    ∃ C, LinTime (updateCandStage E n B) C := by
  unfold updateCandStage
  obtain ⟨C₁, hC₁⟩ := linTime_feasibleCandStage E n B
  obtain ⟨C₂, hC₂⟩ := exists_uniform_linTime_list (w := tapeWidth E)
    ((List.finRange m).map fun j =>
      (affineStage (rhsCoef E (augCoef (vertexNum E n.fixed B) j))
          (augConst (vertexNum E n.fixed B) n j)
          (ix E (Track.scr0 : Address E))
          (ix_ne E (by simp))).seq
        (branchStage
          (ltStage
            (ix E (Track.scr0 : Address E))
            (ix E (Track.maxC j : Address E))
            (ix E (Track.scr1 : Address E))
            (ix_ne E (by simp)))
          (affineStage
            (Pi.single (ix E (Track.scr0 : Address E)) 1)
            0 (ix E (Track.maxC j : Address E))
            (ix_ne E (by simp)))
          (constBitStage false)))
    id fun S hS => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
    exact ⟨_, (linTime_affine _ _ _ _).seq
      ((linTime_lt _ _ _ _).branch (linTime_affine _ _ _ _) (linTime_constBit false))⟩
  exact ⟨_, hC₁.branch ((linTime_affine _ _ _ _).seq (linTime_seqList _ C₂ hC₂))
    (linTime_constBit false)⟩

/-- Enumerate all bases of `n.mat E`, setting `found` and `maxC j = D_V * maxCoord j`. -/
def evalVerticesStage (n : Node m) : Stage (tapeWidth E) :=
  (affineStage 0 0 (ix E (Track.found : Address E))
      (ix_ne E (by simp))).seq
    ((seqList ((List.finRange m).map fun j =>
        affineStage 0 0 (ix E (Track.maxC j : Address E))
          (ix_ne E (by simp)))).seq
      (seqList ((basesList (n.mat E)).map (updateCandStage E n))))

theorem preserves_evalVerticesStage (n : Node m) :
    Preserves (evalVerticesStage E n) persistentTrack := by
  refine (preserves_affine _ _ _ _ _ not_persistent_found).seq ?_
  refine (preserves_seqList _ _ fun S hS => ?_).seq
    (preserves_seqList _ _ fun S hS => ?_)
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
    exact preserves_affine _ _ _ _ _ (not_persistent_maxC j)
  · obtain ⟨B, -, rfl⟩ := List.mem_map.1 hS
    exact preserves_updateCandStage E n B

theorem linTime_evalVerticesStage (n : Node m) :
    ∃ C, LinTime (evalVerticesStage E n) C := by
  unfold evalVerticesStage
  obtain ⟨C₁, hC₁⟩ := exists_uniform_linTime_list (w := tapeWidth E)
    ((List.finRange m).map fun j =>
      affineStage 0 0 (ix E (Track.maxC j : Address E))
        (ix_ne E (by simp)))
    id fun S hS => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
    exact ⟨_, linTime_affine _ _ _ _⟩
  obtain ⟨C₂, hC₂⟩ := exists_uniform_linTime_list (w := tapeWidth E)
    ((basesList (n.mat E)).map (updateCandStage E n))
    id fun S hS => by
    obtain ⟨B, -, rfl⟩ := List.mem_map.1 hS
    exact linTime_updateCandStage E n B
  exact ⟨_, (linTime_affine _ _ _ _).seq
    ((linTime_seqList _ C₁ hC₁).seq (linTime_seqList _ C₂ hC₂))⟩

/-- Lexicographic comparison `toLex (M i, i) ≤ toLex (M j, j)` on tracks `maxC`. -/
def leMaxStage (i j : Fin m) : Stage (tapeWidth E) :=
  if i = j then
    constBitStage true
  else if i < j then
    notStage (ltStage
      (ix E (Track.maxC i : Address E))
      (ix E (Track.maxC j : Address E))
      (ix E (Track.scr1 : Address E))
      (ix_ne E (by simp)))
  else
    ltStage
      (ix E (Track.maxC j : Address E))
      (ix E (Track.maxC i : Address E))
      (ix E (Track.scr1 : Address E))
      (ix_ne E (by simp))

theorem preserves_leMaxStage (i j : Fin m) :
    Preserves (leMaxStage E i j)
      (fun tr => tr ≠ ix E (Track.scr1 : Address E)) := by
  unfold leMaxStage
  split_ifs
  · exact preserves_constBit true _
  · exact (preserves_lt _ _ _ _ _ (fun h => h rfl)).not
  · exact preserves_lt _ _ _ _ _ (fun h => h rfl)

theorem linTime_leMaxStage (i j : Fin m) : ∃ C, LinTime (leMaxStage E i j) C := by
  unfold leMaxStage
  split_ifs
  · exact ⟨_, linTime_constBit true⟩
  · exact ⟨_, (linTime_lt _ _ _ _).not⟩
  · exact ⟨_, linTime_lt _ _ _ _⟩

/-- Test `M j < K` (`num (maxC j) - D_V * K < 0`). -/
def ltKStage (j : Fin m) : Stage (tapeWidth E) :=
  negStage
    (Pi.single (ix E (Track.maxC j : Address E)) 1)
    (-((EffectiveTables.Generation.vertexScale E * threshold E : ℕ) : ℤ))
    (ix E (Track.scr1 : Address E))
    (ix_ne E (by simp))

theorem preserves_ltKStage (j : Fin m) :
    Preserves (ltKStage E j)
      (fun tr => tr ≠ ix E (Track.scr1 : Address E)) :=
  preserves_neg _ _ _ _ _ (by simp)

theorem linTime_ltKStage (j : Fin m) : ∃ C, LinTime (ltKStage E j) C :=
  ⟨_, linTime_neg _ _ _ _⟩

/-- Test `⌊M j⌋₊ ≤ t` (`num (maxC j) - D_V * (t + 1) < 0`). -/
def ltSuccStage (j : Fin m) (t : ℕ) : Stage (tapeWidth E) :=
  negStage
    (Pi.single (ix E (Track.maxC j : Address E)) 1)
    (-((EffectiveTables.Generation.vertexScale E * (t + 1) : ℕ) : ℤ))
    (ix E (Track.scr1 : Address E))
    (ix_ne E (by simp))

theorem preserves_ltSuccStage (j : Fin m) (t : ℕ) :
    Preserves (ltSuccStage E j t)
      (fun tr => tr ≠ ix E (Track.scr1 : Address E)) :=
  preserves_neg _ _ _ _ _ (by simp)

theorem linTime_ltSuccStage (j : Fin m) (t : ℕ) : ∃ C, LinTime (ltSuccStage E j t) C :=
  ⟨_, linTime_neg _ _ _ _⟩

/-- Read `(P.baseNum *ᵥ n.rhs h) i % P.den` for each `i ∈ is` into finite control, updating `acc`,
then continue with `cont`. -/
def readRemStage {d : ℕ} {sel : Fin d → Fin m}
    (n : Node m) (P : Recovery (cmat ℚ (n.mat E)) sel) :
    List (Fin m) → (Fin m → ℕ) → ((Fin m → ℕ) → Stage (tapeWidth E)) → Stage (tapeWidth E)
  | [], acc, cont => cont acc
  | i :: is, acc, cont =>
      ((affineStage (rhsCoef E (augCoef P.baseNum i)) (augConst P.baseNum n i)
          (ix E (Track.scr0 : Address E))
          (ix_ne E (by simp))).seq
        (modStage P.den
          (ix E (Track.scr0 : Address E))
          (ix E (Track.scr1 : Address E))
          (ix E (Track.scr2 : Address E))
          (ix_ne E (by simp))
          (ix_ne E (by simp)))).seq
        (matchNatFrom
          (fun t => negStage
            (Pi.single (ix E (Track.scr2 : Address E)) 1)
            (-((t + 1 : ℕ) : ℤ))
            (ix E (Track.scr1 : Address E))
            (ix_ne E (by simp)))
          0 P.den
          fun r => readRemStage n P is (Function.update acc i r) cont)

theorem preserves_readRemStage {d : ℕ} {sel : Fin d → Fin m}
    (n : Node m) (P : Recovery (cmat ℚ (n.mat E)) sel)
    (is : List (Fin m)) (acc : Fin m → ℕ) (cont : (Fin m → ℕ) → Stage (tapeWidth E))
    (Q : Fin (tapeWidth E) → Prop)
    (hQ0 : ¬ Q (ix E (Track.scr0 : Address E)))
    (hQ1 : ¬ Q (ix E (Track.scr1 : Address E)))
    (hQ2 : ¬ Q (ix E (Track.scr2 : Address E)))
    (hcont : ∀ r, Preserves (cont r) Q) :
    Preserves (readRemStage E n P is acc cont) Q := by
  induction is generalizing acc with
  | nil => exact hcont acc
  | cons i is ih =>
    refine ((preserves_affine _ _ _ _ Q hQ0).seq
      (preserves_mod P.den_pos _ _ _ _ _ Q hQ1 hQ2)).seq ?_
    exact preserves_matchNatFrom _ 0 P.den _ Q
      (fun _ _ _ => preserves_neg _ _ _ _ Q hQ1)
      (fun r _ _ => ih (Function.update acc i r))

theorem linTime_readRemStage {d : ℕ} {sel : Fin d → Fin m}
    (n : Node m) (P : Recovery (cmat ℚ (n.mat E)) sel)
    (is : List (Fin m)) (acc : Fin m → ℕ) (cont : (Fin m → ℕ) → Stage (tapeWidth E))
    (C_c : ℕ) (hcont : ∀ r, LinTime (cont r) C_c) :
    ∃ C, LinTime (readRemStage E n P is acc cont) C := by
  induction is generalizing acc with
  | nil => exact ⟨C_c, hcont acc⟩
  | cons i is ih =>
    obtain ⟨C_t, hC_t⟩ := exists_uniform_linTime_list (List.range P.den)
      (fun t => negStage
        (Pi.single (ix E (Track.scr2 : Address E)) 1)
        (-((t + 1 : ℕ) : ℤ))
        (ix E (Track.scr1 : Address E))
        (ix_ne E (by simp)))
      (fun t _ => ⟨_, linTime_neg _ _ _ _⟩)
    obtain ⟨C_r, hC_r⟩ := exists_uniform_linTime_list (List.range (P.den + 1))
      (fun r => readRemStage E n P is (Function.update acc i r) cont)
      (fun r _ => ih (Function.update acc i r))
    have h1 := linTime_affine (w := tapeWidth E) (rhsCoef E (augCoef P.baseNum i)) (augConst P.baseNum n i)
      (ix E (Track.scr0 : Address E))
      (ix_ne E (by simp))
    have h2 := linTime_mod (w := tapeWidth E) P.den
      (ix E (Track.scr0 : Address E))
      (ix E (Track.scr1 : Address E))
      (ix E (Track.scr2 : Address E))
      (ix_ne E (by simp)) (ix_ne E (by simp))
    have h3 := linTime_matchNatFrom (w := tapeWidth E)
      (fun t => negStage
        (Pi.single (ix E (Track.scr2 : Address E)) 1)
        (-((t + 1 : ℕ) : ℤ))
        (ix E (Track.scr1 : Address E))
        (ix_ne E (by simp)))
      0 P.den
      (fun r => readRemStage E n P is (Function.update acc i r) cont)
      C_t C_r
      (fun t _ ht => hC_t t (List.mem_range.2 (by omega)))
      (fun r h0 hpos => hC_r r (List.mem_range.2 (by
        by_cases hP : P.den = 0
        · have := h0 hP; omega
        · have := hpos (Nat.pos_of_ne_zero hP); omega)))
    exact ⟨_, (h1.seq h2).seq h3⟩

/-- Write a retained leaf's shape tag, widths `⌊(D_V * M_{sel t} + D_V) / D_V⌋`, offsets
`P.baseNum *ᵥ n.rhs h`, and `nonempty := 1` into slot `idx`. -/
def writeLeafStage (n : Node m) (l : List (Fin m)) (hl : ∀ i, i ∈ l)
    (idx : Fin (slotCount E)) : Stage (tapeWidth E) :=
  let P := explicitRecovery (n.mat E) hl
  let sel := coordinates (n.mat E) l
  have hl' : ∀ i, i ∈ l := hl
  have hlen : sel.length ≤ dimension E := by
    dsimp only [sel]
    exact shape_dim_le E n.fixed l hl'
  (affineStage 0 (shapeCode n.fixed l : ℤ)
      (ix E (Track.boxTag idx : Address E))
      (ix_ne E (by simp))).seq
    ((seqList ((List.finRange sel.length).map fun t =>
        floorStage
          (Pi.single (ix E (Track.maxC (sel.get t) :
            Address E)) 1)
          (EffectiveTables.Generation.vertexScale E : ℤ) (EffectiveTables.Generation.vertexScale E)
          (ix E (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
            Address E))
          (ix_ne E (by simp)))).seq
      ((seqList ((List.finRange m).map fun i =>
          affineStage (rhsCoef E (augCoef P.baseNum i)) (augConst P.baseNum n i)
            (ix E (Track.boxOff idx i : Address E))
            (ix_ne E (by simp)))).seq
        (affineStage 0 1
          (ix E (Track.nonempty : Address E))
          (ix_ne E (by simp)))))

theorem preserves_writeLeafStage (n : Node m) (l : List (Fin m)) (hl : ∀ i, i ∈ l)
    (idx : Fin (slotCount E)) {lo hi : ℕ} (hlo : lo ≤ idx.val) (hhi : idx.val < hi) :
    Preserves (writeLeafStage E n l hl idx) (outsideRange lo hi) := by
  unfold writeLeafStage
  refine (preserves_affine _ _ _ _ _ (not_outsideRange_slot hlo hhi (Or.inl rfl))).seq ?_
  refine (preserves_seqList _ _ fun S hS => ?_).seq ?_
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hS
    exact preserves_floor (vertexDen_pos E) _ _ _ _ _
      (not_outsideRange_slot hlo hhi (Or.inr (Or.inl ⟨_, rfl⟩)))
  · refine (preserves_seqList _ _ fun S hS => ?_).seq
      (preserves_affine _ _ _ _ _ not_outsideRange_nonempty)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hS
    exact preserves_affine _ _ _ _ _
      (not_outsideRange_slot hlo hhi (Or.inr (Or.inr ⟨_, rfl⟩)))

theorem linTime_writeLeafStage (n : Node m) (l : List (Fin m)) (hl : ∀ i, i ∈ l)
    (idx : Fin (slotCount E)) : ∃ C, LinTime (writeLeafStage E n l hl idx) C := by
  unfold writeLeafStage
  let P := explicitRecovery (n.mat E) hl
  let sel := coordinates (n.mat E) l
  have hl' : ∀ i, i ∈ l := hl
  have hlen : sel.length ≤ dimension E := by
    dsimp only [sel]
    exact shape_dim_le E n.fixed l hl'
  obtain ⟨C₁, hC₁⟩ := exists_uniform_linTime_list (w := tapeWidth E)
    ((List.finRange sel.length).map fun t =>
      floorStage
        (Pi.single (ix E (Track.maxC (sel.get t) :
          Address E)) 1)
        (vertexDen E : ℤ) (vertexDen E)
        (ix E (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
          Address E))
        (ix_ne E (by simp)))
    id fun S hS => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hS
    exact ⟨_, linTime_floor _ _ _ _ _⟩
  obtain ⟨C₂, hC₂⟩ := exists_uniform_linTime_list (w := tapeWidth E)
    ((List.finRange m).map fun i =>
      affineStage (rhsCoef E (augCoef P.baseNum i)) (augConst P.baseNum n i)
        (ix E (Track.boxOff idx i : Address E))
        (ix_ne E (by simp)))
    id fun S hS => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hS
    exact ⟨_, linTime_affine _ _ _ _⟩
  exact ⟨_, (linTime_affine _ _ _ _).seq
    ((linTime_seqList _ C₁ hC₁).seq ((linTime_seqList _ C₂ hC₂).seq (linTime_affine _ _ _ _)))⟩

/-- At a terminal leaf `n` with coordinate order `l`, check for an admissible residue modulo
`P.den` and, if one exists, write the box into slot `idx`. -/
def leafStage (n : Node m) (l : List (Fin m)) (hl : ∀ i, i ∈ l)
    (idx : Fin (slotCount E)) : Stage (tapeWidth E) :=
  let P := explicitRecovery (n.mat E) hl
  readRemStage E n P (List.finRange m) (fun _ => 0) fun r =>
    if (residues P.den (fun i => (r i : ℤ)) P.coefNum).Nonempty then
      writeLeafStage E n l hl idx
    else
      constBitStage false

theorem preserves_leafStage (n : Node m) (l : List (Fin m)) (hl : ∀ i, i ∈ l)
    (idx : Fin (slotCount E)) {lo hi : ℕ} (hlo : lo ≤ idx.val) (hhi : idx.val < hi) :
    Preserves (leafStage E n l hl idx) (outsideRange lo hi) := by
  refine preserves_readRemStage E n _ _ _ _ _
    (fun h => not_persistent_scr0 (outsideRange_imp_persistent h))
    (fun h => not_persistent_scr1 (outsideRange_imp_persistent h))
    (fun h => not_persistent_scr2 (outsideRange_imp_persistent h))
    fun r => ?_
  split_ifs
  · exact preserves_writeLeafStage E n l hl idx hlo hhi
  · exact preserves_constBit false _

theorem linTime_leafStage (n : Node m) (l : List (Fin m)) (hl : ∀ i, i ∈ l)
    (idx : Fin (slotCount E)) : ∃ C, LinTime (leafStage E n l hl idx) C := by
  obtain ⟨C_w, hC_w⟩ := linTime_writeLeafStage E n l hl idx
  refine linTime_readRemStage E n _ _ _ _ (max C_w 3) fun r => ?_
  split_ifs
  · exact hC_w.mono (le_max_left _ _)
  · exact (linTime_constBit false).mono (le_max_right _ _)

/-- Recursive preparation stage for a node `n` of the branching tree, owning the slot interval
`[slot₀, slot₀ + K ^ kernelDim (n.mat E))`. -/
def nodeStage (n : Node m) (slot₀ : ℕ)
    (hslot : slot₀ + threshold E ^ kernelDim (n.mat E) ≤ slotCount E) :
    Stage (tapeWidth E) :=
  (evalVerticesStage E n).seq
    (branchStage
      (notStage (zeroStage (ix E (Track.found : Address E))))
      (sortBranch (leMaxStage E) (List.finRange m) fun l =>
        if hl : ∀ i, i ∈ l then
          let sel := coordinates (n.mat E) l
          findFirstBranch (ltKStage E) sel
            (fun j hj =>
              matchNatFrom (ltSuccStage E j) 0 (threshold E) fun u =>
                if hu : u < threshold E then
                  seqList ((List.range (u + 1)).attach.map fun ⟨t, ht⟩ =>
                    have _hdec : dimension ((n.fix j t).mat E) < dimension (n.mat E) := by
                      rw [dimension_eq, dimension_eq]; exact fix_lt' E hj t
                    have hdim : kernelDim (augMat E (insert j n.fixed)) + 1 = kernelDim (n.mat E) :=
                      insert_add_one' E hj
                    have htK : t + 1 ≤ threshold E := by
                      have := List.mem_range.1 ht; omega
                    have hslot_t : slot₀ + t * threshold E ^ dimension ((n.fix j t).mat E) +
                        threshold E ^ kernelDim ((n.fix j t).mat E) ≤ slotCount E := by
                      rw [dimension_eq]
                      have hpow : threshold E *
                          threshold E ^ kernelDim ((n.fix j t).mat E) =
                          threshold E ^ kernelDim (n.mat E) := by
                        change threshold E *
                          threshold E ^ kernelDim (augMat E (insert j n.fixed)) = _
                        rw [← hdim, pow_succ, mul_comm]
                      have hmul : (t + 1) * threshold E ^ kernelDim ((n.fix j t).mat E) ≤
                          threshold E *
                            threshold E ^ kernelDim ((n.fix j t).mat E) :=
                        Nat.mul_le_mul_right _ htK
                      linarith
                    nodeStage (n.fix j t)
                      (slot₀ + t * threshold E ^ dimension ((n.fix j t).mat E)) hslot_t)
                else
                  constBitStage false)
            (have hidx : slot₀ < slotCount E := by
              have h1 : 1 ≤ threshold E ^ kernelDim (n.mat E) :=
                Nat.one_le_pow _ _ (one_le_threshold E)
              omega
            leafStage E n l hl ⟨slot₀, hidx⟩)
        else
          constBitStage false)
      (constBitStage false))
termination_by dimension (n.mat E)

theorem preserves_nodeStage (n : Node m) (slot₀ : ℕ)
    (hslot : slot₀ + threshold E ^ kernelDim (n.mat E) ≤ slotCount E) :
    Preserves (nodeStage E n slot₀ hslot)
      (outsideRange slot₀ (slot₀ + threshold E ^ kernelDim (n.mat E))) := by
  rw [nodeStage]
  refine ((preserves_evalVerticesStage E n).mono fun _ h =>
    outsideRange_imp_persistent h).seq ?_
  refine ((preserves_zero _ _).not).branch ?_ (preserves_constBit false _)
  refine preserves_sortBranch _ _ _ _
    (fun a _ b _ => (preserves_leMaxStage E a b).mono fun _ h e =>
      not_persistent_scr1 (e ▸ outsideRange_imp_persistent h))
    fun l _ => ?_
  split_ifs with hl
  · refine preserves_findFirstBranch _ _ _ _ _
      (fun a _ => (preserves_ltKStage E a).mono fun _ h e =>
        not_persistent_scr1 (e ▸ outsideRange_imp_persistent h))
      (fun j hj => ?_)
      (preserves_leafStage E n l hl _ le_rfl (by
        have h1 : 1 ≤ threshold E ^ kernelDim (n.mat E) :=
          Nat.one_le_pow _ _ (one_le_threshold E)
        show slot₀ < slot₀ + threshold E ^ kernelDim (n.mat E)
        omega))
    refine preserves_matchNatFrom _ 0 (threshold E) _ _
      (fun t _ _ => (preserves_ltSuccStage E j t).mono fun _ h e =>
        not_persistent_scr1 (e ▸ outsideRange_imp_persistent h))
      fun u _ _ => ?_
    split_ifs with hu
    · refine preserves_seqList _ _ fun S hS => ?_
      obtain ⟨⟨t, ht⟩, -, rfl⟩ := List.mem_map.1 hS
      have _hdec : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) := fix_lt' E hj t
      have hdim : kernelDim (augMat E (insert j n.fixed)) + 1 = kernelDim (n.mat E) :=
        insert_add_one' E hj
      have htK : t + 1 ≤ threshold E := by
        have := List.mem_range.1 ht; omega
      have hhi : slot₀ + t * threshold E ^ dimension ((n.fix j t).mat E) +
          threshold E ^ kernelDim ((n.fix j t).mat E) ≤
          slot₀ + threshold E ^ kernelDim (n.mat E) := by
        rw [dimension_eq]
        have hpow : threshold E *
            threshold E ^ kernelDim ((n.fix j t).mat E) =
            threshold E ^ kernelDim (n.mat E) := by
          change threshold E *
            threshold E ^ kernelDim (augMat E (insert j n.fixed)) = _
          rw [← hdim, pow_succ, mul_comm]
        have hmul : (t + 1) * threshold E ^ kernelDim ((n.fix j t).mat E) ≤
            threshold E * threshold E ^ kernelDim ((n.fix j t).mat E) :=
          Nat.mul_le_mul_right _ htK
        linarith
      exact (preserves_nodeStage (n.fix j t) _ _).mono
        (fun _ h => outsideRange_mono (Nat.le_add_right _ _) hhi h)
    · exact preserves_constBit false _
  · exact preserves_constBit false _
termination_by kernelDim (n.mat E)

theorem linTime_nodeStage (n : Node m) (slot₀ : ℕ)
    (hslot : slot₀ + threshold E ^ kernelDim (n.mat E) ≤ slotCount E) :
    ∃ C, LinTime (nodeStage E n slot₀ hslot) C := by
  rw [nodeStage]
  obtain ⟨C_ev, hC_ev⟩ := linTime_evalVerticesStage E n
  obtain ⟨C_cmp, hC_cmp⟩ := exists_uniform_linTime_list
    ((List.finRange m).flatMap fun a => (List.finRange m).map fun b => (a, b))
    (fun p => leMaxStage E p.1 p.2)
    (fun p _ => linTime_leMaxStage E p.1 p.2)
  have hcont_ex : ∀ l ∈ (List.finRange m).permutations, ∃ C, LinTime (
      if hl : ∀ i, i ∈ l then
        let sel := coordinates (n.mat E) l
        findFirstBranch (ltKStage E) sel
          (fun j hj =>
            matchNatFrom (ltSuccStage E j) 0 (threshold E) fun u =>
              if hu : u < threshold E then
                seqList ((List.range (u + 1)).attach.map fun ⟨t, ht⟩ =>
                  have _hdec : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) :=
                    fix_lt' E hj t
                  have hdim : kernelDim (augMat E (insert j n.fixed)) + 1 = kernelDim (n.mat E) :=
                    insert_add_one' E hj
                  have htK : t + 1 ≤ threshold E := by
                    have := List.mem_range.1 ht; omega
                  have hslot_t : slot₀ + t * threshold E ^ dimension ((n.fix j t).mat E) +
                      threshold E ^ kernelDim ((n.fix j t).mat E) ≤ slotCount E := by
                    rw [dimension_eq]
                    have hpow : threshold E *
                        threshold E ^ kernelDim ((n.fix j t).mat E) =
                        threshold E ^ kernelDim (n.mat E) := by
                      change threshold E *
                        threshold E ^ kernelDim (augMat E (insert j n.fixed)) = _
                      rw [← hdim, pow_succ, mul_comm]
                    have hmul : (t + 1) * threshold E ^ kernelDim ((n.fix j t).mat E) ≤
                        threshold E *
                          threshold E ^ kernelDim ((n.fix j t).mat E) :=
                      Nat.mul_le_mul_right _ htK
                    linarith
                  nodeStage E (n.fix j t)
                    (slot₀ + t * threshold E ^ dimension ((n.fix j t).mat E)) hslot_t)
              else
                constBitStage false)
          (have hidx : slot₀ < slotCount E := by
            have h1 : 1 ≤ threshold E ^ kernelDim (n.mat E) :=
              Nat.one_le_pow _ _ (one_le_threshold E)
            omega
          leafStage E n l hl ⟨slot₀, hidx⟩)
      else
        constBitStage false) C := by
    intro l _
    split_ifs with hl
    · obtain ⟨C_p, hC_p⟩ := exists_uniform_linTime_list (coordinates (n.mat E) l)
        (ltKStage E) (fun j _ => linTime_ltKStage E j)
      obtain ⟨C_leaf, hC_leaf⟩ := linTime_leafStage E n l hl _
      have hf_ex : ∀ j ∈ (coordinates (n.mat E) l).attach, ∃ C, LinTime
          (matchNatFrom (ltSuccStage E j.1) 0 (threshold E) fun u =>
            if hu : u < threshold E then
              seqList ((List.range (u + 1)).attach.map fun ⟨t, ht⟩ =>
                have _hdec : kernelDim ((n.fix j.1 t).mat E) < kernelDim (n.mat E) :=
                  fix_lt' E j.2 t
                have hdim : kernelDim (augMat E (insert j.1 n.fixed)) + 1 = kernelDim (n.mat E) :=
                  insert_add_one' E j.2
                have htK : t + 1 ≤ threshold E := by
                  have := List.mem_range.1 ht; omega
                have hslot_t : slot₀ + t * threshold E ^ dimension ((n.fix j.1 t).mat E) +
                    threshold E ^ kernelDim ((n.fix j.1 t).mat E) ≤ slotCount E := by
                  rw [dimension_eq]
                  have hpow : threshold E *
                      threshold E ^ kernelDim ((n.fix j.1 t).mat E) =
                      threshold E ^ kernelDim (n.mat E) := by
                    change threshold E *
                      threshold E ^ kernelDim (augMat E (insert j.1 n.fixed)) = _
                    rw [← hdim, pow_succ, mul_comm]
                  have hmul : (t + 1) * threshold E ^ kernelDim ((n.fix j.1 t).mat E) ≤
                      threshold E *
                        threshold E ^ kernelDim ((n.fix j.1 t).mat E) :=
                    Nat.mul_le_mul_right _ htK
                  linarith
                nodeStage E (n.fix j.1 t)
                  (slot₀ + t * threshold E ^ dimension ((n.fix j.1 t).mat E)) hslot_t)
            else
              constBitStage false) C := by
        intro ⟨j, hj⟩ _
        obtain ⟨C_t, hC_t⟩ := exists_uniform_linTime_list (List.range (threshold E))
          (ltSuccStage E j) (fun t _ => linTime_ltSuccStage E j t)
        have hch_ex : ∀ u ∈ List.range (threshold E + 1), ∃ C, LinTime
            (if hu : u < threshold E then
              seqList ((List.range (u + 1)).attach.map fun ⟨t, ht⟩ =>
                have _hdec : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) :=
                  fix_lt' E hj t
                have hdim : kernelDim (augMat E (insert j n.fixed)) + 1 = kernelDim (n.mat E) :=
                  insert_add_one' E hj
                have htK : t + 1 ≤ threshold E := by
                  have := List.mem_range.1 ht; omega
                have hslot_t : slot₀ + t * threshold E ^ dimension ((n.fix j t).mat E) +
                    threshold E ^ kernelDim ((n.fix j t).mat E) ≤ slotCount E := by
                  rw [dimension_eq]
                  have hpow : threshold E *
                      threshold E ^ kernelDim ((n.fix j t).mat E) =
                      threshold E ^ kernelDim (n.mat E) := by
                    change threshold E *
                      threshold E ^ kernelDim (augMat E (insert j n.fixed)) = _
                    rw [← hdim, pow_succ, mul_comm]
                  have hmul : (t + 1) * threshold E ^ kernelDim ((n.fix j t).mat E) ≤
                      threshold E *
                        threshold E ^ kernelDim ((n.fix j t).mat E) :=
                    Nat.mul_le_mul_right _ htK
                  linarith
                nodeStage E (n.fix j t)
                  (slot₀ + t * threshold E ^ dimension ((n.fix j t).mat E)) hslot_t)
            else
              constBitStage false) C := by
          intro u _
          split_ifs with hu
          · obtain ⟨C_s, hC_s⟩ := exists_uniform_linTime_list (w := tapeWidth E)
              (List.range (u + 1)).attach
              (fun x =>
                have _hdec : kernelDim ((n.fix j x.1).mat E) < kernelDim (n.mat E) :=
                  fix_lt' E hj x.1
                have hdim : kernelDim (augMat E (insert j n.fixed)) + 1 = kernelDim (n.mat E) :=
                  insert_add_one' E hj
                have htK : x.1 + 1 ≤ threshold E := by
                  have := List.mem_range.1 x.2; omega
                have hslot_t : slot₀ + x.1 * threshold E ^ dimension ((n.fix j x.1).mat E) +
                    threshold E ^ kernelDim ((n.fix j x.1).mat E) ≤ slotCount E := by
                  rw [dimension_eq]
                  have hpow : threshold E *
                      threshold E ^ kernelDim ((n.fix j x.1).mat E) =
                      threshold E ^ kernelDim (n.mat E) := by
                    change threshold E *
                      threshold E ^ kernelDim (augMat E (insert j n.fixed)) = _
                    rw [← hdim, pow_succ, mul_comm]
                  have hmul : (x.1 + 1) * threshold E ^ kernelDim ((n.fix j x.1).mat E) ≤
                      threshold E *
                        threshold E ^ kernelDim ((n.fix j x.1).mat E) :=
                    Nat.mul_le_mul_right _ htK
                  linarith
                nodeStage E (n.fix j x.1)
                  (slot₀ + x.1 * threshold E ^ dimension ((n.fix j x.1).mat E)) hslot_t)
              (fun ⟨t, ht⟩ _ => by
                have _hdec : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) :=
                  fix_lt' E hj t
                exact linTime_nodeStage (n.fix j t) _ _)
            exact ⟨_, linTime_seqList _ C_s (fun S hS => by
              obtain ⟨⟨t, ht⟩, hmem, rfl⟩ := List.mem_map.1 hS
              exact hC_s ⟨t, ht⟩ hmem)⟩
          · exact ⟨_, linTime_constBit false⟩
        obtain ⟨C_u, hC_u⟩ := exists_uniform_linTime_list _ _ hch_ex
        exact ⟨_, linTime_matchNatFrom (w := tapeWidth E) (ltSuccStage E j) 0 (threshold E) _ C_t C_u
          (fun t _ ht => hC_t t (List.mem_range.2 (by omega)))
          (fun u _ hpos => hC_u u (List.mem_range.2 (by
            have := one_le_threshold E
            have := hpos (by omega); omega)))⟩
      obtain ⟨C_f, hC_f⟩ := exists_uniform_linTime_list _ _ hf_ex
      exact ⟨_, linTime_findFirstBranch (w := tapeWidth E) (ltKStage E) (coordinates (n.mat E) l) _ _
        C_p (max C_f C_leaf)
        hC_p
        (fun j hj => (hC_f ⟨j, hj⟩ (List.mem_attach _ _)).mono (le_max_left _ _))
        (hC_leaf.mono (le_max_right _ _))⟩
    · exact ⟨_, linTime_constBit false⟩
  obtain ⟨C_cont, hC_cont⟩ := exists_uniform_linTime_list _ _ hcont_ex
  have hsort := linTime_sortBranch (w := tapeWidth E) (leMaxStage E) (List.finRange m) _ C_cmp C_cont
    (fun a ha b hb => hC_cmp (a, b) (List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩))
    (fun r hr => hC_cont r (List.mem_permutations.2 hr))
  exact ⟨_, hC_ev.seq (((linTime_zero _).not).branch hsort (linTime_constBit false))⟩
termination_by kernelDim (n.mat E)

theorem root_slot_bound :
    0 + threshold E ^ kernelDim ((Node.root m).mat E) ≤ slotCount E := by
  rw [zero_add, slotCount, dimension_eq, Node.mat, Node.root, kernelDim,
    kernel_augMat_empty (K := ℚ) E]
  exact le_rfl

/-- The complete preparation stage for a fixed matrix `E`: clears all box tags and `nonempty`,
runs `nodeStage` from the root, and leaves `decide (partitionBoxes E h ≠ [])` in the register. -/
def prepareStage : Stage (tapeWidth E) :=
  (affineStage 0 0 (ix E (Track.nonempty : Address E))
      (ix_ne E (by simp))).seq
    ((seqList ((List.finRange (slotCount E)).map fun idx =>
        affineStage 0 0 (ix E (Track.boxTag idx : Address E))
          (ix_ne E (by simp)))).seq
      ((nodeStage E (Node.root m) 0 (root_slot_bound E)).seq
        (notStage (zeroStage
          (ix E (Track.nonempty : Address E))))))

theorem linTime_prepareStage : ∃ C, LinTime (prepareStage E) C := by
  unfold prepareStage
  obtain ⟨C₁, hC₁⟩ := exists_uniform_linTime_list (w := tapeWidth E)
    ((List.finRange (slotCount E)).map fun idx =>
      affineStage 0 0 (ix E (Track.boxTag idx : Address E))
        (ix_ne E (by simp)))
    id fun S hS => by
    obtain ⟨idx, -, rfl⟩ := List.mem_map.1 hS
    exact ⟨_, linTime_affine _ _ _ _⟩
  obtain ⟨C₂, hC₂⟩ := linTime_nodeStage E (Node.root m) 0 (root_slot_bound E)
  exact ⟨_, (linTime_affine _ _ _ _).seq
    ((linTime_seqList _ C₁ hC₁).seq (hC₂.seq (linTime_zero _).not))⟩

/-- Full preparation stage including the constant-time sign-extension headroom `headroom E`. -/
def fullPrepareStage : Stage (tapeWidth E) :=
  (extendManyStage (headroom E)).seq (prepareStage E)

/-- The fixed bit-machine program for preparing the box representation of `E`:
scans the encoded input to rest, adds constant headroom, and executes `prepareStage E`. -/
def prepareProg : Prog :=
  .seq (.scan (.step .right)) (fullPrepareStage E).prog

end Stages

/-! ## Correctness, uniform bit-length bounds, and linear-time execution -/

section Correctness

variable {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)

/-- Tape invariant: marked, at least `inputLen h + headroom E` cells, and `rhs` tracks hold `h`. -/
def ValidTape (h : Fin k → ℤ) (cs : List (Cell (tapeWidth E))) : Prop :=
  Marked cs ∧
  inputLen h + headroom E ≤ cs.length ∧
  ∀ r : Fin k, num (ix E (Track.rhs r : Address E)) cs = h r

/-- Node invariant: all fixed coordinate values are strictly below `threshold E`. -/
def NodeValid (n : Node m) : Prop :=
  ∀ j ∈ n.fixed, n.val j < threshold E

theorem nodeValid_root : NodeValid E (Node.root m) := by
  intro j hj; simp [Node.root] at hj

theorem nodeValid_fix {n : Node m} (hn : NodeValid E n) (j : Fin m) {t : ℕ}
    (ht : t < threshold E) : NodeValid E (n.fix j t) := by
  intro i hi
  simp only [Node.fix, Finset.mem_insert] at hi
  rcases hi with rfl | hi'
  · simp [Node.fix, ht]
  · by_cases hij : i = j
    · subst hij; simp [Node.fix, ht]
    · simp [Node.fix, Function.update_of_ne hij, hn i hi']

theorem validTape_of_preserves {h : Fin k → ℤ} {S : Stage (tapeWidth E)} {C : ℕ}
    (hL : LinTime S C)
    (hP : Preserves S (fun tr => ∃ r : Fin k, tr = ix E (Track.rhs r :
      Address E)))
    {cs : List (Cell (tapeWidth E))} (hv : ValidTape E h cs) : ValidTape E h (S.out cs) :=
  ⟨S.marked cs hv.1, by rw [(hL cs hv.1).1]; exact hv.2.1,
    fun r => (hP.num_eq hv.1 ⟨r, rfl⟩).trans (hv.2.2 r)⟩

theorem inRange_mulVec_of_bound {p : ℕ} {M : Matrix (Fin p) (Fin (k + m)) ℤ}
    (hM : matRowBound M ≤ maxMatBound E) {n : Node m} (hn : NodeValid E n)
    {h : Fin k → ℤ} {N : ℕ} (hN : inputLen h + headroom E ≤ N) (i : Fin p) :
    InRange N ((M *ᵥ n.rhs h) i) := by
  refine inRange_of_natAbs_le_scale hN ?_
  calc ((M *ᵥ n.rhs h) i).natAbs
      ≤ matRowBound M * threshold E * 2 ^ inputLen h :=
        natAbs_mulVec_augRhs_le M n h (one_le_threshold E) hn i
    _ ≤ maxMatBound E * threshold E * 2 ^ inputLen h :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM)
    _ ≤ scaleConst E * 2 ^ inputLen h := by
        refine Nat.mul_le_mul_right _ ?_
        unfold scaleConst; nlinarith

theorem inRange_zero {h : Fin k → ℤ} {N : ℕ} (hN : inputLen h + headroom E ≤ N) :
    InRange N 0 :=
  inRange_of_natAbs_le_scale hN (by simp)

theorem inRange_one {h : Fin k → ℤ} {N : ℕ} (hN : inputLen h + headroom E ≤ N) :
    InRange N 1 := by
  refine inRange_of_natAbs_le_scale hN ?_
  have h1 : 1 ≤ 2 ^ inputLen h := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 1 ≤ scaleConst E := by unfold scaleConst; omega
  simpa using Nat.mul_le_mul h2 h1

theorem feasibleCandStage_spec {n : Node m} (hn : NodeValid E n) (B : Finset (Fin m))
    {h : Fin k → ℤ} {cs : List (Cell (tapeWidth E))} (hv : ValidTape E h cs) :
    (feasibleCandStage E n B).bit cs =
      decide (cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h)) := by
  unfold feasibleCandStage
  let scr1 := ix E (Track.scr1 : Address E)
  let ts₁ := (List.finRange (k + m)).map fun r =>
    eqZeroStage (rhsCoef E (augCoef (resMat E n.fixed B) r))
      (augConst (resMat E n.fixed B) n r) scr1 (ix_ne E (by simp))
  let ts₂ := (List.finRange m).map fun i =>
    notStage (negStage (rhsCoef E (augCoef (vertexNum E n.fixed B) i))
      (augConst (vertexNum E n.fixed B) n i) scr1 (ix_ne E (by simp)))
  have hbit := allStage_bit_of_inv (ts₁ ++ ts₂) (ValidTape E h)
    (fun t => t.bit cs)
    (fun t ht cs' hcs' hv' => by
      simp only [ts₁, ts₂, List.mem_append, List.mem_map, List.mem_finRange, true_and] at ht
      rcases ht with ⟨r, rfl⟩ | ⟨i, rfl⟩
      · exact validTape_of_preserves E (linTime_eqZero _ _ _ _)
          ((preserves_eqZero _ _ _ _ (fun tr => tr ≠ scr1) (fun h => h rfl)).mono
            fun _ ⟨r', hr'⟩ e => by have := ix_inj E (hr'.symm.trans e); cases this) hv'
      · exact validTape_of_preserves E (linTime_neg _ _ _ _).not
          (((preserves_neg _ _ _ _ (fun tr => tr ≠ scr1) (fun h => h rfl)).not).mono
            fun _ ⟨r', hr'⟩ e => by have := ix_inj E (hr'.symm.trans e); cases this) hv')
    (fun t ht cs' _ hv' => by
      simp only [ts₁, ts₂, List.mem_append, List.mem_map, List.mem_finRange, true_and] at ht
      rcases ht with ⟨r, rfl⟩ | ⟨i, rfl⟩
      · have hR₁ := inRange_mulVec_of_bound E (matRowBound_resMat_le E n.fixed B) hn hv'.2.1 r
        have hR₂ := inRange_mulVec_of_bound E (matRowBound_resMat_le E n.fixed B) hn hv.2.1 r
        rw [eqZeroStage_bit _ _ _ (ne_nil_of_marked hv'.1)
              (by rw [affVal_aug E _ n r cs' h hv'.2.2]; exact hR₁),
            eqZeroStage_bit _ _ _ (ne_nil_of_marked hv.1)
              (by rw [affVal_aug E _ n r cs h hv.2.2]; exact hR₂),
            affVal_aug E _ n r cs' h hv'.2.2, affVal_aug E _ n r cs h hv.2.2]
      · have hR₁ := inRange_mulVec_of_bound E (matRowBound_vertexNum_le E n.fixed B) hn hv'.2.1 i
        have hR₂ := inRange_mulVec_of_bound E (matRowBound_vertexNum_le E n.fixed B) hn hv.2.1 i
        rw [notStage_bit, notStage_bit,
            negStage_bit _ _ _ (ne_nil_of_marked hv'.1)
              (by rw [affVal_aug E _ n i cs' h hv'.2.2]; exact hR₁),
            negStage_bit _ _ _ (ne_nil_of_marked hv.1)
              (by rw [affVal_aug E _ n i cs h hv.2.2]; exact hR₂),
            affVal_aug E _ n i cs' h hv'.2.2, affVal_aug E _ n i cs h hv.2.2])
    hv.1 hv
  change (allStage (ts₁ ++ ts₂)).bit cs = _
  rw [hbit]
  refine decide_eq_decide.2 ?_
  rw [cand_mem_poly_iff]
  constructor
  · intro hall
    refine ⟨fun r => ?_, fun i => ?_⟩
    · have h1 := hall _ (List.mem_append_left _ (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩))
      have hR := inRange_mulVec_of_bound E (matRowBound_resMat_le E n.fixed B) hn hv.2.1 r
      rw [eqZeroStage_bit _ _ _ (ne_nil_of_marked hv.1)
            (by rw [affVal_aug E _ n r cs h hv.2.2]; exact hR),
          affVal_aug E _ n r cs h hv.2.2] at h1
      simpa using h1
    · have h2 := hall _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))
      have hR := inRange_mulVec_of_bound E (matRowBound_vertexNum_le E n.fixed B) hn hv.2.1 i
      rw [notStage_bit, negStage_bit _ _ _ (ne_nil_of_marked hv.1)
            (by rw [affVal_aug E _ n i cs h hv.2.2]; exact hR),
          affVal_aug E _ n i cs h hv.2.2] at h2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h2
      exact h2
  · rintro ⟨hres, hnn⟩ t ht
    simp only [ts₁, ts₂, List.mem_append, List.mem_map, List.mem_finRange, true_and] at ht
    rcases ht with ⟨r, rfl⟩ | ⟨i, rfl⟩
    · have hR := inRange_mulVec_of_bound E (matRowBound_resMat_le E n.fixed B) hn hv.2.1 r
      rw [eqZeroStage_bit _ _ _ (ne_nil_of_marked hv.1)
            (by rw [affVal_aug E _ n r cs h hv.2.2]; exact hR),
          affVal_aug E _ n r cs h hv.2.2]
      simp [hres r]
    · have hR := inRange_mulVec_of_bound E (matRowBound_vertexNum_le E n.fixed B) hn hv.2.1 i
      rw [notStage_bit, negStage_bit _ _ _ (ne_nil_of_marked hv.1)
            (by rw [affVal_aug E _ n i cs h hv.2.2]; exact hR),
          affVal_aug E _ n i cs h hv.2.2]
      simp [not_lt.2 (hnn i)]

/-- Invariant for the `maxC` tracks during vertex enumeration: each `maxC j` holds a value in
`[0, maxMatBound * K * 2^L]`. -/
def MaxBounded (h : Fin k → ℤ) (cs : List (Cell (tapeWidth E))) : Prop :=
  ∀ j : Fin m, 0 ≤ num (ix E (Track.maxC j : Address E)) cs ∧
    (num (ix E (Track.maxC j : Address E)) cs).natAbs ≤
      maxMatBound E * threshold E * 2 ^ inputLen h

theorem updateCandStage_spec {n : Node m} (hn : NodeValid E n) (B : Finset (Fin m))
    {h : Fin k → ℤ} {cs : List (Cell (tapeWidth E))} (hv : ValidTape E h cs) (hmb : MaxBounded E h cs) :
    let cs' := (updateCandStage E n B).out cs
    ValidTape E h cs' ∧ MaxBounded E h cs' ∧
    (if cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h) then
      num (ix E (Track.found : Address E)) cs' = 1 ∧
      ∀ j : Fin m,
        num (ix E (Track.maxC j : Address E)) cs' =
          max (num (ix E (Track.maxC j : Address E)) cs)
            ((vertexNum E n.fixed B *ᵥ n.rhs h) j)
    else
      num (ix E (Track.found : Address E)) cs' =
        num (ix E (Track.found : Address E)) cs ∧
      ∀ j : Fin m,
        num (ix E (Track.maxC j : Address E)) cs' =
          num (ix E (Track.maxC j : Address E)) cs) := by
  have hfeas := feasibleCandStage_spec E hn B hv
  obtain ⟨C_f, hC_f⟩ := linTime_feasibleCandStage E n B
  set cs₀ := (feasibleCandStage E n B).out cs
  have hv₀ : ValidTape E h cs₀ :=
    validTape_of_preserves E hC_f
      ((preserves_feasibleCandStage E n B).mono fun _ ⟨r, hr⟩ e =>
        absurd (ix_inj E (hr.symm.trans e)) (by simp)) hv
  have hfound₀ : num (ix E (Track.found : Address E)) cs₀ =
      num (ix E (Track.found : Address E)) cs :=
    (preserves_feasibleCandStage E n B).num_eq hv.1
      (fun e => absurd (ix_inj E e) (by simp))
  have hmax₀ : ∀ j : Fin m,
      num (ix E (Track.maxC j : Address E)) cs₀ =
      num (ix E (Track.maxC j : Address E)) cs :=
    fun j => (preserves_feasibleCandStage E n B).num_eq hv.1
      (fun e => absurd (ix_inj E e) (by simp))
  by_cases hmem : cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h)
  · have hstep : ∀ (js : List (Fin m)) (c : List (Cell (tapeWidth E))),
        js.Nodup → ValidTape E h c → MaxBounded E h c →
        let c' := (seqList (js.map fun j =>
          (affineStage (rhsCoef E (augCoef (vertexNum E n.fixed B) j))
              (augConst (vertexNum E n.fixed B) n j)
              (ix E (Track.scr0 : Address E))
              (ix_ne E (by simp))).seq
            (branchStage
              (ltStage
                (ix E (Track.scr0 : Address E))
                (ix E (Track.maxC j : Address E))
                (ix E (Track.scr1 : Address E))
                (ix_ne E (by simp)))
              (affineStage
                (Pi.single (ix E (Track.scr0 : Address E)) 1)
                0 (ix E (Track.maxC j : Address E))
                (ix_ne E (by simp)))
              (constBitStage false)))).out c
        ValidTape E h c' ∧ MaxBounded E h c' ∧
        num (ix E (Track.found : Address E)) c' =
          num (ix E (Track.found : Address E)) c ∧
        (∀ j ∈ js, num (ix E (Track.maxC j : Address E)) c' =
          max (num (ix E (Track.maxC j : Address E)) c)
            ((vertexNum E n.fixed B *ᵥ n.rhs h) j)) ∧
        (∀ j ∉ js, num (ix E (Track.maxC j : Address E)) c' =
          num (ix E (Track.maxC j : Address E)) c) := by
      intro js
      induction js with
      | nil =>
        intro c _ hvc hmc
        exact ⟨hvc, hmc, rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
      | cons j js ih =>
        intro c hnd hvc hmc
        rw [List.nodup_cons] at hnd
        let s_scr := affineStage (rhsCoef E (augCoef (vertexNum E n.fixed B) j))
          (augConst (vertexNum E n.fixed B) n j)
          (ix E (Track.scr0 : Address E))
          (ix_ne E (by simp))
        set c₁ := s_scr.out c
        have hv₁ : ValidTape E h c₁ :=
          validTape_of_preserves E (linTime_affine _ _ _ _)
            (preserves_affine _ _ _ _ _ fun ⟨_, hr⟩ =>
              absurd (ix_inj E hr) (by simp)) hvc
        have hscr0 : num (ix E (Track.scr0 : Address E)) c₁ =
            (vertexNum E n.fixed B *ᵥ n.rhs h) j := by
          have hR := inRange_mulVec_of_bound E (matRowBound_vertexNum_le E n.fixed B) hn hvc.2.1 j
          rw [affineStage_affVal _ _ _ (ne_nil_of_marked hvc.1)
                (by rw [affVal_aug E _ n j c h hvc.2.2]; exact hR),
              affVal_aug E _ n j c h hvc.2.2]
        have hmax₁ : ∀ j' : Fin m,
            num (ix E (Track.maxC j' : Address E)) c₁ =
            num (ix E (Track.maxC j' : Address E)) c :=
          fun j' => (preserves_affine _ _ _ _ (fun tr => tr = ix E (.maxC j'))
            (fun e => absurd (ix_inj E e) (by simp))).num_eq hvc.1 rfl
        have hfound₁ : num (ix E (Track.found : Address E)) c₁ =
            num (ix E (Track.found : Address E)) c :=
          (preserves_affine _ _ _ _ (fun tr => tr = ix E .found)
            (fun e => absurd (ix_inj E e) (by simp))).num_eq hvc.1 rfl
        have hdiffR : InRange c₁.length
            (num (ix E (Track.maxC j : Address E)) c₁ -
             num (ix E (Track.scr0 : Address E)) c₁) := by
          refine inRange_of_natAbs_le_scale hv₁.2.1 ?_
          rw [hmax₁ j, hscr0]
          have h1 := (hmc j).2
          have h2 : ((vertexNum E n.fixed B *ᵥ n.rhs h) j).natAbs ≤
              maxMatBound E * threshold E * 2 ^ inputLen h :=
            (natAbs_mulVec_augRhs_le _ n h (one_le_threshold E) hn j).trans
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (matRowBound_vertexNum_le E n.fixed B)))
          have hsub : (num (ix E (Track.maxC j : Address E)) c -
              (vertexNum E n.fixed B *ᵥ n.rhs h) j).natAbs ≤
              (num (ix E (Track.maxC j : Address E)) c).natAbs +
              ((vertexNum E n.fixed B *ᵥ n.rhs h) j).natAbs := by
            have := Int.natAbs_sub_le (num (ix E (Track.maxC j : Address E)) c)
              ((vertexNum E n.fixed B *ᵥ n.rhs h) j)
            exact this
          have hsc : 2 * (maxMatBound E * threshold E) ≤ scaleConst E := by
            unfold scaleConst; nlinarith
          calc _ ≤ _ := hsub
            _ ≤ 2 * (maxMatBound E * threshold E) * 2 ^ inputLen h := by nlinarith
            _ ≤ scaleConst E * 2 ^ inputLen h := Nat.mul_le_mul_right _ hsc
        let s_lt := ltStage
          (ix E (Track.scr0 : Address E))
          (ix E (Track.maxC j : Address E))
          (ix E (Track.scr1 : Address E))
          (ix_ne E (by simp))
        have hlt_bit : s_lt.bit c₁ =
            decide (num (ix E (Track.maxC j : Address E)) c <
              (vertexNum E n.fixed B *ᵥ n.rhs h) j) := by
          rw [ltStage_bit (fun e => absurd (ix_inj E e) (by simp)) _
                (ne_nil_of_marked hv₁.1) hdiffR, hmax₁ j, hscr0]
        set c₂ := (branchStage s_lt
          (affineStage
            (Pi.single (ix E (Track.scr0 : Address E)) 1)
            0 (ix E (Track.maxC j : Address E))
            (ix_ne E (by simp)))
          (constBitStage false)).out c₁
        have hv₂ : ValidTape E h c₂ :=
          validTape_of_preserves E
            ((linTime_lt _ _ _ _).branch (linTime_affine _ _ _ _) (linTime_constBit false))
            ((preserves_lt _ _ _ _ _ fun ⟨_, hr⟩ => absurd (ix_inj E hr) (by simp)).branch
              (preserves_affine _ _ _ _ _ fun ⟨_, hr⟩ => absurd (ix_inj E hr) (by simp))
              (preserves_constBit false _)) hv₁
        have hfound₂ : num (ix E (Track.found : Address E)) c₂ =
            num (ix E (Track.found : Address E)) c := by
          rw [← hfound₁]
          exact ((preserves_lt _ _ _ _ (fun tr => tr = ix E .found)
            (fun e => absurd (ix_inj E e) (by simp))).branch
              (preserves_affine _ _ _ _ _ (fun e => absurd (ix_inj E e) (by simp)))
              (preserves_constBit false _)).num_eq hv₁.1 rfl
        have hmax₂_ne : ∀ j' : Fin m, j' ≠ j →
            num (ix E (Track.maxC j' : Address E)) c₂ =
            num (ix E (Track.maxC j' : Address E)) c := by
          intro j' hj'
          rw [← hmax₁ j']
          exact ((preserves_lt _ _ _ _ (fun tr => tr = ix E (.maxC j'))
            (fun e => absurd (ix_inj E e) (by simp))).branch
              (preserves_affine _ _ _ _ _ (fun e => hj' (Track.maxC.inj (ix_inj E e)).symm))
              (preserves_constBit false _)).num_eq hv₁.1 rfl
        have hmax₂_eq : num (ix E (Track.maxC j : Address E)) c₂ =
            max (num (ix E (Track.maxC j : Address E)) c)
              ((vertexNum E n.fixed B *ᵥ n.rhs h) j) := by
          dsimp only [c₂, branchStage]
          rw [hlt_bit]
          by_cases hlt : num (ix E (Track.maxC j : Address E)) c <
              (vertexNum E n.fixed B *ᵥ n.rhs h) j
          · simp only [hlt, decide_true, ↓reduceIte]
            have hlt_len : (s_lt.out c₁).length = c₁.length := (linTime_lt _ _ _ _ c₁ hv₁.1).1
            have hscr_lt : num (ix E (Track.scr0 : Address E)) (s_lt.out c₁) =
                (vertexNum E n.fixed B *ᵥ n.rhs h) j := by
              rw [← hscr0]
              exact (preserves_lt _ _ _ _ (fun tr => tr = ix E .scr0)
                (fun e => absurd (ix_inj E e) (by simp))).num_eq hv₁.1 rfl
            have haff : affVal (Pi.single (ix E (Track.scr0 : Address E)) 1)
                0 (s_lt.out c₁) = (vertexNum E n.fixed B *ᵥ n.rhs h) j := by
              simp [affVal, Pi.single_apply, hscr_lt]
            have hR := inRange_mulVec_of_bound E (matRowBound_vertexNum_le E n.fixed B) hn
              (hlt_len ▸ hv₁.2.1) j
            rw [affineStage_affVal _ _ _ (ne_nil_of_marked (s_lt.marked c₁ hv₁.1)) (haff ▸ hR),
                haff, max_eq_right hlt.le]
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, constBitStage]
            have hmax_lt : num (ix E (Track.maxC j : Address E)) (s_lt.out c₁) =
                num (ix E (Track.maxC j : Address E)) c := by
              rw [← hmax₁ j]
              exact (preserves_lt _ _ _ _ (fun tr => tr = ix E (.maxC j))
                (fun e => absurd (ix_inj E e) (by simp))).num_eq hv₁.1 rfl
            rw [hmax_lt, max_eq_left (not_lt.1 hlt)]
        have hmb₂ : MaxBounded E h c₂ := by
          intro j'
          by_cases hj' : j' = j
          · subst hj'; rw [hmax₂_eq]
            have hnn : 0 ≤ (vertexNum E n.fixed B *ᵥ n.rhs h) j' :=
              ((cand_mem_poly_iff E n B h).1 hmem).2 j'
            have hbd : ((vertexNum E n.fixed B *ᵥ n.rhs h) j').natAbs ≤
                maxMatBound E * threshold E * 2 ^ inputLen h :=
              (natAbs_mulVec_augRhs_le _ n h (one_le_threshold E) hn j').trans
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (matRowBound_vertexNum_le E n.fixed B)))
            refine ⟨le_trans (hmc j').1 (le_max_left _ _), ?_⟩
            rcases le_total
              (num (ix E (Track.maxC j' : Address E)) c)
              ((vertexNum E n.fixed B *ᵥ n.rhs h) j') with hle | hle
            · rw [max_eq_right hle]; exact hbd
            · rw [max_eq_left hle]; exact (hmc j').2
          · rw [hmax₂_ne j' hj']; exact hmc j'
        obtain ⟨hv₃, hmb₃, hf₃, hmem₃, hnmem₃⟩ := ih c₂ hnd.2 hv₂ hmb₂
        refine ⟨hv₃, hmb₃, hf₃.trans hfound₂, fun j' hj' => ?_, fun j' hj' => ?_⟩
        · change num _ ((seqList (js.map _)).out c₂) = _
          rcases List.mem_cons.1 hj' with rfl | hj''
          · rw [hnmem₃ j' hnd.1, hmax₂_eq]
          · have hne : j' ≠ j := fun e => hnd.1 (e ▸ hj'')
            rw [hmem₃ j' hj'', hmax₂_ne j' hne]
        · change num _ ((seqList (js.map _)).out c₂) = _
          have hne : j' ≠ j := fun e => hj' (by simp [e])
          have hnin : j' ∉ js := fun hm => hj' (by simp [hm])
          rw [hnmem₃ j' hnin, hmax₂_ne j' hne]
    -- Apply `hstep` after setting `found := 1`
    set c_f := (affineStage 0 1
      (ix E (Track.found : Address E))
      (ix_ne E (by simp))).out cs₀
    have hv_f : ValidTape E h c_f :=
      validTape_of_preserves E (linTime_affine _ _ _ _)
        (preserves_affine _ _ _ _ _ fun ⟨_, hr⟩ => by
          have := ix_inj E hr; cases this) hv₀
    have hfound_f : num (ix E (Track.found : Address E)) c_f = 1 := by
      have haff : affVal (0 : Fin (tapeWidth E) → ℤ) 1 cs₀ = 1 := by simp [affVal]
      rw [affineStage_affVal _ _ _ (ne_nil_of_marked hv₀.1)
            (by rw [haff]; exact inRange_one E hv₀.2.1), haff]
    have hmax_f : ∀ j : Fin m,
        num (ix E (Track.maxC j : Address E)) c_f =
        num (ix E (Track.maxC j : Address E)) cs := by
      intro j
      rw [← hmax₀ j]
      exact (preserves_affine _ _ _ _
        (fun tr => tr = ix E (Track.maxC j : Address E))
        (fun e => by have := ix_inj E e; cases this)).num_eq hv₀.1 rfl
    have hmb_f : MaxBounded E h c_f := fun j => by rw [hmax_f j]; exact hmb j
    obtain ⟨hv_end, hmb_end, hf_end, hmax_end, _⟩ :=
      hstep (List.finRange m) c_f (List.nodup_finRange m) hv_f hmb_f
    have hcs' : (updateCandStage E n B).out cs =
        (seqList ((List.finRange m).map fun j =>
          (affineStage (rhsCoef E (augCoef (vertexNum E n.fixed B) j))
              (augConst (vertexNum E n.fixed B) n j)
              (ix E (Track.scr0 : Address E))
              (ix_ne E (by simp))).seq
            (branchStage
              (ltStage
                (ix E (Track.scr0 : Address E))
                (ix E (Track.maxC j : Address E))
                (ix E (Track.scr1 : Address E))
                (ix_ne E (by simp)))
              (affineStage
                (Pi.single (ix E (Track.scr0 : Address E)) 1)
                0 (ix E (Track.maxC j : Address E))
                (ix_ne E (by simp)))
              (constBitStage false)))).out c_f := by
      simp [updateCandStage, branchStage, hfeas, hmem, c_f, cs₀, Stage.seq, scaledVertex_eq]
    dsimp only
    rw [hcs', ite_eq_left_iff.2 (fun h' => absurd hmem h')]
    exact ⟨hv_end, hmb_end, hf_end.trans hfound_f,
      fun j => (hmax_end j (List.mem_finRange j)).trans (by rw [hmax_f j])⟩
  · have hcs' : (updateCandStage E n B).out cs = cs₀ := by
      simp [updateCandStage, branchStage, constBitStage, hfeas, hmem, cs₀]
    dsimp only
    rw [hcs', ite_eq_right_iff.2 (fun h' => absurd h' hmem)]
    exact ⟨hv₀, fun j => by rw [hmax₀ j]; exact hmb j, hfound₀, hmax₀⟩

/-- After `evalVerticesStage E n`, `found = 1` iff `feasible ℚ (n.mat E) (n.rhs h)` is nonempty,
and `maxC j = D_V * maxCoord ℚ (n.mat E) (n.rhs h) j` for every `j`. -/
theorem evalVerticesStage_spec {n : Node m} (hn : NodeValid E n)
    {h : Fin k → ℤ} {cs : List (Cell (tapeWidth E))} (hv : ValidTape E h cs) :
    let cs' := (evalVerticesStage E n).out cs
    ValidTape E h cs' ∧ MaxBounded E h cs' ∧
    num (ix E (Track.found : Address E)) cs' =
      (if (feasible ℚ (n.mat E) (n.rhs h)).Nonempty then 1 else 0) ∧
    ∀ j : Fin m,
      ((num (ix E (Track.maxC j : Address E)) cs' : ℤ) : ℚ) =
        (vertexDen E : ℚ) * maxCoord ℚ (n.mat E) (n.rhs h) j := by
  -- Step 1: clearing `found := 0` and `maxC j := 0`
  set cs₁ := (affineStage 0 0
    (ix E (Track.found : Address E))
    (ix_ne E (by simp))).out cs
  have hv₁ : ValidTape E h cs₁ :=
    validTape_of_preserves E (linTime_affine _ _ _ _)
      (preserves_affine _ _ _ _ _ fun ⟨_, hr⟩ => by have := ix_inj E hr; cases this) hv
  have hfound₁ : num (ix E (Track.found : Address E)) cs₁ = 0 := by
    have haff : affVal (0 : Fin (tapeWidth E) → ℤ) 0 cs = 0 := by simp [affVal]
    rw [affineStage_affVal _ _ _ (ne_nil_of_marked hv.1)
          (by rw [haff]; exact inRange_zero E hv.2.1), haff]
  have hclr : ∀ (js : List (Fin m)) (c : List (Cell (tapeWidth E))),
      ValidTape E h c →
      let c' := (seqList (js.map fun j =>
        affineStage 0 0 (ix E (Track.maxC j : Address E))
          (ix_ne E (by simp)))).out c
      ValidTape E h c' ∧
      num (ix E (Track.found : Address E)) c' =
        num (ix E (Track.found : Address E)) c ∧
      (∀ j ∈ js, num (ix E (Track.maxC j : Address E)) c' = 0) ∧
      (∀ j ∉ js, num (ix E (Track.maxC j : Address E)) c' =
        num (ix E (Track.maxC j : Address E)) c) := by
    intro js
    induction js with
    | nil => intro c hvc; exact ⟨hvc, rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
    | cons j js ih =>
      intro c hvc
      set c₁ := (affineStage 0 0
        (ix E (Track.maxC j : Address E))
        (ix_ne E (by simp))).out c
      have hv_c₁ : ValidTape E h c₁ :=
        validTape_of_preserves E (linTime_affine _ _ _ _)
          (preserves_affine _ _ _ _ _ fun ⟨_, hr⟩ => by
            have := ix_inj E hr; cases this) hvc
      have hf_c₁ : num (ix E (Track.found : Address E)) c₁ =
          num (ix E (Track.found : Address E)) c :=
        (preserves_affine _ _ _ _
          (fun tr => tr = ix E (Track.found : Address E))
          (fun e => by have := ix_inj E e; cases this)).num_eq hvc.1 rfl
      have h0_c₁ : num (ix E (Track.maxC j : Address E)) c₁ = 0 := by
        have haff : affVal (0 : Fin (tapeWidth E) → ℤ) 0 c = 0 := by simp [affVal]
        rw [affineStage_affVal _ _ _ (ne_nil_of_marked hvc.1)
              (by rw [haff]; exact inRange_zero E hvc.2.1), haff]
      have hne_c₁ : ∀ j' : Fin m, j' ≠ j →
          num (ix E (Track.maxC j' : Address E)) c₁ =
          num (ix E (Track.maxC j' : Address E)) c :=
        fun j' hj' => (preserves_affine _ _ _ _
          (fun tr => tr = ix E (Track.maxC j' : Address E))
          (fun e => hj' (Track.maxC.inj (ix_inj E e)).symm)).num_eq hvc.1 rfl
      obtain ⟨hv₂, hf₂, hmem₂, hnmem₂⟩ := ih c₁ hv_c₁
      refine ⟨hv₂, hf₂.trans hf_c₁, fun j' hj' => ?_, fun j' hj' => ?_⟩
      · change num _ ((seqList (js.map _)).out c₁) = 0
        rcases List.mem_cons.1 hj' with rfl | hj''
        · by_cases hm : j' ∈ js
          · exact hmem₂ j' hm
          · rw [hnmem₂ j' hm, h0_c₁]
        · exact hmem₂ j' hj''
      · change num _ ((seqList (js.map _)).out c₁) = _
        have hne : j' ≠ j := fun e => hj' (by simp [e])
        have hnin : j' ∉ js := fun hm => hj' (by simp [hm])
        rw [hnmem₂ j' hnin, hne_c₁ j' hne]
  obtain ⟨hv₂, hf₂, hzero₂, _⟩ := hclr (List.finRange m) cs₁ hv₁
  set cs₂ := (seqList ((List.finRange m).map fun j =>
    affineStage 0 0 (ix E (Track.maxC j : Address E))
      (ix_ne E (by simp)))).out cs₁
  have hfound₂ : num (ix E (Track.found : Address E)) cs₂ = 0 :=
    hf₂.trans hfound₁
  have hmb₂ : MaxBounded E h cs₂ := fun j => by
    rw [hzero₂ j (List.mem_finRange j)]; simp
  -- Step 2: loop over `bs : List (Finset (Fin m))`
  have hloop : ∀ (bs : List (Finset (Fin m))) (c : List (Cell (tapeWidth E))),
      ValidTape E h c → MaxBounded E h c →
      let c' := (seqList (bs.map (updateCandStage E n))).out c
      ValidTape E h c' ∧ MaxBounded E h c' ∧
      (num (ix E (Track.found : Address E)) c' =
        if ∃ B ∈ bs, cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h) then 1
        else num (ix E (Track.found : Address E)) c) ∧
      (∀ j : Fin m,
        num (ix E (Track.maxC j : Address E)) c' =
          bs.foldl (fun acc B =>
            if cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h) then
              max acc ((vertexNum E n.fixed B *ᵥ n.rhs h) j)
            else acc)
            (num (ix E (Track.maxC j : Address E)) c)) := by
    intro bs
    induction bs with
    | nil =>
      intro c hvc hmc
      exact ⟨hvc, hmc, by simp [seqList, constBitStage], fun _ => rfl⟩
    | cons B bs ih =>
      intro c hvc hmc
      obtain ⟨hv_u, hmb_u, hspec_u⟩ := updateCandStage_spec E hn B hvc hmc
      set c₁ := (updateCandStage E n B).out c
      obtain ⟨hv_r, hmb_r, hf_r, hmax_r⟩ := ih c₁ hv_u hmb_u
      refine ⟨hv_r, hmb_r, ?_, fun j => ?_⟩
      · change num _ ((seqList (bs.map _)).out c₁) = _
        rw [hf_r]
        by_cases hB : cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h)
        · rw [ite_eq_left_iff.2 (fun h' => absurd hB h')] at hspec_u
          have hex : ∃ B' ∈ B :: bs, cand ℚ (n.mat E) (n.rhs h) B' ∈ poly ℚ (n.mat E) (n.rhs h) :=
            ⟨B, by simp, hB⟩
          rw [ite_eq_left_iff.2 (fun h' => absurd hex h')]
          split_ifs
          · rfl
          · exact hspec_u.1
        · rw [ite_eq_right_iff.2 (fun h' => absurd h' hB)] at hspec_u
          have hiff : (∃ B' ∈ B :: bs, cand ℚ (n.mat E) (n.rhs h) B' ∈ poly ℚ (n.mat E) (n.rhs h)) ↔
              (∃ B' ∈ bs, cand ℚ (n.mat E) (n.rhs h) B' ∈ poly ℚ (n.mat E) (n.rhs h)) := by
            constructor
            · rintro ⟨B', hB', hmem'⟩
              rcases List.mem_cons.1 hB' with rfl | hB''
              · exact absurd hmem' hB
              · exact ⟨B', hB'', hmem'⟩
            · rintro ⟨B', hB', hmem'⟩
              exact ⟨B', by simp [hB'], hmem'⟩
          rw [hspec_u.1]
          by_cases h2 : ∃ B' ∈ bs, cand ℚ (n.mat E) (n.rhs h) B' ∈ poly ℚ (n.mat E) (n.rhs h)
          · have h1 : ∃ B' ∈ B :: bs, cand ℚ (n.mat E) (n.rhs h) B' ∈ poly ℚ (n.mat E) (n.rhs h) :=
              hiff.2 h2
            simp only [h1, h2, ↓reduceIte]
          · have h1 : ¬ ∃ B' ∈ B :: bs, cand ℚ (n.mat E) (n.rhs h) B' ∈ poly ℚ (n.mat E) (n.rhs h) :=
              fun hx => h2 (hiff.1 hx)
            simp only [h1, h2, ↓reduceIte]
      · change num _ ((seqList (bs.map _)).out c₁) = _
        simp only [List.foldl_cons]
        rw [hmax_r j]
        by_cases hB : cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h)
        · rw [ite_eq_left_iff.2 (fun h' => absurd hB h')] at hspec_u ⊢
          rw [hspec_u.2 j]
        · rw [ite_eq_right_iff.2 (fun h' => absurd h' hB)] at hspec_u ⊢
          rw [hspec_u.2 j]
  obtain ⟨hv_end, hmb_end, hf_end, hmax_end⟩ := hloop (basesList (n.mat E)) cs₂ hv₂ hmb₂
  have hex_iff : (∃ B ∈ basesList (n.mat E),
        cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h)) ↔
      (feasible ℚ (n.mat E) (n.rhs h)).Nonempty := by
    constructor
    · rintro ⟨B, hB, hmem⟩
      exact ⟨cand ℚ (n.mat E) (n.rhs h) B, mem_feasible.2 ⟨⟨B, mem_basesList_iff.1 hB, rfl⟩, hmem⟩⟩
    · rintro ⟨c, hc⟩
      obtain ⟨⟨B, hB, rfl⟩, hmem⟩ := mem_feasible.1 hc
      exact ⟨B, mem_basesList_iff.2 hB, hmem⟩
  refine ⟨hv_end, hmb_end, ?_, fun j => ?_⟩
  · change num _ ((seqList ((basesList (n.mat E)).map (updateCandStage E n))).out cs₂) = _
    rw [hf_end, hfound₂]
    simp [hex_iff]
  · change ((num _ ((seqList ((basesList (n.mat E)).map (updateCandStage E n))).out cs₂) : ℤ) : ℚ) = _
    rw [hmax_end j, hzero₂ j (List.mem_finRange j)]
    -- Prove the foldl computes `D_V * maxCoord`
    have hfold_ge : ∀ (bs : List (Finset (Fin m))) (init : ℤ),
        init ≤ bs.foldl (fun acc B =>
          if cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h) then
            max acc ((vertexNum E n.fixed B *ᵥ n.rhs h) j)
          else acc) init := by
      intro bs
      induction bs with
      | nil => intro init; exact le_rfl
      | cons B bs ih =>
        intro init
        simp only [List.foldl_cons]
        split_ifs
        · exact (le_max_left _ _).trans (ih _)
        · exact ih _
    have hfold_mem : ∀ (bs : List (Finset (Fin m))) (init : ℤ) (B : Finset (Fin m)),
        B ∈ bs → cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h) →
        (vertexNum E n.fixed B *ᵥ n.rhs h) j ≤ bs.foldl (fun acc B =>
          if cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h) then
            max acc ((vertexNum E n.fixed B *ᵥ n.rhs h) j)
          else acc) init := by
      intro bs
      induction bs with
      | nil => intro _ _ h; simp at h
      | cons B' bs ih =>
        intro init B hB hmem
        simp only [List.foldl_cons]
        rcases List.mem_cons.1 hB with rfl | hB'
        · rw [ite_eq_left_iff.2 (fun h' => absurd hmem h')]
          exact (le_max_right _ _).trans (hfold_ge bs _)
        · split_ifs
          · exact ih _ B hB' hmem
          · exact ih _ B hB' hmem
    have hfold_le : ∀ (bs : List (Finset (Fin m))) (init : ℤ) (U : ℚ),
        (init : ℚ) ≤ U →
        (∀ B ∈ bs, cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h) →
          ((vertexNum E n.fixed B *ᵥ n.rhs h) j : ℚ) ≤ U) →
        ((bs.foldl (fun acc B =>
          if cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h) then
            max acc ((vertexNum E n.fixed B *ᵥ n.rhs h) j)
          else acc) init : ℤ) : ℚ) ≤ U := by
      intro bs
      induction bs with
      | nil => intro init U hU _; exact hU
      | cons B bs ih =>
        intro init U hU hall
        simp only [List.foldl_cons]
        split_ifs with hB
        · refine ih _ U ?_ (fun B' hB' => hall B' (by simp [hB']))
          push_cast
          exact max_le hU (hall B (by simp) hB)
        · exact ih _ U hU (fun B' hB' => hall B' (by simp [hB']))
    have hD : (0 : ℚ) < vertexDen E := by exact_mod_cast vertexDen_pos E
    by_cases hne : (feasible ℚ (n.mat E) (n.rhs h)).Nonempty
    · refine le_antisymm ?_ ?_
      · refine hfold_le (basesList (n.mat E)) 0 _ ?_ ?_
        · have hM0 : 0 ≤ maxCoord ℚ (n.mat E) (n.rhs h) j := by
            obtain ⟨c, hc⟩ := hne
            exact ((mem_feasible.1 hc).2.2 j).trans (le_maxCoord hc j)
          exact mul_nonneg hD.le hM0
        · intro B hB hmem
          rw [cast_vertexNum_mulVec]
          exact mul_le_mul_of_nonneg_left
            (le_maxCoord (mem_feasible.2 ⟨⟨B, mem_basesList_iff.1 hB, rfl⟩, hmem⟩) j) hD.le
      · obtain ⟨c, hc, hcj⟩ := exists_feasible_maxCoord (feasible_nonempty_iff.1 hne) j
        obtain ⟨⟨B, hB, rfl⟩, hmem⟩ := mem_feasible.1 hc
        rw [← hcj, ← cast_vertexNum_mulVec]
        exact_mod_cast hfold_mem (basesList (n.mat E)) 0 B (mem_basesList_iff.2 hB) hmem
    · have hM0 : maxCoord ℚ (n.mat E) (n.rhs h) j = 0 := by simp [maxCoord, hne]
      rw [hM0, mul_zero]
      refine le_antisymm ?_ ?_
      · refine hfold_le (basesList (n.mat E)) 0 0 (by simp) fun B hB hmem => ?_
        exact absurd ⟨_, mem_feasible.2 ⟨⟨B, mem_basesList_iff.1 hB, rfl⟩, hmem⟩⟩ hne
      · exact_mod_cast hfold_ge (basesList (n.mat E)) 0

/-- Combined invariant at a feasible node after `evalVerticesStage E n`. -/
def NodeReady (n : Node m) (h : Fin k → ℤ) (cs : List (Cell (tapeWidth E))) : Prop :=
  ValidTape E h cs ∧ MaxBounded E h cs ∧
  ∀ j : Fin m,
    ((num (ix E (Track.maxC j : Address E)) cs : ℤ) : ℚ) =
      (vertexDen E : ℚ) * maxCoord ℚ (n.mat E) (n.rhs h) j

theorem nodeReady_of_preserves_scr1 {n : Node m} {h : Fin k → ℤ} {S : Stage (tapeWidth E)} {C : ℕ}
    (hL : LinTime S C)
    (hP : Preserves S (fun tr => tr ≠ ix E (Track.scr1 :
      Address E)))
    {cs : List (Cell (tapeWidth E))} (hr : NodeReady E n h cs) : NodeReady E n h (S.out cs) := by
  have hmax : ∀ j : Fin m,
      num (ix E (Track.maxC j : Address E)) (S.out cs) =
      num (ix E (Track.maxC j : Address E)) cs :=
    fun j => hP.num_eq hr.1.1 (fun e => absurd (ix_inj E e) (by simp))
  refine ⟨validTape_of_preserves E hL (hP.mono fun _ ⟨_, h⟩ e =>
      absurd (ix_inj E (h.symm.trans e)) (by simp)) hr.1,
    fun j => by rw [hmax j]; exact hr.2.1 j,
    fun j => by rw [hmax j]; exact hr.2.2 j⟩

theorem leMaxStage_spec {n : Node m} {h : Fin k → ℤ} {cs : List (Cell (tapeWidth E))}
    (hr : NodeReady E n h cs) (i j : Fin m) :
    (leMaxStage E i j).bit cs =
      decide (toLex (maxCoord ℚ (n.mat E) (n.rhs h) i, i) ≤
        toLex (maxCoord ℚ (n.mat E) (n.rhs h) j, j)) := by
  have hD : (0 : ℚ) < vertexDen E := by exact_mod_cast vertexDen_pos E
  have hdiffR : ∀ a b : Fin m,
      InRange cs.length
        (num (ix E (Track.maxC a : Address E)) cs -
         num (ix E (Track.maxC b : Address E)) cs) := by
    intro a b
    refine inRange_of_natAbs_le_scale hr.1.2.1 ?_
    have h1 := (hr.2.1 a).2
    have h2 := (hr.2.1 b).2
    have hsub := Int.natAbs_sub_le
      (num (ix E (Track.maxC a : Address E)) cs)
      (num (ix E (Track.maxC b : Address E)) cs)
    have hsc : 2 * (maxMatBound E * threshold E) ≤ scaleConst E := by
      unfold scaleConst; nlinarith
    calc _ ≤ _ := hsub
      _ ≤ 2 * (maxMatBound E * threshold E) * 2 ^ inputLen h := by nlinarith
      _ ≤ scaleConst E * 2 ^ inputLen h := Nat.mul_le_mul_right _ hsc
  have hlt_iff : ∀ a b : Fin m,
      (num (ix E (Track.maxC a : Address E)) cs <
       num (ix E (Track.maxC b : Address E)) cs) ↔
      maxCoord ℚ (n.mat E) (n.rhs h) a < maxCoord ℚ (n.mat E) (n.rhs h) b := by
    intro a b
    have hq : ((num (ix E (Track.maxC a : Address E)) cs : ℤ) : ℚ) <
        ((num (ix E (Track.maxC b : Address E)) cs : ℤ) : ℚ) ↔
        maxCoord ℚ (n.mat E) (n.rhs h) a < maxCoord ℚ (n.mat E) (n.rhs h) b := by
      rw [hr.2.2 a, hr.2.2 b, mul_lt_mul_iff_right₀ hD]
    exact_mod_cast hq
  unfold leMaxStage
  by_cases heq : i = j
  · subst heq; simp [constBitStage]
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' heq)]
    by_cases hij : i < j
    · rw [ite_eq_left_iff.2 (fun h' => absurd hij h'), notStage_bit,
          ltStage_bit (fun e => heq (Track.maxC.inj (ix_inj E e))) _
            (ne_nil_of_marked hr.1.1) (hdiffR j i)]
      have hdec : decide (num (ix E (Track.maxC j : Address E)) cs <
            num (ix E (Track.maxC i : Address E)) cs) =
          decide (maxCoord ℚ (n.mat E) (n.rhs h) j < maxCoord ℚ (n.mat E) (n.rhs h) i) :=
        decide_eq_decide.2 (hlt_iff j i)
      rw [hdec]
      by_cases hlt : maxCoord ℚ (n.mat E) (n.rhs h) j < maxCoord ℚ (n.mat E) (n.rhs h) i
      · simp only [hlt, decide_true, Bool.not_true, Prod.Lex.toLex_le_toLex]
        symm; rw [decide_eq_false_iff_not]; push Not
        exact ⟨hlt.le, fun h => absurd h hlt.ne'⟩
      · simp only [hlt, decide_false, Bool.not_false, Prod.Lex.toLex_le_toLex]
        symm; rw [decide_eq_true_eq]
        rcases lt_or_eq_of_le (not_lt.1 hlt) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hij.le⟩
    · rw [ite_eq_right_iff.2 (fun h' => absurd h' hij)]
      have hne : j ≠ i := fun e => heq e.symm
      have hji : j < i := lt_of_le_of_ne (not_lt.1 hij) hne
      rw [ltStage_bit (fun e => hne (Track.maxC.inj (ix_inj E e))) _
            (ne_nil_of_marked hr.1.1) (hdiffR i j)]
      have hdec : decide (num (ix E (Track.maxC i : Address E)) cs <
            num (ix E (Track.maxC j : Address E)) cs) =
          decide (maxCoord ℚ (n.mat E) (n.rhs h) i < maxCoord ℚ (n.mat E) (n.rhs h) j) :=
        decide_eq_decide.2 (hlt_iff i j)
      rw [hdec]
      simp only [Prod.Lex.toLex_le_toLex]
      refine decide_eq_decide.2 ?_
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, hle⟩)
        · exact h
        · exact absurd hle (not_le.2 hji)

theorem ltKStage_spec {n : Node m} {h : Fin k → ℤ} {cs : List (Cell (tapeWidth E))}
    (hr : NodeReady E n h cs) (j : Fin m) :
    (ltKStage E j).bit cs =
      decide (maxCoord ℚ (n.mat E) (n.rhs h) j < (threshold E : ℚ)) := by
  have hD : (0 : ℚ) < vertexDen E := by exact_mod_cast vertexDen_pos E
  have haff : affVal
      (Pi.single (ix E (Track.maxC j : Address E)) 1)
      (-((vertexDen E * threshold E : ℕ) : ℤ)) cs =
      num (ix E (Track.maxC j : Address E)) cs -
        ((vertexDen E * threshold E : ℕ) : ℤ) := by
    simp [affVal, Pi.single_apply]; ring
  have hR : InRange cs.length (affVal
      (Pi.single (ix E (Track.maxC j : Address E)) 1)
      (-((vertexDen E * threshold E : ℕ) : ℤ)) cs) := by
    rw [haff]
    refine inRange_of_natAbs_le_scale hr.1.2.1 ?_
    have h1 := (hr.2.1 j).2
    have h2 : 1 ≤ 2 ^ inputLen h := Nat.one_le_pow _ _ (by norm_num)
    have hsub := Int.natAbs_sub_le
      (num (ix E (Track.maxC j : Address E)) cs)
      ((vertexDen E * threshold E : ℕ) : ℤ)
    simp only [Int.natAbs_natCast] at hsub
    have hsc : maxMatBound E * threshold E + vertexDen E * threshold E ≤
        scaleConst E := by
      unfold scaleConst; rw [vertexScale_eq]; nlinarith [one_le_threshold E]
    have hvd : vertexDen E * threshold E ≤
        vertexDen E * threshold E * 2 ^ inputLen h :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
    calc _ ≤ _ := hsub
      _ ≤ maxMatBound E * threshold E * 2 ^ inputLen h +
          vertexDen E * threshold E * 2 ^ inputLen h := by omega
      _ = (maxMatBound E * threshold E + vertexDen E * threshold E) *
          2 ^ inputLen h := by ring
      _ ≤ scaleConst E * 2 ^ inputLen h := Nat.mul_le_mul_right _ hsc
  rw [ltKStage, vertexScale_eq, negStage_bit _ _ _ (ne_nil_of_marked hr.1.1) hR, haff]
  refine decide_eq_decide.2 ?_
  have hq : ((num (ix E (Track.maxC j : Address E)) cs -
      ((vertexDen E * threshold E : ℕ) : ℤ) : ℤ) : ℚ) < 0 ↔
      maxCoord ℚ (n.mat E) (n.rhs h) j < (threshold E : ℚ) := by
    push_cast
    rw [hr.2.2 j, sub_neg, mul_lt_mul_iff_right₀ hD]
  exact_mod_cast hq

theorem ltSuccStage_spec {n : Node m} {h : Fin k → ℤ} {cs : List (Cell (tapeWidth E))}
    (hr : NodeReady E n h cs) (j : Fin m) {t : ℕ} (ht : t < threshold E) :
    (ltSuccStage E j t).bit cs =
      decide (Nat.floor (maxCoord ℚ (n.mat E) (n.rhs h) j) ≤ t) := by
  have hD : (0 : ℚ) < vertexDen E := by exact_mod_cast vertexDen_pos E
  have haff : affVal
      (Pi.single (ix E (Track.maxC j : Address E)) 1)
      (-((vertexDen E * (t + 1) : ℕ) : ℤ)) cs =
      num (ix E (Track.maxC j : Address E)) cs -
        ((vertexDen E * (t + 1) : ℕ) : ℤ) := by
    simp [affVal, Pi.single_apply]; ring
  have hR : InRange cs.length (affVal
      (Pi.single (ix E (Track.maxC j : Address E)) 1)
      (-((vertexDen E * (t + 1) : ℕ) : ℤ)) cs) := by
    rw [haff]
    refine inRange_of_natAbs_le_scale hr.1.2.1 ?_
    have h1 := (hr.2.1 j).2
    have h2 : 1 ≤ 2 ^ inputLen h := Nat.one_le_pow _ _ (by norm_num)
    have hsub := Int.natAbs_sub_le
      (num (ix E (Track.maxC j : Address E)) cs)
      ((vertexDen E * (t + 1) : ℕ) : ℤ)
    simp only [Int.natAbs_natCast] at hsub
    have ht1 : t + 1 ≤ threshold E := ht
    have hsc : maxMatBound E * threshold E + vertexDen E * threshold E ≤
        scaleConst E := by
      unfold scaleConst; rw [vertexScale_eq]; nlinarith [one_le_threshold E]
    have hvd1 : vertexDen E * (t + 1) ≤ vertexDen E * threshold E :=
      Nat.mul_le_mul_left _ ht1
    have hvd2 : vertexDen E * threshold E ≤
        vertexDen E * threshold E * 2 ^ inputLen h :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
    calc _ ≤ _ := hsub
      _ ≤ maxMatBound E * threshold E * 2 ^ inputLen h +
          vertexDen E * threshold E * 2 ^ inputLen h := by omega
      _ = (maxMatBound E * threshold E + vertexDen E * threshold E) *
          2 ^ inputLen h := by ring
      _ ≤ scaleConst E * 2 ^ inputLen h := Nat.mul_le_mul_right _ hsc
  rw [ltSuccStage, vertexScale_eq, negStage_bit _ _ _ (ne_nil_of_marked hr.1.1) hR, haff]
  refine decide_eq_decide.2 ?_
  have hM0 : 0 ≤ maxCoord ℚ (n.mat E) (n.rhs h) j := by
    have h0 : (0 : ℚ) ≤ (num (ix E (Track.maxC j : Address E)) cs : ℤ) := by
      exact_mod_cast (hr.2.1 j).1
    rw [hr.2.2 j] at h0
    exact nonneg_of_mul_nonneg_right h0 hD
  have hfl_iff : maxCoord ℚ (n.mat E) (n.rhs h) j < (t : ℚ) + 1 ↔
      Nat.floor (maxCoord ℚ (n.mat E) (n.rhs h) j) ≤ t := by
    constructor
    · intro hlt
      have h1 : (Nat.floor (maxCoord ℚ (n.mat E) (n.rhs h) j) : ℚ) < (t : ℚ) + 1 :=
        lt_of_le_of_lt (Nat.floor_le hM0) hlt
      have h2 : Nat.floor (maxCoord ℚ (n.mat E) (n.rhs h) j) < t + 1 := by exact_mod_cast h1
      omega
    · intro hle
      have h1 : (Nat.floor (maxCoord ℚ (n.mat E) (n.rhs h) j) : ℚ) ≤ t := by exact_mod_cast hle
      have h2 := Nat.lt_floor_add_one (maxCoord ℚ (n.mat E) (n.rhs h) j)
      linarith
  have hq : ((num (ix E (Track.maxC j : Address E)) cs -
      ((vertexDen E * (t + 1) : ℕ) : ℤ) : ℤ) : ℚ) < 0 ↔
      Nat.floor (maxCoord ℚ (n.mat E) (n.rhs h) j) ≤ t := by
    push_cast
    rw [hr.2.2 j, sub_neg, mul_lt_mul_iff_right₀ hD, hfl_iff]
  exact_mod_cast hq

theorem readRemStage_spec {n : Node m} (hn : NodeValid E n)
    {l : List (Fin m)} (hl : l.Perm (List.finRange m)) (hall : ∀ i, i ∈ l)
    (is : List (Fin m)) (acc : Fin m → ℕ) (cont : (Fin m → ℕ) → Stage (tapeWidth E))
    {h : Fin k → ℤ} (Inv : List (Cell (tapeWidth E)) → Prop) (Q : List (Cell (tapeWidth E)) → Bool → Prop)
    (hInv_valid : ∀ c, Inv c → ValidTape E h c)
    (hInv_scr : ∀ (S : Stage (tapeWidth E)) (C : ℕ), LinTime S C →
      Preserves S (fun tr =>
        tr ≠ ix E (Track.scr0 : Address E) ∧
        tr ≠ ix E (Track.scr1 : Address E) ∧
        tr ≠ ix E (Track.scr2 : Address E)) →
      ∀ c, Inv c → Inv (S.out c))
    (hcont : ∀ r : Fin m → ℕ,
      (∀ i ∈ is, r i = reduce (explicitRecovery (n.mat E) hall).den
        ((explicitRecovery (n.mat E) hall).baseNum *ᵥ n.rhs h) i) →
      (∀ i ∉ is, r i = acc i) →
      ∀ c, Inv c → Q ((cont r).out c) ((cont r).bit c))
    {cs : List (Cell (tapeWidth E))} (hI : Inv cs) :
    Q ((readRemStage E n (explicitRecovery (n.mat E) hall) is acc cont).out cs)
      ((readRemStage E n (explicitRecovery (n.mat E) hall) is acc cont).bit cs) := by
  let P := explicitRecovery (n.mat E) hall
  have hPden_le : P.den ≤ commonDen E := den_le_commonDen E n.fixed hl hall
  have hPmat_le : matRowBound P.baseNum ≤ maxMatBound E :=
    matRowBound_baseNum_le E n.fixed hl hall
  induction is generalizing acc cs with
  | nil => exact hcont acc (fun _ h => by simp at h) (fun _ _ => rfl) cs hI
  | cons i is ih =>
    have hv := hInv_valid cs hI
    let s₁ := affineStage (rhsCoef E (augCoef P.baseNum i)) (augConst P.baseNum n i)
      (ix E (Track.scr0 : Address E))
      (ix_ne E (by simp))
    let s₂ := modStage P.den
      (ix E (Track.scr0 : Address E))
      (ix E (Track.scr1 : Address E))
      (ix E (Track.scr2 : Address E))
      (ix_ne E (by simp)) (ix_ne E (by simp))
    set cs₁ := s₁.out cs
    have hI₁ : Inv cs₁ := hInv_scr s₁ _ (linTime_affine _ _ _ _)
      (preserves_affine _ _ _ _ _ (fun h => h.1 rfl)) cs hI
    have hv₁ := hInv_valid cs₁ hI₁
    have hscr0 : num (ix E (Track.scr0 : Address E)) cs₁ =
        (P.baseNum *ᵥ n.rhs h) i := by
      have hR := inRange_mulVec_of_bound E hPmat_le hn hv.2.1 i
      rw [affineStage_affVal _ _ _ (ne_nil_of_marked hv.1)
            (by rw [affVal_aug E _ n i cs h hv.2.2]; exact hR),
          affVal_aug E _ n i cs h hv.2.2]
    set cs₂ := s₂.out cs₁
    have hI₂ : Inv cs₂ := hInv_scr s₂ _ (linTime_mod _ _ _ _ _ _)
      (preserves_mod P.den_pos _ _ _ _ _ _ (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)) cs₁ hI₁
    have hv₂ := hInv_valid cs₂ hI₂
    have hP_pow : P.den ≤ 2 ^ (cs₁.length - 1) := by
      have hsc : P.den ≤ scaleConst E * 2 ^ inputLen h := by
        have h1 : 1 ≤ 2 ^ inputLen h := Nat.one_le_pow _ _ (by norm_num)
        have h2 : P.den ≤ scaleConst E := hPden_le.trans (by unfold scaleConst; omega)
        calc P.den ≤ scaleConst E * 1 := by simpa using h2
          _ ≤ scaleConst E * 2 ^ inputLen h := Nat.mul_le_mul_left _ h1
      exact hsc.trans (le_of_lt (scale_mul_two_pow_lt hv₁.2.1))
    have hscr2 : num (ix E (Track.scr2 : Address E)) cs₂ =
        ((reduce P.den (P.baseNum *ᵥ n.rhs h) i : ℕ) : ℤ) := by
      obtain ⟨hmod, -, -, -⟩ := modStage_spec (w := tapeWidth E) P.den_pos
        (hq := ix_ne E (t := (Track.scr1 : Address E)) (by simp))
        (hr := ix_ne E (t := (Track.scr2 : Address E)) (by simp))
        (src := ix E (Track.scr0 : Address E))
        (fun e => by have := ix_inj E e; cases this)
        (ne_nil_of_marked hv₁.1) hP_pow
      change num (ix E (Track.scr2 : Address E))
        ((modStage P.den _ _ _ _ _).out cs₁) = _
      rw [hmod, hscr0, cast_reduce P.den_pos]
    let v := reduce P.den (P.baseNum *ᵥ n.rhs h) i
    have hv_lt : v < P.den := reduce_lt P.den_pos _ i
    let Inv' : List (Cell (tapeWidth E)) → Prop := fun c =>
      Inv c ∧ num (ix E (Track.scr2 : Address E)) c = (v : ℤ)
    have hI₂' : Inv' cs₂ := ⟨hI₂, hscr2⟩
    refine matchNatFrom_spec
      (fun t => negStage
        (Pi.single (ix E (Track.scr2 : Address E)) 1)
        (-((t + 1 : ℕ) : ℤ))
        (ix E (Track.scr1 : Address E))
        (ix_ne E (by simp)))
      0 P.den v
      (fun r => readRemStage E n P is (Function.update acc i r) cont)
      Inv' Q (Nat.zero_le v) (by simpa using hv_lt)
      (fun t _ _ c _ hc => ⟨hInv_scr _ _ (linTime_neg _ _ _ _)
        (preserves_neg _ _ _ _ _ (fun h => h.2.1 rfl)) c hc.1,
        by
          have hpr := (preserves_neg
            (Pi.single (ix E (Track.scr2 : Address E)) 1)
            (-((t + 1 : ℕ) : ℤ))
            (ix E (Track.scr1 : Address E))
            (ix_ne E (by simp))
            (fun tr => tr = ix E (Track.scr2 : Address E))
            (fun e => by have := ix_inj E e; cases this)).num_eq (hInv_valid c hc.1).1 rfl
          exact hpr.trans hc.2⟩)
      (fun t _ ht c _ hc => by
        have hvc := hInv_valid c hc.1
        have haff : affVal
            (Pi.single (ix E (Track.scr2 : Address E)) 1)
            (-((t + 1 : ℕ) : ℤ)) c = (v : ℤ) - ((t + 1 : ℕ) : ℤ) := by
          simp [affVal, Pi.single_apply, hc.2]; ring
        have hR : InRange c.length (affVal
            (Pi.single (ix E (Track.scr2 : Address E)) 1)
            (-((t + 1 : ℕ) : ℤ)) c) := by
          rw [haff]
          refine inRange_of_natAbs_le_scale hvc.2.1 ?_
          have h1 : 1 ≤ 2 ^ inputLen h := Nat.one_le_pow _ _ (by norm_num)
          have ht' : t < P.den := by omega
          have hsub : ((v : ℤ) - ((t + 1 : ℕ) : ℤ)).natAbs ≤ P.den := by omega
          have h2 : P.den ≤ scaleConst E := hPden_le.trans (by unfold scaleConst; omega)
          calc _ ≤ P.den := hsub
            _ ≤ scaleConst E * 1 := by simpa using h2
            _ ≤ scaleConst E * 2 ^ inputLen h := Nat.mul_le_mul_left _ h1
        rw [negStage_bit _ _ _ (ne_nil_of_marked hvc.1) hR, haff]
        refine decide_eq_decide.2 ?_
        omega)
      (fun c _ hc => ih (Function.update acc i v)
        (fun r hmem hnmem c' hc' => hcont r
          (fun j hj => by
            rcases List.mem_cons.1 hj with rfl | hj'
            · by_cases hji : j ∈ is
              · exact hmem j hji
              · rw [hnmem j hji, Function.update_self]
            · exact hmem j hj')
          (fun j hj => by
            have hne : j ≠ i := fun e => hj (by simp [e])
            have hnin : j ∉ is := fun hm => hj (by simp [hm])
            rw [hnmem j hnin, Function.update_of_ne hne])
          c' hc')
        hc.1)
      hv₂.1 hI₂'

/-- Writing a retained leaf produces `some (gItem E h n)` in slot `idx` and sets
`nonempty = 1`. -/
theorem writeLeafStage_spec {n : Node m} (hn : NodeValid E n)
    {h : Fin k → ℤ} {cs : List (Cell (tapeWidth E))} (hr : NodeReady E n h cs)
    (idx : Fin (slotCount E)) :
    let l := gOrder E h n
    let hl := mem_order (maxCoord ℚ (n.mat E) (n.rhs h))
    let cs' := (writeLeafStage E n l hl idx).out cs
    ValidTape E h cs' ∧
    decodeSlot E cs' idx = some (gItem E h n) ∧
    num (ix E (Track.nonempty : Address E)) cs' = 1 := by
  intro l hl
  let P := explicitRecovery (n.mat E) hl
  let sel := coordinates (n.mat E) l
  have hperm : l.Perm (List.finRange m) := perm_order _
  have hl' : ∀ i, i ∈ l := hl
  have hlen : sel.length ≤ dimension E := by
    dsimp only [sel]
    exact shape_dim_le E n.fixed l hl'
  have hPmat_le : matRowBound P.baseNum ≤ maxMatBound E :=
    matRowBound_baseNum_le E n.fixed hperm hl
  -- Stage 1: boxTag idx := shapeCode n.fixed l
  set cs₁ := (affineStage 0 (shapeCode n.fixed l : ℤ)
    (ix E (Track.boxTag idx : Address E))
    (ix_ne E (by simp))).out cs
  have hv₁ : ValidTape E h cs₁ :=
    validTape_of_preserves E (linTime_affine _ _ _ _)
      (preserves_affine _ _ _ _ _ fun ⟨_, h'⟩ => absurd (ix_inj E h') (by simp)) hr.1
  have htag₁ : num (ix E (Track.boxTag idx : Address E)) cs₁ =
      (shapeCode n.fixed l : ℤ) := by
    have haff : affVal (0 : Fin (tapeWidth E) → ℤ) (shapeCode n.fixed l : ℤ) cs =
        (shapeCode n.fixed l : ℤ) := by simp [affVal]
    have hR : InRange cs.length (shapeCode n.fixed l : ℤ) := by
      refine inRange_of_natAbs_le_scale hr.1.2.1 ?_
      have h1 : 1 ≤ 2 ^ inputLen h := Nat.one_le_pow _ _ (by norm_num)
      have h2 : shapeCode n.fixed l ≤ scaleConst E :=
        (shapeCode_le n.fixed hperm).trans (by unfold scaleConst; omega)
      simp only [Int.natAbs_natCast]
      calc shapeCode n.fixed l ≤ scaleConst E * 1 := by simpa using h2
        _ ≤ scaleConst E * 2 ^ inputLen h := Nat.mul_le_mul_left _ h1
    rw [affineStage_affVal _ _ _ (ne_nil_of_marked hr.1.1) (by rw [haff]; exact hR), haff]
  have hmax₁ : ∀ j : Fin m,
      num (ix E (Track.maxC j : Address E)) cs₁ =
      num (ix E (Track.maxC j : Address E)) cs :=
    fun j => (preserves_affine _ _ _ _
      (fun tr => tr = ix E (Track.maxC j : Address E))
      (fun e => by have := ix_inj E e; cases this)).num_eq hr.1.1 rfl
  -- Stage 2: boxWid idx t := outerWidth (maxCoord ...) sel.get t
  have hwid_loop : ∀ (ts : List (Fin sel.length)) (c : List (Cell (tapeWidth E))),
      ts.Nodup → ValidTape E h c →
      (∀ j : Fin m, num (ix E (Track.maxC j : Address E)) c =
        num (ix E (Track.maxC j : Address E)) cs) →
      let c' := (seqList (ts.map fun t =>
        floorStage
          (Pi.single (ix E (Track.maxC (sel.get t) :
            Address E)) 1)
          (vertexDen E : ℤ) (vertexDen E)
          (ix E (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
            Address E))
          (ix_ne E (by simp)))).out c
      ValidTape E h c' ∧
      num (ix E (Track.boxTag idx : Address E)) c' =
        num (ix E (Track.boxTag idx : Address E)) c ∧
      (∀ t ∈ ts,
        num (ix E (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
          Address E)) c' =
          (outerWidth (maxCoord ℚ (n.mat E) (n.rhs h)) sel.get t : ℤ)) ∧
      (∀ t ∉ ts,
        num (ix E (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
          Address E)) c' =
        num (ix E (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
          Address E)) c) := by
    intro ts
    induction ts with
    | nil => intro c _ hvc _; exact ⟨hvc, rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
    | cons t ts ih =>
      intro c hnd hvc hmaxc
      rw [List.nodup_cons] at hnd
      let s_fl := floorStage
        (Pi.single (ix E (Track.maxC (sel.get t) :
          Address E)) 1)
        (vertexDen E : ℤ) (vertexDen E)
        (ix E (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
          Address E))
        (ix_ne E (by simp))
      set c₁ := s_fl.out c
      have hv_c₁ : ValidTape E h c₁ :=
        validTape_of_preserves E (linTime_floor _ _ _ _ _)
          (preserves_floor (vertexDen_pos E) _ _ _ _ _ fun ⟨_, h'⟩ => by
            have := ix_inj E h'; cases this) hvc
      have haff : affVal
          (Pi.single (ix E (Track.maxC (sel.get t) :
            Address E)) 1)
          (vertexDen E : ℤ) c =
          (vertexDen E : ℤ) +
            num (ix E (Track.maxC (sel.get t) :
              Address E)) cs := by
        simp only [affVal, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        rw [hmaxc (sel.get t)]
      have hR : InRange c.length (affVal
          (Pi.single (ix E (Track.maxC (sel.get t) :
            Address E)) 1)
          (vertexDen E : ℤ) c) := by
        rw [haff]
        refine inRange_of_natAbs_le_scale hvc.2.1 ?_
        have h1 := (hr.2.1 (sel.get t)).2
        have h2 : 1 ≤ 2 ^ inputLen h := Nat.one_le_pow _ _ (by norm_num)
        have hadd := Int.natAbs_add_le (vertexDen E : ℤ)
          (num (ix E (Track.maxC (sel.get t) :
            Address E)) cs)
        simp only [Int.natAbs_natCast] at hadd
        have hsc : vertexDen E + maxMatBound E * threshold E ≤ scaleConst E := by
          unfold scaleConst; rw [vertexScale_eq]; nlinarith [one_le_threshold E]
        have hvd : vertexDen E ≤ vertexDen E * 2 ^ inputLen h :=
          Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
        calc _ ≤ _ := hadd
          _ ≤ vertexDen E * 2 ^ inputLen h +
              maxMatBound E * threshold E * 2 ^ inputLen h := by omega
          _ = (vertexDen E + maxMatBound E * threshold E) * 2 ^ inputLen h := by ring
          _ ≤ scaleConst E * 2 ^ inputLen h := Nat.mul_le_mul_right _ hsc
      obtain ⟨hfl_val, -, hfl_tr, -⟩ := floorStage_spec _ _ (vertexDen_pos E) _
        (ne_nil_of_marked hvc.1) hR
      have hD : (0 : ℚ) < vertexDen E := by exact_mod_cast vertexDen_pos E
      have hM0 : 0 ≤ maxCoord ℚ (n.mat E) (n.rhs h) (sel.get t) := by
        have h0 : (0 : ℚ) ≤ (num (ix E (Track.maxC (sel.get t) :
            Address E)) cs : ℤ) := by
          exact_mod_cast (hr.2.1 (sel.get t)).1
        rw [hr.2.2 (sel.get t)] at h0
        exact nonneg_of_mul_nonneg_right h0 hD
      have hwid_t : num (ix E (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
            Address E)) c₁ =
          (outerWidth (maxCoord ℚ (n.mat E) (n.rhs h)) sel.get t : ℤ) := by
        rw [hfl_val, haff]
        have hdiv : (((vertexDen E : ℤ) + num (ix E (Track.maxC (sel.get t) :
              Address E)) cs : ℤ) : ℚ) / (vertexDen E : ℚ) =
            maxCoord ℚ (n.mat E) (n.rhs h) (sel.get t) + 1 := by
          push_cast
          rw [hr.2.2 (sel.get t)]
          field_simp [hD.ne']
          ring
        rw [hdiv, Int.floor_add_one, ← Int.natCast_floor_eq_floor hM0]
        simp [outerWidth]
      have hmax_c₁ : ∀ j : Fin m,
          num (ix E (Track.maxC j : Address E)) c₁ =
          num (ix E (Track.maxC j : Address E)) cs := by
        intro j
        rw [← hmaxc j]
        exact (preserves_floor (vertexDen_pos E) _ _ _ _
          (fun tr => tr = ix E (Track.maxC j : Address E))
          (fun e => by have := ix_inj E e; cases this)).num_eq hvc.1 rfl
      have htag_c₁ : num (ix E (Track.boxTag idx : Address E)) c₁ =
          num (ix E (Track.boxTag idx : Address E)) c :=
        (preserves_floor (vertexDen_pos E) _ _ _ _
          (fun tr => tr = ix E (Track.boxTag idx : Address E))
          (fun e => by have := ix_inj E e; cases this)).num_eq hvc.1 rfl
      have hwid_ne : ∀ t' : Fin sel.length, t' ≠ t →
          num (ix E (Track.boxWid idx ⟨t'.val, lt_of_lt_of_le t'.isLt hlen⟩ :
            Address E)) c₁ =
          num (ix E (Track.boxWid idx ⟨t'.val, lt_of_lt_of_le t'.isLt hlen⟩ :
            Address E)) c := by
        intro t' ht'
        exact (preserves_floor (vertexDen_pos E) _ _ _ _
          (fun tr => tr = ix E (Track.boxWid idx ⟨t'.val, lt_of_lt_of_le t'.isLt hlen⟩ :
            Address E))
          (fun e => by
            have hinj := ix_inj E e
            simp only [Track.boxWid.injEq, true_and, Fin.mk.injEq] at hinj
            exact ht' (Fin.ext hinj.symm))).num_eq hvc.1 rfl
      obtain ⟨hv₂, htag₂, hmem₂, hnmem₂⟩ := ih c₁ hnd.2 hv_c₁ hmax_c₁
      refine ⟨hv₂, htag₂.trans htag_c₁, fun t' ht' => ?_, fun t' ht' => ?_⟩
      · change num _ ((seqList (ts.map _)).out c₁) = _
        rcases List.mem_cons.1 ht' with rfl | ht''
        · rw [hnmem₂ t' hnd.1, hwid_t]
        · exact hmem₂ t' ht''
      · change num _ ((seqList (ts.map _)).out c₁) = _
        have hne : t' ≠ t := fun e => ht' (by simp [e])
        have hnin : t' ∉ ts := fun hm => ht' (by simp [hm])
        rw [hnmem₂ t' hnin, hwid_ne t' hne]
  obtain ⟨hv₂, htag₂, hwid₂, _⟩ :=
    hwid_loop (List.finRange sel.length) cs₁ (List.nodup_finRange _) hv₁ hmax₁
  set cs₂ := (seqList ((List.finRange sel.length).map fun t =>
    floorStage
      (Pi.single (ix E (Track.maxC (sel.get t) :
        Address E)) 1)
      (vertexDen E : ℤ) (vertexDen E)
      (ix E (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
        Address E))
      (ix_ne E (by simp)))).out cs₁
  -- Stage 3: boxOff idx i := (P.baseNum *ᵥ n.rhs h) i
  have hoff_loop : ∀ (is : List (Fin m)) (c : List (Cell (tapeWidth E))),
      is.Nodup → ValidTape E h c →
      let c' := (seqList (is.map fun i =>
        affineStage (rhsCoef E (augCoef P.baseNum i)) (augConst P.baseNum n i)
          (ix E (Track.boxOff idx i : Address E))
          (ix_ne E (by simp)))).out c
      ValidTape E h c' ∧
      num (ix E (Track.boxTag idx : Address E)) c' =
        num (ix E (Track.boxTag idx : Address E)) c ∧
      (∀ t : Fin (dimension E),
        num (ix E (Track.boxWid idx t : Address E)) c' =
        num (ix E (Track.boxWid idx t : Address E)) c) ∧
      (∀ i ∈ is, num (ix E (Track.boxOff idx i : Address E)) c' =
        (P.baseNum *ᵥ n.rhs h) i) ∧
      (∀ i ∉ is, num (ix E (Track.boxOff idx i : Address E)) c' =
        num (ix E (Track.boxOff idx i : Address E)) c) := by
    intro is
    induction is with
    | nil => intro c _ hvc; exact ⟨hvc, rfl, fun _ => rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
    | cons i is ih =>
      intro c hnd hvc
      rw [List.nodup_cons] at hnd
      set c₁ := (affineStage (rhsCoef E (augCoef P.baseNum i)) (augConst P.baseNum n i)
        (ix E (Track.boxOff idx i : Address E))
        (ix_ne E (by simp))).out c
      have hv_c₁ : ValidTape E h c₁ :=
        validTape_of_preserves E (linTime_affine _ _ _ _)
          (preserves_affine _ _ _ _ _ fun ⟨_, h'⟩ => absurd (ix_inj E h') (by simp)) hvc
      have hoff_i : num (ix E (Track.boxOff idx i : Address E)) c₁ =
          (P.baseNum *ᵥ n.rhs h) i := by
        have hR := inRange_mulVec_of_bound E hPmat_le hn hvc.2.1 i
        rw [affineStage_affVal _ _ _ (ne_nil_of_marked hvc.1)
              (by rw [affVal_aug E _ n i c h hvc.2.2]; exact hR),
            affVal_aug E _ n i c h hvc.2.2]
      have htag_c₁ : num (ix E (Track.boxTag idx : Address E)) c₁ =
          num (ix E (Track.boxTag idx : Address E)) c :=
        (preserves_affine _ _ _ _
          (fun tr => tr = ix E (Track.boxTag idx : Address E))
          (fun e => by have := ix_inj E e; cases this)).num_eq hvc.1 rfl
      have hwid_c₁ : ∀ t : Fin (dimension E),
          num (ix E (Track.boxWid idx t : Address E)) c₁ =
          num (ix E (Track.boxWid idx t : Address E)) c :=
        fun t => (preserves_affine _ _ _ _
          (fun tr => tr = ix E (Track.boxWid idx t : Address E))
          (fun e => by have := ix_inj E e; cases this)).num_eq hvc.1 rfl
      have hoff_ne : ∀ i' : Fin m, i' ≠ i →
          num (ix E (Track.boxOff idx i' : Address E)) c₁ =
          num (ix E (Track.boxOff idx i' : Address E)) c :=
        fun i' hi' => (preserves_affine _ _ _ _
          (fun tr => tr = ix E (Track.boxOff idx i' : Address E))
          (fun e => by
            have := ix_inj E e
            simp only [Track.boxOff.injEq, true_and] at this
            exact hi' this.symm)).num_eq hvc.1 rfl
      obtain ⟨hv_r, htag_r, hwid_r, hmem_r, hnmem_r⟩ := ih c₁ hnd.2 hv_c₁
      refine ⟨hv_r, htag_r.trans htag_c₁, fun t => (hwid_r t).trans (hwid_c₁ t),
        fun i' hi' => ?_, fun i' hi' => ?_⟩
      · change num _ ((seqList (is.map _)).out c₁) = _
        rcases List.mem_cons.1 hi' with rfl | hi''
        · rw [hnmem_r i' hnd.1, hoff_i]
        · exact hmem_r i' hi''
      · change num _ ((seqList (is.map _)).out c₁) = _
        have hne : i' ≠ i := fun e => hi' (by simp [e])
        have hnin : i' ∉ is := fun hm => hi' (by simp [hm])
        rw [hnmem_r i' hnin, hoff_ne i' hne]
  obtain ⟨hv₃, htag₃, hwid₃, hoff₃, _⟩ := hoff_loop (List.finRange m) cs₂ (List.nodup_finRange m) hv₂
  set cs₃ := (seqList ((List.finRange m).map fun i =>
    affineStage (rhsCoef E (augCoef P.baseNum i)) (augConst P.baseNum n i)
      (ix E (Track.boxOff idx i : Address E))
      (ix_ne E (by simp)))).out cs₂
  -- Stage 4: nonempty := 1
  set cs₄ := (affineStage 0 1
    (ix E (Track.nonempty : Address E))
    (ix_ne E (by simp))).out cs₃
  have hv₄ : ValidTape E h cs₄ :=
    validTape_of_preserves E (linTime_affine _ _ _ _)
      (preserves_affine _ _ _ _ _ fun ⟨_, h'⟩ => by have := ix_inj E h'; cases this) hv₃
  have hne₄ : num (ix E (Track.nonempty : Address E)) cs₄ = 1 := by
    have haff : affVal (0 : Fin (tapeWidth E) → ℤ) 1 cs₃ = 1 := by simp [affVal]
    rw [affineStage_affVal _ _ _ (ne_nil_of_marked hv₃.1)
          (by rw [haff]; exact inRange_one E hv₃.2.1), haff]
  have htag₄ : num (ix E (Track.boxTag idx : Address E)) cs₄ =
      (shapeCode n.fixed l : ℤ) := by
    have hp := (preserves_affine 0 1
      (ix E (Track.nonempty : Address E))
      (ix_ne E (by simp))
      (fun tr => tr = ix E (Track.boxTag idx : Address E))
      (fun e => by have := ix_inj E e; cases this)).num_eq hv₃.1 rfl
    exact hp.trans (htag₃.trans (htag₂.trans htag₁))
  have hwid₄ : ∀ t : Fin sel.length,
      num (ix E (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
        Address E)) cs₄ =
      (outerWidth (maxCoord ℚ (n.mat E) (n.rhs h)) sel.get t : ℤ) := by
    intro t
    have hp := (preserves_affine 0 1
      (ix E (Track.nonempty : Address E))
      (ix_ne E (by simp))
      (fun tr => tr = ix E (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
        Address E))
      (fun e => by have := ix_inj E e; cases this)).num_eq hv₃.1 rfl
    exact hp.trans ((hwid₃ _).trans (hwid₂ t (List.mem_finRange t)))
  have hoff₄ : ∀ i : Fin m,
      num (ix E (Track.boxOff idx i : Address E)) cs₄ =
      (P.baseNum *ᵥ n.rhs h) i := by
    intro i
    have hp := (preserves_affine 0 1
      (ix E (Track.nonempty : Address E))
      (ix_ne E (by simp))
      (fun tr => tr = ix E (Track.boxOff idx i : Address E))
      (fun e => by have := ix_inj E e; cases this)).num_eq hv₃.1 rfl
    exact hp.trans (hoff₃ i (List.mem_finRange i))
  have hdec : decodeSlot E cs₄ idx = some (gItem E h n) := by
    unfold decodeSlot
    have hpos : ¬ ((shapeCode n.fixed l : ℤ) ≤ 0) := by
      have := shapeCode_pos n.fixed l; omega
    simp only [htag₄, hpos, ↓reduceIte, Int.toNat_natCast,
      getElem?_shapeList_shapeCode n.fixed hperm, hl', implies_true, ↓reduceDIte,
      Option.some.injEq]
    refine Prod.ext rfl ?_
    change ({ dim := sel.length
              width := fun t => max 1 (num (ix E (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
                Address E)) cs₄).toNat
              width_pos := _
              den := P.den
              den_pos := P.den_pos
              offset := fun i => num (ix E (Track.boxOff idx i :
                Address E)) cs₄
              linear := P.coefNum } : AffineBox m) =
            { dim := sel.length
              width := outerWidth (maxCoord ℚ (n.mat E) (n.rhs h)) sel.get
              width_pos := outerWidth_pos _ _
              den := P.den
              den_pos := P.den_pos
              offset := P.baseNum *ᵥ n.rhs h
              linear := P.coefNum }
    congr 1
    · funext t
      rw [hwid₄ t, Int.toNat_natCast]
      exact max_eq_right (outerWidth_pos _ _ t)
    · funext i; exact hoff₄ i
  exact ⟨hv₄, hdec, hne₄⟩

/-- At a terminal leaf, `leafStage` writes `gBox E h n` into slot `idx` and sets
`nonempty = 1` iff `gHas E h n = true`. -/
theorem leafStage_spec {n : Node m} (hn : NodeValid E n)
    {h : Fin k → ℤ} {cs : List (Cell (tapeWidth E))} (hr : NodeReady E n h cs)
    (idx : Fin (slotCount E))
    (h0 : num (ix E (Track.boxTag idx : Address E)) cs = 0) :
    let l := gOrder E h n
    let hl := mem_order (maxCoord ℚ (n.mat E) (n.rhs h))
    let cs' := (leafStage E n l hl idx).out cs
    ValidTape E h cs' ∧
    decodeSlot E cs' idx = (if gHas E h n then some (gItem E h n) else none) ∧
    num (ix E (Track.nonempty : Address E)) cs' =
      (if gHas E h n then 1
       else num (ix E (Track.nonempty : Address E)) cs) := by
  intro l hl
  let P := explicitRecovery (n.mat E) hl
  have hperm : l.Perm (List.finRange m) := perm_order _
  let Inv : List (Cell (tapeWidth E)) → Prop := fun c =>
    NodeReady E n h c ∧
    num (ix E (Track.boxTag idx : Address E)) c = 0 ∧
    num (ix E (Track.nonempty : Address E)) c =
      num (ix E (Track.nonempty : Address E)) cs
  let Q : List (Cell (tapeWidth E)) → Bool → Prop := fun cs' _ =>
    ValidTape E h cs' ∧
    decodeSlot E cs' idx = (if gHas E h n then some (gItem E h n) else none) ∧
    num (ix E (Track.nonempty : Address E)) cs' =
      (if gHas E h n then 1
       else num (ix E (Track.nonempty : Address E)) cs)
  exact readRemStage_spec E hn hperm hl (List.finRange m) (fun _ => 0)
    (fun r =>
      if (residues P.den (fun i => (r i : ℤ)) P.coefNum).Nonempty then
        writeLeafStage E n l hl idx
      else
        constBitStage false)
    Inv Q
    (fun c hc => hc.1.1)
    (fun S C hL hP c hc => by
      have hmax : ∀ j : Fin m,
          num (ix E (Track.maxC j : Address E)) (S.out c) =
          num (ix E (Track.maxC j : Address E)) c :=
        fun j => hP.num_eq hc.1.1.1
          ⟨fun e => absurd (ix_inj E e) (by simp),
           fun e => absurd (ix_inj E e) (by simp),
           fun e => absurd (ix_inj E e) (by simp)⟩
      refine ⟨⟨validTape_of_preserves E hL
          (hP.mono fun _ ⟨_, h'⟩ =>
            ⟨fun e => absurd (ix_inj E (h'.symm.trans e)) (by simp),
             fun e => absurd (ix_inj E (h'.symm.trans e)) (by simp),
             fun e => absurd (ix_inj E (h'.symm.trans e)) (by simp)⟩) hc.1.1,
        fun j => by rw [hmax j]; exact hc.1.2.1 j,
        fun j => by rw [hmax j]; exact hc.1.2.2 j⟩, ?_, ?_⟩
      · exact (hP.num_eq hc.1.1.1
          ⟨fun e => absurd (ix_inj E e) (by simp),
           fun e => absurd (ix_inj E e) (by simp),
           fun e => absurd (ix_inj E e) (by simp)⟩).trans hc.2.1
      · exact (hP.num_eq hc.1.1.1
          ⟨fun e => absurd (ix_inj E e) (by simp),
           fun e => absurd (ix_inj E e) (by simp),
           fun e => absurd (ix_inj E e) (by simp)⟩).trans hc.2.2)
    (fun r hr_eq _ c hc => by
      have hred : (fun i => (r i : ℤ)) =
          (fun i => (reduce P.den (P.baseNum *ᵥ n.rhs h) i : ℤ)) :=
        funext fun i => by dsimp only [P]; rw [hr_eq i (List.mem_finRange i)]; rfl
      have hres_eq : residues P.den (fun i => (r i : ℤ)) P.coefNum =
          recResidues (gRec E h n) (n.rhs h) := by
        rw [hred]
        exact residues_reduce P.den_pos
      have hcond : (residues P.den (fun i => (r i : ℤ)) P.coefNum).Nonempty ↔
          gHas E h n = true := by
        rw [hres_eq, gHas_eq_true_iff E h n]
        rfl
      by_cases hne : (residues P.den (fun i => (r i : ℤ)) P.coefNum).Nonempty
      · have htrue : gHas E h n = true := hcond.1 hne
        simp only [Q, hne, ↓reduceIte, htrue]
        exact writeLeafStage_spec E hn hc.1 idx
      · have hfalse : gHas E h n = false := by
          cases hb : gHas E h n
          · rfl
          · exact absurd (hcond.2 hb) hne
        simp only [Q, hne, ↓reduceIte, hfalse, Bool.false_eq_true, constBitStage]
        exact ⟨hc.1.1, decodeSlot_eq_none_of_tag_zero E idx hc.2.1, hc.2.2⟩)
    ⟨hr, h0, rfl⟩

/-! ### Slot-interval helpers for `nodeStage_spec` -/

/-- The indices in `Fin s` lying in the half-open interval `[lo, hi)`, in increasing order. -/
def slotRange (s lo hi : ℕ) : List (Fin s) :=
  (List.finRange s).filter fun idx => decide (lo ≤ idx.val ∧ idx.val < hi)

theorem mem_slotRange {s lo hi : ℕ} {idx : Fin s} :
    idx ∈ slotRange s lo hi ↔ lo ≤ idx.val ∧ idx.val < hi := by
  simp [slotRange]

theorem slotRange_full (s : ℕ) : slotRange s 0 s = List.finRange s := by
  unfold slotRange
  refine List.filter_eq_self.2 fun idx _ => ?_
  simp [idx.isLt]

theorem slotRange_eq_nil_of_ge {s lo hi : ℕ} (h : hi ≤ lo) :
    slotRange s lo hi = [] := by
  unfold slotRange
  rw [List.filter_eq_nil_iff]
  intro idx _
  simp only [decide_eq_true_eq, not_and, not_lt]
  intro hlo; omega

theorem range_filter_split (n a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    (List.range n).filter (fun i => decide (a ≤ i ∧ i < c)) =
      (List.range n).filter (fun i => decide (a ≤ i ∧ i < b)) ++
      (List.range n).filter (fun i => decide (b ≤ i ∧ i < c)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.filter_append, List.filter_append, ih]
    by_cases h1 : a ≤ n ∧ n < b
    · have h2 : a ≤ n ∧ n < c := ⟨h1.1, lt_of_lt_of_le h1.2 hbc⟩
      have h3 : ¬ (b ≤ n ∧ n < c) := fun h => by omega
      have hnil : ((List.range n).filter fun i => decide (b ≤ i ∧ i < c)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i hi
        have := List.mem_range.1 hi
        simp only [decide_eq_true_eq, not_and, not_lt]
        intro; omega
      rw [hnil, List.append_nil]
      simp [h1, h2]
    · by_cases h3 : b ≤ n ∧ n < c
      · have h2 : a ≤ n ∧ n < c := ⟨le_trans hab h3.1, h3.2⟩
        simp [h2, h3, List.append_assoc]
      · have h2 : ¬ (a ≤ n ∧ n < c) := fun h => by
          by_cases hnb : n < b
          · exact h1 ⟨h.1, hnb⟩
          · exact h3 ⟨not_lt.1 hnb, h.2⟩
        simp [h1, h2, h3]

theorem map_finRange_val (s : ℕ) : (List.finRange s).map Fin.val = List.range s :=
  List.ext_getElem (by simp) (fun i _ _ => by simp)

theorem slotRange_split (s a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    slotRange s a c = slotRange s a b ++ slotRange s b c := by
  have hmap : ∀ lo hi, (slotRange s lo hi).map Fin.val =
      (List.range s).filter (fun i => decide (lo ≤ i ∧ i < hi)) := by
    intro lo hi
    unfold slotRange
    rw [← map_finRange_val s, List.filter_map]
    rfl
  refine List.map_injective_iff.2 Fin.val_injective ?_
  rw [List.map_append, hmap, hmap, hmap]
  exact range_filter_split s a b c hab hbc

theorem slotRange_singleton {s lo : ℕ} (hlo : lo < s) :
    slotRange s lo (lo + 1) = [⟨lo, hlo⟩] := by
  have hmap : (slotRange s lo (lo + 1)).map Fin.val = [lo] := by
    have hm : (slotRange s lo (lo + 1)).map Fin.val =
        (List.range s).filter (fun i => decide (lo ≤ i ∧ i < lo + 1)) := by
      unfold slotRange
      rw [← map_finRange_val s, List.filter_map]
      rfl
    rw [hm]
    have haux : ∀ n, lo < n →
        (List.range n).filter (fun i => decide (lo ≤ i ∧ i < lo + 1)) = [lo] := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro hn
        rw [List.range_succ, List.filter_append]
        by_cases hEq : lo = n
        · subst hEq
          have hnil : (List.range lo).filter (fun i => decide (lo ≤ i ∧ i < lo + 1)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro i hi
            have := List.mem_range.1 hi
            simp only [decide_eq_true_eq, not_and, not_lt]
            intro hge; omega
          rw [hnil]
          simp
        · have hlt : lo < n := by omega
          rw [ih hlt]
          have hne : decide (lo ≤ n ∧ n < lo + 1) = false := by
            rw [decide_eq_false_iff_not]; omega
          rw [List.filter_cons, hne]
          simp
    exact haux s hlo
  refine List.map_injective_iff.2 Fin.val_injective ?_
  simpa using hmap

theorem filterMap_slotRange_eq_nil {cs : List (Cell (tapeWidth E))} {lo hi : ℕ}
    (h : ∀ idx : Fin (slotCount E), lo ≤ idx.val → idx.val < hi →
      num (ix E (Track.boxTag idx : Address E)) cs = 0) :
    (slotRange (slotCount E) lo hi).filterMap (decodeSlot E cs) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro idx hidx
  obtain ⟨hlo, hhi⟩ := mem_slotRange.1 hidx
  exact decodeSlot_eq_none_of_tag_zero E idx (h idx hlo hhi)

theorem filterMap_slotRange_congr {cs cs' : List (Cell (tapeWidth E))} {lo hi : ℕ}
    (h : ∀ idx : Fin (slotCount E), lo ≤ idx.val → idx.val < hi →
      ∀ tr, isSlotTrack idx tr → num tr cs' = num tr cs) :
    (slotRange (slotCount E) lo hi).filterMap (decodeSlot E cs') =
      (slotRange (slotCount E) lo hi).filterMap (decodeSlot E cs) := by
  refine List.filterMap_congr fun idx hidx => ?_
  obtain ⟨hlo, hhi⟩ := mem_slotRange.1 hidx
  exact decodeSlot_congr E idx
    (h idx hlo hhi _ (Or.inl rfl))
    (fun t => h idx hlo hhi _ (Or.inr (Or.inl ⟨t, rfl⟩)))
    (fun i => h idx hlo hhi _ (Or.inr (Or.inr ⟨i, rfl⟩)))

/-- Main inductive correctness theorem for `nodeStage`: on a valid tape whose slots in
`[slot₀, slot₀ + K ^ dim)` are initially clear, `nodeStage` writes the exact retained leaves of
`buildTree E h K n` into that slot interval in order and updates `nonempty`. -/
theorem nodeStage_spec {n : Node m} (hn : NodeValid E n)
    (slot₀ : ℕ) (hslot : slot₀ + threshold E ^ kernelDim (n.mat E) ≤ slotCount E)
    {h : Fin k → ℤ} {cs : List (Cell (tapeWidth E))} (hv : ValidTape E h cs)
    (hclr : ∀ idx : Fin (slotCount E),
      slot₀ ≤ idx.val → idx.val < slot₀ + threshold E ^ kernelDim (n.mat E) →
      num (ix E (Track.boxTag idx : Address E)) cs = 0) :
    let cs' := (nodeStage E n slot₀ hslot).out cs
    let rl := (buildTree E h (threshold E) n).leaves.filter (gHas E h)
    ValidTape E h cs' ∧
    (slotRange (slotCount E) slot₀ (slot₀ + threshold E ^ kernelDim (n.mat E))).filterMap
      (decodeSlot E cs') = rl.map (gItem E h) ∧
    num (ix E (Track.nonempty : Address E)) cs' =
      (if rl ≠ [] then 1
       else num (ix E (Track.nonempty : Address E)) cs) := by
  rw [nodeStage]
  dsimp only [Stage.seq]
  obtain ⟨hv_ev, hmb_ev, hfound_ev, hmax_ev⟩ := evalVerticesStage_spec E hn hv
  set cs₁ := (evalVerticesStage E n).out cs
  have hr₁ : NodeReady E n h cs₁ := ⟨hv_ev, hmb_ev, hmax_ev⟩
  have hne₁ : num (ix E (Track.nonempty : Address E)) cs₁ =
      num (ix E (Track.nonempty : Address E)) cs :=
    (preserves_evalVerticesStage E n).num_eq hv.1 (Or.inr (Or.inl rfl))
  have hclr₁ : ∀ idx : Fin (slotCount E),
      slot₀ ≤ idx.val → idx.val < slot₀ + threshold E ^ kernelDim (n.mat E) →
      num (ix E (Track.boxTag idx : Address E)) cs₁ = 0 :=
    fun idx hlo hhi =>
      ((preserves_evalVerticesStage E n).num_eq hv.1 (Or.inr (Or.inr ⟨idx, Or.inl rfl⟩))).trans
        (hclr idx hlo hhi)
  have hzero_out : (notStage (zeroStage (ix E (Track.found :
      Address E)))).out cs₁ = cs₁ := by
    simp [notStage_out, zeroStage_out]
  have hzero_bit : (notStage (zeroStage (ix E (Track.found :
      Address E)))).bit cs₁ =
      decide (feasible ℚ (n.mat E) (n.rhs h)).Nonempty := by
    rw [notStage_bit, zeroStage_bit, hfound_ev]
    by_cases hne : (feasible ℚ (n.mat E) (n.rhs h)).Nonempty <;> simp [hne]
  dsimp only [branchStage]
  rw [hzero_bit, hzero_out]
  by_cases hfeas : (feasible ℚ (n.mat E) (n.rhs h)).Nonempty
  · simp only [hfeas, decide_true, ↓reduceIte]
    let InvS : List (Cell (tapeWidth E)) → Prop := fun c =>
      NodeReady E n h c ∧
      (∀ idx : Fin (slotCount E),
        slot₀ ≤ idx.val → idx.val < slot₀ + threshold E ^ kernelDim (n.mat E) →
        num (ix E (Track.boxTag idx : Address E)) c = 0) ∧
      num (ix E (Track.nonempty : Address E)) c =
        num (ix E (Track.nonempty : Address E)) cs
    let Q : List (Cell (tapeWidth E)) → Bool → Prop := fun cs' _ =>
      let rl := (buildTree E h (threshold E) n).leaves.filter (gHas E h)
      ValidTape E h cs' ∧
      (slotRange (slotCount E) slot₀ (slot₀ + threshold E ^ kernelDim (n.mat E))).filterMap
        (decodeSlot E cs') = rl.map (gItem E h) ∧
      num (ix E (Track.nonempty : Address E)) cs' =
        (if rl ≠ [] then 1
         else num (ix E (Track.nonempty : Address E)) cs)
    have hInvS_scr1 : ∀ (S : Stage (tapeWidth E)) (C : ℕ), LinTime S C →
        Preserves S (fun tr => tr ≠ ix E (Track.scr1 :
          Address E)) →
        ∀ c, InvS c → InvS (S.out c) := fun S C hL hP c hc =>
      ⟨nodeReady_of_preserves_scr1 E hL hP hc.1,
       fun idx hlo hhi =>
         (hP.num_eq hc.1.1.1 (fun e => absurd (ix_inj E e) (by simp))).trans
           (hc.2.1 idx hlo hhi),
       (hP.num_eq hc.1.1.1 (fun e => absurd (ix_inj E e) (by simp))).trans hc.2.2⟩
    refine sortBranch_spec
      (fun i j => toLex (maxCoord ℚ (n.mat E) (n.rhs h) i, i) ≤
        toLex (maxCoord ℚ (n.mat E) (n.rhs h) j, j))
      (leMaxStage E) (List.finRange m) _ InvS Q
      (fun a _ b _ c _ hc => by
        obtain ⟨C, hC⟩ := linTime_leMaxStage E a b
        exact hInvS_scr1 _ C hC (preserves_leMaxStage E a b) c hc)
      (fun a _ b _ c _ hc => leMaxStage_spec E hc.1 a b)
      (fun c _ hc => ?_)
      hv_ev.1 ⟨hr₁, hclr₁, hne₁⟩
    -- Now `l = (List.finRange m).insertionSort ... = order (maxCoord ...) = gOrder E h n`
    have hl_eq : (List.finRange m).insertionSort
        (fun i j => toLex (maxCoord ℚ (n.mat E) (n.rhs h) i, i) ≤
          toLex (maxCoord ℚ (n.mat E) (n.rhs h) j, j)) = gOrder E h n := rfl
    have hall : ∀ i : Fin m, i ∈ gOrder E h n := mem_order _
    simp only [hl_eq, hall, implies_true, ↓reduceDIte]
    let M := maxCoord ℚ (n.mat E) (n.rhs h)
    let sel := coordinates (n.mat E) (gOrder E h n)
    refine findFirstBranch_spec
      (fun j => decide (M j < (threshold E : ℚ)))
      (ltKStage E) sel _ _ InvS Q
      (fun a _ c' _ hc' => by
        obtain ⟨C, hC⟩ := linTime_ltKStage E a
        exact hInvS_scr1 _ C hC (preserves_ltKStage E a) c' hc')
      (fun a _ c' _ hc' => ltKStage_spec E hc'.1 a)
      (fun hnone c' _ hc' => ?_)
      (fun j hj hfound c' _ hc' => ?_)
      hc.1.1.1 hc
    · -- Terminal leaf case: `sel.find? ... = none`
      have htree : (buildTree E h (threshold E) n).leaves = [n] := by
        rw [buildTree, ite_eq_left_iff.2 (fun h' => absurd hfeas h')]
        dsimp only
        have hnone' : (select ((n.mat E).map (Int.cast : ℤ → ℚ)) (order M)).find?
            (fun j => decide (M j < (threshold E : ℚ))) = none := by
          have h2 := hnone
          simp only [sel, coordinates_eq] at h2
          exact h2
        rw [hnone']
        simp [BranchTree.leaves]
      have hpow1 : 1 ≤ threshold E ^ kernelDim (n.mat E) :=
        Nat.one_le_pow _ _ (one_le_threshold E)
      have hidx_lt : slot₀ < slotCount E := by omega
      let idx₀ : Fin (slotCount E) := ⟨slot₀, hidx_lt⟩
      obtain ⟨hv_l, hdec_l, hne_l⟩ := leafStage_spec E hn hc'.1 idx₀
        (hc'.2.1 idx₀ le_rfl (show idx₀.val < slot₀ + threshold E ^ kernelDim (n.mat E) by
          simp only [idx₀]; omega))
      set c_out := (leafStage E n (gOrder E h n) hall idx₀).out c'
      have hrest_clr : ∀ idx : Fin (slotCount E),
          slot₀ + 1 ≤ idx.val → idx.val < slot₀ + threshold E ^ kernelDim (n.mat E) →
          num (ix E (Track.boxTag idx : Address E)) c_out = 0 := by
        intro idx hlo hhi
        have hp := (preserves_leafStage E n (gOrder E h n) hall idx₀ le_rfl
          (show idx₀.val < slot₀ + 1 by simp [idx₀])).num_eq hc'.1.1.1
          (Or.inr ⟨idx, Or.inr hlo, Or.inl rfl⟩)
        exact hp.trans (hc'.2.1 idx (by omega) hhi)
      have hfm : (slotRange (slotCount E) slot₀
            (slot₀ + threshold E ^ kernelDim (n.mat E))).filterMap (decodeSlot E c_out) =
          (if gHas E h n then [gItem E h n] else []) := by
        rw [slotRange_split (slotCount E) slot₀ (slot₀ + 1)
              (slot₀ + threshold E ^ kernelDim (n.mat E)) (by omega) (by omega),
            List.filterMap_append,
            filterMap_slotRange_eq_nil E hrest_clr, List.append_nil,
            slotRange_singleton hidx_lt]
        simp only [List.filterMap_cons, List.filterMap_nil]
        rw [show (⟨slot₀, hidx_lt⟩ : Fin (slotCount E)) = idx₀ from rfl, hdec_l]
        cases gHas E h n <;> rfl
      dsimp only [Q]
      rw [htree]
      refine ⟨hv_l, ?_, ?_⟩
      · rw [hfm]
        cases hb : gHas E h n <;> simp [hb]
      · rw [hne_l, hc'.2.2]
        cases hb : gHas E h n <;> simp [hb]
    · -- Splitting case: `sel.find? ... = some j`
      have hltK : M j < (threshold E : ℚ) := by
        have := List.find?_some hfound
        simpa using this
      have hM0 : 0 ≤ M j := by
        have hD : (0 : ℚ) < vertexDen E := by exact_mod_cast vertexDen_pos E
        have h0 : (0 : ℚ) ≤ (num (ix E (Track.maxC j : Address E)) c' : ℤ) := by
          exact_mod_cast (hc'.1.2.1 j).1
        rw [hc'.1.2.2 j] at h0
        exact nonneg_of_mul_nonneg_right h0 hD
      have hfl_lt : Nat.floor (M j) < threshold E :=
        (Nat.floor_lt hM0).2 hltK
      refine matchNatFrom_spec (ltSuccStage E j) 0 (threshold E) (Nat.floor (M j)) _
        InvS Q (Nat.zero_le _) (by simpa using hfl_lt)
        (fun t _ _ c'' _ hc'' => by
          obtain ⟨C, hC⟩ := linTime_ltSuccStage E j t
          exact hInvS_scr1 _ C hC (preserves_ltSuccStage E j t) c'' hc'')
        (fun t _ ht c'' _ hc'' => ltSuccStage_spec E hc''.1 j (by omega))
        (fun c'' _ hc'' => ?_)
        hc'.1.1.1 hc'
      simp only [hfl_lt, ↓reduceDIte]
      -- Now run children `t = 0, …, ⌊M j⌋₊` in sequence!
      have hdim : kernelDim (augMat E (insert j n.fixed)) + 1 = kernelDim (n.mat E) :=
        insert_add_one' E hj
      let d' := kernelDim (augMat E (insert j n.fixed))
      let stride := threshold E ^ d'
      have hpow : threshold E * stride = threshold E ^ kernelDim (n.mat E) := by
        change threshold E * threshold E ^ d' = _
        rw [← hdim, pow_succ, mul_comm]
      have hchild_slot : ∀ t, t < threshold E →
          slot₀ + t * threshold E ^ kernelDim ((n.fix j t).mat E) +
            threshold E ^ kernelDim ((n.fix j t).mat E) ≤ slotCount E := by
        intro t ht
        have hmul : (t + 1) * stride ≤ threshold E * stride :=
          Nat.mul_le_mul_right _ ht
        have hs : threshold E ^ kernelDim ((n.fix j t).mat E) = stride := by
          simp only [Node.mat, Node.fix, stride, d']
        rw [hs]; linarith
      let child : (t : ℕ) → t < threshold E → Stage (tapeWidth E) := fun t ht =>
        nodeStage E (n.fix j t)
          (slot₀ + t * threshold E ^ kernelDim ((n.fix j t).mat E)) (hchild_slot t ht)
      have hseq_append : ∀ (A B : List (Stage (tapeWidth E))) (x : List (Cell (tapeWidth E))),
          (seqList (A ++ B)).out x = (seqList B).out ((seqList A).out x) := by
        intro A
        induction A with
        | nil => intro B x; rfl
        | cons a A ihA => intro B x; exact ihA B (a.out x)
      have hlt : ∀ {r : ℕ}, r ≤ Nat.floor (M j) + 1 →
          ∀ x : {t // t ∈ List.range r}, x.1 < threshold E :=
        fun _ x => by have := List.mem_range.1 x.2; omega
      have hseq_children : ∀ (r : ℕ) (hr_le : r ≤ Nat.floor (M j) + 1),
          let stages := (List.range r).attach.map fun x => child x.1 (hlt hr_le x)
          let c_out := (seqList stages).out c''
          let rl_r := ((List.range r).flatMap fun t =>
            (buildTree E h (threshold E) (n.fix j t)).leaves).filter (gHas E h)
          ValidTape E h c_out ∧
          (slotRange (slotCount E) slot₀ (slot₀ + r * stride)).filterMap
            (decodeSlot E c_out) = rl_r.map (gItem E h) ∧
          (∀ idx : Fin (slotCount E),
            slot₀ + r * stride ≤ idx.val →
            idx.val < slot₀ + threshold E ^ kernelDim (n.mat E) →
            num (ix E (Track.boxTag idx : Address E)) c_out = 0) ∧
          num (ix E (Track.nonempty : Address E)) c_out =
            (if rl_r ≠ [] then 1
             else num (ix E (Track.nonempty : Address E)) cs) := by
        intro r
        induction r with
        | zero =>
          intro _
          refine ⟨hc''.1.1, ?_, fun idx hlo hhi => hc''.2.1 idx (by omega) hhi, by
            simp [seqList, constBitStage, hc''.2.2]⟩
          simp [slotRange_eq_nil_of_ge le_rfl]
        | succ r ih =>
          intro hr_le
          obtain ⟨hv_prev, hfm_prev, hclr_prev, hne_prev⟩ := ih (by omega)
          have hr_ltK : r < threshold E := by omega
          set stages_r := (List.range r).attach.map fun x =>
            child x.1 (hlt (show r ≤ Nat.floor (M j) + 1 by omega) x)
          set stages_succ := (List.range (r + 1)).attach.map fun x => child x.1 (hlt hr_le x)
          have h_split_stages : stages_succ = stages_r ++ [child r hr_ltK] := by
            apply List.ext_getElem (by simp [stages_succ, stages_r])
            intro i hi₁ hi₂
            simp only [stages_succ, List.length_map, List.length_attach,
              List.length_range] at hi₁
            by_cases hir : i < r
            · simp [stages_succ, stages_r, List.getElem_append_left, hir]
            · have hiEq : i = r := by omega
              subst hiEq
              simp [stages_succ, stages_r, List.getElem_append_right]
          set c_prev := (seqList stages_r).out c''
          have _hdec_r : kernelDim ((n.fix j r).mat E) < kernelDim (n.mat E) :=
            fix_lt' E hj r
          have hstride_r : threshold E ^ kernelDim ((n.fix j r).mat E) = stride := by
            simp only [Node.mat, Node.fix, stride, d']
          have hhi_r : slot₀ + (r + 1) * stride ≤
              slot₀ + threshold E ^ kernelDim (n.mat E) := by
            have hmul : (r + 1) * stride ≤ threshold E * stride :=
              Nat.mul_le_mul_right _ hr_ltK
            linarith
          obtain ⟨hv_r, hfm_r, hne_r⟩ :=
            nodeStage_spec (nodeValid_fix E hn j hr_ltK)
              (slot₀ + r * threshold E ^ kernelDim ((n.fix j r).mat E))
              (hchild_slot r hr_ltK)
              hv_prev (fun idx hlo hhi => hclr_prev idx (by rw [hstride_r] at hlo; exact hlo) (by
                rw [hstride_r] at hhi
                have : slot₀ + r * stride + stride = slot₀ + (r + 1) * stride := by ring
                omega))
          set c_next := (child r hr_ltK).out c_prev
          have hc_eq : (seqList stages_succ).out c'' = c_next := by
            rw [h_split_stages, hseq_append]
            rfl
          change ValidTape E h ((seqList stages_succ).out c'') ∧ _
          rw [hc_eq]
          have hrl_split :
              ((List.range (r + 1)).flatMap fun t =>
                (buildTree E h (threshold E) (n.fix j t)).leaves).filter
                (gHas E h) =
              ((List.range r).flatMap fun t =>
                (buildTree E h (threshold E) (n.fix j t)).leaves).filter
                (gHas E h) ++
              ((buildTree E h (threshold E) (n.fix j r)).leaves.filter
                (gHas E h)) := by
            rw [List.range_succ, List.flatMap_append, List.filter_append]
            simp
          have hpres_r := preserves_nodeStage E (n.fix j r)
            (slot₀ + r * threshold E ^ kernelDim ((n.fix j r).mat E))
            (hchild_slot r hr_ltK)
          refine ⟨hv_r, ?_, ?_, ?_⟩
          · rw [hrl_split, List.map_append,
                slotRange_split (slotCount E) slot₀ (slot₀ + r * stride) (slot₀ + (r + 1) * stride)
                  (Nat.le_add_right _ _) (by nlinarith),
                List.filterMap_append]
            congr 1
            · rw [filterMap_slotRange_congr E (cs := c_prev) (fun idx _ hhi tr htr =>
                hpres_r.num_eq hv_prev.1 (Or.inr ⟨idx, Or.inl (by rw [hstride_r]; exact hhi), htr⟩)),
                hfm_prev]
            · have hsum_eq : slot₀ + (r + 1) * stride =
                  slot₀ + r * threshold E ^ kernelDim ((n.fix j r).mat E) +
                    threshold E ^ kernelDim ((n.fix j r).mat E) := by
                rw [hstride_r]; ring
              rw [hsum_eq, ← hstride_r]
              exact hfm_r
          · intro idx hlo hhi
            have hlo' : slot₀ + r * threshold E ^ kernelDim ((n.fix j r).mat E) +
                threshold E ^ kernelDim ((n.fix j r).mat E) ≤ idx.val := by
              rw [hstride_r]; linarith
            exact (hpres_r.num_eq hv_prev.1 (Or.inr ⟨idx, Or.inr hlo', Or.inl rfl⟩)).trans
              (hclr_prev idx (by nlinarith) hhi)
          · rw [hrl_split, hne_r, hne_prev]
            by_cases h1 : ((buildTree E h (threshold E) (n.fix j r)).leaves.filter
                (gHas E h)) ≠ []
            · have h2 : (((List.range r).flatMap fun t =>
                  (buildTree E h (threshold E) (n.fix j t)).leaves).filter
                  (gHas E h)) ++
                ((buildTree E h (threshold E) (n.fix j r)).leaves.filter
                  (gHas E h)) ≠ [] := by
                intro e; exact h1 (List.append_eq_nil_iff.1 e).2
              simp [h1, h2]
            · simp only [ne_eq, not_not] at h1
              rw [h1, List.append_nil]
              simp
      obtain ⟨hv_ch, hfm_ch, hclr_ch, hne_ch⟩ := hseq_children (Nat.floor (M j) + 1) le_rfl
      have htree : (buildTree E h (threshold E) n).leaves =
          (List.range (Nat.floor (M j) + 1)).flatMap fun t =>
            (buildTree E h (threshold E) (n.fix j t)).leaves := by
        rw [buildTree, ite_eq_left_iff.2 (fun h' => absurd hfeas h')]
        dsimp only
        have hfound' : (select ((n.mat E).map (Int.cast : ℤ → ℚ))
            (order (maxCoord ℚ (n.mat E) (n.rhs h)))).find?
            (fun j => decide (maxCoord ℚ (n.mat E) (n.rhs h) j < (threshold E : ℚ))) =
            some j := by
          have h2 := hfound
          simp only [sel, coordinates_eq] at h2
          exact h2
        split
        · rename_i h'; rw [hfound'] at h'; cases h'
        · rename_i j' h'; rw [hfound'] at h'; cases h'
          simp [BranchTree.leaves, List.flatMap_map, M]
      have hbound_ch : slot₀ + (Nat.floor (M j) + 1) * stride ≤
          slot₀ + threshold E ^ kernelDim (n.mat E) := by
        have hmul : (Nat.floor (M j) + 1) * stride ≤ threshold E * stride :=
          Nat.mul_le_mul_right _ hfl_lt
        linarith
      have hstages_eq : ∀ {N : ℕ} (f g : {t // t ∈ List.range N} → Stage (tapeWidth E)),
          (∀ x, f x = g x) →
          (seqList ((List.range N).attach.map f)).out c'' =
            (seqList ((List.range N).attach.map g)).out c'' :=
        fun _ _ hfg => congrArg (fun l => (seqList l).out c'') (List.map_congr_left fun x _ => hfg x)
      dsimp only [Q]
      rw [hstages_eq (g := fun x => child x.1 (hlt le_rfl x))]
      all_goals try (intro x; simp only [child, dimension_eq])
      rw [htree]
      refine ⟨hv_ch, ?_, hne_ch⟩
      rw [slotRange_split (slotCount E) slot₀ (slot₀ + (Nat.floor (M j) + 1) * stride)
            (slot₀ + threshold E ^ kernelDim (n.mat E)) (Nat.le_add_right _ _) hbound_ch,
          List.filterMap_append,
          filterMap_slotRange_eq_nil E hclr_ch, List.append_nil]
      exact hfm_ch
  · -- Empty relaxation case
    simp only [hfeas, decide_false, Bool.false_eq_true, ↓reduceIte, constBitStage]
    have htree : (buildTree E h (threshold E) n).leaves = [] := by
      rw [buildTree, ite_eq_right_iff.2 (fun h' => absurd h' hfeas)]
      simp [BranchTree.leaves]
    refine ⟨hv_ev, ?_, ?_⟩
    · rw [htree]
      exact filterMap_slotRange_eq_nil E hclr₁
    · rw [htree]; simp [hne₁]
termination_by kernelDim (n.mat E)

/-- The retained leaves of the generated tree. -/
noncomputable def gLeaves (h : Fin k → ℤ) : List (Node m) :=
  (buildTree E h (threshold E) (Node.root m)).leaves.filter (gHas E h)

/-- **Correctness of `prepareStage E`**: on any `ValidTape E h cs`, decoding the output tape
gives the boxes of the retained leaves of the generated tree, in order. -/
theorem prepareStage_spec {h : Fin k → ℤ} {cs : List (Cell (tapeWidth E))} (hv : ValidTape E h cs) :
    decodeBoxes E ((prepareStage E).out cs) = (gLeaves E h).map (gItem E h) ∧
    (prepareStage E).bit cs = decide (gLeaves E h ≠ []) := by
  unfold prepareStage
  dsimp only [Stage.seq]
  -- Step 1: nonempty := 0
  set cs₁ := (affineStage 0 0
    (ix E (Track.nonempty : Address E))
    (ix_ne E (by simp))).out cs
  have hv₁ : ValidTape E h cs₁ :=
    validTape_of_preserves E (linTime_affine _ _ _ _)
      (preserves_affine _ _ _ _ _ fun ⟨_, h'⟩ => by have := ix_inj E h'; cases this) hv
  have hne₁ : num (ix E (Track.nonempty : Address E)) cs₁ = 0 := by
    have haff : affVal (0 : Fin (tapeWidth E) → ℤ) 0 cs = 0 := by simp [affVal]
    rw [affineStage_affVal _ _ _ (ne_nil_of_marked hv.1)
          (by rw [haff]; exact inRange_zero E hv.2.1), haff]
  -- Step 2: clear all `boxTag idx := 0`
  have hclr_loop : ∀ (idxs : List (Fin (slotCount E))) (c : List (Cell (tapeWidth E))),
      ValidTape E h c →
      let c' := (seqList (idxs.map fun idx =>
        affineStage 0 0 (ix E (Track.boxTag idx : Address E))
          (ix_ne E (by simp)))).out c
      ValidTape E h c' ∧
      num (ix E (Track.nonempty : Address E)) c' =
        num (ix E (Track.nonempty : Address E)) c ∧
      (∀ idx ∈ idxs,
        num (ix E (Track.boxTag idx : Address E)) c' = 0) ∧
      (∀ idx ∉ idxs,
        num (ix E (Track.boxTag idx : Address E)) c' =
        num (ix E (Track.boxTag idx : Address E)) c) := by
    intro idxs
    induction idxs with
    | nil => intro c hvc; exact ⟨hvc, rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
    | cons idx idxs ih =>
      intro c hvc
      set c₁ := (affineStage 0 0
        (ix E (Track.boxTag idx : Address E))
        (ix_ne E (by simp))).out c
      have hv_c₁ : ValidTape E h c₁ :=
        validTape_of_preserves E (linTime_affine _ _ _ _)
          (preserves_affine _ _ _ _ _ fun ⟨_, h'⟩ => by
            have := ix_inj E h'; cases this) hvc
      have hne_c₁ : num (ix E (Track.nonempty : Address E)) c₁ =
          num (ix E (Track.nonempty : Address E)) c :=
        (preserves_affine _ _ _ _
          (fun tr => tr = ix E (Track.nonempty : Address E))
          (fun e => by have := ix_inj E e; cases this)).num_eq hvc.1 rfl
      have h0_c₁ : num (ix E (Track.boxTag idx : Address E)) c₁ = 0 := by
        have haff : affVal (0 : Fin (tapeWidth E) → ℤ) 0 c = 0 := by simp [affVal]
        rw [affineStage_affVal _ _ _ (ne_nil_of_marked hvc.1)
              (by rw [haff]; exact inRange_zero E hvc.2.1), haff]
      have hne_idx : ∀ idx' : Fin (slotCount E), idx' ≠ idx →
          num (ix E (Track.boxTag idx' : Address E)) c₁ =
          num (ix E (Track.boxTag idx' : Address E)) c :=
        fun idx' hne => (preserves_affine _ _ _ _
          (fun tr => tr = ix E (Track.boxTag idx' : Address E))
          (fun e => hne (Track.boxTag.inj (ix_inj E e)).symm)).num_eq hvc.1 rfl
      obtain ⟨hv_r, hne_r, hmem_r, hnmem_r⟩ := ih c₁ hv_c₁
      refine ⟨hv_r, hne_r.trans hne_c₁, fun idx' hidx' => ?_, fun idx' hidx' => ?_⟩
      · change num _ ((seqList (idxs.map _)).out c₁) = 0
        rcases List.mem_cons.1 hidx' with rfl | hidx''
        · by_cases hm : idx' ∈ idxs
          · exact hmem_r idx' hm
          · rw [hnmem_r idx' hm, h0_c₁]
        · exact hmem_r idx' hidx''
      · change num _ ((seqList (idxs.map _)).out c₁) = _
        have hne : idx' ≠ idx := fun e => hidx' (by simp [e])
        have hnin : idx' ∉ idxs := fun hm => hidx' (by simp [hm])
        rw [hnmem_r idx' hnin, hne_idx idx' hne]
  obtain ⟨hv₂, hne₂, hzero₂, _⟩ := hclr_loop (List.finRange (slotCount E)) cs₁ hv₁
  set cs₂ := (seqList ((List.finRange (slotCount E)).map fun idx =>
    affineStage 0 0 (ix E (Track.boxTag idx : Address E))
      (ix_ne E (by simp)))).out cs₁
  -- Step 3: `nodeStage` from root
  obtain ⟨_, hfm₃, hne₃⟩ := nodeStage_spec E (nodeValid_root E) 0 (root_slot_bound E) hv₂
    (fun idx _ _ => hzero₂ idx (List.mem_finRange idx))
  set cs₃ := (nodeStage E (Node.root m) 0 (root_slot_bound E)).out cs₂
  have hpow_root : 0 + threshold E ^ kernelDim ((Node.root m).mat E) = slotCount E := by
    rw [zero_add, slotCount, dimension_eq, Node.mat, Node.root, kernelDim,
      kernel_augMat_empty (K := ℚ) E]
    rfl
  have hrl_eq : (buildTree E h (threshold E) (Node.root m)).leaves.filter
      (gHas E h) = gLeaves E h := rfl
  refine ⟨?_, ?_⟩
  · simp only [notStage_out, zeroStage_out]
    unfold decodeBoxes
    rw [hpow_root] at hfm₃
    rw [← slotRange_full (slotCount E), hfm₃, hrl_eq]
  · rw [notStage_bit, zeroStage_bit, hne₃, hrl_eq, hne₂, hne₁]
    by_cases hne : gLeaves E h ≠ []
    · simp [hne]
    · simp only [ne_eq, not_not] at hne
      simp [hne]

/-! ## Uniform bit-length bounds on offsets and widths -/

theorem nodeValid_of_mem_buildTree_leaves {n : Node m} (hn : NodeValid E n)
    {h : Fin k → ℤ} {n' : Node m}
    (hmem : n' ∈ (buildTree E h (threshold E) n).leaves) : NodeValid E n' := by
  rw [buildTree] at hmem
  split_ifs at hmem with hfeas
  · dsimp only at hmem
    split at hmem
    · simp only [BranchTree.leaves, List.mem_singleton] at hmem
      rwa [hmem]
    · rename_i j hfind
      have hj : j ∈ select ((n.mat E).map (Int.cast : ℤ → ℚ))
          (order (maxCoord ℚ (n.mat E) (n.rhs h))) :=
        List.mem_of_find?_eq_some hfind
      have hlt : maxCoord ℚ (n.mat E) (n.rhs h) j < (threshold E : ℚ) := by
        simpa using List.find?_some hfind
      have hM0 : 0 ≤ maxCoord ℚ (n.mat E) (n.rhs h) j := by
        obtain ⟨c, hc⟩ := hfeas
        exact ((mem_feasible.1 hc).2.2 j).trans (le_maxCoord hc j)
      have hfl : Nat.floor (maxCoord ℚ (n.mat E) (n.rhs h) j) < threshold E :=
        (Nat.floor_lt hM0).2 hlt
      simp only [BranchTree.leaves, List.flatMap_map, List.mem_flatMap,
        List.mem_range] at hmem
      obtain ⟨t, ht, hmem_t⟩ := hmem
      have _hdec : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) := kernelDim_fix_lt hj t
      exact nodeValid_of_mem_buildTree_leaves (nodeValid_fix E hn j (by omega)) hmem_t
  · simp [BranchTree.leaves] at hmem
termination_by kernelDim (n.mat E)

end Correctness

end LinearFiber.EffectiveInput.Tree

/-! ## Part 3. Normalizing, compacting and measuring the slots

Generic stages over any layout of slot tracks (`Lay`): `normalize` puts every slot into the normal
form `nslot` (invalid tags give the unused values `e0`; widths below the shape dimension become
at least `1`, the others `1`), `compact` moves the used slots to the front in their order (the
contents become `cpt` of the old ones), and `roomStage` writes `2 * Σ + 1` for a fixed list of
summands `|z j|` and `c * max 0 (z j)` on an accumulator track. -/

namespace LinearFiber.EffectiveInput.Slots

open LinearFiber.Arithmetic
open LinearFiber.Prepare (LinTime Preserves constBitStage linTime_constBit preserves_constBit
  branchStage LinTime.branch Preserves.branch seqList seqList_nil_out seqList_cons_out
  linTime_seqList preserves_seqList linTime_affine preserves_affine linTime_neg preserves_neg
  linTime_eqZero preserves_eqZero linTime_zero ne_nil_of_marked one_le_length_of_marked)

/-! ### Writing several tracks in one pass list -/

section Writes
variable {w : ℕ} [NeZero w]

omit [NeZero w] in
theorem num_inRange {cs : List (Cell w)} (hcs : cs ≠ []) (j : Fin w) :
    InRange cs.length (num j cs) := by
  have h := sval_mem_range (l := track j cs) (by
    intro e; apply hcs; simpa using congrArg List.length e)
  simpa [InRange, num] using h

theorem marked_ne_nil {cs : List (Cell w)} (h : Marked cs) : cs ≠ [] := ne_nil_of_marked h

/-- A list of affine writes whose coefficients never read a written track. -/
theorem seqList_writes {α : Type*} (ts : List α) (tgt : α → Fin w) (htgt : ∀ a, tgt a ≠ 0)
    (coef : α → Fin w → ℤ) (d : α → ℤ) (hnd : (ts.map tgt).Nodup)
    (hread : ∀ a ∈ ts, ∀ b ∈ ts, coef a (tgt b) = 0)
    {cs : List (Cell w)} (hcs : Marked cs)
    (hR : ∀ a ∈ ts, InRange cs.length (affVal (coef a) (d a) cs)) :
    let out := (seqList (ts.map fun a => affineStage (coef a) (d a) (tgt a) (htgt a))).out cs
    out.length = cs.length ∧ (∀ a ∈ ts, num (tgt a) out = affVal (coef a) (d a) cs) ∧
      ∀ j, j ∉ ts.map tgt → track j out = track j cs := by
  induction ts generalizing cs with
  | nil => exact ⟨rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
  | cons a ts ih =>
    intro out
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    set c₁ := (affineStage (coef a) (d a) (tgt a) (htgt a)).out cs with hc₁
    have hm₁ : Marked c₁ := (affineStage (coef a) (d a) (tgt a) (htgt a)).marked cs hcs
    have hl₁ : c₁.length = cs.length := affineStage_length _ _ _ _
    have hnum₁ : num (tgt a) c₁ = affVal (coef a) (d a) cs :=
      affineStage_affVal _ _ _ (marked_ne_nil hcs) (hR a (by simp))
    have htr₁ : ∀ j, j ≠ tgt a → track j c₁ = track j cs :=
      fun j hj => affineStage_track _ _ _ _ hj
    have haff : ∀ b ∈ ts, affVal (coef b) (d b) c₁ = affVal (coef b) (d b) cs := by
      intro b hb
      unfold affVal
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = tgt a
      · subst hj; rw [hread b (by simp [hb]) a (by simp)]; simp
      · simp only [num, htr₁ j hj]
    obtain ⟨hl, hv, ht⟩ := ih (cs := c₁) hnd.2
      (fun b hb c hc => hread b (by simp [hb]) c (by simp [hc])) hm₁
      (fun b hb => by rw [haff b hb, hl₁]; exact hR b (by simp [hb]))
    refine ⟨hl.trans hl₁, fun b hb => ?_, fun j hj => ?_⟩
    · change num (tgt b) ((seqList _).out c₁) = _
      rcases List.mem_cons.1 hb with rfl | hb
      · have hnot : tgt b ∉ ts.map tgt := by
          simp only [List.mem_map, not_exists, not_and]
          exact fun x hx e => hnd.1 ⟨x, hx, e⟩
        rw [num, ht _ hnot, ← num, hnum₁]
      · rw [hv b hb, haff b hb]
    · change track j ((seqList _).out c₁) = _
      simp only [List.map_cons, List.mem_cons, not_or] at hj
      rw [ht j hj.2, htr₁ j hj.1]

end Writes

/-! ### Slots -/

/-- The fields of a slot: the tag, the widths and the offsets. -/
abbrev Fld (d m : ℕ) := Unit ⊕ Fin d ⊕ Fin m

/-- The values of an unused slot. -/
def e0 {d m : ℕ} : Fld d m → ℤ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

structure Lay (w N d m : ℕ) [NeZero w] where
  pos : Fin N → Fld d m → Fin w
  inj : ∀ i f i' f', pos i f = pos i' f' → i = i' ∧ f = f'
  ne : ∀ i f, pos i f ≠ 0
  scr : Fin w
  scr_ne : scr ≠ 0
  scr_pos : ∀ i f, pos i f ≠ scr

section Slots
variable {w N d m : ℕ} [NeZero w] (L : Lay w N d m)

/-- The values held by slot `i`. -/
def val (cs : List (Cell w)) (i : Fin N) (f : Fld d m) : ℤ := num (L.pos i f) cs

def flds (d m : ℕ) : List (Fld d m) :=
  .inl () :: ((List.finRange d).map (.inr ∘ .inl) ++ (List.finRange m).map (.inr ∘ .inr))

theorem mem_flds (f : Fld d m) : f ∈ flds d m := by
  rcases f with ⟨⟩ | t | r <;> simp [flds]

theorem nodup_flds : (flds d m).Nodup := by
  unfold flds
  rw [List.nodup_cons]
  refine ⟨by simp, List.Nodup.append ?_ ?_ ?_⟩
  · exact (List.nodup_finRange d).map fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
  · exact (List.nodup_finRange m).map fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
  · intro x hx hy
    simp only [List.mem_map, Function.comp_apply] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, h⟩
    cases h

/-- Write the constants `v` into slot `i`. -/
def setSlot (i : Fin N) (v : Fld d m → ℤ) : Stage w :=
  seqList ((flds d m).map fun f => affineStage 0 (v f) (L.pos i f) (L.ne i f))

/-- Copy slot `src` into slot `dst`. -/
def copySlot (src dst : Fin N) : Stage w :=
  seqList ((flds d m).map fun f =>
    affineStage (Pi.single (L.pos src f) 1) 0 (L.pos dst f) (L.ne dst f))

/-- Small values: every slot value and the constants used fit with room. -/
def Ok (cs : List (Cell w)) : Prop := Marked cs ∧ 2 ≤ cs.length

theorem one_inRange {n : ℕ} (h : 2 ≤ n) : InRange n 1 := by
  have : (2 : ℤ) ≤ 2 ^ (n - 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 1 ≤ n - 1 by omega)
    exact_mod_cast this
  constructor <;> omega

theorem e0_inRange {n : ℕ} (h : 2 ≤ n) (f : Fld d m) : InRange n (e0 f) := by
  have h1 := one_inRange h
  have hp : (0 : ℤ) < 2 ^ (n - 1) := by positivity
  obtain ⟨h1a, h1b⟩ := h1
  rcases f with _ | _ | _ <;> simp only [e0, InRange] <;> constructor <;> linarith

theorem map_pos_nodup (i : Fin N) : ((flds d m).map (L.pos i)).Nodup :=
  (nodup_flds).map (fun f f' e => (L.inj i f i f' e).2)

theorem setSlot_spec (i : Fin N) (v : Fld d m → ℤ) {cs : List (Cell w)} (hcs : Marked cs)
    (hR : ∀ f, InRange cs.length (v f)) :
    let out := (setSlot L i v).out cs
    out.length = cs.length ∧ (∀ f, num (L.pos i f) out = v f) ∧
      ∀ j, (∀ f, j ≠ L.pos i f) → track j out = track j cs := by
  have h := seqList_writes (flds d m) (L.pos i) (L.ne i) (fun _ => 0) v (map_pos_nodup L i)
    (fun _ _ _ _ => rfl) hcs (fun f _ => by simpa [affVal] using hR f)
  unfold setSlot
  refine ⟨h.1, fun f => by simpa [affVal] using h.2.1 f (mem_flds f), fun j hj => h.2.2 j ?_⟩
  simp only [List.mem_map, not_exists, not_and]
  exact fun f _ e => hj f e.symm

theorem copySlot_spec {src dst : Fin N} (hne : src ≠ dst) {cs : List (Cell w)} (hcs : Marked cs) :
    let out := (copySlot L src dst).out cs
    out.length = cs.length ∧ (∀ f, num (L.pos dst f) out = num (L.pos src f) cs) ∧
      ∀ j, (∀ f, j ≠ L.pos dst f) → track j out = track j cs := by
  have hcoef : ∀ f, affVal (Pi.single (L.pos src f) 1) 0 cs = num (L.pos src f) cs := by
    intro f
    simp [affVal, Pi.single_apply]
  have h := seqList_writes (flds d m) (L.pos dst) (L.ne dst) (fun f => Pi.single (L.pos src f) 1)
    (fun _ => 0) (map_pos_nodup L dst)
    (fun a _ b _ => by
      simp only [Pi.single_apply]
      rw [ite_eq_right_iff]
      intro e; exact absurd (L.inj _ _ _ _ e).1.symm hne)
    hcs (fun f _ => by rw [hcoef]; exact num_inRange (marked_ne_nil hcs) _)
  unfold copySlot
  refine ⟨h.1, fun f => by rw [h.2.1 f (mem_flds f), hcoef], fun j hj => h.2.2 j ?_⟩
  simp only [List.mem_map, not_exists, not_and]
  exact fun f _ e => hj f e.symm


/-! ### Compaction -/

/-- The unused slots have the values `e0`. -/
def Norm (cs : List (Cell w)) : Prop := ∀ i, val L cs i (.inl ()) = 0 → val L cs i = e0

def content (cs : List (Cell w)) (i : Fin N) : Option (Fld d m → ℤ) :=
  if val L cs i (.inl ()) = 0 then none else some (val L cs i)

def contents (cs : List (Cell w)) : List (Option (Fld d m → ℤ)) := List.ofFn (content L cs)

/-- Copy slot `j + 1` into slot `j`. -/
def copyAt (j : ℕ) : Stage w :=
  if h : j + 1 < N then copySlot L ⟨j + 1, h⟩ ⟨j, by omega⟩ else constBitStage true

def lastEmpty : Stage w :=
  if h : 0 < N then setSlot L ⟨N - 1, by omega⟩ e0 else constBitStage true

/-- Remove slot `i`, moving the later slots one place down. -/
def shiftLeft (i : ℕ) : Stage w :=
  (seqList ((List.range' i (N - 1 - i)).map (copyAt L))).seq (lastEmpty L)

def stepAt (i : ℕ) : Stage w :=
  if h : i < N then
    branchStage (zeroStage (L.pos ⟨i, h⟩ (.inl ()))) (shiftLeft L i) (constBitStage true)
  else constBitStage true

def down : ℕ → Stage w
  | 0 => constBitStage true
  | i + 1 => (stepAt L i).seq (down i)

/-- Compaction of the used slots to the front, keeping their order. -/
def compact : Stage w := down L N

/-- The list with the present entries first and then the absent ones. -/
def cpt {α : Type*} (l : List (Option α)) : List (Option α) :=
  (l.filterMap id).map some ++ List.replicate (l.length - (l.filterMap id).length) none

theorem filterMap_length_le {α : Type*} (l : List (Option α)) :
    (l.filterMap id).length ≤ l.length := List.length_filterMap_le _ _

theorem cpt_congr {α : Type*} {l l' : List (Option α)} (h1 : l.filterMap id = l'.filterMap id)
    (h2 : l.length = l'.length) : cpt l = cpt l' := by
  unfold cpt; rw [h1, h2]

theorem cpt_concat_none {α : Type*} {B : List (Option α)} (hB : cpt B = B) :
    cpt (B ++ [none]) = B ++ [none] := by
  have hle := filterMap_length_le B
  conv_rhs => rw [← hB]
  unfold cpt
  have e : List.filterMap id ([none] : List (Option α)) = [] := rfl
  simp only [List.filterMap_append, e, List.append_nil, List.length_append, List.length_nil,
    Nat.add_zero, List.length_singleton, List.append_assoc]
  rw [show B.length + 1 - (B.filterMap id).length = (B.length - (B.filterMap id).length) + 1
    by omega, List.replicate_succ']

theorem cpt_cons_some {α : Type*} {B : List (Option α)} (hB : cpt B = B) (a : α) :
    cpt (some a :: B) = some a :: B := by
  conv_rhs => rw [← hB]
  unfold cpt
  simp

theorem val_nums_eq {cs cs' : List (Cell w)} (h : ∀ i f, val L cs' i f = val L cs i f) :
    contents L cs' = contents L cs := by
  unfold contents content
  congr 1; funext i
  have : val L cs' i = val L cs i := funext (h i)
  rw [this]


/-- The values of all slots. -/
def vals (cs : List (Cell w)) : Fin N → Fld d m → ℤ := val L cs

/-- `S` keeps the length and acts on the slot values by `F`. -/
def Acts (S : Stage w) (F : (Fin N → Fld d m → ℤ) → (Fin N → Fld d m → ℤ)) : Prop :=
  ∀ cs, Marked cs → 2 ≤ cs.length →
    (S.out cs).length = cs.length ∧ vals L (S.out cs) = F (vals L cs)

theorem Acts.seq {A B : Stage w} {F G} (hA : Acts L A F) (hB : Acts L B G) :
    Acts L (A.seq B) (G ∘ F) := by
  intro cs hcs h2l
  obtain ⟨h1, h2⟩ := hA cs hcs h2l
  obtain ⟨h3, h4⟩ := hB _ (A.marked cs hcs) (h1 ▸ h2l)
  exact ⟨h3.trans h1, by simp only [Stage.seq, h4, h2, Function.comp_apply]⟩

theorem acts_const (v : Bool) : Acts L (constBitStage v) id :=
  fun _ _ _ => ⟨rfl, rfl⟩

theorem seqList_append_out (A B : List (Stage w)) (cs : List (Cell w)) :
    (seqList (A ++ B)).out cs = (seqList B).out ((seqList A).out cs) := by
  induction A generalizing cs with
  | nil => rfl
  | cons S A ih => exact ih (S.out cs)

theorem seqList_append_marked (A B : List (Stage w)) (cs : List (Cell w)) (h : Marked cs) :
    Marked ((seqList A).out cs) := (seqList A).marked cs h

theorem acts_seqList_append {A B : List (Stage w)} {F G} (hA : Acts L (seqList A) F)
    (hB : Acts L (seqList B) G) : Acts L (seqList (A ++ B)) (G ∘ F) := by
  intro cs hcs h2l
  rw [seqList_append_out]
  exact (hA.seq L hB) cs hcs h2l

theorem acts_seqList_single {S : Stage w} {F} (h : Acts L S F) : Acts L (seqList [S]) F :=
  fun cs hcs h2l => h cs hcs h2l

/-- The values of the slot after `k`, and `e0` after the last slot. -/
def nxt {X : Type*} (x0 : X) (v : Fin N → X) (k : Fin N) : X :=
  if h : k.val + 1 < N then v ⟨k.val + 1, h⟩ else x0

theorem val_of_track {cs cs' : List (Cell w)} {i : Fin N} {f : Fld d m}
    (h : track (L.pos i f) cs' = track (L.pos i f) cs) : val L cs' i f = val L cs i f := by
  simp only [val, num, h]

theorem acts_copyAt (j : ℕ) (hj : j + 1 < N) :
    Acts L (copyAt L j) fun v k => if k.val = j then nxt e0 v k else v k := by
  intro cs hcs _
  have hne : (⟨j + 1, hj⟩ : Fin N) ≠ ⟨j, by omega⟩ := by simp [Fin.ext_iff]
  obtain ⟨hl, hv, ht⟩ := copySlot_spec L hne hcs
  unfold copyAt
  simp only [hj, ↓reduceDIte]
  refine ⟨hl, funext fun k => funext fun f => ?_⟩
  by_cases hk : k.val = j
  · obtain ⟨k, hkN⟩ := k
    simp only at hk
    subst hk
    simp only [vals, nxt, hj, ↓reduceIte, ↓reduceDIte]
    exact hv f
  · simp only [vals, hk, ↓reduceIte]
    refine val_of_track L (ht _ fun f' e => hk ?_)
    exact congrArg Fin.val (L.inj _ _ _ _ e).1

theorem acts_lastEmpty (hN : 0 < N) :
    Acts L (lastEmpty L) fun v k => if k.val = N - 1 then e0 else v k := by
  intro cs hcs h2l
  obtain ⟨hl, hv, ht⟩ := setSlot_spec L ⟨N - 1, by omega⟩ e0 hcs (fun f => e0_inRange h2l f)
  unfold lastEmpty
  simp only [hN, ↓reduceDIte]
  refine ⟨hl, funext fun k => funext fun f => ?_⟩
  by_cases hk : k.val = N - 1
  · obtain ⟨k, hkN⟩ := k
    simp only at hk
    subst hk
    simp only [vals, ↓reduceIte]
    exact hv f
  · simp only [vals, hk, ↓reduceIte]
    refine val_of_track L (ht _ fun f' e => hk ?_)
    exact congrArg Fin.val (L.inj _ _ _ _ e).1


theorem acts_ext {S : Stage w} {F G} (h : Acts L S F) (e : ∀ v, F v = G v) : Acts L S G := by
  intro cs hcs h2l
  obtain ⟨h1, h2⟩ := h cs hcs h2l
  exact ⟨h1, h2.trans (e _)⟩

theorem acts_copies (i t : ℕ) (hit : i + t ≤ N - 1) :
    Acts L (seqList ((List.range' i t).map (copyAt L)))
      fun v k => if i ≤ k.val ∧ k.val < i + t then nxt e0 v k else v k := by
  induction t with
  | zero =>
    refine acts_ext L (acts_const L true) fun v => ?_
    funext k; simp
  | succ t ih =>
    rw [List.range'_concat, List.map_append, List.map_singleton, Nat.one_mul]
    refine acts_ext L (acts_seqList_append L (ih (by omega))
      (acts_seqList_single L (acts_copyAt L (i + t) (by omega)))) fun v => ?_
    funext k
    simp only [Function.comp_apply]
    by_cases hk : k.val = i + t
    · have h1 : k.val + 1 < N := by omega
      simp only [hk, ↓reduceIte, nxt, h1, ↓reduceDIte, show i ≤ i + t by omega,
        show i + t < i + (t + 1) by omega, and_self]
      simp only [show i + t + 1 = k.val + 1 by omega]
      have h2 : ¬ (k.val + 1 < i + t) := by omega
      simp [h2, h1]
    · simp only [hk, ↓reduceIte]
      have : (i ≤ k.val ∧ k.val < i + t) ↔ (i ≤ k.val ∧ k.val < i + (t + 1)) := by omega
      simp only [this]

theorem acts_shiftLeft (i : ℕ) (hi : i < N) :
    Acts L (shiftLeft L i) fun v k => if k.val < i then v k else nxt e0 v k := by
  refine acts_ext L ((acts_copies L i (N - 1 - i) (by omega)).seq L
    (acts_lastEmpty L (by omega))) fun v => ?_
  funext k
  simp only [Function.comp_apply]
  by_cases hk : k.val = N - 1
  · have : ¬ (N - 1 < i) := by omega
    simp only [hk, ↓reduceIte, this, nxt]
    simp [show ¬ (N - 1 + 1 < N) by omega]
  · simp only [hk, ↓reduceIte]
    by_cases hki : k.val < i
    · simp [hki, show ¬ i ≤ k.val by omega]
    · simp [hki, show i ≤ k.val by omega, show k.val < i + (N - 1 - i) by omega]


/-- Contents of slot values: `none` for a zero tag. -/
def cont (v : Fin N → Fld d m → ℤ) (i : Fin N) : Option (Fld d m → ℤ) :=
  if v i (.inl ()) = 0 then none else some (v i)

def NormV (v : Fin N → Fld d m → ℤ) : Prop := ∀ i, v i (.inl ()) = 0 → v i = e0

def shiftF (i : ℕ) (v : Fin N → Fld d m → ℤ) : Fin N → Fld d m → ℤ :=
  fun k => if k.val < i then v k else nxt e0 v k

theorem normV_shiftF {v : Fin N → Fld d m → ℤ} (hv : NormV v) (i : ℕ) : NormV (shiftF i v) := by
  intro k hk
  unfold shiftF nxt at hk ⊢
  by_cases h1 : k.val < i
  · simp only [h1, ↓reduceIte] at hk ⊢; exact hv k hk
  · by_cases h2 : k.val + 1 < N
    · simp only [h1, h2, ↓reduceIte, ↓reduceDIte] at hk ⊢; exact hv _ hk
    · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]

theorem ofFn_shiftF (v : Fin N → Fld d m → ℤ) (i : ℕ) (hi : i < N) :
    List.ofFn (cont (shiftF i v)) =
      (List.ofFn (cont v)).take i ++ (List.ofFn (cont v)).drop (i + 1) ++ [none] := by
  apply List.ext_getElem
  · simp; omega
  intro k h1 h2
  simp only [List.length_ofFn] at h1
  rw [List.getElem_ofFn]
  by_cases hk : k < i
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_take, List.getElem_ofFn]
    simp [cont, shiftF, hk]
  · by_cases hk' : k + 1 < N
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
        List.getElem_drop, List.getElem_ofFn]
      have e : i + 1 + (k - (List.take i (List.ofFn (cont v))).length) = k + 1 := by
        simp; omega
      simp only [e]
      simp [cont, shiftF, hk, nxt, hk']
    · rw [List.getElem_append_right (by simp; omega)]
      simp [cont, shiftF, hk, nxt, hk', e0]


theorem stepAt_spec {i : ℕ} (hi : i < N) {cs : List (Cell w)} (hcs : Marked cs)
    (h2l : 2 ≤ cs.length) :
    ((stepAt L i).out cs).length = cs.length ∧
      vals L ((stepAt L i).out cs) =
        if vals L cs ⟨i, hi⟩ (.inl ()) = 0 then shiftF i (vals L cs) else vals L cs := by
  unfold stepAt
  simp only [hi, ↓reduceDIte, branchStage, zeroStage_bit, zeroStage_out]
  by_cases h0 : num (L.pos ⟨i, hi⟩ (.inl ())) cs = 0
  · have h0' : vals L cs ⟨i, hi⟩ (.inl ()) = 0 := h0
    simp only [h0, decide_true, ↓reduceIte, h0']
    exact acts_shiftLeft L i hi cs hcs h2l
  · have h0' : ¬ vals L cs ⟨i, hi⟩ (.inl ()) = 0 := h0
    simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, h0']
    exact ⟨rfl, rfl⟩

theorem down_spec (i : ℕ) : i ≤ N → ∀ (cs : List (Cell w)), Marked cs → 2 ≤ cs.length →
    NormV (vals L cs) → ∀ (A B : List (Option (Fld d m → ℤ))),
    List.ofFn (cont (vals L cs)) = A ++ B → A.length = i → cpt B = B →
    ((down L i).out cs).length = cs.length ∧ NormV (vals L ((down L i).out cs)) ∧
      List.ofFn (cont (vals L ((down L i).out cs))) = cpt (A ++ B) := by
  induction i with
  | zero =>
    intro _ cs _ _ hn A B hC hA hB
    rw [List.length_eq_zero_iff] at hA
    subst hA
    refine ⟨rfl, hn, ?_⟩
    show List.ofFn (cont (vals L cs)) = _
    rw [hC, List.nil_append, hB]
  | succ i ih =>
    intro hi cs hcs h2l hn A B hC hA hB
    obtain ⟨A', x, rfl⟩ := Arithmetic.exists_append_singleton
      (show A ≠ [] by rintro rfl; simp at hA)
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hA
    subst hA
    obtain ⟨hl₁, hv₁⟩ := stepAt_spec L (show A'.length < N by omega) hcs h2l
    have hx : x = cont (vals L cs) ⟨A'.length, by omega⟩ := by
      have := congrArg (fun l => l[A'.length]?) hC
      simp only [List.getElem?_ofFn, List.append_assoc, List.singleton_append] at this
      rw [List.getElem?_append_right (by omega), Nat.sub_self] at this
      simp at this
      obtain ⟨_, h⟩ := this
      exact h.symm
    rw [show (down L (A'.length + 1)).out cs = (down L A'.length).out ((stepAt L A'.length).out cs)
      from rfl]
    by_cases h0 : vals L cs ⟨A'.length, by omega⟩ (.inl ()) = 0
    · rw [if_pos h0] at hv₁
      have hx0 : x = none := by simp [hx, cont, h0]
      have hC' : List.ofFn (cont (vals L ((stepAt L A'.length).out cs))) =
          A' ++ (B ++ [none]) := by
        rw [hv₁, ofFn_shiftF _ _ (by omega), hC]
        simp
      obtain ⟨h1, h2, h3⟩ := ih (by omega) _ ((stepAt L _).marked cs hcs)
        (hl₁ ▸ h2l) (hv₁ ▸ normV_shiftF hn _) A' (B ++ [none]) hC' rfl (cpt_concat_none hB)
      refine ⟨h1.trans hl₁, h2, h3.trans (cpt_congr ?_ ?_)⟩
      · simp [hx0]
      · simp
    · rw [if_neg h0] at hv₁
      have hxs : x = some (vals L cs ⟨A'.length, by omega⟩) := by simp [hx, cont, h0]
      obtain ⟨h1, h2, h3⟩ := ih (by omega) _ ((stepAt L _).marked cs hcs)
        (hl₁ ▸ h2l) (hv₁ ▸ hn) A' (x :: B) (by rw [hv₁, hC]; simp)
        rfl (by rw [hxs]; exact cpt_cons_some hB _)
      exact ⟨h1.trans hl₁, h2, by rw [h3]; simp⟩

theorem compact_spec {cs : List (Cell w)} (hcs : Marked cs) (h2l : 2 ≤ cs.length)
    (hn : NormV (vals L cs)) :
    ((compact L).out cs).length = cs.length ∧ NormV (vals L ((compact L).out cs)) ∧
      List.ofFn (cont (vals L ((compact L).out cs))) = cpt (List.ofFn (cont (vals L cs))) := by
  have := down_spec L N le_rfl cs hcs h2l hn (List.ofFn (cont (vals L cs))) [] (by simp)
    (by simp) rfl
  simp only [List.append_nil] at this
  exact this


/-! ### Normalization -/

section Norm
variable (Ns : ℕ) (dimOf : ℕ → ℕ)

/-- A test writing only the scratch track. -/
def TestOk (S : Stage w) (b : (Fin N → Fld d m → ℤ) → Bool) (Pre : List (Cell w) → Prop) :
    Prop :=
  ∀ cs, Marked cs → Pre cs → (S.out cs).length = cs.length ∧
    (∀ j, j ≠ L.scr → track j (S.out cs) = track j cs) ∧ S.bit cs = b (vals L cs)

theorem vals_of_tracks {cs cs' : List (Cell w)} (h : ∀ j, j ≠ L.scr → track j cs' = track j cs) :
    vals L cs' = vals L cs :=
  funext fun i => funext fun f => val_of_track L (h _ (L.scr_pos i f))

/-- Values bounded by `M`, with room for the constants of the tests. -/
def Bnd (M : ℕ) (cs : List (Cell w)) : Prop :=
  Marked cs ∧ 1 ≤ M ∧ (M : ℤ) + Ns + 2 ≤ 2 ^ (cs.length - 1) ∧ ∀ i f, |vals L cs i f| ≤ M

theorem affVal_single (j : Fin w) (a c : ℤ) (cs : List (Cell w)) :
    affVal (Pi.single j a) c cs = c + a * num j cs := by
  simp [affVal, Pi.single_apply]

theorem bnd_two {M : ℕ} {cs : List (Cell w)} (h : Bnd L Ns M cs) : 2 ≤ cs.length := by
  obtain ⟨_, hM, hn, _⟩ := h
  by_contra hlt
  have : cs.length - 1 ≤ 0 := by omega
  have h1 : (2 : ℤ) ^ (cs.length - 1) ≤ 1 := by
    rw [Nat.le_zero.1 this]; simp
  omega

theorem testOk_slot (i : Fin N) (f : Fld d m) (a c : ℤ) (ha : |a| = 1) (hc : |c| ≤ Ns + 1)
    (M : ℕ) :
    TestOk L (negStage (Pi.single (L.pos i f) a) c L.scr L.scr_ne)
      (fun v => decide (c + a * v i f < 0)) (Bnd L Ns M) := by
  intro cs hcs hP
  have hR : InRange cs.length (affVal (Pi.single (L.pos i f) a) c cs) := by
    obtain ⟨_, _, hn, hb⟩ := hP
    have hx := hb i f
    rw [affVal_single]
    have : |c + a * num (L.pos i f) cs| ≤ Ns + 1 + M := by
      calc |c + a * num (L.pos i f) cs| ≤ |c| + |a * num (L.pos i f) cs| := abs_add_le _ _
        _ = |c| + |vals L cs i f| := by rw [abs_mul, ha, one_mul]; rfl
        _ ≤ Ns + 1 + M := by linarith
    rw [abs_le] at this
    constructor <;> linarith
  refine ⟨?_, fun j hj => ?_, ?_⟩
  · simp [negStage, Stage.seq, signStage_out, affineStage_length]
  · simp only [negStage, Stage.seq, signStage_out]
    exact affineStage_track _ c L.scr_ne cs hj
  · rw [negStage_bit _ c L.scr_ne (marked_ne_nil hcs) hR, affVal_single]; rfl

theorem testOk_slotEq (i : Fin N) (f : Fld d m) (c : ℤ) (hc : |c| ≤ Ns + 1) (M : ℕ) :
    TestOk L (eqZeroStage (Pi.single (L.pos i f) 1) c L.scr L.scr_ne)
      (fun v => decide (c + v i f = 0)) (Bnd L Ns M) := by
  intro cs hcs hP
  have hR : InRange cs.length (affVal (Pi.single (L.pos i f) 1) c cs) := by
    obtain ⟨_, _, hn, hb⟩ := hP
    have hx := hb i f
    rw [affVal_single, one_mul]
    have : |c + num (L.pos i f) cs| ≤ Ns + 1 + M := by
      calc |c + num (L.pos i f) cs| ≤ |c| + |vals L cs i f| := abs_add_le _ _
        _ ≤ Ns + 1 + M := by linarith
    rw [abs_le] at this
    constructor <;> linarith
  refine ⟨?_, fun j hj => ?_, ?_⟩
  · simp [eqZeroStage, Stage.seq, zeroStage_out, affineStage_length]
  · simp only [eqZeroStage, Stage.seq, zeroStage_out]
    exact affineStage_track _ c L.scr_ne cs hj
  · rw [eqZeroStage_bit _ c L.scr_ne (marked_ne_nil hcs) hR, affVal_single, one_mul]; rfl

/-- Bounded values stay bounded. -/
def PresB (M : ℕ) (F : (Fin N → Fld d m → ℤ) → (Fin N → Fld d m → ℤ)) : Prop :=
  ∀ v : Fin N → Fld d m → ℤ, (∀ i f, |v i f| ≤ (M : ℤ)) → ∀ i f, |F v i f| ≤ (M : ℤ)

def ActsB (M : ℕ) (S : Stage w) (F : (Fin N → Fld d m → ℤ) → (Fin N → Fld d m → ℤ)) : Prop :=
  ∀ cs, Bnd L Ns M cs → (S.out cs).length = cs.length ∧ vals L (S.out cs) = F (vals L cs)

theorem bnd_out {M : ℕ} {S : Stage w} {F} (hS : ActsB L Ns M S F) (hF : PresB M F)
    {cs : List (Cell w)} (h : Bnd L Ns M cs) : Bnd L Ns M (S.out cs) := by
  obtain ⟨hl, hv⟩ := hS cs h
  obtain ⟨hm, hM, hn, hb⟩ := h
  exact ⟨S.marked cs hm, hM, by rw [hl]; exact hn, by rw [hv]; exact hF _ hb⟩

theorem ActsB.seq {M : ℕ} {A B : Stage w} {F G} (hA : ActsB L Ns M A F) (hF : PresB M F)
    (hB : ActsB L Ns M B G) : ActsB L Ns M (A.seq B) (G ∘ F) := by
  intro cs h
  obtain ⟨h1, h2⟩ := hA cs h
  obtain ⟨h3, h4⟩ := hB _ (bnd_out L Ns hA hF h)
  exact ⟨h3.trans h1, by simp only [Stage.seq, h4, h2, Function.comp_apply]⟩

theorem PresB.comp {M : ℕ} {F G} (hF : PresB M F) (hG : PresB M G) : PresB (N := N) (d := d)
    (m := m) M (G ∘ F) := fun v hv => hG _ (hF v hv)

theorem Acts.actsB {M : ℕ} {S : Stage w} {F} (h : Acts L S F) : ActsB L Ns M S F :=
  fun cs hb => h cs hb.1 (bnd_two L Ns hb)

theorem actsB_ext {M : ℕ} {S : Stage w} {F G} (h : ActsB L Ns M S F) (e : ∀ v, F v = G v) :
    ActsB L Ns M S G := fun cs hb => ⟨(h cs hb).1, (h cs hb).2.trans (e _)⟩

theorem actsB_branch {M : ℕ} {T Y Z : Stage w} {b} (hT : TestOk L T b (Bnd L Ns M))
    {FY FZ} (hY : ActsB L Ns M Y FY) (hZ : ActsB L Ns M Z FZ) :
    ActsB L Ns M (branchStage T Y Z) (fun v => if b v then FY v else FZ v) := by
  intro cs hP
  obtain ⟨hl, htr, hb⟩ := hT cs hP.1 hP
  have hv := vals_of_tracks L htr
  have hP' : Bnd L Ns M (T.out cs) := by
    obtain ⟨hm, hM, hn, hbd⟩ := hP
    exact ⟨T.marked cs hm, hM, by rw [hl]; exact hn, by rw [hv]; exact hbd⟩
  simp only [branchStage, hb]
  cases hbv : b (vals L cs)
  · obtain ⟨h1, h2⟩ := hZ _ hP'
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨h1.trans hl, by rw [h2, hv]⟩
  · obtain ⟨h1, h2⟩ := hY _ hP'
    simp only [↓reduceIte]
    exact ⟨h1.trans hl, by rw [h2, hv]⟩

theorem actsB_seqList_cons {M : ℕ} {S : Stage w} {Ss : List (Stage w)} {F G}
    (hS : ActsB L Ns M S F) (hF : PresB M F) (hSs : ActsB L Ns M (seqList Ss) G) :
    ActsB L Ns M (seqList (S :: Ss)) (G ∘ F) := hS.seq L Ns hF hSs


/-- Write the constant `c` into field `f` of slot `i`. -/
def setF (i : Fin N) (f : Fld d m) (c : ℤ) : Stage w :=
  affineStage 0 c (L.pos i f) (L.ne i f)

def updF (i : Fin N) (f : Fld d m) (c : ℤ) (v : Fin N → Fld d m → ℤ) : Fin N → Fld d m → ℤ :=
  Function.update v i (Function.update (v i) f c)

theorem acts_setF (i : Fin N) (f : Fld d m) (c : ℤ) (hc : |c| ≤ 1) :
    Acts L (setF L i f c) (updF i f c) := by
  intro cs hcs h2l
  have hR : InRange cs.length (affVal 0 c cs) := by
    have h1 := one_inRange h2l
    simp only [affVal, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [abs_le] at hc
    obtain ⟨a, b⟩ := h1
    constructor <;> linarith
  refine ⟨affineStage_length _ _ _ _, funext fun k => funext fun g => ?_⟩
  by_cases hk : k = i ∧ g = f
  · obtain ⟨rfl, rfl⟩ := hk
    simp only [vals, updF, Function.update_self]
    show num _ _ = c
    rw [setF, affineStage_affVal _ _ _ (marked_ne_nil hcs) hR]
    simp [affVal]
  · have hne : L.pos k g ≠ L.pos i f := fun e => hk (L.inj _ _ _ _ e)
    have : updF i f c (vals L cs) k g = vals L cs k g := by
      unfold updF
      by_cases hki : k = i
      · subst hki
        simp only [Function.update_self]
        rw [Function.update_of_ne (fun e => hk ⟨rfl, e⟩)]
      · rw [Function.update_of_ne hki]
    rw [this]
    exact val_of_track L (affineStage_track _ _ _ cs hne)

theorem presB_updF {M : ℕ} (hM : 1 ≤ M) (i : Fin N) (f : Fld d m) (c : ℤ) (hc : |c| ≤ 1) :
    PresB M (updF i f c) := by
  intro v hv k g
  unfold updF
  by_cases hki : k = i
  · subst hki
    simp only [Function.update_self]
    by_cases hg : g = f
    · subst hg; simp only [Function.update_self]
      have : (1 : ℤ) ≤ M := by exact_mod_cast hM
      linarith
    · rw [Function.update_of_ne hg]; exact hv k g
  · rw [Function.update_of_ne hki]; exact hv k g

theorem acts_setSlot (i : Fin N) : Acts L (setSlot L i e0) (fun v => Function.update v i e0) := by
  intro cs hcs h2l
  obtain ⟨hl, hv, ht⟩ := setSlot_spec L i e0 hcs (fun f => e0_inRange h2l f)
  refine ⟨hl, funext fun k => funext fun g => ?_⟩
  by_cases hki : k = i
  · subst hki; simp only [Function.update_self]; exact hv g
  · change _ = Function.update (vals L cs) i e0 k g
    rw [Function.update_of_ne hki]
    exact val_of_track L (ht _ fun f e => hki (L.inj _ _ _ _ e).1)

theorem abs_e0_le (f : Fld d m) : |e0 f| ≤ 1 := by
  rcases f with _ | _ | _ <;> simp [e0]

theorem presB_setSlot {M : ℕ} (hM : 1 ≤ M) (i : Fin N) :
    PresB M (fun v : Fin N → Fld d m → ℤ => Function.update v i e0) := by
  intro v hv k g
  by_cases hki : k = i
  · subst hki; simp only [Function.update_self]
    have : (1 : ℤ) ≤ M := by exact_mod_cast hM
    exact (abs_e0_le g).trans this
  · change |Function.update v i e0 k g| ≤ _
    rw [Function.update_of_ne hki]; exact hv k g

theorem presB_id {M : ℕ} : PresB (N := N) (d := d) (m := m) M id := fun _ hv => hv

theorem presB_ite {M : ℕ} {b : (Fin N → Fld d m → ℤ) → Bool} {F G} (hF : PresB M F)
    (hG : PresB M G) : PresB M (fun v => if b v then F v else G v) := by
  intro v hv i f
  by_cases h : b v
  · simp only [h, ↓reduceIte]; exact hF v hv i f
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact hG v hv i f

/-- Fixing the widths `t ∈ ts` of slot `i` for a shape of dimension `dc`. -/
def fixS (dc : ℕ) (ts : List (Fin d)) (x : Fld d m → ℤ) : Fld d m → ℤ
  | .inr (.inl t) => if t ∈ ts then (if t.val < dc then max 1 (x (.inr (.inl t))) else 1)
      else x (.inr (.inl t))
  | f => x f

def fixOne (i : Fin N) (dc : ℕ) (t : Fin d) : Stage w :=
  if t.val < dc then
    branchStage (negStage (Pi.single (L.pos i (.inr (.inl t))) 1) (-1) L.scr L.scr_ne)
      (setF L i (.inr (.inl t)) 1) (constBitStage true)
  else setF L i (.inr (.inl t)) 1

theorem fixS_cons_apply (dc : ℕ) (t : Fin d) (ts : List (Fin d)) (x : Fld d m → ℤ)
    (ht : t ∉ ts) : fixS dc (t :: ts) x = fixS dc ts (fixS dc [t] x) := by
  funext f
  cases f with
  | inl u => rfl
  | inr g =>
    cases g with
    | inl t' =>
      simp only [fixS, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      by_cases h : t' = t
      · subst h; simp [ht]
      · simp [h]
    | inr r => rfl

theorem fixS_single (dc : ℕ) (t : Fin d) (x : Fld d m → ℤ) :
    fixS dc [t] x = Function.update x (.inr (.inl t))
      (if t.val < dc then max 1 (x (.inr (.inl t))) else 1) := by
  funext f
  cases f with
  | inl u => rfl
  | inr g =>
    cases g with
    | inl t' =>
      by_cases h : t' = t
      · subst h; simp [fixS]
      · rw [Function.update_of_ne (by simpa using h)]
        simp [fixS, h]
    | inr r => rfl

theorem actsB_fixOne (M : ℕ) (i : Fin N) (dc : ℕ) (t : Fin d) :
    ActsB L Ns M (fixOne L i dc t) (fun v => Function.update v i (fixS dc [t] (v i))) := by
  unfold fixOne
  split_ifs with hdc
  · refine actsB_ext L Ns (actsB_branch L Ns (testOk_slot L Ns i _ 1 (-1) (by simp)
      (by simp) M) ((acts_setF L i _ 1 (by simp)).actsB L Ns)
      ((acts_const L true).actsB L Ns)) fun v => ?_
    rw [fixS_single]
    simp only [hdc, ↓reduceIte, one_mul]
    by_cases hx : -1 + v i (.inr (.inl t)) < 0
    · simp only [hx, decide_true, ↓reduceIte, updF]
      congr 2
      rw [max_eq_left (by omega)]
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, id]
      rw [max_eq_right (by omega), Function.update_eq_self, Function.update_eq_self]
  · refine actsB_ext L Ns ((acts_setF L i _ 1 (by simp)).actsB L Ns) fun v => ?_
    rw [fixS_single]
    simp [hdc, updF]

theorem presB_fixS {M : ℕ} (hM : 1 ≤ M) (i : Fin N) (dc : ℕ) (ts : List (Fin d)) :
    PresB M (fun v : Fin N → Fld d m → ℤ => Function.update v i (fixS dc ts (v i))) := by
  intro v hv k g
  have hM' : (1 : ℤ) ≤ M := by exact_mod_cast hM
  by_cases hki : k = i
  · subst hki
    simp only [Function.update_self]
    cases g with
    | inl u => exact hv k _
    | inr g =>
      cases g with
      | inl t =>
        simp only [fixS]
        split_ifs
        · have := hv k (.inr (.inl t))
          rw [abs_le] at this ⊢
          constructor
          · have := le_max_left (1 : ℤ) (v k (.inr (.inl t))); linarith
          · exact max_le (by linarith) this.2
        · simpa using hM'
        · exact hv k _
      | inr r => exact hv k _
  · show |Function.update v i (fixS dc ts (v i)) k g| ≤ _
    rw [Function.update_of_ne hki]; exact hv k g

def fixW (i : Fin N) (dc : ℕ) (ts : List (Fin d)) : Stage w :=
  seqList (ts.map (fixOne L i dc))

theorem actsB_fixW {M : ℕ} (hM : 1 ≤ M) (i : Fin N) (dc : ℕ) (ts : List (Fin d))
    (hts : ts.Nodup) :
    ActsB L Ns M (fixW L i dc ts) (fun v => Function.update v i (fixS dc ts (v i))) := by
  induction ts with
  | nil =>
    refine actsB_ext L Ns ((acts_const L true).actsB L Ns) fun v => ?_
    have : fixS dc [] (v i) = v i := by
      funext f; cases f with
      | inl u => rfl
      | inr g => cases g with
        | inl t => simp [fixS]
        | inr r => rfl
    simp [this]
  | cons t ts ih =>
    rw [List.nodup_cons] at hts
    refine actsB_ext L Ns (actsB_seqList_cons L Ns (actsB_fixOne L Ns M i dc t)
      (presB_fixS hM i dc [t]) (ih hts.2)) fun v => ?_
    simp only [Function.comp_apply, Function.update_self, Function.update_idem]
    rw [fixS_cons_apply dc t ts _ hts.1]

theorem presB_ext {M : ℕ} {F G : (Fin N → Fld d m → ℤ) → (Fin N → Fld d m → ℤ)}
    (h : PresB M F) (e : ∀ v, F v = G v) : PresB M G := fun v hv i f => by
  rw [← e]; exact h v hv i f

def codeOne (i : Fin N) (c : ℕ) : Stage w :=
  branchStage (eqZeroStage (Pi.single (L.pos i (.inl ())) 1) (-((c + 1 : ℕ) : ℤ)) L.scr L.scr_ne)
    (fixW L i (dimOf (c + 1)) (List.finRange d)) (constBitStage true)

def codeF (i : Fin N) (l : List ℕ) (v : Fin N → Fld d m → ℤ) : Fin N → Fld d m → ℤ :=
  if ∃ c ∈ l, v i (.inl ()) = ((c + 1 : ℕ) : ℤ) then
    Function.update v i (fixS (dimOf (v i (.inl ())).toNat) (List.finRange d) (v i))
  else v

theorem fixS_tag (dc : ℕ) (ts : List (Fin d)) (x : Fld d m → ℤ) :
    fixS dc ts x (.inl ()) = x (.inl ()) := rfl

theorem presB_codeF {M : ℕ} (hM : 1 ≤ M) (i : Fin N) (l : List ℕ) :
    PresB M (codeF (d := d) (m := m) dimOf i l) := by
  intro v hv
  unfold codeF
  split_ifs
  · exact presB_fixS hM i _ _ v hv
  · exact hv

theorem actsB_codes {M : ℕ} (hM : 1 ≤ M) (i : Fin N) (l : List ℕ) (hl : l.Nodup)
    (hlN : ∀ c ∈ l, c < Ns) :
    ActsB L Ns M (seqList (l.map (codeOne L dimOf i))) (codeF dimOf i l) := by
  induction l with
  | nil =>
    refine actsB_ext L Ns ((acts_const L true).actsB L Ns) fun v => ?_
    simp [codeF]
  | cons c l ih =>
    rw [List.nodup_cons] at hl
    have hc : c < Ns := hlN c (by simp)
    have h1 : ActsB L Ns M (codeOne L dimOf i c) (codeF dimOf i [c]) := by
      refine actsB_ext L Ns (actsB_branch L Ns (testOk_slotEq L Ns i _ _ (by
        rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; omega) M)
        (actsB_fixW L Ns hM i _ _ (List.nodup_finRange d))
        ((acts_const L true).actsB L Ns)) fun v => ?_
      unfold codeF
      by_cases h : v i (.inl ()) = ((c + 1 : ℕ) : ℤ)
      · have h' : -((c + 1 : ℕ) : ℤ) + v i (.inl ()) = 0 := by omega
        simp only [h', decide_true, ↓reduceIte, List.mem_singleton, exists_eq_left, h]
        simp
      · have h' : ¬ (-((c + 1 : ℕ) : ℤ) + v i (.inl ()) = 0) := by omega
        simp only [h', decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
          exists_eq_left, h, id]
    refine actsB_ext L Ns (actsB_seqList_cons L Ns h1 (presB_codeF dimOf hM i [c])
      (ih hl.2 fun c' hc' => hlN c' (by simp [hc']))) fun v => ?_
    simp only [Function.comp_apply]
    unfold codeF
    by_cases h : v i (.inl ()) = ((c + 1 : ℕ) : ℤ)
    · have hno : ¬ ∃ c' ∈ l, (Function.update v i (fixS (dimOf (v i (.inl ())).toNat)
          (List.finRange d) (v i))) i (.inl ()) = ((c' + 1 : ℕ) : ℤ) := by
        rintro ⟨c', hc', e⟩
        simp only [Function.update_self, fixS_tag, h] at e
        have : c' = c := by omega
        exact hl.1 (this ▸ hc')
      simp only [List.mem_singleton, exists_eq_left, h, ↓reduceIte, List.mem_cons,
        exists_eq_or_imp, true_or]
      rw [if_neg (by simpa [h] using hno)]
    · have h' : ¬ v i (.inl ()) = (c : ℤ) + 1 := by push_cast at h; exact h
      simp [h']

/-- The normal form of one slot. -/
def nslot (x : Fld d m → ℤ) : Fld d m → ℤ :=
  if x (.inl ()) < 1 ∨ (Ns : ℤ) < x (.inl ()) then e0
  else fixS (dimOf (x (.inl ())).toNat) (List.finRange d) x

def lowS (i : Fin N) : Stage w :=
  branchStage (negStage (Pi.single (L.pos i (.inl ())) 1) (-1) L.scr L.scr_ne)
    (setSlot L i e0) (constBitStage true)

def highS (i : Fin N) : Stage w :=
  branchStage (negStage (Pi.single (L.pos i (.inl ())) (-1)) Ns L.scr L.scr_ne)
    (setSlot L i e0) (constBitStage true)

def normSlot (i : Fin N) : Stage w :=
  seqList [lowS L i, highS L Ns i, seqList ((List.range Ns).map (codeOne L dimOf i))]

theorem actsB_normSlot {M : ℕ} (hM : 1 ≤ M) (i : Fin N) :
    ActsB L Ns M (normSlot L Ns dimOf i) (fun v => Function.update v i (nslot Ns dimOf (v i))) := by
  have hlow : ActsB L Ns M (lowS L i)
      (fun v => if decide (-1 + 1 * v i (.inl ()) < 0) then Function.update v i e0 else id v) :=
    actsB_branch L Ns (testOk_slot L Ns i _ 1 (-1) (by simp) (by simp) M)
      ((acts_setSlot L i).actsB L Ns) ((acts_const L true).actsB L Ns)
  have hhigh : ActsB L Ns M (highS L Ns i)
      (fun v => if decide ((Ns : ℤ) + -1 * v i (.inl ()) < 0) then Function.update v i e0
        else id v) :=
    actsB_branch L Ns (testOk_slot L Ns i _ (-1) Ns (by simp) (by simp) M)
      ((acts_setSlot L i).actsB L Ns) ((acts_const L true).actsB L Ns)
  have hp : ∀ {b : (Fin N → Fld d m → ℤ) → Bool}, PresB M
      (fun v => if b v then Function.update v i e0 else id v) :=
    presB_ite (presB_setSlot hM i) presB_id
  have hcodes := actsB_codes L Ns dimOf hM i (List.range Ns) List.nodup_range
    (fun c hc => List.mem_range.1 hc)
  have hall := actsB_seqList_cons L Ns hlow hp (actsB_seqList_cons L Ns hhigh hp
    (actsB_seqList_cons L Ns hcodes (presB_codeF dimOf hM i _)
      (show ActsB L Ns M (seqList []) id from (acts_const L true).actsB L Ns)))
  refine actsB_ext L Ns hall fun v => ?_
  simp only [Function.comp_apply, id, one_mul, neg_one_mul]
  unfold nslot
  have hz : ¬ ∃ c ∈ List.range Ns, e0 (d := d) (m := m) (.inl ()) = ((c + 1 : ℕ) : ℤ) := by
    rintro ⟨c, -, hc⟩; simp [e0] at hc; omega
  by_cases h1 : v i (.inl ()) < 1
  · have e : -1 + v i (.inl ()) < 0 := by omega
    have hNs : ¬ ((Ns : ℤ) + -0 < 0) := by omega
    simp only [e, decide_true, ↓reduceIte, h1, true_or, Function.update_self, e0, hNs,
      decide_false, Bool.false_eq_true, id]
    unfold codeF
    rw [if_neg]
    rintro ⟨c, -, hc⟩
    simp [e0] at hc
    omega
  · by_cases h2 : (Ns : ℤ) < v i (.inl ())
    · have e : ¬ (-1 + v i (.inl ()) < 0) := by omega
      have e' : (Ns : ℤ) + -v i (.inl ()) < 0 := by omega
      simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte, e', decide_true,
        h2, or_true, id]
      simp only [codeF, Function.update_self, hz, ↓reduceIte]
    · have e : ¬ (-1 + v i (.inl ()) < 0) := by omega
      have e' : ¬ ((Ns : ℤ) + -v i (.inl ()) < 0) := by omega
      simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte, e', h1, h2, or_self, id]
      have hex : ∃ c ∈ List.range Ns, v i (.inl ()) = ((c + 1 : ℕ) : ℤ) :=
        ⟨(v i (.inl ())).toNat - 1, List.mem_range.2 (by omega), by omega⟩
      simp only [codeF, hex, ↓reduceIte]

theorem presB_normSlot {M : ℕ} (hM : 1 ≤ M) (i : Fin N) :
    PresB M (fun v : Fin N → Fld d m → ℤ => Function.update v i (nslot Ns dimOf (v i))) := by
  intro v hv k g
  by_cases hki : k = i
  · subst hki
    simp only [Function.update_self, nslot]
    split_ifs
    · have : (1 : ℤ) ≤ M := by exact_mod_cast hM
      exact (abs_e0_le g).trans this
    · have := presB_fixS hM k (dimOf (v k (.inl ())).toNat) (List.finRange d) v hv k g
      simpa using this
  · show |Function.update v i (nslot Ns dimOf (v i)) k g| ≤ _
    rw [Function.update_of_ne hki]; exact hv k g

def normalize : Stage w := seqList ((List.finRange N).map (normSlot L Ns dimOf))

theorem actsB_normList {M : ℕ} (hM : 1 ≤ M) (l : List (Fin N)) (hl : l.Nodup) :
    ActsB L Ns M (seqList (l.map (normSlot L Ns dimOf)))
      (fun v k => if k ∈ l then nslot Ns dimOf (v k) else v k) := by
  induction l with
  | nil =>
    refine actsB_ext L Ns ((acts_const L true).actsB L Ns) fun v => ?_
    simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    refine actsB_ext L Ns (actsB_seqList_cons L Ns (actsB_normSlot L Ns dimOf hM i)
      (presB_normSlot Ns dimOf hM i) (ih hl.2)) fun v => ?_
    funext k
    simp only [Function.comp_apply, List.mem_cons]
    by_cases hki : k = i
    · subst hki
      simp [hl.1]
    · rw [Function.update_of_ne hki]
      simp [hki]

theorem actsB_normalize {M : ℕ} (hM : 1 ≤ M) :
    ActsB L Ns M (normalize L Ns dimOf) (fun v k => nslot Ns dimOf (v k)) :=
  actsB_ext L Ns (actsB_normList L Ns dimOf hM _ (List.nodup_finRange N)) fun v => by
    funext k; simp

end Norm


end Slots

/-! ### Linear time -/

section Lin
variable {w' : ℕ} [NeZero w']

theorem lin_seqList (Ss : List (Stage w')) (h : ∀ S ∈ Ss, ∃ C, LinTime S C) :
    ∃ C, LinTime (seqList Ss) C := by
  have : ∃ C, ∀ S ∈ Ss, LinTime S C := by
    induction Ss with
    | nil => exact ⟨0, fun _ h => by simp at h⟩
    | cons a as ih =>
      obtain ⟨C₁, hC₁⟩ := h a (by simp)
      obtain ⟨C₂, hC₂⟩ := ih fun b hb => h b (by simp [hb])
      refine ⟨max C₁ C₂, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact hC₁.mono (le_max_left _ _)
      · exact (hC₂ b hb').mono (le_max_right _ _)
  obtain ⟨C, hC⟩ := this
  exact ⟨_, linTime_seqList Ss C hC⟩

theorem lin_branch {T Y Z : Stage w'} (hT : ∃ C, LinTime T C) (hY : ∃ C, LinTime Y C)
    (hZ : ∃ C, LinTime Z C) : ∃ C, LinTime (branchStage T Y Z) C := by
  obtain ⟨a, ha⟩ := hT; obtain ⟨b, hb⟩ := hY; obtain ⟨c, hc⟩ := hZ
  exact ⟨_, ha.branch hb hc⟩

theorem lin_seq {A B : Stage w'} (hA : ∃ C, LinTime A C) (hB : ∃ C, LinTime B C) :
    ∃ C, LinTime (A.seq B) C := by
  obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB
  exact ⟨_, ha.seq hb⟩

theorem lin_const (v : Bool) : ∃ C, LinTime (constBitStage (w := w') v) C :=
  ⟨_, linTime_constBit v⟩

theorem lin_affine (coef : Fin w' → ℤ) (c : ℤ) (t : Fin w') (ht : t ≠ 0) :
    ∃ C, LinTime (affineStage coef c t ht) C := ⟨_, linTime_affine coef c t ht⟩

theorem lin_neg (coef : Fin w' → ℤ) (c : ℤ) (t : Fin w') (ht : t ≠ 0) :
    ∃ C, LinTime (negStage coef c t ht) C := ⟨_, linTime_neg coef c t ht⟩

theorem lin_eqZero (coef : Fin w' → ℤ) (c : ℤ) (t : Fin w') (ht : t ≠ 0) :
    ∃ C, LinTime (eqZeroStage coef c t ht) C := ⟨_, linTime_eqZero coef c t ht⟩

end Lin

section LinSlots
variable {w N d m : ℕ} [NeZero w] (L : Lay w N d m) (Ns : ℕ) (dimOf : ℕ → ℕ)

theorem lin_setSlot (i : Fin N) (v : Fld d m → ℤ) : ∃ C, LinTime (setSlot L i v) C :=
  lin_seqList _ fun S hS => by
    obtain ⟨f, _, rfl⟩ := List.mem_map.1 hS
    exact lin_affine _ _ _ _

theorem lin_copySlot (src dst : Fin N) : ∃ C, LinTime (copySlot L src dst) C :=
  lin_seqList _ fun S hS => by
    obtain ⟨f, _, rfl⟩ := List.mem_map.1 hS
    exact lin_affine _ _ _ _

theorem lin_copyAt (j : ℕ) : ∃ C, LinTime (copyAt L j) C := by
  unfold copyAt; split_ifs
  · exact lin_copySlot L _ _
  · exact lin_const true

theorem lin_lastEmpty : ∃ C, LinTime (lastEmpty L) C := by
  unfold lastEmpty; split_ifs
  · exact lin_setSlot L _ _
  · exact lin_const true

theorem lin_shiftLeft (i : ℕ) : ∃ C, LinTime (shiftLeft L i) C :=
  lin_seq (lin_seqList _ fun S hS => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hS
    exact lin_copyAt L j) (lin_lastEmpty L)

theorem lin_stepAt (i : ℕ) : ∃ C, LinTime (stepAt L i) C := by
  unfold stepAt; split_ifs
  · exact lin_branch ⟨_, linTime_zero _⟩ (lin_shiftLeft L i) (lin_const true)
  · exact lin_const true

theorem lin_down (i : ℕ) : ∃ C, LinTime (down L i) C := by
  induction i with
  | zero => exact lin_const true
  | succ i ih => exact lin_seq (lin_stepAt L i) ih

theorem lin_compact : ∃ C, LinTime (compact L) C := lin_down L N

theorem lin_setF (i : Fin N) (f : Fld d m) (c : ℤ) : ∃ C, LinTime (setF L i f c) C :=
  lin_affine _ _ _ _

theorem lin_fixOne (i : Fin N) (dc : ℕ) (t : Fin d) : ∃ C, LinTime (fixOne L i dc t) C := by
  unfold fixOne; split_ifs
  · exact lin_branch (lin_neg _ _ _ _) (lin_setF L _ _ _) (lin_const true)
  · exact lin_setF L _ _ _

theorem lin_fixW (i : Fin N) (dc : ℕ) (ts : List (Fin d)) : ∃ C, LinTime (fixW L i dc ts) C :=
  lin_seqList _ fun S hS => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hS
    exact lin_fixOne L i dc t

theorem lin_normSlot (i : Fin N) : ∃ C, LinTime (normSlot L Ns dimOf i) C := by
  refine lin_seqList _ fun S hS => ?_
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl
  · exact lin_branch (lin_neg _ _ _ _) (lin_setSlot L _ _) (lin_const true)
  · exact lin_branch (lin_neg _ _ _ _) (lin_setSlot L _ _) (lin_const true)
  · refine lin_seqList _ fun S hS => ?_
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hS
    exact lin_branch (lin_eqZero _ _ _ _) (lin_fixW L _ _ _) (lin_const true)

theorem lin_normalize : ∃ C, LinTime (normalize L Ns dimOf) C :=
  lin_seqList _ fun S hS => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hS
    exact lin_normSlot L Ns dimOf i

end LinSlots

/-! ### The room counter -/

/-- A summand of the room: `|z j|` or `c * max 0 (z j)`. -/
inductive Term (w : ℕ) where
  | abs (j : Fin w)
  | nat (c : ℕ) (j : Fin w)

namespace Term
variable {w : ℕ}

def tr : Term w → Fin w
  | abs j => j
  | nat _ j => j

def val [NeZero w] (cs : List (Cell w)) : Term w → ℤ
  | abs j => |num j cs|
  | nat c j => c * (num j cs).toNat

theorem val_nonneg [NeZero w] (cs : List (Cell w)) (t : Term w) : 0 ≤ t.val cs := by
  cases t <;> simp [val] <;> positivity

end Term

section Room
variable {w : ℕ} [NeZero w] (A s : Fin w) (hA : A ≠ 0) (hs : s ≠ 0)

def addStage (c : ℤ) (j : Fin w) : Stage w :=
  affineStage (Pi.single A 1 + Pi.single j c) 0 A hA

def termStage : Term w → Stage w
  | .abs j => branchStage (negStage (Pi.single j 1) 0 s hs) (addStage A hA (-1) j)
      (addStage A hA 1 j)
  | .nat c j => branchStage (negStage (Pi.single j 1) 0 s hs) (constBitStage true)
      (addStage A hA c j)

theorem addStage_spec (c : ℤ) {j : Fin w} (hjA : j ≠ A) {cs : List (Cell w)} (hcs : Marked cs)
    (hR : InRange cs.length (num A cs + c * num j cs)) :
    ((addStage A hA c j).out cs).length = cs.length ∧
      num A ((addStage A hA c j).out cs) = num A cs + c * num j cs ∧
      ∀ i, i ≠ A → track i ((addStage A hA c j).out cs) = track i cs := by
  have he : affVal (Pi.single A 1 + Pi.single j c) 0 cs = num A cs + c * num j cs := by
    simp only [affVal, Pi.add_apply, add_mul, Finset.sum_add_distrib, zero_add]
    simp [Pi.single_apply]
  refine ⟨affineStage_length _ _ _ _, ?_, fun i hi => affineStage_track _ _ _ _ hi⟩
  rw [addStage, affineStage_affVal _ _ _ (marked_ne_nil hcs) (he ▸ hR), he]

theorem negTest_spec {j : Fin w} {cs : List (Cell w)} (hcs : Marked cs) :
    let T := negStage (Pi.single j 1) 0 s hs
    (T.out cs).length = cs.length ∧ (∀ i, i ≠ s → track i (T.out cs) = track i cs) ∧
      T.bit cs = decide (num j cs < 0) := by
  have he : affVal (Pi.single j (1 : ℤ)) 0 cs = num j cs := by simp [affVal, Pi.single_apply]
  refine ⟨by simp [negStage, Stage.seq, signStage_out, affineStage_length], fun i hi => ?_, ?_⟩
  · simp only [negStage, Stage.seq, signStage_out]
    exact affineStage_track _ _ _ cs hi
  · rw [negStage_bit _ _ hs (marked_ne_nil hcs) (he ▸ num_inRange (marked_ne_nil hcs) j), he]

theorem num_eq_of_track {i : Fin w} {cs cs' : List (Cell w)} (h : track i cs' = track i cs) :
    num i cs' = num i cs := by simp only [num, h]

theorem termStage_spec (t : Term w) (hA' : t.tr ≠ A) (hs' : t.tr ≠ s) (hAs : A ≠ s)
    {cs : List (Cell w)} (hcs : Marked cs)
    (hR : InRange cs.length (num A cs + t.val cs)) :
    ((termStage A s hA hs t).out cs).length = cs.length ∧
      num A ((termStage A s hA hs t).out cs) = num A cs + t.val cs ∧
      ∀ i, i ≠ A → i ≠ s → track i ((termStage A s hA hs t).out cs) = track i cs := by
  obtain ⟨hl, htr, hb⟩ := negTest_spec s hs (j := t.tr) hcs
  have hm := (negStage (Pi.single t.tr (1 : ℤ)) 0 s hs).marked cs hcs
  set c₁ := (negStage (Pi.single t.tr (1 : ℤ)) 0 s hs).out cs
  have hA₁ : num A c₁ = num A cs := num_eq_of_track (htr A hAs)
  have hj₁ : num t.tr c₁ = num t.tr cs := num_eq_of_track (htr _ hs')
  cases t with
  | abs j =>
    simp only [Term.tr] at hA' hs' hj₁ hb
    simp only [termStage, branchStage]
    rw [show (negStage (Pi.single j 1) 0 s hs).bit cs = _ from hb]
    by_cases hneg : num j cs < 0
    · have hv : Term.val cs (.abs j) = -1 * num j cs := by
        simp [Term.val, abs_of_neg hneg]
      simp only [hneg, decide_true, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := addStage_spec A hA (-1) hA' hm
        (by rw [hA₁, hj₁, hl, ← hv]; exact hR)
      refine ⟨h1.trans hl, ?_, fun i hi his => ?_⟩
      · show num A ((addStage A hA (-1) j).out c₁) = _
        rw [h2, hA₁, hj₁, hv]
      · show track i ((addStage A hA (-1) j).out c₁) = _
        rw [h3 i hi, htr i his]
    · have hv : Term.val cs (.abs j) = 1 * num j cs := by
        simp [Term.val, abs_of_nonneg (not_lt.1 hneg)]
      simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := addStage_spec A hA 1 hA' hm
        (by rw [hA₁, hj₁, hl, ← hv]; exact hR)
      refine ⟨h1.trans hl, ?_, fun i hi his => ?_⟩
      · show num A ((addStage A hA 1 j).out c₁) = _
        rw [h2, hA₁, hj₁, hv]
      · show track i ((addStage A hA 1 j).out c₁) = _
        rw [h3 i hi, htr i his]
  | nat c j =>
    simp only [Term.tr] at hA' hs' hj₁ hb
    simp only [termStage, branchStage]
    rw [show (negStage (Pi.single j 1) 0 s hs).bit cs = _ from hb]
    by_cases hneg : num j cs < 0
    · have hv : Term.val cs (.nat c j) = 0 := by
        simp [Term.val, Int.toNat_eq_zero.2 hneg.le]
      simp only [hneg, decide_true, ↓reduceIte]
      exact ⟨hl, by rw [hv, add_zero]; exact hA₁, fun i _ his => htr i his⟩
    · have hv : Term.val cs (.nat c j) = c * num j cs := by
        simp [Term.val, Int.toNat_of_nonneg (not_lt.1 hneg)]
      simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := addStage_spec A hA c hA' hm
        (by rw [hA₁, hj₁, hl, ← hv]; exact hR)
      refine ⟨h1.trans hl, ?_, fun i hi his => ?_⟩
      · show num A ((addStage A hA c j).out c₁) = _
        rw [h2, hA₁, hj₁, hv]
      · show track i ((addStage A hA c j).out c₁) = _
        rw [h3 i hi, htr i his]

theorem val_congr {cs cs' : List (Cell w)} (t : Term w)
    (h : track t.tr cs' = track t.tr cs) : t.val cs' = t.val cs := by
  cases t <;> simp only [Term.tr] at h <;> simp only [Term.val, num, h]

theorem terms_spec (hAs : A ≠ s) (ts : List (Term w)) (htr : ∀ t ∈ ts, t.tr ≠ A ∧ t.tr ≠ s)
    {cs : List (Cell w)} (hcs : Marked cs) (h0 : 0 ≤ num A cs)
    (hb : num A cs + (ts.map (Term.val cs)).sum < 2 ^ (cs.length - 1)) :
    let out := (seqList (ts.map (termStage A s hA hs))).out cs
    out.length = cs.length ∧ num A out = num A cs + (ts.map (Term.val cs)).sum ∧
      ∀ i, i ≠ A → i ≠ s → track i out = track i cs := by
  induction ts generalizing cs with
  | nil => exact ⟨rfl, by simp; rfl, fun _ _ _ => rfl⟩
  | cons t ts ih =>
    intro out
    have hsum : 0 ≤ (ts.map (Term.val cs)).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨t', _, rfl⟩ := List.mem_map.1 hx; exact Term.val_nonneg cs t'
    have ht0 := Term.val_nonneg cs t
    simp only [List.map_cons, List.sum_cons] at hb
    obtain ⟨h1, h2, h3⟩ := termStage_spec A s hA hs t (htr t (by simp)).1 (htr t (by simp)).2
      hAs hcs (by
        have : (0 : ℤ) < 2 ^ (cs.length - 1) := by positivity
        constructor <;> linarith)
    have hm := (termStage A s hA hs t).marked cs hcs
    have hv : ∀ t' ∈ ts, t'.val ((termStage A s hA hs t).out cs) = t'.val cs := fun t' ht' =>
      val_congr t' (h3 _ (htr t' (by simp [ht'])).1 (htr t' (by simp [ht'])).2)
    have hmap : ts.map (Term.val ((termStage A s hA hs t).out cs)) = ts.map (Term.val cs) :=
      List.map_congr_left hv
    obtain ⟨g1, g2, g3⟩ := ih (fun t' ht' => htr t' (by simp [ht'])) hm
      (by rw [h2]; linarith) (by rw [h2, h1, hmap]; linarith)
    refine ⟨g1.trans h1, ?_, fun i hi his => (g3 i hi his).trans (h3 i hi his)⟩
    show num A ((seqList (ts.map (termStage A s hA hs))).out ((termStage A s hA hs t).out cs)) = _
    rw [g2, h2, hmap]; simp only [List.map_cons, List.sum_cons]; ring

/-- `A := 2 * Σ + 1`. -/
def roomStage (ts : List (Term w)) : Stage w :=
  seqList [affineStage 0 0 A hA, seqList (ts.map (termStage A s hA hs)),
    affineStage (Pi.single A 2) 1 A hA]

theorem roomStage_spec (hAs : A ≠ s) (ts : List (Term w)) (htr : ∀ t ∈ ts, t.tr ≠ A ∧ t.tr ≠ s)
    {cs : List (Cell w)} (hcs : Marked cs)
    (hb : 2 * (ts.map (Term.val cs)).sum + 1 < 2 ^ (cs.length - 1)) :
    let out := (roomStage A s hA hs ts).out cs
    out.length = cs.length ∧ num A out = 2 * (ts.map (Term.val cs)).sum + 1 ∧
      ∀ i, i ≠ A → i ≠ s → track i out = track i cs := by
  intro out
  have hsum : 0 ≤ (ts.map (Term.val cs)).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨t', _, rfl⟩ := List.mem_map.1 hx; exact Term.val_nonneg cs t'
  have hpos : (0 : ℤ) < 2 ^ (cs.length - 1) := by positivity
  set c₁ := (affineStage 0 0 A hA).out cs
  have hm₁ : Marked c₁ := (affineStage 0 0 A hA).marked cs hcs
  have hl₁ : c₁.length = cs.length := affineStage_length _ _ _ _
  have hA₁ : num A c₁ = 0 := by
    rw [affineStage_affVal _ _ _ (marked_ne_nil hcs) (by simp [affVal]; constructor <;> linarith)]
    simp [affVal]
  have ht₁ : ∀ i, i ≠ A → track i c₁ = track i cs := fun i hi => affineStage_track _ _ _ _ hi
  have hmap₁ : ts.map (Term.val c₁) = ts.map (Term.val cs) :=
    List.map_congr_left fun t ht => val_congr t (ht₁ _ (htr t ht).1)
  obtain ⟨h1, h2, h3⟩ := terms_spec A s hA hs hAs ts htr hm₁ (by rw [hA₁]) (by
    rw [hA₁, hmap₁, hl₁]; linarith)
  set c₂ := (seqList (ts.map (termStage A s hA hs))).out c₁
  have hm₂ : Marked c₂ := (seqList _).marked c₁ hm₁
  have hA₂ : num A c₂ = (ts.map (Term.val cs)).sum := by rw [h2, hA₁, hmap₁, zero_add]
  have he : affVal (Pi.single A 2) 1 c₂ = 2 * (ts.map (Term.val cs)).sum + 1 := by
    simp [affVal, Pi.single_apply, hA₂]; ring
  refine ⟨?_, ?_, fun i hi his => ?_⟩
  · change ((affineStage (Pi.single A 2) 1 A hA).out ((seqList []).out c₂)).length = _
    rw [affineStage_length]; exact h1.trans hl₁
  · change num A ((seqList []).out ((affineStage (Pi.single A 2) 1 A hA).out c₂)) = _
    rw [seqList_nil_out, affineStage_affVal _ _ _ (marked_ne_nil hm₂)
      (by rw [he, h1, hl₁]; constructor <;> linarith), he]
  · change track i ((seqList []).out ((affineStage (Pi.single A 2) 1 A hA).out c₂)) = _
    rw [seqList_nil_out, affineStage_track _ _ _ _ hi, h3 i hi his, ht₁ i hi]

theorem lin_roomStage (ts : List (Term w)) : ∃ C, LinTime (roomStage A s hA hs ts) C := by
  refine lin_seqList _ fun S hS => ?_
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl
  · exact lin_affine _ _ _ _
  · refine lin_seqList _ fun S hS => ?_
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hS
    cases t
    · exact lin_branch (lin_neg _ _ _ _) (lin_affine _ _ _ _) (lin_affine _ _ _ _)
    · exact lin_branch (lin_neg _ _ _ _) (lin_const true) (lin_affine _ _ _ _)
  · exact lin_affine _ _ _ _

end Room

end LinearFiber.EffectiveInput.Slots

/-! ## Part 4. Assembly

The suffix stage on the work tape: the first extension and the tree pass (Part 2), a second
extension `XH` so that the tests and the room counter fit, normalization and compaction of the
slots (Part 3), the room counter `2 * room + 1` on the accumulator track, truncation to
`room.size + 1` cells and clearing (Part 1). `suffix_out` proves the output is
`Generation.output G b`; `suffix_time` the linear time bound. Part 5 runs the alignment of
`SerialTracks` (a copy of its private run lemmas at width `tapeWidth G`) and lifts the suffix
onto the work stack (`program_runs`).
-/

namespace LinearFiber.EffectiveInput.Assembly

open Matrix
open LinearFiber.Arithmetic LinearFiber.Branches LinearFiber.Order LinearFiber.Residue
  LinearFiber.Density LinearFiber.Vertices
open EffectiveTables EffectiveTables.Selection EffectiveTables.Packing
open Slots (Lay Fld e0 vals cont NormV cpt nslot fixS Term)
open Prepare (shapeList shapeCode mem_shapeList Track extendManyStage extendManyStage_length extendManyStage_num extendManyStage_time LinTime)
open InputConversion (rhsLayout marked_rhsLayout)

variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ)

/-- The slot tracks of the work tape. -/
def pos (i : Fin (slotCount G)) : Fld (dimension G) m → Fin (tapeWidth G)
  | .inl _ => address G (.boxTag i)
  | .inr (.inl t) => address G (.boxWid i t)
  | .inr (.inr r) => address G (.boxOff i r)

theorem pos_inj (i : Fin (slotCount G)) (f : Fld (dimension G) m) (i' : Fin (slotCount G))
    (f' : Fld (dimension G) m) (h : pos G i f = pos G i' f') : i = i' ∧ f = f' := by
  rcases f with _ | t | r <;> rcases f' with _ | t' | r' <;>
    have h' := address_inj G h <;> simp at h' <;> simp [h']

theorem pos_ne (i : Fin (slotCount G)) (f : Fld (dimension G) m) : pos G i f ≠ 0 := by
  rcases f with _ | t | r <;> exact address_ne G (by simp)

theorem pos_ne_scr (i : Fin (slotCount G)) (f : Fld (dimension G) m) (a : Address G)
    (ha : ∀ i', a ≠ .boxTag i') (hb : ∀ i' t, a ≠ .boxWid i' t) (hc : ∀ i' r, a ≠ .boxOff i' r) :
    pos G i f ≠ address G a := by
  rcases f with _ | t | r <;> intro h <;> have h' := address_inj G h
  · exact ha i h'.symm
  · exact hb i t h'.symm
  · exact hc i r h'.symm

def lay : Lay (tapeWidth G) (slotCount G) (dimension G) m where
  pos := pos G
  inj := pos_inj G
  ne := pos_ne G
  scr := address G .scr1
  scr_ne := address_ne G (by simp)
  scr_pos i f := pos_ne_scr G i f _ (by simp) (by simp) (by simp)

/-- The accumulator of the room counter. -/
abbrev acc : Fin (tapeWidth G) := address G .scr0

/-- The number of shape codes and the dimension of each code. -/
abbrev Ns (m : ℕ) : ℕ := (shapeList m).length

def dimOf (c : ℕ) : ℕ :=
  match (shapeList m)[c - 1]? with
  | some a => (coordinates (augMat G a.1) a.2).length
  | none => 0


/-- The slot values of a tag and a box. -/
def itemV (p : ℤ × AffineBox m) : Fld (dimension G) m → ℤ
  | .inl _ => p.1
  | .inr (.inl t) => if h : t.val < p.2.dim then (p.2.width ⟨t.val, h⟩ : ℤ) else 1
  | .inr (.inr r) => p.2.offset r

theorem mem_shapeList_all {a : Finset (Fin m) × List (Fin m)} (ha : a ∈ shapeList m) :
    ∀ i, i ∈ a.2 := by
  simp only [shapeList, List.mem_flatMap, List.mem_map, List.mem_permutations] at ha
  obtain ⟨_, _, l, hl, rfl⟩ := ha
  exact fun i => hl.symm.subset (List.mem_finRange i)

/-- Normalizing a slot keeps exactly what `decodeSlot` reads. -/
theorem cont_nslot (cs : List (Cell (tapeWidth G))) (i : Fin (slotCount G)) :
    cont (fun i => nslot (Ns m) (dimOf G) (vals (lay G) cs i)) i =
      (Tree.decodeSlot G cs i).map (itemV G) := by
  set x := vals (lay G) cs i with hx
  have htag : x (.inl ()) = num (address G (.boxTag i)) cs := rfl
  unfold cont Tree.decodeSlot
  simp only []
  by_cases hbad : x (.inl ()) < 1 ∨ (Ns m : ℤ) < x (.inl ())
  · have hn : nslot (Ns m) (dimOf G) x = e0 := by simp [nslot, hbad]
    simp only [← hx, hn, e0, ↓reduceIte]
    rcases hbad with h | h
    · rw [← htag, if_pos (by omega)]; rfl
    · rw [← htag, if_neg (by omega)]
      have : (shapeList m)[(x (.inl ())).toNat - 1]? = none :=
        List.getElem?_eq_none (by simp only [Ns] at h; omega)
      rw [this]; rfl
  · rw [not_or, not_lt, not_lt] at hbad
    obtain ⟨a, ha⟩ : ∃ a, (shapeList m)[(x (.inl ())).toNat - 1]? = some a :=
      ⟨_, List.getElem?_eq_getElem (by simp only [Ns] at hbad; omega)⟩
    have hall := mem_shapeList_all (List.mem_of_getElem? ha)
    have hn : nslot (Ns m) (dimOf G) x = fixS (dimOf G (x (.inl ())).toNat) (List.finRange _) x := by
      simp only [nslot]; rw [if_neg (by omega)]
    have h0 : ¬ (nslot (Ns m) (dimOf G) x (.inl ()) = 0) := by
      rw [hn]; simp only [fixS]; omega
    simp only [← hx, h0, ↓reduceIte]
    rw [← htag, if_neg (by omega), ha]
    obtain ⟨S, l⟩ := a
    simp only []
    rw [dif_pos hall]
    simp only [Option.map_some, Option.some.injEq]
    rw [hn]
    funext f
    rcases f with u | t | r
    · rfl
    · simp only [fixS, List.mem_finRange, ↓reduceIte, itemV]
      have hd : dimOf G (x (.inl ())).toNat = (coordinates (augMat G S) l).length := by
        simp [dimOf, ha]
      rw [hd]
      split_ifs <;> simp [hx, vals, Slots.val, lay, pos, Tree.ix] <;> omega
    · rfl


/-- The slot values of an input. -/
def fv (x : Input G) : Fld (dimension G) m → ℤ
  | .inl _ => (((shapeList m).idxOf (x.fixed, x.order) + 1 : ℕ) : ℤ)
  | .inr (.inl t) =>
    if h : t.val < (coordinates (augMat G x.fixed) x.order).length then
      (x.boxData.width ⟨t.val, h⟩ : ℤ) else 1
  | .inr (.inr r) => x.boxData.offset r

/-- The slot values of an assignment. -/
def slotV (a : Assignment G) (i : Fin (slotCount G)) : Fld (dimension G) m → ℤ :=
  match a i with
  | none => e0
  | some x => fv G x

theorem values_pos (a : Assignment G) (i : Fin (slotCount G)) (f : Fld (dimension G) m) :
    values G (fields G a) (pos G i f) = slotV G a i f := by
  simp only [pos, values]
  rcases f with u | t | r <;> simp only [(address_inj G).eq_iff] <;>
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] <;>
    simp only [slotV, fields] <;> cases a i <;> simp [fv, e0] <;> split_ifs <;> rfl

theorem leaf_eq' (b : Fin k → ℤ) (n : Node m) :
    Generation.leaf G b n = Generation.leafWith G b n (maxCoord ℚ (n.mat G) (n.rhs b)) := by
  unfold Generation.leaf; rw [Generation.maxima_eq]

theorem fv_leaf (b : Fin k → ℤ) (n : Node m) :
    fv G (Generation.leaf G b n) = itemV G (Tree.gItem G b n) := by
  rw [leaf_eq']
  funext f
  rcases f with u | t | r <;> rfl

theorem gLeaves_eq (b : Fin k → ℤ) : Tree.gLeaves G b = Generation.retained G b := by
  unfold Tree.gLeaves Generation.retained
  rw [Generation.leaves_eq]
  refine List.filter_congr fun n _ => ?_
  simp only [Generation.hasKey]
  rfl


theorem getElem?_cpt {α : Type*} (X : List (Option α)) (i : ℕ) (hi : i < X.length) :
    (cpt X)[i]? = some ((X.filterMap id)[i]?) := by
  unfold cpt
  by_cases h : i < (X.filterMap id).length
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_map,
      List.getElem?_eq_getElem h]
    rfl
  · have hle := List.length_filterMap_le id X
    rw [List.getElem?_append_right (by simpa using h), List.getElem?_replicate,
      if_pos (by simp only [List.length_map]; omega), List.getElem?_eq_none (by omega)]

theorem slots_final (b : Fin k → ℤ) (cs : List (Cell (tapeWidth G)))
    (hdec : Tree.decodeBoxes G cs = (Tree.gLeaves G b).map (Tree.gItem G b))
    (v : Fin (slotCount G) → Fld (dimension G) m → ℤ) (hn : NormV v)
    (hC : List.ofFn (cont v) =
      cpt (List.ofFn (cont fun i => nslot (Ns m) (dimOf G) (vals (lay G) cs i)))) :
    v = slotV G (assign G (Generation.inputs G b)) := by
  have hX : List.ofFn (cont fun i => nslot (Ns m) (dimOf G) (vals (lay G) cs i)) =
      (List.finRange (slotCount G)).map fun i => (Tree.decodeSlot G cs i).map (itemV G) := by
    rw [List.ofFn_eq_map]
    exact List.map_congr_left fun i _ => cont_nslot G cs i
  have hF : (List.ofFn (cont fun i => nslot (Ns m) (dimOf G) (vals (lay G) cs i))).filterMap id =
      (Generation.inputs G b).map (fv G) := by
    rw [hX, List.filterMap_map]
    have : (List.finRange (slotCount G)).filterMap (id ∘ fun i =>
        (Tree.decodeSlot G cs i).map (itemV G)) =
        ((List.finRange (slotCount G)).filterMap (Tree.decodeSlot G cs)).map (itemV G) := by
      rw [List.map_filterMap]; rfl
    rw [this]
    have h2 : (List.finRange (slotCount G)).filterMap (Tree.decodeSlot G cs) =
        Tree.decodeBoxes G cs := rfl
    rw [h2, hdec, gLeaves_eq, Generation.inputs, List.map_map, List.map_map]
    exact List.map_congr_left fun n _ => (fv_leaf G b n).symm
  funext i
  have hkey : cont v i = ((Generation.inputs G b).map (fv G))[i.val]? := by
    have h1 := congrArg (fun l => l[i.val]?) hC
    simp only [List.getElem?_ofFn] at h1
    rw [getElem?_cpt _ _ (by simp)] at h1
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Option.some.injEq] at h1
    rw [h1, hF]
  unfold slotV assign
  rw [List.getElem?_map] at hkey
  unfold cont at hkey
  cases hx : (Generation.inputs G b)[i.val]? with
  | none =>
    rw [hx] at hkey
    simp only [Option.map_none] at hkey
    split_ifs at hkey with h0
    exact hn i h0
  | some x =>
    rw [hx] at hkey
    simp only [Option.map_some] at hkey
    split_ifs at hkey with h0
    exact Option.some.inj hkey


/-! ### The room as a sum of fixed summands -/

theorem template_tracks {e : Output.Template (tapeWidth G) m} (he : e ∈ templates G) :
    (∀ i, e.offsets i ∈ boxList G) ∧ ∀ t, e.widths t ∈ boxList G := by
  obtain ⟨s, hs, hm⟩ := List.mem_flatMap.mp he
  obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hs
  obtain ⟨a, ha, eq⟩ := List.mem_filterMap.mp hm
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
  change template G idx u = some e at eq
  unfold template at eq
  split at eq
  next hl =>
    cases eq
    exact ⟨fun i => mem_boxList_off G idx i, fun t => mem_boxList_wid G idx _⟩
  · contradiction

/-- The summands of one template: the rows of `rowCost`. -/
def tterms (e : Output.Template (tapeWidth G) m) : List (Term (tapeWidth G)) :=
  (List.ofFn fun i : Fin m => Term.abs (e.offsets i) ::
    List.ofFn fun t : Fin e.dim => Term.nat (2 * (e.shape.linear i t).natAbs) (e.widths t)).flatten

/-- All summands of `room (templates G)`. -/
def terms : List (Term (tapeWidth G)) :=
  (List.ofFn fun j : Fin (tapeWidth G) => if j ∈ boxList G then [Term.abs j] else []).flatten ++
    ((templates G).map (tterms G)).flatten

theorem terms_tr {t : Term (tapeWidth G)} (ht : t ∈ terms G) : t.tr ∈ boxList G := by
  simp only [terms, List.mem_append, List.mem_flatten, List.mem_ofFn, List.mem_map] at ht
  rcases ht with ⟨l, ⟨j, rfl⟩, hl⟩ | ⟨l, ⟨e, he, rfl⟩, hl⟩
  · split_ifs at hl with hj
    · simp only [List.mem_singleton] at hl; subst hl; exact hj
    · simp at hl
  · obtain ⟨ho, hw⟩ := template_tracks G he
    simp only [tterms, List.mem_flatten, List.mem_ofFn] at hl
    obtain ⟨l, ⟨i, rfl⟩, hl⟩ := hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ho i
    · obtain ⟨t', rfl⟩ := List.mem_ofFn.1 hl
      exact hw t'

theorem sum_terms (cs : List (Cell (tapeWidth G))) (z : Fin (tapeWidth G) → ℤ)
    (hnum : ∀ j ∈ boxList G, num j cs = z j) (hz : ∀ j, j ∉ boxList G → z j = 0) :
    ((terms G).map (Term.val cs)).sum = (room (templates G) z : ℤ) := by
  unfold terms room
  rw [List.map_append, List.sum_append, List.map_flatten, List.sum_flatten, List.map_flatten,
    List.sum_flatten, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.map_map, List.map_map]
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply]
    split_ifs with hj
    · simp [Term.val, hnum j hj]
    · simp [hz j hj]
  · rw [List.map_map]
    congr 1
    refine List.map_congr_left fun e he => ?_
    obtain ⟨ho, hw⟩ := template_tracks G he
    simp only [Function.comp_apply]
    unfold tterms
    rw [List.map_flatten, List.sum_flatten, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrc : 0 ≤ rowCost e z i := by
      unfold rowCost
      have : 0 ≤ ∑ j, |e.shape.linear i j| * (2 * ((z (e.widths j)).toNat : ℤ)) :=
        Finset.sum_nonneg fun j _ => by positivity
      positivity
    rw [abs_of_nonneg hrc]
    simp only [Function.comp_apply, List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn,
      Term.val, rowCost, hnum _ (ho i), hnum _ (hw _)]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    push_cast
    ring


/-! ### Bounds -/

section Bounds
variable {w N d m' : ℕ} [NeZero w] (L : Lay w N d m')

theorem down_bound (M : ℤ) (hM : 1 ≤ M) (i : ℕ) : ∀ cs : List (Cell w), Marked cs →
    2 ≤ cs.length → (∀ k f, |vals L cs k f| ≤ M) →
    ∀ k f, |vals L ((Slots.down L i).out cs) k f| ≤ M := by
  induction i with
  | zero => intro cs _ _ h; exact h
  | succ i ih =>
    intro cs hcs h2 hb
    show ∀ k f, |vals L ((Slots.down L i).out ((Slots.stepAt L i).out cs)) k f| ≤ M
    by_cases hi : i < N
    · obtain ⟨hl, hv⟩ := Slots.stepAt_spec L hi hcs h2
      refine ih _ ((Slots.stepAt L i).marked cs hcs) (hl ▸ h2) ?_
      rw [hv]
      have he : ∀ f, |e0 (d := d) (m := m') f| ≤ M := fun f => (Slots.abs_e0_le f).trans hM
      split_ifs
      · intro k f
        unfold Slots.shiftF Slots.nxt
        split_ifs
        · exact hb k f
        · exact hb _ f
        · exact he f
      · exact hb
    · have : (Slots.stepAt L i).out cs = cs := by
        unfold Slots.stepAt; simp only [hi, ↓reduceDIte]; rfl
      rw [this]; exact ih cs hcs h2 hb

theorem normV_nslot (Ns : ℕ) (dimOf : ℕ → ℕ) (v : Fin N → Fld d m' → ℤ) :
    NormV (fun k => nslot Ns dimOf (v k)) := by
  intro k hk
  simp only [nslot] at hk ⊢
  split_ifs at hk ⊢ with h
  · rfl
  · simp only [fixS] at hk; omega

theorem presB_nslotAll (Ns : ℕ) (dimOf : ℕ → ℕ) {M : ℕ} (hM : 1 ≤ M) :
    Slots.PresB M (fun (v : Fin N → Fld d m' → ℤ) k => nslot Ns dimOf (v k)) := by
  intro v hv k f
  have := Slots.presB_normSlot Ns dimOf hM k v hv k f
  simpa using this

end Bounds

/-- The coefficients of the summands. -/
def Term.coef {w : ℕ} : Term w → ℕ
  | .abs _ => 1
  | .nat c _ => c

theorem sum_val_le {w : ℕ} [NeZero w] (cs : List (Cell w)) (ts : List (Term w)) (M : ℤ)
    (hb : ∀ t ∈ ts, |num t.tr cs| ≤ M) :
    (ts.map (Term.val cs)).sum ≤ ((ts.map Term.coef).sum : ℤ) * M := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    have h1 := ih fun t' ht' => hb t' (by simp [ht'])
    have h2 : Term.val cs t ≤ (Term.coef t : ℤ) * M := by
      have ht := hb t (by simp)
      cases t with
      | abs j => simpa [Term.val, Term.coef, Term.tr] using ht
      | nat c j =>
        simp only [Term.val, Term.coef, Term.tr] at ht ⊢
        have : ((num j cs).toNat : ℤ) ≤ M := by
          have := abs_le.1 ht; omega
        exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith

/-- Bits of a nonnegative value. -/
theorem getD_tcBits_nat (n v i : ℕ) (hi : i < n) :
    (tcBits n (v : ℤ)).getD i false = v.testBit i := by
  induction n generalizing v i with
  | zero => omega
  | succ n ih =>
    simp only [tcBits]
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, Nat.testBit_zero]
      congr 1
      exact propext ⟨fun h => by omega, fun h => by omega⟩
    | succ i =>
      simp only [List.getD_cons_succ]
      rw [show (v : ℤ) / 2 = ((v / 2 : ℕ) : ℤ) by push_cast; rfl, ih _ _ (by omega),
        Nat.testBit_succ]

/-- The truncation keeps `r.size + 1` cells when the accumulator holds `2 * r + 1`. -/
theorem rdrop_acc {w : ℕ} [NeZero w] {cs : List (Cell w)} (hm : Marked cs) {A : Fin w}
    (r : ℕ) (hA : num A cs = 2 * r + 1) (hR : (2 * r + 1 : ℤ) < 2 ^ (cs.length - 1)) :
    cs.rdropWhile (fun c => !c A && !c 0) = cs.take (r.size + 1) := by
  have hpos : 0 < cs.length := by obtain ⟨_, _, rfl, _⟩ := hm; simp
  have htr : track A cs = tcBits cs.length ((2 * r + 1 : ℕ) : ℤ) :=
    (InputConversion.tcBits_eq_of_sval (length_track A cs) hpos (by rw [← num, hA]; push_cast; rfl)).symm
  have hsz : (2 * r + 1).size = r.size + 1 := by
    have := Nat.size_bit (b := true) (n := r) (by simp [Nat.bit])
    simpa [Nat.bit, Nat.mul_comm] using this
  have hbit : ∀ i (hi : i < cs.length), cs[i] A = (2 * r + 1).testBit i := by
    intro i hi
    have := congrArg (fun l => l.getD i false) htr
    rw [getD_tcBits_nat _ _ _ hi] at this
    rw [← this]
    simp [track, List.getD_eq_getElem?_getD, hi]
  have hlt : 2 * r + 1 < 2 ^ (cs.length - 1) := by exact_mod_cast hR
  have hle : (2 * r + 1).size ≤ cs.length - 1 := Nat.size_le.2 hlt
  apply rdropWhile_track (by omega) (by omega)
  · intro i hi hi0
    obtain ⟨c, u, rfl, _, hu⟩ := hm
    cases i with
    | zero => omega
    | succ i => simpa using hu _ (List.getElem_mem (l := u) (by simp at hi; omega))
  · intro i hi hsi
    rw [hbit i hi]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.lt_size_self _)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · intro hi
    rw [hbit _ hi]
    apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
    · have := Nat.lt_size.1 (show r.size < (2 * r + 1).size by omega)
      simpa using this
    · have := Nat.lt_size_self (2 * r + 1)
      rw [hsz] at this
      simpa using this


/-! ### The suffix on the work tape -/

theorem mem_boxList_iff {j : Fin (tapeWidth G)} :
    j ∈ boxList G ↔ ∃ i f, j = pos G i f := by
  constructor
  · intro h
    simp only [boxList, List.mem_flatMap, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and] at h
    obtain ⟨i, h | ⟨t, rfl⟩ | ⟨r, rfl⟩⟩ := h
    · exact ⟨i, .inl (), h⟩
    · exact ⟨i, .inr (.inl t), rfl⟩
    · exact ⟨i, .inr (.inr r), rfl⟩
  · rintro ⟨i, f, rfl⟩
    rcases f with _ | t | r
    · exact mem_boxList_tag G i
    · exact mem_boxList_wid G i t
    · exact mem_boxList_off G i r

theorem acc_not_mem : acc G ∉ boxList G := by
  rw [mem_boxList_iff]
  rintro ⟨i, f, h⟩
  exact pos_ne_scr G i f .scr0 (by simp) (by simp) (by simp) h.symm

theorem scr_not_mem : (lay G).scr ∉ boxList G := by
  rw [mem_boxList_iff]
  rintro ⟨i, f, h⟩
  exact (lay G).scr_pos i f h.symm

theorem acc_ne : acc G ≠ 0 := address_ne G (by simp)

theorem acc_ne_scr : acc G ≠ (lay G).scr := fun h => by
  have := address_inj G h; simp at this

/-- The total weight of the summands. -/
def Kt : ℕ := ((terms G).map Term.coef).sum

/-- Cells added after the tree, so that the tests and the room counter fit. -/
def XH : ℕ := (2 * Kt G + Ns m + 4).size

def pR (c : Cell (tapeWidth G)) : Bool := !c (acc G) && !c 0

theorem pR_mark : ∀ c : Cell (tapeWidth G), c 0 = true → pR G c = false := by
  intro c h; simp [pR, h]

/-- The deterministic preparation on the work tape. -/
def suffix : Stage (tapeWidth G) :=
  (extendManyStage (Tree.headroom G)).seq ((Tree.prepareStage G).seq
    ((extendManyStage (XH G)).seq ((Slots.normalize (lay G) (Ns m) (dimOf G)).seq
    ((Slots.compact (lay G)).seq
    ((Slots.roomStage (acc G) (lay G).scr (acc_ne G) (lay G).scr_ne (terms G)).seq
    ((dropStage (pR G) (pR_mark G)).seq (cleanStage G)))))))

theorem num_rhsLayout (b : Fin k → ℤ) (r : Fin k) :
    num (address G (.rhs r)) (rhsLayout (tapeWidth G) (inputLen b) b) = b r := by
  have hv : (address G (.rhs r)).val = 1 + r.val := rfl
  have h0 : address G (.rhs r) ≠ 0 := address_ne G (by simp)
  have hlt : (address G (.rhs r)).val - 1 < k := by omega
  rw [num, InputConversion.track_rhsLayout, if_neg h0, dif_pos hlt]
  have : (⟨(address G (.rhs r)).val - 1, hlt⟩ : Fin k) = r := Fin.ext (by simp only; omega)
  rw [this]
  exact sval_tcBits (one_le_inputLen b) (InputEncoding.inRange_inputLen b r)


theorem abs_le_of_num {w : ℕ} [NeZero w] {cs : List (Cell w)} (hcs : cs ≠ []) (j : Fin w) :
    |num j cs| ≤ 2 ^ (cs.length - 1) := by
  have := Slots.num_inRange hcs j
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

theorem lt_two_pow_XH : 2 * Kt G + Ns m + 4 < 2 ^ XH G := Nat.lt_size_self _

/-- The passes after the tree. -/
def post : Stage (tapeWidth G) :=
  (extendManyStage (XH G)).seq ((Slots.normalize (lay G) (Ns m) (dimOf G)).seq
    ((Slots.compact (lay G)).seq
    ((Slots.roomStage (acc G) (lay G).scr (acc_ne G) (lay G).scr_ne (terms G)).seq
    ((dropStage (pR G) (pR_mark G)).seq (cleanStage G)))))

theorem suffix_eq : suffix G =
    (extendManyStage (Tree.headroom G)).seq ((Tree.prepareStage G).seq (post G)) := rfl

theorem post_out_eq (c : List (Cell (tapeWidth G))) :
    (post G).out c = (cleanStage G).out ((dropStage (pR G) (pR_mark G)).out
      ((Slots.roomStage (acc G) (lay G).scr (acc_ne G) (lay G).scr_ne (terms G)).out
      ((Slots.compact (lay G)).out ((Slots.normalize (lay G) (Ns m) (dimOf G)).out
      ((extendManyStage (w := tapeWidth G) (XH G)).out c))))) := rfl

theorem post_out (b : Fin k → ℤ) (c2 : List (Cell (tapeWidth G))) (hm2 : Marked c2)
    (hdec : Tree.decodeBoxes G c2 = (Tree.gLeaves G b).map (Tree.gItem G b)) :
    (post G).out c2 = Generation.output G b := by
  have hn2pos : 1 ≤ c2.length := by obtain ⟨_, _, rfl, _⟩ := hm2; simp
  rw [post_out_eq]
  -- second extension
  have hm3 : Marked ((extendManyStage (w := tapeWidth G) (XH G)).out c2) :=
    (extendManyStage _).marked c2 hm2
  have hl3 : ((extendManyStage (w := tapeWidth G) (XH G)).out c2).length = c2.length + XH G :=
    extendManyStage_length _ hm2
  have hv3 : vals (lay G) ((extendManyStage (w := tapeWidth G) (XH G)).out c2) =
      vals (lay G) c2 := funext fun i => funext fun f =>
    extendManyStage_num _ hm2 (pos_ne G i f)
  generalize (extendManyStage (w := tapeWidth G) (XH G)).out c2 = c3 at hm3 hl3 hv3
  -- bounds
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 ^ (c2.length - 1) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hM ▸ Nat.one_le_two_pow
  have hb2 : ∀ i f, |vals (lay G) c2 i f| ≤ (M : ℤ) := fun i f => by
    have := abs_le_of_num (Slots.marked_ne_nil hm2) (pos G i f)
    rw [hM]; push_cast; exact this
  have hXH' : ((2 * Kt G + Ns m + 4 : ℕ) : ℤ) < 2 ^ XH G := by exact_mod_cast lt_two_pow_XH G
  have hpow3 : (2 : ℤ) ^ (c3.length - 1) = (M : ℤ) * 2 ^ XH G := by
    rw [hl3, hM, show c2.length + XH G - 1 = (c2.length - 1) + XH G by omega, pow_add]
    push_cast; ring
  have hM1' : (1 : ℤ) ≤ M := by exact_mod_cast hM1
  have hB3 : Slots.Bnd (lay G) (Ns m) M c3 := by
    refine ⟨hm3, hM1, ?_, by rw [hv3]; exact hb2⟩
    rw [hpow3]
    push_cast at hXH'
    nlinarith
  -- normalization
  obtain ⟨hl4, hv4⟩ := Slots.actsB_normalize (lay G) (Ns m) (dimOf G) hM1 c3 hB3
  have hB4 := Slots.bnd_out (lay G) (Ns m) (Slots.actsB_normalize (lay G) (Ns m) (dimOf G) hM1)
      (presB_nslotAll (Ns m) (dimOf G) hM1) hB3
  generalize (Slots.normalize (lay G) (Ns m) (dimOf G)).out c3 = c4 at hl4 hv4 hB4
  -- compaction
  obtain ⟨hl5, hn5, hC5⟩ := Slots.compact_spec (lay G) hB4.1 (Slots.bnd_two (lay G) (Ns m) hB4)
    (by rw [hv4]; exact normV_nslot (Ns m) (dimOf G) _)
  have hm5 : Marked ((Slots.compact (lay G)).out c4) := (Slots.compact (lay G)).marked c4 hB4.1
  have hb5 : ∀ i f, |vals (lay G) ((Slots.compact (lay G)).out c4) i f| ≤ (M : ℤ) :=
    down_bound (lay G) M hM1' _ c4 hB4.1 (Slots.bnd_two (lay G) (Ns m) hB4) hB4.2.2.2
  generalize (Slots.compact (lay G)).out c4 = c5 at hl5 hn5 hC5 hm5 hb5
  have hfin : vals (lay G) c5 = slotV G (assign G (Generation.inputs G b)) :=
    slots_final G b c2 hdec _ hn5 (by rw [hC5, hv4, hv3])
  have hz5 : ∀ j ∈ boxList G, num j c5 = valuesOf G b j := by
    intro j hj
    obtain ⟨i, f, rfl⟩ := (mem_boxList_iff G).1 hj
    show vals (lay G) c5 i f = _
    rw [hfin, valuesOf, fieldsOf, values_pos]
  have hzb : ∀ j ∈ boxList G, |num j c5| ≤ (M : ℤ) := by
    intro j hj
    obtain ⟨i, f, rfl⟩ := (mem_boxList_iff G).1 hj
    exact hb5 i f
  -- the room counter
  have hsum := sum_terms G c5 (valuesOf G b) hz5 (fun j hj => values_of_not_mem G _ hj)
  have hsle := sum_val_le c5 (terms G) M (fun t ht => hzb _ (terms_tr G ht))
  have hroom : (2 * (room (templates G) (valuesOf G b) : ℤ) + 1) < 2 ^ (c5.length - 1) := by
    rw [hl5, hl4, hpow3, ← hsum]
    have hK : ((Kt G : ℕ) : ℤ) = ((terms G).map Term.coef).sum := by simp [Kt]
    push_cast at hXH'
    rw [← hK] at hsle
    nlinarith
  obtain ⟨hl6, hacc6, htr6⟩ := Slots.roomStage_spec (acc G) (lay G).scr (acc_ne G)
    (lay G).scr_ne (acc_ne_scr G) (terms G)
    (fun t ht => ⟨fun e => acc_not_mem G (e ▸ terms_tr G ht),
      fun e => scr_not_mem G (e ▸ terms_tr G ht)⟩) hm5 (by rw [hsum]; exact hroom)
  have hm6 := (Slots.roomStage (acc G) (lay G).scr (acc_ne G) (lay G).scr_ne (terms G)).marked
    c5 hm5
  rw [hsum] at hacc6
  have hz6 : ∀ j ∈ boxList G, num j ((Slots.roomStage (acc G) (lay G).scr (acc_ne G)
      (lay G).scr_ne (terms G)).out c5) = valuesOf G b j := by
    intro j hj
    rw [← hz5 j hj]
    exact Slots.num_eq_of_track (htr6 j (fun e => acc_not_mem G (e ▸ hj))
      (fun e => scr_not_mem G (e ▸ hj)))
  generalize (Slots.roomStage (acc G) (lay G).scr (acc_ne G) (lay G).scr_ne (terms G)).out c5 = c6
    at hl6 hacc6 hm6 hz6
  -- truncation and clearing
  have h1 : (2 * room (templates G) (valuesOf G b) + 1) < 2 ^ (c6.length - 1) := by
    rw [hl6]; exact_mod_cast hroom
  have hdrop : c6.rdropWhile (pR G) = c6.take (roomBits G b + 1) :=
    rdrop_acc hm6 _ (by rw [hacc6]) (by exact_mod_cast h1)
  have hlen : roomBits G b + 1 ≤ c6.length := by
    have h2 := Nat.size_le.2 h1
    have hsz : (2 * room (templates G) (valuesOf G b) + 1).size =
        (room (templates G) (valuesOf G b)).size + 1 := by
      have := Nat.size_bit (b := true) (n := room (templates G) (valuesOf G b)) (by simp [Nat.bit])
      simpa [Nat.bit, Nat.mul_comm] using this
    simp only [roomBits]
    omega
  rw [cleanStage_out, dropStage_out, hdrop]
  exact clean_take G (fieldsOf G b) hm6 hlen hz6


theorem suffix_out (b : Fin k → ℤ) :
    (suffix G).out (rhsLayout (tapeWidth G) (inputLen b) b) = Generation.output G b := by
  have hm0 : Marked (rhsLayout (tapeWidth G) (inputLen b) b) :=
    marked_rhsLayout (one_le_inputLen b) b
  have hl0 : (rhsLayout (tapeWidth G) (inputLen b) b).length = inputLen b := by simp [rhsLayout]
  have hm1 := (extendManyStage (w := tapeWidth G) (Tree.headroom G)).marked _ hm0
  have hv1 : Tree.ValidTape G b ((extendManyStage (w := tapeWidth G) (Tree.headroom G)).out
      (rhsLayout (tapeWidth G) (inputLen b) b)) :=
    ⟨hm1, by rw [extendManyStage_length _ hm0, hl0], fun r => by
      rw [extendManyStage_num _ hm0 (address_ne G (by simp))]
      exact num_rhsLayout G b r⟩
  rw [suffix_eq]
  exact post_out G b _ ((Tree.prepareStage G).marked _ hm1) (Tree.prepareStage_spec G hv1).1

theorem suffix_bit (cs : List (Cell (tapeWidth G))) : (suffix G).bit cs = false := rfl

theorem suffix_time_eq (c : List (Cell (tapeWidth G))) :
    (suffix G).time c =
      (extendManyStage (w := tapeWidth G) (Tree.headroom G)).time c +
      ((Tree.prepareStage G).time ((extendManyStage (w := tapeWidth G) (Tree.headroom G)).out c) +
      (post G).time ((Tree.prepareStage G).out
        ((extendManyStage (w := tapeWidth G) (Tree.headroom G)).out c))) := rfl

theorem post_time_eq (c : List (Cell (tapeWidth G))) :
    (post G).time c =
      (extendManyStage (w := tapeWidth G) (XH G)).time c +
      ((Slots.normalize (lay G) (Ns m) (dimOf G)).time ((extendManyStage (XH G)).out c) +
      ((Slots.compact (lay G)).time ((Slots.normalize (lay G) (Ns m) (dimOf G)).out
        ((extendManyStage (XH G)).out c)) +
      ((Slots.roomStage (acc G) (lay G).scr (acc_ne G) (lay G).scr_ne (terms G)).time
        ((Slots.compact (lay G)).out ((Slots.normalize (lay G) (Ns m) (dimOf G)).out
        ((extendManyStage (XH G)).out c))) +
      ((dropStage (pR G) (pR_mark G)).time
        ((Slots.roomStage (acc G) (lay G).scr (acc_ne G) (lay G).scr_ne (terms G)).out
        ((Slots.compact (lay G)).out ((Slots.normalize (lay G) (Ns m) (dimOf G)).out
        ((extendManyStage (XH G)).out c)))) +
      (cleanStage G).time ((dropStage (pR G) (pR_mark G)).out
        ((Slots.roomStage (acc G) (lay G).scr (acc_ne G) (lay G).scr_ne (terms G)).out
        ((Slots.compact (lay G)).out ((Slots.normalize (lay G) (Ns m) (dimOf G)).out
        ((extendManyStage (XH G)).out c))))))))) := rfl

theorem cleanStage_time_le (cs : List (Cell (tapeWidth G))) (h : 1 ≤ cs.length) :
    (cleanStage G).time cs ≤ (18 * ((cleanT G).code.len + 1) + 11 * tapeWidth G + 6) * cs.length :=
  Arithmetic.Transducer.stageTime_le h

/-- The post passes take time linear in the length of the tape after the tree. -/
theorem post_time : ∃ C, ∀ c : List (Cell (tapeWidth G)), Marked c → (post G).time c ≤ C * c.length := by
  obtain ⟨Cn, hCn⟩ := Slots.lin_normalize (lay G) (Ns m) (dimOf G)
  obtain ⟨Cc, hCc⟩ := Slots.lin_compact (lay G)
  obtain ⟨Cr, hCr⟩ := Slots.lin_roomStage (acc G) (lay G).scr (acc_ne G) (lay G).scr_ne (terms G)
  let Ck := 18 * ((cleanT G).code.len + 1) + 11 * tapeWidth G + 6
  let D := 1 + XH G
  refine ⟨XH G * (8 * tapeWidth G + 3) + 3 + (Cn + Cc + Cr + (10 * tapeWidth G + 8) + Ck) * D,
    fun c hc => ?_⟩
  have h1 : 1 ≤ c.length := by obtain ⟨_, _, rfl, _⟩ := hc; simp
  rw [post_time_eq]
  have hm3 := (extendManyStage (w := tapeWidth G) (XH G)).marked c hc
  have hl3 : ((extendManyStage (w := tapeWidth G) (XH G)).out c).length = c.length + XH G :=
    extendManyStage_length _ hc
  rw [extendManyStage_time]
  generalize (extendManyStage (w := tapeWidth G) (XH G)).out c = c3 at hm3 hl3
  obtain ⟨hl4, ht4⟩ := hCn c3 hm3
  have hm4 := (Slots.normalize (lay G) (Ns m) (dimOf G)).marked c3 hm3
  generalize (Slots.normalize (lay G) (Ns m) (dimOf G)).out c3 = c4 at hl4 hm4
  obtain ⟨hl5, ht5⟩ := hCc c4 hm4
  have hm5 := (Slots.compact (lay G)).marked c4 hm4
  generalize (Slots.compact (lay G)).out c4 = c5 at hl5 hm5 ht5
  obtain ⟨hl6, ht6⟩ := hCr c5 hm5
  have hm6 := (Slots.roomStage (acc G) (lay G).scr (acc_ne G) (lay G).scr_ne (terms G)).marked
    c5 hm5
  generalize (Slots.roomStage (acc G) (lay G).scr (acc_ne G) (lay G).scr_ne (terms G)).out c5 = c6
    at hl6 hm6
  have ht7 := dropStage_time_le (pR G) (pR_mark G) c6 (by omega)
  have hl7 : ((dropStage (pR G) (pR_mark G)).out c6).length ≤ c6.length := by
    rw [dropStage_out]; exact (List.rdropWhile_prefix _ _).sublist.length_le
  have hm7 := (dropStage (pR G) (pR_mark G)).marked c6 hm6
  have h7pos : 1 ≤ ((dropStage (pR G) (pR_mark G)).out c6).length := by
    obtain ⟨_, _, e, _⟩ := hm7; rw [e]; simp
  have ht8 := cleanStage_time_le G _ h7pos
  generalize (dropStage (pR G) (pR_mark G)).out c6 = c7 at hl7 h7pos ht8 hm7
  have hlen : c3.length ≤ D * c.length := by simp only [D]; nlinarith
  have e4 : (Slots.normalize (lay G) (Ns m) (dimOf G)).time c3 ≤ Cn * (D * c.length) :=
    ht4.trans (Nat.mul_le_mul_left _ hlen)
  have e5 : (Slots.compact (lay G)).time c4 ≤ Cc * (D * c.length) :=
    ht5.trans (Nat.mul_le_mul_left _ (by omega))
  have e6 : (Slots.roomStage (acc G) (lay G).scr (acc_ne G) (lay G).scr_ne (terms G)).time c5 ≤
      Cr * (D * c.length) := ht6.trans (Nat.mul_le_mul_left _ (by omega))
  have e7 : (dropStage (pR G) (pR_mark G)).time c6 ≤ (10 * tapeWidth G + 8) * (D * c.length) :=
    ht7.trans (Nat.mul_le_mul_left _ (by omega))
  have e8 : (cleanStage G).time c7 ≤ Ck * (D * c.length) :=
    ht8.trans (Nat.mul_le_mul_left _ (by omega))
  have h3 : XH G * (8 * tapeWidth G + 3) + 3 ≤ (XH G * (8 * tapeWidth G + 3) + 3) * c.length :=
    Nat.le_mul_of_pos_right _ h1
  nlinarith


/-- The suffix takes time linear in the input length. -/
theorem suffix_time : ∃ C, ∀ b : Fin k → ℤ,
    (suffix G).time (rhsLayout (tapeWidth G) (inputLen b) b) ≤ C * inputLen b := by
  obtain ⟨Cp, hCp⟩ := Tree.linTime_prepareStage G
  obtain ⟨Cq, hCq⟩ := post_time G
  let H := Tree.headroom G
  refine ⟨H * (8 * tapeWidth G + 3) + 3 + (Cp + Cq) * (1 + H), fun b => ?_⟩
  have hL := one_le_inputLen b
  have hm0 : Marked (rhsLayout (tapeWidth G) (inputLen b) b) :=
    marked_rhsLayout (one_le_inputLen b) b
  have hl0 : (rhsLayout (tapeWidth G) (inputLen b) b).length = inputLen b := by simp [rhsLayout]
  rw [suffix_time_eq, extendManyStage_time]
  have hm1 := (extendManyStage (w := tapeWidth G) (Tree.headroom G)).marked _ hm0
  have hl1 := extendManyStage_length (w := tapeWidth G) (Tree.headroom G) hm0
  generalize (extendManyStage (w := tapeWidth G) (Tree.headroom G)).out
    (rhsLayout (tapeWidth G) (inputLen b) b) = c1 at hm1 hl1
  obtain ⟨hl2, ht2⟩ := hCp c1 hm1
  have hq := hCq _ ((Tree.prepareStage G).marked c1 hm1)
  rw [hl2] at hq
  rw [hl1, hl0] at ht2 hq
  have hLH : inputLen b + H ≤ (1 + H) * inputLen b := by nlinarith
  have e1 : Cp * (inputLen b + H) ≤ Cp * ((1 + H) * inputLen b) := Nat.mul_le_mul_left _ hLH
  have e2 : Cq * (inputLen b + H) ≤ Cq * ((1 + H) * inputLen b) := Nat.mul_le_mul_left _ hLH
  have h3 : H * (8 * tapeWidth G + 3) + 3 ≤ (H * (8 * tapeWidth G + 3) + 3) * inputLen b :=
    Nat.le_mul_of_pos_right _ hL
  simp only [H] at *
  nlinarith

end LinearFiber.EffectiveInput.Assembly

namespace LinearFiber.EffectiveInput.Bank

open LinearFiber.MultiTape LinearFiber.InputConversion LinearFiber.InputEncoding
open LinearFiber.SerialTracks
open LinearFiber.Arithmetic (Cell rest physL tcBits)
open LinearFiber.Cost (Stream)

open LinearFiber.MultiTape LinearFiber.InputConversion LinearFiber.InputEncoding
open LinearFiber.SerialTracks
open LinearFiber.Arithmetic (Cell rest physL tcBits)
open LinearFiber.Cost (Stream)

variable {k w : ℕ}

theorem column_cons' (f : Render k w) (sg : Fin k → Bool) (flag : Bool)
    (r : Fin k → Head) (n : ℕ) :
    columns f sg flag r (n+1) =
      f flag sg (fun i => (r i).future.head?.getD (sg i)) ::
        columns f sg false (advance ∘ r) n := by
  have h (i : Fin k) (j : ℕ) :
      (advance (r i)).future.getD j (sg i) = (r i).future.getD (j+1) (sg i) := by
    obtain ⟨l, u, he⟩ : ∃ l u, r i = ⟨l,u⟩ := ⟨_,_,rfl⟩
    rw [he]
    cases u <;> simp [advance,List.getD_eq_getElem?_getD]
  have zero (l : List Bool) (x : Bool) : l.getD 0 x = l.head?.getD x := by cases l <;> rfl
  simp only [columns, List.ofFn_succ, Function.comp_apply, h, Fin.val_succ, Fin.val_zero, zero]
  simp

theorem emit_exec' (f : Render k w) (sg : Fin k → Bool) (flag : Bool)
    (a : Head) (r : Fin k → Head) (n m : ℕ) (out : List Bool) :
    ∃ r', Pure (emit f) (cfg sg flag a ⟨marks n,marks m⟩ r out)
      (cfg sg (flag && decide (n = 0)) a ⟨[],marks (n+m)⟩ r'
        (rest (columns f sg flag r n) out)) (2*n+1) := by
  induction n generalizing flag r m out with
  | zero =>
    refine ⟨r, ?_⟩
    simp [columns, rest, physL]
    exact fun _ => .done rfl
  | succ n ih =>
    let c := f flag sg (fun i => (r i).future.head?.getD (sg i))
    obtain ⟨r',hr⟩ := ih false (advance ∘ r) (m+1) (c.enc.reverse ++ out)
    refine ⟨r', ?_⟩
    have he : rest (columns f sg flag r (n+1)) out =
        rest (columns f sg false (advance ∘ r) n) (c.enc.reverse ++ out) := by
      rw [column_cons']
      simp [rest, physL, List.append_assoc, c]
    rw [he, show n+1+m = n+(m+1) by omega,
      show 2*(n+1)+1 = 1+(2*n+1)+1 by omega]
    simp only [Nat.succ_ne_zero, decide_false, Bool.and_false, Bool.false_and] at hr ⊢
    unfold emit
    refine Pure.more ?_ ?_ hr
    · simp [bank, cfg, view, see, marks, List.replicate_succ]
    · intro ω
      convert Exec.step using 1
      simp only [update, bank, cfg, move, view, see, marks, List.replicate_succ]
      rfl

theorem restore_exec' (sg : Fin k → Bool) (flag : Bool) (a : Head)
    (r : Fin k → Head) (n m : ℕ) (out : List Bool) :
    Pure (restore k w) (cfg sg flag a ⟨marks m,marks n⟩ r out)
      (cfg sg flag a ⟨marks (m+n),[]⟩ r out) (2*n+1) := by
  induction n generalizing m with
  | zero => exact fun _ => .done rfl
  | succ n ih =>
    rw [show m+(n+1)=m+1+n by omega, show 2*(n+1)+1 = 1+(2*n+1)+1 by omega]
    unfold restore
    refine Pure.more ?_ ?_ (ih (m+1))
    · simp [bank,cfg,view,see,marks,List.replicate_succ]
    · intro ω
      convert Exec.step using 1
      simp only [update,bank,cfg,move,marks,List.replicate_succ]
      rfl

theorem pass_exec' (f : Render k w) (sg : Fin k → Bool) (flag : Bool)
    (a : Head) (r : Fin k → Head) (n : ℕ) (hn : 0 < n) (out : List Bool) :
    ∃ r', Pure (pass f) (cfg sg flag a ⟨marks n,[]⟩ r out)
      (cfg sg false a ⟨marks n,[]⟩ r' (rest (columns f sg flag r n) out)) (4*n+2) := by
  obtain ⟨r',h⟩ := emit_exec' f sg flag a r n 0 out
  have g := restore_exec' (w := w) sg false a r' n 0 (rest (columns f sg flag r n) out)
  simp only [Nat.ne_of_gt hn, decide_false, Bool.and_false, Nat.add_zero, Nat.zero_add] at h g
  rw [show 4*n+2 = 2*n+1+(2*n+1) by omega]
  exact ⟨r', Pure.seq h g⟩

variable [NeZero w]

theorem build_exec' (b : Fin k → ℤ) :
    ∃ r, Pure (build k w) (initial b)
      (cfg (sign ∘ b) false (inputEnd b) ⟨marks (inputLen b),[]⟩ r
        (rest (rhsLayout w (inputLen b) b) []))
      (1+4*(inputLen b-1)+(4*inputLen b+2)) := by
  obtain ⟨r,h⟩ := pass_exec' (w := w) base (sign ∘ b) true (inputEnd b)
    (fun i => ⟨[],digits (b i)⟩) (inputLen b) (one_le_inputLen b) []
  rw [base_columns] at h
  exact ⟨r, Pure.seq (parse_exec b) h⟩


/-- The independent-head converter of `SerialTracks` at any width. -/
theorem build_runs (b : Fin k → ℤ) (ω : Stream) :
    ∃ u, MultiTape.Runs (build k w) (initial b) ω u 0
        (rate (bank k) w * (1 + 4 * (inputLen b - 1) + (4 * inputLen b + 2))) ∧
      output u = encode ⟨rest (rhsLayout w (inputLen b) b) [], [], false⟩ := by
  obtain ⟨_, h⟩ := build_exec' (w := w) b
  exact ⟨_, ⟨_, h ω, rfl⟩, rfl⟩

end LinearFiber.EffectiveInput.Bank

namespace LinearFiber.EffectiveInput

open LinearFiber.MultiTape LinearFiber.SerialTracks LinearFiber.AlignmentBounds
open LinearFiber.InputConversion LinearFiber.InputEncoding
open LinearFiber.Arithmetic (Cell rest Marked Stage)
open EffectiveTables EffectiveTables.Selection

variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ)

/-- The independent-head program: align the ordinary input, then run the suffix on the work
stack. It depends on `G` only. -/
def program : P k (tapeWidth G) :=
  .seq (build k (tapeWidth G)) (lift (MultiTape.compile (Assembly.suffix G).prog))

/-- **Conversion from ordinary input.** From the ordinary input, the work stack becomes
`Execution.initial G b`, with no random bits and in time linear in the input length. The rest of
the machine is the frame left by the alignment pass. -/
theorem program_runs : ∃ K, ∀ (b : Fin k → ℤ) (ω : Cost.Stream), ∃ u T,
    MultiTape.Runs (program G) (initial b) ω
      (embed (frameOf u) (encode (Execution.initial G b))) 0 T ∧
    output u = encode ⟨rest (rhsLayout (tapeWidth G) (inputLen b) b) [], [], false⟩ ∧
    T ≤ K * inputLen b := by
  obtain ⟨C, hC⟩ := Assembly.suffix_time G
  let R := rate (bank k) (tapeWidth G)
  refine ⟨R * 8 + R * C, fun b ω => ?_⟩
  obtain ⟨u, hu, ho⟩ := Bank.build_runs (w := tapeWidth G) b ω
  have hm0 : Marked (rhsLayout (tapeWidth G) (inputLen b) b) :=
    marked_rhsLayout (one_le_inputLen b) b
  have hs := (Assembly.suffix G).runs hm0 [] false ω
  rw [Assembly.suffix_out, Assembly.suffix_bit] at hs
  refine ⟨u, _, runs_seq_lift hu ho hs, ho, ?_⟩
  have h1 := hC b
  have hL := one_le_inputLen b
  have : 1 + 4 * (inputLen b - 1) + (4 * inputLen b + 2) ≤ 8 * inputLen b := by omega
  calc R * (1 + 4 * (inputLen b - 1) + (4 * inputLen b + 2)) + R * (Assembly.suffix G).time _
      ≤ R * (8 * inputLen b) + R * (C * inputLen b) := by gcongr
    _ = (R * 8 + R * C) * inputLen b := by ring

/-- The work stack of the final state is the generated prepared tape. -/
theorem output_embed (u : SerialTracks.S k) (t : Cost.Tape) :
    output (embed (frameOf u) (encode t)) = encode t := rfl

end LinearFiber.EffectiveInput

/-! ### Boundary instances

The main theorem is uniform in `G` and `b`; these instances record the boundary shapes: no rows
(empty input, `inputLen b = 1`), no columns, and a single row with a negative right-hand side. -/

namespace LinearFiber.EffectiveInput.Boundary

open LinearFiber.MultiTape LinearFiber.SerialTracks LinearFiber.AlignmentBounds
open EffectiveTables

example : ∃ K, ∀ (b : Fin 0 → ℤ) (ω : Cost.Stream), ∃ u T,
    MultiTape.Runs (program (0 : Matrix (Fin 0) (Fin 2) ℤ)) (initial b) ω
      (embed (frameOf u) (encode (Execution.initial (0 : Matrix (Fin 0) (Fin 2) ℤ) b))) 0 T ∧
    T ≤ K * inputLen b := by
  obtain ⟨K, h⟩ := program_runs (0 : Matrix (Fin 0) (Fin 2) ℤ)
  exact ⟨K, fun b ω => by obtain ⟨u, T, h1, -, h2⟩ := h b ω; exact ⟨u, T, h1, h2⟩⟩

example (b : Fin 0 → ℤ) : inputLen b = 1 := rfl

example : ∃ K, ∀ (b : Fin 2 → ℤ) (ω : Cost.Stream), ∃ u T,
    MultiTape.Runs (program (0 : Matrix (Fin 2) (Fin 0) ℤ)) (initial b) ω
      (embed (frameOf u) (encode (Execution.initial (0 : Matrix (Fin 2) (Fin 0) ℤ) b))) 0 T ∧
    T ≤ K * inputLen b := by
  obtain ⟨K, h⟩ := program_runs (0 : Matrix (Fin 2) (Fin 0) ℤ)
  exact ⟨K, fun b ω => by obtain ⟨u, T, h1, -, h2⟩ := h b ω; exact ⟨u, T, h1, h2⟩⟩

example : ∃ K, ∀ ω : Cost.Stream, ∃ u T,
    MultiTape.Runs (program !![(1 : ℤ), -1]) (initial ![-5]) ω
      (embed (frameOf u) (encode (Execution.initial !![(1 : ℤ), -1] ![-5]))) 0 T ∧
    T ≤ K * inputLen ![(-5 : ℤ)] := by
  obtain ⟨K, h⟩ := program_runs !![(1 : ℤ), -1]
  exact ⟨K, fun ω => by obtain ⟨u, T, h1, -, h2⟩ := h ![-5] ω; exact ⟨u, T, h1, h2⟩⟩

end LinearFiber.EffectiveInput.Boundary
