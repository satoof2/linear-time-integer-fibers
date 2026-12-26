module

public import LinearFiber.Arithmetic
public import LinearFiber.Partition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-time deterministic preparation of the box representation

Implements the box-partition construction of `LinearFiber.Partition` as a deterministic bit
program in the machine model of `LinearFiber.Cost`, built from the fixed-coefficient stages of
`LinearFiber.Arithmetic`.

For a fixed integer matrix `E : Matrix (Fin k) (Fin m) ℤ` and any right-hand side `h : Fin k → ℤ`
with bounded real relaxation `relax E h`:

* **Vertex enumeration and coordinate maxima**: at each node of the branching tree, every basis
  candidate `T g` is evaluated in cleared integer form over a common vertex denominator `D_V`
  depending only on `E`, tested for equality and nonnegativity, and aggregated into the coordinate
  maxima `D_V * M_i`.
* **Sorting and branching**: the `m` coordinate maxima are sorted by insertion sort in finite
  control (matching `Order.order`), the selected free coordinates are checked against
  `K = Partition.uniformThreshold E`, and any short coordinate is split over `0, …, ⌊M_j⌋₊`.
* **Admissible residues and box storage**: at each terminal leaf, the recovery offsets
  `P.baseNum *ᵥ g` are reduced modulo `P.den`, checked for an admissible residue (matching
  `Partition.leafHasResidue`), and if retained, the widths `⌊M_{sel t}⌋₊ + 1`, offsets, and fixed
  shape tag are written to a unique slot of the tape.
* **Uniform bounds**: every intermediate value, stored width, and stored offset has bit length
  `O_E(inputLen h)`; the total deterministic bit cost from the encoded input `h` is
  `O_E(inputLen h)`; and decoding the final tape recovers `Partition.partitionAffineBoxes E h`
  exactly, with the register signaling nonemptiness of `fiber E h`.
-/

@[expose] public section

open Matrix

namespace LinearFiber

namespace Prepare

open LinearFiber.Cost LinearFiber.Arithmetic
open LinearFiber.Vertices LinearFiber.Order LinearFiber.Branches LinearFiber.Density
  LinearFiber.Residue LinearFiber.Partition

/-! ## Stage combinators, linear time, and track preservation -/

section Combinators

variable {w : ℕ} [NeZero w]

theorem ne_nil_of_marked {cs : List (Cell w)} (h : Marked cs) : cs ≠ [] := by
  obtain ⟨_, _, rfl, _, _⟩ := h
  exact List.cons_ne_nil _ _

theorem one_le_length_of_marked {cs : List (Cell w)} (h : Marked cs) : 1 ≤ cs.length :=
  List.length_pos_of_ne_nil (ne_nil_of_marked h)

/-- A stage preserves tape length and runs in at most `C * cs.length` bit steps on marked tapes. -/
def LinTime (S : Stage w) (C : ℕ) : Prop :=
  ∀ cs, Marked cs → (S.out cs).length = cs.length ∧ S.time cs ≤ C * cs.length

/-- A stage leaves every track satisfying `P` unchanged on marked tapes. -/
def Preserves (S : Stage w) (P : Fin w → Prop) : Prop :=
  ∀ cs, Marked cs → ∀ j, P j → track j (S.out cs) = track j cs

theorem Preserves.num_eq {S : Stage w} {P : Fin w → Prop} (h : Preserves S P)
    {cs : List (Cell w)} (hcs : Marked cs) {j : Fin w} (hj : P j) :
    num j (S.out cs) = num j cs := by
  simp only [num, h cs hcs j hj]

theorem Preserves.mono {S : Stage w} {P Q : Fin w → Prop} (h : Preserves S P)
    (hQP : ∀ j, Q j → P j) : Preserves S Q :=
  fun cs hcs j hj => h cs hcs j (hQP j hj)

theorem LinTime.mono {S : Stage w} {C C' : ℕ} (h : LinTime S C) (hC : C ≤ C') : LinTime S C' :=
  fun cs hcs => ⟨(h cs hcs).1, (h cs hcs).2.trans (Nat.mul_le_mul_right _ hC)⟩

theorem LinTime.seq {A B : Stage w} {C₁ C₂ : ℕ} (hA : LinTime A C₁) (hB : LinTime B C₂) :
    LinTime (A.seq B) (C₁ + C₂) := by
  intro cs hcs
  obtain ⟨hlA, htA⟩ := hA cs hcs
  obtain ⟨hlB, htB⟩ := hB (A.out cs) (A.marked cs hcs)
  refine ⟨hlB.trans hlA, ?_⟩
  show A.time cs + B.time (A.out cs) ≤ (C₁ + C₂) * cs.length
  rw [hlA] at htB
  nlinarith

theorem Preserves.seq {A B : Stage w} {P : Fin w → Prop}
    (hA : Preserves A P) (hB : Preserves B P) : Preserves (A.seq B) P := by
  intro cs hcs j hj
  show track j (B.out (A.out cs)) = track j cs
  rw [hB (A.out cs) (A.marked cs hcs) j hj, hA cs hcs j hj]

/-- Constant-time stage setting the register to `v` without changing the tape. -/
def constBitStage (v : Bool) : Stage w where
  prog := setBit v
  out cs := cs
  bit _ := v
  time _ := 3
  marked _ h := h
  reach cs E _ := reach_setBit v (rest cs E) []

theorem linTime_constBit (v : Bool) : LinTime (constBitStage (w := w) v) 3 := by
  intro cs hcs
  have h1 := one_le_length_of_marked hcs
  exact ⟨rfl, by show 3 ≤ 3 * cs.length; nlinarith⟩

theorem preserves_constBit (v : Bool) (P : Fin w → Prop) :
    Preserves (constBitStage (w := w) v) P :=
  fun _ _ _ _ => rfl

/-- Run `cond`, then branch on its resulting register bit to either `yes` or `no`. -/
def branchStage (cond yes no : Stage w) : Stage w where
  prog := .seq cond.prog (.branch yes.prog no.prog)
  out cs := if cond.bit cs then yes.out (cond.out cs) else no.out (cond.out cs)
  bit cs := if cond.bit cs then yes.bit (cond.out cs) else no.bit (cond.out cs)
  time cs := cond.time cs +
    (if cond.bit cs then yes.time (cond.out cs) else no.time (cond.out cs)) + 1
  marked cs h := by
    split_ifs
    · exact yes.marked _ (cond.marked cs h)
    · exact no.marked _ (cond.marked cs h)
  reach cs E h := by
    intro b ω
    have r₁ := cond.runs h E b ω
    cases hbit : cond.bit cs with
    | true =>
      have r₂ := yes.runs (cond.marked cs h) E true (shiftBits 0 ω)
      have rb : Runs (.branch yes.prog no.prog) ⟨rest (cond.out cs) E, [], true⟩ (shiftBits 0 ω)
          ⟨rest (yes.out (cond.out cs)) E, [], yes.bit (cond.out cs)⟩ 0
          (yes.time (cond.out cs) + 1) :=
        Runs.branch r₂
      refine ⟨⟨rest (yes.out (cond.out cs)) E, [], yes.bit (cond.out cs)⟩, ?_, ?_⟩
      · simp
      · simpa [hbit, Nat.add_assoc] using Runs.seq (by rwa [hbit] at r₁) rb
    | false =>
      have r₂ := no.runs (cond.marked cs h) E false (shiftBits 0 ω)
      have rb : Runs (.branch yes.prog no.prog) ⟨rest (cond.out cs) E, [], false⟩ (shiftBits 0 ω)
          ⟨rest (no.out (cond.out cs)) E, [], no.bit (cond.out cs)⟩ 0
          (no.time (cond.out cs) + 1) :=
        Runs.branch r₂
      refine ⟨⟨rest (no.out (cond.out cs)) E, [], no.bit (cond.out cs)⟩, ?_, ?_⟩
      · simp
      · simpa [hbit, Nat.add_assoc] using Runs.seq (by rwa [hbit] at r₁) rb

theorem LinTime.branch {cond yes no : Stage w} {C₁ C₂ C₃ : ℕ}
    (h₁ : LinTime cond C₁) (h₂ : LinTime yes C₂) (h₃ : LinTime no C₃) :
    LinTime (branchStage cond yes no) (C₁ + max C₂ C₃ + 1) := by
  intro cs hcs
  obtain ⟨hl₁, ht₁⟩ := h₁ cs hcs
  have h1 := one_le_length_of_marked hcs
  cases hbit : cond.bit cs with
  | true =>
    obtain ⟨hl₂, ht₂⟩ := h₂ (cond.out cs) (cond.marked cs hcs)
    rw [hl₁] at ht₂
    refine ⟨by simp [branchStage, hbit, hl₂, hl₁], ?_⟩
    simp only [branchStage, hbit, ↓reduceIte]
    have hm : C₂ ≤ max C₂ C₃ := le_max_left _ _
    nlinarith
  | false =>
    obtain ⟨hl₃, ht₃⟩ := h₃ (cond.out cs) (cond.marked cs hcs)
    rw [hl₁] at ht₃
    refine ⟨by simp [branchStage, hbit, hl₃, hl₁], ?_⟩
    simp only [branchStage, hbit, Bool.false_eq_true, ↓reduceIte]
    have hm : C₃ ≤ max C₂ C₃ := le_max_right _ _
    nlinarith

theorem Preserves.branch {cond yes no : Stage w} {P : Fin w → Prop}
    (h₁ : Preserves cond P) (h₂ : Preserves yes P) (h₃ : Preserves no P) :
    Preserves (branchStage cond yes no) P := by
  intro cs hcs j hj
  simp only [branchStage]
  split_ifs
  · rw [h₂ _ (cond.marked cs hcs) j hj, h₁ cs hcs j hj]
  · rw [h₃ _ (cond.marked cs hcs) j hj, h₁ cs hcs j hj]

/-- Run `S` and negate its resulting register bit. -/
def notStage (S : Stage w) : Stage w :=
  branchStage S (constBitStage false) (constBitStage true)

theorem notStage_out (S : Stage w) (cs : List (Cell w)) : (notStage S).out cs = S.out cs := by
  simp [notStage, branchStage, constBitStage]

theorem notStage_bit (S : Stage w) (cs : List (Cell w)) : (notStage S).bit cs = !(S.bit cs) := by
  cases h : S.bit cs <;> simp [notStage, branchStage, constBitStage, h]

theorem LinTime.not {S : Stage w} {C : ℕ} (h : LinTime S C) : LinTime (notStage S) (C + 4) := by
  have := h.branch (linTime_constBit (w := w) false) (linTime_constBit (w := w) true)
  exact this.mono (by omega)

theorem Preserves.not {S : Stage w} {P : Fin w → Prop} (h : Preserves S P) :
    Preserves (notStage S) P :=
  h.branch (preserves_constBit false P) (preserves_constBit true P)

/-- Run a list of stages in sequence. -/
def seqList : List (Stage w) → Stage w
  | [] => constBitStage true
  | S :: Ss => S.seq (seqList Ss)

theorem seqList_nil_out (cs : List (Cell w)) : (seqList ([] : List (Stage w))).out cs = cs := rfl

theorem seqList_cons_out (S : Stage w) (Ss : List (Stage w)) (cs : List (Cell w)) :
    (seqList (S :: Ss)).out cs = (seqList Ss).out (S.out cs) := rfl

theorem linTime_seqList (Ss : List (Stage w)) (C : ℕ) (h : ∀ S ∈ Ss, LinTime S C) :
    LinTime (seqList Ss) (Ss.length * C + 3) := by
  induction Ss with
  | nil => exact (linTime_constBit (w := w) true).mono (by simp)
  | cons S Ss ih =>
    have hS := h S (by simp)
    have hSs := ih fun S' hS' => h S' (by simp [hS'])
    have := hS.seq hSs
    refine this.mono ?_
    simp only [List.length_cons]
    nlinarith

theorem preserves_seqList (Ss : List (Stage w)) (P : Fin w → Prop)
    (h : ∀ S ∈ Ss, Preserves S P) : Preserves (seqList Ss) P := by
  induction Ss with
  | nil => exact preserves_constBit true P
  | cons S Ss ih =>
    exact (h S (by simp)).seq (ih fun S' hS' => h S' (by simp [hS']))

/-- Short-circuiting conjunction of a list of test stages. -/
def allStage : List (Stage w) → Stage w
  | [] => constBitStage true
  | t :: ts => branchStage t (allStage ts) (constBitStage false)

theorem linTime_allStage (ts : List (Stage w)) (C : ℕ) (h : ∀ t ∈ ts, LinTime t C) :
    LinTime (allStage ts) (ts.length * (C + 1) + 3) := by
  induction ts with
  | nil => exact (linTime_constBit (w := w) true).mono (by simp)
  | cons t ts ih =>
    have ht := h t (by simp)
    have hts := ih fun t' ht' => h t' (by simp [ht'])
    have := ht.branch hts (linTime_constBit (w := w) false)
    refine this.mono ?_
    simp only [List.length_cons]
    have : max (ts.length * (C + 1) + 3) 3 = ts.length * (C + 1) + 3 := max_eq_left (by omega)
    rw [this]
    nlinarith

theorem preserves_allStage (ts : List (Stage w)) (P : Fin w → Prop)
    (h : ∀ t ∈ ts, Preserves t P) : Preserves (allStage ts) P := by
  induction ts with
  | nil => exact preserves_constBit true P
  | cons t ts ih =>
    exact (h t (by simp)).branch (ih fun t' ht' => h t' (by simp [ht'])) (preserves_constBit false P)

/-- If every test in `ts` preserves `Inv` and computes `spec t` on tapes satisfying `Inv`, then
`allStage ts` computes `∀ t ∈ ts, spec t = true`. -/
theorem allStage_bit_of_inv (ts : List (Stage w)) (Inv : List (Cell w) → Prop)
    (spec : Stage w → Bool)
    (hinv : ∀ t ∈ ts, ∀ cs, Marked cs → Inv cs → Inv (t.out cs))
    (hspec : ∀ t ∈ ts, ∀ cs, Marked cs → Inv cs → t.bit cs = spec t)
    {cs : List (Cell w)} (hcs : Marked cs) (hI : Inv cs) :
    (allStage ts).bit cs = decide (∀ t ∈ ts, spec t = true) := by
  induction ts generalizing cs with
  | nil => simp [allStage, constBitStage]
  | cons t ts ih =>
    simp only [allStage, branchStage]
    have ht : t.bit cs = spec t := hspec t (by simp) cs hcs hI
    rw [ht]
    cases hs : spec t with
    | false =>
      simp [constBitStage, hs]
    | true =>
      have hI' : Inv (t.out cs) := hinv t (by simp) cs hcs hI
      have hrec := ih (fun t' ht' => hinv t' (by simp [ht']))
        (fun t' ht' => hspec t' (by simp [ht'])) (t.marked cs hcs) hI'
      simp [hrec, hs]

/-- Linear time bounds for the primitive stages of `LinearFiber.Arithmetic`. -/
theorem linTime_affine (coef : Fin w → ℤ) (d : ℤ) (t : Fin w) (ht : t ≠ 0) :
    LinTime (affineStage coef d t ht) (36 * affBound coef d + 11 * w + 24) :=
  fun cs hcs => ⟨affineStage_length coef d ht cs,
    affineStage_time_le coef d ht (ne_nil_of_marked hcs)⟩

theorem preserves_affine (coef : Fin w → ℤ) (d : ℤ) (t : Fin w) (ht : t ≠ 0) (P : Fin w → Prop)
    (hP : ¬ P t) : Preserves (affineStage coef d t ht) P :=
  fun cs _ _ hj => affineStage_track coef d ht cs (fun e => hP (e ▸ hj))

theorem linTime_divide (a : ℕ) (src t : Fin w) (ht : t ≠ 0) :
    LinTime (divideStage a src t ht) (36 * a + 11 * w + 42) :=
  fun cs hcs => ⟨divideStage_length a src ht cs,
    divideStage_time_le a src ht (ne_nil_of_marked hcs)⟩

theorem preserves_divide {a : ℕ} (ha : 0 < a) (src t : Fin w) (ht : t ≠ 0) (P : Fin w → Prop)
    (hP : ¬ P t) : Preserves (divideStage a src t ht) P :=
  fun _ hcs _ hj => divideStage_track ha src ht (ne_nil_of_marked hcs) (fun e => hP (e ▸ hj))

theorem linTime_floor (coef : Fin w → ℤ) (d : ℤ) (a : ℕ) (t : Fin w) (ht : t ≠ 0) :
    LinTime (floorStage coef d a t ht) (36 * affBound coef d + 36 * a + 22 * w + 66) :=
  fun cs hcs =>
    ⟨(divideStage_length a t ht _).trans (affineStage_length coef d ht cs),
     floorStage_time_le coef d a ht (ne_nil_of_marked hcs)⟩

theorem preserves_floor {a : ℕ} (ha : 0 < a) (coef : Fin w → ℤ) (d : ℤ) (t : Fin w) (ht : t ≠ 0)
    (P : Fin w → Prop) (hP : ¬ P t) : Preserves (floorStage coef d a t ht) P :=
  (preserves_affine coef d t ht P hP).seq (preserves_divide ha t t ht P hP)

theorem linTime_mod (a : ℕ) (src q r : Fin w) (hq : q ≠ 0) (hr : r ≠ 0) :
    LinTime (modStage a src q r hq hr)
      (36 * affBound (subMul src q a) 0 + 36 * a + 22 * w + 66) :=
  fun cs hcs =>
    ⟨(affineStage_length _ 0 hr _).trans (divideStage_length a src hq cs),
     modStage_time_le a src hq hr (ne_nil_of_marked hcs)⟩

theorem preserves_mod {a : ℕ} (ha : 0 < a) (src q r : Fin w) (hq : q ≠ 0) (hr : r ≠ 0)
    (P : Fin w → Prop) (hPq : ¬ P q) (hPr : ¬ P r) :
    Preserves (modStage a src q r hq hr) P :=
  (preserves_divide ha src q hq P hPq).seq (preserves_affine _ 0 r hr P hPr)

theorem linTime_zero (t : Fin w) : LinTime (zeroStage t) (11 * w + 42) :=
  fun cs hcs => ⟨by simp [zeroStage_out], zeroStage_time_le t (ne_nil_of_marked hcs)⟩

theorem preserves_zero (t : Fin w) (P : Fin w → Prop) : Preserves (zeroStage t) P :=
  fun cs _ _ _ => by simp [zeroStage_out]

theorem linTime_neg (coef : Fin w → ℤ) (d : ℤ) (u : Fin w) (hu : u ≠ 0) :
    LinTime (negStage coef d u hu) (36 * affBound coef d + 22 * w + 66) :=
  fun cs hcs => ⟨by simp [negStage, Stage.seq, signStage_out, affineStage_length],
    negStage_time_le coef d hu (ne_nil_of_marked hcs)⟩

theorem preserves_neg (coef : Fin w → ℤ) (d : ℤ) (u : Fin w) (hu : u ≠ 0) (P : Fin w → Prop)
    (hP : ¬ P u) : Preserves (negStage coef d u hu) P := by
  intro cs _ j hj
  simp only [negStage, Stage.seq, signStage_out]
  exact affineStage_track coef d hu cs (fun e => hP (e ▸ hj))

theorem linTime_eqZero (coef : Fin w → ℤ) (d : ℤ) (u : Fin w) (hu : u ≠ 0) :
    LinTime (eqZeroStage coef d u hu) (36 * affBound coef d + 22 * w + 66) :=
  fun cs hcs => ⟨by simp [eqZeroStage, Stage.seq, zeroStage_out, affineStage_length],
    eqZeroStage_time_le coef d hu (ne_nil_of_marked hcs)⟩

theorem preserves_eqZero (coef : Fin w → ℤ) (d : ℤ) (u : Fin w) (hu : u ≠ 0) (P : Fin w → Prop)
    (hP : ¬ P u) : Preserves (eqZeroStage coef d u hu) P := by
  intro cs _ j hj
  simp only [eqZeroStage, Stage.seq, zeroStage_out]
  exact affineStage_track coef d hu cs (fun e => hP (e ▸ hj))

theorem linTime_lt (x y u : Fin w) (hu : u ≠ 0) :
    LinTime (ltStage x y u hu) (36 * affBound (subMul y x 1) 0 + 22 * w + 66) :=
  linTime_neg _ 0 u hu

theorem preserves_lt (x y u : Fin w) (hu : u ≠ 0) (P : Fin w → Prop) (hP : ¬ P u) :
    Preserves (ltStage x y u hu) P :=
  preserves_neg _ 0 u hu P hP

/-- Insertion into a sorted list in finite control, matching `List.orderedInsert`. -/
def insertBranch {α : Type*} (leStage : α → α → Stage w) (a : α) :
    List α → (List α → Stage w) → Stage w
  | [], cont => cont [a]
  | b :: bs, cont =>
      branchStage (leStage a b)
        (cont (a :: b :: bs))
        (insertBranch leStage a bs fun r => cont (b :: r))

/-- Insertion sort in finite control, matching `List.insertionSort`. -/
def sortBranch {α : Type*} (leStage : α → α → Stage w) :
    List α → (List α → Stage w) → Stage w
  | [], cont => cont []
  | a :: l, cont =>
      sortBranch leStage l fun sorted => insertBranch leStage a sorted cont

theorem linTime_insertBranch {α : Type*} (leStage : α → α → Stage w) (a : α) (l : List α)
    (cont : List α → Stage w) (C_cmp C_cont : ℕ)
    (hcmp : ∀ b ∈ l, LinTime (leStage a b) C_cmp)
    (hcont : ∀ r, r.Perm (a :: l) → LinTime (cont r) C_cont) :
    LinTime (insertBranch leStage a l cont) (l.length * (C_cmp + 1) + C_cont) := by
  induction l generalizing cont with
  | nil =>
    simpa [insertBranch] using hcont [a] (List.Perm.refl _)
  | cons b bs ih =>
    have h1 := hcmp b (by simp)
    have h2 := hcont (a :: b :: bs) (List.Perm.refl _)
    have h3 := ih (fun r => cont (b :: r)) (fun b' hb' => hcmp b' (by simp [hb']))
      (fun r hr => hcont (b :: r) ((hr.cons b).trans (List.Perm.swap a b bs)))
    have hb := h1.branch h2 h3
    refine hb.mono ?_
    simp only [List.length_cons]
    have : max C_cont (bs.length * (C_cmp + 1) + C_cont) =
        bs.length * (C_cmp + 1) + C_cont := max_eq_right (by omega)
    rw [this]
    nlinarith

theorem linTime_sortBranch {α : Type*} (leStage : α → α → Stage w) (l : List α)
    (cont : List α → Stage w) (C_cmp C_cont : ℕ)
    (hcmp : ∀ a ∈ l, ∀ b ∈ l, LinTime (leStage a b) C_cmp)
    (hcont : ∀ r, r.Perm l → LinTime (cont r) C_cont) :
    LinTime (sortBranch leStage l cont) (l.length * l.length * (C_cmp + 1) + C_cont) := by
  induction l generalizing cont C_cont with
  | nil => simpa [sortBranch] using hcont [] (List.Perm.refl _)
  | cons a l ih =>
    have hrec := ih (fun sorted => insertBranch leStage a sorted cont)
      (l.length * (C_cmp + 1) + C_cont)
      (fun x hx y hy => hcmp x (by simp [hx]) y (by simp [hy]))
      (fun sorted hperm => by
        have hlen : sorted.length = l.length := hperm.length_eq
        rw [← hlen]
        exact linTime_insertBranch leStage a sorted cont C_cmp C_cont
          (fun b hb => hcmp a (by simp) b (by simp [hperm.subset hb]))
          (fun r hr => hcont r (hr.trans (hperm.cons a))))
    refine hrec.mono ?_
    simp only [List.length_cons]
    nlinarith

theorem preserves_insertBranch {α : Type*} (leStage : α → α → Stage w) (a : α) (l : List α)
    (cont : List α → Stage w) (P : Fin w → Prop)
    (hcmp : ∀ b ∈ l, Preserves (leStage a b) P)
    (hcont : ∀ r, r.Perm (a :: l) → Preserves (cont r) P) :
    Preserves (insertBranch leStage a l cont) P := by
  induction l generalizing cont with
  | nil => exact hcont [a] (List.Perm.refl _)
  | cons b bs ih =>
    exact (hcmp b (by simp)).branch (hcont _ (List.Perm.refl _))
      (ih (fun r => cont (b :: r)) (fun b' hb' => hcmp b' (by simp [hb']))
        (fun r hr => hcont (b :: r) ((hr.cons b).trans (List.Perm.swap a b bs))))

theorem preserves_sortBranch {α : Type*} (leStage : α → α → Stage w) (l : List α)
    (cont : List α → Stage w) (P : Fin w → Prop)
    (hcmp : ∀ a ∈ l, ∀ b ∈ l, Preserves (leStage a b) P)
    (hcont : ∀ r, r.Perm l → Preserves (cont r) P) :
    Preserves (sortBranch leStage l cont) P := by
  induction l generalizing cont with
  | nil => exact hcont [] (List.Perm.refl _)
  | cons a l ih =>
    exact ih (fun sorted => insertBranch leStage a sorted cont)
      (fun x hx y hy => hcmp x (by simp [hx]) y (by simp [hy]))
      (fun sorted hperm => preserves_insertBranch leStage a sorted cont P
        (fun b hb => hcmp a (by simp) b (by simp [hperm.subset hb]))
        (fun r hr => hcont r (hr.trans (hperm.cons a))))

theorem insertBranch_spec {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (leStage : α → α → Stage w) (a : α) (l : List α) (cont : List α → Stage w)
    (Inv : List (Cell w) → Prop) (Q : List (Cell w) → Bool → Prop)
    (hinv : ∀ b ∈ l, ∀ cs, Marked cs → Inv cs → Inv ((leStage a b).out cs))
    (hbit : ∀ b ∈ l, ∀ cs, Marked cs → Inv cs → (leStage a b).bit cs = decide (r a b))
    (hcont : ∀ cs, Marked cs → Inv cs →
      Q ((cont (l.orderedInsert r a)).out cs) ((cont (l.orderedInsert r a)).bit cs))
    {cs : List (Cell w)} (hcs : Marked cs) (hI : Inv cs) :
    Q ((insertBranch leStage a l cont).out cs) ((insertBranch leStage a l cont).bit cs) := by
  induction l generalizing cont cs with
  | nil => simpa [insertBranch, List.orderedInsert_nil] using hcont cs hcs hI
  | cons b bs ih =>
    simp only [insertBranch, branchStage]
    rw [hbit b (by simp) cs hcs hI]
    by_cases hr : r a b
    · simp only [hr, decide_true, ↓reduceIte]
      have heq : (b :: bs).orderedInsert r a = a :: b :: bs := by
        simp [List.orderedInsert_cons, hr]
      rw [← heq]
      exact hcont _ ((leStage a b).marked cs hcs) (hinv b (by simp) cs hcs hI)
    · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte]
      have heq : (b :: bs).orderedInsert r a = b :: bs.orderedInsert r a := by
        simp [List.orderedInsert_cons, hr]
      exact ih (fun res => cont (b :: res))
        (fun b' hb' => hinv b' (by simp [hb']))
        (fun b' hb' => hbit b' (by simp [hb']))
        (fun cs' hcs' hI' => heq ▸ hcont cs' hcs' hI')
        ((leStage a b).marked cs hcs) (hinv b (by simp) cs hcs hI)

theorem sortBranch_spec {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (leStage : α → α → Stage w) (l : List α) (cont : List α → Stage w)
    (Inv : List (Cell w) → Prop) (Q : List (Cell w) → Bool → Prop)
    (hinv : ∀ a ∈ l, ∀ b ∈ l, ∀ cs, Marked cs → Inv cs → Inv ((leStage a b).out cs))
    (hbit : ∀ a ∈ l, ∀ b ∈ l, ∀ cs, Marked cs → Inv cs → (leStage a b).bit cs = decide (r a b))
    (hcont : ∀ cs, Marked cs → Inv cs →
      Q ((cont (l.insertionSort r)).out cs) ((cont (l.insertionSort r)).bit cs))
    {cs : List (Cell w)} (hcs : Marked cs) (hI : Inv cs) :
    Q ((sortBranch leStage l cont).out cs) ((sortBranch leStage l cont).bit cs) := by
  induction l generalizing cont cs with
  | nil => simpa [sortBranch, List.insertionSort_nil] using hcont cs hcs hI
  | cons a l ih =>
    exact ih (fun sorted => insertBranch leStage a sorted cont)
      (fun x hx y hy => hinv x (by simp [hx]) y (by simp [hy]))
      (fun x hx y hy => hbit x (by simp [hx]) y (by simp [hy]))
      (fun cs' hcs' hI' => insertBranch_spec r leStage a (l.insertionSort r) cont Inv Q
        (fun b hb => hinv a (by simp) b (by simp [(List.perm_insertionSort r l).subset hb]))
        (fun b hb => hbit a (by simp) b (by simp [(List.perm_insertionSort r l).subset hb]))
        (fun cs'' hcs'' hI'' => by
          simpa [List.insertionSort_cons] using hcont cs'' hcs'' hI'')
        hcs' hI')
      hcs hI

/-- Scan `l` for the first element passing `pred`, matching `List.find?`. -/
def findFirstBranch {α : Type*} (pred : α → Stage w) :
    (l : List α) → (∀ a ∈ l, Stage w) → Stage w → Stage w
  | [], _, onNone => onNone
  | a :: as, onFound, onNone =>
      branchStage (pred a)
        (onFound a (by simp))
        (findFirstBranch pred as (fun b hb => onFound b (by simp [hb])) onNone)

theorem linTime_findFirstBranch {α : Type*} (pred : α → Stage w) (l : List α)
    (onFound : ∀ a ∈ l, Stage w) (onNone : Stage w) (C_p C_c : ℕ)
    (hp : ∀ a ∈ l, LinTime (pred a) C_p)
    (hf : ∀ a (ha : a ∈ l), LinTime (onFound a ha) C_c)
    (hn : LinTime onNone C_c) :
    LinTime (findFirstBranch pred l onFound onNone) (l.length * (C_p + 1) + C_c) := by
  induction l with
  | nil => simpa [findFirstBranch] using hn
  | cons a as ih =>
    have h1 := hp a (by simp)
    have h2 := hf a (by simp)
    have h3 := ih (fun b hb => onFound b (by simp [hb]))
      (fun b hb => hp b (by simp [hb]))
      (fun b hb => hf b (by simp [hb]))
    have hb := h1.branch h2 h3
    refine hb.mono ?_
    simp only [List.length_cons]
    have : max C_c (as.length * (C_p + 1) + C_c) = as.length * (C_p + 1) + C_c :=
      max_eq_right (by omega)
    rw [this]
    nlinarith

theorem preserves_findFirstBranch {α : Type*} (pred : α → Stage w) (l : List α)
    (onFound : ∀ a ∈ l, Stage w) (onNone : Stage w) (P : Fin w → Prop)
    (hp : ∀ a ∈ l, Preserves (pred a) P)
    (hf : ∀ a (ha : a ∈ l), Preserves (onFound a ha) P)
    (hn : Preserves onNone P) :
    Preserves (findFirstBranch pred l onFound onNone) P := by
  induction l with
  | nil => exact hn
  | cons a as ih =>
    exact (hp a (by simp)).branch (hf a (by simp))
      (ih (fun b hb => onFound b (by simp [hb]))
        (fun b hb => hp b (by simp [hb]))
        (fun b hb => hf b (by simp [hb])))

theorem findFirstBranch_spec {α : Type*} (p : α → Bool) (pred : α → Stage w) (l : List α)
    (onFound : ∀ a ∈ l, Stage w) (onNone : Stage w)
    (Inv : List (Cell w) → Prop) (Q : List (Cell w) → Bool → Prop)
    (hinv : ∀ a ∈ l, ∀ cs, Marked cs → Inv cs → Inv ((pred a).out cs))
    (hbit : ∀ a ∈ l, ∀ cs, Marked cs → Inv cs → (pred a).bit cs = p a)
    (hnone : l.find? p = none → ∀ cs, Marked cs → Inv cs → Q (onNone.out cs) (onNone.bit cs))
    (hfound : ∀ a (ha : a ∈ l), l.find? p = some a → ∀ cs, Marked cs → Inv cs →
      Q ((onFound a ha).out cs) ((onFound a ha).bit cs))
    {cs : List (Cell w)} (hcs : Marked cs) (hI : Inv cs) :
    Q ((findFirstBranch pred l onFound onNone).out cs)
      ((findFirstBranch pred l onFound onNone).bit cs) := by
  induction l generalizing cs with
  | nil => exact hnone rfl cs hcs hI
  | cons a as ih =>
    simp only [findFirstBranch, branchStage]
    rw [hbit a (by simp) cs hcs hI]
    cases hp : p a with
    | true =>
      simp only [↓reduceIte]
      have hfind : (a :: as).find? p = some a := by simp [List.find?, hp]
      exact hfound a (by simp) hfind _ ((pred a).marked cs hcs) (hinv a (by simp) cs hcs hI)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hfind : (a :: as).find? p = as.find? p := by simp [List.find?, hp]
      exact ih (fun b hb => onFound b (by simp [hb]))
        (fun b hb => hinv b (by simp [hb]))
        (fun b hb => hbit b (by simp [hb]))
        (fun h => hnone (hfind.trans h))
        (fun b hb h => hfound b (by simp [hb]) (hfind.trans h))
        ((pred a).marked cs hcs) (hinv a (by simp) cs hcs hI)

/-- Branch over `lo, lo + 1, …, lo + fuel - 1` testing `test t` sequentially until it succeeds,
falling back to `lo + fuel - 1` at the last element. -/
def matchNatFrom (test : ℕ → Stage w) : ℕ → ℕ → (ℕ → Stage w) → Stage w
  | _, 0, cont => cont 0
  | lo, 1, cont => cont lo
  | lo, fuel + 2, cont =>
      branchStage (test lo) (cont lo) (matchNatFrom test (lo + 1) (fuel + 1) cont)

theorem linTime_matchNatFrom (test : ℕ → Stage w) (lo fuel : ℕ) (cont : ℕ → Stage w)
    (C_t C_c : ℕ)
    (ht : ∀ t, lo ≤ t → t < lo + fuel → LinTime (test t) C_t)
    (hc : ∀ t, (fuel = 0 → t = 0) → (0 < fuel → lo ≤ t ∧ t < lo + fuel) → LinTime (cont t) C_c) :
    LinTime (matchNatFrom test lo fuel cont) (fuel * (C_t + 1) + C_c) := by
  induction fuel generalizing lo with
  | zero =>
    simpa [matchNatFrom] using hc 0 (fun _ => rfl) (fun h => absurd h (Nat.lt_irrefl 0))
  | succ n ih =>
    cases n with
    | zero =>
      refine (hc lo (fun h => by omega) (fun _ => ⟨le_rfl, by omega⟩)).mono ?_
      omega
    | succ m =>
      have h1 := ht lo le_rfl (by omega)
      have h2 := hc lo (fun h => by omega) (fun _ => ⟨le_rfl, by omega⟩)
      have h3 := ih (lo + 1) (fun t hlo hhi => ht t (by omega) (by omega))
        (fun t _ hpos => hc t (fun h => by omega) (fun _ => by
          have := hpos (Nat.succ_pos m); omega))
      have hb := h1.branch h2 h3
      refine hb.mono ?_
      have : max C_c ((m + 1) * (C_t + 1) + C_c) = (m + 1) * (C_t + 1) + C_c :=
        max_eq_right (by omega)
      rw [this]
      nlinarith

theorem preserves_matchNatFrom (test : ℕ → Stage w) (lo fuel : ℕ) (cont : ℕ → Stage w)
    (P : Fin w → Prop)
    (ht : ∀ t, lo ≤ t → t < lo + fuel → Preserves (test t) P)
    (hc : ∀ t, (fuel = 0 → t = 0) → (0 < fuel → lo ≤ t ∧ t < lo + fuel) → Preserves (cont t) P) :
    Preserves (matchNatFrom test lo fuel cont) P := by
  induction fuel generalizing lo with
  | zero => exact hc 0 (fun _ => rfl) (fun h => absurd h (Nat.lt_irrefl 0))
  | succ n ih =>
    cases n with
    | zero => exact hc lo (fun h => by omega) (fun _ => ⟨le_rfl, by omega⟩)
    | succ m =>
      exact (ht lo le_rfl (by omega)).branch
        (hc lo (fun h => by omega) (fun _ => ⟨le_rfl, by omega⟩))
        (ih (lo + 1) (fun t hlo hhi => ht t (by omega) (by omega))
          (fun t _ hpos => hc t (fun h => by omega) (fun _ => by
            have := hpos (Nat.succ_pos m); omega)))

/-- If `v ∈ [lo, lo + fuel)` and `test t` returns `true` iff `v ≤ t` (or `v = t`), then
`matchNatFrom test lo fuel cont` executes `cont v`. -/
theorem matchNatFrom_spec (test : ℕ → Stage w) (lo fuel v : ℕ) (cont : ℕ → Stage w)
    (Inv : List (Cell w) → Prop) (Q : List (Cell w) → Bool → Prop)
    (hv_lo : lo ≤ v) (hv_hi : v < lo + fuel)
    (hinv : ∀ t, lo ≤ t → t < lo + fuel → ∀ cs, Marked cs → Inv cs → Inv ((test t).out cs))
    (hbit : ∀ t, lo ≤ t → t < lo + fuel → ∀ cs, Marked cs → Inv cs →
      (test t).bit cs = decide (v ≤ t))
    (hcont : ∀ cs, Marked cs → Inv cs → Q ((cont v).out cs) ((cont v).bit cs))
    {cs : List (Cell w)} (hcs : Marked cs) (hI : Inv cs) :
    Q ((matchNatFrom test lo fuel cont).out cs) ((matchNatFrom test lo fuel cont).bit cs) := by
  induction fuel generalizing lo cs with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hv : v = lo := by omega
      subst hv
      exact hcont cs hcs hI
    | succ m =>
      simp only [matchNatFrom, branchStage]
      rw [hbit lo le_rfl (by omega) cs hcs hI]
      by_cases hle : v ≤ lo
      · have hv : v = lo := by omega
        subst hv
        simp only [le_rfl, decide_true, ↓reduceIte]
        exact hcont _ ((test v).marked cs hcs) (hinv v le_rfl (by omega) cs hcs hI)
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih (lo + 1) (by omega) (by omega)
          (fun t h1 h2 => hinv t (by omega) (by omega))
          (fun t h1 h2 => hbit t (by omega) (by omega))
          ((test lo).marked cs hcs) (hinv lo le_rfl (by omega) cs hcs hI)

/-- Extend the tape by `p` sign-extended cells in constant time. -/
def extendManyStage : ℕ → Stage w
  | 0 => constBitStage false
  | p + 1 => (extendStage : Stage w).seq (extendManyStage p)

theorem extendManyStage_length (p : ℕ) {cs : List (Cell w)} (hcs : Marked cs) :
    ((extendManyStage (w := w) p).out cs).length = cs.length + p := by
  induction p generalizing cs with
  | zero => rfl
  | succ p ih =>
    show ((extendManyStage p).out (extendStage.out cs)).length = _
    rw [ih (extendStage.marked cs hcs), extendStage_length cs (ne_nil_of_marked hcs)]
    omega

theorem extendManyStage_num (p : ℕ) {cs : List (Cell w)} (hcs : Marked cs)
    {j : Fin w} (hj : j ≠ 0) :
    num j ((extendManyStage (w := w) p).out cs) = num j cs := by
  induction p generalizing cs with
  | zero => rfl
  | succ p ih =>
    show num j ((extendManyStage p).out (extendStage.out cs)) = _
    rw [ih (extendStage.marked cs hcs), extendStage_num (ne_nil_of_marked hcs) hj]

theorem extendManyStage_time (p : ℕ) (cs : List (Cell w)) :
    (extendManyStage (w := w) p).time cs = p * (8 * w + 3) + 3 := by
  induction p generalizing cs with
  | zero => simp [extendManyStage, constBitStage]
  | succ p ih =>
    show (extendStage (w := w)).time cs + (extendManyStage p).time (extendStage.out cs) = _
    rw [ih]
    show (8 * w + 3) + (p * (8 * w + 3) + 3) = (p + 1) * (8 * w + 3) + 3
    ring

end Combinators

/-! ## Track layout -/

section Layout

/-- Named parallel tracks for preparing the box partition of an `E : Matrix (Fin k) (Fin m) ℤ`
with kernel dimension `d₀` and at most `s` box slots. -/
inductive Track (k m d₀ s : ℕ) where
  | mark
  | rhs (i : Fin k)
  | found
  | nonempty
  | maxC (j : Fin m)
  | scr0
  | scr1
  | scr2
  | boxTag (idx : Fin s)
  | boxWid (idx : Fin s) (t : Fin d₀)
  | boxOff (idx : Fin s) (i : Fin m)
  deriving DecidableEq

/-- Total number of parallel tracks. -/
def numTracks (k m d₀ s : ℕ) : ℕ :=
  1 + k + 2 + m + 3 + s * (1 + d₀ + m)

instance (k m d₀ s : ℕ) : NeZero (numTracks k m d₀ s) :=
  ⟨by unfold numTracks; omega⟩

/-- Concrete index of each named track in `Fin (numTracks k m d₀ s)`, with `mark ↦ 0`. -/
def trackIdx {k m d₀ s : ℕ} : Track k m d₀ s → Fin (numTracks k m d₀ s)
  | .mark => ⟨0, by unfold numTracks; omega⟩
  | .rhs i => ⟨1 + i.val, by unfold numTracks; omega⟩
  | .found => ⟨1 + k, by unfold numTracks; omega⟩
  | .nonempty => ⟨1 + k + 1, by unfold numTracks; omega⟩
  | .maxC j => ⟨1 + k + 2 + j.val, by unfold numTracks; omega⟩
  | .scr0 => ⟨1 + k + 2 + m, by unfold numTracks; omega⟩
  | .scr1 => ⟨1 + k + 2 + m + 1, by unfold numTracks; omega⟩
  | .scr2 => ⟨1 + k + 2 + m + 2, by unfold numTracks; omega⟩
  | .boxTag idx =>
      ⟨1 + k + 2 + m + 3 + idx.val * (1 + d₀ + m), by
        unfold numTracks
        have h : idx.val + 1 ≤ s := idx.isLt
        nlinarith⟩
  | .boxWid idx t =>
      ⟨1 + k + 2 + m + 3 + idx.val * (1 + d₀ + m) + 1 + t.val, by
        unfold numTracks
        have h : idx.val + 1 ≤ s := idx.isLt
        have ht : t.val < d₀ := t.isLt
        nlinarith⟩
  | .boxOff idx i =>
      ⟨1 + k + 2 + m + 3 + idx.val * (1 + d₀ + m) + 1 + d₀ + i.val, by
        unfold numTracks
        have h : idx.val + 1 ≤ s := idx.isLt
        have hi : i.val < m := i.isLt
        nlinarith⟩

theorem trackIdx_mark {k m d₀ s : ℕ} : trackIdx (Track.mark : Track k m d₀ s) = 0 := rfl

private theorem slot_div_mod {stride idx₁ idx₂ o₁ o₂ : ℕ}
    (ho₁ : o₁ < stride) (ho₂ : o₂ < stride)
    (heq : idx₁ * stride + o₁ = idx₂ * stride + o₂) : idx₁ = idx₂ ∧ o₁ = o₂ := by
  have hs : 0 < stride := lt_of_le_of_lt (Nat.zero_le _) ho₁
  have h1 : (idx₁ * stride + o₁) / stride = idx₁ := by
    rw [Nat.mul_comm idx₁ stride, Nat.mul_add_div hs, Nat.div_eq_of_lt ho₁, add_zero]
  have h2 : (idx₂ * stride + o₂) / stride = idx₂ := by
    rw [Nat.mul_comm idx₂ stride, Nat.mul_add_div hs, Nat.div_eq_of_lt ho₂, add_zero]
  have hidx : idx₁ = idx₂ := by rw [← h1, heq, h2]
  subst hidx
  exact ⟨rfl, by omega⟩

private def slotPair {k m d₀ s : ℕ} : Track k m d₀ s → Option (ℕ × ℕ)
  | .boxTag idx => some (idx.val, 0)
  | .boxWid idx t => some (idx.val, 1 + t.val)
  | .boxOff idx i => some (idx.val, 1 + d₀ + i.val)
  | _ => none

private theorem trackIdx_lt_of_slotPair_none {k m d₀ s : ℕ} {t : Track k m d₀ s}
    (h : slotPair t = none) : (trackIdx t).val < 1 + k + 2 + m + 3 := by
  cases t with
  | mark | rhs _ | found | nonempty | maxC _ | scr0 | scr1 | scr2 =>
    simp only [trackIdx]; omega
  | boxTag _ | boxWid _ _ | boxOff _ _ => simp [slotPair] at h

private theorem trackIdx_eq_of_slotPair {k m d₀ s : ℕ} {t : Track k m d₀ s} {idx o : ℕ}
    (h : slotPair t = some (idx, o)) :
    (trackIdx t).val = 1 + k + 2 + m + 3 + (idx * (1 + d₀ + m) + o) ∧ o < 1 + d₀ + m := by
  cases t with
  | boxTag a =>
    simp only [slotPair, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp [trackIdx], by omega⟩
  | boxWid a b =>
    simp only [slotPair, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp [trackIdx]; omega, by have := b.isLt; omega⟩
  | boxOff a b =>
    simp only [slotPair, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp [trackIdx]; omega, by have := b.isLt; omega⟩
  | _ => simp [slotPair] at h

private theorem eq_of_slotPair_eq {k m d₀ s : ℕ} {a b : Track k m d₀ s} {idx o : ℕ}
    (ha : slotPair a = some (idx, o)) (hb : slotPair b = some (idx, o)) : a = b := by
  cases a with
  | boxTag idx₁ =>
    simp only [slotPair, Option.some.injEq, Prod.mk.injEq] at ha
    cases b with
    | boxTag idx₂ =>
      simp only [slotPair, Option.some.injEq, Prod.mk.injEq] at hb
      exact congrArg Track.boxTag (Fin.ext (by omega))
    | boxWid _ _ => simp only [slotPair, Option.some.injEq, Prod.mk.injEq] at hb; omega
    | boxOff _ _ => simp only [slotPair, Option.some.injEq, Prod.mk.injEq] at hb; omega
    | _ => simp [slotPair] at hb
  | boxWid idx₁ t₁ =>
    simp only [slotPair, Option.some.injEq, Prod.mk.injEq] at ha
    cases b with
    | boxTag _ => simp only [slotPair, Option.some.injEq, Prod.mk.injEq] at hb; omega
    | boxWid idx₂ t₂ =>
      simp only [slotPair, Option.some.injEq, Prod.mk.injEq] at hb
      have h1 : idx₁ = idx₂ := Fin.ext (by omega)
      have h2 : t₁ = t₂ := Fin.ext (by omega)
      subst h1 h2; rfl
    | boxOff _ _ =>
      simp only [slotPair, Option.some.injEq, Prod.mk.injEq] at hb
      have := t₁.isLt; omega
    | _ => simp [slotPair] at hb
  | boxOff idx₁ i₁ =>
    simp only [slotPair, Option.some.injEq, Prod.mk.injEq] at ha
    cases b with
    | boxTag _ => simp only [slotPair, Option.some.injEq, Prod.mk.injEq] at hb; omega
    | boxWid _ t₂ =>
      simp only [slotPair, Option.some.injEq, Prod.mk.injEq] at hb
      have := t₂.isLt; omega
    | boxOff idx₂ i₂ =>
      simp only [slotPair, Option.some.injEq, Prod.mk.injEq] at hb
      have h1 : idx₁ = idx₂ := Fin.ext (by omega)
      have h2 : i₁ = i₂ := Fin.ext (by omega)
      subst h1 h2; rfl
    | _ => simp [slotPair] at hb
  | _ => simp [slotPair] at ha

theorem trackIdx_injective {k m d₀ s : ℕ} : Function.Injective (@trackIdx k m d₀ s) := by
  intro a b h
  have hv := congrArg Fin.val h
  cases ha : slotPair a with
  | none =>
    cases hb : slotPair b with
    | none =>
      cases a <;> cases b <;> simp only [slotPair] at ha hb
      all_goals first
        | (simp at ha)
        | (simp at hb)
        | (simp only [trackIdx] at hv;
           first | rfl | (exfalso; omega) | (congr 1; exact Fin.ext (by omega)))
    | some pb =>
      rcases pb with ⟨idx₂, o₂⟩
      have h1 := trackIdx_lt_of_slotPair_none ha
      obtain ⟨h2, _⟩ := trackIdx_eq_of_slotPair hb
      omega
  | some pa =>
    rcases pa with ⟨idx₁, o₁⟩
    cases hb : slotPair b with
    | none =>
      obtain ⟨h1, _⟩ := trackIdx_eq_of_slotPair ha
      have h2 := trackIdx_lt_of_slotPair_none hb
      omega
    | some pb =>
      rcases pb with ⟨idx₂, o₂⟩
      obtain ⟨hva, hoa⟩ := trackIdx_eq_of_slotPair ha
      obtain ⟨hvb, hob⟩ := trackIdx_eq_of_slotPair hb
      have hmul : idx₁ * (1 + d₀ + m) + o₁ = idx₂ * (1 + d₀ + m) + o₂ := by omega
      obtain ⟨rfl, rfl⟩ := slot_div_mod hoa hob hmul
      exact eq_of_slotPair_eq ha hb

theorem trackIdx_ne_zero {k m d₀ s : ℕ} {t : Track k m d₀ s} (ht : t ≠ .mark) :
    trackIdx t ≠ 0 :=
  fun h => ht (trackIdx_injective (h.trans trackIdx_mark.symm))

/-- Initial tape of `n` cells holding `h : Fin k → ℤ` on the `rhs` tracks and `0` elsewhere. -/
def initTape (k m d₀ s n : ℕ) (h : Fin k → ℤ) : List (Cell (numTracks k m d₀ s)) :=
  List.ofFn fun i : Fin n => fun tr =>
    if tr = 0 then decide (i.val = 0)
    else if hlt : tr.val - 1 < k then (tcBits n (h ⟨tr.val - 1, hlt⟩)).getD i false
    else false

theorem length_initTape (k m d₀ s n : ℕ) (h : Fin k → ℤ) :
    (initTape k m d₀ s n h).length = n :=
  List.length_ofFn

theorem marked_initTape (k m d₀ s : ℕ) {n : ℕ} (hn : 0 < n) (h : Fin k → ℤ) :
    Marked (initTape k m d₀ s n h) := by
  obtain ⟨n, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  refine ⟨_, _, List.ofFn_succ, by simp, fun c hc => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
  simp

theorem track_initTape_rhs (k m d₀ s n : ℕ) (h : Fin k → ℤ) (r : Fin k) :
    track (trackIdx (Track.rhs r : Track k m d₀ s)) (initTape k m d₀ s n h) = tcBits n (h r) := by
  apply List.ext_getElem (by simp [initTape, track])
  intro i h₁ h₂
  have hne : (trackIdx (Track.rhs r : Track k m d₀ s)) ≠ 0 := trackIdx_ne_zero (by simp)
  simp only [track, initTape, List.getElem_map, List.getElem_ofFn, hne, ↓reduceIte]
  simp only [trackIdx, Nat.add_sub_cancel_left, r.isLt, ↓reduceDIte, Fin.eta,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]

theorem num_initTape_rhs (k m d₀ s : ℕ) {n : ℕ} (hn : 0 < n) (h : Fin k → ℤ) (r : Fin k)
    (hR : InRange n (h r)) :
    num (trackIdx (Track.rhs r : Track k m d₀ s)) (initTape k m d₀ s n h) = h r := by
  rw [num, track_initTape_rhs, sval_tcBits hn hR]

/-- Coefficient vector on `numTracks k m d₀ s` reading a linear combination of the `rhs` tracks. -/
def rhsCoef {k m d₀ s : ℕ} (c : Fin k → ℤ) : Fin (numTracks k m d₀ s) → ℤ :=
  fun tr =>
    if tr = 0 then 0
    else if hlt : tr.val - 1 < k then c ⟨tr.val - 1, hlt⟩
    else 0

theorem affVal_rhsCoef {k m d₀ s : ℕ} (c : Fin k → ℤ) (d : ℤ)
    (cs : List (Cell (numTracks k m d₀ s))) (h : Fin k → ℤ)
    (hh : ∀ r : Fin k, num (trackIdx (Track.rhs r : Track k m d₀ s)) cs = h r) :
    affVal (rhsCoef c) d cs = d + ∑ r : Fin k, c r * h r := by
  unfold affVal
  congr 1
  have hsupp : ∀ tr : Fin (numTracks k m d₀ s),
      tr ∉ Finset.univ.image (fun r : Fin k => trackIdx (Track.rhs r : Track k m d₀ s)) →
      rhsCoef c tr * num tr cs = 0 := by
    intro tr htr
    unfold rhsCoef
    split_ifs with h0 hlt
    · simp
    · exfalso
      apply htr
      refine Finset.mem_image.2 ⟨⟨tr.val - 1, hlt⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      have hpos : 0 < tr.val := Nat.pos_of_ne_zero fun e => h0 (Fin.ext e)
      simp only [trackIdx]
      omega
    · simp
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun tr _ htr => hsupp tr htr)]
  rw [Finset.sum_image (fun a _ b _ hab => Track.rhs.inj (trackIdx_injective hab))]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hne : trackIdx (Track.rhs r : Track k m d₀ s) ≠ 0 := trackIdx_ne_zero (by simp)
  rw [hh r]
  simp only [rhsCoef, hne, ↓reduceIte]
  simp only [trackIdx, Nat.add_sub_cancel_left, r.isLt, ↓reduceDIte, Fin.eta]

end Layout

/-! ## Fixed rational clearing, shape table, and uniform headroom -/

section FixedData

variable {k m : ℕ}

/-- Number of parallel tracks used by the preparation procedure for `E`. -/
noncomputable abbrev W (E : Matrix (Fin k) (Fin m) ℤ) : ℕ :=
  numTracks k m (kernelDim E) (maxBoxCount E)

/-- Common positive integer denominator for all rational vertex maps across all appearing matrices
`augMat E S` and all column subsets `B`. -/
noncomputable def vertexDen (E : Matrix (Fin k) (Fin m) ℤ) : ℕ :=
  ∏ S : Finset (Fin m), ∏ B : Finset (Fin m), ∏ i : Fin m, ∏ r : Fin (k + m),
    (vertexMap ℚ (augMat E S) B i r).den

theorem vertexDen_pos (E : Matrix (Fin k) (Fin m) ℤ) : 0 < vertexDen E :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ =>
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _

theorem vertexMap_den_dvd (E : Matrix (Fin k) (Fin m) ℤ) (S B : Finset (Fin m))
    (i : Fin m) (r : Fin (k + m)) :
    (vertexMap ℚ (augMat E S) B i r).den ∣ vertexDen E := by
  have h1 : (vertexMap ℚ (augMat E S) B i r).den ∣
      ∏ r' : Fin (k + m), (vertexMap ℚ (augMat E S) B i r').den :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
  have h2 : (∏ r' : Fin (k + m), (vertexMap ℚ (augMat E S) B i r').den) ∣
      ∏ i' : Fin m, ∏ r' : Fin (k + m), (vertexMap ℚ (augMat E S) B i' r').den :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have h3 : (∏ i' : Fin m, ∏ r' : Fin (k + m), (vertexMap ℚ (augMat E S) B i' r').den) ∣
      ∏ B' : Finset (Fin m), ∏ i' : Fin m, ∏ r' : Fin (k + m),
        (vertexMap ℚ (augMat E S) B' i' r').den :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ B)
  have h4 : (∏ B' : Finset (Fin m), ∏ i' : Fin m, ∏ r' : Fin (k + m),
        (vertexMap ℚ (augMat E S) B' i' r').den) ∣ vertexDen E :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ S)
  exact h1.trans (h2.trans (h3.trans h4))

/-- Cleared integer vertex matrix `D_V * T` for appearing matrix `augMat E S` and basis `B`. -/
noncomputable def vertexNum (E : Matrix (Fin k) (Fin m) ℤ) (S B : Finset (Fin m)) :
    Matrix (Fin m) (Fin (k + m)) ℤ :=
  fun i r =>
    ((vertexDen E / (vertexMap ℚ (augMat E S) B i r).den : ℕ) : ℤ) *
      (vertexMap ℚ (augMat E S) B i r).num

theorem map_vertexNum (E : Matrix (Fin k) (Fin m) ℤ) (S B : Finset (Fin m)) :
    (vertexNum E S B).map (Int.cast : ℤ → ℚ) =
      (vertexDen E : ℚ) • vertexMap ℚ (augMat E S) B := by
  ext i r
  exact cast_div_den_mul_num (vertexMap_den_dvd E S B i r)

theorem cast_vertexNum_mulVec (E : Matrix (Fin k) (Fin m) ℤ) (n : Node m) (B : Finset (Fin m))
    (h : Fin k → ℤ) (i : Fin m) :
    ((vertexNum E n.fixed B *ᵥ n.rhs h) i : ℚ) =
      (vertexDen E : ℚ) * cand ℚ (n.mat E) (n.rhs h) B i := by
  have h1 := congrFun (cast_mulVec (vertexNum E n.fixed B) (n.rhs h)) i
  rw [map_vertexNum, smul_mulVec] at h1
  exact h1

/-- Cleared integer residual matrix `G * (D_V * T) - D_V * I` for testing `G (T g) = g`. -/
noncomputable def resMat (E : Matrix (Fin k) (Fin m) ℤ) (S B : Finset (Fin m)) :
    Matrix (Fin (k + m)) (Fin (k + m)) ℤ :=
  augMat E S * vertexNum E S B - (vertexDen E : ℤ) • (1 : Matrix (Fin (k + m)) (Fin (k + m)) ℤ)

theorem cast_resMat_mulVec (E : Matrix (Fin k) (Fin m) ℤ) (n : Node m) (B : Finset (Fin m))
    (h : Fin k → ℤ) (r : Fin (k + m)) :
    ((resMat E n.fixed B *ᵥ n.rhs h) r : ℚ) =
      (vertexDen E : ℚ) *
        ((cmat ℚ (n.mat E) *ᵥ cand ℚ (n.mat E) (n.rhs h) B) r - cvec ℚ (n.rhs h) r) := by
  have h1 := congrFun (cast_mulVec (resMat E n.fixed B) (n.rhs h)) r
  have hmap : (resMat E n.fixed B).map (Int.cast : ℤ → ℚ) =
      (vertexDen E : ℚ) • (cmat ℚ (n.mat E) * vertexMap ℚ (n.mat E) B - 1) := by
    ext a b
    have hvn := fun x => congrFun (congrFun (map_vertexNum E n.fixed B) x) b
    simp only [resMat, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      cmat, Node.mat]
    have hsum : ∑ x : Fin m, (augMat E n.fixed a x : ℚ) * (vertexNum E n.fixed B x b : ℚ) =
        (vertexDen E : ℚ) * ∑ x : Fin m, (augMat E n.fixed a x : ℚ) *
          vertexMap ℚ (augMat E n.fixed) B x b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : (vertexNum E n.fixed B x b : ℚ) =
          (vertexDen E : ℚ) * vertexMap ℚ (augMat E n.fixed) B x b := by
        simpa [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] using hvn x
      rw [hx]; ring
    rw [hsum]
    split_ifs
    · simp; ring
    · simp
  rw [hmap, smul_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec] at h1
  exact h1

/-- Integer characterization of feasibility of candidate `B` at node `n`. -/
theorem cand_mem_poly_iff (E : Matrix (Fin k) (Fin m) ℤ) (n : Node m) (B : Finset (Fin m))
    (h : Fin k → ℤ) :
    cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h) ↔
      (∀ r : Fin (k + m), (resMat E n.fixed B *ᵥ n.rhs h) r = 0) ∧
      (∀ i : Fin m, 0 ≤ (vertexNum E n.fixed B *ᵥ n.rhs h) i) := by
  have hD : (0 : ℚ) < vertexDen E := by exact_mod_cast vertexDen_pos E
  rw [mem_poly]
  constructor
  · rintro ⟨heq, hnn⟩
    refine ⟨fun r => ?_, fun i => ?_⟩
    · have hq := cast_resMat_mulVec E n B h r
      rw [heq, sub_self, mul_zero] at hq
      exact_mod_cast hq
    · have hq := cast_vertexNum_mulVec E n B h i
      have : (0 : ℚ) ≤ ((vertexNum E n.fixed B *ᵥ n.rhs h) i : ℚ) := by
        rw [hq]; exact mul_nonneg hD.le (hnn i)
      exact_mod_cast this
  · rintro ⟨hres, hnn⟩
    refine ⟨funext fun r => ?_, fun i => ?_⟩
    · have hq := cast_resMat_mulVec E n B h r
      rw [hres r, Int.cast_zero] at hq
      have h0 : (cmat ℚ (n.mat E) *ᵥ cand ℚ (n.mat E) (n.rhs h) B) r - cvec ℚ (n.rhs h) r = 0 :=
        (mul_eq_zero.1 hq.symm).resolve_left hD.ne'
      linarith
    · have hq := cast_vertexNum_mulVec E n B h i
      have h0 : (0 : ℚ) ≤ (vertexDen E : ℚ) * cand ℚ (n.mat E) (n.rhs h) B i := by
        rw [← hq]; exact_mod_cast hnn i
      exact nonneg_of_mul_nonneg_right h0 hD

/-- Decompose row `i` of `M *ᵥ n.rhs h` into its linear part on `h` and its fixed constant. -/
def augCoef {p : ℕ} (M : Matrix (Fin p) (Fin (k + m)) ℤ) (i : Fin p) : Fin k → ℤ :=
  fun r => M i (Fin.castAdd m r)

def augConst {p : ℕ} (M : Matrix (Fin p) (Fin (k + m)) ℤ) (n : Node m) (i : Fin p) : ℤ :=
  ∑ j : Fin m, M i (Fin.natAdd k j) * (if j ∈ n.fixed then (n.val j : ℤ) else 0)

theorem mulVec_augRhs {p : ℕ} (M : Matrix (Fin p) (Fin (k + m)) ℤ) (n : Node m)
    (h : Fin k → ℤ) (i : Fin p) :
    (M *ᵥ n.rhs h) i = augConst M n i + ∑ r : Fin k, augCoef M i r * h r := by
  simp only [mulVec, dotProduct, Fin.sum_univ_add, augCoef, augConst, Node.rhs, augRhs_castAdd,
    augRhs_natAdd]
  ring

theorem affVal_aug {p d₀ s : ℕ} (M : Matrix (Fin p) (Fin (k + m)) ℤ) (n : Node m) (i : Fin p)
    (cs : List (Cell (numTracks k m d₀ s))) (h : Fin k → ℤ)
    (hh : ∀ r : Fin k, num (trackIdx (Track.rhs r : Track k m d₀ s)) cs = h r) :
    affVal (rhsCoef (augCoef M i)) (augConst M n i) cs = (M *ᵥ n.rhs h) i := by
  rw [affVal_rhsCoef _ _ cs h hh, mulVec_augRhs]

/-- Fixed finite enumeration of all pairs `(S, l)` of a fixed-coordinate set and a coordinate
order permutation. -/
def shapeList (m : ℕ) : List (Finset (Fin m) × List (Fin m)) :=
  ((List.sublists (List.finRange m)).map List.toFinset).flatMap fun S =>
    (List.finRange m).permutations.map fun l => (S, l)

theorem mem_shapeList {m : ℕ} (S : Finset (Fin m)) {l : List (Fin m)}
    (hl : l.Perm (List.finRange m)) : (S, l) ∈ shapeList m := by
  rw [shapeList, List.mem_flatMap]
  refine ⟨S, ?_, ?_⟩
  · rw [List.mem_map]
    refine ⟨(List.finRange m).filter (· ∈ S),
      List.mem_sublists.2 (List.filter_sublist), ?_⟩
    ext j
    simp
  · exact List.mem_map.2 ⟨l, List.mem_permutations.2 hl, rfl⟩

/-- Positive 1-based code of `(S, l)` in `shapeList m`. -/
def shapeCode {m : ℕ} (S : Finset (Fin m)) (l : List (Fin m)) : ℕ :=
  (shapeList m).idxOf (S, l) + 1

theorem shapeCode_pos {m : ℕ} (S : Finset (Fin m)) (l : List (Fin m)) :
    0 < shapeCode S l :=
  Nat.succ_pos _

theorem shapeCode_le {m : ℕ} (S : Finset (Fin m)) {l : List (Fin m)}
    (hl : l.Perm (List.finRange m)) : shapeCode S l ≤ (shapeList m).length := by
  unfold shapeCode
  have hlt : (shapeList m).idxOf (S, l) < (shapeList m).length :=
    List.idxOf_lt_length_of_mem (mem_shapeList S hl)
  omega

theorem getElem?_shapeList_shapeCode {m : ℕ} (S : Finset (Fin m)) {l : List (Fin m)}
    (hl : l.Perm (List.finRange m)) :
    (shapeList m)[shapeCode S l - 1]? = some (S, l) := by
  simp only [shapeCode, Nat.add_sub_cancel]
  have hlt : (shapeList m).idxOf (S, l) < (shapeList m).length :=
    List.idxOf_lt_length_of_mem (mem_shapeList S hl)
  rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf]

/-- Maximum `ℓ¹` row norm of an integer matrix. -/
def matRowBound {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) : ℕ :=
  Finset.univ.sup fun i => ∑ j, (M i j).natAbs

theorem row_sum_natAbs_le_matRowBound {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) (i : Fin p) :
    ∑ j, (M i j).natAbs ≤ matRowBound M :=
  Finset.le_sup (f := fun i => ∑ j, (M i j).natAbs) (Finset.mem_univ i)

theorem natAbs_mulVec_augRhs_le {p : ℕ} (M : Matrix (Fin p) (Fin (k + m)) ℤ) (n : Node m)
    (h : Fin k → ℤ) {K : ℕ} (hK : 1 ≤ K) (hn : ∀ j ∈ n.fixed, n.val j < K) (i : Fin p) :
    ((M *ᵥ n.rhs h) i).natAbs ≤ matRowBound M * K * 2 ^ inputLen h := by
  have hrhs : ∀ r : Fin (k + m), (n.rhs h r).natAbs ≤ K * 2 ^ inputLen h := by
    intro r
    refine Fin.addCases (fun r' => ?_) (fun j => ?_) r
    · simp only [Node.rhs, augRhs_castAdd]
      have h1 : (h r').natAbs ≤ 2 ^ inputLen h := le_of_lt (natAbs_lt_two_pow_inputLen h r')
      calc (h r').natAbs ≤ 1 * 2 ^ inputLen h := by simpa using h1
        _ ≤ K * 2 ^ inputLen h := Nat.mul_le_mul_right _ hK
    · simp only [Node.rhs, augRhs_natAdd]
      split_ifs with hj
      · have h1 : n.val j ≤ K := le_of_lt (hn j hj)
        have h2 : 1 ≤ 2 ^ inputLen h := Nat.one_le_pow _ _ (by norm_num)
        simp only [Int.natAbs_natCast]
        calc n.val j ≤ K * 1 := by simpa using h1
          _ ≤ K * 2 ^ inputLen h := Nat.mul_le_mul_left _ h2
      · simp
  calc ((M *ᵥ n.rhs h) i).natAbs
      = (∑ r, M i r * n.rhs h r).natAbs := rfl
    _ ≤ ∑ r, (M i r * n.rhs h r).natAbs := by
        have hsum : |(∑ r, M i r * n.rhs h r : ℤ)| ≤ ∑ r, |M i r * n.rhs h r| :=
          Finset.abs_sum_le_sum_abs _ _
        simp only [Int.abs_eq_natAbs] at hsum
        exact_mod_cast hsum
    _ = ∑ r, (M i r).natAbs * (n.rhs h r).natAbs := by simp [Int.natAbs_mul]
    _ ≤ ∑ r, (M i r).natAbs * (K * 2 ^ inputLen h) :=
        Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left _ (hrhs r)
    _ = (∑ r, (M i r).natAbs) * (K * 2 ^ inputLen h) := (Finset.sum_mul _ _ _).symm
    _ ≤ matRowBound M * (K * 2 ^ inputLen h) :=
        Nat.mul_le_mul_right _ (row_sum_natAbs_le_matRowBound M i)
    _ = matRowBound M * K * 2 ^ inputLen h := by ring

/-- Uniform bound on `matRowBound` across all vertex, residual, and recovery-offset matrices of `E`. -/
noncomputable def maxMatBound (E : Matrix (Fin k) (Fin m) ℤ) : ℕ :=
  max (Finset.univ.sup fun S : Finset (Fin m) =>
        Finset.univ.sup fun B : Finset (Fin m) =>
          max (matRowBound (vertexNum E S B)) (matRowBound (resMat E S B)))
      (Finset.univ.sup fun S : Finset (Fin m) =>
        ((List.finRange m).permutations.map fun l =>
          if hl : ∀ i, i ∈ l then
            matRowBound (recovery (cmat ℚ (augMat E S)) hl).baseNum
          else 0).foldr max 0)

theorem matRowBound_vertexNum_le (E : Matrix (Fin k) (Fin m) ℤ) (S B : Finset (Fin m)) :
    matRowBound (vertexNum E S B) ≤ maxMatBound E := by
  refine le_trans ?_ (le_max_left _ _)
  exact (le_max_left _ _).trans <|
    (Finset.le_sup (f := fun B => max (matRowBound (vertexNum E S B)) (matRowBound (resMat E S B)))
      (Finset.mem_univ B)).trans <|
    Finset.le_sup (f := fun S => Finset.univ.sup fun B =>
      max (matRowBound (vertexNum E S B)) (matRowBound (resMat E S B))) (Finset.mem_univ S)

theorem matRowBound_resMat_le (E : Matrix (Fin k) (Fin m) ℤ) (S B : Finset (Fin m)) :
    matRowBound (resMat E S B) ≤ maxMatBound E := by
  refine le_trans ?_ (le_max_left _ _)
  exact (le_max_right _ _).trans <|
    (Finset.le_sup (f := fun B => max (matRowBound (vertexNum E S B)) (matRowBound (resMat E S B)))
      (Finset.mem_univ B)).trans <|
    Finset.le_sup (f := fun S => Finset.univ.sup fun B =>
      max (matRowBound (vertexNum E S B)) (matRowBound (resMat E S B))) (Finset.mem_univ S)

private theorem le_foldr_max_of_mem {a : ℕ} {l : List ℕ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact le_max_left _ _
    · exact (ih ha').trans (le_max_right _ _)

theorem matRowBound_baseNum_le (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m))
    {l : List (Fin m)} (hl : l.Perm (List.finRange m)) (hall : ∀ i, i ∈ l) :
    matRowBound (recovery (cmat ℚ (augMat E S)) hall).baseNum ≤ maxMatBound E := by
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (Finset.le_sup (f := fun S =>
    ((List.finRange m).permutations.map fun l =>
      if hl : ∀ i, i ∈ l then
        matRowBound (recovery (cmat ℚ (augMat E S)) hl).baseNum
      else 0).foldr max 0) (Finset.mem_univ S))
  refine le_foldr_max_of_mem (List.mem_map.2 ⟨l, List.mem_permutations.2 hl, ?_⟩)
  simp [hall]

/-- Uniform scale constant depending only on `E`. -/
noncomputable def scaleConst (E : Matrix (Fin k) (Fin m) ℤ) : ℕ :=
  2 * maxMatBound E * uniformThreshold E +
    vertexDen E * (uniformThreshold E + 2) +
    uniformDen E + (shapeList m).length + 2

/-- Uniform headroom `pad_E` (number of extra cells beyond `inputLen h`) so that every
intermediate value, offset, and width fits in two's complement without overflow. -/
noncomputable def headroom (E : Matrix (Fin k) (Fin m) ℤ) : ℕ :=
  (scaleConst E).size + 2

theorem two_le_headroom (E : Matrix (Fin k) (Fin m) ℤ) : 2 ≤ headroom E := by
  unfold headroom; omega

theorem scale_mul_two_pow_lt {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ} {n : ℕ}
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

theorem inRange_of_natAbs_lt {n : ℕ} {x : ℤ} (hx : x.natAbs < 2 ^ (n - 1)) : InRange n x := by
  unfold InRange
  have hx' : (x.natAbs : ℤ) < 2 ^ (n - 1) := by exact_mod_cast hx
  rw [← Int.abs_eq_natAbs, abs_lt] at hx'
  exact ⟨hx'.1.le, hx'.2⟩

theorem inRange_of_natAbs_le_scale {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ} {n : ℕ}
    (hn : inputLen h + headroom E ≤ n) {x : ℤ}
    (hx : x.natAbs ≤ scaleConst E * 2 ^ inputLen h) : InRange n x :=
  inRange_of_natAbs_lt (hx.trans_lt (scale_mul_two_pow_lt hn))

theorem intLen_le_of_natAbs_lt {n : ℕ} (hn : 1 ≤ n) {x : ℤ} (hx : x.natAbs < 2 ^ (n - 1)) :
    intLen x ≤ n := by
  have h1 : x.natAbs.size ≤ n - 1 := Nat.size_le.2 hx
  unfold intLen
  omega

/-- Decoding a single slot `idx` from a tape into an optional `AffineBox m`. -/
noncomputable def decodeSlot (E : Matrix (Fin k) (Fin m) ℤ)
    (cs : List (Cell (W E))) (idx : Fin (maxBoxCount E)) : Option (AffineBox m) :=
  let tag := num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) cs
  if tag ≤ 0 then none
  else
    match (shapeList m)[tag.toNat - 1]? with
    | none => none
    | some (S, l) =>
      if hl : ∀ i, i ∈ l then
        let P := recovery (cmat ℚ (augMat E S)) hl
        let sel := select (cmat ℚ (augMat E S)) l
        have hlen : sel.length ≤ kernelDim E := by
          rw [length_select hl]; exact kernelDim_augMat_le E S
        some
          { dim := sel.length
            width := fun t =>
              max 1 (num (trackIdx (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
                Track k m (kernelDim E) (maxBoxCount E))) cs).toNat
            width_pos := fun _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
            den := P.den
            den_pos := P.den_pos
            offset := fun i =>
              num (trackIdx (Track.boxOff idx i :
                Track k m (kernelDim E) (maxBoxCount E))) cs
            linear := P.coefNum }
      else none

/-- Decoding all retained `AffineBox`es from a tape in slot order `0, …, maxBoxCount E - 1`. -/
noncomputable def decodeBoxes (E : Matrix (Fin k) (Fin m) ℤ)
    (cs : List (Cell (W E))) : List (AffineBox m) :=
  (List.finRange (maxBoxCount E)).filterMap (decodeSlot E cs)

theorem decodeSlot_congr (E : Matrix (Fin k) (Fin m) ℤ) {cs cs' : List (Cell (W E))}
    (idx : Fin (maxBoxCount E))
    (htag : num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) cs' =
            num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) cs)
    (hwid : ∀ t : Fin (kernelDim E),
            num (trackIdx (Track.boxWid idx t : Track k m (kernelDim E) (maxBoxCount E))) cs' =
            num (trackIdx (Track.boxWid idx t : Track k m (kernelDim E) (maxBoxCount E))) cs)
    (hoff : ∀ i : Fin m,
            num (trackIdx (Track.boxOff idx i : Track k m (kernelDim E) (maxBoxCount E))) cs' =
            num (trackIdx (Track.boxOff idx i : Track k m (kernelDim E) (maxBoxCount E))) cs) :
    decodeSlot E cs' idx = decodeSlot E cs idx := by
  dsimp only [decodeSlot]
  simp only [htag, hwid, hoff]

theorem decodeSlot_eq_none_of_tag_zero (E : Matrix (Fin k) (Fin m) ℤ)
    {cs : List (Cell (W E))} (idx : Fin (maxBoxCount E))
    (h0 : num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) cs = 0) :
    decodeSlot E cs idx = none := by
  simp [decodeSlot, h0]

end FixedData

/-! ## Preparation stages for a fixed matrix `E` -/

section Stages

variable {k m : ℕ}

/-- Computable list of all bases of `G`. -/
def basesList (G : Matrix (Fin k) (Fin m) ℤ) : List (Finset (Fin m)) :=
  ((List.sublists (List.finRange m)).map List.toFinset).filter fun B =>
    decide ((normalMat ℚ G B).det ≠ 0)

theorem mem_basesList_iff {G : Matrix (Fin k) (Fin m) ℤ} {B : Finset (Fin m)} :
    B ∈ basesList G ↔ B ∈ bases G := by
  simp only [basesList, bases, List.mem_filter, List.mem_map, List.mem_sublists,
    decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro _
  refine ⟨(List.finRange m).filter (· ∈ B), List.filter_sublist, ?_⟩
  ext j; simp

/-- Tracks belonging to slot `idx`. -/
def isSlotTrack {k m d₀ s : ℕ} (idx : Fin s) (tr : Fin (numTracks k m d₀ s)) : Prop :=
  tr = trackIdx (Track.boxTag idx : Track k m d₀ s) ∨
  (∃ t : Fin d₀, tr = trackIdx (Track.boxWid idx t : Track k m d₀ s)) ∨
  (∃ i : Fin m, tr = trackIdx (Track.boxOff idx i : Track k m d₀ s))

/-- Tracks outside the slot interval `[lo, hi)` (plus all `rhs` tracks). -/
def outsideRange {k m d₀ s : ℕ} (lo hi : ℕ) (tr : Fin (numTracks k m d₀ s)) : Prop :=
  (∃ r : Fin k, tr = trackIdx (Track.rhs r : Track k m d₀ s)) ∨
  (∃ idx : Fin s, (idx.val < lo ∨ hi ≤ idx.val) ∧ isSlotTrack idx tr)

/-- Tracks that are `rhs`, `nonempty`, or belong to any box slot. -/
def persistentTrack {k m d₀ s : ℕ} (tr : Fin (numTracks k m d₀ s)) : Prop :=
  (∃ r : Fin k, tr = trackIdx (Track.rhs r : Track k m d₀ s)) ∨
  tr = trackIdx (Track.nonempty : Track k m d₀ s) ∨
  (∃ idx : Fin s, isSlotTrack idx tr)

theorem outsideRange_imp_persistent {k m d₀ s lo hi : ℕ} {tr : Fin (numTracks k m d₀ s)}
    (h : outsideRange lo hi tr) : persistentTrack tr := by
  rcases h with hr | ⟨idx, _, hs⟩
  · exact Or.inl hr
  · exact Or.inr (Or.inr ⟨idx, hs⟩)

theorem outsideRange_mono {k m d₀ s lo hi lo' hi' : ℕ} (hlo : lo ≤ lo') (hhi : hi' ≤ hi)
    {tr : Fin (numTracks k m d₀ s)} (h : outsideRange lo hi tr) : outsideRange lo' hi' tr := by
  rcases h with hr | ⟨idx, hidx, hs⟩
  · exact Or.inl hr
  · exact Or.inr ⟨idx, by omega, hs⟩

private theorem not_persistent_found {k m d₀ s : ℕ} :
    ¬ persistentTrack (trackIdx (Track.found : Track k m d₀ s)) := by
  rintro (⟨_, h⟩ | h | ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩) <;>
    exact absurd (trackIdx_injective h) (by simp)

private theorem not_persistent_maxC {k m d₀ s : ℕ} (j : Fin m) :
    ¬ persistentTrack (trackIdx (Track.maxC j : Track k m d₀ s)) := by
  rintro (⟨_, h⟩ | h | ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩) <;>
    exact absurd (trackIdx_injective h) (by simp)

private theorem not_persistent_scr0 {k m d₀ s : ℕ} :
    ¬ persistentTrack (trackIdx (Track.scr0 : Track k m d₀ s)) := by
  rintro (⟨_, h⟩ | h | ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩) <;>
    exact absurd (trackIdx_injective h) (by simp)

private theorem not_persistent_scr1 {k m d₀ s : ℕ} :
    ¬ persistentTrack (trackIdx (Track.scr1 : Track k m d₀ s)) := by
  rintro (⟨_, h⟩ | h | ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩) <;>
    exact absurd (trackIdx_injective h) (by simp)

private theorem not_persistent_scr2 {k m d₀ s : ℕ} :
    ¬ persistentTrack (trackIdx (Track.scr2 : Track k m d₀ s)) := by
  rintro (⟨_, h⟩ | h | ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩) <;>
    exact absurd (trackIdx_injective h) (by simp)

private theorem not_outsideRange_nonempty {k m d₀ s lo hi : ℕ} :
    ¬ outsideRange lo hi (trackIdx (Track.nonempty : Track k m d₀ s)) := by
  rintro (⟨_, h⟩ | ⟨_, _, h | ⟨_, h⟩ | ⟨_, h⟩⟩) <;>
    exact absurd (trackIdx_injective h) (by simp)

private theorem not_outsideRange_slot {k m d₀ s lo hi : ℕ} {idx : Fin s}
    (hlo : lo ≤ idx.val) (hhi : idx.val < hi) {tr : Fin (numTracks k m d₀ s)}
    (hs : isSlotTrack idx tr) : ¬ outsideRange lo hi tr := by
  rintro (⟨_, hr⟩ | ⟨idx', hidx', hs'⟩)
  · rcases hs with h | ⟨_, h⟩ | ⟨_, h⟩ <;>
      exact absurd (trackIdx_injective (hr.symm.trans h)) (by simp)
  · have heq : idx = idx' := by
      rcases hs with h | ⟨_, h⟩ | ⟨_, h⟩ <;>
      rcases hs' with h' | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
      have hti := trackIdx_injective (h.symm.trans h') <;>
      cases hti <;> rfl
    subst heq; omega

/-- Helper: every `LinTime` family over a finite list has a uniform constant. -/
private theorem exists_uniform_linTime_list {w : ℕ} [NeZero w] {α : Type*}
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

/-- Helper: every `LinTime` family over a finite type has a uniform constant. -/
private theorem exists_uniform_linTime_fin {w : ℕ} [NeZero w] {n : ℕ}
    (f : Fin n → Stage w) (h : ∀ i : Fin n, ∃ C, LinTime (f i) C) :
    ∃ C, ∀ i : Fin n, LinTime (f i) C := by
  obtain ⟨C, hC⟩ := exists_uniform_linTime_list (List.finRange n) f fun i _ => h i
  exact ⟨C, fun i => hC i (List.mem_finRange i)⟩

variable (E : Matrix (Fin k) (Fin m) ℤ)

/-- Test whether candidate `B` at node `n` lies in `poly ℚ (n.mat E) (n.rhs h)`. -/
noncomputable def feasibleCandStage (n : Node m) (B : Finset (Fin m)) : Stage (W E) :=
  allStage
    (((List.finRange (k + m)).map fun r =>
        eqZeroStage (rhsCoef (augCoef (resMat E n.fixed B) r))
          (augConst (resMat E n.fixed B) n r)
          (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx_ne_zero (by simp))) ++
     ((List.finRange m).map fun i =>
        notStage (negStage (rhsCoef (augCoef (vertexNum E n.fixed B) i))
          (augConst (vertexNum E n.fixed B) n i)
          (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx_ne_zero (by simp)))))

theorem preserves_feasibleCandStage (n : Node m) (B : Finset (Fin m)) :
    Preserves (feasibleCandStage E n B)
      (fun tr => tr ≠ trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E))) := by
  refine preserves_allStage _ _ fun t ht => ?_
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at ht
  rcases ht with ⟨r, rfl⟩ | ⟨i, rfl⟩
  · exact preserves_eqZero _ _ _ _ _ (fun h => h rfl)
  · exact (preserves_neg _ _ _ _ _ (fun h => h rfl)).not

theorem linTime_feasibleCandStage (n : Node m) (B : Finset (Fin m)) :
    ∃ C, LinTime (feasibleCandStage E n B) C := by
  unfold feasibleCandStage
  obtain ⟨C, hC⟩ := exists_uniform_linTime_list (w := W E)
    (((List.finRange (k + m)).map fun r =>
        eqZeroStage (rhsCoef (augCoef (resMat E n.fixed B) r))
          (augConst (resMat E n.fixed B) n r)
          (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx_ne_zero (by simp))) ++
     ((List.finRange m).map fun i =>
        notStage (negStage (rhsCoef (augCoef (vertexNum E n.fixed B) i))
          (augConst (vertexNum E n.fixed B) n i)
          (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx_ne_zero (by simp)))))
    id fun t ht => by
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at ht
    rcases ht with ⟨r, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨_, linTime_eqZero _ _ _ _⟩
    · exact ⟨_, (linTime_neg _ _ _ _).not⟩
  exact ⟨_, linTime_allStage _ C hC⟩

/-- If candidate `B` is feasible at node `n`, mark `found := 1` and update `maxC j` with
`max (maxC j) ((vertexNum *ᵥ n.rhs h) j)`. -/
noncomputable def updateCandStage (n : Node m) (B : Finset (Fin m)) : Stage (W E) :=
  branchStage (feasibleCandStage E n B)
    ((affineStage 0 1 (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E)))
        (trackIdx_ne_zero (by simp))).seq
      (seqList ((List.finRange m).map fun j =>
        (affineStage (rhsCoef (augCoef (vertexNum E n.fixed B) j))
            (augConst (vertexNum E n.fixed B) n j)
            (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E)))
            (trackIdx_ne_zero (by simp))).seq
          (branchStage
            (ltStage
              (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E)))
              (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
              (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
              (trackIdx_ne_zero (by simp)))
            (affineStage
              (Pi.single (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E))) 1)
              0 (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
              (trackIdx_ne_zero (by simp)))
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
  obtain ⟨C₂, hC₂⟩ := exists_uniform_linTime_list (w := W E)
    ((List.finRange m).map fun j =>
      (affineStage (rhsCoef (augCoef (vertexNum E n.fixed B) j))
          (augConst (vertexNum E n.fixed B) n j)
          (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx_ne_zero (by simp))).seq
        (branchStage
          (ltStage
            (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E)))
            (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
            (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
            (trackIdx_ne_zero (by simp)))
          (affineStage
            (Pi.single (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E))) 1)
            0 (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
            (trackIdx_ne_zero (by simp)))
          (constBitStage false)))
    id fun S hS => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
    exact ⟨_, (linTime_affine _ _ _ _).seq
      ((linTime_lt _ _ _ _).branch (linTime_affine _ _ _ _) (linTime_constBit false))⟩
  exact ⟨_, hC₁.branch ((linTime_affine _ _ _ _).seq (linTime_seqList _ C₂ hC₂))
    (linTime_constBit false)⟩

/-- Enumerate all bases of `n.mat E`, setting `found` and `maxC j = D_V * maxCoord j`. -/
noncomputable def evalVerticesStage (n : Node m) : Stage (W E) :=
  (affineStage 0 0 (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx_ne_zero (by simp))).seq
    ((seqList ((List.finRange m).map fun j =>
        affineStage 0 0 (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx_ne_zero (by simp)))).seq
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
  obtain ⟨C₁, hC₁⟩ := exists_uniform_linTime_list (w := W E)
    ((List.finRange m).map fun j =>
      affineStage 0 0 (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
        (trackIdx_ne_zero (by simp)))
    id fun S hS => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
    exact ⟨_, linTime_affine _ _ _ _⟩
  obtain ⟨C₂, hC₂⟩ := exists_uniform_linTime_list (w := W E)
    ((basesList (n.mat E)).map (updateCandStage E n))
    id fun S hS => by
    obtain ⟨B, -, rfl⟩ := List.mem_map.1 hS
    exact linTime_updateCandStage E n B
  exact ⟨_, (linTime_affine _ _ _ _).seq
    ((linTime_seqList _ C₁ hC₁).seq (linTime_seqList _ C₂ hC₂))⟩

/-- Lexicographic comparison `toLex (M i, i) ≤ toLex (M j, j)` on tracks `maxC`. -/
noncomputable def leMaxStage (i j : Fin m) : Stage (W E) :=
  if i = j then
    constBitStage true
  else if i < j then
    notStage (ltStage
      (trackIdx (Track.maxC i : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx_ne_zero (by simp)))
  else
    ltStage
      (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx (Track.maxC i : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx_ne_zero (by simp))

theorem preserves_leMaxStage (i j : Fin m) :
    Preserves (leMaxStage E i j)
      (fun tr => tr ≠ trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E))) := by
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
noncomputable def ltKStage (j : Fin m) : Stage (W E) :=
  negStage
    (Pi.single (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) 1)
    (-((vertexDen E * uniformThreshold E : ℕ) : ℤ))
    (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
    (trackIdx_ne_zero (by simp))

theorem preserves_ltKStage (j : Fin m) :
    Preserves (ltKStage E j)
      (fun tr => tr ≠ trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E))) :=
  preserves_neg _ _ _ _ _ (by simp)

theorem linTime_ltKStage (j : Fin m) : ∃ C, LinTime (ltKStage E j) C :=
  ⟨_, linTime_neg _ _ _ _⟩

/-- Test `⌊M j⌋₊ ≤ t` (`num (maxC j) - D_V * (t + 1) < 0`). -/
noncomputable def ltSuccStage (j : Fin m) (t : ℕ) : Stage (W E) :=
  negStage
    (Pi.single (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) 1)
    (-((vertexDen E * (t + 1) : ℕ) : ℤ))
    (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
    (trackIdx_ne_zero (by simp))

theorem preserves_ltSuccStage (j : Fin m) (t : ℕ) :
    Preserves (ltSuccStage E j t)
      (fun tr => tr ≠ trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E))) :=
  preserves_neg _ _ _ _ _ (by simp)

theorem linTime_ltSuccStage (j : Fin m) (t : ℕ) : ∃ C, LinTime (ltSuccStage E j t) C :=
  ⟨_, linTime_neg _ _ _ _⟩

/-- Read `(P.baseNum *ᵥ n.rhs h) i % P.den` for each `i ∈ is` into finite control, updating `acc`,
then continue with `cont`. -/
noncomputable def readRemStage {d : ℕ} {sel : Fin d → Fin m}
    (n : Node m) (P : Recovery (cmat ℚ (n.mat E)) sel) :
    List (Fin m) → (Fin m → ℕ) → ((Fin m → ℕ) → Stage (W E)) → Stage (W E)
  | [], acc, cont => cont acc
  | i :: is, acc, cont =>
      ((affineStage (rhsCoef (augCoef P.baseNum i)) (augConst P.baseNum n i)
          (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx_ne_zero (by simp))).seq
        (modStage P.den
          (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx (Track.scr2 : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx_ne_zero (by simp))
          (trackIdx_ne_zero (by simp)))).seq
        (matchNatFrom
          (fun t => negStage
            (Pi.single (trackIdx (Track.scr2 : Track k m (kernelDim E) (maxBoxCount E))) 1)
            (-((t + 1 : ℕ) : ℤ))
            (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
            (trackIdx_ne_zero (by simp)))
          0 P.den
          fun r => readRemStage n P is (Function.update acc i r) cont)

theorem preserves_readRemStage {d : ℕ} {sel : Fin d → Fin m}
    (n : Node m) (P : Recovery (cmat ℚ (n.mat E)) sel)
    (is : List (Fin m)) (acc : Fin m → ℕ) (cont : (Fin m → ℕ) → Stage (W E))
    (Q : Fin (W E) → Prop)
    (hQ0 : ¬ Q (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E))))
    (hQ1 : ¬ Q (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E))))
    (hQ2 : ¬ Q (trackIdx (Track.scr2 : Track k m (kernelDim E) (maxBoxCount E))))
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
    (is : List (Fin m)) (acc : Fin m → ℕ) (cont : (Fin m → ℕ) → Stage (W E))
    (C_c : ℕ) (hcont : ∀ r, LinTime (cont r) C_c) :
    ∃ C, LinTime (readRemStage E n P is acc cont) C := by
  induction is generalizing acc with
  | nil => exact ⟨C_c, hcont acc⟩
  | cons i is ih =>
    obtain ⟨C_t, hC_t⟩ := exists_uniform_linTime_list (List.range P.den)
      (fun t => negStage
        (Pi.single (trackIdx (Track.scr2 : Track k m (kernelDim E) (maxBoxCount E))) 1)
        (-((t + 1 : ℕ) : ℤ))
        (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
        (trackIdx_ne_zero (by simp)))
      (fun t _ => ⟨_, linTime_neg _ _ _ _⟩)
    obtain ⟨C_r, hC_r⟩ := exists_uniform_linTime_list (List.range (P.den + 1))
      (fun r => readRemStage E n P is (Function.update acc i r) cont)
      (fun r _ => ih (Function.update acc i r))
    have h1 := linTime_affine (w := W E) (rhsCoef (augCoef P.baseNum i)) (augConst P.baseNum n i)
      (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx_ne_zero (by simp))
    have h2 := linTime_mod (w := W E) P.den
      (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx (Track.scr2 : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx_ne_zero (by simp)) (trackIdx_ne_zero (by simp))
    have h3 := linTime_matchNatFrom (w := W E)
      (fun t => negStage
        (Pi.single (trackIdx (Track.scr2 : Track k m (kernelDim E) (maxBoxCount E))) 1)
        (-((t + 1 : ℕ) : ℤ))
        (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
        (trackIdx_ne_zero (by simp)))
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
noncomputable def writeLeafStage (n : Node m) (l : List (Fin m)) (hl : ∀ i, i ∈ l)
    (idx : Fin (maxBoxCount E)) : Stage (W E) :=
  let P := recovery (cmat ℚ (n.mat E)) hl
  let sel := select (cmat ℚ (n.mat E)) l
  have hl' : ∀ i, i ∈ l := hl
  have hlen : sel.length ≤ kernelDim E := by
    dsimp only [sel]
    rw [length_select hl']
    exact kernelDim_augMat_le E n.fixed
  (affineStage 0 (shapeCode n.fixed l : ℤ)
      (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx_ne_zero (by simp))).seq
    ((seqList ((List.finRange sel.length).map fun t =>
        floorStage
          (Pi.single (trackIdx (Track.maxC (sel.get t) :
            Track k m (kernelDim E) (maxBoxCount E))) 1)
          (vertexDen E : ℤ) (vertexDen E)
          (trackIdx (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
            Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx_ne_zero (by simp)))).seq
      ((seqList ((List.finRange m).map fun i =>
          affineStage (rhsCoef (augCoef P.baseNum i)) (augConst P.baseNum n i)
            (trackIdx (Track.boxOff idx i : Track k m (kernelDim E) (maxBoxCount E)))
            (trackIdx_ne_zero (by simp)))).seq
        (affineStage 0 1
          (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx_ne_zero (by simp)))))

theorem preserves_writeLeafStage (n : Node m) (l : List (Fin m)) (hl : ∀ i, i ∈ l)
    (idx : Fin (maxBoxCount E)) {lo hi : ℕ} (hlo : lo ≤ idx.val) (hhi : idx.val < hi) :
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
    (idx : Fin (maxBoxCount E)) : ∃ C, LinTime (writeLeafStage E n l hl idx) C := by
  unfold writeLeafStage
  let P := recovery (cmat ℚ (n.mat E)) hl
  let sel := select (cmat ℚ (n.mat E)) l
  have hl' : ∀ i, i ∈ l := hl
  have hlen : sel.length ≤ kernelDim E := by
    dsimp only [sel]
    rw [length_select hl']
    exact kernelDim_augMat_le E n.fixed
  obtain ⟨C₁, hC₁⟩ := exists_uniform_linTime_list (w := W E)
    ((List.finRange sel.length).map fun t =>
      floorStage
        (Pi.single (trackIdx (Track.maxC (sel.get t) :
          Track k m (kernelDim E) (maxBoxCount E))) 1)
        (vertexDen E : ℤ) (vertexDen E)
        (trackIdx (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
          Track k m (kernelDim E) (maxBoxCount E)))
        (trackIdx_ne_zero (by simp)))
    id fun S hS => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hS
    exact ⟨_, linTime_floor _ _ _ _ _⟩
  obtain ⟨C₂, hC₂⟩ := exists_uniform_linTime_list (w := W E)
    ((List.finRange m).map fun i =>
      affineStage (rhsCoef (augCoef P.baseNum i)) (augConst P.baseNum n i)
        (trackIdx (Track.boxOff idx i : Track k m (kernelDim E) (maxBoxCount E)))
        (trackIdx_ne_zero (by simp)))
    id fun S hS => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hS
    exact ⟨_, linTime_affine _ _ _ _⟩
  exact ⟨_, (linTime_affine _ _ _ _).seq
    ((linTime_seqList _ C₁ hC₁).seq ((linTime_seqList _ C₂ hC₂).seq (linTime_affine _ _ _ _)))⟩

/-- At a terminal leaf `n` with coordinate order `l`, check for an admissible residue modulo
`P.den` and, if one exists, write the box into slot `idx`. -/
noncomputable def leafStage (n : Node m) (l : List (Fin m)) (hl : ∀ i, i ∈ l)
    (idx : Fin (maxBoxCount E)) : Stage (W E) :=
  let P := recovery (cmat ℚ (n.mat E)) hl
  readRemStage E n P (List.finRange m) (fun _ => 0) fun r =>
    if (residues P.den (fun i => (r i : ℤ)) P.coefNum).Nonempty then
      writeLeafStage E n l hl idx
    else
      constBitStage false

theorem preserves_leafStage (n : Node m) (l : List (Fin m)) (hl : ∀ i, i ∈ l)
    (idx : Fin (maxBoxCount E)) {lo hi : ℕ} (hlo : lo ≤ idx.val) (hhi : idx.val < hi) :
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
    (idx : Fin (maxBoxCount E)) : ∃ C, LinTime (leafStage E n l hl idx) C := by
  obtain ⟨C_w, hC_w⟩ := linTime_writeLeafStage E n l hl idx
  refine linTime_readRemStage E n _ _ _ _ (max C_w 3) fun r => ?_
  split_ifs
  · exact hC_w.mono (le_max_left _ _)
  · exact (linTime_constBit false).mono (le_max_right _ _)

/-- Recursive preparation stage for a node `n` of the branching tree, owning the slot interval
`[slot₀, slot₀ + K ^ kernelDim (n.mat E))`. -/
noncomputable def nodeStage (n : Node m) (slot₀ : ℕ)
    (hslot : slot₀ + uniformThreshold E ^ kernelDim (n.mat E) ≤ maxBoxCount E) :
    Stage (W E) :=
  (evalVerticesStage E n).seq
    (branchStage
      (notStage (zeroStage (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E)))))
      (sortBranch (leMaxStage E) (List.finRange m) fun l =>
        if hl : ∀ i, i ∈ l then
          let sel := select (cmat ℚ (n.mat E)) l
          findFirstBranch (ltKStage E) sel
            (fun j hj =>
              matchNatFrom (ltSuccStage E j) 0 (uniformThreshold E) fun u =>
                if hu : u < uniformThreshold E then
                  seqList ((List.range (u + 1)).attach.map fun ⟨t, ht⟩ =>
                    have _hdec : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) :=
                      kernelDim_fix_lt hj t
                    have hdim : kernelDim (augMat E (insert j n.fixed)) + 1 = kernelDim (n.mat E) :=
                      kernelDim_insert_add_one hj
                    have htK : t + 1 ≤ uniformThreshold E := by
                      have := List.mem_range.1 ht; omega
                    have hslot_t : slot₀ + t * uniformThreshold E ^ kernelDim ((n.fix j t).mat E) +
                        uniformThreshold E ^ kernelDim ((n.fix j t).mat E) ≤ maxBoxCount E := by
                      have hpow : uniformThreshold E *
                          uniformThreshold E ^ kernelDim ((n.fix j t).mat E) =
                          uniformThreshold E ^ kernelDim (n.mat E) := by
                        change uniformThreshold E *
                          uniformThreshold E ^ kernelDim (augMat E (insert j n.fixed)) = _
                        rw [← hdim, pow_succ, mul_comm]
                      have hmul : (t + 1) * uniformThreshold E ^ kernelDim ((n.fix j t).mat E) ≤
                          uniformThreshold E *
                            uniformThreshold E ^ kernelDim ((n.fix j t).mat E) :=
                        Nat.mul_le_mul_right _ htK
                      linarith
                    nodeStage (n.fix j t)
                      (slot₀ + t * uniformThreshold E ^ kernelDim ((n.fix j t).mat E)) hslot_t)
                else
                  constBitStage false)
            (have hidx : slot₀ < maxBoxCount E := by
              have h1 : 1 ≤ uniformThreshold E ^ kernelDim (n.mat E) :=
                Nat.one_le_pow _ _ (one_le_uniformThreshold E)
              omega
            leafStage E n l hl ⟨slot₀, hidx⟩)
        else
          constBitStage false)
      (constBitStage false))
termination_by kernelDim (n.mat E)

theorem preserves_nodeStage (n : Node m) (slot₀ : ℕ)
    (hslot : slot₀ + uniformThreshold E ^ kernelDim (n.mat E) ≤ maxBoxCount E) :
    Preserves (nodeStage E n slot₀ hslot)
      (outsideRange slot₀ (slot₀ + uniformThreshold E ^ kernelDim (n.mat E))) := by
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
        have h1 : 1 ≤ uniformThreshold E ^ kernelDim (n.mat E) :=
          Nat.one_le_pow _ _ (one_le_uniformThreshold E)
        show slot₀ < slot₀ + uniformThreshold E ^ kernelDim (n.mat E)
        omega))
    refine preserves_matchNatFrom _ 0 (uniformThreshold E) _ _
      (fun t _ _ => (preserves_ltSuccStage E j t).mono fun _ h e =>
        not_persistent_scr1 (e ▸ outsideRange_imp_persistent h))
      fun u _ _ => ?_
    split_ifs with hu
    · refine preserves_seqList _ _ fun S hS => ?_
      obtain ⟨⟨t, ht⟩, -, rfl⟩ := List.mem_map.1 hS
      have _hdec : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) := kernelDim_fix_lt hj t
      have hdim : kernelDim (augMat E (insert j n.fixed)) + 1 = kernelDim (n.mat E) :=
        kernelDim_insert_add_one hj
      have htK : t + 1 ≤ uniformThreshold E := by
        have := List.mem_range.1 ht; omega
      have hhi : slot₀ + t * uniformThreshold E ^ kernelDim ((n.fix j t).mat E) +
          uniformThreshold E ^ kernelDim ((n.fix j t).mat E) ≤
          slot₀ + uniformThreshold E ^ kernelDim (n.mat E) := by
        have hpow : uniformThreshold E *
            uniformThreshold E ^ kernelDim ((n.fix j t).mat E) =
            uniformThreshold E ^ kernelDim (n.mat E) := by
          change uniformThreshold E *
            uniformThreshold E ^ kernelDim (augMat E (insert j n.fixed)) = _
          rw [← hdim, pow_succ, mul_comm]
        have hmul : (t + 1) * uniformThreshold E ^ kernelDim ((n.fix j t).mat E) ≤
            uniformThreshold E * uniformThreshold E ^ kernelDim ((n.fix j t).mat E) :=
          Nat.mul_le_mul_right _ htK
        linarith
      exact (preserves_nodeStage (n.fix j t) _ _).mono
        (fun _ h => outsideRange_mono (Nat.le_add_right _ _) hhi h)
    · exact preserves_constBit false _
  · exact preserves_constBit false _
termination_by kernelDim (n.mat E)

theorem linTime_nodeStage (n : Node m) (slot₀ : ℕ)
    (hslot : slot₀ + uniformThreshold E ^ kernelDim (n.mat E) ≤ maxBoxCount E) :
    ∃ C, LinTime (nodeStage E n slot₀ hslot) C := by
  rw [nodeStage]
  obtain ⟨C_ev, hC_ev⟩ := linTime_evalVerticesStage E n
  obtain ⟨C_cmp, hC_cmp⟩ := exists_uniform_linTime_list
    ((List.finRange m).flatMap fun a => (List.finRange m).map fun b => (a, b))
    (fun p => leMaxStage E p.1 p.2)
    (fun p _ => linTime_leMaxStage E p.1 p.2)
  have hcont_ex : ∀ l ∈ (List.finRange m).permutations, ∃ C, LinTime (
      if hl : ∀ i, i ∈ l then
        let sel := select (cmat ℚ (n.mat E)) l
        findFirstBranch (ltKStage E) sel
          (fun j hj =>
            matchNatFrom (ltSuccStage E j) 0 (uniformThreshold E) fun u =>
              if hu : u < uniformThreshold E then
                seqList ((List.range (u + 1)).attach.map fun ⟨t, ht⟩ =>
                  have _hdec : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) :=
                    kernelDim_fix_lt hj t
                  have hdim : kernelDim (augMat E (insert j n.fixed)) + 1 = kernelDim (n.mat E) :=
                    kernelDim_insert_add_one hj
                  have htK : t + 1 ≤ uniformThreshold E := by
                    have := List.mem_range.1 ht; omega
                  have hslot_t : slot₀ + t * uniformThreshold E ^ kernelDim ((n.fix j t).mat E) +
                      uniformThreshold E ^ kernelDim ((n.fix j t).mat E) ≤ maxBoxCount E := by
                    have hpow : uniformThreshold E *
                        uniformThreshold E ^ kernelDim ((n.fix j t).mat E) =
                        uniformThreshold E ^ kernelDim (n.mat E) := by
                      change uniformThreshold E *
                        uniformThreshold E ^ kernelDim (augMat E (insert j n.fixed)) = _
                      rw [← hdim, pow_succ, mul_comm]
                    have hmul : (t + 1) * uniformThreshold E ^ kernelDim ((n.fix j t).mat E) ≤
                        uniformThreshold E *
                          uniformThreshold E ^ kernelDim ((n.fix j t).mat E) :=
                      Nat.mul_le_mul_right _ htK
                    linarith
                  nodeStage E (n.fix j t)
                    (slot₀ + t * uniformThreshold E ^ kernelDim ((n.fix j t).mat E)) hslot_t)
              else
                constBitStage false)
          (have hidx : slot₀ < maxBoxCount E := by
            have h1 : 1 ≤ uniformThreshold E ^ kernelDim (n.mat E) :=
              Nat.one_le_pow _ _ (one_le_uniformThreshold E)
            omega
          leafStage E n l hl ⟨slot₀, hidx⟩)
      else
        constBitStage false) C := by
    intro l _
    split_ifs with hl
    · obtain ⟨C_p, hC_p⟩ := exists_uniform_linTime_list (select (cmat ℚ (n.mat E)) l)
        (ltKStage E) (fun j _ => linTime_ltKStage E j)
      obtain ⟨C_leaf, hC_leaf⟩ := linTime_leafStage E n l hl _
      have hf_ex : ∀ j ∈ (select (cmat ℚ (n.mat E)) l).attach, ∃ C, LinTime
          (matchNatFrom (ltSuccStage E j.1) 0 (uniformThreshold E) fun u =>
            if hu : u < uniformThreshold E then
              seqList ((List.range (u + 1)).attach.map fun ⟨t, ht⟩ =>
                have _hdec : kernelDim ((n.fix j.1 t).mat E) < kernelDim (n.mat E) :=
                  kernelDim_fix_lt j.2 t
                have hdim : kernelDim (augMat E (insert j.1 n.fixed)) + 1 = kernelDim (n.mat E) :=
                  kernelDim_insert_add_one j.2
                have htK : t + 1 ≤ uniformThreshold E := by
                  have := List.mem_range.1 ht; omega
                have hslot_t : slot₀ + t * uniformThreshold E ^ kernelDim ((n.fix j.1 t).mat E) +
                    uniformThreshold E ^ kernelDim ((n.fix j.1 t).mat E) ≤ maxBoxCount E := by
                  have hpow : uniformThreshold E *
                      uniformThreshold E ^ kernelDim ((n.fix j.1 t).mat E) =
                      uniformThreshold E ^ kernelDim (n.mat E) := by
                    change uniformThreshold E *
                      uniformThreshold E ^ kernelDim (augMat E (insert j.1 n.fixed)) = _
                    rw [← hdim, pow_succ, mul_comm]
                  have hmul : (t + 1) * uniformThreshold E ^ kernelDim ((n.fix j.1 t).mat E) ≤
                      uniformThreshold E *
                        uniformThreshold E ^ kernelDim ((n.fix j.1 t).mat E) :=
                    Nat.mul_le_mul_right _ htK
                  linarith
                nodeStage E (n.fix j.1 t)
                  (slot₀ + t * uniformThreshold E ^ kernelDim ((n.fix j.1 t).mat E)) hslot_t)
            else
              constBitStage false) C := by
        intro ⟨j, hj⟩ _
        obtain ⟨C_t, hC_t⟩ := exists_uniform_linTime_list (List.range (uniformThreshold E))
          (ltSuccStage E j) (fun t _ => linTime_ltSuccStage E j t)
        have hch_ex : ∀ u ∈ List.range (uniformThreshold E + 1), ∃ C, LinTime
            (if hu : u < uniformThreshold E then
              seqList ((List.range (u + 1)).attach.map fun ⟨t, ht⟩ =>
                have _hdec : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) :=
                  kernelDim_fix_lt hj t
                have hdim : kernelDim (augMat E (insert j n.fixed)) + 1 = kernelDim (n.mat E) :=
                  kernelDim_insert_add_one hj
                have htK : t + 1 ≤ uniformThreshold E := by
                  have := List.mem_range.1 ht; omega
                have hslot_t : slot₀ + t * uniformThreshold E ^ kernelDim ((n.fix j t).mat E) +
                    uniformThreshold E ^ kernelDim ((n.fix j t).mat E) ≤ maxBoxCount E := by
                  have hpow : uniformThreshold E *
                      uniformThreshold E ^ kernelDim ((n.fix j t).mat E) =
                      uniformThreshold E ^ kernelDim (n.mat E) := by
                    change uniformThreshold E *
                      uniformThreshold E ^ kernelDim (augMat E (insert j n.fixed)) = _
                    rw [← hdim, pow_succ, mul_comm]
                  have hmul : (t + 1) * uniformThreshold E ^ kernelDim ((n.fix j t).mat E) ≤
                      uniformThreshold E *
                        uniformThreshold E ^ kernelDim ((n.fix j t).mat E) :=
                    Nat.mul_le_mul_right _ htK
                  linarith
                nodeStage E (n.fix j t)
                  (slot₀ + t * uniformThreshold E ^ kernelDim ((n.fix j t).mat E)) hslot_t)
            else
              constBitStage false) C := by
          intro u _
          split_ifs with hu
          · obtain ⟨C_s, hC_s⟩ := exists_uniform_linTime_list (w := W E)
              (List.range (u + 1)).attach
              (fun x =>
                have _hdec : kernelDim ((n.fix j x.1).mat E) < kernelDim (n.mat E) :=
                  kernelDim_fix_lt hj x.1
                have hdim : kernelDim (augMat E (insert j n.fixed)) + 1 = kernelDim (n.mat E) :=
                  kernelDim_insert_add_one hj
                have htK : x.1 + 1 ≤ uniformThreshold E := by
                  have := List.mem_range.1 x.2; omega
                have hslot_t : slot₀ + x.1 * uniformThreshold E ^ kernelDim ((n.fix j x.1).mat E) +
                    uniformThreshold E ^ kernelDim ((n.fix j x.1).mat E) ≤ maxBoxCount E := by
                  have hpow : uniformThreshold E *
                      uniformThreshold E ^ kernelDim ((n.fix j x.1).mat E) =
                      uniformThreshold E ^ kernelDim (n.mat E) := by
                    change uniformThreshold E *
                      uniformThreshold E ^ kernelDim (augMat E (insert j n.fixed)) = _
                    rw [← hdim, pow_succ, mul_comm]
                  have hmul : (x.1 + 1) * uniformThreshold E ^ kernelDim ((n.fix j x.1).mat E) ≤
                      uniformThreshold E *
                        uniformThreshold E ^ kernelDim ((n.fix j x.1).mat E) :=
                    Nat.mul_le_mul_right _ htK
                  linarith
                nodeStage E (n.fix j x.1)
                  (slot₀ + x.1 * uniformThreshold E ^ kernelDim ((n.fix j x.1).mat E)) hslot_t)
              (fun ⟨t, ht⟩ _ => by
                have _hdec : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) :=
                  kernelDim_fix_lt hj t
                exact linTime_nodeStage (n.fix j t) _ _)
            exact ⟨_, linTime_seqList _ C_s (fun S hS => by
              obtain ⟨⟨t, ht⟩, hmem, rfl⟩ := List.mem_map.1 hS
              exact hC_s ⟨t, ht⟩ hmem)⟩
          · exact ⟨_, linTime_constBit false⟩
        obtain ⟨C_u, hC_u⟩ := exists_uniform_linTime_list _ _ hch_ex
        exact ⟨_, linTime_matchNatFrom (w := W E) (ltSuccStage E j) 0 (uniformThreshold E) _ C_t C_u
          (fun t _ ht => hC_t t (List.mem_range.2 (by omega)))
          (fun u _ hpos => hC_u u (List.mem_range.2 (by
            have := one_le_uniformThreshold E
            have := hpos (by omega); omega)))⟩
      obtain ⟨C_f, hC_f⟩ := exists_uniform_linTime_list _ _ hf_ex
      exact ⟨_, linTime_findFirstBranch (w := W E) (ltKStage E) (select (cmat ℚ (n.mat E)) l) _ _
        C_p (max C_f C_leaf)
        hC_p
        (fun j hj => (hC_f ⟨j, hj⟩ (List.mem_attach _ _)).mono (le_max_left _ _))
        (hC_leaf.mono (le_max_right _ _))⟩
    · exact ⟨_, linTime_constBit false⟩
  obtain ⟨C_cont, hC_cont⟩ := exists_uniform_linTime_list _ _ hcont_ex
  have hsort := linTime_sortBranch (w := W E) (leMaxStage E) (List.finRange m) _ C_cmp C_cont
    (fun a ha b hb => hC_cmp (a, b) (List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩))
    (fun r hr => hC_cont r (List.mem_permutations.2 hr))
  exact ⟨_, hC_ev.seq (((linTime_zero _).not).branch hsort (linTime_constBit false))⟩
termination_by kernelDim (n.mat E)

theorem root_slot_bound :
    0 + uniformThreshold E ^ kernelDim ((Node.root m).mat E) ≤ maxBoxCount E := by
  rw [zero_add, maxBoxCount, Node.mat, Node.root, kernelDim, kernel_augMat_empty (K := ℚ) E]
  exact le_rfl

/-- The complete preparation stage for a fixed matrix `E`: clears all box tags and `nonempty`,
runs `nodeStage` from the root, and leaves `decide (partitionBoxes E h ≠ [])` in the register. -/
noncomputable def prepareStage : Stage (W E) :=
  (affineStage 0 0 (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx_ne_zero (by simp))).seq
    ((seqList ((List.finRange (maxBoxCount E)).map fun idx =>
        affineStage 0 0 (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx_ne_zero (by simp)))).seq
      ((nodeStage E (Node.root m) 0 (root_slot_bound E)).seq
        (notStage (zeroStage
          (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E)))))))

theorem linTime_prepareStage : ∃ C, LinTime (prepareStage E) C := by
  unfold prepareStage
  obtain ⟨C₁, hC₁⟩ := exists_uniform_linTime_list (w := W E)
    ((List.finRange (maxBoxCount E)).map fun idx =>
      affineStage 0 0 (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E)))
        (trackIdx_ne_zero (by simp)))
    id fun S hS => by
    obtain ⟨idx, -, rfl⟩ := List.mem_map.1 hS
    exact ⟨_, linTime_affine _ _ _ _⟩
  obtain ⟨C₂, hC₂⟩ := linTime_nodeStage E (Node.root m) 0 (root_slot_bound E)
  exact ⟨_, (linTime_affine _ _ _ _).seq
    ((linTime_seqList _ C₁ hC₁).seq (hC₂.seq (linTime_zero _).not))⟩

/-- Full preparation stage including the constant-time sign-extension headroom `headroom E`. -/
noncomputable def fullPrepareStage : Stage (W E) :=
  (extendManyStage (headroom E)).seq (prepareStage E)

/-- The fixed bit-machine program for preparing the box representation of `E`:
scans the encoded input to rest, adds constant headroom, and executes `prepareStage E`. -/
noncomputable def prepareProg : Prog :=
  .seq (.scan (.step .right)) (fullPrepareStage E).prog

end Stages

/-! ## Correctness, uniform bit-length bounds, and linear-time execution -/

section Correctness

variable {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)

/-- Tape invariant: marked, at least `inputLen h + headroom E` cells, and `rhs` tracks hold `h`. -/
def ValidTape (h : Fin k → ℤ) (cs : List (Cell (W E))) : Prop :=
  Marked cs ∧
  inputLen h + headroom E ≤ cs.length ∧
  ∀ r : Fin k, num (trackIdx (Track.rhs r : Track k m (kernelDim E) (maxBoxCount E))) cs = h r

/-- Node invariant: all fixed coordinate values are strictly below `uniformThreshold E`. -/
def NodeValid (n : Node m) : Prop :=
  ∀ j ∈ n.fixed, n.val j < uniformThreshold E

theorem nodeValid_root : NodeValid E (Node.root m) := by
  intro j hj; simp [Node.root] at hj

theorem nodeValid_fix {n : Node m} (hn : NodeValid E n) (j : Fin m) {t : ℕ}
    (ht : t < uniformThreshold E) : NodeValid E (n.fix j t) := by
  intro i hi
  simp only [Node.fix, Finset.mem_insert] at hi
  rcases hi with rfl | hi'
  · simp [Node.fix, ht]
  · by_cases hij : i = j
    · subst hij; simp [Node.fix, ht]
    · simp [Node.fix, Function.update_of_ne hij, hn i hi']

theorem validTape_of_preserves {h : Fin k → ℤ} {S : Stage (W E)} {C : ℕ}
    (hL : LinTime S C)
    (hP : Preserves S (fun tr => ∃ r : Fin k, tr = trackIdx (Track.rhs r :
      Track k m (kernelDim E) (maxBoxCount E))))
    {cs : List (Cell (W E))} (hv : ValidTape E h cs) : ValidTape E h (S.out cs) :=
  ⟨S.marked cs hv.1, by rw [(hL cs hv.1).1]; exact hv.2.1,
    fun r => (hP.num_eq hv.1 ⟨r, rfl⟩).trans (hv.2.2 r)⟩

private theorem inRange_mulVec_of_bound {p : ℕ} {M : Matrix (Fin p) (Fin (k + m)) ℤ}
    (hM : matRowBound M ≤ maxMatBound E) {n : Node m} (hn : NodeValid E n)
    {h : Fin k → ℤ} {N : ℕ} (hN : inputLen h + headroom E ≤ N) (i : Fin p) :
    InRange N ((M *ᵥ n.rhs h) i) := by
  refine inRange_of_natAbs_le_scale hN ?_
  calc ((M *ᵥ n.rhs h) i).natAbs
      ≤ matRowBound M * uniformThreshold E * 2 ^ inputLen h :=
        natAbs_mulVec_augRhs_le M n h (one_le_uniformThreshold E) hn i
    _ ≤ maxMatBound E * uniformThreshold E * 2 ^ inputLen h :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM)
    _ ≤ scaleConst E * 2 ^ inputLen h := by
        refine Nat.mul_le_mul_right _ ?_
        unfold scaleConst; nlinarith

private theorem inRange_zero {h : Fin k → ℤ} {N : ℕ} (hN : inputLen h + headroom E ≤ N) :
    InRange N 0 :=
  inRange_of_natAbs_le_scale hN (by simp)

private theorem inRange_one {h : Fin k → ℤ} {N : ℕ} (hN : inputLen h + headroom E ≤ N) :
    InRange N 1 := by
  refine inRange_of_natAbs_le_scale hN ?_
  have h1 : 1 ≤ 2 ^ inputLen h := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 1 ≤ scaleConst E := by unfold scaleConst; omega
  simpa using Nat.mul_le_mul h2 h1

theorem feasibleCandStage_spec {n : Node m} (hn : NodeValid E n) (B : Finset (Fin m))
    {h : Fin k → ℤ} {cs : List (Cell (W E))} (hv : ValidTape E h cs) :
    (feasibleCandStage E n B).bit cs =
      decide (cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h)) := by
  unfold feasibleCandStage
  let scr1 := trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E))
  let ts₁ := (List.finRange (k + m)).map fun r =>
    eqZeroStage (rhsCoef (augCoef (resMat E n.fixed B) r))
      (augConst (resMat E n.fixed B) n r) scr1 (trackIdx_ne_zero (by simp))
  let ts₂ := (List.finRange m).map fun i =>
    notStage (negStage (rhsCoef (augCoef (vertexNum E n.fixed B) i))
      (augConst (vertexNum E n.fixed B) n i) scr1 (trackIdx_ne_zero (by simp)))
  have hbit := allStage_bit_of_inv (ts₁ ++ ts₂) (ValidTape E h)
    (fun t => t.bit cs)
    (fun t ht cs' hcs' hv' => by
      simp only [ts₁, ts₂, List.mem_append, List.mem_map, List.mem_finRange, true_and] at ht
      rcases ht with ⟨r, rfl⟩ | ⟨i, rfl⟩
      · exact validTape_of_preserves E (linTime_eqZero _ _ _ _)
          ((preserves_eqZero _ _ _ _ (fun tr => tr ≠ scr1) (fun h => h rfl)).mono
            fun _ ⟨r', hr'⟩ e => by have := trackIdx_injective (hr'.symm.trans e); cases this) hv'
      · exact validTape_of_preserves E (linTime_neg _ _ _ _).not
          (((preserves_neg _ _ _ _ (fun tr => tr ≠ scr1) (fun h => h rfl)).not).mono
            fun _ ⟨r', hr'⟩ e => by have := trackIdx_injective (hr'.symm.trans e); cases this) hv')
    (fun t ht cs' _ hv' => by
      simp only [ts₁, ts₂, List.mem_append, List.mem_map, List.mem_finRange, true_and] at ht
      rcases ht with ⟨r, rfl⟩ | ⟨i, rfl⟩
      · have hR₁ := inRange_mulVec_of_bound E (matRowBound_resMat_le E n.fixed B) hn hv'.2.1 r
        have hR₂ := inRange_mulVec_of_bound E (matRowBound_resMat_le E n.fixed B) hn hv.2.1 r
        rw [eqZeroStage_bit _ _ _ (ne_nil_of_marked hv'.1)
              (by rw [affVal_aug _ n r cs' h hv'.2.2]; exact hR₁),
            eqZeroStage_bit _ _ _ (ne_nil_of_marked hv.1)
              (by rw [affVal_aug _ n r cs h hv.2.2]; exact hR₂),
            affVal_aug _ n r cs' h hv'.2.2, affVal_aug _ n r cs h hv.2.2]
      · have hR₁ := inRange_mulVec_of_bound E (matRowBound_vertexNum_le E n.fixed B) hn hv'.2.1 i
        have hR₂ := inRange_mulVec_of_bound E (matRowBound_vertexNum_le E n.fixed B) hn hv.2.1 i
        rw [notStage_bit, notStage_bit,
            negStage_bit _ _ _ (ne_nil_of_marked hv'.1)
              (by rw [affVal_aug _ n i cs' h hv'.2.2]; exact hR₁),
            negStage_bit _ _ _ (ne_nil_of_marked hv.1)
              (by rw [affVal_aug _ n i cs h hv.2.2]; exact hR₂),
            affVal_aug _ n i cs' h hv'.2.2, affVal_aug _ n i cs h hv.2.2])
    hv.1 hv
  rw [hbit]
  refine decide_eq_decide.2 ?_
  rw [cand_mem_poly_iff]
  constructor
  · intro hall
    refine ⟨fun r => ?_, fun i => ?_⟩
    · have h1 := hall _ (List.mem_append_left _ (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩))
      have hR := inRange_mulVec_of_bound E (matRowBound_resMat_le E n.fixed B) hn hv.2.1 r
      rw [eqZeroStage_bit _ _ _ (ne_nil_of_marked hv.1)
            (by rw [affVal_aug _ n r cs h hv.2.2]; exact hR),
          affVal_aug _ n r cs h hv.2.2] at h1
      simpa using h1
    · have h2 := hall _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))
      have hR := inRange_mulVec_of_bound E (matRowBound_vertexNum_le E n.fixed B) hn hv.2.1 i
      rw [notStage_bit, negStage_bit _ _ _ (ne_nil_of_marked hv.1)
            (by rw [affVal_aug _ n i cs h hv.2.2]; exact hR),
          affVal_aug _ n i cs h hv.2.2] at h2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h2
      exact h2
  · rintro ⟨hres, hnn⟩ t ht
    simp only [ts₁, ts₂, List.mem_append, List.mem_map, List.mem_finRange, true_and] at ht
    rcases ht with ⟨r, rfl⟩ | ⟨i, rfl⟩
    · have hR := inRange_mulVec_of_bound E (matRowBound_resMat_le E n.fixed B) hn hv.2.1 r
      rw [eqZeroStage_bit _ _ _ (ne_nil_of_marked hv.1)
            (by rw [affVal_aug _ n r cs h hv.2.2]; exact hR),
          affVal_aug _ n r cs h hv.2.2]
      simp [hres r]
    · have hR := inRange_mulVec_of_bound E (matRowBound_vertexNum_le E n.fixed B) hn hv.2.1 i
      rw [notStage_bit, negStage_bit _ _ _ (ne_nil_of_marked hv.1)
            (by rw [affVal_aug _ n i cs h hv.2.2]; exact hR),
          affVal_aug _ n i cs h hv.2.2]
      simp [not_lt.2 (hnn i)]

/-- Invariant for the `maxC` tracks during vertex enumeration: each `maxC j` holds a value in
`[0, maxMatBound * K * 2^L]`. -/
def MaxBounded (h : Fin k → ℤ) (cs : List (Cell (W E))) : Prop :=
  ∀ j : Fin m, 0 ≤ num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs ∧
    (num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs).natAbs ≤
      maxMatBound E * uniformThreshold E * 2 ^ inputLen h

private theorem updateCandStage_spec {n : Node m} (hn : NodeValid E n) (B : Finset (Fin m))
    {h : Fin k → ℤ} {cs : List (Cell (W E))} (hv : ValidTape E h cs) (hmb : MaxBounded E h cs) :
    let cs' := (updateCandStage E n B).out cs
    ValidTape E h cs' ∧ MaxBounded E h cs' ∧
    (if cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h) then
      num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) cs' = 1 ∧
      ∀ j : Fin m,
        num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs' =
          max (num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs)
            ((vertexNum E n.fixed B *ᵥ n.rhs h) j)
    else
      num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) cs' =
        num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) cs ∧
      ∀ j : Fin m,
        num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs' =
          num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs) := by
  have hfeas := feasibleCandStage_spec E hn B hv
  obtain ⟨C_f, hC_f⟩ := linTime_feasibleCandStage E n B
  set cs₀ := (feasibleCandStage E n B).out cs
  have hv₀ : ValidTape E h cs₀ :=
    validTape_of_preserves E hC_f
      ((preserves_feasibleCandStage E n B).mono fun _ ⟨r, hr⟩ e =>
        absurd (trackIdx_injective (hr.symm.trans e)) (by simp)) hv
  have hfound₀ : num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) cs₀ =
      num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) cs :=
    (preserves_feasibleCandStage E n B).num_eq hv.1
      (fun e => absurd (trackIdx_injective e) (by simp))
  have hmax₀ : ∀ j : Fin m,
      num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs₀ =
      num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs :=
    fun j => (preserves_feasibleCandStage E n B).num_eq hv.1
      (fun e => absurd (trackIdx_injective e) (by simp))
  by_cases hmem : cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h)
  · have hstep : ∀ (js : List (Fin m)) (c : List (Cell (W E))),
        js.Nodup → ValidTape E h c → MaxBounded E h c →
        let c' := (seqList (js.map fun j =>
          (affineStage (rhsCoef (augCoef (vertexNum E n.fixed B) j))
              (augConst (vertexNum E n.fixed B) n j)
              (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E)))
              (trackIdx_ne_zero (by simp))).seq
            (branchStage
              (ltStage
                (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E)))
                (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
                (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
                (trackIdx_ne_zero (by simp)))
              (affineStage
                (Pi.single (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E))) 1)
                0 (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
                (trackIdx_ne_zero (by simp)))
              (constBitStage false)))).out c
        ValidTape E h c' ∧ MaxBounded E h c' ∧
        num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) c' =
          num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) c ∧
        (∀ j ∈ js, num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c' =
          max (num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c)
            ((vertexNum E n.fixed B *ᵥ n.rhs h) j)) ∧
        (∀ j ∉ js, num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c' =
          num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c) := by
      intro js
      induction js with
      | nil =>
        intro c _ hvc hmc
        exact ⟨hvc, hmc, rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
      | cons j js ih =>
        intro c hnd hvc hmc
        rw [List.nodup_cons] at hnd
        let s_scr := affineStage (rhsCoef (augCoef (vertexNum E n.fixed B) j))
          (augConst (vertexNum E n.fixed B) n j)
          (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx_ne_zero (by simp))
        set c₁ := s_scr.out c
        have hv₁ : ValidTape E h c₁ :=
          validTape_of_preserves E (linTime_affine _ _ _ _)
            (preserves_affine _ _ _ _ _ fun ⟨_, hr⟩ =>
              absurd (trackIdx_injective hr) (by simp)) hvc
        have hscr0 : num (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E))) c₁ =
            (vertexNum E n.fixed B *ᵥ n.rhs h) j := by
          have hR := inRange_mulVec_of_bound E (matRowBound_vertexNum_le E n.fixed B) hn hvc.2.1 j
          rw [affineStage_affVal _ _ _ (ne_nil_of_marked hvc.1)
                (by rw [affVal_aug _ n j c h hvc.2.2]; exact hR),
              affVal_aug _ n j c h hvc.2.2]
        have hmax₁ : ∀ j' : Fin m,
            num (trackIdx (Track.maxC j' : Track k m (kernelDim E) (maxBoxCount E))) c₁ =
            num (trackIdx (Track.maxC j' : Track k m (kernelDim E) (maxBoxCount E))) c :=
          fun j' => (preserves_affine _ _ _ _ (fun tr => tr = trackIdx (.maxC j'))
            (fun e => absurd (trackIdx_injective e) (by simp))).num_eq hvc.1 rfl
        have hfound₁ : num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) c₁ =
            num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) c :=
          (preserves_affine _ _ _ _ (fun tr => tr = trackIdx .found)
            (fun e => absurd (trackIdx_injective e) (by simp))).num_eq hvc.1 rfl
        have hdiffR : InRange c₁.length
            (num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c₁ -
             num (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E))) c₁) := by
          refine inRange_of_natAbs_le_scale hv₁.2.1 ?_
          rw [hmax₁ j, hscr0]
          have h1 := (hmc j).2
          have h2 : ((vertexNum E n.fixed B *ᵥ n.rhs h) j).natAbs ≤
              maxMatBound E * uniformThreshold E * 2 ^ inputLen h :=
            (natAbs_mulVec_augRhs_le _ n h (one_le_uniformThreshold E) hn j).trans
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (matRowBound_vertexNum_le E n.fixed B)))
          have hsub : (num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c -
              (vertexNum E n.fixed B *ᵥ n.rhs h) j).natAbs ≤
              (num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c).natAbs +
              ((vertexNum E n.fixed B *ᵥ n.rhs h) j).natAbs := by
            have := Int.natAbs_sub_le (num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c)
              ((vertexNum E n.fixed B *ᵥ n.rhs h) j)
            exact this
          have hsc : 2 * (maxMatBound E * uniformThreshold E) ≤ scaleConst E := by
            unfold scaleConst; nlinarith
          calc _ ≤ _ := hsub
            _ ≤ 2 * (maxMatBound E * uniformThreshold E) * 2 ^ inputLen h := by nlinarith
            _ ≤ scaleConst E * 2 ^ inputLen h := Nat.mul_le_mul_right _ hsc
        let s_lt := ltStage
          (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx_ne_zero (by simp))
        have hlt_bit : s_lt.bit c₁ =
            decide (num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c <
              (vertexNum E n.fixed B *ᵥ n.rhs h) j) := by
          rw [ltStage_bit (fun e => absurd (trackIdx_injective e) (by simp)) _
                (ne_nil_of_marked hv₁.1) hdiffR, hmax₁ j, hscr0]
        set c₂ := (branchStage s_lt
          (affineStage
            (Pi.single (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E))) 1)
            0 (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
            (trackIdx_ne_zero (by simp)))
          (constBitStage false)).out c₁
        have hv₂ : ValidTape E h c₂ :=
          validTape_of_preserves E
            ((linTime_lt _ _ _ _).branch (linTime_affine _ _ _ _) (linTime_constBit false))
            ((preserves_lt _ _ _ _ _ fun ⟨_, hr⟩ => absurd (trackIdx_injective hr) (by simp)).branch
              (preserves_affine _ _ _ _ _ fun ⟨_, hr⟩ => absurd (trackIdx_injective hr) (by simp))
              (preserves_constBit false _)) hv₁
        have hfound₂ : num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) c₂ =
            num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) c := by
          rw [← hfound₁]
          exact ((preserves_lt _ _ _ _ (fun tr => tr = trackIdx .found)
            (fun e => absurd (trackIdx_injective e) (by simp))).branch
              (preserves_affine _ _ _ _ _ (fun e => absurd (trackIdx_injective e) (by simp)))
              (preserves_constBit false _)).num_eq hv₁.1 rfl
        have hmax₂_ne : ∀ j' : Fin m, j' ≠ j →
            num (trackIdx (Track.maxC j' : Track k m (kernelDim E) (maxBoxCount E))) c₂ =
            num (trackIdx (Track.maxC j' : Track k m (kernelDim E) (maxBoxCount E))) c := by
          intro j' hj'
          rw [← hmax₁ j']
          exact ((preserves_lt _ _ _ _ (fun tr => tr = trackIdx (.maxC j'))
            (fun e => absurd (trackIdx_injective e) (by simp))).branch
              (preserves_affine _ _ _ _ _ (fun e => hj' (Track.maxC.inj (trackIdx_injective e)).symm))
              (preserves_constBit false _)).num_eq hv₁.1 rfl
        have hmax₂_eq : num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c₂ =
            max (num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c)
              ((vertexNum E n.fixed B *ᵥ n.rhs h) j) := by
          dsimp only [c₂, branchStage]
          rw [hlt_bit]
          by_cases hlt : num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c <
              (vertexNum E n.fixed B *ᵥ n.rhs h) j
          · simp only [hlt, decide_true, ↓reduceIte]
            have hlt_len : (s_lt.out c₁).length = c₁.length := (linTime_lt _ _ _ _ c₁ hv₁.1).1
            have hscr_lt : num (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E))) (s_lt.out c₁) =
                (vertexNum E n.fixed B *ᵥ n.rhs h) j := by
              rw [← hscr0]
              exact (preserves_lt _ _ _ _ (fun tr => tr = trackIdx .scr0)
                (fun e => absurd (trackIdx_injective e) (by simp))).num_eq hv₁.1 rfl
            have haff : affVal (Pi.single (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E))) 1)
                0 (s_lt.out c₁) = (vertexNum E n.fixed B *ᵥ n.rhs h) j := by
              simp [affVal, Pi.single_apply, hscr_lt]
            have hR := inRange_mulVec_of_bound E (matRowBound_vertexNum_le E n.fixed B) hn
              (hlt_len ▸ hv₁.2.1) j
            rw [affineStage_affVal _ _ _ (ne_nil_of_marked (s_lt.marked c₁ hv₁.1)) (haff ▸ hR),
                haff, max_eq_right hlt.le]
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, constBitStage]
            have hmax_lt : num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) (s_lt.out c₁) =
                num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c := by
              rw [← hmax₁ j]
              exact (preserves_lt _ _ _ _ (fun tr => tr = trackIdx (.maxC j))
                (fun e => absurd (trackIdx_injective e) (by simp))).num_eq hv₁.1 rfl
            rw [hmax_lt, max_eq_left (not_lt.1 hlt)]
        have hmb₂ : MaxBounded E h c₂ := by
          intro j'
          by_cases hj' : j' = j
          · subst hj'; rw [hmax₂_eq]
            have hnn : 0 ≤ (vertexNum E n.fixed B *ᵥ n.rhs h) j' :=
              ((cand_mem_poly_iff E n B h).1 hmem).2 j'
            have hbd : ((vertexNum E n.fixed B *ᵥ n.rhs h) j').natAbs ≤
                maxMatBound E * uniformThreshold E * 2 ^ inputLen h :=
              (natAbs_mulVec_augRhs_le _ n h (one_le_uniformThreshold E) hn j').trans
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (matRowBound_vertexNum_le E n.fixed B)))
            refine ⟨le_trans (hmc j').1 (le_max_left _ _), ?_⟩
            rcases le_total
              (num (trackIdx (Track.maxC j' : Track k m (kernelDim E) (maxBoxCount E))) c)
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
      (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx_ne_zero (by simp))).out cs₀
    have hv_f : ValidTape E h c_f :=
      validTape_of_preserves E (linTime_affine _ _ _ _)
        (preserves_affine _ _ _ _ _ fun ⟨_, hr⟩ => by
          have := trackIdx_injective hr; cases this) hv₀
    have hfound_f : num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) c_f = 1 := by
      have haff : affVal (0 : Fin (W E) → ℤ) 1 cs₀ = 1 := by simp [affVal]
      rw [affineStage_affVal _ _ _ (ne_nil_of_marked hv₀.1)
            (by rw [haff]; exact inRange_one E hv₀.2.1), haff]
    have hmax_f : ∀ j : Fin m,
        num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c_f =
        num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs := by
      intro j
      rw [← hmax₀ j]
      exact (preserves_affine _ _ _ _
        (fun tr => tr = trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
        (fun e => by have := trackIdx_injective e; cases this)).num_eq hv₀.1 rfl
    have hmb_f : MaxBounded E h c_f := fun j => by rw [hmax_f j]; exact hmb j
    obtain ⟨hv_end, hmb_end, hf_end, hmax_end, _⟩ :=
      hstep (List.finRange m) c_f (List.nodup_finRange m) hv_f hmb_f
    have hcs' : (updateCandStage E n B).out cs =
        (seqList ((List.finRange m).map fun j =>
          (affineStage (rhsCoef (augCoef (vertexNum E n.fixed B) j))
              (augConst (vertexNum E n.fixed B) n j)
              (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E)))
              (trackIdx_ne_zero (by simp))).seq
            (branchStage
              (ltStage
                (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E)))
                (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
                (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
                (trackIdx_ne_zero (by simp)))
              (affineStage
                (Pi.single (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E))) 1)
                0 (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
                (trackIdx_ne_zero (by simp)))
              (constBitStage false)))).out c_f := by
      simp [updateCandStage, branchStage, hfeas, hmem, c_f, cs₀, Stage.seq]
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
    {h : Fin k → ℤ} {cs : List (Cell (W E))} (hv : ValidTape E h cs) :
    let cs' := (evalVerticesStage E n).out cs
    ValidTape E h cs' ∧ MaxBounded E h cs' ∧
    num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) cs' =
      (if (feasible ℚ (n.mat E) (n.rhs h)).Nonempty then 1 else 0) ∧
    ∀ j : Fin m,
      ((num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs' : ℤ) : ℚ) =
        (vertexDen E : ℚ) * maxCoord ℚ (n.mat E) (n.rhs h) j := by
  -- Step 1: clearing `found := 0` and `maxC j := 0`
  set cs₁ := (affineStage 0 0
    (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E)))
    (trackIdx_ne_zero (by simp))).out cs
  have hv₁ : ValidTape E h cs₁ :=
    validTape_of_preserves E (linTime_affine _ _ _ _)
      (preserves_affine _ _ _ _ _ fun ⟨_, hr⟩ => by have := trackIdx_injective hr; cases this) hv
  have hfound₁ : num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) cs₁ = 0 := by
    have haff : affVal (0 : Fin (W E) → ℤ) 0 cs = 0 := by simp [affVal]
    rw [affineStage_affVal _ _ _ (ne_nil_of_marked hv.1)
          (by rw [haff]; exact inRange_zero E hv.2.1), haff]
  have hclr : ∀ (js : List (Fin m)) (c : List (Cell (W E))),
      ValidTape E h c →
      let c' := (seqList (js.map fun j =>
        affineStage 0 0 (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx_ne_zero (by simp)))).out c
      ValidTape E h c' ∧
      num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) c' =
        num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) c ∧
      (∀ j ∈ js, num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c' = 0) ∧
      (∀ j ∉ js, num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c' =
        num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c) := by
    intro js
    induction js with
    | nil => intro c hvc; exact ⟨hvc, rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
    | cons j js ih =>
      intro c hvc
      set c₁ := (affineStage 0 0
        (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
        (trackIdx_ne_zero (by simp))).out c
      have hv_c₁ : ValidTape E h c₁ :=
        validTape_of_preserves E (linTime_affine _ _ _ _)
          (preserves_affine _ _ _ _ _ fun ⟨_, hr⟩ => by
            have := trackIdx_injective hr; cases this) hvc
      have hf_c₁ : num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) c₁ =
          num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) c :=
        (preserves_affine _ _ _ _
          (fun tr => tr = trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E)))
          (fun e => by have := trackIdx_injective e; cases this)).num_eq hvc.1 rfl
      have h0_c₁ : num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c₁ = 0 := by
        have haff : affVal (0 : Fin (W E) → ℤ) 0 c = 0 := by simp [affVal]
        rw [affineStage_affVal _ _ _ (ne_nil_of_marked hvc.1)
              (by rw [haff]; exact inRange_zero E hvc.2.1), haff]
      have hne_c₁ : ∀ j' : Fin m, j' ≠ j →
          num (trackIdx (Track.maxC j' : Track k m (kernelDim E) (maxBoxCount E))) c₁ =
          num (trackIdx (Track.maxC j' : Track k m (kernelDim E) (maxBoxCount E))) c :=
        fun j' hj' => (preserves_affine _ _ _ _
          (fun tr => tr = trackIdx (Track.maxC j' : Track k m (kernelDim E) (maxBoxCount E)))
          (fun e => hj' (Track.maxC.inj (trackIdx_injective e)).symm)).num_eq hvc.1 rfl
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
    affineStage 0 0 (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx_ne_zero (by simp)))).out cs₁
  have hfound₂ : num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) cs₂ = 0 :=
    hf₂.trans hfound₁
  have hmb₂ : MaxBounded E h cs₂ := fun j => by
    rw [hzero₂ j (List.mem_finRange j)]; simp
  -- Step 2: loop over `bs : List (Finset (Fin m))`
  have hloop : ∀ (bs : List (Finset (Fin m))) (c : List (Cell (W E))),
      ValidTape E h c → MaxBounded E h c →
      let c' := (seqList (bs.map (updateCandStage E n))).out c
      ValidTape E h c' ∧ MaxBounded E h c' ∧
      (num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) c' =
        if ∃ B ∈ bs, cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h) then 1
        else num (trackIdx (Track.found : Track k m (kernelDim E) (maxBoxCount E))) c) ∧
      (∀ j : Fin m,
        num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c' =
          bs.foldl (fun acc B =>
            if cand ℚ (n.mat E) (n.rhs h) B ∈ poly ℚ (n.mat E) (n.rhs h) then
              max acc ((vertexNum E n.fixed B *ᵥ n.rhs h) j)
            else acc)
            (num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c)) := by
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
def NodeReady (n : Node m) (h : Fin k → ℤ) (cs : List (Cell (W E))) : Prop :=
  ValidTape E h cs ∧ MaxBounded E h cs ∧
  ∀ j : Fin m,
    ((num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs : ℤ) : ℚ) =
      (vertexDen E : ℚ) * maxCoord ℚ (n.mat E) (n.rhs h) j

theorem nodeReady_of_preserves_scr1 {n : Node m} {h : Fin k → ℤ} {S : Stage (W E)} {C : ℕ}
    (hL : LinTime S C)
    (hP : Preserves S (fun tr => tr ≠ trackIdx (Track.scr1 :
      Track k m (kernelDim E) (maxBoxCount E))))
    {cs : List (Cell (W E))} (hr : NodeReady E n h cs) : NodeReady E n h (S.out cs) := by
  have hmax : ∀ j : Fin m,
      num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) (S.out cs) =
      num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs :=
    fun j => hP.num_eq hr.1.1 (fun e => absurd (trackIdx_injective e) (by simp))
  refine ⟨validTape_of_preserves E hL (hP.mono fun _ ⟨_, h⟩ e =>
      absurd (trackIdx_injective (h.symm.trans e)) (by simp)) hr.1,
    fun j => by rw [hmax j]; exact hr.2.1 j,
    fun j => by rw [hmax j]; exact hr.2.2 j⟩

theorem leMaxStage_spec {n : Node m} {h : Fin k → ℤ} {cs : List (Cell (W E))}
    (hr : NodeReady E n h cs) (i j : Fin m) :
    (leMaxStage E i j).bit cs =
      decide (toLex (maxCoord ℚ (n.mat E) (n.rhs h) i, i) ≤
        toLex (maxCoord ℚ (n.mat E) (n.rhs h) j, j)) := by
  have hD : (0 : ℚ) < vertexDen E := by exact_mod_cast vertexDen_pos E
  have hdiffR : ∀ a b : Fin m,
      InRange cs.length
        (num (trackIdx (Track.maxC a : Track k m (kernelDim E) (maxBoxCount E))) cs -
         num (trackIdx (Track.maxC b : Track k m (kernelDim E) (maxBoxCount E))) cs) := by
    intro a b
    refine inRange_of_natAbs_le_scale hr.1.2.1 ?_
    have h1 := (hr.2.1 a).2
    have h2 := (hr.2.1 b).2
    have hsub := Int.natAbs_sub_le
      (num (trackIdx (Track.maxC a : Track k m (kernelDim E) (maxBoxCount E))) cs)
      (num (trackIdx (Track.maxC b : Track k m (kernelDim E) (maxBoxCount E))) cs)
    have hsc : 2 * (maxMatBound E * uniformThreshold E) ≤ scaleConst E := by
      unfold scaleConst; nlinarith
    calc _ ≤ _ := hsub
      _ ≤ 2 * (maxMatBound E * uniformThreshold E) * 2 ^ inputLen h := by nlinarith
      _ ≤ scaleConst E * 2 ^ inputLen h := Nat.mul_le_mul_right _ hsc
  have hlt_iff : ∀ a b : Fin m,
      (num (trackIdx (Track.maxC a : Track k m (kernelDim E) (maxBoxCount E))) cs <
       num (trackIdx (Track.maxC b : Track k m (kernelDim E) (maxBoxCount E))) cs) ↔
      maxCoord ℚ (n.mat E) (n.rhs h) a < maxCoord ℚ (n.mat E) (n.rhs h) b := by
    intro a b
    have hq : ((num (trackIdx (Track.maxC a : Track k m (kernelDim E) (maxBoxCount E))) cs : ℤ) : ℚ) <
        ((num (trackIdx (Track.maxC b : Track k m (kernelDim E) (maxBoxCount E))) cs : ℤ) : ℚ) ↔
        maxCoord ℚ (n.mat E) (n.rhs h) a < maxCoord ℚ (n.mat E) (n.rhs h) b := by
      rw [hr.2.2 a, hr.2.2 b, mul_lt_mul_iff_right₀ hD]
    exact_mod_cast hq
  unfold leMaxStage
  by_cases heq : i = j
  · subst heq; simp [constBitStage]
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' heq)]
    by_cases hij : i < j
    · rw [ite_eq_left_iff.2 (fun h' => absurd hij h'), notStage_bit,
          ltStage_bit (fun e => heq (Track.maxC.inj (trackIdx_injective e))) _
            (ne_nil_of_marked hr.1.1) (hdiffR j i)]
      have hdec : decide (num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs <
            num (trackIdx (Track.maxC i : Track k m (kernelDim E) (maxBoxCount E))) cs) =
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
      rw [ltStage_bit (fun e => hne (Track.maxC.inj (trackIdx_injective e))) _
            (ne_nil_of_marked hr.1.1) (hdiffR i j)]
      have hdec : decide (num (trackIdx (Track.maxC i : Track k m (kernelDim E) (maxBoxCount E))) cs <
            num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs) =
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

theorem ltKStage_spec {n : Node m} {h : Fin k → ℤ} {cs : List (Cell (W E))}
    (hr : NodeReady E n h cs) (j : Fin m) :
    (ltKStage E j).bit cs =
      decide (maxCoord ℚ (n.mat E) (n.rhs h) j < (uniformThreshold E : ℚ)) := by
  have hD : (0 : ℚ) < vertexDen E := by exact_mod_cast vertexDen_pos E
  have haff : affVal
      (Pi.single (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) 1)
      (-((vertexDen E * uniformThreshold E : ℕ) : ℤ)) cs =
      num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs -
        ((vertexDen E * uniformThreshold E : ℕ) : ℤ) := by
    simp [affVal, Pi.single_apply]; ring
  have hR : InRange cs.length (affVal
      (Pi.single (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) 1)
      (-((vertexDen E * uniformThreshold E : ℕ) : ℤ)) cs) := by
    rw [haff]
    refine inRange_of_natAbs_le_scale hr.1.2.1 ?_
    have h1 := (hr.2.1 j).2
    have h2 : 1 ≤ 2 ^ inputLen h := Nat.one_le_pow _ _ (by norm_num)
    have hsub := Int.natAbs_sub_le
      (num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs)
      ((vertexDen E * uniformThreshold E : ℕ) : ℤ)
    simp only [Int.natAbs_natCast] at hsub
    have hsc : maxMatBound E * uniformThreshold E + vertexDen E * uniformThreshold E ≤
        scaleConst E := by
      unfold scaleConst; nlinarith [one_le_uniformThreshold E]
    have hvd : vertexDen E * uniformThreshold E ≤
        vertexDen E * uniformThreshold E * 2 ^ inputLen h :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
    calc _ ≤ _ := hsub
      _ ≤ maxMatBound E * uniformThreshold E * 2 ^ inputLen h +
          vertexDen E * uniformThreshold E * 2 ^ inputLen h := by omega
      _ = (maxMatBound E * uniformThreshold E + vertexDen E * uniformThreshold E) *
          2 ^ inputLen h := by ring
      _ ≤ scaleConst E * 2 ^ inputLen h := Nat.mul_le_mul_right _ hsc
  rw [ltKStage, negStage_bit _ _ _ (ne_nil_of_marked hr.1.1) hR, haff]
  refine decide_eq_decide.2 ?_
  have hq : ((num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs -
      ((vertexDen E * uniformThreshold E : ℕ) : ℤ) : ℤ) : ℚ) < 0 ↔
      maxCoord ℚ (n.mat E) (n.rhs h) j < (uniformThreshold E : ℚ) := by
    push_cast
    rw [hr.2.2 j, sub_neg, mul_lt_mul_iff_right₀ hD]
  exact_mod_cast hq

theorem ltSuccStage_spec {n : Node m} {h : Fin k → ℤ} {cs : List (Cell (W E))}
    (hr : NodeReady E n h cs) (j : Fin m) {t : ℕ} (ht : t < uniformThreshold E) :
    (ltSuccStage E j t).bit cs =
      decide (Nat.floor (maxCoord ℚ (n.mat E) (n.rhs h) j) ≤ t) := by
  have hD : (0 : ℚ) < vertexDen E := by exact_mod_cast vertexDen_pos E
  have haff : affVal
      (Pi.single (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) 1)
      (-((vertexDen E * (t + 1) : ℕ) : ℤ)) cs =
      num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs -
        ((vertexDen E * (t + 1) : ℕ) : ℤ) := by
    simp [affVal, Pi.single_apply]; ring
  have hR : InRange cs.length (affVal
      (Pi.single (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) 1)
      (-((vertexDen E * (t + 1) : ℕ) : ℤ)) cs) := by
    rw [haff]
    refine inRange_of_natAbs_le_scale hr.1.2.1 ?_
    have h1 := (hr.2.1 j).2
    have h2 : 1 ≤ 2 ^ inputLen h := Nat.one_le_pow _ _ (by norm_num)
    have hsub := Int.natAbs_sub_le
      (num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs)
      ((vertexDen E * (t + 1) : ℕ) : ℤ)
    simp only [Int.natAbs_natCast] at hsub
    have ht1 : t + 1 ≤ uniformThreshold E := ht
    have hsc : maxMatBound E * uniformThreshold E + vertexDen E * uniformThreshold E ≤
        scaleConst E := by
      unfold scaleConst; nlinarith [one_le_uniformThreshold E]
    have hvd1 : vertexDen E * (t + 1) ≤ vertexDen E * uniformThreshold E :=
      Nat.mul_le_mul_left _ ht1
    have hvd2 : vertexDen E * uniformThreshold E ≤
        vertexDen E * uniformThreshold E * 2 ^ inputLen h :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
    calc _ ≤ _ := hsub
      _ ≤ maxMatBound E * uniformThreshold E * 2 ^ inputLen h +
          vertexDen E * uniformThreshold E * 2 ^ inputLen h := by omega
      _ = (maxMatBound E * uniformThreshold E + vertexDen E * uniformThreshold E) *
          2 ^ inputLen h := by ring
      _ ≤ scaleConst E * 2 ^ inputLen h := Nat.mul_le_mul_right _ hsc
  rw [ltSuccStage, negStage_bit _ _ _ (ne_nil_of_marked hr.1.1) hR, haff]
  refine decide_eq_decide.2 ?_
  have hM0 : 0 ≤ maxCoord ℚ (n.mat E) (n.rhs h) j := by
    have h0 : (0 : ℚ) ≤ (num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs : ℤ) := by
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
  have hq : ((num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs -
      ((vertexDen E * (t + 1) : ℕ) : ℤ) : ℤ) : ℚ) < 0 ↔
      Nat.floor (maxCoord ℚ (n.mat E) (n.rhs h) j) ≤ t := by
    push_cast
    rw [hr.2.2 j, sub_neg, mul_lt_mul_iff_right₀ hD, hfl_iff]
  exact_mod_cast hq

theorem readRemStage_spec {n : Node m} (hn : NodeValid E n)
    {l : List (Fin m)} (hl : l.Perm (List.finRange m)) (hall : ∀ i, i ∈ l)
    (is : List (Fin m)) (acc : Fin m → ℕ) (cont : (Fin m → ℕ) → Stage (W E))
    {h : Fin k → ℤ} (Inv : List (Cell (W E)) → Prop) (Q : List (Cell (W E)) → Bool → Prop)
    (hInv_valid : ∀ c, Inv c → ValidTape E h c)
    (hInv_scr : ∀ (S : Stage (W E)) (C : ℕ), LinTime S C →
      Preserves S (fun tr =>
        tr ≠ trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E)) ∧
        tr ≠ trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)) ∧
        tr ≠ trackIdx (Track.scr2 : Track k m (kernelDim E) (maxBoxCount E))) →
      ∀ c, Inv c → Inv (S.out c))
    (hcont : ∀ r : Fin m → ℕ,
      (∀ i ∈ is, r i = reduce (recovery (cmat ℚ (n.mat E)) hall).den
        ((recovery (cmat ℚ (n.mat E)) hall).baseNum *ᵥ n.rhs h) i) →
      (∀ i ∉ is, r i = acc i) →
      ∀ c, Inv c → Q ((cont r).out c) ((cont r).bit c))
    {cs : List (Cell (W E))} (hI : Inv cs) :
    Q ((readRemStage E n (recovery (cmat ℚ (n.mat E)) hall) is acc cont).out cs)
      ((readRemStage E n (recovery (cmat ℚ (n.mat E)) hall) is acc cont).bit cs) := by
  let P := recovery (cmat ℚ (n.mat E)) hall
  have hPden_le : P.den ≤ uniformDen E := recovery_den_le_uniformDen E n.fixed hl hall
  have hPmat_le : matRowBound P.baseNum ≤ maxMatBound E :=
    matRowBound_baseNum_le E n.fixed hl hall
  induction is generalizing acc cs with
  | nil => exact hcont acc (fun _ h => by simp at h) (fun _ _ => rfl) cs hI
  | cons i is ih =>
    have hv := hInv_valid cs hI
    let s₁ := affineStage (rhsCoef (augCoef P.baseNum i)) (augConst P.baseNum n i)
      (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx_ne_zero (by simp))
    let s₂ := modStage P.den
      (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx (Track.scr2 : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx_ne_zero (by simp)) (trackIdx_ne_zero (by simp))
    set cs₁ := s₁.out cs
    have hI₁ : Inv cs₁ := hInv_scr s₁ _ (linTime_affine _ _ _ _)
      (preserves_affine _ _ _ _ _ (fun h => h.1 rfl)) cs hI
    have hv₁ := hInv_valid cs₁ hI₁
    have hscr0 : num (trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E))) cs₁ =
        (P.baseNum *ᵥ n.rhs h) i := by
      have hR := inRange_mulVec_of_bound E hPmat_le hn hv.2.1 i
      rw [affineStage_affVal _ _ _ (ne_nil_of_marked hv.1)
            (by rw [affVal_aug _ n i cs h hv.2.2]; exact hR),
          affVal_aug _ n i cs h hv.2.2]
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
    have hscr2 : num (trackIdx (Track.scr2 : Track k m (kernelDim E) (maxBoxCount E))) cs₂ =
        ((reduce P.den (P.baseNum *ᵥ n.rhs h) i : ℕ) : ℤ) := by
      obtain ⟨hmod, -, -, -⟩ := modStage_spec (w := W E) P.den_pos
        (hq := trackIdx_ne_zero (t := (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E))) (by simp))
        (hr := trackIdx_ne_zero (t := (Track.scr2 : Track k m (kernelDim E) (maxBoxCount E))) (by simp))
        (src := trackIdx (Track.scr0 : Track k m (kernelDim E) (maxBoxCount E)))
        (fun e => by have := trackIdx_injective e; cases this)
        (ne_nil_of_marked hv₁.1) hP_pow
      change num (trackIdx (Track.scr2 : Track k m (kernelDim E) (maxBoxCount E)))
        ((modStage P.den _ _ _ _ _).out cs₁) = _
      rw [hmod, hscr0, cast_reduce P.den_pos]
    let v := reduce P.den (P.baseNum *ᵥ n.rhs h) i
    have hv_lt : v < P.den := reduce_lt P.den_pos _ i
    let Inv' : List (Cell (W E)) → Prop := fun c =>
      Inv c ∧ num (trackIdx (Track.scr2 : Track k m (kernelDim E) (maxBoxCount E))) c = (v : ℤ)
    have hI₂' : Inv' cs₂ := ⟨hI₂, hscr2⟩
    refine matchNatFrom_spec
      (fun t => negStage
        (Pi.single (trackIdx (Track.scr2 : Track k m (kernelDim E) (maxBoxCount E))) 1)
        (-((t + 1 : ℕ) : ℤ))
        (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
        (trackIdx_ne_zero (by simp)))
      0 P.den v
      (fun r => readRemStage E n P is (Function.update acc i r) cont)
      Inv' Q (Nat.zero_le v) (by simpa using hv_lt)
      (fun t _ _ c _ hc => ⟨hInv_scr _ _ (linTime_neg _ _ _ _)
        (preserves_neg _ _ _ _ _ (fun h => h.2.1 rfl)) c hc.1,
        by
          have hpr := (preserves_neg
            (Pi.single (trackIdx (Track.scr2 : Track k m (kernelDim E) (maxBoxCount E))) 1)
            (-((t + 1 : ℕ) : ℤ))
            (trackIdx (Track.scr1 : Track k m (kernelDim E) (maxBoxCount E)))
            (trackIdx_ne_zero (by simp))
            (fun tr => tr = trackIdx (Track.scr2 : Track k m (kernelDim E) (maxBoxCount E)))
            (fun e => by have := trackIdx_injective e; cases this)).num_eq (hInv_valid c hc.1).1 rfl
          exact hpr.trans hc.2⟩)
      (fun t _ ht c _ hc => by
        have hvc := hInv_valid c hc.1
        have haff : affVal
            (Pi.single (trackIdx (Track.scr2 : Track k m (kernelDim E) (maxBoxCount E))) 1)
            (-((t + 1 : ℕ) : ℤ)) c = (v : ℤ) - ((t + 1 : ℕ) : ℤ) := by
          simp [affVal, Pi.single_apply, hc.2]; ring
        have hR : InRange c.length (affVal
            (Pi.single (trackIdx (Track.scr2 : Track k m (kernelDim E) (maxBoxCount E))) 1)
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

/-- Writing a retained leaf produces `some (leafAffineBox E h n)` in slot `idx` and sets
`nonempty = 1`. -/
theorem writeLeafStage_spec {n : Node m} (hn : NodeValid E n)
    {h : Fin k → ℤ} {cs : List (Cell (W E))} (hr : NodeReady E n h cs)
    (idx : Fin (maxBoxCount E)) :
    let l := leafOrder E h n
    let hl := mem_order (maxCoord ℚ (n.mat E) (n.rhs h))
    let cs' := (writeLeafStage E n l hl idx).out cs
    ValidTape E h cs' ∧
    decodeSlot E cs' idx = some (leafAffineBox E h n) ∧
    num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) cs' = 1 := by
  intro l hl
  let P := recovery (cmat ℚ (n.mat E)) hl
  let sel := select (cmat ℚ (n.mat E)) l
  have hperm : l.Perm (List.finRange m) := perm_order _
  have hl' : ∀ i, i ∈ l := hl
  have hlen : sel.length ≤ kernelDim E := by
    dsimp only [sel]
    rw [length_select hl']
    exact kernelDim_augMat_le E n.fixed
  have hPmat_le : matRowBound P.baseNum ≤ maxMatBound E :=
    matRowBound_baseNum_le E n.fixed hperm hl
  -- Stage 1: boxTag idx := shapeCode n.fixed l
  set cs₁ := (affineStage 0 (shapeCode n.fixed l : ℤ)
    (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E)))
    (trackIdx_ne_zero (by simp))).out cs
  have hv₁ : ValidTape E h cs₁ :=
    validTape_of_preserves E (linTime_affine _ _ _ _)
      (preserves_affine _ _ _ _ _ fun ⟨_, h'⟩ => absurd (trackIdx_injective h') (by simp)) hr.1
  have htag₁ : num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) cs₁ =
      (shapeCode n.fixed l : ℤ) := by
    have haff : affVal (0 : Fin (W E) → ℤ) (shapeCode n.fixed l : ℤ) cs =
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
      num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs₁ =
      num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs :=
    fun j => (preserves_affine _ _ _ _
      (fun tr => tr = trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
      (fun e => by have := trackIdx_injective e; cases this)).num_eq hr.1.1 rfl
  -- Stage 2: boxWid idx t := outerWidth (maxCoord ...) sel.get t
  have hwid_loop : ∀ (ts : List (Fin sel.length)) (c : List (Cell (W E))),
      ts.Nodup → ValidTape E h c →
      (∀ j : Fin m, num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c =
        num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs) →
      let c' := (seqList (ts.map fun t =>
        floorStage
          (Pi.single (trackIdx (Track.maxC (sel.get t) :
            Track k m (kernelDim E) (maxBoxCount E))) 1)
          (vertexDen E : ℤ) (vertexDen E)
          (trackIdx (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
            Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx_ne_zero (by simp)))).out c
      ValidTape E h c' ∧
      num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) c' =
        num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) c ∧
      (∀ t ∈ ts,
        num (trackIdx (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
          Track k m (kernelDim E) (maxBoxCount E))) c' =
          (outerWidth (maxCoord ℚ (n.mat E) (n.rhs h)) sel.get t : ℤ)) ∧
      (∀ t ∉ ts,
        num (trackIdx (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
          Track k m (kernelDim E) (maxBoxCount E))) c' =
        num (trackIdx (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
          Track k m (kernelDim E) (maxBoxCount E))) c) := by
    intro ts
    induction ts with
    | nil => intro c _ hvc _; exact ⟨hvc, rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
    | cons t ts ih =>
      intro c hnd hvc hmaxc
      rw [List.nodup_cons] at hnd
      let s_fl := floorStage
        (Pi.single (trackIdx (Track.maxC (sel.get t) :
          Track k m (kernelDim E) (maxBoxCount E))) 1)
        (vertexDen E : ℤ) (vertexDen E)
        (trackIdx (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
          Track k m (kernelDim E) (maxBoxCount E)))
        (trackIdx_ne_zero (by simp))
      set c₁ := s_fl.out c
      have hv_c₁ : ValidTape E h c₁ :=
        validTape_of_preserves E (linTime_floor _ _ _ _ _)
          (preserves_floor (vertexDen_pos E) _ _ _ _ _ fun ⟨_, h'⟩ => by
            have := trackIdx_injective h'; cases this) hvc
      have haff : affVal
          (Pi.single (trackIdx (Track.maxC (sel.get t) :
            Track k m (kernelDim E) (maxBoxCount E))) 1)
          (vertexDen E : ℤ) c =
          (vertexDen E : ℤ) +
            num (trackIdx (Track.maxC (sel.get t) :
              Track k m (kernelDim E) (maxBoxCount E))) cs := by
        simp only [affVal, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        rw [hmaxc (sel.get t)]
      have hR : InRange c.length (affVal
          (Pi.single (trackIdx (Track.maxC (sel.get t) :
            Track k m (kernelDim E) (maxBoxCount E))) 1)
          (vertexDen E : ℤ) c) := by
        rw [haff]
        refine inRange_of_natAbs_le_scale hvc.2.1 ?_
        have h1 := (hr.2.1 (sel.get t)).2
        have h2 : 1 ≤ 2 ^ inputLen h := Nat.one_le_pow _ _ (by norm_num)
        have hadd := Int.natAbs_add_le (vertexDen E : ℤ)
          (num (trackIdx (Track.maxC (sel.get t) :
            Track k m (kernelDim E) (maxBoxCount E))) cs)
        simp only [Int.natAbs_natCast] at hadd
        have hsc : vertexDen E + maxMatBound E * uniformThreshold E ≤ scaleConst E := by
          unfold scaleConst; nlinarith [one_le_uniformThreshold E]
        have hvd : vertexDen E ≤ vertexDen E * 2 ^ inputLen h :=
          Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
        calc _ ≤ _ := hadd
          _ ≤ vertexDen E * 2 ^ inputLen h +
              maxMatBound E * uniformThreshold E * 2 ^ inputLen h := by omega
          _ = (vertexDen E + maxMatBound E * uniformThreshold E) * 2 ^ inputLen h := by ring
          _ ≤ scaleConst E * 2 ^ inputLen h := Nat.mul_le_mul_right _ hsc
      obtain ⟨hfl_val, -, hfl_tr, -⟩ := floorStage_spec _ _ (vertexDen_pos E) _
        (ne_nil_of_marked hvc.1) hR
      have hD : (0 : ℚ) < vertexDen E := by exact_mod_cast vertexDen_pos E
      have hM0 : 0 ≤ maxCoord ℚ (n.mat E) (n.rhs h) (sel.get t) := by
        have h0 : (0 : ℚ) ≤ (num (trackIdx (Track.maxC (sel.get t) :
            Track k m (kernelDim E) (maxBoxCount E))) cs : ℤ) := by
          exact_mod_cast (hr.2.1 (sel.get t)).1
        rw [hr.2.2 (sel.get t)] at h0
        exact nonneg_of_mul_nonneg_right h0 hD
      have hwid_t : num (trackIdx (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
            Track k m (kernelDim E) (maxBoxCount E))) c₁ =
          (outerWidth (maxCoord ℚ (n.mat E) (n.rhs h)) sel.get t : ℤ) := by
        rw [hfl_val, haff]
        have hdiv : (((vertexDen E : ℤ) + num (trackIdx (Track.maxC (sel.get t) :
              Track k m (kernelDim E) (maxBoxCount E))) cs : ℤ) : ℚ) / (vertexDen E : ℚ) =
            maxCoord ℚ (n.mat E) (n.rhs h) (sel.get t) + 1 := by
          push_cast
          rw [hr.2.2 (sel.get t)]
          field_simp [hD.ne']
          ring
        rw [hdiv, Int.floor_add_one, ← Int.natCast_floor_eq_floor hM0]
        simp [outerWidth]
      have hmax_c₁ : ∀ j : Fin m,
          num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c₁ =
          num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) cs := by
        intro j
        rw [← hmaxc j]
        exact (preserves_floor (vertexDen_pos E) _ _ _ _
          (fun tr => tr = trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E)))
          (fun e => by have := trackIdx_injective e; cases this)).num_eq hvc.1 rfl
      have htag_c₁ : num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) c₁ =
          num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) c :=
        (preserves_floor (vertexDen_pos E) _ _ _ _
          (fun tr => tr = trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E)))
          (fun e => by have := trackIdx_injective e; cases this)).num_eq hvc.1 rfl
      have hwid_ne : ∀ t' : Fin sel.length, t' ≠ t →
          num (trackIdx (Track.boxWid idx ⟨t'.val, lt_of_lt_of_le t'.isLt hlen⟩ :
            Track k m (kernelDim E) (maxBoxCount E))) c₁ =
          num (trackIdx (Track.boxWid idx ⟨t'.val, lt_of_lt_of_le t'.isLt hlen⟩ :
            Track k m (kernelDim E) (maxBoxCount E))) c := by
        intro t' ht'
        exact (preserves_floor (vertexDen_pos E) _ _ _ _
          (fun tr => tr = trackIdx (Track.boxWid idx ⟨t'.val, lt_of_lt_of_le t'.isLt hlen⟩ :
            Track k m (kernelDim E) (maxBoxCount E)))
          (fun e => by
            have hinj := trackIdx_injective e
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
      (Pi.single (trackIdx (Track.maxC (sel.get t) :
        Track k m (kernelDim E) (maxBoxCount E))) 1)
      (vertexDen E : ℤ) (vertexDen E)
      (trackIdx (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
        Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx_ne_zero (by simp)))).out cs₁
  -- Stage 3: boxOff idx i := (P.baseNum *ᵥ n.rhs h) i
  have hoff_loop : ∀ (is : List (Fin m)) (c : List (Cell (W E))),
      is.Nodup → ValidTape E h c →
      let c' := (seqList (is.map fun i =>
        affineStage (rhsCoef (augCoef P.baseNum i)) (augConst P.baseNum n i)
          (trackIdx (Track.boxOff idx i : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx_ne_zero (by simp)))).out c
      ValidTape E h c' ∧
      num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) c' =
        num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) c ∧
      (∀ t : Fin (kernelDim E),
        num (trackIdx (Track.boxWid idx t : Track k m (kernelDim E) (maxBoxCount E))) c' =
        num (trackIdx (Track.boxWid idx t : Track k m (kernelDim E) (maxBoxCount E))) c) ∧
      (∀ i ∈ is, num (trackIdx (Track.boxOff idx i : Track k m (kernelDim E) (maxBoxCount E))) c' =
        (P.baseNum *ᵥ n.rhs h) i) ∧
      (∀ i ∉ is, num (trackIdx (Track.boxOff idx i : Track k m (kernelDim E) (maxBoxCount E))) c' =
        num (trackIdx (Track.boxOff idx i : Track k m (kernelDim E) (maxBoxCount E))) c) := by
    intro is
    induction is with
    | nil => intro c _ hvc; exact ⟨hvc, rfl, fun _ => rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
    | cons i is ih =>
      intro c hnd hvc
      rw [List.nodup_cons] at hnd
      set c₁ := (affineStage (rhsCoef (augCoef P.baseNum i)) (augConst P.baseNum n i)
        (trackIdx (Track.boxOff idx i : Track k m (kernelDim E) (maxBoxCount E)))
        (trackIdx_ne_zero (by simp))).out c
      have hv_c₁ : ValidTape E h c₁ :=
        validTape_of_preserves E (linTime_affine _ _ _ _)
          (preserves_affine _ _ _ _ _ fun ⟨_, h'⟩ => absurd (trackIdx_injective h') (by simp)) hvc
      have hoff_i : num (trackIdx (Track.boxOff idx i : Track k m (kernelDim E) (maxBoxCount E))) c₁ =
          (P.baseNum *ᵥ n.rhs h) i := by
        have hR := inRange_mulVec_of_bound E hPmat_le hn hvc.2.1 i
        rw [affineStage_affVal _ _ _ (ne_nil_of_marked hvc.1)
              (by rw [affVal_aug _ n i c h hvc.2.2]; exact hR),
            affVal_aug _ n i c h hvc.2.2]
      have htag_c₁ : num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) c₁ =
          num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) c :=
        (preserves_affine _ _ _ _
          (fun tr => tr = trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E)))
          (fun e => by have := trackIdx_injective e; cases this)).num_eq hvc.1 rfl
      have hwid_c₁ : ∀ t : Fin (kernelDim E),
          num (trackIdx (Track.boxWid idx t : Track k m (kernelDim E) (maxBoxCount E))) c₁ =
          num (trackIdx (Track.boxWid idx t : Track k m (kernelDim E) (maxBoxCount E))) c :=
        fun t => (preserves_affine _ _ _ _
          (fun tr => tr = trackIdx (Track.boxWid idx t : Track k m (kernelDim E) (maxBoxCount E)))
          (fun e => by have := trackIdx_injective e; cases this)).num_eq hvc.1 rfl
      have hoff_ne : ∀ i' : Fin m, i' ≠ i →
          num (trackIdx (Track.boxOff idx i' : Track k m (kernelDim E) (maxBoxCount E))) c₁ =
          num (trackIdx (Track.boxOff idx i' : Track k m (kernelDim E) (maxBoxCount E))) c :=
        fun i' hi' => (preserves_affine _ _ _ _
          (fun tr => tr = trackIdx (Track.boxOff idx i' : Track k m (kernelDim E) (maxBoxCount E)))
          (fun e => by
            have := trackIdx_injective e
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
    affineStage (rhsCoef (augCoef P.baseNum i)) (augConst P.baseNum n i)
      (trackIdx (Track.boxOff idx i : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx_ne_zero (by simp)))).out cs₂
  -- Stage 4: nonempty := 1
  set cs₄ := (affineStage 0 1
    (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E)))
    (trackIdx_ne_zero (by simp))).out cs₃
  have hv₄ : ValidTape E h cs₄ :=
    validTape_of_preserves E (linTime_affine _ _ _ _)
      (preserves_affine _ _ _ _ _ fun ⟨_, h'⟩ => by have := trackIdx_injective h'; cases this) hv₃
  have hne₄ : num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) cs₄ = 1 := by
    have haff : affVal (0 : Fin (W E) → ℤ) 1 cs₃ = 1 := by simp [affVal]
    rw [affineStage_affVal _ _ _ (ne_nil_of_marked hv₃.1)
          (by rw [haff]; exact inRange_one E hv₃.2.1), haff]
  have htag₄ : num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) cs₄ =
      (shapeCode n.fixed l : ℤ) := by
    have hp := (preserves_affine 0 1
      (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx_ne_zero (by simp))
      (fun tr => tr = trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E)))
      (fun e => by have := trackIdx_injective e; cases this)).num_eq hv₃.1 rfl
    exact hp.trans (htag₃.trans (htag₂.trans htag₁))
  have hwid₄ : ∀ t : Fin sel.length,
      num (trackIdx (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
        Track k m (kernelDim E) (maxBoxCount E))) cs₄ =
      (outerWidth (maxCoord ℚ (n.mat E) (n.rhs h)) sel.get t : ℤ) := by
    intro t
    have hp := (preserves_affine 0 1
      (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx_ne_zero (by simp))
      (fun tr => tr = trackIdx (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
        Track k m (kernelDim E) (maxBoxCount E)))
      (fun e => by have := trackIdx_injective e; cases this)).num_eq hv₃.1 rfl
    exact hp.trans ((hwid₃ _).trans (hwid₂ t (List.mem_finRange t)))
  have hoff₄ : ∀ i : Fin m,
      num (trackIdx (Track.boxOff idx i : Track k m (kernelDim E) (maxBoxCount E))) cs₄ =
      (P.baseNum *ᵥ n.rhs h) i := by
    intro i
    have hp := (preserves_affine 0 1
      (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx_ne_zero (by simp))
      (fun tr => tr = trackIdx (Track.boxOff idx i : Track k m (kernelDim E) (maxBoxCount E)))
      (fun e => by have := trackIdx_injective e; cases this)).num_eq hv₃.1 rfl
    exact hp.trans (hoff₃ i (List.mem_finRange i))
  have hdec : decodeSlot E cs₄ idx = some (leafAffineBox E h n) := by
    unfold decodeSlot
    have hpos : ¬ ((shapeCode n.fixed l : ℤ) ≤ 0) := by
      have := shapeCode_pos n.fixed l; omega
    simp only [htag₄, hpos, ↓reduceIte, Int.toNat_natCast,
      getElem?_shapeList_shapeCode n.fixed hperm, hl', implies_true, ↓reduceDIte,
      Option.some.injEq]
    change ({ dim := sel.length
              width := fun t => max 1 (num (trackIdx (Track.boxWid idx ⟨t.val, lt_of_lt_of_le t.isLt hlen⟩ :
                Track k m (kernelDim E) (maxBoxCount E))) cs₄).toNat
              width_pos := _
              den := P.den
              den_pos := P.den_pos
              offset := fun i => num (trackIdx (Track.boxOff idx i :
                Track k m (kernelDim E) (maxBoxCount E))) cs₄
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

/-- At a terminal leaf, `leafStage` writes `leafAffineBox E h n` into slot `idx` and sets
`nonempty = 1` iff `leafHasResidue E h n = true`. -/
theorem leafStage_spec {n : Node m} (hn : NodeValid E n)
    {h : Fin k → ℤ} {cs : List (Cell (W E))} (hr : NodeReady E n h cs)
    (idx : Fin (maxBoxCount E))
    (h0 : num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) cs = 0) :
    let l := leafOrder E h n
    let hl := mem_order (maxCoord ℚ (n.mat E) (n.rhs h))
    let cs' := (leafStage E n l hl idx).out cs
    ValidTape E h cs' ∧
    decodeSlot E cs' idx = (if leafHasResidue E h n then some (leafAffineBox E h n) else none) ∧
    num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) cs' =
      (if leafHasResidue E h n then 1
       else num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) cs) := by
  intro l hl
  let P := recovery (cmat ℚ (n.mat E)) hl
  have hperm : l.Perm (List.finRange m) := perm_order _
  let Inv : List (Cell (W E)) → Prop := fun c =>
    NodeReady E n h c ∧
    num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) c = 0 ∧
    num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) c =
      num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) cs
  let Q : List (Cell (W E)) → Bool → Prop := fun cs' _ =>
    ValidTape E h cs' ∧
    decodeSlot E cs' idx = (if leafHasResidue E h n then some (leafAffineBox E h n) else none) ∧
    num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) cs' =
      (if leafHasResidue E h n then 1
       else num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) cs)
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
          num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) (S.out c) =
          num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c :=
        fun j => hP.num_eq hc.1.1.1
          ⟨fun e => absurd (trackIdx_injective e) (by simp),
           fun e => absurd (trackIdx_injective e) (by simp),
           fun e => absurd (trackIdx_injective e) (by simp)⟩
      refine ⟨⟨validTape_of_preserves E hL
          (hP.mono fun _ ⟨_, h'⟩ =>
            ⟨fun e => absurd (trackIdx_injective (h'.symm.trans e)) (by simp),
             fun e => absurd (trackIdx_injective (h'.symm.trans e)) (by simp),
             fun e => absurd (trackIdx_injective (h'.symm.trans e)) (by simp)⟩) hc.1.1,
        fun j => by rw [hmax j]; exact hc.1.2.1 j,
        fun j => by rw [hmax j]; exact hc.1.2.2 j⟩, ?_, ?_⟩
      · exact (hP.num_eq hc.1.1.1
          ⟨fun e => absurd (trackIdx_injective e) (by simp),
           fun e => absurd (trackIdx_injective e) (by simp),
           fun e => absurd (trackIdx_injective e) (by simp)⟩).trans hc.2.1
      · exact (hP.num_eq hc.1.1.1
          ⟨fun e => absurd (trackIdx_injective e) (by simp),
           fun e => absurd (trackIdx_injective e) (by simp),
           fun e => absurd (trackIdx_injective e) (by simp)⟩).trans hc.2.2)
    (fun r hr_eq _ c hc => by
      have hred : (fun i => (r i : ℤ)) =
          (fun i => (reduce P.den (P.baseNum *ᵥ n.rhs h) i : ℤ)) :=
        funext fun i => by dsimp only [P]; rw [hr_eq i (List.mem_finRange i)]; rfl
      have hres_eq : residues P.den (fun i => (r i : ℤ)) P.coefNum =
          recResidues (leafRecovery E h n) (n.rhs h) := by
        rw [hred]
        exact residues_reduce P.den_pos
      have hcond : (residues P.den (fun i => (r i : ℤ)) P.coefNum).Nonempty ↔
          leafHasResidue E h n = true := by
        rw [hres_eq, leafHasResidue_eq_true_iff]
        rfl
      by_cases hne : (residues P.den (fun i => (r i : ℤ)) P.coefNum).Nonempty
      · have htrue : leafHasResidue E h n = true := hcond.1 hne
        simp only [Q, hne, ↓reduceIte, htrue]
        exact writeLeafStage_spec E hn hc.1 idx
      · have hfalse : leafHasResidue E h n = false := by
          cases hb : leafHasResidue E h n
          · rfl
          · exact absurd (hcond.2 hb) hne
        simp only [Q, hne, ↓reduceIte, hfalse, Bool.false_eq_true, constBitStage]
        exact ⟨hc.1.1, decodeSlot_eq_none_of_tag_zero E idx hc.2.1, hc.2.2⟩)
    ⟨hr, h0, rfl⟩

/-! ### Slot-interval helpers for `nodeStage_spec` -/

/-- The indices in `Fin s` lying in the half-open interval `[lo, hi)`, in increasing order. -/
def slotRange (s lo hi : ℕ) : List (Fin s) :=
  (List.finRange s).filter fun idx => decide (lo ≤ idx.val ∧ idx.val < hi)

private theorem mem_slotRange {s lo hi : ℕ} {idx : Fin s} :
    idx ∈ slotRange s lo hi ↔ lo ≤ idx.val ∧ idx.val < hi := by
  simp [slotRange]

private theorem slotRange_full (s : ℕ) : slotRange s 0 s = List.finRange s := by
  unfold slotRange
  refine List.filter_eq_self.2 fun idx _ => ?_
  simp [idx.isLt]

private theorem slotRange_eq_nil_of_ge {s lo hi : ℕ} (h : hi ≤ lo) :
    slotRange s lo hi = [] := by
  unfold slotRange
  rw [List.filter_eq_nil_iff]
  intro idx _
  simp only [decide_eq_true_eq, not_and, not_lt]
  intro hlo; omega

private theorem range_filter_split (n a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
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

private theorem map_finRange_val (s : ℕ) : (List.finRange s).map Fin.val = List.range s :=
  List.ext_getElem (by simp) (fun i _ _ => by simp)

private theorem slotRange_split (s a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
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

private theorem slotRange_singleton {s lo : ℕ} (hlo : lo < s) :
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

private theorem filterMap_slotRange_eq_nil {cs : List (Cell (W E))} {lo hi : ℕ}
    (h : ∀ idx : Fin (maxBoxCount E), lo ≤ idx.val → idx.val < hi →
      num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) cs = 0) :
    (slotRange (maxBoxCount E) lo hi).filterMap (decodeSlot E cs) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro idx hidx
  obtain ⟨hlo, hhi⟩ := mem_slotRange.1 hidx
  exact decodeSlot_eq_none_of_tag_zero E idx (h idx hlo hhi)

private theorem filterMap_slotRange_congr {cs cs' : List (Cell (W E))} {lo hi : ℕ}
    (h : ∀ idx : Fin (maxBoxCount E), lo ≤ idx.val → idx.val < hi →
      ∀ tr, isSlotTrack idx tr → num tr cs' = num tr cs) :
    (slotRange (maxBoxCount E) lo hi).filterMap (decodeSlot E cs') =
      (slotRange (maxBoxCount E) lo hi).filterMap (decodeSlot E cs) := by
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
    (slot₀ : ℕ) (hslot : slot₀ + uniformThreshold E ^ kernelDim (n.mat E) ≤ maxBoxCount E)
    {h : Fin k → ℤ} {cs : List (Cell (W E))} (hv : ValidTape E h cs)
    (hclr : ∀ idx : Fin (maxBoxCount E),
      slot₀ ≤ idx.val → idx.val < slot₀ + uniformThreshold E ^ kernelDim (n.mat E) →
      num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) cs = 0) :
    let cs' := (nodeStage E n slot₀ hslot).out cs
    let rl := (buildTree E h (uniformThreshold E) n).leaves.filter (leafHasResidue E h)
    ValidTape E h cs' ∧
    (slotRange (maxBoxCount E) slot₀ (slot₀ + uniformThreshold E ^ kernelDim (n.mat E))).filterMap
      (decodeSlot E cs') = rl.map (leafAffineBox E h) ∧
    num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) cs' =
      (if rl ≠ [] then 1
       else num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) cs) := by
  rw [nodeStage]
  dsimp only [Stage.seq]
  obtain ⟨hv_ev, hmb_ev, hfound_ev, hmax_ev⟩ := evalVerticesStage_spec E hn hv
  set cs₁ := (evalVerticesStage E n).out cs
  have hr₁ : NodeReady E n h cs₁ := ⟨hv_ev, hmb_ev, hmax_ev⟩
  have hne₁ : num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) cs₁ =
      num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) cs :=
    (preserves_evalVerticesStage E n).num_eq hv.1 (Or.inr (Or.inl rfl))
  have hclr₁ : ∀ idx : Fin (maxBoxCount E),
      slot₀ ≤ idx.val → idx.val < slot₀ + uniformThreshold E ^ kernelDim (n.mat E) →
      num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) cs₁ = 0 :=
    fun idx hlo hhi =>
      ((preserves_evalVerticesStage E n).num_eq hv.1 (Or.inr (Or.inr ⟨idx, Or.inl rfl⟩))).trans
        (hclr idx hlo hhi)
  have hzero_out : (notStage (zeroStage (trackIdx (Track.found :
      Track k m (kernelDim E) (maxBoxCount E))))).out cs₁ = cs₁ := by
    simp [notStage_out, zeroStage_out]
  have hzero_bit : (notStage (zeroStage (trackIdx (Track.found :
      Track k m (kernelDim E) (maxBoxCount E))))).bit cs₁ =
      decide (feasible ℚ (n.mat E) (n.rhs h)).Nonempty := by
    rw [notStage_bit, zeroStage_bit, hfound_ev]
    by_cases hne : (feasible ℚ (n.mat E) (n.rhs h)).Nonempty <;> simp [hne]
  dsimp only [branchStage]
  rw [hzero_bit, hzero_out]
  by_cases hfeas : (feasible ℚ (n.mat E) (n.rhs h)).Nonempty
  · simp only [hfeas, decide_true, ↓reduceIte]
    let InvS : List (Cell (W E)) → Prop := fun c =>
      NodeReady E n h c ∧
      (∀ idx : Fin (maxBoxCount E),
        slot₀ ≤ idx.val → idx.val < slot₀ + uniformThreshold E ^ kernelDim (n.mat E) →
        num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) c = 0) ∧
      num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) c =
        num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) cs
    let Q : List (Cell (W E)) → Bool → Prop := fun cs' _ =>
      let rl := (buildTree E h (uniformThreshold E) n).leaves.filter (leafHasResidue E h)
      ValidTape E h cs' ∧
      (slotRange (maxBoxCount E) slot₀ (slot₀ + uniformThreshold E ^ kernelDim (n.mat E))).filterMap
        (decodeSlot E cs') = rl.map (leafAffineBox E h) ∧
      num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) cs' =
        (if rl ≠ [] then 1
         else num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) cs)
    have hInvS_scr1 : ∀ (S : Stage (W E)) (C : ℕ), LinTime S C →
        Preserves S (fun tr => tr ≠ trackIdx (Track.scr1 :
          Track k m (kernelDim E) (maxBoxCount E))) →
        ∀ c, InvS c → InvS (S.out c) := fun S C hL hP c hc =>
      ⟨nodeReady_of_preserves_scr1 E hL hP hc.1,
       fun idx hlo hhi =>
         (hP.num_eq hc.1.1.1 (fun e => absurd (trackIdx_injective e) (by simp))).trans
           (hc.2.1 idx hlo hhi),
       (hP.num_eq hc.1.1.1 (fun e => absurd (trackIdx_injective e) (by simp))).trans hc.2.2⟩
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
    -- Now `l = (List.finRange m).insertionSort ... = order (maxCoord ...) = leafOrder E h n`
    have hl_eq : (List.finRange m).insertionSort
        (fun i j => toLex (maxCoord ℚ (n.mat E) (n.rhs h) i, i) ≤
          toLex (maxCoord ℚ (n.mat E) (n.rhs h) j, j)) = leafOrder E h n := rfl
    have hall : ∀ i : Fin m, i ∈ leafOrder E h n := mem_order _
    simp only [hl_eq, hall, implies_true, ↓reduceDIte]
    let M := maxCoord ℚ (n.mat E) (n.rhs h)
    let sel := select (cmat ℚ (n.mat E)) (leafOrder E h n)
    refine findFirstBranch_spec
      (fun j => decide (M j < (uniformThreshold E : ℚ)))
      (ltKStage E) sel _ _ InvS Q
      (fun a _ c' _ hc' => by
        obtain ⟨C, hC⟩ := linTime_ltKStage E a
        exact hInvS_scr1 _ C hC (preserves_ltKStage E a) c' hc')
      (fun a _ c' _ hc' => ltKStage_spec E hc'.1 a)
      (fun hnone c' _ hc' => ?_)
      (fun j hj hfound c' _ hc' => ?_)
      hc.1.1.1 hc
    · -- Terminal leaf case: `sel.find? ... = none`
      have htree : (buildTree E h (uniformThreshold E) n).leaves = [n] := by
        rw [buildTree, ite_eq_left_iff.2 (fun h' => absurd hfeas h')]
        dsimp only
        have hnone' : (select ((n.mat E).map (Int.cast : ℤ → ℚ)) (order M)).find?
            (fun j => decide (M j < (uniformThreshold E : ℚ))) = none := hnone
        rw [hnone']
        simp [BranchTree.leaves]
      have hpow1 : 1 ≤ uniformThreshold E ^ kernelDim (n.mat E) :=
        Nat.one_le_pow _ _ (one_le_uniformThreshold E)
      have hidx_lt : slot₀ < maxBoxCount E := by omega
      let idx₀ : Fin (maxBoxCount E) := ⟨slot₀, hidx_lt⟩
      obtain ⟨hv_l, hdec_l, hne_l⟩ := leafStage_spec E hn hc'.1 idx₀
        (hc'.2.1 idx₀ le_rfl (show idx₀.val < slot₀ + uniformThreshold E ^ kernelDim (n.mat E) by
          simp only [idx₀]; omega))
      set c_out := (leafStage E n (leafOrder E h n) hall idx₀).out c'
      have hrest_clr : ∀ idx : Fin (maxBoxCount E),
          slot₀ + 1 ≤ idx.val → idx.val < slot₀ + uniformThreshold E ^ kernelDim (n.mat E) →
          num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) c_out = 0 := by
        intro idx hlo hhi
        have hp := (preserves_leafStage E n (leafOrder E h n) hall idx₀ le_rfl
          (show idx₀.val < slot₀ + 1 by simp [idx₀])).num_eq hc'.1.1.1
          (Or.inr ⟨idx, Or.inr hlo, Or.inl rfl⟩)
        exact hp.trans (hc'.2.1 idx (by omega) hhi)
      have hfm : (slotRange (maxBoxCount E) slot₀
            (slot₀ + uniformThreshold E ^ kernelDim (n.mat E))).filterMap (decodeSlot E c_out) =
          (if leafHasResidue E h n then [leafAffineBox E h n] else []) := by
        rw [slotRange_split (maxBoxCount E) slot₀ (slot₀ + 1)
              (slot₀ + uniformThreshold E ^ kernelDim (n.mat E)) (by omega) (by omega),
            List.filterMap_append,
            filterMap_slotRange_eq_nil E hrest_clr, List.append_nil,
            slotRange_singleton hidx_lt]
        simp only [List.filterMap_cons, List.filterMap_nil]
        rw [show (⟨slot₀, hidx_lt⟩ : Fin (maxBoxCount E)) = idx₀ from rfl, hdec_l]
        cases leafHasResidue E h n <;> rfl
      dsimp only [Q]
      rw [htree]
      refine ⟨hv_l, ?_, ?_⟩
      · rw [hfm]
        cases hb : leafHasResidue E h n <;> simp [hb]
      · rw [hne_l, hc'.2.2]
        cases hb : leafHasResidue E h n <;> simp [hb]
    · -- Splitting case: `sel.find? ... = some j`
      have hltK : M j < (uniformThreshold E : ℚ) := by
        have := List.find?_some hfound
        simpa using this
      have hM0 : 0 ≤ M j := by
        have hD : (0 : ℚ) < vertexDen E := by exact_mod_cast vertexDen_pos E
        have h0 : (0 : ℚ) ≤ (num (trackIdx (Track.maxC j : Track k m (kernelDim E) (maxBoxCount E))) c' : ℤ) := by
          exact_mod_cast (hc'.1.2.1 j).1
        rw [hc'.1.2.2 j] at h0
        exact nonneg_of_mul_nonneg_right h0 hD
      have hfl_lt : Nat.floor (M j) < uniformThreshold E :=
        (Nat.floor_lt hM0).2 hltK
      refine matchNatFrom_spec (ltSuccStage E j) 0 (uniformThreshold E) (Nat.floor (M j)) _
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
        kernelDim_insert_add_one hj
      let d' := kernelDim (augMat E (insert j n.fixed))
      let stride := uniformThreshold E ^ d'
      have hpow : uniformThreshold E * stride = uniformThreshold E ^ kernelDim (n.mat E) := by
        change uniformThreshold E * uniformThreshold E ^ d' = _
        rw [← hdim, pow_succ, mul_comm]
      have hchild_slot : ∀ t, t < uniformThreshold E →
          slot₀ + t * uniformThreshold E ^ kernelDim ((n.fix j t).mat E) +
            uniformThreshold E ^ kernelDim ((n.fix j t).mat E) ≤ maxBoxCount E := by
        intro t ht
        have hmul : (t + 1) * stride ≤ uniformThreshold E * stride :=
          Nat.mul_le_mul_right _ ht
        have hs : uniformThreshold E ^ kernelDim ((n.fix j t).mat E) = stride := by
          simp only [Node.mat, Node.fix, stride, d']
        rw [hs]; linarith
      let child : (t : ℕ) → t < uniformThreshold E → Stage (W E) := fun t ht =>
        nodeStage E (n.fix j t)
          (slot₀ + t * uniformThreshold E ^ kernelDim ((n.fix j t).mat E)) (hchild_slot t ht)
      have hseq_append : ∀ (A B : List (Stage (W E))) (x : List (Cell (W E))),
          (seqList (A ++ B)).out x = (seqList B).out ((seqList A).out x) := by
        intro A
        induction A with
        | nil => intro B x; rfl
        | cons a A ihA => intro B x; exact ihA B (a.out x)
      have hlt : ∀ {r : ℕ}, r ≤ Nat.floor (M j) + 1 →
          ∀ x : {t // t ∈ List.range r}, x.1 < uniformThreshold E :=
        fun _ x => by have := List.mem_range.1 x.2; omega
      have hseq_children : ∀ (r : ℕ) (hr_le : r ≤ Nat.floor (M j) + 1),
          let stages := (List.range r).attach.map fun x => child x.1 (hlt hr_le x)
          let c_out := (seqList stages).out c''
          let rl_r := ((List.range r).flatMap fun t =>
            (buildTree E h (uniformThreshold E) (n.fix j t)).leaves).filter (leafHasResidue E h)
          ValidTape E h c_out ∧
          (slotRange (maxBoxCount E) slot₀ (slot₀ + r * stride)).filterMap
            (decodeSlot E c_out) = rl_r.map (leafAffineBox E h) ∧
          (∀ idx : Fin (maxBoxCount E),
            slot₀ + r * stride ≤ idx.val →
            idx.val < slot₀ + uniformThreshold E ^ kernelDim (n.mat E) →
            num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) c_out = 0) ∧
          num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) c_out =
            (if rl_r ≠ [] then 1
             else num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) cs) := by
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
          have hr_ltK : r < uniformThreshold E := by omega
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
            kernelDim_fix_lt hj r
          have hstride_r : uniformThreshold E ^ kernelDim ((n.fix j r).mat E) = stride := by
            simp only [Node.mat, Node.fix, stride, d']
          have hhi_r : slot₀ + (r + 1) * stride ≤
              slot₀ + uniformThreshold E ^ kernelDim (n.mat E) := by
            have hmul : (r + 1) * stride ≤ uniformThreshold E * stride :=
              Nat.mul_le_mul_right _ hr_ltK
            linarith
          obtain ⟨hv_r, hfm_r, hne_r⟩ :=
            nodeStage_spec (nodeValid_fix E hn j hr_ltK)
              (slot₀ + r * uniformThreshold E ^ kernelDim ((n.fix j r).mat E))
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
                (buildTree E h (uniformThreshold E) (n.fix j t)).leaves).filter
                (leafHasResidue E h) =
              ((List.range r).flatMap fun t =>
                (buildTree E h (uniformThreshold E) (n.fix j t)).leaves).filter
                (leafHasResidue E h) ++
              ((buildTree E h (uniformThreshold E) (n.fix j r)).leaves.filter
                (leafHasResidue E h)) := by
            rw [List.range_succ, List.flatMap_append, List.filter_append]
            simp
          have hpres_r := preserves_nodeStage E (n.fix j r)
            (slot₀ + r * uniformThreshold E ^ kernelDim ((n.fix j r).mat E))
            (hchild_slot r hr_ltK)
          refine ⟨hv_r, ?_, ?_, ?_⟩
          · rw [hrl_split, List.map_append,
                slotRange_split (maxBoxCount E) slot₀ (slot₀ + r * stride) (slot₀ + (r + 1) * stride)
                  (Nat.le_add_right _ _) (by nlinarith),
                List.filterMap_append]
            congr 1
            · rw [filterMap_slotRange_congr E (cs := c_prev) (fun idx _ hhi tr htr =>
                hpres_r.num_eq hv_prev.1 (Or.inr ⟨idx, Or.inl (by rw [hstride_r]; exact hhi), htr⟩)),
                hfm_prev]
            · have hsum_eq : slot₀ + (r + 1) * stride =
                  slot₀ + r * uniformThreshold E ^ kernelDim ((n.fix j r).mat E) +
                    uniformThreshold E ^ kernelDim ((n.fix j r).mat E) := by
                rw [hstride_r]; ring
              rw [hsum_eq, ← hstride_r]
              exact hfm_r
          · intro idx hlo hhi
            have hlo' : slot₀ + r * uniformThreshold E ^ kernelDim ((n.fix j r).mat E) +
                uniformThreshold E ^ kernelDim ((n.fix j r).mat E) ≤ idx.val := by
              rw [hstride_r]; linarith
            exact (hpres_r.num_eq hv_prev.1 (Or.inr ⟨idx, Or.inr hlo', Or.inl rfl⟩)).trans
              (hclr_prev idx (by nlinarith) hhi)
          · rw [hrl_split, hne_r, hne_prev]
            by_cases h1 : ((buildTree E h (uniformThreshold E) (n.fix j r)).leaves.filter
                (leafHasResidue E h)) ≠ []
            · have h2 : (((List.range r).flatMap fun t =>
                  (buildTree E h (uniformThreshold E) (n.fix j t)).leaves).filter
                  (leafHasResidue E h)) ++
                ((buildTree E h (uniformThreshold E) (n.fix j r)).leaves.filter
                  (leafHasResidue E h)) ≠ [] := by
                intro e; exact h1 (List.append_eq_nil_iff.1 e).2
              simp [h1, h2]
            · simp only [ne_eq, not_not] at h1
              rw [h1, List.append_nil]
              simp
      obtain ⟨hv_ch, hfm_ch, hclr_ch, hne_ch⟩ := hseq_children (Nat.floor (M j) + 1) le_rfl
      have htree : (buildTree E h (uniformThreshold E) n).leaves =
          (List.range (Nat.floor (M j) + 1)).flatMap fun t =>
            (buildTree E h (uniformThreshold E) (n.fix j t)).leaves := by
        rw [buildTree, ite_eq_left_iff.2 (fun h' => absurd hfeas h')]
        dsimp only
        have hfound' : (select ((n.mat E).map (Int.cast : ℤ → ℚ))
            (order (maxCoord ℚ (n.mat E) (n.rhs h)))).find?
            (fun j => decide (maxCoord ℚ (n.mat E) (n.rhs h) j < (uniformThreshold E : ℚ))) =
            some j := hfound
        split
        · rename_i h'; rw [hfound'] at h'; cases h'
        · rename_i j' h'; rw [hfound'] at h'; cases h'
          simp [BranchTree.leaves, List.flatMap_map, M]
      have hbound_ch : slot₀ + (Nat.floor (M j) + 1) * stride ≤
          slot₀ + uniformThreshold E ^ kernelDim (n.mat E) := by
        have hmul : (Nat.floor (M j) + 1) * stride ≤ uniformThreshold E * stride :=
          Nat.mul_le_mul_right _ hfl_lt
        linarith
      have hstages_eq : ∀ {N : ℕ} (f g : {t // t ∈ List.range N} → Stage (W E)),
          (∀ x, f x = g x) →
          (seqList ((List.range N).attach.map f)).out c'' =
            (seqList ((List.range N).attach.map g)).out c'' :=
        fun _ _ hfg => congrArg (fun l => (seqList l).out c'') (List.map_congr_left fun x _ => hfg x)
      dsimp only [Q]
      rw [hstages_eq (g := fun x => child x.1 (hlt le_rfl x))]
      all_goals try (intro x; rfl)
      rw [htree]
      refine ⟨hv_ch, ?_, hne_ch⟩
      rw [slotRange_split (maxBoxCount E) slot₀ (slot₀ + (Nat.floor (M j) + 1) * stride)
            (slot₀ + uniformThreshold E ^ kernelDim (n.mat E)) (Nat.le_add_right _ _) hbound_ch,
          List.filterMap_append,
          filterMap_slotRange_eq_nil E hclr_ch, List.append_nil]
      exact hfm_ch
  · -- Empty relaxation case
    simp only [hfeas, decide_false, Bool.false_eq_true, ↓reduceIte, constBitStage]
    have htree : (buildTree E h (uniformThreshold E) n).leaves = [] := by
      rw [buildTree, ite_eq_right_iff.2 (fun h' => absurd h' hfeas)]
      simp [BranchTree.leaves]
    refine ⟨hv_ev, ?_, ?_⟩
    · rw [htree]
      exact filterMap_slotRange_eq_nil E hclr₁
    · rw [htree]; simp [hne₁]
termination_by kernelDim (n.mat E)

/-- **Correctness of `prepareStage E`**: on any `ValidTape E h cs`, decoding the output tape
recovers `Partition.partitionAffineBoxes E h` exactly, and the register bit is
`decide (partitionBoxes E h ≠ [])`. -/
theorem prepareStage_spec {h : Fin k → ℤ} {cs : List (Cell (W E))} (hv : ValidTape E h cs) :
    decodeBoxes E ((prepareStage E).out cs) = partitionAffineBoxes E h ∧
    (prepareStage E).bit cs = decide (partitionBoxes E h ≠ []) := by
  unfold prepareStage
  dsimp only [Stage.seq]
  -- Step 1: nonempty := 0
  set cs₁ := (affineStage 0 0
    (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E)))
    (trackIdx_ne_zero (by simp))).out cs
  have hv₁ : ValidTape E h cs₁ :=
    validTape_of_preserves E (linTime_affine _ _ _ _)
      (preserves_affine _ _ _ _ _ fun ⟨_, h'⟩ => by have := trackIdx_injective h'; cases this) hv
  have hne₁ : num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) cs₁ = 0 := by
    have haff : affVal (0 : Fin (W E) → ℤ) 0 cs = 0 := by simp [affVal]
    rw [affineStage_affVal _ _ _ (ne_nil_of_marked hv.1)
          (by rw [haff]; exact inRange_zero E hv.2.1), haff]
  -- Step 2: clear all `boxTag idx := 0`
  have hclr_loop : ∀ (idxs : List (Fin (maxBoxCount E))) (c : List (Cell (W E))),
      ValidTape E h c →
      let c' := (seqList (idxs.map fun idx =>
        affineStage 0 0 (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E)))
          (trackIdx_ne_zero (by simp)))).out c
      ValidTape E h c' ∧
      num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) c' =
        num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) c ∧
      (∀ idx ∈ idxs,
        num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) c' = 0) ∧
      (∀ idx ∉ idxs,
        num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) c' =
        num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) c) := by
    intro idxs
    induction idxs with
    | nil => intro c hvc; exact ⟨hvc, rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
    | cons idx idxs ih =>
      intro c hvc
      set c₁ := (affineStage 0 0
        (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E)))
        (trackIdx_ne_zero (by simp))).out c
      have hv_c₁ : ValidTape E h c₁ :=
        validTape_of_preserves E (linTime_affine _ _ _ _)
          (preserves_affine _ _ _ _ _ fun ⟨_, h'⟩ => by
            have := trackIdx_injective h'; cases this) hvc
      have hne_c₁ : num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) c₁ =
          num (trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E))) c :=
        (preserves_affine _ _ _ _
          (fun tr => tr = trackIdx (Track.nonempty : Track k m (kernelDim E) (maxBoxCount E)))
          (fun e => by have := trackIdx_injective e; cases this)).num_eq hvc.1 rfl
      have h0_c₁ : num (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E))) c₁ = 0 := by
        have haff : affVal (0 : Fin (W E) → ℤ) 0 c = 0 := by simp [affVal]
        rw [affineStage_affVal _ _ _ (ne_nil_of_marked hvc.1)
              (by rw [haff]; exact inRange_zero E hvc.2.1), haff]
      have hne_idx : ∀ idx' : Fin (maxBoxCount E), idx' ≠ idx →
          num (trackIdx (Track.boxTag idx' : Track k m (kernelDim E) (maxBoxCount E))) c₁ =
          num (trackIdx (Track.boxTag idx' : Track k m (kernelDim E) (maxBoxCount E))) c :=
        fun idx' hne => (preserves_affine _ _ _ _
          (fun tr => tr = trackIdx (Track.boxTag idx' : Track k m (kernelDim E) (maxBoxCount E)))
          (fun e => hne (Track.boxTag.inj (trackIdx_injective e)).symm)).num_eq hvc.1 rfl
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
  obtain ⟨hv₂, hne₂, hzero₂, _⟩ := hclr_loop (List.finRange (maxBoxCount E)) cs₁ hv₁
  set cs₂ := (seqList ((List.finRange (maxBoxCount E)).map fun idx =>
    affineStage 0 0 (trackIdx (Track.boxTag idx : Track k m (kernelDim E) (maxBoxCount E)))
      (trackIdx_ne_zero (by simp)))).out cs₁
  -- Step 3: `nodeStage` from root
  obtain ⟨_, hfm₃, hne₃⟩ := nodeStage_spec E (nodeValid_root E) 0 (root_slot_bound E) hv₂
    (fun idx _ _ => hzero₂ idx (List.mem_finRange idx))
  set cs₃ := (nodeStage E (Node.root m) 0 (root_slot_bound E)).out cs₂
  have hpow_root : 0 + uniformThreshold E ^ kernelDim ((Node.root m).mat E) = maxBoxCount E := by
    rw [zero_add, maxBoxCount, Node.mat, Node.root, kernelDim, kernel_augMat_empty (K := ℚ) E]
    rfl
  have hrl_eq : (buildTree E h (uniformThreshold E) (Node.root m)).leaves.filter
      (leafHasResidue E h) = retainedLeaves E h := rfl
  have hbox_ne_iff : (retainedLeaves E h ≠ []) ↔ (partitionBoxes E h ≠ []) := by
    simp [partitionBoxes_eq_map_leafBox]
  refine ⟨?_, ?_⟩
  · simp only [notStage_out, zeroStage_out]
    unfold decodeBoxes
    rw [hpow_root] at hfm₃
    rw [← slotRange_full (maxBoxCount E), hfm₃, hrl_eq]
    rfl
  · rw [notStage_bit, zeroStage_bit, hne₃, hrl_eq, hne₂, hne₁]
    by_cases hne : retainedLeaves E h ≠ []
    · simp [hne, hbox_ne_iff.1 hne]
    · simp only [ne_eq, not_not] at hne
      have hnil : partitionBoxes E h = [] := by
        rw [partitionBoxes_eq_map_leafBox, hne]; rfl
      simp [hne, hnil]

/-! ## Uniform bit-length bounds on offsets and widths -/

private theorem nodeValid_of_mem_buildTree_leaves {n : Node m} (hn : NodeValid E n)
    {h : Fin k → ℤ} {n' : Node m}
    (hmem : n' ∈ (buildTree E h (uniformThreshold E) n).leaves) : NodeValid E n' := by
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
      have hlt : maxCoord ℚ (n.mat E) (n.rhs h) j < (uniformThreshold E : ℚ) := by
        simpa using List.find?_some hfind
      have hM0 : 0 ≤ maxCoord ℚ (n.mat E) (n.rhs h) j := by
        obtain ⟨c, hc⟩ := hfeas
        exact ((mem_feasible.1 hc).2.2 j).trans (le_maxCoord hc j)
      have hfl : Nat.floor (maxCoord ℚ (n.mat E) (n.rhs h) j) < uniformThreshold E :=
        (Nat.floor_lt hM0).2 hlt
      simp only [BranchTree.leaves, List.flatMap_map, List.mem_flatMap,
        List.mem_range] at hmem
      obtain ⟨t, ht, hmem_t⟩ := hmem
      have _hdec : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) := kernelDim_fix_lt hj t
      exact nodeValid_of_mem_buildTree_leaves (nodeValid_fix E hn j (by omega)) hmem_t
  · simp [BranchTree.leaves] at hmem
termination_by kernelDim (n.mat E)

/-- Every retained `AffineBox` of `Partition.partitionAffineBoxes E h` has all offsets and side
lengths of bit length at most `inputLen h + headroom E` (i.e., `O_E(L)`). -/
theorem box_bitLengths (h : Fin k → ℤ) {B : AffineBox m} (hB : B ∈ partitionAffineBoxes E h) :
    (∀ i : Fin m, intLen (B.offset i) ≤ inputLen h + headroom E) ∧
    (∀ t : Fin B.dim, intLen (B.width t : ℤ) ≤ inputLen h + headroom E) := by
  unfold partitionAffineBoxes retainedLeaves at hB
  rw [List.mem_map] at hB
  obtain ⟨n, hn, rfl⟩ := hB
  have hleaf : n ∈ branchLeaves E h (uniformThreshold E) := List.mem_of_mem_filter hn
  have hnV : NodeValid E n := nodeValid_of_mem_buildTree_leaves E (nodeValid_root E) hleaf
  have h1 : 1 ≤ inputLen h + headroom E := by have := one_le_inputLen h; omega
  have hperm := perm_order (maxCoord ℚ (n.mat E) (n.rhs h))
  have hall := mem_order (maxCoord ℚ (n.mat E) (n.rhs h))
  refine ⟨fun i => ?_, fun t => ?_⟩
  · refine intLen_le_of_natAbs_lt h1 ?_
    have hlt := scale_mul_two_pow_lt (E := E) (h := h) (n := inputLen h + headroom E) le_rfl
    calc (((leafRecovery E h n).baseNum *ᵥ n.rhs h) i).natAbs
        ≤ matRowBound (leafRecovery E h n).baseNum * uniformThreshold E * 2 ^ inputLen h :=
          natAbs_mulVec_augRhs_le _ n h (one_le_uniformThreshold E) hnV i
      _ ≤ maxMatBound E * uniformThreshold E * 2 ^ inputLen h :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (matRowBound_baseNum_le E n.fixed hperm hall))
      _ ≤ scaleConst E * 2 ^ inputLen h :=
          Nat.mul_le_mul_right _ (by unfold scaleConst; nlinarith)
      _ < 2 ^ (inputLen h + headroom E - 1) := hlt
  · refine intLen_le_of_natAbs_lt h1 ?_
    have hne : (feasible ℚ (n.mat E) (n.rhs h)).Nonempty :=
      (relax_nonempty_iff).1 (leaf_relax_nonempty (Node.root m) n hleaf)
    let sel := select (cmat ℚ (n.mat E)) (leafOrder E h n)
    obtain ⟨c, hc, hcj⟩ := exists_feasible_maxCoord (feasible_nonempty_iff.1 hne) (sel.get t)
    obtain ⟨⟨B₀, hB₀, rfl⟩, hmem⟩ := mem_feasible.1 hc
    have hD : (0 : ℚ) < vertexDen E := by exact_mod_cast vertexDen_pos E
    have hD1 : (1 : ℚ) ≤ vertexDen E := by exact_mod_cast vertexDen_pos E
    have hM_le : maxCoord ℚ (n.mat E) (n.rhs h) (sel.get t) ≤
        ((vertexNum E n.fixed B₀ *ᵥ n.rhs h) (sel.get t) : ℚ) := by
      have hnn : 0 ≤ cand ℚ (n.mat E) (n.rhs h) B₀ (sel.get t) := hmem.2 (sel.get t)
      rw [← hcj, cast_vertexNum_mulVec]
      exact le_mul_of_one_le_left hnn hD1
    have hfl_le : Nat.floor (maxCoord ℚ (n.mat E) (n.rhs h) (sel.get t)) ≤
        ((vertexNum E n.fixed B₀ *ᵥ n.rhs h) (sel.get t)).natAbs := by
      have hnn : 0 ≤ (vertexNum E n.fixed B₀ *ᵥ n.rhs h) (sel.get t) :=
        ((cand_mem_poly_iff E n B₀ h).1 hmem).2 (sel.get t)
      have hcast : (((vertexNum E n.fixed B₀ *ᵥ n.rhs h) (sel.get t)).natAbs : ℚ) =
          ((vertexNum E n.fixed B₀ *ᵥ n.rhs h) (sel.get t) : ℚ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn]
      exact Nat.floor_le_of_le (hcast.symm ▸ hM_le)
    have hbd : ((vertexNum E n.fixed B₀ *ᵥ n.rhs h) (sel.get t)).natAbs ≤
        maxMatBound E * uniformThreshold E * 2 ^ inputLen h :=
      (natAbs_mulVec_augRhs_le _ n h (one_le_uniformThreshold E) hnV (sel.get t)).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (matRowBound_vertexNum_le E n.fixed B₀)))
    have h1pow : 1 ≤ 2 ^ inputLen h := Nat.one_le_pow _ _ (by norm_num)
    have hlt := scale_mul_two_pow_lt (E := E) (h := h) (n := inputLen h + headroom E) le_rfl
    change ((outerWidth (maxCoord ℚ (n.mat E) (n.rhs h)) sel.get t : ℤ)).natAbs < _
    simp only [Int.natAbs_natCast, outerWidth]
    have hsc : maxMatBound E * uniformThreshold E + 1 ≤ scaleConst E := by
      unfold scaleConst; nlinarith
    calc Nat.floor (maxCoord ℚ (n.mat E) (n.rhs h) (sel.get t)) + 1
        ≤ maxMatBound E * uniformThreshold E * 2 ^ inputLen h + 1 := by omega
      _ ≤ (maxMatBound E * uniformThreshold E + 1) * 2 ^ inputLen h := by nlinarith
      _ ≤ scaleConst E * 2 ^ inputLen h := Nat.mul_le_mul_right _ hsc
      _ < 2 ^ (inputLen h + headroom E - 1) := hlt

/-! ## End-to-end deterministic linear-time execution (`geometry:box`) -/

/-- **End-to-end deterministic run**: for a fixed matrix `E`, there is a constant `C_E` depending
only on `E` such that for every input `h : Fin k → ℤ`, the fixed program `prepareProg E` runs
deterministically (zero random draws) on the encoded input tape `initTape … (inputLen h) h` in at
most `C_E * inputLen h` bit steps, leaves `decide (partitionBoxes E h ≠ [])` in the register, and
writes a tape whose decoded box list is `Partition.partitionAffineBoxes E h`. -/
theorem prepareProg_runs :
    ∃ C_E : ℕ, ∀ (h : Fin k → ℤ) (E₀ : List Bool) (b : Bool) (ω : Cost.Stream),
      ∃ cs_out time,
        Runs (prepareProg E)
          ⟨E₀, physR (initTape k m (kernelDim E) (maxBoxCount E) (inputLen h) h), b⟩
          ω ⟨rest cs_out E₀, [], decide (partitionBoxes E h ≠ [])⟩ 0 time ∧
        time ≤ C_E * inputLen h ∧
        decodeBoxes E cs_out = partitionAffineBoxes E h := by
  obtain ⟨C_p, hC_p⟩ := linTime_prepareStage E
  let C_E := 2 * W E + 1 + headroom E * (8 * W E + 3) + 3 + C_p * (1 + headroom E)
  refine ⟨C_E, fun h E₀ b ω => ?_⟩
  let cs₀ := initTape k m (kernelDim E) (maxBoxCount E) (inputLen h) h
  have hL : 1 ≤ inputLen h := one_le_inputLen h
  have hm₀ : Marked cs₀ := marked_initTape k m (kernelDim E) (maxBoxCount E) hL h
  have hr₀ : Runs (.scan (.step .right)) ⟨E₀, physR cs₀, b⟩ ω ⟨rest cs₀ E₀, [], b⟩ 0
      (2 * (W E * cs₀.length) + 1) :=
    runs_toRest cs₀ E₀ b ω
  have hr₁ := (fullPrepareStage E).runs hm₀ E₀ b (shiftBits 0 ω)
  have hruns := Runs.seq hr₀ hr₁
  -- Verify `ValidTape E h` after `extendManyStage (headroom E)`
  set cs_ext := (extendManyStage (w := W E) (headroom E)).out cs₀
  have hlen_ext : cs_ext.length = inputLen h + headroom E := by
    rw [extendManyStage_length (headroom E) hm₀, length_initTape]
  have hv_ext : ValidTape E h cs_ext := by
    refine ⟨(extendManyStage (headroom E)).marked cs₀ hm₀, hlen_ext.ge, fun r => ?_⟩
    rw [extendManyStage_num (headroom E) hm₀ (trackIdx_ne_zero (by simp))]
    have hR : InRange (inputLen h) (h r) := by
      refine inRange_of_natAbs_lt ?_
      have h1 := natAbs_lt_two_pow_intLen (h r)
      have h2 := intLen_le_inputLen h r
      exact h1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact num_initTape_rhs k m (kernelDim E) (maxBoxCount E) hL h r hR
  obtain ⟨hdec, hbit⟩ := prepareStage_spec E hv_ext
  have htime_p := (hC_p cs_ext hv_ext.1).2
  rw [hlen_ext] at htime_p
  refine ⟨(fullPrepareStage E).out cs₀,
    (2 * (W E * cs₀.length) + 1) + (fullPrepareStage E).time cs₀, ?_, ?_, hdec⟩
  · rw [← hbit]
    exact hruns
  · have hlen₀ : cs₀.length = inputLen h := length_initTape _ _ _ _ _ _
    have ht_ext : (extendManyStage (w := W E) (headroom E)).time cs₀ =
        headroom E * (8 * W E + 3) + 3 := extendManyStage_time _ _
    have hmul_p : C_p * (inputLen h + headroom E) ≤ C_p * (1 + headroom E) * inputLen h := by
      have hle : inputLen h + headroom E ≤ (1 + headroom E) * inputLen h := by nlinarith
      calc C_p * (inputLen h + headroom E)
          ≤ C_p * ((1 + headroom E) * inputLen h) := Nat.mul_le_mul_left _ hle
        _ = C_p * (1 + headroom E) * inputLen h := by ring
    show 2 * (W E * cs₀.length) + 1 +
      ((extendManyStage (w := W E) (headroom E)).time cs₀ + (prepareStage E).time cs_ext) ≤
      C_E * inputLen h
    rw [hlen₀, ht_ext]
    dsimp only [C_E]
    nlinarith

/-- **Proposition (Box representation, with deterministic linear-time preparation)**
(`geometry:box`): for a fixed integer matrix `E`, there exist constants `s_E`, `η_E > 0`, `pad_E`,
and `C_E` depending only on `E` such that:
1. For every `h : Fin k → ℤ`, the fixed bit program `prepareProg E` constructs
   `bs_aff = Partition.partitionAffineBoxes E h` deterministically in at most `C_E * inputLen h`
   bit operations, signaling `decide (bs_aff ≠ [])` in the register, and every box in `bs_aff` has
   offsets and side lengths of bit length at most `inputLen h + pad_E`.
2. Whenever `relax E h` is bounded, `bs = bs_aff.map AffineBox.toBox` has length at most `s_E`,
   dimension at most `dim ker E`, partitions `fiber E h` through valid tuples, retains only
   nonempty boxes, satisfies the uniform density lower bound `η_E`, and is empty iff `fiber E h`
   is empty. -/
theorem box_representation_linear_time :
    ∃ (s_E pad_E C_E : ℕ) (η_E : ℝ), 0 < η_E ∧
      (∀ (h : Fin k → ℤ) (E₀ : List Bool) (b : Bool) (ω : Cost.Stream),
        ∃ cs_out time,
          Runs (prepareProg E)
            ⟨E₀, physR (initTape k m (kernelDim E) (maxBoxCount E) (inputLen h) h), b⟩
            ω ⟨rest cs_out E₀, [], decide (partitionBoxes E h ≠ [])⟩ 0 time ∧
          time ≤ C_E * inputLen h ∧
          decodeBoxes E cs_out = partitionAffineBoxes E h) ∧
      (∀ (h : Fin k → ℤ) (B : AffineBox m), B ∈ partitionAffineBoxes E h →
        (∀ i : Fin m, intLen (B.offset i) ≤ inputLen h + pad_E) ∧
        (∀ t : Fin B.dim, intLen (B.width t : ℤ) ≤ inputLen h + pad_E)) ∧
      (∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) →
        let bs := partitionBoxes E h
        bs.length ≤ s_E ∧
          Box.maxDim bs ≤ kernelDim E ∧
          Box.Represents bs (fiber E h) ∧
          Box.Retained bs ∧
          Box.DensityBound bs η_E ∧
          (fiber E h = ∅ ↔ bs = [])) := by
  obtain ⟨C_E, hrun⟩ := prepareProg_runs E
  exact ⟨maxBoxCount E, headroom E, C_E, minDensity E, minDensity_pos E,
    hrun, fun h _ hB => box_bitLengths E h hB,
    fun _ hb =>
      ⟨partitionBoxes_length_le E _,
       partitionBoxes_maxDim_le E _,
       partitionBoxes_represents hb,
       partitionBoxes_retained hb,
       partitionBoxes_densityBound hb,
       partitionBoxes_eq_nil_iff hb⟩⟩

end Correctness

/-! ## Boundary examples -/

section Examples

/-- Zero columns (`m = 0`, `E = 0`): for every right-hand side the fixed program runs
deterministically in at most `C_E * inputLen h` steps and decodes at most one box. -/
example :
    let E : Matrix (Fin 1) (Fin 0) ℤ := 0
    ∃ C_E : ℕ, ∀ (h : Fin 1 → ℤ) (E₀ : List Bool) (b : Bool) (ω : Cost.Stream),
      ∃ cs_out time,
        Runs (prepareProg E)
          ⟨E₀, physR (initTape 1 0 (kernelDim E) (maxBoxCount E) (inputLen h) h), b⟩
          ω ⟨rest cs_out E₀, [], decide (partitionBoxes E h ≠ [])⟩ 0 time ∧
        time ≤ C_E * inputLen h ∧
        (decodeBoxes E cs_out).length ≤ 1 := by
  intro E
  have hdim : kernelDim E = 0 := Nat.eq_zero_of_le_zero (kernelDim_le E)
  obtain ⟨C_E, hrun⟩ := prepareProg_runs E
  refine ⟨C_E, fun h E₀ b ω => ?_⟩
  obtain ⟨cs_out, time, hr, ht, hdec⟩ := hrun h E₀ b ω
  refine ⟨cs_out, time, hr, ht, ?_⟩
  rw [hdec]
  simpa [maxBoxCount_eq_one_of_kernelDim_zero hdim] using partitionAffineBoxes_length_le E h

/-- Inconsistent system (`x₀ + x₁ = -1`): the run ends with register `false` and an empty
decoded box list. -/
example :
    let E : Matrix (Fin 1) (Fin 2) ℤ := !![1, 1]
    let h : Fin 1 → ℤ := ![-1]
    ∃ C_E : ℕ, ∀ (E₀ : List Bool) (b : Bool) (ω : Cost.Stream),
      ∃ cs_out time,
        Runs (prepareProg E)
          ⟨E₀, physR (initTape 1 2 (kernelDim E) (maxBoxCount E) (inputLen h) h), b⟩
          ω ⟨rest cs_out E₀, [], false⟩ 0 time ∧
        time ≤ C_E * inputLen h ∧
        decodeBoxes E cs_out = [] := by
  intro E h
  have hrel : relax E h = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have h0 := congrFun hx.1 0
    simp [E, h, mulVec, dotProduct, Fin.sum_univ_two] at h0
    have := hx.2 0; have := hx.2 1
    linarith
  have hb : Bornology.IsBounded (relax E h) := by
    rw [hrel]; exact Bornology.isBounded_empty
  have hf : fiber E h = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have := cast_mem_relax hx
    rw [hrel] at this
    exact this
  have hnil : partitionBoxes E h = [] := (partitionBoxes_eq_nil_iff hb).1 hf
  have hanil : partitionAffineBoxes E h = [] := by
    simpa [partitionBoxes] using hnil
  obtain ⟨C_E, hrun⟩ := prepareProg_runs E
  refine ⟨C_E, fun E₀ b ω => ?_⟩
  obtain ⟨cs_out, time, hr, ht, hdec⟩ := hrun h E₀ b ω
  rw [hnil] at hr
  exact ⟨cs_out, time, by simpa using hr, ht, hdec.trans hanil⟩

/-- Positive-dimensional bounded system (`x₀ + x₁ = 5`): the run ends with register `true`, a
nonempty decoded box list, and every decoded offset and width of bit length at most
`inputLen h + headroom E`. -/
example :
    let E : Matrix (Fin 1) (Fin 2) ℤ := !![1, 1]
    let h : Fin 1 → ℤ := ![5]
    ∃ C_E : ℕ, ∀ (E₀ : List Bool) (b : Bool) (ω : Cost.Stream),
      ∃ cs_out time,
        Runs (prepareProg E)
          ⟨E₀, physR (initTape 1 2 (kernelDim E) (maxBoxCount E) (inputLen h) h), b⟩
          ω ⟨rest cs_out E₀, [], true⟩ 0 time ∧
        time ≤ C_E * inputLen h ∧
        decodeBoxes E cs_out ≠ [] ∧
        ∀ B ∈ decodeBoxes E cs_out,
          (∀ i : Fin 2, intLen (B.offset i) ≤ inputLen h + headroom E) ∧
          (∀ t : Fin B.dim, intLen (B.width t : ℤ) ≤ inputLen h + headroom E) := by
  intro E h
  have hb : Bornology.IsBounded (relax E h) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨5, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    have h0 := congrFun hx.1 0
    simp [E, h, mulVec, dotProduct, Fin.sum_univ_two] at h0
    have hnn0 := hx.2 0; have hnn1 := hx.2 1
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.2 j)]
    fin_cases j <;> dsimp <;> linarith
  have hne : (fiber E h).Nonempty := by
    refine ⟨![5, 0], ?_⟩
    funext i; fin_cases i; simp [E, h, mulVec, dotProduct, Fin.sum_univ_two]
  have hnil : partitionBoxes E h ≠ [] := fun h0 =>
    hne.ne_empty ((partitionBoxes_eq_nil_iff hb).2 h0)
  have hanil : partitionAffineBoxes E h ≠ [] := fun h0 => hnil (by simp [partitionBoxes, h0])
  obtain ⟨C_E, hrun⟩ := prepareProg_runs E
  refine ⟨C_E, fun E₀ b ω => ?_⟩
  obtain ⟨cs_out, time, hr, ht, hdec⟩ := hrun h E₀ b ω
  refine ⟨cs_out, time, by simpa [hnil] using hr, ht, hdec ▸ hanil, fun B hB => ?_⟩
  rw [hdec] at hB
  exact box_bitLengths E h hB

end Examples

end Prepare

end LinearFiber
