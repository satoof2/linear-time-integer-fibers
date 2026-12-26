module

public import LinearFiber.FairReset
public import LinearFiber.LeftDecode
public import LinearFiber.SlotWidths

@[expose] public section

namespace LinearFiber.EarlyControl

open LinearFiber.Cost LinearFiber.Arithmetic LinearFiber.TrialCost
open LinearFiber.Fair LinearFiber.Fair.Tape LinearFiber.FairReset
open LinearFiber.Padding LinearFiber.Prefix LinearFiber.Boundary
open LinearFiber.FairIntegration LinearFiber.Bounded LinearFiber.Main

/-- Each right-stack cell is one pending draw. A set register suppresses further draws. -/
def body : Prog := .seq (.branch .skip .draw) (.step .pop)

variable (L : List Bool) (v : ℕ → Bool)

theorem draw_step (R : List Bool) :
    Runs body ⟨L, true :: R, false⟩ v ⟨L, R, v 0⟩ 1 3 :=
  Runs.seq (t := ⟨L, true :: R, v 0⟩) (n := 1) (c := 2) (.branch (by exact Runs.draw)) .step

theorem discard_step (R : List Bool) :
    Runs body ⟨L, true :: R, true⟩ v ⟨L, R, true⟩ 0 2 :=
  Runs.seq (t := ⟨L, true :: R, true⟩) (n := 0) (c := 1) (.branch (by exact Runs.skip)) .step

theorem cleanup (d : ℕ) :
    Runs (.scan body) ⟨L, List.replicate d true, true⟩ v ⟨L, [], true⟩ 0 (3*d+1) := by
  induction d with
  | zero => exact .done rfl
  | succ d ih =>
    rw [List.replicate_succ, show 3*(d+1)+1 = (0+1+1)+(3*d+1)+1 by omega]
    exact Runs.more (m := 0) (by simp) (discard_step L v _) (by rw [shiftBits_zero_eq]; exact ih)

theorem zeros_run (d : ℕ) (h : ∀ i < d, v i = false) :
    Runs (.scan body) ⟨L, List.replicate d true, false⟩ v ⟨L, [], false⟩ d (3*d+d+1) := by
  induction d generalizing v with
  | zero => exact .done rfl
  | succ d ih =>
    have r := ih (shiftBits 1 v) (fun i hi => h (1+i) (by omega))
    rw [List.replicate_succ, show 3*(d+1)+(d+1)+1 = (1+1+1)+(3*d+d+1)+1 by omega,
      Nat.add_comm d 1]
    exact Runs.more (n := 1) (by simp) (draw_step L v _) (by
      rw [h 0 (by omega)]
      exact r)

theorem first_run (d t : ℕ) (ht : t < d) (one : v t = true) (h : ∀ i < t, v i = false) :
    Runs (.scan body) ⟨L, List.replicate d true, false⟩ v ⟨L, [], true⟩
      (t+1) (3*d+(t+1)+1) := by
  induction t generalizing d v with
  | zero =>
    cases d with
    | zero => omega
    | succ d =>
      rw [List.replicate_succ, show 3*(d+1)+(0+1)+1 = (1+1+1)+(3*d+1)+1 by omega]
      exact Runs.more (n := 1) (by simp) (draw_step L v _) (by
        rw [one]
        exact cleanup L _ d)
  | succ t ih =>
    cases d with
    | zero => omega
    | succ d =>
      have r := ih (shiftBits 1 v) d (by omega)
        (by simpa [shiftBits, Nat.add_comm] using one) (fun i hi => h (1+i) (by omega))
      rw [List.replicate_succ,
        show 3*(d+1)+(t+1+1)+1 = (1+1+1)+(3*d+(t+1)+1)+1 by omega,
        show t+1+1 = 1+(t+1) by omega]
      exact Runs.more (n := 1) (by simp) (draw_step L v _) (by
        rw [h 0 (by omega)]
        exact r)

/-- Unary marks for a specialized leaf. The initial register may contain the last header bit. -/
def marks : ℕ → Prog
  | 0 => setBit false
  | d+1 => .seq (marks d) (.step (.push true))

theorem marks_run (d : ℕ) (b : Bool) :
    Runs (marks d) ⟨L, [], b⟩ v ⟨L, List.replicate d true, false⟩ 0 (3+d) := by
  induction d with
  | zero => exact .seq .step (.seq .step .step)
  | succ d ih =>
    rw [marks, List.replicate_succ, ← Nat.add_assoc]
    exact Runs.seq ih .step

def checkPad (d : ℕ) (q : Prog) : Prog :=
  .seq (marks d) (.seq (.scan body) (.branch (setBit false) q))

theorem check_run {d n c k : ℕ} {b : Bool} {q : Prog} {u : Tape}
    (scan : Runs (.scan body) ⟨L, List.replicate d true, false⟩ v ⟨L, [], b⟩ n (3*d+n+1))
    (next : Runs (if b then setBit false else q) ⟨L, [], b⟩ (shiftBits n v) u k c) :
    RReach (checkPad d q) L [] v (· = u) (n+k) (3+d+(3*d+n+1+(c+1))) := by
  intro a
  refine ⟨_, rfl, ?_⟩
  have r := Runs.seq (marks_run L v d a)
    (q := .seq (.scan body) (.branch (setBit false) q))
    (u := u) (m := n+k) (d := 3*d+n+1+(c+1)) (by
      rw [shiftBits_zero_eq]
      exact Runs.seq scan (.branch next))
  simpa [checkPad] using r

variable {m : ℕ} (ps : List (Pair m))

def leaf (i : ℕ) : Prog :=
  match ps[i]? with
  | none => setBit false
  | some p => checkPad (padLen (rowsOf ps) p.row) (FairBox.rewind p.1 p.2).prog

def control : Prog := Family.dispatch (hdrLen (rowsOf ps)) (fun l => leaf ps (ofBits l))

theorem dispatch {ω : ℕ → Bool} {u : Tape} {n c : ℕ}
    (h : RReach (leaf ps (hdr (rowsOf ps) ω)) L [] (shiftBits (hdrLen (rowsOf ps)) ω)
      (· = u) n c) (b : Bool) :
    Runs (control ps) ⟨L, [], b⟩ ω u (hdrLen (rowsOf ps)+n) (2*hdrLen (rowsOf ps)+c) := by
  obtain ⟨_, rfl, r⟩ := Family.dispatch_runs (hdrLen (rowsOf ps))
    (fun l => leaf ps (ofBits l)) ω h b
  exact r

theorem spec (ω : ℕ → Bool) :
    (resetT ps).used ω = usedOf (rowsOf ps) ω ∧
    (resetT ps).result ω = machResult (rowsOf ps) ω :=
  ⟨(resetT_eq_machT ps ω).1.trans (machT_spec ps ω).1,
   (resetT_eq_machT ps ω).2.trans (machT_spec ps ω).2⟩

/-- Extra steps beyond the reference trial, including dispatch and disposal of unused marks. -/
def overhead (ω : ℕ → Bool) : ℕ :=
  hdrLen (rowsOf ps) +
    match ps[hdr (rowsOf ps) ω]? with
    | none => 2
    | some p => 4 * padLen (rowsOf ps) p.row +
        if (padOne (rowsOf ps) p.row ω).isSome then 7 else 4

variable (E : List Bool)

/-- On success expose the branch's output tracks and the exact left stack. -/
def EndState (ω : ℕ → Bool) (u : Tape) : Prop :=
  match (resetT ps).result ω with
  | none => u = ⟨L, [], false⟩
  | some x => ∃ p : Pair m, ps[hdr (rowsOf ps) ω]? = some p ∧
      padOne (rowsOf ps) p.row ω = none ∧
      let cs := (p.1.prog p.2).out p.1.cs (bstream ps p ω)
      u = ⟨Arithmetic.rest cs E, [], true⟩ ∧
      x = fun i => (num (p.1.Λ.idx (.out i)) cs).toNat

theorem control_runs
    (ready : ∀ p ∈ ps, FairBox.Clean p.1 ∧ Arithmetic.rest p.1.cs E = L)
    (ω : ℕ → Bool) (b : Bool) :
    ∃ u, EndState L ps E ω u ∧ Runs (control ps) ⟨L, [], b⟩ ω u
      ((resetT ps).used ω) ((resetT ps).cost ω + overhead ps ω) := by
  cases hp : ps[hdr (rowsOf ps) ω]? with
  | none =>
    obtain ⟨hr, hu, hc⟩ := resetT_header_reject ps hp
    refine ⟨⟨L, [], false⟩, by simp [EndState, hr], ?_⟩
    have r := dispatch L ps (ω := ω) (u := ⟨L, [], false⟩) (n := 0) (c := 3) (by
      rw [leaf, hp]
      exact rreach_of_reach (reach_setBit false L []) _) b
    rw [hu, hc, overhead, hp]
    convert r using 1; dsimp; omega
  | some p =>
    let d := padLen (rowsOf ps) p.row
    let w := shiftBits (hdrLen (rowsOf ps)) ω
    let q := (FairBox.rewind p.1 p.2).prog
    have hl : leaf ps (hdr (rowsOf ps) ω) = checkPad d q := by rw [leaf, hp]
    cases ht : padOne (rowsOf ps) p.row ω with
    | some t =>
      obtain ⟨hr, hu, hc⟩ := resetT_padding_reject ps hp ht
      obtain ⟨one, lt, pre⟩ := (padOne_eq_some _).mp ht
      have a := check_run L w (q := q) (first_run L w d t lt one pre)
        (u := ⟨L, [], false⟩) (k := 0) (c := 3) (by exact .seq .step (.seq .step .step))
      rw [← hl] at a
      refine ⟨⟨L, [], false⟩, by simp [EndState, hr], ?_⟩
      rw [hu, hc, overhead, hp]
      convert dispatch L ps (ω := ω) a b using 1; simp only [ht, Option.isSome_some,
        ↓reduceIte, d]; omega
    | none =>
      obtain ⟨clean, eq⟩ := ready p (List.mem_of_getElem? hp)
      have z := zeros_run L w d ((padOne_eq_none _).mp ht)
      have e : shiftBits d w = bstream ps p ω := shiftBits_add_eq _ _ _
      cases hb : (p.1.prog p.2).bit p.1.cs (bstream ps p ω) with
      | false =>
        have r := FairBox.rewind_runs_reject p.1 p.2 _ clean hb E false
        rw [eq, ← e] at r
        have a := check_run L w (q := q) z r
        rw [← hl, e] at a
        refine ⟨⟨L, [], false⟩, ?_, ?_⟩
        · simp [EndState, resetT, hp, ht, FairBox.rewind_bit, hb]
        · simp only [resetT, hp, ht, overhead, FairBox.rewind_used]
          convert dispatch L ps (ω := ω) a b using 1 <;> simp [d, Nat.add_assoc]; ring
      | true =>
        have r := FairBox.rewind_runs_accept p.1 p.2 _ hb E false
        rw [eq, ← e] at r
        have a := check_run L w (q := q) z r
        rw [← hl, e] at a
        refine ⟨⟨Arithmetic.rest ((p.1.prog p.2).out p.1.cs (bstream ps p ω)) E,
          [], true⟩, ?_, ?_⟩
        · simp only [EndState, resetT, hp, ht, FairBox.rewind_bit, hb, ↓reduceIte,
            FairBox.rewind_out_of_accept _ _ _ hb]
          exact ⟨p, rfl, ht, rfl, rfl⟩
        · simp only [resetT, hp, ht, overhead, FairBox.rewind_used]
          convert dispatch L ps (ω := ω) a b using 1 <;> simp [d, Nat.add_assoc]; ring

variable {k : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (rhs : Fin k → ℤ)

noncomputable def branches := pairsOf (stdFairBoxes A rhs)

theorem std_runs (ω : ℕ → Bool) (b : Bool) :
    let ps := branches A rhs
    let left := Arithmetic.rest (stdOut A rhs) E
    ∃ u, EndState left ps E ω u ∧ Runs (control ps) ⟨left, [], b⟩ ω u
      ((resetT ps).used ω) ((resetT ps).cost ω + overhead ps ω) := by
  apply control_runs
  intro p hp
  have hx := mem_pairsOf (Xs := stdFairBoxes A rhs) hp
  exact ⟨stdFairBoxes_clean A hx, stdFairBoxes_rest A hx E⟩

/-- A fixed selector writes a tag on the right stack without consuming randomness.
The table must cover the specialized code, including mark generation. -/
theorem selected_runs (select : Prog) (width : ℕ) (table : List Bool → Prog)
    (tag : List Bool) (cost : ℕ) (size : tag.length = width)
    (place : Reach select (Arithmetic.rest (stdOut A rhs) E) []
      (At (Arithmetic.rest (stdOut A rhs) E) tag) cost)
    (code : table tag = control (branches A rhs)) (ω : ℕ → Bool) (b : Bool) :
    let ps := branches A rhs
    let left := Arithmetic.rest (stdOut A rhs) E
    ∃ u, EndState left ps E ω u ∧
      Runs (.seq select (decodeR width table)) ⟨left, [], b⟩ ω u
        ((resetT ps).used ω) (cost + (3*width + ((resetT ps).cost ω + overhead ps ω))) := by
  subst width
  have r : RReach (table tag) (Arithmetic.rest (stdOut A rhs) E) [] ω
      (EndState (Arithmetic.rest (stdOut A rhs) E) (branches A rhs) E ω)
      ((resetT (branches A rhs)).used ω)
      ((resetT (branches A rhs)).cost ω + overhead (branches A rhs) ω) := by
    rw [code]
    exact std_runs E A rhs ω
  have a := rreach_decodeR (f := table) tag r
  rw [List.append_nil] at a
  obtain ⟨⟨l, r', z⟩, ⟨el, er⟩, h⟩ := place b ω
  dsimp only at el er
  subst l r'
  obtain ⟨u, hu, g⟩ := a z
  refine ⟨u, hu, ?_⟩
  simpa using Runs.seq h (by rw [shiftBits_zero_eq]; exact g :
    Runs (decodeR tag.length table) _ (shiftBits 0 ω) u
      ((resetT (branches A rhs)).used ω)
      (3*tag.length + ((resetT (branches A rhs)).cost ω + overhead (branches A rhs) ω)))

example : Runs (.scan body) ⟨L, [], false⟩ v ⟨L, [], false⟩ 0 1 :=
  zeros_run L v 0 (by simp)

example : Runs (.scan body) ⟨L, [true, true, true], false⟩ (fun _ => true)
    ⟨L, [], true⟩ 1 11 :=
  first_run L _ 3 0 (by decide) rfl (by simp)

example : Runs (.scan body) ⟨L, [true, true, true], false⟩ (fun i => decide (i = 2))
    ⟨L, [], true⟩ 3 13 :=
  first_run L _ 3 2 (by decide) rfl (by intro i hi; simp [show i ≠ 2 by omega])

example : Runs (.scan body) ⟨L, [true, true, true], false⟩ (fun _ => false)
    ⟨L, [], false⟩ 3 13 :=
  zeros_run L _ 3 (by simp)

/-! ## A finite directory of branch programs, independent of the padding lengths -/

namespace Directory

open LinearFiber.Prepare

noncomputable section

def code (p : Pair m) : Prog := (FairBox.rewind p.1 p.2).prog

def pool {w d : ℕ} [NeZero w] (Λ : Layout w d m) (F : Shape d m) : List Prog :=
  (Finset.univ : Finset (Fin d → Fin F.den)).toList.map fun r =>
    (RStage.cond ((RStage.ofStage (extendBy (extCells F))).seq
      (boxR Λ F (fun j => (r j).val))) (constR true)
      (RStage.ofStage (restoreStage (extCells F) (workP Λ) (workP_zero Λ)))).prog

theorem in_pool (p : Pair m) : code p ∈ pool p.1.Λ p.1.F := by
  let r : Fin p.1.d → Fin p.1.F.den := fun j =>
    ⟨p.2.val j, Residue.lt_of_mem_residues (Finset.mem_filter.mp p.2.property).1 j⟩
  exact List.mem_map.mpr ⟨r, Finset.mem_toList.mpr (Finset.mem_univ r), rfl⟩

def slotPool (idx : Fin (Partition.maxBoxCount A))
    (S : Finset (Fin m)) (l : List (Fin m)) (hl : ∀ i, i ∈ l) : List Prog :=
  pool (w := WW A) (d := slotDim A S l)
    (slotLayout A idx (slotDim A S l) (slotDim_le A S hl)) (slotShape A S l hl)

def catalog : List Prog :=
  (List.finRange (Partition.maxBoxCount A)).flatMap fun idx =>
    (shapeList m).flatMap fun a =>
      if hl : ∀ i, i ∈ a.2 then
        slotPool A idx a.1 a.2 hl
      else []

theorem in_catalog {p : Pair m} (hp : p ∈ branches A rhs) : code p ∈ catalog A := by
  obtain ⟨idx, S, l, hl, hm, he⟩ := mem_stdFairBoxes A
    (mem_pairsOf (Xs := stdFairBoxes A rhs) (p := p) hp)
  refine List.mem_flatMap.mpr ⟨idx, List.mem_finRange _, List.mem_flatMap.mpr
    ⟨(S, l), hm, ?_⟩⟩
  simp only [dite_eq_left hl]
  have h := in_pool p
  rw [he] at h
  exact h

def capacity :=
  Partition.maxBoxCount A * Partition.uniformDen A ^ Branches.kernelDim A

theorem count : (branches A rhs).length ≤ capacity A := by
  have hc := Normalize.count (ps := (stdFairBoxes A rhs).map FairBox.affine)
    (K := Partition.uniformDen A ^ Branches.kernelDim A) (fun _ h => by
      obtain ⟨X, hx, rfl⟩ := List.mem_map.mp h
      exact stdFairBoxes_den_le A hx)
  rw [← map_box_normCode, ← rowsOf_pairsOf, rowsOf, List.length_map,
    List.length_map, List.length_map] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (stdFairBoxes_length_le A rhs))

def lists (xs : List Prog) : ℕ → List (List Prog)
  | 0 => [[]]
  | n+1 => [] :: xs.flatMap fun x => (lists xs n).map (x :: ·)

theorem mem_lists {xs ys : List Prog} {n : ℕ} (h : ys.length ≤ n)
    (sub : ∀ y ∈ ys, y ∈ xs) : ys ∈ lists xs n := by
  induction n generalizing ys with
  | zero =>
    have : ys = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, lists]
  | succ n ih =>
    cases ys with
    | nil => simp [lists]
    | cons y ys =>
      rw [lists]
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨y, sub y (by simp),
        List.mem_map.mpr ⟨ys, ih (by simpa using h)
          (fun z hz => sub z (by simp [hz])), rfl⟩⟩))

def entries := lists (catalog A) (capacity A)

theorem entry : (branches A rhs).map code ∈ entries A := by
  apply mem_lists (by simpa using count A rhs)
  intro y hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  exact in_catalog A rhs hp

def width := fieldLen (entries A).length

open Classical in
def tag := toBits (width A) ((entries A).idxOf ((branches A rhs).map code))

def lookup (bits : List Bool) := ((entries A)[ofBits bits]?).getD []

theorem tag_length : (tag A rhs).length = width A := length_toBits _ _

theorem lookup_tag : lookup A (tag A rhs) = (branches A rhs).map code := by
  classical
  have h := List.idxOf_lt_length_iff.mpr (entry A rhs)
  rw [lookup, tag, width, ofBits_toBits_of_lt (h.trans_le (le_two_pow_fieldLen _)),
    List.getElem?_idxOf (entry A rhs)]
  rfl

/-- Preserve the entire terminal tape and the draw count. The new run accepts any register. -/
def Sim (P Q : Prog) (budget : ℕ) : Prop :=
  ∀ v b t n c, Runs P ⟨L, [], b⟩ v t n c →
    ∃ c', c' ≤ c + budget ∧ RReach Q L [] v (· = t) n c'

theorem sim_dispatch (H : ℕ) {f g : List Bool → Prog} {B : ℕ}
    (h : ∀ l, Sim L (f l) (g l) B) :
    Sim L (Family.dispatch H f) (Family.dispatch H g) B := by
  induction H generalizing f g with
  | zero => exact h []
  | succ H ih =>
    intro v b t n c r
    rw [Family.dispatch] at r ⊢
    cases r with
    | seq draw branch =>
      cases draw
      cases branch with
      | branch tail =>
        simp only at tail
        cases hv : v 0
        · simp only [hv, Bool.false_eq_true, ↓reduceIte] at tail
          obtain ⟨d, hd, a⟩ := ih (fun l => h (false :: l)) _ _ _ _ _ tail
          exact ⟨1+(d+1), by omega, RReach.draw_branch (by simp [hv]; exact a)⟩
        · simp only [hv, ↓reduceIte] at tail
          obtain ⟨d, hd, a⟩ := ih (fun l => h (true :: l)) _ _ _ _ _ tail
          exact ⟨1+(d+1), by omega, RReach.draw_branch (by simp [hv]; exact a)⟩

def dynamicPad (load q : Prog) : Prog :=
  .seq (.seq load (setBit false)) (.seq (.scan body) (.branch (setBit false) q))

theorem sim_pad {load : Prog} {d B c : ℕ}
    (place : Reach load L [] (At L (List.replicate d true)) c) (hc : c ≤ B) (q : Prog) :
    Sim L (checkPad d q) (dynamicPad load q) B := by
  intro v b t n time r
  cases r with
  | seq start tail =>
    obtain ⟨rfl, rfl, rfl⟩ := (marks_run L v d b).unique start
    have loadRun := place.seq (reach_setBit false L (List.replicate d true))
    rename_i k cost
    refine ⟨c+3+cost, by omega, ?_⟩
    intro bit
    obtain ⟨_, rfl, a⟩ := loadRun bit v
    exact ⟨_, rfl, Runs.seq a tail⟩

def dynamicLeaf (load : ℕ → Prog) (xs : List Prog) (i : ℕ) : Prog :=
  match xs[i]? with
  | none => setBit false
  | some q => dynamicPad (load i) q

def dynamic (load : ℕ → Prog) (xs : List Prog) : Prog :=
  Family.dispatch (fieldLen xs.length) (fun l => dynamicLeaf load xs (ofBits l))

def Places (load : ℕ → Prog) (B : ℕ) : Prop :=
  ∀ i p, ps[i]? = some p → ∃ c ≤ B,
    Reach (load i) L [] (At L (List.replicate (Fair.padLen (rowsOf ps) p.row) true)) c

theorem sim_control {load : ℕ → Prog} {B : ℕ} (h : Places L ps load B) :
    Sim L (control ps) (dynamic load (ps.map code)) B := by
  simp only [control, dynamic, hdrLen, headerLen, rowsOf, List.length_map]
  apply sim_dispatch
  intro l
  rw [leaf, dynamicLeaf, List.getElem?_map]
  cases hp : ps[ofBits l]? with
  | none =>
    intro v b t n c r
    have e : Runs (setBit false) ⟨L, [], b⟩ v ⟨L, [], false⟩ 0 3 :=
      .seq .step (.seq .step .step)
    obtain ⟨rfl, rfl, rfl⟩ := e.unique r
    exact ⟨3, by omega, rreach_of_reach (reach_setBit false L []) v⟩
  | some p =>
    obtain ⟨c, hc, place⟩ := h _ _ hp
    exact sim_pad L place hc _

/-- Only deterministic tape reads remain parameters. The dispatch table is generated from A. -/
def run (readTag : Prog) (load : ℕ → Prog) : Prog :=
  .seq readTag (decodeR (width A) (fun l => dynamic load (lookup A l)))

def left := Arithmetic.rest (stdOut A rhs) []

theorem run_spec {readTag : Prog} {load : ℕ → Prog} {C B : ℕ}
    (read : Reach readTag (left A rhs) [] (At (left A rhs) (tag A rhs)) C)
    (marks : Places (left A rhs) (branches A rhs) load B) (v : ℕ → Bool) (bit : Bool) :
    ∃ t c, EndState (left A rhs) (branches A rhs) [] v t ∧
      Runs (run A readTag load) ⟨left A rhs, [], bit⟩ v t
        ((resetT (branches A rhs)).used v) c ∧
      c ≤ C + 3*width A + B +
        ((resetT (branches A rhs)).cost v + overhead (branches A rhs) v) := by
  obtain ⟨t, ht, r⟩ := std_runs [] A rhs v bit
  obtain ⟨d, hd, g⟩ := sim_control _ _ marks _ _ _ _ _ r
  rw [← lookup_tag A rhs] at g
  have a := rreach_decodeR (f := fun l => dynamic load (lookup A l)) (tag A rhs) g
  rw [List.append_nil, tag_length] at a
  obtain ⟨⟨l, z, b⟩, ⟨el, ez⟩, q⟩ := read bit v
  dsimp only at el ez
  subst l z
  obtain ⟨out, eo, u⟩ := a b
  subst out
  refine ⟨_, C + (3 * width A + d), ht, ?_, ?_⟩
  · have w := Runs.seq q (by rw [shiftBits_zero_eq]; exact u :
      Runs (decodeR (width A) (fun l => dynamic load (lookup A l)))
        ⟨left A rhs, tag A rhs, b⟩ (shiftBits 0 v) t ((resetT (branches A rhs)).used v)
          (3 * width A + d))
    simpa only [Nat.zero_add, run] using w
  · omega

/-- A prepared tape determines even the dependent list of normalized pairs. -/
theorem branches_eq {x y : Fin k → ℤ} (e : left A x = left A y) :
    branches A x = branches A y := by
  have eq := LeftDecode.rest_nil_injective (Nat.pos_of_neZero (WW A)) e
  change stdOut A x = stdOut A y at eq
  have post : postCells A x = postCells A y := by
    have inj : Function.Injective (widenCell (w := W A) (trialExtra A)) := by
      intro u v h
      funext j
      simpa only [widenCell_castAdd] using congrFun h (Fin.castAdd (trialExtra A) j)
    exact (List.map_injective_iff.mpr inj) eq
  have slots : slotFairBox A x = slotFairBox A y := by
    funext i
    have et : num (tagT A i) (prepCells A x) = num (tagT A i) (prepCells A y) := by
      rw [← num_tagW_stdOut, ← num_tagW_stdOut, eq]
    have boxes : ∀ S l hl hm,
        fairBoxOfSlot A x i S l hl hm = fairBoxOfSlot A y i S l hl hm := by
      intro S l hl hm
      have data : slotData A x i S l hl = slotData A y i S l hl := by
        simp only [slotData, post]
      simp only [fairBoxOfSlot, data, eq]
    unfold slotFairBox
    simp only [boxes]
    let make (t : ℤ) :=
      if t ≤ 0 then none
      else
        match hp : (shapeList m)[t.toNat - 1]? with
        | none => none
        | some (S, l) =>
          if hl : ∀ i, i ∈ l then
            some (fairBoxOfSlot A y i S l hl (List.mem_of_getElem? hp))
          else none
    exact congrArg make et
  rw [branches, branches, stdFairBoxes, stdFairBoxes, slots]

/-- Read at most N cells, stopping as soon as the bottom mark is seen. -/
def inspect (w : ℕ) : ℕ → (List Bool → Prog) → Prog
  | 0, f => f []
  | n+1, f => decodeL w fun l =>
      if l.getLastD false then f l else inspect w n (fun z => f (l ++ z))

theorem inspect_reach {w : ℕ} [NeZero w] (z : Cell w) (hz : z 0 = true)
    (xs : List (Cell w)) (hx : ∀ x ∈ xs, x 0 = false) {n : ℕ} (hn : xs.length < n)
    {f : List Bool → Prog} {P : Tape → Prop} {c : ℕ}
    (h : Reach (f (physL (xs ++ [z]))) [] [] P c) :
    Reach (inspect w n f) (physL (xs ++ [z])) [] P (4 * w * (xs.length + 1) + c) := by
  induction xs generalizing n f with
  | nil =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.nil_append, physL_cons, physL_nil, List.append_nil] at h
      simp only [inspect, List.length_nil, zero_add, mul_one, List.nil_append, physL_cons,
        physL_nil]
      apply reach_decodeL' (by simp : z.enc.reverse.length = w)
      rw [getLastD_enc_reverse, hz]
      exact h
  | cons x xs ih =>
    cases n with
    | zero => omega
    | succ n =>
      have g := ih (fun y hy => hx y (by simp [hy])) (n := n)
        (by simpa using hn) (f := fun l => f (x.enc.reverse ++ l)) h
      rw [inspect, List.cons_append, physL_cons, List.length_cons,
        show 4*w*(xs.length+1+1)+c = 4*w+(4*w*(xs.length+1)+c) by ring]
      apply reach_decodeL' (by simp : x.enc.reverse.length = w)
      rw [getLastD_enc_reverse, hx x (by simp)]
      exact g

/-- Restore the inspected stack and place the requested bits on the right. -/
def reader (w n : ℕ) (f : List Bool → List Bool) : Prog :=
  inspect w n fun l => .seq (pushL l) (pushs (f l))

theorem reader_reach {w : ℕ} [NeZero w] {cs : List (Cell w)} (hm : Marked cs)
    {n : ℕ} (hn : cs.length ≤ n) (f : List Bool → List Bool) :
    let l := Arithmetic.rest cs []
    Reach (reader w n f) l [] (At l (f l)) (6*l.length + (f l).length) := by
  intro l
  have a := (reach_pushL l [] []).seq (reach_pushs (f l) (l ++ []) [])
  simp only [List.append_nil] at a
  obtain ⟨z, xs, rfl, hz, hx⟩ := hm
  have g := inspect_reach z hz xs.reverse (fun x h => hx x (by simpa using h))
    (n := n) (by simpa using hn) (f := fun s => .seq (pushL s) (pushs (f s)))
    (P := At l (f l)) (c := 2*l.length + (f l).length)
  have e : l = physL (xs.reverse ++ [z]) := by simp [l, Arithmetic.rest]
  have hlen : l.length = w * (xs.length + 1) := by simp [l, length_rest]
  rw [← e] at g
  exact (g a).mono (fun _ ht => ht) (by rw [List.length_reverse, hlen]; ring)

/-- Enumerate signed vectors for filling a finite decision tree, outside the measured run. -/
def vectors (k n : ℕ) : List (Fin k → ℤ) :=
  (Finset.univ : Finset (Fin k → Fin (2^n) × Fin (2^n))).toList.map
    fun x i => ((x i).1.val : ℤ) - (x i).2.val

theorem mem_vectors {n : ℕ} (hn : inputLen rhs ≤ n) : rhs ∈ vectors k n := by
  have h (i : Fin k) : (rhs i).natAbs < 2^n :=
    (natAbs_lt_two_pow_inputLen rhs i).trans_le (Nat.pow_le_pow_right (by decide) hn)
  let x : Fin k → Fin (2^n) × Fin (2^n) := fun i =>
    (⟨(rhs i).toNat, by have := h i; omega⟩, ⟨(-rhs i).toNat, by have := h i; omega⟩)
  refine List.mem_map.mpr ⟨x, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
  funext i
  dsimp [x]
  omega

/-- Only the prepared bits are consulted. Different preimages give the same branches. -/
def representative (l : List Bool) : Fin k → ℤ :=
  ((vectors k l.length).find? (fun b => left A b == l)).getD 0

theorem recover :
    branches A (representative A (left A rhs)) = branches A rhs := by
  have hl : inputLen rhs ≤ (left A rhs).length := by
    rw [left, length_rest, length_stdOut]
    have := Nat.le_mul_of_pos_left (inputLen rhs + headroom A + (slotMargin A + 1))
      (Nat.pos_of_neZero (WW A))
    omega
  apply branches_eq
  unfold representative
  cases h : (vectors k (left A rhs).length).find? (fun b => left A b == left A rhs) with
  | none =>
    have := List.find?_eq_none.mp h rhs (mem_vectors rhs hl)
    simp at this
  | some b =>
    have found := List.find?_some h
    exact beq_iff_eq.mp found

def padBits (i : ℕ) :=
  match ps[i]? with
  | none => []
  | some p => List.replicate (Fair.padLen (rowsOf ps) p.row) true

def depth (N : ℕ) := N + headroom A + (slotMargin A + 1)

def selector (N : ℕ) : Prog :=
  reader (WW A) (depth A N) (fun l => tag A (representative A l))

def loader (N i : ℕ) : Prog :=
  reader (WW A) (depth A N) (fun l => padBits (branches A (representative A l)) i)

theorem fits {N : ℕ} (hn : inputLen rhs ≤ N) : (stdOut A rhs).length ≤ depth A N := by
  rw [length_stdOut, depth]
  omega

theorem selector_reach {N : ℕ} (hn : inputLen rhs ≤ N) :
    Reach (selector A N) (left A rhs) [] (At (left A rhs) (tag A rhs))
      (6*(left A rhs).length + width A) := by
  have g := reader_reach (marked_stdOut A rhs) (fits A rhs hn)
    (fun l => tag A (representative A l))
  have e : tag A (representative A (left A rhs)) = tag A rhs := by
    unfold tag
    rw [recover]
  change Reach (selector A N) (left A rhs) []
    (At (left A rhs) (tag A (representative A (left A rhs))))
    (6*(left A rhs).length + (tag A (representative A (left A rhs))).length) at g
  rwa [e, tag_length] at g

theorem loader_places {N : ℕ} (hn : inputLen rhs ≤ N) :
    Places (left A rhs) (branches A rhs) (loader A N)
      (6*(left A rhs).length + len (rowsOf (branches A rhs))) := by
  intro i p hp
  have g := reader_reach (marked_stdOut A rhs) (fits A rhs hn)
    (fun l => padBits (branches A (representative A l)) i)
  let l := left A rhs
  change Reach (loader A N i) l [] (At l (padBits (branches A (representative A l)) i))
    (6*l.length + (padBits (branches A (representative A l)) i).length) at g
  have eq := recover A rhs
  rw [show branches A (representative A l) = _ from eq, padBits, hp] at g
  simp only [List.length_replicate] at g
  refine ⟨_, ?_, g⟩
  rw [len_eq, Fair.padLen]
  unfold l
  omega

/-- A single finite program for all inputs of length at most N.
The execution stops inspecting at the actual bottom mark, independently of N. -/
def bounded (N : ℕ) := run A (selector A N) (loader A N)

def budget := 12 * (left A rhs).length + 4 * width A + len (rowsOf (branches A rhs))

theorem bounded_runs {N : ℕ} (hn : inputLen rhs ≤ N) (v : ℕ → Bool) (bit : Bool) :
    ∃ t c, EndState (left A rhs) (branches A rhs) [] v t ∧
      Runs (bounded A N) ⟨left A rhs, [], bit⟩ v t ((resetT (branches A rhs)).used v) c ∧
      c ≤ budget A rhs + ((resetT (branches A rhs)).cost v + overhead (branches A rhs) v) := by
  obtain ⟨t, c, ht, r, hc⟩ :=
    run_spec A rhs (selector_reach A rhs hn) (loader_places A rhs hn) v bit
  exact ⟨t, c, ht, r, by unfold budget; omega⟩

end
end Directory

/-! ## A fixed selector for arbitrarily long prepared tapes -/

namespace Directory

open LinearFiber.Prepare Arithmetic.Transducer

noncomputable section

def limit := (shapeList m).length + 2 * Partition.uniformDen A + 1

abbrev Basic := Fin (2 * limit A + 1) × Fin (Partition.uniformDen A)

def basic (z : ℤ) : Basic A :=
  (⟨(clampInt (limit A) z + limit A).toNat, by unfold clampInt; omega⟩,
    ⟨(z % (Partition.uniformDen A : ℤ)).toNat, by
      have pos : (0 : ℤ) < Partition.uniformDen A := by
        exact_mod_cast Partition.uniformDen_pos A
      have := Int.emod_lt_of_pos z pos
      omega⟩)

theorem basic_eq {x y : ℤ} :
    basic A x = basic A y ↔ clampInt (limit A) x = clampInt (limit A) y ∧
      x ≡ y [ZMOD (Partition.uniformDen A : ℤ)] := by
  have pos : (0 : ℤ) < Partition.uniformDen A := by exact_mod_cast Partition.uniformDen_pos A
  have hx := Int.emod_nonneg x pos.ne'
  have hy := Int.emod_nonneg y pos.ne'
  simp only [basic, Prod.mk.injEq, Fin.mk.injEq, Int.ModEq, clampInt]
  omega

theorem basic_step {x y : ℤ} (e : basic A x = basic A y) (b : Bool) :
    basic A (b.toNat + 2*x) = basic A (b.toNat + 2*y) := by
  obtain ⟨h, r⟩ := (basic_eq A).mp e
  refine (basic_eq A).mpr ⟨?_, Int.ModEq.add (Int.ModEq.refl _) (r.mul_left 2)⟩
  unfold clampInt at *
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one] <;> omega

/-- A field loses one bit exactly at a power-of-two boundary with a small offset.
These tests are closed under a signed digit step together with the clamped value. -/
def scaled (z : ℤ) (d r : ℕ) : Prop := ∃ n : ℕ, z = d * (2 : ℤ)^n + r

abbrev Small := Fin (Partition.uniformDen A + 1)
/-- Width of a normalized side in bits and its loss relative to residue zero. -/
def bits (d w r : ℕ) := ((w - 1 - r) / d).size

def gap (d w r : ℕ) := bits d w 0 - bits d w r

theorem bits_le {d : ℕ} (hd : 0 < d) (w r n : ℕ) :
    bits d w r ≤ n ↔ w ≤ d * 2^n + r := by
  rw [bits, Nat.size_le, Nat.div_lt_iff_lt_mul hd, Nat.mul_comm _ d]
  have := Nat.mul_pos hd (Nat.two_pow_pos n)
  omega

/-- Extra headroom fixed at compilation, independent of the right-hand side. -/
class Headroom (A : Matrix (Fin k) (Fin m) ℤ) where
  extra : ℕ

instance (priority := low) defaultHeadroom : Headroom A := ⟨0⟩

variable [cfg : Headroom A]

def radius := Branches.kernelDim A + limit A + cfg.extra
def period := 2 * radius A + 1

def counter (z : ℤ) (d : Small A) (b : Bool) : Fin (period A) :=
  ⟨bits d.val (z.toNat + b.toNat) 0 % period A, Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem twice_bits {d x y : ℕ} (hd : 0 < d) (hx : d < x)
    (hy : 2*x ≤ y+1) (hy' : y ≤ 2*x) :
    bits d y 0 = bits d x 0 + 1 := by
  have pos : 0 < bits d y 0 := by
    apply Nat.lt_of_not_ge
    change ¬ bits d y 0 ≤ 0
    rw [bits_le hd, pow_zero, mul_one]
    omega
  have rel (n : ℕ) : bits d y 0 ≤ n+1 ↔ bits d x 0 ≤ n := by
    rw [bits_le hd, bits_le hd, pow_succ, ← Nat.mul_assoc]
    omega
  have := (rel (bits d x 0)).mpr le_rfl
  have := (rel (bits d y 0 - 1)).mp (by omega)
  omega

theorem counter_step {z : ℤ} (d : Small A) (b c : Bool) (hd : 0 < d.val)
    (hz : d.val < z) :
    (counter A (b.toNat + 2*z) d c).val =
      ((counter A z d (b || c)).val + 1) % period A := by
  simp only [counter, Nat.mod_add_mod]
  congr 1
  apply twice_bits hd <;> cases b <;> cases c <;> simp <;> omega

abbrev Digit := Basic A × (Small A → Small A → Bool) × (Small A → Bool → Fin (period A))

open Classical in
def digit (z : ℤ) : Digit A :=
  (basic A z, (fun d r => decide (scaled z d r)), counter A z)

theorem digit_eq {x y : ℤ} (h : digit A x = digit A y) :
    clampInt (limit A) x = clampInt (limit A) y ∧
      x ≡ y [ZMOD (Partition.uniformDen A : ℤ)] :=
  (basic_eq A).mp (congrArg Prod.fst h)

theorem scaled_same {x y : ℤ} (e : digit A x = digit A y) {d r : ℕ}
    (hd : d ≤ Partition.uniformDen A) (hr : r ≤ Partition.uniformDen A) :
    scaled x d r ↔ scaled y d r := by
  have h := congrFun (congrFun (congrArg (fun u => u.2.1) e) ⟨d, Nat.lt_succ_of_le hd⟩)
    ⟨r, Nat.lt_succ_of_le hr⟩
  simpa [digit] using h

theorem scaled_step {x y : ℤ} (e : digit A x = digit A y) (b : Bool) {d r : ℕ}
    (hd : d ≤ Partition.uniformDen A) (hr : r ≤ Partition.uniformDen A)
    (h : scaled (b.toNat + 2*x) d r) : scaled (b.toNat + 2*y) d r := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    have a := (digit_eq A e).1
    unfold clampInt limit at a
    simp only [pow_zero, mul_one] at hn ⊢
    cases b <;> simp at hn ⊢ <;> omega
  | succ n =>
    rw [pow_succ, ← mul_assoc] at hn
    have hb : (b.toNat : ℤ) ≤ 1 := by cases b <;> decide
    have hx : scaled x d (r/2) := ⟨n, by omega⟩
    obtain ⟨k, hk⟩ := (scaled_same A e hd (show r/2 ≤ Partition.uniformDen A by omega)).mp hx
    refine ⟨k+1, ?_⟩
    rw [pow_succ, ← mul_assoc]
    omega

theorem digit_step {x y : ℤ} (e : digit A x = digit A y) (b : Bool) :
    digit A (b.toNat + 2*x) = digit A (b.toNat + 2*y) := by
  apply Prod.ext
  · exact basic_step A (congrArg Prod.fst e) b
  apply Prod.ext
  · funext d r
    have hd := Nat.le_of_lt_succ d.isLt
    have hr := Nat.le_of_lt_succ r.isLt
    simp only [digit, decide_eq_decide]
    exact ⟨scaled_step A e b hd hr, scaled_step A e.symm b hd hr⟩
  funext d c
  change counter A _ d c = counter A _ d c
  apply Fin.ext
  by_cases hd : d.val = 0
  · simp [counter, bits, hd]
  have h := (digit_eq A e).1
  unfold clampInt limit at h
  have hb : (b.toNat : ℤ) ≤ 1 := by cases b <;> decide
  by_cases hx : (d.val : ℤ) < x
  · have hy : (d.val : ℤ) < y := by omega
    have hc : counter A x d (b || c) = counter A y d (b || c) :=
      congrFun (congrFun (congrArg (fun u => u.2.2) e) d) _
    rw [counter_step A d b c (by omega) hx, counter_step A d b c (by omega) hy, hc]
  · have eq : (b.toNat + 2*x : ℤ).toNat = (b.toNat + 2*y : ℤ).toNat := by omega
    simp [counter, eq]

abbrev Memory := Option (Fin (WW A) → Digit A)

def state (cs : List (Cell (WW A))) : Memory A :=
  if cs = [] then none else some (fun j => digit A (num j cs))

def advance (s : Memory A) (c : Cell (WW A)) : Memory A :=
  some fun j => match s with
    | none => digit A (-(c j).toNat : ℤ)
    | some u => digit A ((c j).toNat + 2 * Function.invFun (digit A) (u j))

theorem advance_state (cs : List (Cell (WW A))) (c : Cell (WW A)) :
    advance A (state A cs) c = state A (c :: cs) := by
  cases cs with
  | nil => simp [advance, state, num, track]
  | cons x xs =>
    simp only [state, List.cons_ne_nil, ↓reduceIte, advance, Option.some.injEq]
    funext j
    conv_rhs => rw [num, track, List.map_cons, sval_cons (by simp)]
    exact digit_step A (Function.invFun_eq ⟨_, rfl⟩) _

def encode {S : Type} [Fintype S] (s : S) :=
  toBits (fieldLen (Fintype.card S)) ((Fintype.equivFin S) s).val

theorem encode_inj (S : Type) [Fintype S] : Function.Injective (encode (S := S)) := by
  intro x y h
  apply (Fintype.equivFin S).injective
  apply Fin.ext
  have g := congrArg ofBits h
  unfold encode at g
  rwa [ofBits_toBits_of_lt (((Fintype.equivFin S) x).isLt.trans_le (le_two_pow_fieldLen _)),
    ofBits_toBits_of_lt (((Fintype.equivFin S) y).isLt.trans_le (le_two_pow_fieldLen _))] at g

def finiteCode (S : Type) [Fintype S] [Nonempty S] : Arithmetic.Code S where
  len := fieldLen (Fintype.card S)
  enc := encode
  dec := Function.invFun encode
  length_enc _ := length_toBits _ _
  enc_dec_enc _ := Function.invFun_eq ⟨_, rfl⟩

def machine : Transducer (WW A) (Memory A) where
  code := finiteCode (Memory A)
  init := none
  step s c := (advance A s c, c)
  step_dec s c := by rw [show (finiteCode (Memory A)).dec ((finiteCode (Memory A)).enc s) = s
    from Function.leftInverse_invFun (encode_inj _) s]

theorem machine_run (xs ys : List (Cell (WW A))) :
    (machine A).run (state A ys) xs = (state A (xs.reverse ++ ys), xs) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [run_cons]
    change (((machine A).run (advance A (state A ys) x) xs).1,
      x :: ((machine A).run (advance A (state A ys) x) xs).2) = _
    rw [advance_state, ih]
    simp

def signature := state A (stdOut A rhs)

theorem same_num {x y : Fin k → ℤ} (e : signature A x = signature A y) (j : Fin (WW A)) :
    digit A (num j (stdOut A x)) = digit A (num j (stdOut A y)) := by
  have hx := ne_nil_of_marked (marked_stdOut A x)
  have hy := ne_nil_of_marked (marked_stdOut A y)
  simp only [signature, state, hx, hy, ↓reduceIte, Option.some.injEq] at e
  exact congrFun e j

theorem same_post {x y : Fin k → ℤ} (e : signature A x = signature A y) (j : Fin (W A)) :
    digit A (num j (postCells A x)) = digit A (num j (postCells A y)) := by
  simpa only [stdOut, num_castAdd_map_widenCell] using
    same_num A e (Fin.castAdd (trialExtra A) j)

theorem same_keys {d : ℕ} (F : Shape d m) (X Y : BoxData d m)
    (hd : F.den ∣ Partition.uniformDen A)
    (hoff : ∀ i, digit A (X.offset i) = digit A (Y.offset i))
    (hw : ∀ j, clampInt (limit A) (X.width j) = clampInt (limit A) (Y.width j)) :
    Normalize.keys (F.box X) = Normalize.keys (F.box Y) := by
  have res : Residue.residues F.den X.offset F.linear =
      Residue.residues F.den Y.offset F.linear :=
    Residue.residues_congr
      (fun i => Int.ModEq.of_dvd (by exact_mod_cast hd) (digit_eq A (hoff i)).2)
      (fun _ _ => Int.ModEq.refl _)
  have bound := Nat.le_of_dvd (Partition.uniformDen_pos A) hd
  ext r
  change Fin d → ℕ at r
  change r ∈ (Residue.residues F.den X.offset F.linear).filter
      (fun v => ∀ j, v j < X.width j) ↔
    r ∈ (Residue.residues F.den Y.offset F.linear).filter (fun v => ∀ j, v j < Y.width j)
  rw [res, Finset.mem_filter, Finset.mem_filter]
  apply and_congr_right
  intro hr
  apply forall_congr'
  intro j
  have := Residue.lt_of_mem_residues hr j
  have h := hw j
  unfold clampInt limit at h
  omega

theorem slot_keys {x y : Fin k → ℤ} (e : signature A x = signature A y)
    (idx : Fin (Partition.maxBoxCount A)) (S : Finset (Fin m)) (l : List (Fin m))
    (hl : ∀ i, i ∈ l) (hm : (S, l) ∈ shapeList m) :
    Normalize.keys ((slotShape A S l hl).box (slotData A x idx S l hl)) =
      Normalize.keys ((slotShape A S l hl).box (slotData A y idx S l hl)) := by
  apply same_keys A
  · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hm
    obtain ⟨_, hp, he⟩ := List.mem_map.mp h
    have perm : l.Perm (List.finRange m) := by
      cases he
      exact List.mem_permutations.mp hp
    exact Partition.recovery_den_dvd_uniformDen A S perm hl
  · exact fun i => same_post A e (offT A idx i)
  · intro j
    let t : Fin (Branches.kernelDim A) := ⟨j.val, lt_of_lt_of_le j.isLt (slotDim_le A S hl)⟩
    have a := one_le_num_widT_postCells A x idx t
    have b := one_le_num_widT_postCells A y idx t
    have g := (digit_eq A (same_post A e (widT A idx t))).1
    change clampInt _ ((num (widT A idx t) (postCells A x)).toNat : ℤ) =
      clampInt _ ((num (widT A idx t) (postCells A y)).toNat : ℤ)
    rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]

theorem bits_bounds {d w r : ℕ} (hr : r < d) :
    bits d w r ≤ bits d w 0 ∧ bits d w 0 ≤ bits d w r + 1 := by
  have hd : 0 < d := by omega
  have h := (bits_le hd w r _).mp le_rfl
  have g := (bits_le hd w 0 _).mp le_rfl
  have t := Nat.mul_le_mul_left d (Nat.one_le_two_pow (n := bits d w r))
  rw [Nat.mul_one] at t
  rw [bits_le hd, bits_le hd, pow_succ, ← Nat.mul_assoc]
  omega

theorem loss_iff {d w r : ℕ} (hr : r < d) :
    bits d w r < bits d w 0 ↔ ∃ t, 0 < t ∧ t ≤ r ∧ scaled w d t := by
  have hd : 0 < d := by omega
  constructor
  · intro h
    have g := (bits_le hd w r _).mp le_rfl
    have a := mt (bits_le hd w 0 (bits d w r)).mpr (Nat.not_le.mpr h)
    refine ⟨w - d * 2^bits d w r, by omega, by omega, bits d w r, ?_⟩
    exact_mod_cast (show w = d * 2^bits d w r + (w - d * 2^bits d w r) by omega)
  · rintro ⟨t, ht, htr, n, e⟩
    have hw : w = d * 2^n + t := by exact_mod_cast e
    exact lt_of_le_of_lt ((bits_le hd w r n).mpr (by omega))
      (Nat.lt_of_not_ge (mt (bits_le hd w 0 n).mp (by omega)))

theorem gap_same {d w u r : ℕ} (hd : d ≤ Partition.uniformDen A) (hr : r < d)
    (e : digit A w = digit A u) : gap d w r = gap d u r := by
  have iff : bits d w r < bits d w 0 ↔ bits d u r < bits d u 0 := by
    rw [loss_iff hr, loss_iff hr]
    apply exists_congr
    intro t
    exact and_congr_right fun _ => and_congr_right fun ht =>
      scaled_same A e hd (ht.trans (hr.le.trans hd))
  have := bits_bounds (w := w) hr
  have := bits_bounds (w := u) hr
  unfold gap
  omega

def loss {d : ℕ} (D : ℕ) (W r : Fin d → ℕ) := ∑ j, gap D (W j) (r j)

def deficit (p : Pair m) := loss p.1.F.den p.1.B.width p.2.val
def report (p : Pair m) := (code p, deficit p)

def baseline (X : FairBox m) := ∑ j, bits X.F.den (X.B.width j) 0

def detail (p : Pair m) := (code p, deficit p, baseline p.1 % period A)

def bundle {w d : ℕ} [NeZero w] (Λ : Layout w d m) (F : Shape d m)
    (W : Fin d → ℕ) (ks : Finset (Fin d → ℕ)) : List (Prog × ℕ × ℕ) :=
  ks.attach.toList.map fun r =>
    ((RStage.cond ((RStage.ofStage (extendBy (extCells F))).seq (boxR Λ F r.val))
      (constR true) (RStage.ofStage (restoreStage (extCells F) (workP Λ) (workP_zero Λ)))).prog,
      loss F.den W r.val, (∑ j, bits F.den (W j) 0) % period A)

theorem key_bound (P : AffineBox m) (r : Normalize.Key P) (j : Fin P.dim) :
    r.val j < P.den :=
  Residue.lt_of_mem_residues (Finset.mem_filter.mp r.property).1 j

theorem bundle_eq {w d : ℕ} [NeZero w] (Λ : Layout w d m) (F : Shape d m)
    (X Y : BoxData d m) (hd : F.den ≤ Partition.uniformDen A)
    (hw : ∀ j, digit A (X.width j) = digit A (Y.width j))
    (e : Normalize.keys (F.box X) = Normalize.keys (F.box Y)) :
    bundle A Λ F X.width (Normalize.keys (F.box X)) =
      bundle A Λ F Y.width (Normalize.keys (F.box Y)) := by
  rw [← e]
  apply List.map_congr_left
  intro r _
  refine Prod.ext rfl ?_
  apply Prod.ext
  swap
  · change (∑ j, bits F.den (X.width j) 0) % period A =
        (∑ j, bits F.den (Y.width j) 0) % period A
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod _ _ (fun j => bits F.den (Y.width j) 0)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    let d : Small A := ⟨F.den, Nat.lt_succ_of_le hd⟩
    have he : counter A (X.width j) d false = counter A (Y.width j) d false :=
      congrFun (congrFun (congrArg (fun u => u.2.2) (hw j)) d) false
    simpa [counter, d] using congrArg Fin.val he
  change loss F.den X.width r.val = loss F.den Y.width r.val
  unfold loss
  apply Finset.sum_congr rfl
  intro j _
  exact gap_same A hd (key_bound (F.box X) r j) (hw j)

def group (X : FairBox m) : List (Prog × ℕ × ℕ) :=
  bundle A X.Λ X.F X.B.width (Normalize.keys X.affine)

theorem group_eq (X : FairBox m) :
    ((Normalize.keys X.affine).attach.toList.map fun r => (⟨X, r⟩ : Pair m)).map (detail A) =
      group A X := by
  rw [List.map_map]
  rfl

def slotGroup (idx : Fin (Partition.maxBoxCount A)) (t : ℤ) : Option (List (Prog × ℕ × ℕ)) :=
  if t ≤ 0 then none else
    match hp : (shapeList m)[t.toNat - 1]? with
    | none => none
    | some (S, l) =>
      if hl : ∀ i, i ∈ l then
        some (group A (fairBoxOfSlot A rhs idx S l hl (List.mem_of_getElem? hp)))
      else none

theorem map_slot (idx : Fin (Partition.maxBoxCount A)) :
    (slotFairBox A rhs idx).map (group A) =
      slotGroup A rhs idx (num (tagT A idx) (prepCells A rhs)) := by
  unfold slotFairBox slotGroup
  split
  · rfl
  · split
    · split <;> simp_all
    · rename_i S l hp
      split
      · rename_i hl
        split
        · rename_i hp'
          simp [hp] at hp'
        · rename_i S' l' hp'
          rw [hp] at hp'
          cases hp'
          simp [hl]
      · rename_i hl
        split
        · rfl
        · rename_i S' l' hp'
          rw [hp] at hp'
          cases hp'
          simp [hl]

theorem slotGroup_eq {x y : Fin k → ℤ} (e : signature A x = signature A y)
    (idx : Fin (Partition.maxBoxCount A)) (t : ℤ) :
    slotGroup A x idx t = slotGroup A y idx t := by
  unfold slotGroup
  split
  · rfl
  · split
    · rfl
    · rename_i S l hp
      split
      · rename_i hl
        have h := slot_keys A e idx S l hl (List.mem_of_getElem? hp)
        have hm := List.mem_of_getElem? hp
        have hd : (slotShape A S l hl).den ≤ Partition.uniformDen A := by
          obtain ⟨_, _, hmem⟩ := List.mem_flatMap.mp hm
          obtain ⟨_, hperm, he⟩ := List.mem_map.mp hmem
          cases he
          exact Partition.recovery_den_le_uniformDen A _ (List.mem_permutations.mp hperm) _
        apply congrArg some
        apply bundle_eq A (slotLayout A idx (slotDim A S l) (slotDim_le A S hl))
          (slotShape A S l hl) (slotData A x idx S l hl) (slotData A y idx S l hl) hd _ h
        intro j
        let t : Fin (Branches.kernelDim A) := ⟨j.val, lt_of_lt_of_le j.isLt (slotDim_le A S hl)⟩
        have a := one_le_num_widT_postCells A x idx t
        have b := one_le_num_widT_postCells A y idx t
        change digit A ((num (widT A idx t) (postCells A x)).toNat : ℤ) =
          digit A ((num (widT A idx t) (postCells A y)).toNat : ℤ)
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
        exact same_post A e _
      · rfl

theorem slotGroup_high (idx : Fin (Partition.maxBoxCount A)) {t : ℤ}
    (ht : (shapeList m).length < t) : slotGroup A rhs idx t = none := by
  unfold slotGroup
  split
  · rfl
  · split
    · rfl
    · rename_i S l hp
      rw [List.getElem?_eq_none (by omega)] at hp
      contradiction

theorem slot_same {x y : Fin k → ℤ} (e : signature A x = signature A y)
    (idx : Fin (Partition.maxBoxCount A)) :
    (slotFairBox A x idx).map (group A) = (slotFairBox A y idx).map (group A) := by
  rw [map_slot, map_slot, slotGroup_eq A e]
  have h := (digit_eq A (same_num A e (tagW A idx))).1
  rw [num_tagW_stdOut, num_tagW_stdOut] at h
  unfold clampInt limit at h
  by_cases neg : num (tagT A idx) (prepCells A x) ≤ 0
  · have neg' : num (tagT A idx) (prepCells A y) ≤ 0 := by omega
    rw [slotGroup, slotGroup, ite_eq_left neg, ite_eq_left neg']
  by_cases high : (shapeList m).length < num (tagT A idx) (prepCells A x)
  · rw [slotGroup_high A y idx high, slotGroup_high A y idx (by omega)]
  congr 1
  omega

theorem map_groups :
    (branches A rhs).map (detail A) = ((stdFairBoxes A rhs).map (group A)).flatten := by
  unfold branches pairsOf
  rw [List.map_flatMap]
  generalize stdFairBoxes A rhs = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, group_eq, ih, List.map_cons, List.flatten_cons]

theorem details_same {x y : Fin k → ℤ} (e : signature A x = signature A y) :
    (branches A x).map (detail A) = (branches A y).map (detail A) := by
  have eq : (stdFairBoxes A x).map (group A) = (stdFairBoxes A y).map (group A) := by
    unfold stdFairBoxes
    rw [List.map_filterMap, List.map_filterMap]
    exact List.filterMap_congr (fun i _ => slot_same A e i)
  rw [map_groups, map_groups, eq]

theorem reports_same {x y : Fin k → ℤ} (e : signature A x = signature A y) :
    (branches A x).map report = (branches A y).map report := by
  have h := congrArg (List.map (fun t => (t.1, t.2.1))) (details_same A e)
  simp only [List.map_map] at h
  exact h

theorem tag_same {x y : Fin k → ℤ} (e : signature A x = signature A y) :
    tag A x = tag A y := by
  have h := congrArg (List.map Prod.fst) (reports_same A e)
  simp only [List.map_map] at h
  change (branches A x).map code = (branches A y).map code at h
  unfold tag
  rw [h]

/-- Read one chosen bit of a fixed function of the finite state. The tape is unchanged. -/
def query (f : Memory A → Bool) : Stage (WW A) :=
  (machine A).leftStage f
    (fun s => congrArg f (Function.leftInverse_invFun (encode_inj _) s)) (fun _ _ => rfl)

def passTime := stageTime (WW A) ((machine A).code.len + 1) (stdOut A rhs).length

theorem query_runs (f : Memory A → Bool) (b : Bool) (v : ℕ → Bool) :
    Runs (query A f).prog ⟨left A rhs, [], b⟩ v
      ⟨left A rhs, [], f (signature A rhs)⟩ 0 (passTime A rhs) := by
  have g := machine_run A (stdOut A rhs).reverse []
  rw [List.reverse_reverse, List.append_nil] at g
  change (machine A).run (machine A).init (stdOut A rhs).reverse =
    (signature A rhs, (stdOut A rhs).reverse) at g
  have r := (query A f).runs (marked_stdOut A rhs) [] b v
  simp only [query, Transducer.leftStage, g, List.reverse_reverse] at r
  exact r

def emit (f : Memory A → List Bool) : List ℕ → (List Bool → List Bool) → Prog
  | [], k => pushs (k [])
  | i :: is, k =>
    .seq (query A (fun s => (f s)[i]?.getD false)).prog
      (.branch (emit f is (fun l => k (true :: l))) (emit f is (fun l => k (false :: l))))

theorem emit_reach (f : Memory A → List Bool) (is : List ℕ) (k : List Bool → List Bool) :
    let out := k (is.map (fun i => (f (signature A rhs))[i]?.getD false))
    Reach (emit A f is k) (left A rhs) [] (At (left A rhs) out)
      (is.length * (passTime A rhs + 1) + out.length) := by
  induction is generalizing k with
  | nil => simpa [emit] using reach_pushs (k []) (left A rhs) []
  | cons i is ih =>
    let bit := (f (signature A rhs))[i]?.getD false
    intro out b v
    have q := query_runs A rhs (fun s => (f s)[i]?.getD false) b v
    obtain ⟨t, ht, r⟩ := ih (fun l => k (bit :: l)) bit (shiftBits 0 v)
    have a : Runs (if bit then emit A f is (fun l => k (true :: l))
        else emit A f is (fun l => k (false :: l))) ⟨left A rhs, [], bit⟩ (shiftBits 0 v) t 0
        (is.length * (passTime A rhs + 1) + out.length) := by
      have eo : out = k (bit :: is.map (fun j => (f (signature A rhs))[j]?.getD false)) := rfl
      rw [eo]
      cases e : bit <;> rw [e] at r <;> exact r
    refine ⟨t, ht, ?_⟩
    rw [emit, List.length_cons, Nat.succ_mul, show
      is.length * (passTime A rhs + 1) + (passTime A rhs + 1) + out.length =
      passTime A rhs + (is.length * (passTime A rhs + 1) + out.length + 1) by omega]
    exact Runs.seq q (.branch a)

def readWord (f : Memory A → List Bool) (n : ℕ) := emit A f (List.range n) id

theorem readWord_reach (f : Memory A → List Bool) {l : List Bool}
    (e : f (signature A rhs) = l) {n : ℕ} (en : l.length = n) :
    Reach (readWord A f n) (left A rhs) [] (At (left A rhs) l)
      (n * (passTime A rhs + 1) + n) := by
  have g := emit_reach A rhs f (List.range n) id
  have h : (List.range n).map (fun i => l[i]?.getD false) = l := by
    apply List.ext_getElem
    · simp [en]
    · intro i hi hj
      simp [List.getElem?_eq_getElem hj]
  simpa only [readWord, e, h, id_eq, List.length_range, en] using g

/-- Choose a label for each finite state when defining the program. On reachable states
the choice of representative cannot affect the label, by `tag_same`. -/
def tagOf (s : Memory A) := tag A (Function.invFun (fun x => signature A x) s)

theorem tagOf_eq : tagOf A (signature A rhs) = tag A rhs :=
  tag_same A (Function.invFun_eq (f := fun x => signature A x) (b := signature A rhs) ⟨rhs, rfl⟩)

def select := readWord A (tagOf A) (width A)

def selectTime := width A * (passTime A rhs + 1) + width A

theorem select_reach :
    Reach (select A) (left A rhs) [] (At (left A rhs) (tag A rhs)) (selectTime A rhs) :=
  readWord_reach A rhs _ (tagOf_eq A rhs) (tag_length A rhs)

section
omit cfg

/-- Only source boxes contributing a key need to agree at residue zero. -/
def Common : Prop := ∃ n, ∀ p ∈ branches A rhs, baseline p.1 = n

theorem common_of_boxes (h : ∃ n, ∀ X ∈ stdFairBoxes A rhs, baseline X = n) :
    Common A rhs := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun p hp => hn p.1 (mem_pairsOf hp)⟩

theorem common_of_branch_count (h : (branches A rhs).length ≤ 1) : Common A rhs := by
  unfold Common
  cases hx : branches A rhs with
  | nil => exact ⟨0, by simp⟩
  | cons p ps =>
    rw [hx, List.length_cons] at h
    have : ps = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨baseline p.1, by simp [this]⟩

theorem common_of_one (h : (stdFairBoxes A rhs).length ≤ 1) : Common A rhs := by
  apply common_of_boxes A rhs
  cases hx : stdFairBoxes A rhs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs =>
    refine ⟨baseline x, ?_⟩
    rw [hx, List.length_cons] at h
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this]

theorem common_of_dim (hd : Branches.kernelDim A ≤ 1) : Common A rhs := by
  by_cases h : (stdFairBoxes A rhs).length ≤ 1
  · exact common_of_one A rhs h
  have g := stdFairBoxes_map_toBox A rhs
  have n : 2 ≤ (Partition.partitionBoxes A rhs).length := by
    rw [← g, List.length_map, List.length_map]
    omega
  apply common_of_boxes A rhs
  refine ⟨0, ?_⟩
  intro X hx
  have hx' : X.affine.toBox ∈ Partition.partitionBoxes A rhs := by
    rw [← g]
    exact List.mem_map_of_mem (List.mem_map_of_mem hx)
  have d : X.d < Branches.kernelDim A := SlotWidths.dim_lt_of_two_le_length A n hx'
  exact Finset.sum_eq_zero fun j _ => by have := j.isLt; omega

theorem deficit_spec (p : Pair m) :
    deficit p + boxLen p.row.box = baseline p.1 ∧ deficit p ≤ p.1.d := by
  have h (j : Fin p.1.d) :=
    bits_bounds (w := p.1.B.width j)
      (show p.2.val j < p.1.F.den from
        Residue.lt_of_mem_residues (Finset.mem_filter.mp p.2.property).1 j)
  constructor
  · have len : boxLen p.row.box =
        ∑ j, bits p.1.F.den (p.1.B.width j) (p.2.val j) := by
      unfold boxLen
      apply Finset.sum_congr rfl
      intro j _
      change fieldLen ((p.1.B.width j - 1 - p.2.val j) / p.1.F.den + 1) = _
      rw [fieldLen, Nat.add_sub_cancel]
      rfl
    rw [len]
    unfold deficit loss baseline
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (h j).1
  · calc
      deficit p ≤ ∑ _ : Fin p.1.d, 1 := by
        unfold deficit loss
        apply Finset.sum_le_sum
        intro j _
        unfold gap
        have := (h j).2
        omega
      _ = _ := by simp

/-- For arbitrary boxes the remaining input-dependent terms are their baselines. -/
theorem pad_formula {p : Pair m} (hp : p ∈ ps) :
    Fair.padLen (rowsOf ps) p.row =
      (ps.map (fun q => (baseline q.1 + deficit p) - (baseline p.1 + deficit q))).foldr max 0 := by
  have pm : p.row ∈ rowsOf ps := List.mem_map_of_mem hp
  have hne : ((rowsOf ps).map RowBox.box) ≠ [] :=
    List.ne_nil_of_mem (List.mem_map_of_mem pm)
  obtain ⟨B, hb, eq⟩ := exists_payloadLen_eq hne
  obtain ⟨R, hr, rfl⟩ := List.mem_map.mp hb
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  change boxLen q.row.box = payLen (rowsOf ps) at eq
  have ep := (deficit_spec p).1
  unfold Fair.padLen
  symm
  apply SlotWidths.foldr_max_eq_of_mem
  · refine List.mem_map.mpr ⟨q, hq, ?_⟩
    have := (deficit_spec q).1
    omega
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    have hle : boxLen z.row.box ≤ payLen (rowsOf ps) :=
      boxLen_le_payloadLen (List.mem_map_of_mem (List.mem_map_of_mem hz))
    have := (deficit_spec z).1
    omega

example : gap 2 4 1 = 0 ∧ gap 2 5 1 = 1 ∧ gap 2 6 1 = 0 := by decide

/-- For equal baselines, the largest payload minus the selected payload is the
largest difference between the selected loss and a competing loss. -/
def difference (xs : List (Prog × ℕ)) (i : ℕ) : ℕ :=
  match xs[i]? with
  | none => 0
  | some a => (xs.map (fun b => a.2 - b.2)).foldr max 0

theorem difference_eq (h : Common A rhs) {i : ℕ} {p : Pair m}
    (hp : (branches A rhs)[i]? = some p) :
    difference ((branches A rhs).map report) i = Fair.padLen (rowsOf (branches A rhs)) p.row ∧
      Fair.padLen (rowsOf (branches A rhs)) p.row ≤ Branches.kernelDim A := by
  obtain ⟨n, hn⟩ := h
  let ps := branches A rhs
  have mem {q : Pair m} (hq : q ∈ ps) : q.1 ∈ stdFairBoxes A rhs := mem_pairsOf hq
  have pm : p ∈ ps := List.mem_of_getElem? hp
  rw [pad_formula _ pm]
  have ep := hn p pm
  constructor
  · rw [difference, List.getElem?_map, hp]
    change ((ps.map report).map (fun x => deficit p - x.2)).foldr max 0 = _
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro q hq
    change deficit p - deficit q = _
    rw [hn q hq, ep]
    omega
  · have upper : ∀ a ∈ ps.map
        (fun q => (baseline q.1 + deficit p) - (baseline p.1 + deficit q)),
        a ≤ Branches.kernelDim A := by
      intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      have h := (deficit_spec p).2.trans (stdFairBoxes_dim_le A (mem pm))
      rw [hn q hq, ep]
      omega
    have bound (xs : List ℕ) (h : ∀ x ∈ xs, x ≤ Branches.kernelDim A) :
        xs.foldr max 0 ≤ Branches.kernelDim A := by
      induction xs with
      | nil => exact Nat.zero_le _
      | cons x xs ih =>
        exact max_le (h x List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact bound _ upper

end

/-- Only the spread of normalized row lengths is bounded, not the lengths themselves. -/
def Spread : Prop := ∀ p ∈ branches A rhs,
  Fair.padLen (rowsOf (branches A rhs)) p.row ≤ radius A

theorem spread_of_baselines
    (h : ∀ p ∈ branches A rhs, ∀ q ∈ branches A rhs, baseline q.1 ≤ baseline p.1 + limit A + cfg.extra) :
    Spread A rhs := by
  intro p hp
  rw [pad_formula _ hp]
  have b := (deficit_spec p).2.trans (stdFairBoxes_dim_le A (mem_pairsOf hp))
  have bound (xs : List ℕ) (g : ∀ x ∈ xs, x ≤ radius A) : xs.foldr max 0 ≤ radius A := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      exact max_le (g x List.mem_cons_self) (ih fun a ha => g a (List.mem_cons_of_mem _ ha))
  apply bound
  intro a ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
  have := h p hp q hq
  unfold radius
  omega

theorem spread_of_common (h : Common A rhs) : Spread A rhs := by
  obtain ⟨n, hn⟩ := h
  apply spread_of_baselines
  intro p hp q hq
  rw [hn p hp, hn q hq]
  omega

/-- A bound on the ratio of the numbers of tuples in normalized boxes. -/
def VolumeRatio (C : ℕ) : Prop :=
  ∀ p ∈ branches A rhs, ∀ q ∈ branches A rhs, q.row.box.size ≤ C * p.row.box.size

theorem size_le_exp (p : Pair m) : p.row.box.size ≤ 2 ^ boxLen p.row.box := by
  rw [boxLen, ← Finset.prod_pow_eq_pow_sum, Box.size]
  exact Finset.prod_le_prod fun _ _ => le_two_pow_fieldLen _

theorem spread_of_volume {C : ℕ} (h : VolumeRatio A rhs C)
    (hc : fieldLen C ≤ limit A + cfg.extra) : Spread A rhs := by
  intro p hp
  let ps := branches A rhs
  have hne : ((rowsOf ps).map RowBox.box) ≠ [] :=
    List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hp))
  obtain ⟨B, hb, eq⟩ := exists_payloadLen_eq hne
  obtain ⟨R, hr, rfl⟩ := List.mem_map.mp hb
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  change boxLen q.row.box = payLen (rowsOf (branches A rhs)) at eq
  have hd : q.row.box.dim ≤ Branches.kernelDim A := stdFairBoxes_dim_le A (mem_pairsOf hq)
  have le : boxLen q.row.box ≤ q.row.box.dim + (fieldLen C + boxLen p.row.box) := by
    apply (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
    rw [pow_add, pow_add]
    exact (two_pow_boxLen_le _).trans (Nat.mul_le_mul_left _
      ((h p hp q hq).trans (Nat.mul_le_mul (le_two_pow_fieldLen C) (size_le_exp p))))
  unfold Fair.padLen radius
  omega

theorem volume_of_spread (h : Spread A rhs) :
    VolumeRatio A rhs (2 ^ (radius A + Branches.kernelDim A)) := by
  intro p hp q hq
  have hd : p.row.box.dim ≤ Branches.kernelDim A := stdFairBoxes_dim_le A (mem_pairsOf hp)
  have hq' : boxLen q.row.box ≤ payLen (rowsOf (branches A rhs)) :=
    boxLen_le_payloadLen (List.mem_map_of_mem (List.mem_map_of_mem hq))
  have hp' := h p hp
  unfold Fair.padLen at hp'
  have le : boxLen q.row.box ≤ radius A + boxLen p.row.box := by omega
  calc
    _ ≤ 2 ^ boxLen q.row.box := size_le_exp _
    _ ≤ 2 ^ (radius A + boxLen p.row.box) := Nat.pow_le_pow_right (by decide) le
    _ ≤ _ := by
      rw [pow_add, pow_add, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ((two_pow_boxLen_le _).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd)))

def delta (P x y : ℕ) := (x + P - y % P) % P

theorem delta_eq {P x y : ℕ} (hy : y ≤ x) (hx : x < y + P) :
    delta P x y = x - y := by
  have h : y % P < P := Nat.mod_lt _ (by omega)
  have g : x + P - y % P ≡ x - y [MOD P] := by
    apply Nat.ModEq.add_right_cancel (Nat.mod_modEq y P)
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hy]
    exact Nat.add_mod_right x P
  unfold Nat.ModEq at g
  exact g.trans (Nat.mod_eq_of_lt (by omega))

def distance (a b : Prog × ℕ × ℕ) :=
  delta (period A) (b.2.2 + a.2.1 + radius A) (a.2.2 + b.2.1) - radius A

theorem distance_eq (h : Spread A rhs) {p q : Pair m} (hp : p ∈ branches A rhs)
    (hq : q ∈ branches A rhs) :
    distance A (detail A p) (detail A q) =
      (baseline q.1 + deficit p) - (baseline p.1 + deficit q) := by
  have bp := h p hp
  have bq := h q hq
  unfold Fair.padLen at bp bq
  have len {u : Pair m} (hu : u ∈ branches A rhs) :
      boxLen u.row.box ≤ payLen (rowsOf (branches A rhs)) :=
    boxLen_le_payloadLen (List.mem_map_of_mem (List.mem_map_of_mem hu))
  have lp := len hp
  have lq := len hq
  have ep := (deficit_spec p).1
  have eq := (deficit_spec q).1
  let x := baseline q.1 + deficit p + radius A
  let y := baseline p.1 + deficit q
  have e : delta (period A) (baseline q.1 % period A + deficit p + radius A)
      (baseline p.1 % period A + deficit q) = delta (period A) x y := by
    unfold delta x y
    rw [Nat.mod_add_mod]
    let r := (baseline p.1 + deficit q) % period A
    have hr : r < period A := Nat.mod_lt _ (Nat.succ_pos _)
    change (_ + period A - r) % period A = (_ + period A - r) % period A
    apply Nat.ModEq.add_right_cancel' r
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
    exact (((Nat.mod_modEq _ _).add_right _).add_right _).add_right _
  simp only [distance, detail]
  rw [e, delta_eq (by unfold x y; omega) (by unfold x y period; omega)]
  unfold x y
  omega

-- Radius 4, including wraparound in either direction and both endpoints.
example : delta 9 (1 + 4) 6 - 4 = 4 ∧ delta 9 (6 + 4) 1 - 4 = 0 ∧
    delta 9 (8 + 4) 8 - 4 = 0 := by decide

def recoverPad (xs : List (Prog × ℕ × ℕ)) (i : ℕ) : ℕ :=
  match xs[i]? with
  | none => 0
  | some a => (xs.map (distance A a)).foldr max 0

theorem recoverPad_eq (h : Spread A rhs) {i : ℕ} {p : Pair m}
    (hp : (branches A rhs)[i]? = some p) :
    recoverPad A ((branches A rhs).map (detail A)) i = Fair.padLen (rowsOf (branches A rhs)) p.row := by
  have pm := List.mem_of_getElem? hp
  rw [recoverPad, List.getElem?_map, hp, pad_formula _ pm]
  simp only [Option.map_some, List.map_map]
  congr 1
  apply List.map_congr_left
  exact fun _ hq => distance_eq A rhs h pm hq

def maskWidth := fieldLen (radius A + 1)

def maskCode (i : ℕ) (s : Memory A) : List Bool :=
  toBits (maskWidth A)
    (recoverPad A ((branches A (Function.invFun (fun x => signature A x) s)).map (detail A)) i)

def load (i : ℕ) : Prog :=
  emit A (maskCode A i) (List.range (maskWidth A))
    (fun bits => List.replicate (ofBits bits) true)

def loadBudget := maskWidth A * (passTime A rhs + 1) + radius A

theorem load_places_spread (h : Spread A rhs) :
    Places (left A rhs) (branches A rhs) (load A) (loadBudget A rhs) := by
  intro i p hp
  have eq := recoverPad_eq A rhs h hp
  have le := h p (List.mem_of_getElem? hp)
  let d := Fair.padLen (rowsOf (branches A rhs)) p.row
  have lt : d < 2 ^ maskWidth A :=
    (Nat.lt_succ_of_le le).trans_le (le_two_pow_fieldLen _)
  have word : maskCode A i (signature A rhs) = toBits (maskWidth A) d := by
    have e : signature A (Function.invFun (fun x => signature A x) (signature A rhs)) = signature A rhs :=
      Function.invFun_eq (f := fun x => signature A x) (b := signature A rhs) ⟨rhs, rfl⟩
    rw [maskCode, details_same A e, eq]
  have g := emit_reach A rhs (maskCode A i) (List.range (maskWidth A))
    (fun bits => List.replicate (ofBits bits) true)
  have read : (List.range (maskWidth A)).map
      (fun j => (toBits (maskWidth A) d)[j]?.getD false) = toBits (maskWidth A) d := by
    apply List.ext_getElem
    · simp
    · intro j _ hj
      simp [List.getElem?_eq_getElem hj]
  simp only [word, read, ofBits_toBits_of_lt lt, List.length_range, List.length_replicate] at g
  exact ⟨_, Nat.add_le_add le_rfl le, g⟩

theorem load_places (h : Common A rhs) :
    Places (left A rhs) (branches A rhs) (load A) (loadBudget A rhs) :=
  load_places_spread A rhs (spread_of_common A rhs h)

/-- One program for all lengths with bounded differences between payload lengths. -/
def fixed := run A (select A) (load A)

def fixedBudget := selectTime A rhs + 3 * width A + loadBudget A rhs

theorem fixed_runs_spread (h : Spread A rhs) (v : ℕ → Bool) (bit : Bool) :
    ∃ t c, EndState (left A rhs) (branches A rhs) [] v t ∧
      Runs (fixed A) ⟨left A rhs, [], bit⟩ v t ((resetT (branches A rhs)).used v) c ∧
      c ≤ fixedBudget A rhs + ((resetT (branches A rhs)).cost v + overhead (branches A rhs) v) :=
  run_spec A rhs (select_reach A rhs) (load_places_spread A rhs h) v bit

theorem fixed_runs (h : Common A rhs) (v : ℕ → Bool) (bit : Bool) :
    ∃ t c, EndState (left A rhs) (branches A rhs) [] v t ∧
      Runs (fixed A) ⟨left A rhs, [], bit⟩ v t ((resetT (branches A rhs)).used v) c ∧
      c ≤ fixedBudget A rhs + ((resetT (branches A rhs)).cost v + overhead (branches A rhs) v) :=
  run_spec A rhs (select_reach A rhs) (load_places A rhs h) v bit

theorem pass_linear :
    ∃ K : ℕ, ∀ b, passTime A b + 1 ≤ K * inputLen b := by
  let k := (machine A).code.len + 1
  refine ⟨(18 * k + 11 * WW A + 6) * stdTapeConst A + 1, ?_⟩
  intro b
  have pos := one_le_inputLen b
  have hn : 1 ≤ (stdOut A b).length := by rw [length_stdOut]; omega
  have cells : (stdOut A b).length ≤ stdTapeConst A * inputLen b := by
    rw [length_stdOut]
    unfold stdTapeConst
    nlinarith
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  exact Nat.add_le_add ((stageTime_le (k := k) hn).trans (Nat.mul_le_mul_left _ cells)) pos

theorem fixed_linear :
    ∃ K : ℕ, ∀ b, fixedBudget A b ≤ K * inputLen b := by
  obtain ⟨K, hk⟩ := pass_linear A
  refine ⟨(width A + maskWidth A) * K + (4 * width A + radius A), ?_⟩
  intro b
  have h := Nat.mul_le_mul_left (width A + maskWidth A) (hk b)
  have g := Nat.le_mul_of_pos_right (4 * width A + radius A) (one_le_inputLen b)
  unfold fixedBudget selectTime loadBudget
  rw [Nat.add_mul, Nat.mul_assoc]
  refine le_trans ?_ (Nat.add_le_add h g)
  exact le_of_eq (by ring)

section
omit cfg

/-- Input-independent padding bound for a family of right-hand sides. -/
def Fits (B : ℕ) : Prop := ∀ p ∈ branches A rhs,
  Fair.padLen (rowsOf (branches A rhs)) p.row ≤ B

theorem spread_of_fits {B : ℕ} (h : Fits A rhs B) :
    let _ : Headroom A := ⟨B⟩
    Spread A rhs := by
  intro inst p hp
  exact (h p hp).trans (Nat.le_add_left _ _)

/-- The two uniform boundedness criteria are equivalent on any input family. -/
theorem uniform_iff (S : Set (Fin k → ℤ)) :
    (∃ B, ∀ b ∈ S, Fits A b B) ↔ (∃ C, ∀ b ∈ S, VolumeRatio A b C) := by
  constructor
  · rintro ⟨B, h⟩
    let localCfg : Headroom A := ⟨B⟩
    exact ⟨2 ^ (radius A + Branches.kernelDim A),
      fun b hb => volume_of_spread A b (spread_of_fits A b (h b hb))⟩
  · rintro ⟨C, h⟩
    let localCfg : Headroom A := ⟨fieldLen C⟩
    exact ⟨radius A, fun b hb =>
      spread_of_volume A b (h b hb) (Nat.le_add_left _ _)⟩

end

end
end Directory
end LinearFiber.EarlyControl
