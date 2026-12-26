module

public import LinearFiber.SignedBank
public import LinearFiber.PresburgerBank
public import LinearFiber.EarlyControl
public import LinearFiber.DecodedRestart

/-!
# A common sampler for signed and Presburger inputs on independent heads

`Front.signed_machine` and `Front.pres_machine` start with one ordinary input word.
They classify the fiber and sample once in the finite nonempty case. The deterministic
front end preserves one binary stack per active branch and passes it through static wiring.

The intermediate statements are `Assembly.signed_sampler` and `Assembly.pres_sampler`. Their sources are
the binary stacks of the prepared standard forms, one per active sign or piece/sign combination
(`signedTapes`, `presTapes`). The caller decides feasibility and infinitude before sampling.
`Assembly.signed_complete` and `Assembly.pres_complete` allow other fixed source placements.
These also specify the deterministic zero-key exit.

The construction reads the saved tapes to select a finite directory and to append unary marks
for normalized widths. A simultaneous scan computes the padding even across unrelated matrices.
The gate checks the common header and stops at the first nonzero padding bit. On acceptance the
selected code writes the converted output before restoring its private stack. A separate bit
records success, including an empty output word.

`trial_exec` accounts for an individual attempt. `retry_exec` amortizes the finite dispatch
over the cost of the merged trial. `Assembly.Linear` gives a uniform expected budget and an
almost-sure run with the reference sample and bit count. Finite tables and choices of layouts
are mathematical constructions; their compile-time size is unrestricted.
-/

@[expose] public section
namespace LinearFiber.MergedBank

open MultiTape Cost Fair Fair.Tape FairReset BinaryOutput Padding Prefix


/-! ## Parallel unary differences -/

variable {k : ℕ}
abbrev tracks (k : ℕ) := Bank.pair (.vec k) (.vec k)

def marks (n : ℕ) := List.replicate n true

def layout (e : Fin k → ℕ) (t : ℕ) : State (tracks k) Unit :=
  ((), (fun i => ⟨marks (min t (e i)), marks (e i - t)⟩),
    fun i => ⟨marks (t - e i), []⟩)

def live (v : (tracks k).data Window) : Bool :=
  decide (∃ i : Fin k, (v.1 i).2.1.isSome = true)

def tick : Code (tracks k) 1 Unit :=
  .step fun _ v => ((), (fun _ => .next),
    fun i => if (v.1 i).2.1.isSome then .stay else .put true)

def scan : Code (tracks k) 1 Unit := .loop (fun _ => live) tick

theorem live_layout (e : Fin k → ℕ) (t : ℕ) :
    live (view (tracks k) (layout e t).2) = true ↔ ∃ i, t < e i := by
  simp [live, layout, tracks, view, see, marks, Nat.sub_eq_zero_iff_le]

theorem tick_exec (e : Fin k → ℕ) (t : ℕ) :
    MultiTape.Pure tick (layout e t) (layout e (t+1)) 1 := by
  intro ω
  have h : Exec tick (layout e t) ω _ 0 1 := Exec.step
  convert h using 1
  simp only [layout, update, tracks, move, view]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  all_goals
    funext i
    dsimp only
    by_cases b : t < e i
    · simp only [show e i - t = (e i - (t+1)) + 1 by omega,
        show min (t+1) (e i) = min t (e i) + 1 by omega,
        show t+1-e i = 0 by omega, show t-e i = 0 by omega,
        marks, List.replicate_succ]
      rfl
    · simp only [show e i - t = 0 by omega, show e i - (t+1) = 0 by omega,
        show min (t+1) (e i) = min t (e i) by omega,
        show t+1-e i = t-e i+1 by omega, marks, List.replicate_succ]
      rfl

theorem scan_exec (e : Fin k → ℕ) (M : ℕ)
    (hm : ∀ t, (∃ i, t < e i) ↔ t < M) (t n : ℕ) (hn : t + n = M) :
    MultiTape.Pure scan (layout e t) (layout e M) (2*n+1) := by
  induction n generalizing t with
  | zero =>
    simp only [Nat.add_zero] at hn
    subst t
    intro ω
    apply Exec.done
    simp [← Bool.not_eq_true, live_layout, hm]
  | succ n ih =>
    rw [show 2*(n+1)+1 = 1+(2*n+1)+1 by omega]
    exact MultiTape.Pure.more ((live_layout e t).mpr ((hm t).mpr (by omega)))
      (tick_exec e t) (ih (t+1) (by omega))


theorem differences (e : Fin k → ℕ) :
    MultiTape.Pure scan (layout e 0) (layout e (Finset.univ.sup e))
      (2 * Finset.univ.sup e + 1) :=
  scan_exec e _ (by simp [Finset.lt_sup_iff]) 0 _ (Nat.zero_add _)

open EarlyControl.Directory
open scoped Classical

theorem corrected {d w r : ℕ} (hr : r < d) :
    bits d w r = (w / d).size -
      (if ∃ t, t ≤ r ∧ scaled w d t then 1 else 0) := by
  classical
  have hd : 0 < d := by omega
  have hs : ∀ n, (w / d).size ≤ n ↔ w < d * 2^n := by
    intro n
    rw [Nat.size_le, Nat.div_lt_iff_lt_mul hd, Nat.mul_comm]
  have a := (bits_le hd w r _).mp le_rfl
  have b := (hs _).mp le_rfl
  have c := (bits_le hd w r (w/d).size).mpr (by omega)
  have f := Nat.mul_le_mul_left d (Nat.one_le_two_pow (n := bits d w r))
  rw [Nat.mul_one] at f
  have g : (w/d).size ≤ bits d w r + 1 := by
    rw [hs, pow_succ, ← Nat.mul_assoc]
    omega
  split
  · rename_i h
    obtain ⟨t, ht, n, he⟩ := h
    have hw : w = d * 2^n + t := by exact_mod_cast he
    have := (bits_le hd w r n).mpr (by omega)
    have := mt (hs n).mp (by omega)
    omega
  · rename_i h
    by_contra hn
    have := mt (hs (bits d w r)).mpr (by omega)
    exact h ⟨w - d * 2^bits d w r, by omega, bits d w r,
      by exact_mod_cast (show w = d * 2^bits d w r + (w - d * 2^bits d w r) by omega)⟩

/-! ## Header and reusable short-circuit padding -/

def readField (k : ℕ) : ℕ → Code .one 1 (Fin k → Bool)
  | 0 => .skip
  | n+1 => .seq (readField k n) (.draw fun q b i => if i.val = n then b else q i)

theorem read_exec (n : ℕ) (q : Fin k → Bool) (s : Head) (ω : Stream) :
    Exec (readField k n) (q,s) ω ((fun i => if i.val < n then ω i.val else q i),s) n n := by
  induction n with
  | zero => simp [readField]; exact .skip
  | succ n ih =>
    have h : (fun i : Fin k => if i.val < n+1 then ω i.val else q i) =
        fun i => if i.val = n then shiftBits n ω 0 else if i.val < n then ω i.val else q i := by
      funext i
      simp only [shiftBits, Nat.add_zero]
      split_ifs <;> first | rfl | omega | congr 1
    rw [h, readField]
    exact .seq ih .draw

def testPad : Code .one 1 Bool :=
  .loop (fun b v => !b && v.2.1.isSome)
    (.seq (.draw fun _ x => x) (.step fun b _ => (b, .next)))

def stop (n : ℕ) (ω : Stream) := (List.range n).find? ω

def countRead (n : ℕ) (ω : Stream) := ((stop n ω).map Nat.succ).getD n

theorem pad_exec (n : ℕ) (p : List Bool) (ω : Stream) :
    let u := countRead n ω
    Exec testPad (false, ⟨p, marks n⟩) ω
      ((stop n ω).isSome, ⟨marks u ++ p, marks (n-u)⟩) u (3*u+1) := by
  induction n generalizing p ω with
  | zero => exact .done rfl
  | succ n ih =>
    have step : Exec (B := .one) (w := 1)
        (.seq (.draw fun (_ : Bool) x => x) (.step fun b _ => (b, .next)))
        (false, ⟨p, marks (n+1)⟩) ω (ω 0, ⟨true::p, marks n⟩) 1 2 := by
      rw [marks, List.replicate_succ]
      exact .seq .draw .step
    have hs : stop (n+1) ω = if ω 0 then some 0 else
        (stop n (shiftBits 1 ω)).map Nat.succ := by
      simp [stop, List.range_succ_eq_map, List.find?_cons, List.find?_map,
        shiftBits, Nat.add_comm, show shiftBits 1 ω = fun i => ω (i+1) by
          funext i; simp [shiftBits, Nat.add_comm]]
      cases ω 0 <;> rfl
    cases hb : ω 0 with
    | true =>
      rw [hb] at step
      simp only [countRead, hs, hb, ↓reduceIte, Option.map_some, Option.getD_some,
        Option.isSome_some, Nat.add_sub_cancel]
      exact Exec.more (n := 1) (m := 0) (c := 2) (d := 1)
        (by simp [marks, List.replicate_succ, view, see]) step (.done rfl)
    | false =>
      rw [hb] at step
      have hc : countRead (n+1) ω = 1 + countRead n (shiftBits 1 ω) := by
        simp only [countRead, hs, hb, Bool.false_eq_true, ↓reduceIte]
        cases stop n (shiftBits 1 ω) <;> simp [Nat.add_comm]
      dsimp only
      rw [hc, hs, hb]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_map]
      generalize hu : countRead n (shiftBits 1 ω) = u
      have h := ih (true::p) (shiftBits 1 ω)
      dsimp only at h
      rw [hu] at h
      rw [show n+1-(1+u) = n-u by omega, show 3*(1+u)+1 = 2+(3*u+1)+1 by omega,
        show marks (1+u) ++ p = marks u ++ true::p by
          rw [Nat.add_comm, marks, List.replicate_succ', List.append_assoc]; rfl]
      exact Exec.more (by simp [marks, List.replicate_succ, view, see]) step h

open SignedBank

def reusable : Code .one 1 Bool :=
  .seq testPad (lift (Lens.id .one) (CLens.unit Bool) (rewind 1))

theorem reusable_exec (n : ℕ) (ω : Stream) :
    let u := countRead n ω
    Exec reusable (false, ⟨[], marks n⟩) ω
      ((stop n ω).isSome, ⟨[], marks n⟩) u (5*u+2) := by
  have hu : countRead n ω ≤ n := by
    unfold countRead
    cases h : stop n ω with
    | none => exact le_rfl
    | some i =>
      have hi := List.mem_of_find?_eq_some h
      simp at hi
      exact hi
  let u := countRead n ω
  have a := pad_exec n [] ω
  simp only [List.append_nil] at a
  have b := lift_exec (Lens.id .one) (CLens.unit Bool) (stop n ω).isSome
    (⟨[], []⟩ : Head) (rewind_exec (w := 1) (marks u) (marks (n-u)) (shiftBits u ω))
  have e : (marks u).reverse ++ marks (n-u) = marks n := by
    simp [marks, Nat.add_sub_of_le (show u ≤ n from hu)]
  rw [e, show (marks u).length = u by simp [marks]] at b
  dsimp only
  rw [show 5*countRead n ω+2 = 3*u+1+(2*u+1) by unfold u; omega]
  exact Exec.seq (m := 0) a b

variable {m : ℕ}

theorem header_exec (ps : List (Pair m)) (ω : Stream) (s : Head) :
    let h := hdrLen (rowsOf ps)
    ∃ q : Fin h → Bool, Exec (readField h h) (fun _ => false,s) ω (q,s) h h ∧
      ofBits (List.ofFn q) = hdr (rowsOf ps) ω := by
  refine ⟨_, read_exec _ _ _ _, ?_⟩
  simp [hdr, takeBits]

theorem selected_exec (ps : List (Pair m)) (p : Pair m) (ω : Stream) :
    let rs := rowsOf ps
    let n := padLen rs p.row
    let u := ((padOne rs p.row ω).map Nat.succ).getD n
    Exec reusable (false, ⟨[], marks n⟩) (shiftBits (hdrLen rs) ω)
      ((padOne rs p.row ω).isSome, ⟨[], marks n⟩) u (5*u+2) :=
  reusable_exec _ _

def dispatch (ps : List (Pair m)) (ω : Stream) : Option (Pair m) × ℕ :=
  let rs := rowsOf ps
  let h := hdrLen rs
  match ps[hdr rs ω]? with
  | none => (none,h)
  | some p =>
    match stop (padLen rs p.row) (shiftBits h ω) with
    | some i => (none,h+i+1)
    | none => (some p,h+padLen rs p.row)

theorem dispatch_spec (ps : List (Pair m)) (sel : (X : FairBox m) → List (Spec X.w))
    (ω : Stream) :
    let d := dispatch ps ω
    match d.1 with
    | none => (outT ps sel).result ω = none ∧ (outT ps sel).used ω = d.2
    | some p =>
      let r := FairBox.rewind p.1 p.2
      let v := shiftBits d.2 ω
      v = bstream ps p ω ∧ (outT ps sel).used ω = d.2 + r.used p.1.cs v ∧
      (outT ps sel).result ω = if r.bit p.1.cs v then
        some fun i => (Arithmetic.num (p.1.Λ.idx (.out i)) (r.out p.1.cs v)).toNat
      else none := by
  cases h : ps[hdr (rowsOf ps) ω]? with
  | none => simp [dispatch, h, outT_result, outT_used, resetT]
  | some p =>
    have e : stop (padLen (rowsOf ps) p.row) (shiftBits (hdrLen (rowsOf ps)) ω) =
        padOne (rowsOf ps) p.row ω := rfl
    cases hp : padOne (rowsOf ps) p.row ω <;>
      simp [dispatch, h, e, hp, outT_result, outT_used, resetT, bstream]
    rfl

variable {B C : Bank} {Q R : Type} [Finite Q] [Finite R] {w : ℕ}

def join (x : State B Q) (y : State C R) : State (.pair B C) (Q × R) :=
  ((x.1,y.1),x.2,y.2)

def both (a : Code B w Q) (b : Code C w R) : Code (.pair B C) w (Q × R) :=
  .seq (lift (Lens.fst B C) (CLens.fst Q R) a)
    (lift (Lens.snd B C) (CLens.snd Q R) b)

theorem both_exec {a : Code B w Q} {b : Code C w R}
    {x x' : State B Q} {y y' : State C R} {n t : ℕ}
    (ha : MultiTape.Pure a x x' n) (hb : MultiTape.Pure b y y' t) :
    MultiTape.Pure (both a b) (join x y) (join x' y') (n+t) := by
  intro ω
  exact Exec.seq
    (lift_exec (Lens.fst B C) (CLens.fst Q R) (x.1,y.1) (x.2,y.2) (ha ω))
    (lift_exec (Lens.snd B C) (CLens.snd Q R) (x'.1,y.1) (x'.2,y.2) (hb _))


def widths (ps : List (Pair m)) (i : Fin ps.length) := boxLen (ps.get i).row.box

theorem family_max (ps : List (Pair m)) :
    ∀ t, (∃ i, t < widths ps i) ↔ t < payLen (rowsOf ps) := by
  intro t
  have aux : ∀ xs : List (Pair m), t < payLen (rowsOf xs) ↔
      ∃ p ∈ xs, t < boxLen p.row.box := by
    intro xs
    induction xs with
    | nil => simp [payLen, rowsOf, payloadLen]
    | cons x xs ih =>
      change t < max (boxLen x.row.box) (payLen (rowsOf xs)) ↔ _
      rw [lt_max_iff, ih]
      simp
  rw [aux]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,List.get_mem ps i,hi⟩
  · rintro ⟨p,hp,ht⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨i,ht⟩

theorem family_exec (ps : List (Pair m)) :
    let M := payLen (rowsOf ps)
    MultiTape.Pure scan (layout (widths ps) 0) (layout (widths ps) M) (2*M+1) := by
  exact scan_exec _ _ (family_max ps) 0 _ (Nat.zero_add _)

theorem family_pad (ps : List (Pair m)) (i : Fin ps.length) :
    ((layout (widths ps) (payLen (rowsOf ps))).2.2 i).past =
      marks (padLen (rowsOf ps) (ps.get i).row) := rfl


open FairIntegration Signed Bounded Elimination Presburger

noncomputable section

def slots (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) :=
  (List.finRange (Partition.maxBoxCount A)).filterMap fun i =>
    (slotFairBox A b i).map fun X => (i.val,X)

theorem slots_order (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) :
    (slots A b).map Prod.snd = stdFairBoxes A b := by
  simp [slots, stdFairBoxes, List.map_filterMap, Option.map_map, Function.comp_def]

variable {l : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)
  (b : Fin k → ℤ) (h : Fin l → ℤ)

def signs :=
  (allSigns m).flatMap fun σ =>
    if trivialBranch A H σ then
      (slots (signMat A H σ) (signRhs b h σ)).map fun x => ((σ,x.1),x.2)
    else []

theorem signs_order : (signs A H b h).map Prod.snd = signedFairBoxes A H b h := by
  simp only [signs, signedFairBoxes, List.map_flatMap]
  congr 1
  funext σ
  unfold branchFairBoxes
  split <;> simp [Function.comp_def, slots_order]

variable (n p : ℕ) (q : QF) (t : Fin p → ℤ)

def pieces :=
  (acceptList q).flatMap fun θ =>
    (signs (wA n p q) (wH n p q θ.1) (wb q t) (wh q θ)).map fun x => ((θ,x.1),x.2)

theorem pieces_order : (pieces n p q t).map Prod.snd = presFairBoxes n p q t := by
  simp [pieces, presFairBoxes, List.map_flatMap, Function.comp_def, signs_order]

variable {α : Type}

def keyed (xs : List (α × FairBox m)) : List (α × Pair m) :=
  xs.flatMap fun x => (pairsOf [x.2]).map fun y => (x.1,y)

theorem keyed_order (xs : List (α × FairBox m)) :
    (keyed xs).map Prod.snd = pairsOf (xs.map Prod.snd) := by
  simp [keyed, pairsOf, List.map_flatMap, List.flatMap_map, Function.comp_def]

theorem position (xs : List (α × FairBox m)) (i : ℕ) :
    ((keyed xs)[i]?).map Prod.snd = (pairsOf (xs.map Prod.snd))[i]? := by
  rw [← keyed_order, List.getElem?_map]

end


def atHead (i : Fin k) : Lens .one (.vec k) 1 where
  get hs := hs i
  set x hs := fun j => if j = i then x else hs j
  win v := v i
  acts a := fun j => if j = i then a else .stay
  get_set := by intros; simp
  set_set := by intros; funext j; by_cases h : j = i <;> simp [h]; rfl
  win_view _ := rfl
  move_acts hs a := by
    funext j
    by_cases h : j = i
    · subst j; simp [move]
    · simp [move, h, AlignmentBounds.act_stay]

abbrev Control (d : ℕ) := (Fin d → Bool) × Bool
abbrev area (k : ℕ) := Bank.pair .one (.vec k)

variable {d : ℕ}

def onPad (i : Fin k) : Code (area k) 1 (Control d) :=
  lift ((atHead i).comp (Lens.snd .one (.vec k))) (CLens.snd _ _) reusable

def choose : List (Fin k) → Code (area k) 1 (Control d)
  | [] => .skip
  | i::is => .branch (fun q _ => decide (ofBits (List.ofFn q.1) = i.val))
      (onPad i) (choose is)

def start (q : Fin d → Bool) (s : Head) (xs : Fin k → Head) (b : Bool) :
    State (area k) (Control d) := ((q,b),s,xs)

theorem choose_hit (is : List (Fin k)) (q : Fin d → Bool) (s : Head)
    (xs : Fin k → Head) (ω : Stream) (i : Fin k) (hi : i ∈ is)
    (he : ofBits (List.ofFn q) = i.val) (n : ℕ) (hx : xs i = ⟨[],marks n⟩) :
    ∃ t ≤ is.length, Exec (choose is) (start q s xs false) ω
      (start q s xs (stop n ω).isSome) (countRead n ω) (5*countRead n ω+2+t) := by
  induction is with
  | nil => simp at hi
  | cons j js ih =>
    by_cases h : i = j
    · subst j
      refine ⟨1, by simp, Exec.branch ?_⟩
      simp only [start, he, decide_true, ↓reduceIte]
      have a := lift_exec ((atHead i).comp (Lens.snd .one (.vec k)))
        (CLens.snd (Fin d → Bool) Bool) (q,false) (s,xs) (reusable_exec n ω)
      have ee : (fun j => if j = i then xs i else xs j) = xs := by
        funext j; split <;> simp_all
      simpa [ee, emb, Lens.comp, Lens.snd, atHead, CLens.snd, ← hx, onPad] using a
    · obtain ⟨t,ht,a⟩ := ih (by simpa [h] using hi)
      refine ⟨t+1, by simp [ht], ?_⟩
      rw [← Nat.add_assoc]
      apply Exec.branch
      have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
      simpa [start, he, hne] using a

theorem choose_miss (is : List (Fin k)) (q : Fin d → Bool) (s : Head)
    (xs : Fin k → Head) (ω : Stream) (he : k ≤ ofBits (List.ofFn q)) :
    Exec (choose is) (start q s xs false) ω (start q s xs false) 0 is.length := by
  induction is with
  | nil => exact .skip
  | cons i is ih =>
    apply Exec.branch
    have hne : ofBits (List.ofFn q) ≠ i.val := by omega
    simpa [start, hne] using ih


def gate (k d : ℕ) : Code (area k) 1 (Control d) :=
  .seq (lift (Lens.fst .one (.vec k)) (CLens.fst _ _) (readField d d))
    (choose (List.finRange k))

theorem gate_exec (s : Head) (xs : Fin k → Head) (ω : Stream) (d : ℕ) :
    let q : Fin d → Bool := fun i => ω i.val
    ∀ (b : Bool) (u t : ℕ),
      Exec (choose (List.finRange k)) (start q s xs false) (shiftBits d ω)
        (start q s xs b) u t →
      Exec (gate k d) (start (fun _ => false) s xs false) ω
        (start q s xs b) (d+u) (d+t) := by
  intro q b u t h
  have a := read_exec (k := d) d (fun _ => false) s ω
  simp only [Fin.is_lt, ↓reduceIte] at a
  exact Exec.seq (lift_exec (Lens.fst .one (.vec k)) (CLens.fst _ Bool)
    (q,false) (s,xs) a) h


/-- Move all heads back in parallel. At the left end back is a no-op. -/
def retreatAll : Code (tracks k) 1 Unit :=
  .step fun _ _ => ((), (fun _ => .back), fun _ => .back)

def returnAll : Code (tracks k) 1 Unit :=
  .loop (fun _ v => decide (∃ i : Fin k, (v.1 i).1.isSome = true)) retreatAll

def returning (n t : ℕ) : Head := ⟨marks (n-t), marks (min t n)⟩

def returningState (e : Fin k → ℕ) (M t : ℕ) : State (tracks k) Unit :=
  ((), (fun i => returning (e i) t), fun i => returning (M-e i) t)

theorem back_one (n t : ℕ) :
    act (returning n t) (.back : Act 1) = returning n (t+1) := by
  unfold returning
  by_cases h : t < n
  · rw [show n-t = n-(t+1)+1 by omega, show min (t+1) n = min t n+1 by omega]
    simp only [marks, List.replicate_succ]
    rfl
  · rw [show n-t = 0 by omega, show n-(t+1) = 0 by omega,
      show min (t+1) n = min t n by omega]
    rfl

theorem return_exec (e : Fin k → ℕ) (M : ℕ)
    (hm : ∀ t, (∃ i, t < e i) ↔ t < M) (t n : ℕ) (hn : t+n = M) :
    MultiTape.Pure returnAll (returningState e M t) (returningState e M M) (2*n+1) := by
  induction n generalizing t with
  | zero =>
    simp only [Nat.add_zero] at hn
    subst t
    intro ω
    apply Exec.done
    have h := mt (hm M).mp (lt_irrefl M)
    simp [returningState, returning, tracks, view, see, marks, h,
      Nat.sub_eq_zero_iff_le] at *
  | succ n ih =>
    rw [show 2*(n+1)+1 = 1+(2*n+1)+1 by omega]
    refine MultiTape.Pure.more ?_ ?_ (ih (t+1) (by omega))
    · simpa [returningState, returning, tracks, view, see, marks,
        Nat.sub_eq_zero_iff_le] using (hm t).mpr (by omega)
    · intro ω
      have a : Exec retreatAll (returningState e M t) ω _ 0 1 := Exec.step
      convert a using 1
      simp only [update, returningState, tracks, move, back_one]

def prepare : Code (tracks k) 1 Unit := .seq scan returnAll

def ready (e : Fin k → ℕ) (M : ℕ) : State (tracks k) Unit :=
  ((), (fun i => ⟨[],marks (e i)⟩), fun i => ⟨[],marks (M-e i)⟩)

theorem prepare_exec (e : Fin k → ℕ) (M : ℕ)
    (hm : ∀ t, (∃ i, t < e i) ↔ t < M) :
    MultiTape.Pure prepare (layout e 0) (ready e M) (4*M+2) := by
  have le (i : Fin k) : e i ≤ M := le_of_not_gt fun h =>
    lt_irrefl M ((hm M).mp ⟨i,h⟩)
  have a : layout e M = returningState e M 0 := by
    simp [layout, returningState, returning, min_eq_right (le _),
      Nat.sub_eq_zero_of_le (le _), marks]
  have b : returningState e M M = ready e M := by
    simp [returningState, returning, ready, min_eq_right (le _),
      Nat.sub_eq_zero_of_le (le _),
      Nat.sub_eq_zero_of_le (Nat.sub_le M _), marks]
  rw [show 4*M+2 = (2*M+1)+(2*M+1) by omega, ← b]
  exact MultiTape.Pure.seq (a ▸ scan_exec e M hm 0 M (Nat.zero_add _))
    (return_exec e M hm 0 M (Nat.zero_add _))

/-! ## A fixed gate for all active counts -/

/-- A header reader specialized at compile time to one possible active count. -/
def active (k s : ℕ) : Code (area k) 1 (Control (fieldLen s)) :=
  .seq (lift (Lens.fst .one (.vec k)) (CLens.fst _ _) (readField _ (fieldLen s)))
    (.branch (fun q _ => decide (ofBits (List.ofFn q.1) < s))
      (choose (List.finRange k)) .skip)

def header (s : ℕ) (ω : Stream) : Fin (fieldLen s) → Bool := fun i => ω i.val

theorem active_exec (s : ℕ) (a : Head) (xs : Fin k → Head) (ω : Stream)
    (b : Bool) (u t : ℕ)
    (h : Exec (if ofBits (takeBits ω (fieldLen s)) < s then choose (List.finRange k)
        else .skip) (start (header s ω) a xs false) (shiftBits (fieldLen s) ω)
        (start (header s ω) a xs b) u t) :
    Exec (active k s) (start (fun _ => false) a xs false) ω
      (start (header s ω) a xs b) (fieldLen s+u) (fieldLen s+(t+1)) := by
  have r := read_exec (k := fieldLen s) (fieldLen s) (fun _ => false) a ω
  simp only [Fin.is_lt, ↓reduceIte] at r
  refine Exec.seq (lift_exec (Lens.fst .one (.vec k)) (CLens.fst _ Bool)
    (header s ω,false) (a,xs) r) (Exec.branch ?_)
  change Exec (if decide (ofBits (takeBits ω (fieldLen s)) < s) = true
      then choose (List.finRange k) else .skip) (start (header s ω) a xs false)
      (shiftBits (fieldLen s) ω) (start (header s ω) a xs b) u t
  simp only [decide_eq_true_eq]
  exact h

abbrev Count (k : ℕ) := Fin (k+1)
abbrev Register (k : ℕ) := Count k × ((j : Count k) → Control (fieldLen j.val))

def register (j : Count k) : CLens (Control (fieldLen j.val)) (Register k) where
  get q := q.2 j
  set x q := (q.1,Function.update q.2 j x)
  get_set := by intros; simp
  set_set := by intros; simp

def casesCode : List (Count k) → Code (area k) 1 (Register k)
  | [] => .skip
  | j::js => .branch (fun q _ => decide (q.1 = j))
      (lift (Lens.id _) (register j) (active k j.val)) (casesCode js)

def fixedGate (k : ℕ) : Code (area k) 1 (Register k) :=
  .branch (fun q _ => decide (q.1.val = 0)) .skip (casesCode (List.finRange (k+1)))

def emptyReg (j : Count k) : Register k := (j,fun _ => (fun _ => false,false))

def stored (j : Count k) (x : State (area k) (Control (fieldLen j.val))) :
    State (area k) (Register k) :=
  emb (Lens.id (w := 1) _) (register j) (emptyReg j) x.2 x

theorem cases_exec (js : List (Count k)) (j : Count k) (hj : j ∈ js)
    {x y : State (area k) (Control (fieldLen j.val))} {ω : Stream} {u t : ℕ}
    (h : Exec (active k j.val) x ω y u t) :
    ∃ c ≤ js.length, Exec (casesCode js) (stored j x) ω (stored j y) u (t+c) := by
  induction js with
  | nil => simp at hj
  | cons i is ih =>
    by_cases e : j = i
    · subst i
      refine ⟨1,by simp,Exec.branch ?_⟩
      have g := lift_exec (Lens.id _) (register j) (emptyReg j) x.2 h
      simpa [stored, emb, Lens.id, register, emptyReg] using g
    · obtain ⟨c,hc,g⟩ := ih (by simpa [e] using hj)
      refine ⟨c+1,by simp [hc],?_⟩
      rw [← Nat.add_assoc]
      apply Exec.branch
      simpa [stored, emb, register, emptyReg, e] using g

theorem fixed_exec (j : Count k) (hj : j.val ≠ 0)
    {x y : State (area k) (Control (fieldLen j.val))} {ω : Stream} {u t : ℕ}
    (h : Exec (active k j.val) x ω y u t) :
    ∃ c ≤ k+2, Exec (fixedGate k) (stored j x) ω (stored j y) u (t+c) := by
  obtain ⟨c,hc,g⟩ := cases_exec (List.finRange (k+1)) j (by simp) h
  refine ⟨c+1,by simpa using hc,?_⟩
  rw [← Nat.add_assoc]
  apply Exec.branch
  simpa [stored, emb, register, emptyReg, hj] using g

theorem fixed_empty (hs : (area k).data Head) (ω : Stream) :
    Exec (fixedGate k) (emptyReg 0,hs) ω (emptyReg 0,hs) 0 1 :=
  Exec.branch (c := 0) (by simp [emptyReg]; exact Exec.skip)

def filled (ps : List (Pair m)) (i : Fin k) : ℕ :=
  if h : i.val < ps.length then widths ps ⟨i.val,h⟩ else 0

def pads (k : ℕ) (ps : List (Pair m)) (i : Fin k) : Head :=
  ⟨[],marks (payLen (rowsOf ps) - filled ps i)⟩

theorem filled_exec (ps : List (Pair m)) (cap : ps.length ≤ k) :
    let M := payLen (rowsOf ps)
    MultiTape.Pure (prepare (k := k)) (layout (filled ps) 0)
      ((), (fun i => ⟨[],marks (filled ps i)⟩), pads k ps) (4*M+2) := by
  apply prepare_exec (filled ps) (payLen (rowsOf ps))
  intro t
  rw [← family_max]
  constructor
  · rintro ⟨i,hi⟩
    unfold filled at hi
    split at hi
    · exact ⟨_,hi⟩
    · omega
  · rintro ⟨i,hi⟩
    refine ⟨i.castLE cap, ?_⟩
    simpa [filled] using hi

def countOf (ps : List (Pair m)) (cap : ps.length ≤ k) : Count k :=
  ⟨ps.length, Nat.lt_succ_of_le cap⟩

theorem hdr_size (ps : List (Pair m)) : hdrLen (rowsOf ps) = fieldLen ps.length := by
  simp [hdrLen, headerLen, rowsOf]

theorem fixed_hit (ps : List (Pair m)) (cap : ps.length ≤ k) (a : Head)
    (ω : Stream) (p : Pair m) (hp : ps[hdr (rowsOf ps) ω]? = some p) :
    let j := countOf ps cap
    let h := fieldLen ps.length
    let n := padLen (rowsOf ps) p.row
    let u := countRead n (shiftBits h ω)
    ∃ t ≤ h + 5*u + 2*k + 5, Exec (fixedGate k)
      (stored j (start (fun _ => false) a (pads k ps) false)) ω
      (stored j (start (header ps.length ω) a (pads k ps)
        (padOne (rowsOf ps) p.row ω).isSome)) (h+u) t := by
  let r := ofBits (takeBits ω (fieldLen ps.length))
  rw [hdr, hdr_size] at hp
  obtain ⟨hr,eq⟩ := List.getElem?_eq_some_iff.mp hp
  let i : Fin k := ⟨r,lt_of_lt_of_le hr cap⟩
  have hx : pads k ps i = ⟨[],marks (padLen (rowsOf ps) p.row)⟩ := by
    simp [pads, filled, i, r, hr, widths, eq, padLen]
  obtain ⟨t,ht,ex⟩ := choose_hit (List.finRange k) (header ps.length ω) a (pads k ps)
    (shiftBits (fieldLen ps.length) ω) i (by simp) rfl _ hx
  have run := active_exec ps.length a (pads k ps) ω _ _ _ (by rw [ite_eq_left hr]; exact ex)
  obtain ⟨c,hc,hg⟩ := fixed_exec (countOf ps cap) (Nat.ne_of_gt (Nat.zero_lt_of_lt hr)) run
  have e : padOne (rowsOf ps) p.row ω =
      stop (padLen (rowsOf ps) p.row) (shiftBits (fieldLen ps.length) ω) := by
    unfold padOne
    rw [hdr_size]
    rfl
  dsimp only
  rw [e]
  simp only [List.length_finRange] at ht
  exact ⟨_,by omega,hg⟩

theorem fixed_miss (ps : List (Pair m)) (cap : ps.length ≤ k) (hne : ps.length ≠ 0)
    (a : Head) (ω : Stream) (hp : ps[hdr (rowsOf ps) ω]? = none) :
    let j := countOf ps cap
    let h := fieldLen ps.length
    ∃ t ≤ h + k + 3, Exec (fixedGate k)
      (stored j (start (fun _ => false) a (pads k ps) false)) ω
      (stored j (start (header ps.length ω) a (pads k ps) false)) h t := by
  rw [hdr, hdr_size, List.getElem?_eq_none_iff] at hp
  have run := active_exec ps.length a (pads k ps) ω false 0 0
    (by rw [ite_eq_right (not_lt.mpr hp)]; exact .skip)
  obtain ⟨c,hc,hg⟩ := fixed_exec (countOf ps cap) hne run
  exact ⟨_,by omega,hg⟩

/-! ## Exact mark counts from binary widths -/

theorem size_step {D : ℕ} (hd : 0 < D) (z : ℕ) (b : Bool) :
    ((2*z+b.toNat)/D).size =
      if D ≤ 2*z+b.toNat then (z/D).size+1 else (z/D).size := by
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have aux (x n : ℕ) : (x/D).size ≤ n ↔ x < D * 2^n := by
    rw [Nat.size_le, Nat.div_lt_iff_lt_mul hd, Nat.mul_comm]
  split
  · apply Nat.le_antisymm
    · rw [aux, pow_succ, ← Nat.mul_assoc]
      have := (aux z _).mp le_rfl
      omega
    · generalize he : ((2*z+b.toNat)/D).size = n
      have h := (aux (2*z+b.toNat) n).mp he.le
      cases n with
      | zero => simp at h; omega
      | succ n =>
        rw [pow_succ, ← Nat.mul_assoc] at h
        exact Nat.succ_le_succ ((aux z n).mpr (by omega))
  · rw [Nat.div_eq_of_lt (show 2*z+b.toNat < D by omega),
      Nat.div_eq_of_lt (show z < D by omega)]

noncomputable section
open Arithmetic
variable (E : Matrix (Fin k) (Fin m) ℤ) [Headroom E]

def extendDigit (q : Digit E) (b : Bool) :=
  digit E (b.toNat + 2 * Function.invFun (digit E) q)

theorem extend_eq (z : ℕ) (b : Bool) :
    extendDigit E (digit E z) b = digit E (2*z+b.toNat : ℕ) := by
  push_cast
  rw [add_comm]
  exact digit_step E (Function.invFun_eq ⟨_,rfl⟩) _

def enough (D : ℕ) (q : Digit E) : Bool :=
  decide ((D : ℤ) ≤ Function.invFun (digit E) q)

theorem enough_eq {D : ℕ} (hd : D ≤ Partition.uniformDen E) (z : ℕ) :
    enough E D (digit E z) = true ↔ D ≤ z := by
  have h := (digit_eq E (Function.invFun_eq (f := digit E) ⟨(z : ℤ),rfl⟩)).1
  unfold clampInt limit at h
  rw [enough, decide_eq_true_eq]
  omega

def trim (D r : ℕ) (q : Digit E) : Bool :=
  decide (∃ t, t ≤ r ∧ scaled (Function.invFun (digit E) q) D t)

theorem trim_eq {D r : ℕ} (hd : D ≤ Partition.uniformDen E) (hr : r < D) (z : ℕ) :
    trim E D r (digit E z) = true ↔ scaled z D 0 ∨ bits D z r < bits D z 0 := by
  rw [trim, decide_eq_true_eq, loss_iff hr]
  have e (t : ℕ) (ht : t ≤ r) := scaled_same E
    (Function.invFun_eq (f := digit E) ⟨(z : ℤ),rfl⟩) hd
    (show t ≤ Partition.uniformDen E by omega)
  constructor
  · rintro ⟨t,ht,h⟩
    by_cases h0 : t = 0
    · subst t; exact .inl ((e 0 ht).mp h)
    · exact .inr ⟨t,by omega,ht,(e t ht).mp h⟩
  · rintro (h | ⟨t,_,ht,h⟩)
    · exact ⟨0,by omega,(e 0 (by omega)).mpr h⟩
    · exact ⟨t,ht,(e t ht).mpr h⟩

abbrev twoHeads := Bank.pair .one .one

def emitMark (D : ℕ) : Code twoHeads 1 (Digit E) :=
  .step fun q v =>
    let q' := extendDigit E q (v.1.2.1.getD false)
    (q', .next, if enough E D q' then .put true else .stay)

def measure (D : ℕ) : Code twoHeads 1 (Digit E) :=
  .loop (fun _ v => v.1.2.1.isSome) (emitMark E D)

def measuring (D z : ℕ) (p f o : List Bool) : State twoHeads (Digit E) :=
  (digit E z, ⟨p,f⟩, ⟨marks ((z/D).size) ++ o,[]⟩)

theorem emit_mark_exec {D : ℕ} (hd : D ≤ Partition.uniformDen E) (hd0 : 0 < D)
    (z : ℕ) (b : Bool) (p f o : List Bool) :
    MultiTape.Pure (emitMark E D) (measuring E D z p (b::f) o)
      (measuring E D (2*z+b.toNat) (b::p) f o) 1 := by
  intro ω
  have h : Exec (emitMark E D) (measuring E D z p (b::f) o) ω _ 0 1 := Exec.step
  convert h using 1
  simp only [update, measuring, twoHeads, view, see, List.head?_cons,
    Option.getD_some, extend_eq, move, enough_eq E hd, size_step hd0]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only
  by_cases hx : D ≤ 2*z+b.toNat
  · simp only [hx, ↓reduceIte, marks, List.replicate_succ]; rfl
  · simp only [hx, ↓reduceIte]; rfl

theorem measure_exec {D : ℕ} (hd : D ≤ Partition.uniformDen E) (hd0 : 0 < D)
    (z : ℕ) (p f o : List Bool) :
    MultiTape.Pure (measure E D) (measuring E D z p f o)
      (measuring E D (f.foldl (fun a x => 2*a+x.toNat) z) (f.reverse ++ p) [] o)
      (2*f.length+1) := by
  induction f generalizing z p with
  | nil => exact fun _ => .done rfl
  | cons b f ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.length_cons]
    rw [show 2*(f.length+1)+1 = 1+(2*f.length+1)+1 by omega]
    exact MultiTape.Pure.more rfl (emit_mark_exec E hd hd0 z b p f o)
      (ih (2*z+b.toNat) (b::p))

def adjust (D r : ℕ) : Code twoHeads 1 (Digit E) :=
  .step fun q _ => (q, .stay, if trim E D r q then .erase else .stay)

theorem adjust_exec {D r : ℕ} (hd : D ≤ Partition.uniformDen E) (hr : r < D)
    (z : ℕ) (p o : List Bool) :
    MultiTape.Pure (adjust E D r) (measuring E D z p [] o)
      (digit E z, ⟨p,[]⟩, ⟨marks (bits D z r) ++ o,[]⟩) 1 := by
  have e : trim E D r (digit E z) = true ↔ ∃ t, t ≤ r ∧ scaled z D t := by
    rw [trim_eq E hd hr, loss_iff hr]
    constructor
    · rintro (h | ⟨t,_,ht,h⟩)
      · exact ⟨0,by omega,h⟩
      · exact ⟨t,ht,h⟩
    · rintro ⟨t,ht,h⟩
      by_cases ht0 : t = 0
      · subst t; exact .inl h
      · exact .inr ⟨t,by omega,ht,h⟩
  intro ω
  have a : Exec (adjust E D r) (measuring E D z p [] o) ω _ 0 1 := Exec.step
  convert a using 1
  simp only [update, measuring, twoHeads, move, e, corrected hr]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only
  by_cases h : ∃ t, t ≤ r ∧ scaled z D t
  · simp only [h, ↓reduceIte]
    obtain ⟨t,_,n,hn⟩ := h
    have hz : z = D * 2^n + t := by exact_mod_cast hn
    have h1 := Nat.mul_le_mul_left D (Nat.one_le_two_pow (n := n))
    rw [Nat.mul_one] at h1
    have hp : 0 < (z/D).size := by
      by_contra! he
      rw [Nat.size_le, Nat.div_lt_iff_lt_mul (by omega)] at he
      simp at he
      omega
    cases hs : (z/D).size with
    | zero => omega
    | succ n => simp [marks, List.replicate_succ, act]; rfl
  · simp only [h, ↓reduceIte]; rfl

def widthCode (D r : ℕ) : Code twoHeads 1 (Digit E) :=
  .seq (.seq (measure E D) (adjust E D r))
    (lift (Lens.fst .one .one) (CLens.unit _) (rewind 1))

theorem width_exec {D r : ℕ} (hd : D ≤ Partition.uniformDen E) (hr : r < D)
    (f o : List Bool) :
    MultiTape.Pure (widthCode E D r) (digit E 0, ⟨[],f⟩, ⟨o,[]⟩)
      (digit E (bitsVal f), ⟨[],f⟩, ⟨marks (bits D (bitsVal f) r) ++ o,[]⟩)
      (4*f.length+3) := by
  have a := measure_exec E hd (by omega) 0 [] f o
  have init : measuring E D 0 [] f o = (digit E 0, ⟨[],f⟩, ⟨o,[]⟩) := by
    simp [measuring, marks]; rfl
  rw [init, List.append_nil] at a
  have b := adjust_exec E hd hr (bitsVal f) f.reverse o
  have c := lift_pure (Lens.fst .one .one) (CLens.unit (Digit E)) (digit E (bitsVal f))
    (⟨[],[]⟩, ⟨marks (bits D (bitsVal f) r) ++ o,[]⟩) (rewind_exec (w := 1) f.reverse [])
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at c
  rw [show 4*f.length+3 = (2*f.length+1+1)+(2*f.length+1) by omega]
  exact MultiTape.Pure.seq (MultiTape.Pure.seq a b) c

end

noncomputable section

theorem capacity_sum {ι : Type} (is : List ι) (f : ι → List (FairBox m))
    (cost : ι → ℕ) (h : ∀ i, (pairsOf (f i)).length ≤ cost i) :
    (pairsOf (is.flatMap f)).length ≤ (is.map cost).sum := by
  induction is with
  | nil => simp [pairsOf]
  | cons i is ih =>
    simpa [pairsOf] using Nat.add_le_add (h i) ih

variable {l : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)
  (b : Fin k → ℤ) (h : Fin l → ℤ) (n p : ℕ) (q : QF) (t : Fin p → ℤ)

def signedCapacity :=
  ((allSigns m).map fun σ => capacity (signMat A H σ)).sum

theorem signed_bound :
    (pairsOf (signedFairBoxes A H b h)).length ≤ signedCapacity A H := by
  refine capacity_sum _ (branchFairBoxes A H b h) (fun σ => capacity (signMat A H σ)) ?_
  intro σ
  unfold branchFairBoxes
  split
  · exact EarlyControl.Directory.count _ _
  · simp [pairsOf]

def presCapacity :=
  ((acceptList q).map fun θ => signedCapacity (wA n p q) (wH n p q θ.1)).sum

theorem pres_bound :
    (pairsOf (presFairBoxes n p q t)).length ≤ presCapacity n p q := by
  unfold presFairBoxes presCapacity
  exact capacity_sum _ _ _ (fun _ => signed_bound _ _ _ _)

end

noncomputable section
variable (E : Matrix (Fin k) (Fin m) ℤ) [Headroom E]

abbrev fields (d : ℕ) := Bank.pair (.vec d) .one

def column (D r : ℕ) (i : Fin d) : Code (fields d) 1 (Digit E) :=
  lift ((atHead i).prod (Lens.id .one)) (CLens.id _)
    (.seq (widthCode E D r) (.step fun _ _ => (digit E 0,.stay,.stay)))

def fieldState (f : Fin d → List Bool) (o : List Bool) : State (fields d) (Digit E) :=
  (digit E 0, (fun i => ⟨[],f i⟩), ⟨o,[]⟩)

theorem column_exec {D r : ℕ} (hd : D ≤ Partition.uniformDen E) (hr : r < D)
    (i : Fin d) (f : Fin d → List Bool) (o : List Bool) :
    MultiTape.Pure (column E D r i) (fieldState E f o)
      (fieldState E f (marks (bits D (bitsVal (f i)) r) ++ o)) (4*(f i).length+4) := by
  have a := width_exec E hd hr (f i) o
  let out := marks (bits D (bitsVal (f i)) r) ++ o
  have b : MultiTape.Pure (B := twoHeads) (w := 1)
      (.step fun _ _ => (digit E 0,.stay,.stay))
      (digit E (bitsVal (f i)), ⟨[],f i⟩, ⟨out,[]⟩)
      (digit E 0, ⟨[],f i⟩, ⟨out,[]⟩) 1 := fun _ => .step
  have g := lift_pure ((atHead i).prod (Lens.id .one)) (CLens.id _)
    (digit E 0) (fieldState E f o).2 (MultiTape.Pure.seq a b)
  have eq : (fun j => if j = i then (⟨[],f i⟩ : Head) else ⟨[],f j⟩) =
      fun j => (⟨[],f j⟩ : Head) := by
    funext j
    split <;> simp_all
  simpa only [column, fieldState, emb, Lens.prod, atHead, Lens.id, CLens.id, eq, out] using g

def columns (D : ℕ) (r : Fin d → ℕ) : List (Fin d) → Code (fields d) 1 (Digit E)
  | [] => .skip
  | i::is => .seq (columns D r is) (column E D (r i) i)

def fieldTicks (f : Fin d → List Bool) (is : List (Fin d)) :=
  (is.map fun i => 4*(f i).length+4).sum

theorem columns_exec {D : ℕ} (hd : D ≤ Partition.uniformDen E) (r : Fin d → ℕ)
    (hr : ∀ i, r i < D) (f : Fin d → List Bool) (is : List (Fin d)) :
    MultiTape.Pure (columns E D r is) (fieldState E f [])
      (fieldState E f (marks (is.map fun i => bits D (bitsVal (f i)) (r i)).sum))
      (fieldTicks f is) := by
  induction is with
  | nil => exact fun _ => .skip
  | cons i is ih =>
    have a := MultiTape.Pure.seq ih (column_exec E hd (hr i) i f _)
    simpa only [columns, List.map_cons, List.sum_cons, marks, List.replicate_add,
      fieldTicks, Nat.add_comm (4*(f i).length+4) _] using a

theorem pair_exec (p : Pair m) (hd : p.1.F.den ≤ Partition.uniformDen E)
    (f : Fin p.1.d → List Bool) (hf : ∀ i, bitsVal (f i) = p.1.B.width i) :
    MultiTape.Pure (columns E p.1.F.den p.2.val (List.finRange p.1.d))
      (fieldState E f []) (fieldState E f (marks (boxLen p.row.box)))
      (fieldTicks f (List.finRange p.1.d)) := by
  have a := columns_exec E hd p.2.val (key_bound p.1.affine p.2) f (List.finRange p.1.d)
  have e : boxLen p.row.box =
      ∑ j : Fin p.1.d, bits p.1.F.den (bitsVal (f j)) (p.2.val j) := by
    unfold boxLen
    apply Finset.sum_congr rfl
    intro j _
    change fieldLen ((p.1.B.width j - 1 - p.2.val j) / p.1.F.den + 1) =
      bits p.1.F.den (bitsVal (f j)) (p.2.val j)
    rw [hf j, fieldLen, Nat.add_sub_cancel]
    rfl
  rw [e, ← List.sum_ofFn, List.ofFn_eq_map]
  exact a

def pairCode (p : Pair m) : Code (fields p.1.d) 1 (Digit E) :=
  .seq (columns E p.1.F.den p.2.val (List.finRange p.1.d))
    (lift (Lens.snd _ .one) (CLens.unit _) (rewind 1))

theorem pair_ready (p : Pair m) (hd : p.1.F.den ≤ Partition.uniformDen E)
    (f : Fin p.1.d → List Bool) (hf : ∀ i, bitsVal (f i) = p.1.B.width i) :
    MultiTape.Pure (pairCode E p) (fieldState E f [])
      (digit E 0, (fun i => ⟨[],f i⟩), ⟨[],marks (boxLen p.row.box)⟩)
      (fieldTicks f (List.finRange p.1.d) + (2*boxLen p.row.box+1)) := by
  have a := lift_pure (Lens.snd (.vec p.1.d) .one) (CLens.unit (Digit E))
    (digit E 0) (fieldState E f []).2 (rewind_exec (w := 1) (marks (boxLen p.row.box)) [])
  simp [marks] at a
  exact MultiTape.Pure.seq (pair_exec E p hd f hf) a

end

/-! ## Reset and select on an arbitrary stream -/

/-- The selected index is available to finite control only after all padding passes. -/
def selected (q : Register k) : Option ℕ :=
  let x := q.2 q.1
  let i := ofBits (List.ofFn x.1)
  if i < q.1.val ∧ x.2 = false then some i else none

def restartGate (k : ℕ) : Code (area k) 1 (Register k) :=
  .seq (.step fun q _ => (emptyReg q.1, .stay, fun _ => .stay)) (fixedGate k)

theorem restart_exec {q r : Register k} {s : Head} {xs : Fin k → Head}
    {ω : Stream} {u t : ℕ}
    (h : Exec (fixedGate k) (emptyReg q.1,s,xs) ω (r,s,xs) u t) :
    Exec (restartGate k) (q,s,xs) ω (r,s,xs) u (1+t) := by
  have a : Exec (B := area k) (w := 1)
      (.step fun (q : Register k) _ => (emptyReg q.1,.stay,fun _ => .stay))
      (q,s,xs) ω (emptyReg q.1,s,xs) 0 1 := by
    convert Exec.step using 1
    simp only [update, area, move, AlignmentBounds.act_stay]
  rw [← Nat.zero_add u]
  exact Exec.seq a (by rw [show shiftBits 0 ω = ω by funext i; simp [shiftBits]]; exact h)

theorem stored_start (j : Count k) (a : Head) (xs : Fin k → Head) :
    stored j (start (fun _ => false) a xs false) = (emptyReg j,a,xs) := by
  have e : Function.update (emptyReg j).2 j (fun _ => false,false) = (emptyReg j).2 :=
    Function.update_eq_self _ _
  exact congrArg (fun v => ((j,v),a,xs) : _ → State (area k) (Register k)) e

def after (j : Count k) (ω : Stream) (b : Bool) : Register k :=
  (j,Function.update (emptyReg j).2 j (header j.val ω,b))

theorem selected_after (j : Count k) (ω : Stream) (b : Bool) :
    selected (after j ω b) =
      if ofBits (takeBits ω (fieldLen j.val)) < j.val ∧ b = false then
        some (ofBits (takeBits ω (fieldLen j.val))) else none := by
  simp [selected, after, takeBits]; rfl

theorem gate_correct (ps : List (Pair m)) (cap : ps.length ≤ k)
    (q : Register k) (hq : q.1 = countOf ps cap) (a : Head) (ω : Stream) :
    ∃ (r : Register k) (t : ℕ), r.1 = q.1 ∧ t ≤ 6*(dispatch ps ω).2 + 2*k + 6 ∧
      Exec (restartGate k) (q,a,pads k ps) ω (r,a,pads k ps) (dispatch ps ω).2 t ∧
      (selected r).bind (fun i => ps[i]?) = (dispatch ps ω).1 := by
  let j := countOf ps cap
  by_cases empty : ps.length = 0
  · have hj : q.1 = 0 := by rw [hq]; exact Fin.ext empty
    have ep := List.length_eq_zero_iff.mp empty
    subst ps
    have d0 : dispatch ([] : List (Pair m)) ω = (none,0) := by
      simp [dispatch, hdr_size, fieldLen]
    rw [d0]
    refine ⟨emptyReg 0,2, hj.symm,by simp, restart_exec (t := 1) ?_,?_⟩
    · rw [hj]; exact fixed_empty _ _
    · simp [selected,emptyReg]
  cases hp : ps[hdr (rowsOf ps) ω]? with
  | none =>
    obtain ⟨t,ht,h⟩ := fixed_miss ps cap empty a ω hp
    rw [stored_start] at h
    have eq : hdr (rowsOf ps) ω = ofBits (takeBits ω (fieldLen j.val)) := by
      rw [hdr,hdr_size]; rfl
    have hlt := List.getElem?_eq_none_iff.mp hp
    simp only [dispatch,hp,hdr_size]
    refine ⟨after j ω false,1+t,hq.symm,by omega,restart_exec ?_,?_⟩
    · rw [hq]; exact h
    · rw [selected_after, ← eq]
      simp [j,countOf, not_lt.mpr hlt]
  | some p =>
    obtain ⟨t,ht,h⟩ := fixed_hit ps cap a ω p hp
    rw [stored_start] at h
    have eq : hdr (rowsOf ps) ω = ofBits (takeBits ω (fieldLen j.val)) := by
      rw [hdr,hdr_size]; rfl
    have ep : stop (padLen (rowsOf ps) p.row) (shiftBits (fieldLen ps.length) ω) =
        padOne (rowsOf ps) p.row ω := by
      unfold padOne
      rw [hdr_size]
      rfl
    obtain ⟨hlt,heq⟩ := List.getElem?_eq_some_iff.mp hp
    simp only [dispatch,hp,hdr_size,ep]
    refine ⟨after j ω (padOne (rowsOf ps) p.row ω).isSome,1+t,hq.symm,?_,restart_exec ?_,?_⟩
    · simp only [countRead, ep] at ht
      cases hpad : padOne (rowsOf ps) p.row ω <;> simp [hpad] at ht ⊢ <;> omega
    · rw [hq]
      simp only [countRead, ep] at h
      cases hpad : padOne (rowsOf ps) p.row ω <;>
        simp [hpad, Nat.add_assoc] at h ⊢ <;> exact h
    · rw [selected_after, ← eq]
      cases hpad : padOne (rowsOf ps) p.row ω <;> simp [j,countOf,hlt,heq]

/-! ## Output on acceptance and restoration -/

open Arithmetic TrialCost

def flag : Prg := .step fun q _ => ({q with bit := true}, bconst .stay Bk)

theorem flag_exec (s : St) :
    MultiTape.Pure flag s ({s.1 with bit := true},s.2) 1 := by
  intro ω
  have h : Exec flag s ω _ 0 1 := Exec.step
  convert h using 1
  simp only [update, move_stay]

/-- Preserve acceptance explicitly across the restoration of the selected tape. -/
def guarded (X : FairBox m) (κ : Normalize.Key X.affine) (sps : List (Spec X.w)) : Prg :=
  .seq (liftC (compile (FairBox.rewind X κ).prog))
    (.branch (fun q _ => q.bit)
      (.seq (.seq (emitAll sps) (liftC (compile (FairBox.restore X).prog))) flag) .skip)

def prepared (X : FairBox m) (E o : List Bool) (r : Ctl) : St :=
  mk r ⟨rest X.cs E, []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨o, []⟩

theorem guarded_no (X : FairBox m) (hX : FairBox.Clean X) (κ : Normalize.Key X.affine)
    (v : Stream) (h : (X.prog κ).bit X.cs v = false) (sps : List (Spec X.w)) (E o : List Bool)
    (r : Ctl) :
    Exec (guarded X κ sps) (prepared X E o r) v (prepared X E o {r with bit := false})
      ((X.prog κ).used X.cs v) ((FairBox.rewind X κ).time X.cs v + 1) := by
  have a := liftC_exec (simulate (FairBox.rewind_runs_reject X κ v hX h E r.bit))
    r ⟨[],[]⟩ ⟨[],[]⟩ ⟨o,[]⟩
  exact Exec.seq (m := 0) a (Exec.branch (c := 0) .skip)

theorem guarded_yes (X : FairBox m) (hX : FairBox.Clean X) (κ : Normalize.Key X.affine)
    (v : Stream) (hacc : (X.prog κ).bit X.cs v = true) (sps : List (Spec X.w)) (E o : List Bool)
    (r : Ctl) :
    ∃ r' : Ctl, Exec (guarded X κ sps) (prepared X E o r) v
      (prepared X E ((outBits sps ((X.prog κ).out X.cs v)).reverse ++ o)
        {r' with bit := true})
      ((X.prog κ).used X.cs v)
      ((FairBox.rewind X κ).time X.cs v + (allTicks sps ((X.prog κ).out X.cs v) +
        (FairBox.restore X).time ((X.prog κ).out X.cs v) + 1 + 1)) := by
  have r₁ := FairBox.rewind_runs_accept X κ v hacc E r.bit
  have e₁ := liftC_exec (simulate r₁) r ⟨[], []⟩ ⟨[], []⟩ ⟨o, []⟩
  obtain ⟨q', hq', e₂⟩ := emitAll_exec (FairBox.marked_prog_out X κ v) E ⟨[], []⟩ sps
    {r with bit := true} o
  have r₃ := (RStage.ofStage (FairBox.restore X)).runs (FairBox.marked_prog_out X κ v) E true
    (shiftBits 0 (shiftBits ((X.prog κ).used X.cs v) v))
  simp only [RStage.ofStage] at r₃
  rw [FairBox.restore_prog X hX κ v] at r₃
  have e₃ : Exec (liftC (compile (FairBox.restore X).prog))
      (mk {q' with bit := true} ⟨rest ((X.prog κ).out X.cs v) E, []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩
        ⟨(outBits sps ((X.prog κ).out X.cs v)).reverse ++ o, []⟩)
      (shiftBits 0 (shiftBits ((X.prog κ).used X.cs v) v))
      (mk {q' with bit := false} ⟨rest X.cs E, []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩
        ⟨(outBits sps ((X.prog κ).out X.cs v)).reverse ++ o, []⟩)
      0 ((FairBox.restore X).time ((X.prog κ).out X.cs v)) :=
    liftC_exec (simulate r₃) q' ⟨[], []⟩ ⟨[], []⟩
      ⟨(outBits sps ((X.prog κ).out X.cs v)).reverse ++ o, []⟩
  have hq : ({q' with bit := true} : Ctl) = q' := by cases q'; simp_all
  rw [hq] at e₃
  exact ⟨q', Exec.seq (m := 0) e₁
    (Exec.branch (Exec.seq (Exec.seq (e₂ _) e₃) (flag_exec _ _)))⟩

/-! ## Private stacks with shared output -/

abbrev vault (k : ℕ) :=
  Bank.pair (.pair (.vec k) .one) (.pair .one (.pair .one .one))

abbrev machine (k : ℕ) := Bank.pair (area k) (vault k)
abbrev MachineCode (k : ℕ) := Code (machine k) 1 (Register k × Ctl)

def focus (i : Fin k) : Lens Bk (machine k) 1 :=
  (((atHead i).prod (Lens.id .one)).prod (Lens.id _)).comp (Lens.snd _ _)

def saved (q : Register k) (a : Head) (xs ls : Fin k → Head) (o : List Bool) (r : Ctl) :
    State (machine k) (Register k × Ctl) :=
  ((q,r), (a,xs), (ls,⟨[],[]⟩), ⟨[],[]⟩, ⟨[],[]⟩, ⟨o,[]⟩)

def route (f : Fin k → Prg) : List (Fin k) → MachineCode k
  | [] => .skip
  | i::is => .branch (fun q _ => decide (selected q.1 = some i.val))
      (lift (focus i) (CLens.snd _ _) (f i)) (route f is)

theorem route_none (f : Fin k → Prg) (is : List (Fin k))
    (s : State (machine k) (Register k × Ctl)) (h : selected s.1.1 = none) :
    MultiTape.Pure (route f is) s s is.length := by
  intro ω
  induction is with
  | nil => exact .skip
  | cons i is ih =>
    apply Exec.branch
    simpa [h] using ih

theorem route_some (f : Fin k → Prg) (is : List (Fin k)) (i : Fin k) (hi : i ∈ is)
    (s t : State (machine k) (Register k × Ctl)) (h : selected s.1.1 = some i.val)
    (ω : Stream) (u c : ℕ)
    (run : Exec (lift (focus i) (CLens.snd _ _) (f i)) s ω t u c) :
    ∃ b ≤ is.length, Exec (route f is) s ω t u (c+b) := by
  induction is with
  | nil => simp at hi
  | cons j js ih =>
    by_cases e : i = j
    · subst j
      refine ⟨1,by simp,Exec.branch ?_⟩
      simpa [h] using run
    · obtain ⟨b,hb,r⟩ := ih (by simpa [e] using hi)
      refine ⟨b+1,by simp [hb],?_⟩
      rw [← Nat.add_assoc]
      apply Exec.branch
      have ne : i.val ≠ j.val := fun a => e (Fin.ext a)
      simpa [h,ne] using r

theorem focus_exec (i : Fin k) (q : Register k) (a : Head) (xs ls : Fin k → Head)
    {X : FairBox m} {E o o' : List Bool} {r r' : Ctl} {ω : Stream} {u t : ℕ}
    (hl : ls i = ⟨rest X.cs E,[]⟩) {c : Prg}
    (h : Exec c (prepared X E o r) ω (prepared X E o' r') u t) :
    Exec (lift (focus i) (CLens.snd _ _) c) (saved q a xs ls o r) ω
      (saved q a xs ls o' r') u t := by
  have g := lift_exec (focus i) (CLens.snd _ _) (q,r) (saved q a xs ls o r).2 h
  have e : (fun j => if j = i then ls i else ls j) = ls := by
    funext j; split <;> simp_all
  simpa [saved, emb, focus, Lens.comp, Lens.snd, Lens.prod, Lens.id, atHead,
    CLens.snd, prepared, mk, ← hl, e] using g

def attempt (f : Fin k → Prg) : MachineCode k :=
  .seq (lift (Lens.fst _ _) (CLens.fst _ _) (restartGate k)) (route f (List.finRange k))

theorem attempt_exec (f : Fin k → Prg) (q q' : Register k) (a : Head)
    (xs ls : Fin k → Head) (o o' : List Bool) (r r' : Ctl) (ω : Stream)
    {u t v c : ℕ}
    (h : Exec (restartGate k) (q,a,xs) ω (q',a,xs) u t)
    (g : Exec (route f (List.finRange k)) (saved q' a xs ls o r) (shiftBits u ω)
      (saved q' a xs ls o' r') v c) :
    Exec (attempt f) (saved q a xs ls o r) ω (saved q' a xs ls o' r') (u+v) (t+c) :=
  Exec.seq (lift_exec (Lens.fst _ _) (CLens.fst _ _) (q,r) (saved q a xs ls o r).2 h) g

/-! ## One merged attempt -/

open ResetMany

abbrev Selector (m : ℕ) := (X : FairBox m) → List (Spec X.w)

def frames (sel : Selector m) (p : Pair m) (v : Stream) : List Bool :=
  if (p.1.prog p.2).bit p.1.cs v then
    outBits (sel p.1) ((p.1.prog p.2).out p.1.cs v)
  else []

def work (sel : Selector m) (p : Pair m) (v : Stream) : ℕ :=
  (FairBox.rewind p.1 p.2).time p.1.cs v +
    if (p.1.prog p.2).bit p.1.cs v then
      allTicks (sel p.1) ((p.1.prog p.2).out p.1.cs v) +
        (FairBox.restore p.1).time ((p.1.prog p.2).out p.1.cs v)
    else 0

def written (ps : List (Pair m)) (sel : Selector m) (ω : Stream) :=
  let d := dispatch ps ω
  (d.1.map fun p => frames sel p (shiftBits d.2 ω)).getD []

theorem cost_split (ps : List (Pair m)) (sel : Selector m) (ω : Stream) :
    let d := dispatch ps ω
    (outT ps sel).cost ω = d.2 + 1 + (d.1.map fun p => work sel p (shiftBits d.2 ω)).getD 0 := by
  have e : (outT ps sel).cost ω = (acceptT ps).cost ω +
      if (resetT ps).result ω = none then 0 else emitCost ps sel ω := rfl
  rw [e, acceptT_cost]
  cases h : ps[hdr (rowsOf ps) ω]? with
  | none => simp [dispatch,resetT,h]
  | some p =>
    have ep : stop (padLen (rowsOf ps) p.row) (shiftBits (hdrLen (rowsOf ps)) ω) =
        padOne (rowsOf ps) p.row ω := rfl
    cases ht : padOne (rowsOf ps) p.row ω with
    | some i =>
      simp [dispatch,resetT,h,ep,ht]
      exact (show ∀ x y : ℕ, x+1+(y+1) = x+y+1+1 by intros; omega) (hdrLen (rowsOf ps)) i
    | none =>
      cases hb : (p.1.prog p.2).bit p.1.cs (bstream ps p ω) with
      | false =>
        unfold bstream at hb
        simp [dispatch,resetT,h,ep,ht,work,FairBox.rewind_bit,bstream,hb]
        exact (show ∀ x y z : ℕ, x+1+(y+z) = x+y+1+z by intros; omega)
          (hdrLen (rowsOf ps)) (padLen (rowsOf ps) p.row)
          ((FairBox.rewind p.1 p.2).time p.1.cs (bstream ps p ω))
      | true =>
        rw [emitCost_of_accept ps sel h hb, postCost_of_accept ps h hb]
        unfold bstream at hb
        simp [dispatch,resetT,h,ep,ht,work,FairBox.rewind_bit,bstream,hb]
        exact (show ∀ x y z a b : ℕ, x+1+(y+z)+a+b = x+y+1+(z+(b+a)) by intros; omega)
          (hdrLen (rowsOf ps)) (padLen (rowsOf ps) p.row)
          ((FairBox.rewind p.1 p.2).time p.1.cs (bstream ps p ω))
          ((FairBox.restore p.1).time ((p.1.prog p.2).out p.1.cs (bstream ps p ω)))
          (allTicks (sel p.1) ((p.1.prog p.2).out p.1.cs (bstream ps p ω)))

theorem guarded_exec (sel : Selector m) (p : Pair m) (hc : FairBox.Clean p.1)
    (v : Stream) (E o : List Bool) (r : Ctl) :
    ∃ (r' : Ctl) (t : ℕ), r'.bit = (p.1.prog p.2).bit p.1.cs v ∧ t ≤ work sel p v + 2 ∧
      Exec (guarded p.1 p.2 (sel p.1)) (prepared p.1 E o r) v
        (prepared p.1 E ((frames sel p v).reverse ++ o) r')
        ((p.1.prog p.2).used p.1.cs v) t := by
  cases h : (p.1.prog p.2).bit p.1.cs v with
  | false =>
    simp only [frames, work, h, Bool.false_eq_true, ↓reduceIte, List.reverse_nil, List.nil_append]
    exact ⟨{r with bit := false},_,rfl,by omega,guarded_no _ hc _ v h _ _ _ _⟩
  | true =>
    obtain ⟨r',g⟩ := guarded_yes _ hc _ v h (sel p.1) E o r
    simp only [frames, work, h, ↓reduceIte]
    exact ⟨{r' with bit := true},_,rfl,by omega,g⟩

def Loaded (ps : List (Pair m)) (sel : Selector m) (f : Fin k → Prg) (ls : Fin k → Head) :=
  ∀ (i : Fin k) (p : Pair m), ps[i.val]? = some p →
    f i = guarded p.1 p.2 (sel p.1) ∧ FairBox.Clean p.1 ∧
      ∃ E, ls i = ⟨rest p.1.cs E,[]⟩

theorem selected_lt {q : Register k} {i : ℕ} (h : selected q = some i) : i < q.1.val := by
  unfold selected at h
  dsimp only at h
  split at h
  · cases h; exact ‹_ ∧ _›.1
  · contradiction

theorem trial_exec (ps : List (Pair m)) (cap : ps.length ≤ k)
    (sel : Selector m) (f : Fin k → Prg) (ls : Fin k → Head) (hl : Loaded ps sel f ls)
    (q : Register k) (hq : q.1 = countOf ps cap) (a : Head) (o : List Bool)
    (r : Ctl) (hr : r.bit = false) (ω : Stream) :
    ∃ (q' : Register k) (r' : Ctl) (t : ℕ),
      q'.1 = q.1 ∧ r'.bit = ((outT ps sel).result ω).isSome ∧
      t ≤ 6 * (outT ps sel).cost ω + 3*k + 8 ∧
      Exec (attempt f) (saved q a (pads k ps) ls o r) ω
        (saved q' a (pads k ps) ls ((written ps sel ω).reverse ++ o) r')
        ((outT ps sel).used ω) t := by
  obtain ⟨q',t,hq',ht,hg,hs⟩ := gate_correct ps cap q hq a ω
  have spec := dispatch_spec ps sel ω
  have cost := cost_split ps sel ω
  dsimp only at spec cost
  cases he : selected q' with
  | none =>
    have hd : (dispatch ps ω).1 = none := by rw [← hs, he]; rfl
    simp only [hd, Option.map_none, Option.getD_none] at spec cost
    have g := route_none f (List.finRange k) (saved q' a (pads k ps) ls o r)
      he (shiftBits (dispatch ps ω).2 ω)
    rw [List.length_finRange] at g
    refine ⟨q',r,t+k,hq',by simp [spec.1,hr],by omega,?_⟩
    simp only [written,hd,Option.map_none, Option.getD_none,List.reverse_nil,
      List.nil_append,spec.2]
    exact attempt_exec f _ _ _ _ _ _ _ _ _ _ hg g
  | some i =>
    have hi := selected_lt he
    rw [hq',hq] at hi
    change i < ps.length at hi
    let j : Fin k := ⟨i,lt_of_lt_of_le hi cap⟩
    let p := ps[i]
    have hp : ps[j.val]? = some p := List.getElem?_eq_getElem hi
    have hd : (dispatch ps ω).1 = some p := by rw [← hs,he]; exact hp
    obtain ⟨hf,hc,E,hE⟩ := hl j p hp
    let v := shiftBits (dispatch ps ω).2 ω
    obtain ⟨r',c,hb,hc',g⟩ := guarded_exec sel p hc v E o r
    rw [← hf] at g
    have ge := focus_exec j q' a (pads k ps) ls hE g
    obtain ⟨b,hb',run⟩ := route_some f (List.finRange k) j (List.mem_finRange j)
      (saved q' a (pads k ps) ls o r) _ he v _ c ge
    rw [List.length_finRange] at hb'
    simp only [hd,Option.map_some,Option.getD_some,FairBox.rewind_used,
      FairBox.rewind_bit] at spec cost
    refine ⟨q',r',t+(c+b),hq',?_,?_,?_⟩
    · rw [spec.2.2]
      unfold v at hb
      rw [hb]
      split <;> rename_i hh <;> simp [hh]
    · unfold v at hc'
      omega
    · simp only [written,hd,Option.map_some,Option.getD_some,spec.2.1]
      exact attempt_exec f _ _ _ _ _ _ _ _ _ _ hg run

open InputEncoding

theorem written_eq (ps : List (Pair m)) (sel : Selector m)
    (encode : (Fin m → ℕ) → List Bool)
    (he : ∀ (X : FairBox m) (cs : List (Cell X.w)),
      outBits (sel X) cs = encode (fun j => (num (X.Λ.idx (.out j)) cs).toNat))
    (ω : Stream) :
    written ps sel ω = (((outT ps sel).result ω).map encode).getD [] := by
  cases h : ps[hdr (rowsOf ps) ω]? with
  | none => simp [written,dispatch,outT_result,resetT,h]
  | some p =>
    have ep : stop (padLen (rowsOf ps) p.row) (shiftBits (hdrLen (rowsOf ps)) ω) =
        padOne (rowsOf ps) p.row ω := rfl
    cases ht : padOne (rowsOf ps) p.row ω with
    | some i => simp [written,dispatch,outT_result,resetT,h,ep,ht]
    | none =>
      cases hb : (p.1.prog p.2).bit p.1.cs (bstream ps p ω) with
      | false =>
        unfold bstream at hb
        simp [written,dispatch,frames,outT_result,resetT,h,ep,ht,bstream,FairBox.rewind_bit,hb]
      | true =>
        have eo := FairBox.rewind_out_of_accept p.1 p.2 _ hb
        unfold bstream at hb eo
        simp [written,dispatch,frames,outT_result,resetT,h,ep,ht,bstream,FairBox.rewind_bit,
          hb,eo,he]

theorem written_signed {l : ℕ} (ps : List (Pair (m+m+m+l))) (ω : Stream) :
    written ps signedSel ω =
      (((outT ps signedSel).result ω).map (fun y => ordTuple (conv y))).getD [] :=
  written_eq ps signedSel _ outBits_signedSel ω

theorem written_pres (n p : ℕ) (q : QF) (ps : List (Pair (nz n p q))) (ω : Stream) :
    written ps (presSel n p q) ω =
      (((outT ps (presSel n p q)).result ω).map
        (fun y => ordTuple (presOut n p q y))).getD [] :=
  written_eq ps (presSel n p q) _ (outBits_presSel n p) ω

/-! ## Fixed code tables for signed and Presburger families -/

noncomputable section
open Prepare

def wrap (X : FairBox m) (sel : Selector m) (c : Cost.Prog) : Prg :=
  .seq (liftC (compile c))
    (.branch (fun q _ => q.bit)
      (.seq (.seq (emitAll (sel X)) (liftC (compile (FairBox.restore X).prog))) flag) .skip)

def standardTable (A : Matrix (Fin k) (Fin m) ℤ) (sel : Selector m) : List Prg :=
  (List.finRange (Partition.maxBoxCount A)).flatMap fun i =>
    (shapeList m).attach.flatMap fun a =>
      if hl : ∀ j, j ∈ a.val.2 then
        (catalog A).map (wrap (fairBoxOfSlot A 0 i a.val.1 a.val.2 hl a.property) sel)
      else []

/-- An output selection depends on the track layout, never on the right-hand side. -/
def Stable (sel : Selector m) :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) b i S l hl hm,
    sel (fairBoxOfSlot A b i S l hl hm) = sel (fairBoxOfSlot A 0 i S l hl hm)

theorem standard_mem (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)
    (sel : Selector m) (hs : Stable sel) (p : Pair m) (hp : p.1 ∈ stdFairBoxes A b) :
    guarded p.1 p.2 (sel p.1) ∈ standardTable A sel := by
  obtain ⟨i,S,l,hl,hm,e⟩ := mem_stdFairBoxes A hp
  have h : p ∈ pairsOf (stdFairBoxes A b) := by
    refine List.mem_flatMap.mpr ⟨p.1,hp,List.mem_map.mpr ⟨p.2,?_,rfl⟩⟩
    simp
  refine List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨⟨(S,l),hm⟩,List.mem_attach _ _,?_⟩⟩
  simp only [dite_eq_left hl]
  refine List.mem_map.mpr ⟨code p,in_catalog A b h,?_⟩
  change _ = wrap p.1 sel (code p)
  generalize code p = c
  rw [e]
  unfold wrap
  rw [hs A b i S l hl hm]
  rfl

variable {l : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)
  (b : Fin k → ℤ) (h : Fin l → ℤ) (n p : ℕ) (q : QF) (t : Fin p → ℤ)

def signsTable (sel : Selector (m+m+m+l)) :=
  (allSigns m).flatMap fun σ => standardTable (signMat A H σ) sel

theorem signs_mem (sel : Selector (m+m+m+l)) (hs : Stable sel)
    (x : Pair (m+m+m+l)) (hx : x.1 ∈ signedFairBoxes A H b h) :
    guarded x.1 x.2 (sel x.1) ∈ signsTable A H sel := by
  obtain ⟨σ,hσ,hx⟩ := List.mem_flatMap.mp hx
  refine List.mem_flatMap.mpr ⟨σ,hσ,standard_mem _ (signRhs b h σ) _ hs x ?_⟩
  unfold branchFairBoxes at hx
  split at hx
  · exact hx
  · contradiction

def piecesTable :=
  (acceptList q).flatMap fun θ => signsTable (wA n p q) (wH n p q θ.1) (presSel n p q)

theorem pieces_mem (x : Pair (nz n p q)) (hx : x.1 ∈ presFairBoxes n p q t) :
    guarded x.1 x.2 (presSel n p q x.1) ∈ piecesTable n p q := by
  obtain ⟨θ,hθ,hx⟩ := List.mem_flatMap.mp hx
  exact List.mem_flatMap.mpr ⟨θ,hθ,signs_mem _ _ (wb q t) (wh q θ) _
    (by unfold Stable; intros; rfl) x hx⟩

end

abbrev TableKey (k : ℕ) (cs : List Prg) := Fin k → Fin (cs.length+1)

def program (cs : List Prg) (tag : TableKey k cs) (i : Fin k) : Prg :=
  cs[(tag i).val]?.getD .skip

def storedTape (ps : List (Pair m)) (i : Fin k) : Head :=
  match ps[i.val]? with
  | some p => ⟨rest p.1.cs [],[]⟩
  | none => ⟨[],[]⟩

/-- Physical width tracks, denominator, key and branch code in packed order. -/
structure Entry where
  dim : ℕ
  width : Fin dim → ℕ
  den : ℕ
  residue : Fin dim → ℕ
  body : Prg

def entry (sel : Selector m) (p : Pair m) : Entry :=
  ⟨p.1.d,fun i => (p.1.Λ.idx (.wid i)).val,p.1.F.den,p.2.val,
    guarded p.1 p.2 (sel p.1)⟩

noncomputable section

def locate (cs : List Prg) (c : Prg) : Fin (cs.length+1) :=
  if h : c ∈ cs then ⟨cs.idxOf c,Nat.lt_succ_of_lt (List.idxOf_lt_length_iff.mpr h)⟩ else 0

def tableTag (cs : List Prg) (es : List Entry) : TableKey k cs :=
  fun i => match es[i.val]? with
    | none => 0
    | some a => locate cs a.body

theorem tag_loaded (ps : List (Pair m)) (sel : Selector m) (k : ℕ) (cs : List Prg)
    (h : ∀ p ∈ ps, guarded p.1 p.2 (sel p.1) ∈ cs)
    (hc : ∀ p ∈ ps, FairBox.Clean p.1) :
    Loaded ps sel (program cs (tableTag (k := k) cs (ps.map (entry sel)))) (storedTape ps) := by
  intro i p hp
  have mem := List.mem_of_getElem? hp
  refine ⟨?_,hc p mem,[],by simp [storedTape,hp]⟩
  have he := h p mem
  simp [program,tableTag,hp,entry,locate,he,List.getElem?_idxOf he]

end

abbrev Universal (k : ℕ) (cs : List Prg) :=
  Code (machine k) 1 (TableKey k cs × Register k × Ctl)

def switchTable (cs : List Prg) : List (TableKey k cs) → Universal k cs
  | [] => .skip
  | tag::ts => .branch (fun q _ => decide (q.1 = tag))
      (lift (Lens.id _) (CLens.snd _ _) (attempt (program cs tag))) (switchTable cs ts)

noncomputable def sampler (k : ℕ) (cs : List Prg) : Universal k cs :=
  switchTable cs Finset.univ.toList

def tagged {cs : List Prg} (tag : TableKey k cs)
    (s : State (machine k) (Register k × Ctl)) :
    State (machine k) (TableKey k cs × Register k × Ctl) := ((tag,s.1),s.2)

theorem switch_exec {cs : List Prg} (tag : TableKey k cs) (ts : List (TableKey k cs))
    (ht : tag ∈ ts) {s t : State (machine k) (Register k × Ctl)} {ω : Stream} {u c : ℕ}
    (h : Exec (attempt (program cs tag)) s ω t u c) :
    ∃ b ≤ ts.length, Exec (switchTable cs ts) (tagged tag s) ω (tagged tag t) u (c+b) := by
  induction ts with
  | nil => simp at ht
  | cons j js ih =>
    by_cases e : tag = j
    · subst j
      refine ⟨1,by simp,Exec.branch ?_⟩
      simp only [tagged, decide_true, ↓reduceIte]
      exact lift_exec (Lens.id _) (CLens.snd _ _) (tag,s.1) s.2 h
    · obtain ⟨b,hb,g⟩ := ih (by simpa [e] using ht)
      refine ⟨b+1,by simp [hb],?_⟩
      rw [← Nat.add_assoc]
      apply Exec.branch
      simpa [tagged,e] using g

noncomputable section

def overhead (k : ℕ) (cs : List Prg) :=
  3*k + 8 + (Finset.univ : Finset (TableKey k cs)).toList.length

def Implements (k : ℕ) (cs : List Prg) (ps : List (Pair m)) (sel : Selector m)
    (encode : (Fin m → ℕ) → List Bool) : Prop :=
  ∃ (cap : ps.length ≤ k) (tag : TableKey k cs),
    tag = tableTag cs (ps.map (entry sel)) ∧
    ∀ (q : Register k), q.1 = countOf ps cap → ∀ (a : Head) (o : List Bool) (r : Ctl),
      r.bit = false → ∀ ω : Stream, ∃ (q' : Register k) (r' : Ctl) (t : ℕ),
        q'.1 = q.1 ∧ r'.bit = ((outT ps sel).result ω).isSome ∧
        t ≤ 6 * (outT ps sel).cost ω + overhead k cs ∧
        Exec (sampler k cs) (tagged tag (saved q a (pads k ps) (storedTape ps) o r)) ω
          (tagged tag (saved q' a (pads k ps) (storedTape ps)
            (((((outT ps sel).result ω).map encode).getD []).reverse ++ o) r'))
          ((outT ps sel).used ω) t

theorem implements_of_table (k : ℕ) (cs : List Prg) (ps : List (Pair m)) (sel : Selector m)
    (encode : (Fin m → ℕ) → List Bool) (cap : ps.length ≤ k)
    (h : ∀ p ∈ ps, guarded p.1 p.2 (sel p.1) ∈ cs)
    (hc : ∀ p ∈ ps, FairBox.Clean p.1)
    (he : ∀ ω, written ps sel ω = (((outT ps sel).result ω).map encode).getD []) :
    Implements k cs ps sel encode := by
  let tag := tableTag (k := k) cs (ps.map (entry sel))
  have hl := tag_loaded ps sel k cs h hc
  refine ⟨cap,tag,rfl,?_⟩
  intro q hq a o r hr ω
  obtain ⟨q',r',t,hq',hr',ht,g⟩ := trial_exec ps cap sel _ _ hl q hq a o r hr ω
  rw [he] at g
  obtain ⟨b,hb,ex⟩ := switch_exec tag Finset.univ.toList (by simp) g
  exact ⟨q',r',t+b,hq',hr',by unfold overhead; omega,ex⟩

variable {l : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)
  (b : Fin k → ℤ) (h : Fin l → ℤ) (n p : ℕ) (q : QF) (t : Fin p → ℤ)

theorem signed_implements :
    Implements (signedCapacity A H) (signsTable A H signedSel)
      (pairsOf (signedFairBoxes A H b h)) signedSel (fun y => ordTuple (conv y)) :=
  implements_of_table _ _ _ _ _ (signed_bound A H b h)
    (fun x hx => signs_mem A H b h _ (by unfold Stable; intros; rfl) x (mem_pairsOf hx))
    (fun _ hx => ResetSigned.signedFairBoxes_clean (mem_pairsOf hx)) (written_signed _)

theorem pres_implements :
    Implements (presCapacity n p q) (piecesTable n p q) (pairsOf (presFairBoxes n p q t))
      (presSel n p q) (fun y => ordTuple (presOut n p q y)) :=
  implements_of_table _ _ _ _ _ (pres_bound n p q t)
    (fun x hx => pieces_mem n p q t x (mem_pairsOf hx))
    (fun _ hx => ResetPres.presFairBoxes_clean (mem_pairsOf hx)) (written_pres n p q _)

end

/-! ## Retry to first success -/

noncomputable section

def retry (k : ℕ) (cs : List Prg) : Universal k cs :=
  .loop (fun q _ => !q.2.2.bit) (sampler k cs)

def through {α : Type} (T : Trial α) (c : Stream → ℕ) (ω : Stream) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), c (T.attempt ω j)

theorem through_zero {α : Type} (T : Trial α) (c : Stream → ℕ) (ω : Stream) :
    through T c ω 0 = c ω := by simp [through]

theorem through_succ {α : Type} (T : Trial α) (c : Stream → ℕ) (ω : Stream) (n : ℕ) :
    through T c ω (n+1) = c ω + through T c (T.rest ω) n := by
  unfold through
  rw [Finset.sum_range_succ']
  simp [Trial.attempt_succ, Nat.add_comm]

def stage {cs : List Prg} (tag : TableKey k cs) (ps : List (Pair m))
    (q : Register k) (a : Head) (o : List Bool) (r : Ctl) :=
  tagged tag (saved q a (pads k ps) (storedTape ps) o r)

def PerAttempt {cs : List Prg} (tag : TableKey k cs) (ps : List (Pair m))
    (j : Count k) (T : Trial (Fin m → ℕ)) (encode : (Fin m → ℕ) → List Bool) :=
  ∀ (q : Register k), q.1 = j → ∀ (a : Head) (o : List Bool) (r : Ctl),
    r.bit = false → ∀ ω : Stream, ∃ (q' : Register k) (r' : Ctl) (t : ℕ),
      q'.1 = q.1 ∧ r'.bit = (T.result ω).isSome ∧
      t ≤ 6 * T.cost ω + overhead k cs ∧
      Exec (sampler k cs) (stage tag ps q a o r) ω
        (stage tag ps q' a ((((T.result ω).map encode).getD []).reverse ++ o) r')
        (T.used ω) t

theorem retry_exec {cs : List Prg} {tag : TableKey k cs} {ps : List (Pair m)}
    {j : Count k} {T : Trial (Fin m → ℕ)} {encode : (Fin m → ℕ) → List Bool}
    (h : PerAttempt tag ps j T encode) (pos : ∀ v, 1 ≤ T.cost v)
    (a : Head) (o : List Bool) (x : Fin m → ℕ) (ω : Stream) (n : ℕ)
    (hf : ∀ i < n, T.Fails ω i) (hs : T.result (T.attempt ω n) = some x)
    (q : Register k) (hq : q.1 = j) (r : Ctl) (hr : r.bit = false) :
    ∃ (q' : Register k) (r' : Ctl) (t : ℕ), q'.1 = j ∧ r'.bit = true ∧
      t ≤ (overhead k cs + 8) * through T T.cost ω n ∧
      Exec (retry k cs) (stage tag ps q a o r) ω
        (stage tag ps q' a ((encode x).reverse ++ o) r') (through T T.used ω n) t := by
  induction n generalizing ω q r with
  | zero =>
    simp only [Trial.attempt_zero] at hs
    obtain ⟨q',r',t,hq',hb,ht,g⟩ := h q hq a o r hr ω
    simp only [hs, Option.isSome_some, Option.map_some, Option.getD_some] at hb g
    rw [through_zero,through_zero]
    refine ⟨q',r',t+1+1,hq'.trans hq,hb,?_,?_⟩
    · have le := Nat.mul_le_mul_left (overhead k cs) (pos ω)
      rw [Nat.mul_one] at le
      rw [Nat.add_mul]
      have := pos ω
      omega
    · exact Exec.more (m := 0) (by simpa [stage,tagged,saved] using hr) g
        (.done (by simp [stage,tagged,saved,hb]))
  | succ n ih =>
    obtain ⟨h0,hf'⟩ := (T.forall_fails_succ ω n).mp hf
    rw [Trial.attempt_succ] at hs
    obtain ⟨q',r',t,hq',hb,ht,g⟩ := h q hq a o r hr ω
    simp only [h0,Option.isSome_none,Option.map_none,Option.getD_none,List.reverse_nil,
      List.nil_append] at hb g
    obtain ⟨q'',r'',c,hq'',hb',hc,g'⟩ :=
      ih (T.rest ω) hf' hs q' (hq'.trans hq) r' hb
    rw [through_succ,through_succ]
    refine ⟨q'',r'',t+c+1,hq'',hb',?_,?_⟩
    · have le := Nat.mul_le_mul_left (overhead k cs) (pos ω)
      rw [Nat.mul_one] at le
      rw [Nat.mul_add, Nat.add_mul]
      have := pos ω
      omega
    · exact Exec.more (by simpa [stage,tagged,saved] using hr) g g'

end

open scoped ENNReal
open MeasureTheory

theorem through_cast {α : Type} (T : Trial α) (c : Stream → ℕ) (ω : Stream) (n : ℕ)
    (hf : ∀ i < n, T.Fails ω i) (hs : ¬ T.Fails ω n) :
    (through T c ω n : ℝ≥0∞) = T.restartSum (fun v => (c v : ℝ≥0∞)) ω := by
  rw [DecodedRestart.Decodes.restartSum_eq_sum T hf hs]
  simp [through]

noncomputable def factor (k : ℕ) (cs : List Prg) := rate (machine k) 1 * (overhead k cs + 8)

theorem retry_runs {cs : List Prg} {ps : List (Pair m)} {sel : Selector m}
    {encode : (Fin m → ℕ) → List Bool} (h : Implements k cs ps sel encode) :
    ∃ (cap : ps.length ≤ k) (tag : TableKey k cs),
    tag = tableTag cs (ps.map (entry sel)) ∧
    ∀ (a : Head) (o : List Bool) (r : Ctl), r.bit = false →
    ∀ (ω : Stream) (x : Fin m → ℕ), (outT ps sel).output ω = some x →
      ∃ (q' : Register k) (r' : Ctl) (u time : ℕ),
        q'.1 = countOf ps cap ∧ r'.bit = true ∧
        (u : ℝ≥0∞) = (outT ps sel).totalUsed ω ∧
        (time : ℝ≥0∞) ≤ factor k cs * (outT ps sel).totalCost ω ∧
        MultiTape.Runs (retry k cs) (stage tag ps (emptyReg (countOf ps cap)) a o r) ω
          (stage tag ps q' a ((encode x).reverse ++ o) r') u time := by
  classical
  obtain ⟨cap,tag,htag,step⟩ := h
  refine ⟨cap,tag,htag,?_⟩
  intro a o r hr ω x hx
  let T := outT ps sel
  have ok : ∃ n, ¬ T.Fails ω n := by
    by_contra! hn
    have bad := ((T.output_eq_none_iff ω).mpr hn).symm.trans hx
    contradiction
  have hf : ∀ i < Nat.find ok, T.Fails ω i := fun i hi =>
    not_not.mp (Nat.find_min ok hi)
  have hs : T.result (T.attempt ω (Nat.find ok)) = some x := by
    change T.output ω = _ at hx
    rwa [Trial.output, dite_eq_left ok] at hx
  have pos (v : Stream) : 1 ≤ T.cost v := by
    unfold T
    rw [cost_split]
    omega
  obtain ⟨q',r',t,hq,hb,ht,g⟩ := retry_exec
    (show PerAttempt tag ps (countOf ps cap) T encode from step)
    pos a o x ω _ hf hs (emptyReg (countOf ps cap)) rfl r hr
  refine ⟨q',r',_,_,hq,hb,through_cast T T.used ω _ hf (Nat.find_spec ok),?_,t,g,rfl⟩
  change ((rate (machine k) 1 * t : ℕ) : ℝ≥0∞) ≤ _ * T.totalCost ω
  rw [Trial.totalCost_eq, ← through_cast T T.cost ω _ hf (Nat.find_spec ok), ← Nat.cast_mul]
  apply Nat.cast_le.mpr
  rw [factor, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ht

def Realizes {n : ℕ} (k : ℕ) (cs : List Prg) (ps : List (Pair m))
    (sel : Selector m) (run : Execution (Fin n → ℤ)) : Prop :=
  ∃ (cap : ps.length ≤ k) (tag : TableKey k cs),
    tag = tableTag cs (ps.map (entry sel)) ∧
    ∀ (a : Head) (o : List Bool) (r : Ctl), r.bit = false →
    ∀ (ω : Stream) (y : Fin n → ℤ), run.sample ω = some y →
      ∃ (q' : Register k) (r' : Ctl) (u time : ℕ),
        q'.1 = countOf ps cap ∧ r'.bit = true ∧
        (u : ℝ≥0∞) = run.bitsRead ω ∧
        (time : ℝ≥0∞) ≤ factor k cs * run.sampleCost ω ∧
        MultiTape.Runs (retry k cs) (stage tag ps (emptyReg (countOf ps cap)) a o r) ω
          (stage tag ps q' a ((ordTuple y).reverse ++ o) r') u time

theorem merged_runs {n : ℕ} (f : (Fin m → ℕ) → Fin n → ℤ) (inf : Bool)
    (cost : ℕ) (xs : List (FairBox m)) (sel : Selector m) {cs : List Prg}
    (h : Implements k cs (pairsOf xs) sel (fun y => ordTuple (f y))) :
    Realizes k cs (pairsOf xs) sel (outMergedExec f inf cost xs sel) := by
  obtain ⟨cap,tag,htag,g⟩ := retry_runs h
  refine ⟨cap,tag,htag,?_⟩
  intro a o r hr ω y hy
  unfold outMergedExec at hy ⊢
  split_ifs at hy ⊢
  simp only [Execution.ofTrial,mapTrial_output] at hy
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hy
  simp only [Execution.ofTrial,mapTrial_totalCost,mapTrial_totalUsed]
  exact g a o r hr ω x hx

theorem budget_linear {ι α : Type} {F : ι → Set α} {len : ι → ℕ} {run : ι → Execution α}
    (spec : SamplerSpec F len run) (k : ℕ) (cs : List Prg) :
    ∃ C : ℕ, ∀ i, (F i).Finite → (F i).Nonempty →
      ∫⁻ ω, (factor k cs : ℝ≥0∞) * (run i).sampleCost ω ∂fairBits ≤ (C * len i : ℕ) := by
  obtain ⟨C,h⟩ := spec.sample_linear
  refine ⟨factor k cs * C,fun i hf hn => ?_⟩
  rw [lintegral_const_mul' _ _ (by simp),Nat.mul_assoc,Nat.cast_mul]
  exact mul_le_mul_right (h i hf hn) _

noncomputable section
variable {l : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)
  (b : Fin k → ℤ) (h : Fin l → ℤ) (n p : ℕ) (φ : Formula) (t : Fin p → ℤ)

theorem signed_runs :
    Realizes (signedCapacity A H) (signsTable A H signedSel)
      (pairsOf (signedFairBoxes A H b h)) signedSel (outSignedExec A H (b,h)) :=
  merged_runs _ _ _ _ _ (signed_implements A H b h)

theorem pres_runs :
    Realizes (presCapacity n p φ.qe) (piecesTable n p φ.qe)
      (pairsOf (presFairBoxes n p φ.qe t)) (presSel n p φ.qe) (outPresExec n p φ t) :=
  merged_runs _ _ _ _ _ (pres_implements n p φ.qe t)

end

/-! ## Reversible inspection of the prepared stacks -/

section Extract

/-- Read the next physical cell right to left, one bit per step. -/
def fetch : List (Fin w) → MultiTape.Code .one 1 (Cell w)
  | [] => .skip
  | i::is => .seq (.step fun c v => ((fun j => if i = j then v.1.getD false else c j),
      .back)) (fetch is)

theorem fetch_exec (c : Cell w) (l r : List Bool) (is : List (Fin w)) (q : Cell w) :
    MultiTape.Pure (fetch is) (q,⟨is.map c ++ l,r⟩)
      ((fun j => if j ∈ is then c j else q j),⟨l,(is.map c).reverse ++ r⟩) is.length := by
  induction is generalizing q r with
  | nil =>
    simp only [List.not_mem_nil,↓reduceIte,List.map_nil,List.nil_append,List.reverse_nil]
    exact fun _ => .skip
  | cons i is ih =>
    have g := ih (c i::r) (fun j => if i = j then c i else q j)
    have h : (fun j => if j ∈ is then c j else if i = j then c i else q j) =
        fun j => if j ∈ i::is then c j else q j := by
      funext j
      exact ite_mem_cons j i is (c j) (q j) (c i) (by intro e; rw [e])
    simp only [h,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons] at g ⊢
    rw [Nat.add_comm]
    exact MultiTape.Pure.seq (fun _ => .step) g

def fetchCell (w : ℕ) := fetch (List.finRange w).reverse

theorem fetch_cell (c q : Cell w) (l r : List Bool) :
    MultiTape.Pure (fetchCell w) (q,⟨c.enc.reverse ++ l,r⟩) (c,⟨l,c.enc ++ r⟩) w := by
  have g := fetch_exec c l r (List.finRange w).reverse q
  simp only [List.mem_reverse,List.mem_finRange,↓reduceIte,List.length_reverse,
    List.length_finRange,List.map_reverse,List.reverse_reverse,← List.ofFn_eq_map] at g
  exact g

noncomputable section
variable (E : Matrix (Fin k) (Fin m) ℤ) [Headroom E]
abbrev Reader := Cell (WW E) × Memory E

def gather (j : Fin d → Fin (WW E)) : MultiTape.Code (area d) 1 (Reader E) :=
  .loop (fun _ v => v.1.1.isSome)
    (.seq (lift (Lens.fst _ _) (CLens.fst _ _) (fetchCell (WW E)))
      (.step fun q _ => ((q.1,EarlyControl.Directory.advance E q.2 q.1),
        .stay,fun i => .put (q.1 (j i)))))

def reading (j : Fin d → Fin (WW E)) (q : Cell (WW E)) (xs ys : List (Cell (WW E))) :
    State (area d) (Reader E) :=
  ((q,state E ys), ⟨physL xs,physR ys⟩,fun i => ⟨track (j i) ys,[]⟩)

theorem gather_exec (j : Fin d → Fin (WW E)) (q : Cell (WW E))
    (xs ys : List (Cell (WW E))) :
    ∃ q', MultiTape.Pure (gather E j) (reading E j q xs ys)
      (reading E j q' [] (xs.reverse ++ ys)) ((WW E+2)*xs.length+1) := by
  induction xs generalizing q ys with
  | nil => exact ⟨q,fun _ => .done rfl⟩
  | cons x xs ih =>
    obtain ⟨q',g⟩ := ih x (x::ys)
    refine ⟨q',?_⟩
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    rw [show (WW E+2)*(xs.length+1)+1 =
      WW E+1+((WW E+2)*xs.length+1)+1 by rw [Nat.mul_add]; omega]
    refine MultiTape.Pure.more ?_ ?_ g
    · change (x.enc.reverse ++ physL xs).head?.isSome = true
      have hw : WW E ≠ 0 := NeZero.ne _
      simp
      left
      intro he
      exact hw (by simpa using congrArg List.length he)
    · have f := lift_pure (Lens.fst .one (.vec d)) (CLens.fst _ (Memory E))
        (q,state E ys) (reading E j q (x::xs) ys).2 (fetch_cell x q (physL xs) (physR ys))
      refine MultiTape.Pure.seq f ?_
      simp only [reading,emb,Lens.fst,CLens.fst,← advance_state]
      exact fun _ => .step

end
end Extract

section Restore

def forward : ℕ → MultiTape.Code .one 1 Unit
  | 0 => .skip
  | n+1 => .seq (.step fun _ _ => ((),.next)) (forward n)

theorem forward_exec (x l r : List Bool) :
    MultiTape.Pure (forward x.length) ((),⟨l,x ++ r⟩)
      ((),⟨x.reverse ++ l,r⟩) x.length := by
  induction x generalizing l with
  | nil => exact fun _ => .skip
  | cons b x ih =>
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [forward, Nat.add_comm]
    exact MultiTape.Pure.seq (fun _ => .step) (ih (b::l))

def returnFields (d w : ℕ) (Q : Type) [Finite Q] : MultiTape.Code (area d) 1 Q :=
  .loop (fun _ v => v.1.2.1.isSome)
    (.seq (lift (Lens.fst _ _) (CLens.unit _) (forward w))
      (.step fun q _ => (q,.stay,fun _ => .back)))

def restoring (j : Fin d → Fin w) (q : Q) (xs ys : List (Cell w)) : State (area d) Q :=
  (q,⟨rest xs [],physR ys⟩,fun i => ⟨track (j i) ys,(track (j i) xs).reverse⟩)

theorem return_fields_exec [NeZero w] (j : Fin d → Fin w) (q : Q) (xs ys : List (Cell w)) :
    MultiTape.Pure (returnFields d w Q) (restoring j q xs ys)
      (restoring j q (xs ++ ys) []) ((w+2)*ys.length+1) := by
  induction ys generalizing xs with
  | nil =>
    rw [List.append_nil]
    exact fun _ => .done rfl
  | cons y ys ih =>
    have g := ih (xs ++ [y])
    simp only [List.append_assoc,List.singleton_append] at g
    rw [List.length_cons,show (w+2)*(ys.length+1)+1 =
      w+1+((w+2)*ys.length+1)+1 by rw [Nat.mul_add]; omega]
    refine MultiTape.Pure.more (isSome_enc y (physR ys)) ?_ g
    have f := forward_exec y.enc (rest xs []) (physR ys)
    rw [Cell.length_enc] at f
    have h := lift_pure (Lens.fst .one (.vec d)) (CLens.unit Q) q
      (restoring j q xs (y::ys)).2 f
    refine MultiTape.Pure.seq h ?_
    simp only [restoring,emb,Lens.fst,CLens.unit,Arithmetic.rest,List.reverse_append,
      List.reverse_singleton,physL,List.flatMap_cons,List.append_nil,track,List.map_append,
      List.map_singleton,List.singleton_append]
    exact fun _ => .step

theorem width_track (X : FairBox m) (i : Fin X.d) :
    bitsVal (track (X.Λ.idx (.wid i)) X.cs).reverse = X.B.width i := by
  rw [← ofBits_eq_bitsVal, ← uval_reverse, List.reverse_reverse]
  have h := X.enc.width i
  unfold num sval at h
  have lt := uval_lt (track (X.Λ.idx (.wid i)) X.cs)
  have ltZ : (uval (track (X.Λ.idx (.wid i)) X.cs) : ℤ) <
      (2 : ℤ) ^ (track (X.Λ.idx (.wid i)) X.cs).length := by exact_mod_cast lt
  cases e : (track (X.Λ.idx (.wid i)) X.cs).getLast?.getD false <;>
    rw [e] at h <;> simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one,
      Nat.cast_zero, mul_one, mul_zero, sub_zero] at h <;> omega

noncomputable section
variable (E : Matrix (Fin k) (Fin m) ℤ) [Headroom E]

def inspectTape (j : Fin d → Fin (WW E)) : MultiTape.Code (area d) 1 (Reader E) :=
  .seq (gather E j) (returnFields d (WW E) (Reader E))

theorem inspect_exec (j : Fin d → Fin (WW E)) (c : Cell (WW E)) (b : Fin k → ℤ) :
    let cs := stdOut E b
    ∃ c', MultiTape.Pure (inspectTape E j)
      ((c,none),⟨rest cs [],[]⟩,fun _ => ⟨[],[]⟩)
      ((c',signature E b),⟨rest cs [],[]⟩,
        fun i => ⟨[],(track (j i) cs).reverse⟩)
      (2*((WW E+2)*cs.length+1)) := by
  let cs := stdOut E b
  obtain ⟨c',g⟩ := gather_exec E j c cs.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at g
  have a := return_fields_exec j (c',state E cs) [] cs
  refine ⟨c',?_⟩
  simp only [two_mul]
  simp only [reading,restoring,List.nil_append,Arithmetic.rest,List.append_nil] at g a ⊢
  exact MultiTape.Pure.seq g a

end
end Restore

noncomputable section
open Prepare Main

def entriesFor (sel : Selector m) (X : FairBox m) :=
  (pairsOf [X]).map (entry sel)

variable (E : Matrix (Fin k) (Fin m) ℤ) [Headroom E] (sel : Selector m)

def bySlot (rhs : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) (t : ℤ) :
    Option (List Entry) :=
  if t ≤ 0 then none else
    match hp : (shapeList m)[t.toNat - 1]? with
    | none => none
    | some (S,l) =>
      if hl : ∀ i, i ∈ l then
        some (entriesFor sel (fairBoxOfSlot E rhs idx S l hl (List.mem_of_getElem? hp)))
      else none

omit [Headroom E] in
theorem by_slot (rhs : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    (slotFairBox E rhs idx).map (entriesFor sel) =
      bySlot E sel rhs idx (num (tagT E idx) (prepCells E rhs)) := by
  unfold slotFairBox bySlot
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

theorem by_slot_eq (hs : Stable sel) {x y : Fin k → ℤ}
    (e : signature E x = signature E y) (i : Fin (Partition.maxBoxCount E)) (t : ℤ) :
    bySlot E sel x i t = bySlot E sel y i t := by
  unfold bySlot
  split
  · rfl
  · split
    · rfl
    · rename_i S l hp
      split
      · rename_i hl
        have hm := List.mem_of_getElem? hp
        have hk := slot_keys E e i S l hl hm
        let F := slotShape E S l hl
        let Λ := slotLayout E i (slotDim E S l) (slotDim_le E S hl)
        let X := fairBoxOfSlot E 0 i S l hl hm
        let plans (ks : Finset (Fin (slotDim E S l) → ℕ)) :=
          ks.attach.toList.map fun r =>
            Entry.mk _ (fun j => (Λ.idx (.wid j)).val) F.den r.val
              (wrap X sel (RStage.cond ((RStage.ofStage (extendBy (extCells F))).seq
                (boxR Λ F r.val)) (constR true)
                (RStage.ofStage (restoreStage (extCells F) (workP Λ) (workP_zero Λ)))).prog)
        apply congrArg some
        simp only [entriesFor,pairsOf,List.flatMap_cons,List.flatMap_nil,List.append_nil,
          List.map_map,Function.comp_def,entry,hs E x,hs E y]
        exact congrArg plans hk
      · rfl

omit [Headroom E] in
theorem by_slot_high (rhs : Fin k → ℤ) (i : Fin (Partition.maxBoxCount E)) {t : ℤ}
    (ht : (shapeList m).length < t) : bySlot E sel rhs i t = none := by
  unfold bySlot
  split
  · rfl
  · split
    · rfl
    · rename_i S l hp
      rw [List.getElem?_eq_none (by omega)] at hp
      contradiction

theorem entry_same (hs : Stable sel) {x y : Fin k → ℤ}
    (e : signature E x = signature E y) (i : Fin (Partition.maxBoxCount E)) :
    (slotFairBox E x i).map (entriesFor sel) = (slotFairBox E y i).map (entriesFor sel) := by
  rw [by_slot,by_slot,by_slot_eq E sel hs e]
  have h := (digit_eq E (same_num E e (tagW E i))).1
  rw [num_tagW_stdOut,num_tagW_stdOut] at h
  unfold clampInt limit at h
  by_cases neg : num (tagT E i) (prepCells E x) ≤ 0
  · have neg' : num (tagT E i) (prepCells E y) ≤ 0 := by omega
    rw [bySlot,bySlot,ite_eq_left neg,ite_eq_left neg']
  by_cases high : (shapeList m).length < num (tagT E i) (prepCells E x)
  · rw [by_slot_high E sel y i high,by_slot_high E sel y i (by omega)]
  congr 1
  omega

def directory (q : Memory E) :=
  (pairsOf (stdFairBoxes E (Function.invFun (fun b => signature E b) q))).map (entry sel)

theorem directory_eq (hs : Stable sel) (b : Fin k → ℤ) :
    directory E sel (signature E b) = (pairsOf (stdFairBoxes E b)).map (entry sel) := by
  have aux (xs : List (FairBox m)) :
      (pairsOf xs).map (entry sel) = (xs.map (entriesFor sel)).flatten := by
    induction xs with
    | nil => rfl
    | cons X xs ih => simp [pairsOf,entriesFor] at ih ⊢; exact ih
  rw [directory,aux,aux,stdFairBoxes,stdFairBoxes,List.map_filterMap,List.map_filterMap]
  exact congrArg List.flatten (List.filterMap_congr fun i _ =>
    entry_same E sel hs (Function.invFun_eq (f := fun x => signature E x) ⟨b,rfl⟩) i)

end

noncomputable section
variable {l : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)
  (b : Fin k → ℤ) (h : Fin l → ℤ) (n p : ℕ) (q : QF) (t : Fin p → ℤ)

abbrev SignMemory := (σ : Fin m → Bool) → Memory (signMat A H σ)

def signState : SignMemory A H :=
  fun σ => if trivialBranch A H σ then signature (signMat A H σ) (signRhs b h σ) else none

def signDirectory (sel : Selector (m+m+m+l)) (s : SignMemory A H) :=
  (allSigns m).flatMap fun σ =>
    if trivialBranch A H σ then directory (signMat A H σ) sel (s σ) else []

theorem flat_entries {ι : Type} (xs : List ι) (f : ι → List (FairBox m)) (sel : Selector m) :
    (pairsOf (xs.flatMap f)).map (entry sel) =
      xs.flatMap fun i => (pairsOf (f i)).map (entry sel) := by
  simp [pairsOf,List.flatMap_assoc,List.map_flatMap]

theorem sign_directory (sel : Selector (m+m+m+l)) (hs : Stable sel) :
    signDirectory A H sel (signState A H b h) =
      (pairsOf (signedFairBoxes A H b h)).map (entry sel) := by
  rw [signedFairBoxes,flat_entries,signDirectory]
  congr 1
  funext σ
  unfold signState branchFairBoxes
  split
  · exact directory_eq _ _ hs _
  · rfl

variable {ι : Type} (D : ι → Matrix (Fin l) (Fin m) ℤ) (is : List ι)

def pieceDirectory (sel : Selector (m+m+m+l)) (s : ∀ i, SignMemory A (D i)) :=
  is.flatMap fun i => signDirectory A (D i) sel (s i)

theorem piece_directory (sel : Selector (m+m+m+l)) (hs : Stable sel)
    (rhs : ι → Fin l → ℤ) :
    pieceDirectory A D is sel (fun i => signState A (D i) b (rhs i)) =
      (pairsOf (is.flatMap fun i => signedFairBoxes A (D i) b (rhs i))).map (entry sel) := by
  rw [flat_entries,pieceDirectory]
  congr 1
  funext i
  exact sign_directory _ _ _ _ _ hs

theorem pres_directory :
    pieceDirectory (wA n p q) (fun θ : Truth q => wH n p q θ.1) (acceptList q)
      (presSel n p q)
      (fun θ => signState (wA n p q) (wH n p q θ.1) (wb q t) (wh q θ)) =
      (pairsOf (presFairBoxes n p q t)).map (entry (presSel n p q)) :=
  piece_directory (wA n p q) (wb q t) (fun θ : Truth q => wH n p q θ.1)
    (acceptList q) (presSel n p q) (by unfold Stable; intros; rfl) (wh q)

end


/-! ## Copy the originals in packed order -/

def duplicate : MultiTape.Code GB 1 Unit := .seq rewindSrc copyLoop

theorem duplicate_exec (x : List Bool) :
    MultiTape.Pure duplicate ((),⟨x,[]⟩,⟨[],[]⟩) ((),⟨x,[]⟩,⟨x,[]⟩) (4*x.length+2) := by
  have a := lift_pure (Lens.fst .one .one) (CLens.id Unit) ()
    (⟨[],[]⟩,⟨[],[]⟩) (rewind_exec (w := 1) x [])
  have b := copyLoop_exec [] [] x.reverse
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a b
  rw [show 4*x.length+2 = (2*x.length+1)+(2*x.length+1) by omega]
  exact MultiTape.Pure.seq a b

variable {n : ℕ}

abbrev storage (n k : ℕ) := Bank.pair (.vec n) (.vec k)

def writeSlot (j : Fin n) (i : Fin k) : MultiTape.Code (storage n k) 1 Unit :=
  lift ((atHead j).prod (atHead i)) (CLens.id Unit) duplicate

def copies (f : Fin k → Option (Fin n)) : List (Fin k) → MultiTape.Code (storage n k) 1 Unit
  | [] => .skip
  | i::is => .seq (copies f is) (match f i with | none => .skip | some j => writeSlot j i)

def placed (x : Fin n → List Bool) (f : Fin k → Option (Fin n)) (is : List (Fin k)) :
    State (storage n k) Unit :=
  ((),(fun j => ⟨x j,[]⟩),fun i => ⟨if i ∈ is then ((f i).map x).getD [] else [],[]⟩)

theorem copies_exec (x : Fin n → List Bool) (f : Fin k → Option (Fin n))
    (is : List (Fin k)) (hn : is.Nodup) (L : ℕ) (hl : ∀ j, (x j).length ≤ L) :
    ∃ t ≤ is.length*(4*L+2), MultiTape.Pure (copies f is)
      (placed x f []) (placed x f is) t := by
  induction is with
  | nil => exact ⟨0,by simp,fun _ => .skip⟩
  | cons i is ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨t,ht,h⟩ := ih hn
    rw [List.length_cons,Nat.succ_mul,copies]
    cases e : f i with
    | none =>
      have eq : placed x f (i::is) = placed x f is := by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        funext j
        by_cases hj : j = i
        · subst j; simp [placed,e,hi]
        · simp [placed,hj]
      rw [eq]
      exact ⟨t+0,by omega,MultiTape.Pure.seq h (fun _ => .skip)⟩
    | some j =>
      have a := lift_pure ((atHead j).prod (atHead i)) (CLens.id Unit) ()
        (placed x f is).2 (duplicate_exec (x j))
      have hle := hl j
      refine ⟨t+(4*(x j).length+2),by omega,MultiTape.Pure.seq h ?_⟩
      have src : (fun u => if u = j then (⟨x j,[]⟩ : Head) else ⟨x u,[]⟩) =
          fun u => (⟨x u,[]⟩ : Head) := by
        funext u; split <;> simp_all
      simp only [emb,Lens.prod,CLens.id,atHead,placed,src] at a
      convert a using 1
      · rfl
      all_goals
        refine Prod.ext rfl (Prod.ext rfl ?_)
        funext u
        by_cases hu : u = i
        · subst u; simp [placed,hi,e]
        · simp [placed,hu]

abbrev Assignment (n k : ℕ) := Fin k → Option (Fin n)

def copyCases : List (Assignment n k) → MultiTape.Code (storage n k) 1 (Assignment n k)
  | [] => .skip
  | f::fs => .branch (fun q _ => decide (q = f))
      (lift (Lens.id _) (CLens.unit _) (copies f (List.finRange k))) (copyCases fs)

theorem copy_cases_exec (fs : List (Assignment n k)) (f : Assignment n k) (hf : f ∈ fs)
    (s t : (storage n k).data Head) (c : ℕ)
    (g : MultiTape.Pure (copies f (List.finRange k)) ((),s) ((),t) c) :
    ∃ b ≤ fs.length, MultiTape.Pure (copyCases fs) (f,s) (f,t) (c+b) := by
  induction fs with
  | nil => contradiction
  | cons a as ih =>
    by_cases e : f = a
    · subst a
      refine ⟨1,by simp,?_⟩
      intro ω
      apply Exec.branch
      simp only [decide_true,↓reduceIte]
      exact lift_exec (Lens.id _) (CLens.unit _) f s (g ω)
    · obtain ⟨b,hb,run⟩ := ih (by simpa [e] using hf)
      refine ⟨b+1,by simp [hb],?_⟩
      intro ω
      rw [← Nat.add_assoc]
      apply Exec.branch
      simpa [e] using run ω

noncomputable section

def saveAll (n k : ℕ) : MultiTape.Code (storage n k) 1 (Assignment n k) :=
  copyCases Finset.univ.toList

def fromSources (x : Fin n → List Bool) (ps : List (Pair m)) (f : Assignment n k) :=
  ∀ i : Fin k, ((f i).map x).getD [] = (storedTape ps i).past

theorem save_exec (x : Fin n → List Bool) (ps : List (Pair m)) (f : Assignment n k)
    (hf : fromSources x ps f) (L : ℕ) (hl : ∀ j, (x j).length ≤ L) :
    ∃ t ≤ k*(4*L+2) + (Finset.univ : Finset (Assignment n k)).toList.length,
      MultiTape.Pure (saveAll n k)
        (f,(fun j => ⟨x j,[]⟩),fun _ => ⟨[],[]⟩)
        (f,(fun j => ⟨x j,[]⟩),storedTape ps) t := by
  obtain ⟨t,ht,g⟩ := copies_exec x f (List.finRange k) (List.nodup_finRange _) L hl
  rw [List.length_finRange] at ht
  have e : (fun i : Fin k => (⟨((f i).map x).getD [],[]⟩ : Head)) = storedTape ps := by
    funext i
    rw [hf]
    unfold storedTape
    split <;> rfl
  simp only [placed,List.not_mem_nil,↓reduceIte,List.mem_finRange,e] at g
  obtain ⟨b,hb,a⟩ := copy_cases_exec Finset.univ.toList f (by simp) _ _ t g
  exact ⟨t+b,Nat.add_le_add ht hb,a⟩

end

noncomputable section

def tapeFor (p : Pair m) := Arithmetic.rest p.1.cs []

def sources (is : List (Fin n)) : Assignment n k := fun i => is[i.val]?

theorem sources_ok (x : Fin n → List Bool) (ps : List (Pair m)) (is : List (Fin n))
    (e : is.map x = ps.map tapeFor) : fromSources x ps (sources (k := k) is) := by
  intro i
  unfold sources storedTape
  rw [← List.getElem?_map,e,List.getElem?_map]
  cases ps[i.val]? <;> rfl

variable {l : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)
  (b : Fin k → ℤ) (h : Fin l → ℤ) (N p : ℕ) (q : QF) (t : Fin p → ℤ)

def signSources (src : (Fin m → Bool) → Fin n) (s : SignMemory A H) :=
  (allSigns m).flatMap fun σ =>
    if trivialBranch A H σ then
      List.replicate (directory (signMat A H σ) signedSel (s σ)).length (src σ)
    else []

theorem tape_eq (E : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)
    (y : Pair m) (hy : y ∈ pairsOf (stdFairBoxes E b)) :
    tapeFor y = Arithmetic.rest (stdOut E b) [] := by
  obtain ⟨i,S,l,hl,hm,e⟩ := mem_stdFairBoxes E (mem_pairsOf hy)
  unfold tapeFor
  rw [e]
  rfl

theorem sign_sources (src : (Fin m → Bool) → Fin n) (x : Fin n → List Bool)
    (hx : ∀ σ, trivialBranch A H σ = true →
      x (src σ) = Arithmetic.rest (stdOut (signMat A H σ) (signRhs b h σ)) []) :
    (signSources A H src (signState A H b h)).map x =
      (pairsOf (signedFairBoxes A H b h)).map tapeFor := by
  have flat {ι : Type} (is : List ι) (f : ι → List (FairBox (m+m+m+l))) :
      (pairsOf (is.flatMap f)).map tapeFor =
        is.flatMap fun i => (pairsOf (f i)).map tapeFor := by
    simp [pairsOf,List.flatMap_assoc,List.map_flatMap]
  rw [signSources,List.map_flatMap,signedFairBoxes,flat]
  congr 1
  funext σ
  unfold signState branchFairBoxes
  split
  · rename_i hσ
    rw [directory_eq _ _ (by unfold Stable; intros; rfl),List.length_map,List.map_replicate,
      hx σ hσ]
    symm
    exact List.map_eq_replicate_iff.mpr (fun y hy => tape_eq _ _ y hy)
  · rfl

variable {ι : Type} (D : ι → Matrix (Fin l) (Fin m) ℤ) (is : List ι)

def pieceSources (src : ι → (Fin m → Bool) → Fin n) (s : ∀ i, SignMemory A (D i)) :=
  is.flatMap fun i => signSources A (D i) (src i) (s i)

theorem piece_sources (rhs : ι → Fin l → ℤ)
    (src : ι → (Fin m → Bool) → Fin n) (x : Fin n → List Bool)
    (hx : ∀ i ∈ is, ∀ σ, trivialBranch A (D i) σ = true →
      x (src i σ) = Arithmetic.rest (stdOut (signMat A (D i) σ) (signRhs b (rhs i) σ)) []) :
    (pieceSources A D is src (fun i => signState A (D i) b (rhs i))).map x =
      (pairsOf (is.flatMap fun i => signedFairBoxes A (D i) b (rhs i))).map tapeFor := by
  have aux (i : ι) (hi : i ∈ is) := sign_sources A (D i) b (rhs i) (src i) x (hx i hi)
  rw [pieceSources,List.map_flatMap]
  simp only [pairsOf,List.flatMap_assoc,List.map_flatMap]
  exact List.flatMap_congr fun i hi => by simpa [pairsOf,List.map_flatMap] using aux i hi

end

noncomputable section
variable {l : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)
  (b : Fin k → ℤ) (h : Fin l → ℤ) (N p : ℕ) (φ : Formula)

theorem signed_budget :
    ∃ C : ℕ, ∀ b h, (ineqSet A H b h).Finite → (ineqSet A H b h).Nonempty →
      ∫⁻ ω, (factor (signedCapacity A H) (signsTable A H signedSel) : ℝ≥0∞) *
        (outSignedExec A H (b,h)).sampleCost ω ∂fairBits ≤ (C*inputLen (Fin.append b h) : ℕ) := by
  obtain ⟨C,hC⟩ := budget_linear (outSigned_spec A H).1 (signedCapacity A H)
    (signsTable A H signedSel)
  exact ⟨C,fun b h => hC (b,h)⟩

theorem pres_budget :
    ∃ C : ℕ, ∀ t, (solSet N φ t).Finite → (solSet N φ t).Nonempty →
      ∫⁻ ω, (factor (presCapacity N p φ.qe) (piecesTable N p φ.qe) : ℝ≥0∞) *
        (outPresExec N p φ t).sampleCost ω ∂fairBits ≤ (C*inputLen t : ℕ) :=
  budget_linear (outPres_spec (n := N) (p := p) φ).1 _ _

theorem prepare_bound (xs : List (FairBox m)) (L : ℕ)
    (hd : ∀ X ∈ xs, X.d ≤ m) (hl : ∀ X ∈ xs, X.cs.length ≤ L) :
    4 * payLen (rowsOf (pairsOf xs)) + 2 ≤ 4 * (m * L) + 2 := by
  have le : payLen (rowsOf (pairsOf xs)) ≤ m*L := by
    by_contra! h
    obtain ⟨i,hi⟩ := (family_max (pairsOf xs) _).mpr h
    let y := (pairsOf xs).get i
    have hy : y.1 ∈ xs := mem_pairsOf (List.get_mem _ i)
    exact (not_lt_of_ge ((boxLen_rect_le y.1 y.2).trans
      (Nat.mul_le_mul (hd y.1 hy) (hl y.1 hy)))) hi
  omega

theorem signed_prepare_bound :
    4 * payLen (rowsOf (pairsOf (signedFairBoxes A H b h))) + 2 ≤
      4 * ((m+m+m+l) * (signedTapeConst A H * inputLen (Fin.append b h))) + 2 :=
  prepare_bound _ _ (fun _ hx => signedFairBoxes_dim_le hx)
    (fun _ hx => signedFairBoxes_cs_length_le b h hx)

theorem pres_prepare_bound (t : Fin p → ℤ) :
    4 * payLen (rowsOf (pairsOf (presFairBoxes N p φ.qe t))) + 2 ≤
      4 * (nz N p φ.qe * (presTapeConst N p φ.qe * inputLen t)) + 2 :=
  prepare_bound _ _ (fun _ hx => presFairBoxes_dim_le hx)
    (fun _ hx => presFairBoxes_cs_length_le t hx)

end

/-! ## Combine storage, padding and sampling -/

noncomputable section

abbrev combined (n k : ℕ) := Bank.pair (storage n k) (machine k)
abbrev Controls (n k : ℕ) (cs : List Prg) :=
  Assignment n k × TableKey k cs × Register k × Ctl

def saveLens (n k : ℕ) : Lens (storage n k) (combined n k) 1 :=
  (Lens.fst _ _).prod (((Lens.fst _ _).comp (Lens.fst _ _)).comp (Lens.snd _ _))

def padLens (n k : ℕ) : Lens (tracks k) (combined n k) 1 :=
  (Lens.snd _ _).prod ((Lens.snd _ _).comp (Lens.fst _ _))

def setup (n k : ℕ) (cs : List Prg) : MultiTape.Code (combined n k) 1 (Controls n k cs) :=
  .seq (lift (saveLens n k) (CLens.fst _ _) (saveAll n k))
    (lift (padLens n k) (CLens.unit _) prepare)

def combinedCode (n k : ℕ) (cs : List Prg) : MultiTape.Code (combined n k) 1 (Controls n k cs) :=
  .seq (setup n k cs) (lift (Lens.snd _ _) (CLens.snd _ _) (retry k cs))

def surround {cs : List Prg} (x : Fin n → List Bool) (f : Assignment n k)
    (ps : List (Pair m)) (s : State (machine k) (TableKey k cs × Register k × Ctl)) :
    State (combined n k) (Controls n k cs) :=
  ((f,s.1), ((fun j => ⟨x j,[]⟩),fun i => ⟨[],marks (filled ps i)⟩),s.2)

def initial {cs : List Prg} (x : Fin n → List Bool) (f : Assignment n k)
    (ps : List (Pair m)) (tag : TableKey k cs) (q : Register k)
    (a : Head) (o : List Bool) (r : Ctl) :=
  surround x f ps (tagged tag (saved q a (fun _ => ⟨[],[]⟩) (fun _ => ⟨[],[]⟩) o r))

def setupBound (n k L M : ℕ) :=
  k*(4*L+2) + (Finset.univ : Finset (Assignment n k)).toList.length + (4*M+2)

theorem setup_exec {cs : List Prg} (x : Fin n → List Bool) (f : Assignment n k)
    (ps : List (Pair m)) (cap : ps.length ≤ k) (hf : fromSources x ps f)
    (L : ℕ) (hl : ∀ j, (x j).length ≤ L)
    (tag : TableKey k cs) (q : Register k) (a : Head) (o : List Bool) (r : Ctl) :
    ∃ t ≤ setupBound n k L (payLen (rowsOf ps)),
      MultiTape.Pure (setup n k cs) (initial x f ps tag q a o r)
        (surround x f ps (stage tag ps q a o r)) t := by
  obtain ⟨t,ht,h⟩ := save_exec x ps f hf L hl
  let s := initial x f ps tag q a o r
  let g := surround x f ps (tagged tag (saved q a (fun _ => ⟨[],[]⟩) (storedTape ps) o r))
  have h1 := lift_pure (saveLens n k) (CLens.fst _ _) s.1 s.2 h
  have h2 := lift_pure (padLens n k) (CLens.unit _) g.1 g.2 (filled_exec ps cap)
  have eq : layout (k := k) (filled ps) 0 =
      ((),(fun i => ⟨[],marks (filled ps i)⟩),fun _ => ⟨[],[]⟩) := by
    simp [layout,marks]; rfl
  rw [eq] at h2
  exact ⟨_,Nat.add_le_add ht le_rfl,MultiTape.Pure.seq h1 h2⟩

end

noncomputable section

def tickBudget (n k : ℕ) (cs : List Prg) (L M : ℕ) (C : ℝ≥0∞) : ℝ≥0∞ :=
  ((setupBound n k L M : ℝ≥0∞) + (overhead k cs + 8 : ℕ) * C)

theorem combined_runs {cs : List Prg} {ps : List (Pair m)} {N : ℕ}
    {run : Execution (Fin N → ℤ)} {sel : Selector m} (h : Realizes k cs ps sel run)
    (x : Fin n → List Bool) (f : Assignment n k) (hf : fromSources x ps f)
    (L : ℕ) (hl : ∀ j, (x j).length ≤ L) :
    ∃ (cap : ps.length ≤ k) (tag : TableKey k cs),
    tag = tableTag cs (ps.map (entry sel)) ∧
    ∀ (a : Head) (o : List Bool) (r : Ctl), r.bit = false →
    ∀ (ω : Stream) (y : Fin N → ℤ), run.sample ω = some y →
      ∃ (q' : Register k) (r' : Ctl) (u time : ℕ),
        q'.1 = countOf ps cap ∧ r'.bit = true ∧
        (u : ℝ≥0∞) = run.bitsRead ω ∧
        (time : ℝ≥0∞) ≤ tickBudget n k cs L (payLen (rowsOf ps)) (run.sampleCost ω) ∧
        Exec (combinedCode n k cs)
          (initial x f ps tag (emptyReg (countOf ps cap)) a o r) ω
          (surround x f ps (stage tag ps q' a ((ordTuple y).reverse ++ o) r')) u time := by
  obtain ⟨cap,tag,htag,g⟩ := h
  refine ⟨cap,tag,htag,?_⟩
  intro a o r hr ω y hy
  let q := emptyReg (countOf ps cap)
  obtain ⟨b,hb,p⟩ := setup_exec x f ps cap hf L hl tag q a o r
  obtain ⟨q',r',u,time,hq,hbit,hu,ht,c,e,rfl⟩ := g a o r hr ω y hy
  let s := surround x f ps (stage tag ps q a o r)
  have he := lift_exec (Lens.snd (storage n k) _) (CLens.snd _ _) s.1 s.2 e
  refine ⟨q',r',u,b+c,hq,hbit,hu,?_,?_⟩
  · have hc : (c : ℝ≥0∞) ≤ (overhead k cs + 8 : ℕ) * run.sampleCost ω := by
      have hpos : (rate (machine k) 1 : ℝ≥0∞) ≠ 0 := by simp [rate]
      have g := mul_le_mul_of_nonneg_left ht
        (show 0 ≤ (rate (machine k) 1 : ℝ≥0∞)⁻¹ from bot_le)
      simp only [factor,Nat.cast_mul,← mul_assoc,ENNReal.inv_mul_cancel hpos
        (ENNReal.natCast_ne_top _),one_mul] at g
      exact g
    rw [tickBudget,Nat.cast_add]
    exact add_le_add (Nat.cast_le.mpr hb) hc
  · rw [← Nat.zero_add u]
    refine Exec.seq (p ω) ?_
    rw [show shiftBits 0 ω = ω by funext i; simp [shiftBits]]
    exact he

end

/-! ## Read and measure a normalized key -/

noncomputable section

variable (E : Matrix (Fin k) (Fin m) ℤ) [Headroom E]

abbrev sideBank (d : ℕ) := Bank.pair .one (fields d)
abbrev sideCtl := Reader E × Digit E

def sideLens (d : ℕ) : Lens (area d) (sideBank d) 1 :=
  (Lens.id .one).prod (Lens.fst _ _)

def sideCode (js : Fin d → Fin (WW E)) (D : ℕ) (r : Fin d → ℕ) :
    MultiTape.Code (sideBank d) 1 (sideCtl E) :=
  .seq (lift (sideLens d) (CLens.fst _ _) (inspectTape E js))
    (lift (Lens.snd _ _) (CLens.snd _ _)
      (.seq (columns E D r (List.finRange d))
        (lift (Lens.snd _ .one) (CLens.unit _) (rewind 1))))

def sideStart (b : Fin k → ℤ) (d : ℕ) : State (sideBank d) (sideCtl E) :=
  (((fun _ => false,none),digit E 0),⟨Arithmetic.rest (stdOut E b) [],[]⟩,
    (fun _ => ⟨[],[]⟩),⟨[],[]⟩)

def sideEnd (b : Fin k → ℤ) (js : Fin d → Fin (WW E)) (c : Cell (WW E)) (e : ℕ) :
    State (sideBank d) (sideCtl E) :=
  (((c,signature E b),digit E 0),⟨Arithmetic.rest (stdOut E b) [],[]⟩,
    (fun i => ⟨[],(track (js i) (stdOut E b)).reverse⟩),⟨[],marks e⟩)

def sideTicks (d len e : ℕ) :=
  2*((WW E+2)*len+1) + (d*(4*len+4)+(2*e+1))

theorem side_exec (b : Fin k → ℤ) (js : Fin d → Fin (WW E)) (D : ℕ) (r : Fin d → ℕ)
    (hd : D ≤ Partition.uniformDen E) (hr : ∀ i, r i < D)
    (e : ℕ) (he : e = ∑ i, bits D (bitsVal (track (js i) (stdOut E b)).reverse) (r i)) :
    ∃ c, MultiTape.Pure (sideCode E js D r) (sideStart E b d) (sideEnd E b js c e)
      (sideTicks E d (stdOut E b).length e) := by
  let f := fun i => (track (js i) (stdOut E b)).reverse
  obtain ⟨c,a⟩ := inspect_exec E js (fun _ => false) b
  have g := lift_pure (sideLens d) (CLens.fst _ (Digit E)) (sideStart E b d).1
    (sideStart E b d).2 a
  have y := columns_exec E hd r hr f (List.finRange d)
  have ef : (List.map (fun i => bits D (bitsVal (f i)) (r i)) (List.finRange d)).sum = e := by
    rw [← List.ofFn_eq_map,List.sum_ofFn,he]
  have et : fieldTicks f (List.finRange d) = d*(4*(stdOut E b).length+4) := by
    simp [fieldTicks,f,track]
  rw [ef,et] at y
  have z := lift_pure (Lens.snd (.vec d) .one) (CLens.unit (Digit E))
    (digit E 0) (fieldState E f []).2 (rewind_exec (w := 1) (marks e) [])
  simp [marks] at z
  have h := lift_pure (Lens.snd .one (fields d)) (CLens.snd (Reader E) _)
    (sideEnd E b js c e).1 (sideEnd E b js c e).2 (MultiTape.Pure.seq y z)
  exact ⟨c, MultiTape.Pure.seq g h⟩

theorem actual_side (b : Fin k → ℤ) (p : Pair m) (hp : p.1 ∈ stdFairBoxes E b) :
    ∃ (js : Fin p.1.d → Fin (WW E)) (c : Cell (WW E)),
      (∀ i, (js i).val = (p.1.Λ.idx (.wid i)).val) ∧
      MultiTape.Pure (sideCode E js p.1.F.den p.2.val)
        (sideStart E b p.1.d) (sideEnd E b js c (boxLen p.row.box))
        (sideTicks E p.1.d (stdOut E b).length (boxLen p.row.box)) := by
  have hw := stdFairBoxes_cs E hp
  let js : Fin p.1.d → Fin (WW E) := fun i => Fin.cast hw.1 (p.1.Λ.idx (.wid i))
  have eq (i : Fin p.1.d) : bitsVal (track (js i) (stdOut E b)).reverse = p.1.B.width i := by
    have aux {u v : ℕ} (h : u = v) (xs : List (Cell u)) (ys : List (Cell v))
        (hy : HEq xs ys) (j : Fin u) : track (Fin.cast h j) ys = track j xs := by
      subst v; cases eq_of_heq hy; rfl
    unfold js
    rw [aux hw.1 p.1.cs _ hw.2]
    exact width_track _ _
  have le : p.1.F.den ≤ Partition.uniformDen E := by
    obtain ⟨idx,S,l,hl,hm,ex⟩ := mem_stdFairBoxes E hp
    obtain ⟨_,_,hm'⟩ := List.mem_flatMap.mp hm
    obtain ⟨_,hperm,he⟩ := List.mem_map.mp hm'
    rw [ex]
    cases he
    exact Partition.recovery_den_le_uniformDen E _ (List.mem_permutations.mp hperm) _
  have he : boxLen p.row.box =
      ∑ i, bits p.1.F.den (bitsVal (track (js i) (stdOut E b)).reverse) (p.2.val i) := by
    simp_rw [eq]
    unfold boxLen
    apply Finset.sum_congr rfl
    intro i _
    change fieldLen ((p.1.B.width i-1-p.2.val i)/p.1.F.den+1) = _
    rw [fieldLen,Nat.add_sub_cancel]
    rfl
  obtain ⟨c,h⟩ := side_exec E b js _ p.2.val le (key_bound p.1.affine p.2) _ he
  exact ⟨js,c,fun _ => rfl,h⟩

end

noncomputable section

theorem tickBudget_linear {ι α : Type} {F : ι → Set α} {len : ι → ℕ} {run : ι → Execution α}
    (spec : SamplerSpec F len run) (n k : ℕ) (cs : List Prg) (L M : ι → ℕ)
    (C D : ℕ) (hL : ∀ i, L i ≤ C * len i) (hM : ∀ i, M i ≤ D * len i)
    (pos : ∀ i, 1 ≤ len i) :
    ∃ K : ℕ, ∀ i, (F i).Finite → (F i).Nonempty →
      ∫⁻ ω, tickBudget n k cs (L i) (M i) ((run i).sampleCost ω) ∂fairBits ≤ (K * len i : ℕ) := by
  obtain ⟨B,hB⟩ := spec.sample_linear
  let A := setupBound n k C D
  refine ⟨A + (overhead k cs+8)*B,?_⟩
  intro i hf hn
  have scale : setupBound n k (L i) (M i) ≤ A * len i := by
    unfold A setupBound
    simp only [Nat.add_mul, Nat.mul_assoc]
    have hpos := pos i
    have h1 := Nat.mul_le_mul_left k (show 4*L i+2 ≤ 4*(C*len i)+2*len i by
      have := hL i; omega)
    have h2 := Nat.mul_le_mul_left (Finset.univ : Finset (Assignment n k)).toList.length hpos
    have := hM i
    omega
  unfold tickBudget
  rw [lintegral_add_left measurable_const,
    lintegral_const,measure_univ,mul_one,lintegral_const_mul' _ _ (by simp)]
  refine (add_le_add (Nat.cast_le.mpr scale) (mul_le_mul_of_nonneg_left (hB i hf hn) bot_le)).trans ?_
  push_cast
  exact le_of_eq (by ring)

end

/-! ## Composition with private work tapes -/

namespace Assembly

variable {ι : Type} {P : ι → Prop} {L : ι → ℕ} {s t u : ι → State B Q}

/-- Private work heads and finite control start in a fixed state. They are used only once. -/
def Builds (P : ι → Prop) (L : ι → ℕ) (s t : ι → State B Q) : Prop :=
  ∃ (D : Bank) (U : Type) (_ : Finite U) (z : State D U)
    (c : MultiTape.Code (.pair B D) 1 (Q × U)) (K : ℕ),
    ∀ i, P i → ∃ (z' : State D U) (b : ℕ), b ≤ K * L i ∧
      MultiTape.Pure c (join (s i) z) (join (t i) z') b

def left (Q U V : Type) : CLens (Q × U) (Q × U × V) where
  get q := (q.1,q.2.1)
  set x q := (x.1,x.2,q.2.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

def right (Q U V : Type) : CLens (Q × V) (Q × U × V) where
  get q := (q.1,q.2.2)
  set x q := (x.1,q.2.1,x.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

theorem seq (h : Builds P L s t) (g : Builds P L t u) : Builds P L s u := by
  obtain ⟨D,U,hU,z,c,K,h⟩ := h
  obtain ⟨F,V,hV,y,a,M,g⟩ := g
  refine ⟨.pair D F,U × V,inferInstance,join z y,
    .seq (lift ((Lens.id B).prod (Lens.fst D F)) (left Q U V) c)
      (lift ((Lens.id B).prod (Lens.snd D F)) (right Q U V) a),K+M,?_⟩
  intro i hi
  obtain ⟨z',b,hb,p⟩ := h i hi
  obtain ⟨y',d,hd,q⟩ := g i hi
  let x := join (s i) (join z y)
  let w := join (t i) (join z' y)
  refine ⟨join z' y',b+d,by rw [Nat.add_mul]; omega,?_⟩
  exact MultiTape.Pure.seq
    (lift_pure ((Lens.id B).prod (Lens.fst D F)) (left Q U V) x.1 x.2 p)
    (lift_pure ((Lens.id B).prod (Lens.snd D F)) (right Q U V) w.1 w.2 q)

theorem branch (hl : ∀ i, 1 ≤ L i) (test : Q → Bool)
    (h : Builds (fun i => P i ∧ test (s i).1 = true) L s t)
    (g : Builds (fun i => P i ∧ test (s i).1 = false) L s t) :
    Builds P L s t := by
  obtain ⟨D,U,hU,z,c,K,h⟩ := h
  obtain ⟨F,V,hV,y,a,M,g⟩ := g
  refine ⟨.pair D F,U × V,inferInstance,join z y,
    .branch (fun q _ => test q.1)
      (lift ((Lens.id B).prod (Lens.fst D F)) (left Q U V) c)
      (lift ((Lens.id B).prod (Lens.snd D F)) (right Q U V) a),K+M+1,?_⟩
  intro i hi
  let x := join (s i) (join z y)
  have pos := hl i
  cases e : test (s i).1 with
  | true =>
    obtain ⟨z',b,hb,p⟩ := h i ⟨hi,e⟩
    refine ⟨join z' y,b+1,by simp only [Nat.add_mul,Nat.one_mul]; omega,?_⟩
    intro ω
    apply Exec.branch
    simp only [join,e,↓reduceIte]
    exact lift_exec ((Lens.id B).prod (Lens.fst D F)) (left Q U V) x.1 x.2 (p ω)
  | false =>
    obtain ⟨y',d,hd,q⟩ := g i ⟨hi,e⟩
    refine ⟨join z y',d+1,by simp only [Nat.add_mul,Nat.one_mul]; omega,?_⟩
    intro ω
    apply Exec.branch
    simp only [join,e,Bool.false_eq_true,↓reduceIte]
    exact lift_exec ((Lens.id B).prod (Lens.snd D F)) (right Q U V) x.1 x.2 (q ω)

theorem basic (c : MultiTape.Code B 1 Q) (K : ℕ)
    (h : ∀ i, P i → ∃ b ≤ K * L i, MultiTape.Pure c (s i) (t i) b) :
    Builds P L s t := by
  let z : State .one Unit := ((),⟨[],[]⟩)
  refine ⟨.one,Unit,inferInstance,z,lift (Lens.fst _ _) (CLens.fst _ _) c,K,?_⟩
  intro i hi
  obtain ⟨b,hb,g⟩ := h i hi
  exact ⟨z,b,hb,lift_pure (Lens.fst _ _) (CLens.fst _ _) (join (s i) z).1
    (join (s i) z).2 g⟩

theorem specialize (hl : ∀ i, 1 ≤ L i)
    (h : ∀ i, P i → Builds (fun j => P j ∧ (s j).1 = (s i).1) L s t) :
    Builds P L s t := by
  classical
  let _ := Fintype.ofFinite Q
  suffices ∀ (qs : List Q) (p : ι → Prop), (∀ i, p i → P i ∧ (s i).1 ∈ qs) →
      Builds p L s t from this Finset.univ.toList P (by simp)
  intro qs
  induction qs with
  | nil =>
    intro p hp
    exact basic .skip 0 (fun i hi => by simpa using (hp i hi).2)
  | cons q qs ih =>
    intro p hp
    apply branch hl (fun x => decide (x = q))
    · by_cases hex : ∃ i, p i ∧ (s i).1 = q
      · obtain ⟨i,hi,e⟩ := hex
        obtain ⟨D,U,hU,z,c,K,g⟩ := h i (hp i hi).1
        exact ⟨D,U,hU,z,c,K,fun j hj => g j ⟨(hp j hj.1).1,
          (of_decide_eq_true hj.2).trans e.symm⟩⟩
      · apply basic .skip 0
        rintro i ⟨hi,e⟩
        exact (hex ⟨i,hi,of_decide_eq_true e⟩).elim
    · apply ih
      rintro i ⟨hi,e⟩
      exact ⟨(hp i hi).1,(List.mem_cons.mp (hp i hi).2).resolve_left
        (of_decide_eq_false e)⟩

end Assembly

namespace Assembly

def sideOrder (d : ℕ) : Lens (sideBank d) (.pair GB (.vec d)) 1 where
  get x := (x.1.1,x.2,x.1.2)
  set x _ := ((x.1,x.2.2),x.2.1)
  win x := (x.1.1,x.2,x.1.2)
  acts x := ((x.1,x.2.2),x.2.1)
  get_set _ _ := rfl
  set_set _ _ _ := rfl
  win_view _ := rfl
  move_acts _ _ := rfl

def pickSide (j : Fin n) (i : Fin k) (d : ℕ) :
    Lens (sideBank d) (.pair (storage n k) (.vec d)) 1 :=
  (sideOrder d).comp (((atHead j).prod (atHead i)).prod (Lens.id _))

def partialMarks (q : Q) (xs : Fin n → List Bool) (e : Fin k → ℕ) (is : List (Fin k)) :
    State (storage n k) Q :=
  (q,(fun j => ⟨xs j,[]⟩),fun i => ⟨[],if i ∈ is then marks (e i) else []⟩)

variable {ι : Type} {P : ι → Prop} {L : ι → ℕ} {a : ℕ}
  (q : ι → Q) (xs : ι → Fin n → List Bool) (e : ι → Fin k → ℕ)

theorem add_side (i : Fin k) (is : List (Fin k)) (hi : i ∉ is)
    (j : Fin n) (E : Matrix (Fin a) (Fin m) ℤ) (js : Fin d → Fin (WW E))
    (D : ℕ) (r : Fin d → ℕ) (K : ℕ)
    (run : ∀ y, P y → ∃ b c, xs y j = Arithmetic.rest (stdOut E b) [] ∧
      sideTicks E d (stdOut E b).length (e y i) ≤ K * L y ∧
      MultiTape.Pure (sideCode E js D r) (sideStart E b d) (sideEnd E b js c (e y i))
        (sideTicks E d (stdOut E b).length (e y i))) :
    Builds P L (fun y => partialMarks (q y) (xs y) (e y) is)
      (fun y => partialMarks (q y) (xs y) (e y) (i::is)) := by
  let z : State (.vec d) (sideCtl E) :=
    (((fun _ => false,none),digit E 0),fun _ => ⟨[],[]⟩)
  refine ⟨.vec d,sideCtl E,inferInstance,z,
    lift (pickSide j i d) (CLens.snd Q _) (sideCode E js D r),K,?_⟩
  intro y hy
  obtain ⟨b,c,hx,ht,g⟩ := run y hy
  let s := join (partialMarks (q y) (xs y) (e y) is) z
  let t := sideEnd E b js c (e y i)
  refine ⟨(t.1,t.2.2.1),_,ht,?_⟩
  have p := lift_pure (pickSide j i d) (CLens.snd Q _) s.1 s.2 g
  have eq : (fun v => if v = j then (⟨xs y j,[]⟩ : Head) else ⟨xs y v,[]⟩) =
      fun v => (⟨xs y v,[]⟩ : Head) := by
    funext v; split <;> simp_all
  simp only [emb,pickSide,Lens.comp,sideOrder,Lens.prod,atHead,Lens.id,CLens.snd,
    sideStart,sideEnd,s,join,partialMarks,← hx,eq] at p
  convert p using 1
  · rfl
  all_goals
    refine Prod.ext rfl (Prod.ext (Prod.ext rfl ?_) rfl)
    funext v
    by_cases hv : v = i
    · subst v; simp [partialMarks,join,hi]
    · simp [partialMarks,join,hv]

theorem all_marks (hl : ∀ y, 1 ≤ L y)
    (slot : ∀ (i : Fin k) (is : List (Fin k)), i ∉ is → ∀ y, P y →
      Builds (fun u => P u ∧ q u = q y) L
        (fun u => partialMarks (q u) (xs u) (e u) is)
        (fun u => partialMarks (q u) (xs u) (e u) (i::is)))
    (is : List (Fin k)) (hn : is.Nodup) :
    Builds P L (fun y => partialMarks (q y) (xs y) (e y) [])
      (fun y => partialMarks (q y) (xs y) (e y) is) := by
  induction is with
  | nil => exact basic .skip 0 (fun _ _ => ⟨0,Nat.zero_le _,fun _ => .skip⟩)
  | cons i is ih =>
    obtain ⟨hi,h⟩ := List.nodup_cons.mp hn
    exact seq (ih h) (specialize hl (slot i is hi))

end Assembly

/-! ## Compile the per-key measurements -/

namespace Assembly

open Prepare

variable {ι : Type} {a : ℕ}

def Available (E : Matrix (Fin a) (Fin m) ℤ) (b : Fin a → ℤ) (w : Entry) (v : ℕ) :=
  ∃ (js : Fin w.dim → Fin (WW E)) (c : Cell (WW E)),
    (∀ i, (js i).val = w.width i) ∧
    MultiTape.Pure (sideCode E js w.den w.residue)
      (sideStart E b w.dim) (sideEnd E b js c v) (sideTicks E w.dim (stdOut E b).length v)

theorem available (E : Matrix (Fin a) (Fin m) ℤ) (b : Fin a → ℤ) (sel : Selector m)
    (p : Pair m) (hp : p.1 ∈ stdFairBoxes E b) :
    Available E b (entry sel p) (boxLen p.row.box) :=
  actual_side E b p hp

theorem side_bound (E : Matrix (Fin a) (Fin m) ℤ) (D v l L C : ℕ)
    (hl : l ≤ C*L) (hv : v ≤ D*l) (hL : 1 ≤ L) :
    sideTicks E D l v ≤ sideTicks E D C (D*C) * L := by
  have a := Nat.mul_le_mul_left (WW E+2) hl
  have b := Nat.mul_le_mul_left D (show 4*l+4 ≤ 4*(C*L)+4*L by omega)
  have c := hv.trans (Nat.mul_le_mul_left D hl)
  unfold sideTicks
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at a ⊢
  omega

theorem compile_marks (E : Fin n → Matrix (Fin a) (Fin m) ℤ)
    (q : ι → Q) (xs : ι → Fin n → List Bool) (ps : ι → List (Pair m))
    (sel : Selector m) (slots : Q → List Entry) (src : Q → Assignment n k)
    (L : ι → ℕ) (C : ℕ) (pos : ∀ y, 1 ≤ L y)
    (len : ∀ y p, p ∈ ps y → p.1.cs.length ≤ C*L y)
    (order : ∀ y, slots (q y) = (ps y).map (entry sel))
    (origin : ∀ y (i : Fin k) p, (ps y)[i.val]? = some p →
      ∃ j b, src (q y) i = some j ∧ xs y j = Arithmetic.rest (stdOut (E j) b) [] ∧
        p.1 ∈ stdFairBoxes (E j) b) :
    Builds (fun _ => True) L
      (fun y => partialMarks (q y) (xs y) (filled (ps y)) ([] : List (Fin k)))
      (fun y => partialMarks (q y) (xs y) (filled (ps y)) (List.finRange k)) := by
  apply all_marks _ _ _ pos _ _ (List.nodup_finRange k)
  intro i is hi y _
  have same (u : ι) (h : q u = q y) :
      ((ps u)[i.val]?).map (entry sel) = ((ps y)[i.val]?).map (entry sel) := by
    rw [← List.getElem?_map,← List.getElem?_map,← order,← order,h]
  cases hpy : (ps y)[i.val]? with
  | none =>
    apply basic .skip 0
    rintro u ⟨_,h⟩
    have hn : (ps u)[i.val]? = none := by
      have g := same u h
      rw [hpy] at g
      simpa using g
    have hz : filled (ps u) i = 0 := by
      simp [filled,not_lt.mpr (List.getElem?_eq_none_iff.mp hn)]
    have he : partialMarks (q u) (xs u) (filled (ps u)) (i::is) =
        partialMarks (q u) (xs u) (filled (ps u)) is := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext v
      by_cases hv : v = i
      · subst v; simp [partialMarks,hz,marks]
      · simp [partialMarks,hv]
    rw [he]
    exact ⟨0,Nat.zero_le _,fun _ => .skip⟩
  | some p =>
    obtain ⟨j,b,hj,_,hp⟩ := origin y i p hpy
    let w := entry sel p
    obtain ⟨js,_,hjw,_⟩ := available (E j) b sel p hp
    apply add_side q xs _ i is hi j (E j) js w.den w.residue (sideTicks (E j) w.dim C (w.dim*C))
    rintro u ⟨_,h⟩
    have g := same u h
    rw [hpy] at g
    cases hpu : (ps u)[i.val]? with
    | none => simp [hpu] at g
    | some v =>
      rw [hpu] at g
      have ew : entry sel v = w := Option.some.inj g
      obtain ⟨j',b',hj',hx,hv⟩ := origin u i v hpu
      rw [h,hj] at hj'
      cases Option.some.inj hj'
      have eq : filled (ps u) i = boxLen v.row.box := by
        obtain ⟨hlt,eq⟩ := List.getElem?_eq_some_iff.mp hpu
        simp [filled,hlt,widths,eq]
      have av := available (E j) b' sel v hv
      have le : boxLen v.row.box ≤ (entry sel v).dim * v.1.cs.length :=
        boxLen_rect_le v.1 v.2
      rw [ew] at av le
      obtain ⟨js',c,hjs',p'⟩ := av
      have ej : js' = js := funext fun t => Fin.ext ((hjs' t).trans (hjw t).symm)
      rw [ej] at p'
      have hlen := len u v (List.mem_of_getElem? hpu)
      have el : v.1.cs.length = (stdOut (E j) b').length := by
        obtain ⟨_,_,_,_,_,he⟩ := mem_stdFairBoxes (E j) hv
        rw [he]; rfl
      rw [el] at le hlen
      rw [eq]
      exact ⟨b',c,hx,side_bound _ _ _ _ _ _ hlen le (pos u),p'⟩

end Assembly

namespace Assembly

variable {a : ℕ}

def Origin (E : Fin n → Matrix (Fin a) (Fin m) ℤ) (x : Fin n → List Bool)
    (j : Fin n) (p : Pair m) :=
  ∃ b, x j = Arithmetic.rest (stdOut (E j) b) [] ∧ p.1 ∈ stdFairBoxes (E j) b

theorem lookup_origin (E : Fin n → Matrix (Fin a) (Fin m) ℤ) (x : Fin n → List Bool)
    (is : List (Fin n)) (ps : List (Pair m)) (h : List.Forall₂ (Origin E x) is ps)
    (i : Fin k) (p : Pair m) (hp : ps[i.val]? = some p) :
    ∃ j b, sources is i = some j ∧ x j = Arithmetic.rest (stdOut (E j) b) [] ∧
      p.1 ∈ stdFairBoxes (E j) b := by
  obtain ⟨hlt,rfl⟩ := List.getElem?_eq_some_iff.mp hp
  have ha : i.val < is.length := by rw [h.length_eq]; exact hlt
  obtain ⟨b,hx,hp⟩ := h.get ha hlt
  exact ⟨_,b,List.getElem?_eq_getElem ha,hx,hp⟩

theorem join_origins {α β γ : Type} (r : α → β → Prop) (xs : List γ)
    (f : γ → List α) (g : γ → List β)
    (h : ∀ i ∈ xs, List.Forall₂ r (f i) (g i)) :
    List.Forall₂ r (xs.flatMap f) (xs.flatMap g) := by
  have app {a b c d} (x : List.Forall₂ r a b) (y : List.Forall₂ r c d) :
      List.Forall₂ r (a++c) (b++d) := by
    induction x with
    | nil => exact y
    | cons h _ ih => exact .cons h ih
  induction xs with
  | nil => exact .nil
  | cons i xs ih =>
    exact app (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem repeat_origins {α β : Type} (r : α → β → Prop) (x : α) (ys : List β)
    (h : ∀ y ∈ ys, r x y) :
    List.Forall₂ r (List.replicate ys.length x) ys := by
  induction ys with
  | nil => exact .nil
  | cons y ys ih =>
    rw [List.length_cons,List.replicate_succ]
    exact .cons (h y (by simp)) (ih (fun z hz => h z (by simp [hz])))

theorem pair_flat {ι : Type} (is : List ι) (f : ι → List (FairBox m)) :
    pairsOf (is.flatMap f) = is.flatMap fun i => pairsOf (f i) := by
  simp [pairsOf,List.flatMap_assoc]

variable {l : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)
  (b : Fin k → ℤ) (h : Fin l → ℤ)
  (E : Fin n → Matrix (Fin (k+l+m+m)) (Fin (m+m+m+l)) ℤ) (x : Fin n → List Bool)

theorem sign_origins (src : (Fin m → Bool) → Fin n)
    (he : ∀ σ, E (src σ) = signMat A H σ)
    (hx : ∀ σ, trivialBranch A H σ = true →
      x (src σ) = Arithmetic.rest (stdOut (signMat A H σ) (signRhs b h σ)) []) :
    List.Forall₂ (Origin E x) (signSources A H src (signState A H b h))
      (pairsOf (signedFairBoxes A H b h)) := by
  rw [signSources,signedFairBoxes,pair_flat]
  apply join_origins
  intro σ _
  unfold signState branchFairBoxes
  split
  · rename_i ht
    rw [directory_eq _ _ (by unfold Stable; intros; rfl),List.length_map]
    apply repeat_origins
    intro p hp
    unfold Origin
    rw [he]
    exact ⟨signRhs b h σ,hx σ ht,mem_pairsOf hp⟩
  · exact .nil

variable {ι : Type} (D : ι → Matrix (Fin l) (Fin m) ℤ) (is : List ι)

theorem piece_origins (rhs : ι → Fin l → ℤ)
    (src : ι → (Fin m → Bool) → Fin n)
    (he : ∀ i ∈ is, ∀ σ, E (src i σ) = signMat A (D i) σ)
    (hx : ∀ i ∈ is, ∀ σ, trivialBranch A (D i) σ = true →
      x (src i σ) = Arithmetic.rest (stdOut (signMat A (D i) σ) (signRhs b (rhs i) σ)) []) :
    List.Forall₂ (Origin E x)
      (pieceSources A D is src (fun i => signState A (D i) b (rhs i)))
      (pairsOf (is.flatMap fun i => signedFairBoxes A (D i) b (rhs i))) := by
  rw [pieceSources,pair_flat]
  exact join_origins _ _ _ _ (fun i hi => sign_origins _ _ _ _ _ _ _ (he i hi) (hx i hi))

end Assembly

namespace Assembly

open Prepare

variable {a : ℕ} {ι : Type} (L : ι → ℕ) (xs : ι → Fin n → List Bool)

def blankMarks (k : ℕ) (q : Q) (x : Fin n → List Bool) :=
  partialMarks (k := k) q x (fun _ => 0) []

theorem read_one (k : ℕ) (E : Matrix (Fin a) (Fin m) ℤ) (j : Fin n)
    (q : ι → Q) (set : Q → Memory E → Q)
    (b : ι → Fin a → ℤ) (hx : ∀ y, xs y j = Arithmetic.rest (stdOut E (b y)) [])
    (pos : ∀ y, 1 ≤ L y) (C : ℕ) (hl : ∀ y, (stdOut E (b y)).length ≤ C * L y) :
    Builds (fun _ => True) L (fun y => blankMarks k (q y) (xs y))
      (fun y => blankMarks k (set (q y) (signature E (b y))) (xs y)) := by
  let D := Bank.pair (storage n k) (.vec 0)
  let z : State (.vec 0) (Reader E) := ((fun _ => false,none),fun _ => ⟨[],[]⟩)
  let lens : Lens (area 0) D 1 :=
    ((atHead j).comp (Lens.fst _ _)).prod (Lens.id _)
  let step : MultiTape.Code D 1 (Q × Reader E) :=
    .step fun r _ => ((set r.1 r.2.2,r.2),bconst .stay D)
  refine ⟨.vec 0,Reader E,inferInstance,z,
    .seq (lift lens (CLens.snd _ _) (inspectTape E (fun i => Fin.elim0 i))) step,
    2*((WW E+2)*C+1)+1,?_⟩
  intro y _
  obtain ⟨c,g⟩ := inspect_exec E (fun i : Fin 0 => Fin.elim0 i) (fun _ => false) (b y)
  let v : State (.vec 0) (Reader E) := ((c,signature E (b y)),fun _ => ⟨[],[]⟩)
  let s := blankMarks k (q y) (xs y)
  have h := lift_pure lens (CLens.snd Q _) (join s z).1 (join s z).2 g
  have eq : (fun u => if u = j then (⟨xs y j,[]⟩ : Head) else ⟨xs y u,[]⟩) =
      fun u => (⟨xs y u,[]⟩ : Head) := by
    funext u; split
    · subst u; rfl
    · rfl
  have ee : (fun i : Fin 0 => (⟨[],(track (Fin.elim0 i) (stdOut E (b y))).reverse⟩ : Head)) =
      fun _ => (⟨[],[]⟩ : Head) := by funext i; exact Fin.elim0 i
  simp only [emb,lens,Lens.prod,Lens.comp,Lens.fst,atHead,Lens.id,CLens.snd,s,join,
    blankMarks,partialMarks,← hx,eq,ee] at h
  refine ⟨v,2*((WW E+2)*(stdOut E (b y)).length+1)+1,?_,?_⟩
  · have he := Nat.mul_le_mul_left (WW E+2) (hl y)
    have := pos y
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at he ⊢
    omega
  · refine MultiTape.Pure.seq (t := join s v) ?_ ?_
    · exact h
    · intro ω
      have e : Exec step (join s v) ω _ 0 1 := Exec.step
      convert e using 1
      simp only [update,move_stay]
      rfl

end Assembly

namespace Assembly

variable {a : ℕ} {ι I : Type} [Fintype I] (E : I → Matrix (Fin a) (Fin m) ℤ)
  (b : ι → I → Fin a → ℤ) (on : I → Bool)

abbrev Memories := (j : I) → Memory (E j)

noncomputable def memories (y : ι) : Memories E :=
  fun i => if on i then signature (E i) (b y i) else none

theorem read_all (k : ℕ) (L : ι → ℕ) (xs : ι → Fin n → List Bool) (src : I → Fin n)
    (hx : ∀ y i, on i = true → xs y (src i) = Arithmetic.rest (stdOut (E i) (b y i)) [])
    (pos : ∀ y, 1 ≤ L y) (C : ℕ)
    (hl : ∀ y i, on i = true → (stdOut (E i) (b y i)).length ≤ C * L y) :
    Builds (fun _ => True) L
      (fun y => blankMarks k (fun i : I => (none : Memory (E i))) (xs y))
      (fun y => blankMarks k (memories E b on y) (xs y)) := by
  classical
  let partialM (is : List I) (y : ι) : Memories E :=
    fun i => if i ∈ is then memories E b on y i else none
  suffices h : ∀ is, Builds (fun _ => True) L
      (fun y => blankMarks k (fun i : I => (none : Memory (E i))) (xs y))
      (fun y => blankMarks k (partialM is y) (xs y)) by
    simpa [partialM] using h Finset.univ.toList
  intro is
  induction is with
  | nil =>
    simp only [partialM,List.not_mem_nil,↓reduceIte]
    exact basic .skip 0 (fun _ _ => ⟨0,Nat.zero_le _,fun _ => .skip⟩)
  | cons i is ih =>
    cases h : on i with
    | false =>
      have e : partialM (i::is) = partialM is := by
        funext y j
        by_cases hj : j = i
        · subst j; simp [partialM,memories,h]
        · simp [partialM,hj]
      rw [e]; exact ih
    | true =>
      have e : partialM (i::is) = fun y =>
          Function.update (partialM is y) i (signature (E i) (b y i)) := by
        funext y j
        by_cases hj : j = i
        · subst j; simp [partialM,memories,h]
        · simp [partialM,hj]
      rw [e]
      exact seq ih (read_one L xs k (E i) (src i) (partialM is)
        (fun q z => Function.update q i z) (fun y => b y i) (fun y => hx y i h)
        pos C (fun y => hl y i h))

end Assembly

/-! ## Assemble the finite directory from the source tapes -/

namespace Assembly

variable {ι I : Type} [Fintype I] {l : ℕ}

def Assembled (k : ℕ) (L : ι → ℕ) (xs : ι → Fin n → List Bool)
    (ps : ι → List (Pair m)) (sel : Selector m) : Prop :=
  ∃ (R : Type) (_ : Finite R) (r : R) (q : ι → R)
    (slots : R → List Entry) (src : R → Assignment n k),
    (∀ y, slots (q y) = (ps y).map (entry sel)) ∧
    (∀ y, fromSources (xs y) (ps y) (src (q y))) ∧
    Builds (fun _ => True) L (fun y => blankMarks k r (xs y))
      (fun y => partialMarks (q y) (xs y) (filled (ps y)) (List.finRange k))

noncomputable section

variable (A : Matrix (Fin k) (Fin m) ℤ) (H : I → Matrix (Fin l) (Fin m) ℤ)
  (is : List I) (b : ι → Fin k → ℤ) (h : ι → I → Fin l → ℤ)
  (sel : Selector (m+m+m+l))

def family (y : ι) :=
  pairsOf (is.flatMap fun i => signedFairBoxes A (H i) (b y) (h y i))

def matrices (j : I × (Fin m → Bool)) := signMat A (H j.1) j.2

def enabled (j : I × (Fin m → Bool)) : Bool :=
  decide (j.1 ∈ is) && trivialBranch A (H j.1) j.2

def rhs (y : ι) (j : I × (Fin m → Bool)) := signRhs (b y) (h y j.1) j.2

def unpack (z : Memories (matrices A H)) (i : I) : SignMemory A (H i) :=
  fun σ => z (i,σ)

omit [Fintype I] in
theorem unpack_eq (y : ι) (i : I) (hi : i ∈ is) :
    unpack A H (memories (matrices A H) (rhs b h) (enabled A H is) y) i =
      signState A (H i) (b y) (h y i) := by
  funext σ
  simp only [unpack,memories,enabled,hi,decide_true,Bool.true_and,matrices,rhs,signState]
  rfl

theorem assemble (hs : Stable sel) (K : ℕ)
    (L : ι → ℕ) (pos : ∀ y, 1 ≤ L y) (xs : ι → Fin n → List Bool)
    (src : I → (Fin m → Bool) → Fin n)
    (E : Fin n → Matrix (Fin (k+l+m+m)) (Fin (m+m+m+l)) ℤ)
    (he : ∀ i ∈ is, ∀ σ, E (src i σ) = signMat A (H i) σ)
    (hx : ∀ y i, i ∈ is → ∀ σ, trivialBranch A (H i) σ = true →
      xs y (src i σ) = Arithmetic.rest (stdOut (signMat A (H i) σ) (signRhs (b y) (h y i) σ)) [])
    (C : ℕ)
    (hl : ∀ y i, i ∈ is → ∀ σ, trivialBranch A (H i) σ = true →
      (stdOut (signMat A (H i) σ) (signRhs (b y) (h y i) σ)).length ≤ C * L y) :
    Assembled K L xs (family A H is b h) sel := by
  let R := Memories (matrices A H)
  let q := memories (matrices A H) (rhs b h) (enabled A H is)
  let slots (z : R) := pieceDirectory A H is sel (unpack A H z)
  let ids (z : R) := pieceSources A H is src (unpack A H z)
  let full (y : ι) := fun i => signState A (H i) (b y) (h y i)
  have order (y : ι) : slots (q y) = (family A H is b h y).map (entry sel) := by
    rw [family,← piece_directory A (b y) H is sel hs]
    apply List.flatMap_congr
    intro i hi
    rw [show unpack A H (q y) i = _ from unpack_eq A H is b h y i hi]
  have eq (y : ι) : ids (q y) = pieceSources A H is src (full y) := by
    apply List.flatMap_congr
    intro i hi
    rw [show unpack A H (q y) i = _ from unpack_eq A H is b h y i hi]
  refine ⟨R,inferInstance,fun _ => none,q,slots,fun z => sources (ids z),order,?_,?_⟩
  · intro y
    simp only [eq]
    exact sources_ok _ _ _ (piece_sources A (b y) H is (h y) src (xs y) (hx y))
  · refine seq (read_all (matrices A H) (rhs b h) (enabled A H is) K L xs
      (fun j => src j.1 j.2) ?_ pos C ?_) ?_
    · rintro y ⟨i,σ⟩ ht
      simp [enabled] at ht
      exact hx y i ht.1 σ ht.2
    · rintro y ⟨i,σ⟩ ht
      simp [enabled] at ht
      exact hl y i ht.1 σ ht.2
    · have len (y : ι) (p : Pair (m+m+m+l)) (hp : p ∈ family A H is b h y) :
          p.1.cs.length ≤ C * L y := by
        obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp (mem_pairsOf hp)
        obtain ⟨σ,_,hm⟩ := List.mem_flatMap.mp hm
        unfold branchFairBoxes at hm
        split at hm
        · rename_i ht
          obtain ⟨_,_,_,_,_,e⟩ := mem_stdFairBoxes _ hm
          rw [e]
          exact hl y i hi σ ht
        · contradiction
      have g := compile_marks E q xs (family A H is b h) sel slots
        (fun z => sources (k := K) (ids z)) L C pos len order (by
          intro y i p hp
          rw [eq]
          exact lookup_origin E (xs y) _ _ (piece_origins A (b y) E (xs y) H is
            (h y) src he (hx y)) i p hp)
      simpa only [blankMarks,partialMarks,List.not_mem_nil,↓reduceIte] using g

end
end Assembly

namespace Assembly

noncomputable section

def zeroCtl : Ctl := ⟨false,false,false,false,false,false,false⟩

def raw (k : ℕ) (cs : List Prg) (x : Fin n → List Bool) (o : List Bool) :
    State (combined n k) (Controls n k cs) :=
  initial x (fun _ => none) ([] : List (Pair 0)) (fun _ => 0) (emptyReg 0)
    ⟨[],[]⟩ o zeroCtl

def boundCount (k s : ℕ) : Count k := ⟨min s k,by omega⟩

def install {R U : Type} [Finite R] [Finite U] {D : Bank} (cs : List Prg)
    (slots : R → List Entry) (src : R → Assignment n k) :
    MultiTape.Code (.pair (combined n k) D) 1 (Controls n k cs × R × U) :=
  .step fun q _ =>
    let z := q.2.1
    ((⟨src z,tableTag cs (slots z),emptyReg (boundCount k (slots z).length),zeroCtl⟩,q.2),
      bconst .stay _)

variable {ι : Type} {xs : ι → Fin n → List Bool} {L : ι → ℕ}
  {ps : ι → List (Pair m)} {sel : Selector m}

def loaded (cs : List Prg) (x : Fin n → List Bool) (f : Assignment n k)
    (ys : List (Pair m)) (sel : Selector m) (cap : ys.length ≤ k) (o : List Bool) :=
  initial x f ys (tableTag cs (ys.map (entry sel))) (emptyReg (countOf ys cap))
    ⟨[],[]⟩ o zeroCtl

theorem loader (ha : Assembled k L xs ps sel) (pos : ∀ i, 1 ≤ L i)
    (cap : ∀ i, (ps i).length ≤ k) (cs : List Prg) :
    ∃ f : ι → Assignment n k, (∀ i, fromSources (xs i) (ps i) (f i)) ∧
      Builds (fun _ : ι × List Bool => True) (fun p => L p.1)
        (fun p => raw k cs (xs p.1) p.2)
        (fun p => loaded cs (xs p.1) (f p.1) (ps p.1) sel (cap p.1) p.2) := by
  obtain ⟨R,hR,r,q,slots,src,order,orig,D,U,hU,z,c,C,g⟩ := ha
  let w : State D (R × U) := ((r,z.1),z.2)
  let lens : Lens (.pair (storage n k) D) (.pair (combined n k) D) 1 :=
    (Lens.fst _ _).prod (Lens.id _)
  refine ⟨fun i => src (q i),orig,D,R × U,inferInstance,w,
    .seq (lift lens (CLens.snd _ _) c) (install cs slots src),C+1,?_⟩
  rintro ⟨i,o⟩ _
  obtain ⟨v,t,ht,h⟩ := g i trivial
  let s := join (raw k cs (xs i) o) w
  have a := lift_pure lens (CLens.snd (Controls n k cs) _) s.1 s.2 h
  let w' : State D (R × U) := ((q i,v.1),v.2)
  refine ⟨w',t+1,by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_le_add ht (pos i),?_⟩
  have hc : boundCount k (slots (q i)).length = countOf (ps i) (cap i) := by
    apply Fin.ext
    simp [boundCount,order,countOf,min_eq_left (cap i)]
  let b := emb lens (CLens.snd (Controls n k cs) (R × U)) s.1 s.2
    (join (partialMarks (q i) (xs i) (filled (ps i)) (List.finRange k)) v)
  refine MultiTape.Pure.seq (t := b) ?_ ?_
  · have eq : (fun j : Fin k => (⟨[],marks (filled ([] : List (Pair 0)) j)⟩ : Head)) =
        fun _ => (⟨[],[]⟩ : Head) := by funext j; simp [filled,marks]
    simp only [s,raw,initial,surround,join,blankMarks,partialMarks,eq,
      List.not_mem_nil,↓reduceIte] at a ⊢
    exact a
  · intro ω
    have hstep : Exec (install (D := D) (U := U) cs slots src) b ω _ 0 1 := Exec.step
    convert hstep using 1
    simp only [update,move_stay]
    simp only [b,emb,lens,Lens.prod,Lens.fst,Lens.id,CLens.snd,join,
      partialMarks,List.mem_finRange,↓reduceIte,hc]
    rw [order]
    rfl

end
end Assembly

/-! ## From source stacks to a sample -/

namespace Assembly
noncomputable section

variable {ι : Type} {xs : ι → Fin n → List Bool} {L : ι → ℕ}
  {ps : ι → List (Pair m)} {sel : Selector m} {N : ℕ}

variable {cs : List Prg}

def okay (s : State (combined n k) (Controls n k cs)) : Bool := s.1.2.2.2.bit

def outputTape (s : State (combined n k) (Controls n k cs)) : Head :=
  s.2.2.2.2.2.2

def Complete (k : ℕ) (cs : List Prg) (xs : ι → Fin n → List Bool)
    (ps : ι → List (Pair m)) (L X : ι → ℕ) (run : ι → Execution (Fin N → ℤ)) :=
  ∃ (D : Bank) (U : Type) (_ : Finite U) (z : State D U)
    (c : MultiTape.Code (.pair (combined n k) D) 1 (Controls n k cs × U)) (K : ℕ),
    ∀ i o ω,
      ((ps i).length = 0 →
        ∃ z' s b, b ≤ K * L i + 1 ∧ okay (cs := cs) s = false ∧
          outputTape s = ⟨o,[]⟩ ∧ Exec c (join (raw k cs (xs i) o) z) ω (join s z') 0 b) ∧
      (∀ y, (run i).sample ω = some y →
        ∃ z' s, ∃ u b : ℕ, (u : ℝ≥0∞) = (run i).bitsRead ω ∧
          (b : ℝ≥0∞) ≤ (K * L i + 1 : ℕ) +
            tickBudget n k cs (X i) (payLen (rowsOf (ps i))) ((run i).sampleCost ω) ∧
          okay (cs := cs) s = true ∧ outputTape s = ⟨(ordTuple y).reverse ++ o,[]⟩ ∧
          Exec c (join (raw k cs (xs i) o) z) ω (join s z') u b)

theorem complete (ha : Assembled k L xs ps sel) (pos : ∀ i, 1 ≤ L i)
    (run : ι → Execution (Fin N → ℤ)) (real : ∀ i, Realizes k cs (ps i) sel (run i))
    (nonempty : ∀ i ω y, (run i).sample ω = some y → (ps i).length ≠ 0)
    (X : ι → ℕ) (hl : ∀ i j, (xs i j).length ≤ X i) :
    Complete k cs xs ps L X run := by
  have cap (i : ι) : (ps i).length ≤ k := by obtain ⟨h,_⟩ := real i; exact h
  obtain ⟨f,hf,D,U,hU,z,c,K,h⟩ := loader ha pos cap cs
  let next := lift (Lens.fst (combined n k) D) (CLens.fst (Controls n k cs) U)
    (combinedCode n k cs)
  refine ⟨D,U,hU,z,.seq c (.branch (fun q _ => decide (q.1.2.2.1.1.val = 0)) .skip next),K,?_⟩
  intro i o ω
  obtain ⟨z',b,hb,g⟩ := h (i,o) trivial
  change b ≤ K * L i at hb
  let s := loaded cs (xs i) (f i) (ps i) sel (cap i) o
  change MultiTape.Pure c (join (raw k cs (xs i) o) z) (join s z') b at g
  have eq : (join s z').1.1.2.2.1.1.val = (ps i).length := rfl
  constructor
  · intro he
    refine ⟨z',s,b+1,by omega,rfl,rfl,Exec.seq (m := 0) (g ω) (Exec.branch (c := 0) ?_)⟩
    rw [eq,he]
    exact .skip
  · intro y hy
    have hn := nonempty i ω y hy
    obtain ⟨cap',tag,htag,a⟩ := combined_runs (real i) (xs i) (f i) (hf i) (X i) (hl i)
    subst tag
    obtain ⟨q',r',u,t,_,hr,hu,ht,p⟩ := a ⟨[],[]⟩ o zeroCtl rfl ω y hy
    let v := surround (xs i) (f i) (ps i)
      (stage (tableTag cs ((ps i).map (entry sel))) (ps i) q' ⟨[],[]⟩
        ((ordTuple y).reverse ++ o) r')
    refine ⟨z',v,u,b+(t+1),hu,?_,hr,rfl,?_⟩
    · rw [show b+(t+1) = b+1+t by omega,Nat.cast_add]
      exact add_le_add (Nat.cast_le.mpr (by omega)) ht
    · rw [← Nat.zero_add u]
      refine Exec.seq (g ω) (Exec.branch ?_)
      rw [eq,decide_eq_false hn,show shiftBits 0 ω = ω by funext j; simp [shiftBits]]
      exact lift_exec (Lens.fst _ _) (CLens.fst _ _) (join s z').1 (join s z').2 p

end
end Assembly

namespace Assembly

noncomputable section

variable {l : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)
  (b : Fin k → ℤ) (h : Fin l → ℤ) (N p : ℕ) (q : QF) (φ : Formula)

theorem sign_length (σ : Fin m → Bool) :
    (stdOut (signMat A H σ) (signRhs b h σ)).length ≤
      signedTapeConst A H * inputLen (Fin.append b h) := by
  calc
    _ ≤ stdTapeConst (signMat A H σ) * inputLen (signRhs b h σ) := by
      rw [length_stdOut]
      have := one_le_inputLen (signRhs b h σ)
      unfold stdTapeConst
      nlinarith
    _ ≤ (∑ τ, stdTapeConst (signMat A H τ)) * ((1+3*m) * inputLen (Fin.append b h)) :=
      Nat.mul_le_mul (Ingredients.le_sum_univ (fun τ => stdTapeConst (signMat A H τ)) σ)
        (inputLen_signRhs_le b h σ)
    _ = _ := by unfold signedTapeConst; ring

theorem piece_length (t : Fin p → ℤ) (θ : Truth q) (σ : Fin (nv N p q) → Bool) :
    (stdOut (signMat (wA N p q) (wH N p q θ.1) σ) (signRhs (wb q t) (wh q θ) σ)).length ≤
      presTapeConst N p q * inputLen t := by
  refine (sign_length _ _ _ _ _).trans ?_
  have u := Nat.mul_le_mul
    (Ingredients.le_sum_univ (fun θ' : Truth q => signedTapeConst (wA N p q) (wH N p q θ'.1)) θ)
    (inputLen_wInput_le q t θ)
  exact u.trans_eq (by unfold presTapeConst; ring)

abbrev Inputs (k l : ℕ) := (Fin k → ℤ) × (Fin l → ℤ)

def signLen (y : Inputs k l) := inputLen (Fin.append y.1 y.2)

theorem sample_nonempty (f : (Fin m → ℕ) → Fin N → ℤ) (inf : Bool) (cost : ℕ)
    (boxes : List (FairBox m)) (sel : Selector m) (ω : Stream) (y : Fin N → ℤ)
    (hy : (outMergedExec f inf cost boxes sel).sample ω = some y) :
    (pairsOf boxes).length ≠ 0 := by
  intro h0
  unfold outMergedExec at hy
  split_ifs at hy
  simp only [Execution.ofTrial,mapTrial_output,List.length_eq_zero_iff.mp h0] at hy
  have e : (outT [] sel).output ω = none := by
    rw [Trial.output_eq_none_iff]
    intro i
    simp [Trial.Fails,outT_result,resetT]
  simp [e] at hy

theorem signed_complete (xs : Inputs k l → Fin n → List Bool)
    (src : (Fin m → Bool) → Fin n) (hs : Function.Injective src)
    (hx : ∀ y σ, trivialBranch A H σ = true →
      xs y (src σ) = Arithmetic.rest (stdOut (signMat A H σ) (signRhs y.1 y.2 σ)) [])
    (C : ℕ) (hl : ∀ y j, (xs y j).length ≤ C * signLen y) :
    Complete (signedCapacity A H) (signsTable A H signedSel) xs
      (fun y => pairsOf (signedFairBoxes A H y.1 y.2)) signLen
      (fun y => C * signLen y) (outSignedExec A H) := by
  let E := fun j => signMat A H (Function.invFun src j)
  have g := assemble A (fun _ : Unit => H) [()] (fun y : Inputs k l => y.1)
    (fun y _ => y.2) signedSel (by unfold Stable; intros; rfl) (signedCapacity A H)
    signLen (fun y => one_le_inputLen _) xs (fun _ => src) E
    (by intros; unfold E; rw [Function.leftInverse_invFun hs _]) (fun y _ _ => hx y)
    (signedTapeConst A H) (fun y _ _ σ _ => sign_length A H y.1 y.2 σ)
  unfold family at g
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at g
  exact complete g (fun _ => one_le_inputLen _) _ (fun y => signed_runs A H y.1 y.2)
    (fun _ => sample_nonempty _ _ _ _ _ _) _ hl

theorem pres_complete (xs : (Fin p → ℤ) → Fin n → List Bool)
    (src : Truth φ.qe × (Fin (nv N p φ.qe) → Bool) → Fin n)
    (hs : Function.Injective src)
    (hx : ∀ t θ, θ ∈ acceptList φ.qe → ∀ σ,
      trivialBranch (wA N p φ.qe) (wH N p φ.qe θ.1) σ = true →
      xs t (src (θ,σ)) = Arithmetic.rest (stdOut (signMat (wA N p φ.qe)
        (wH N p φ.qe θ.1) σ) (signRhs (wb φ.qe t) (wh φ.qe θ) σ)) [])
    (C : ℕ) (hl : ∀ t j, (xs t j).length ≤ C * inputLen t) :
    Complete (presCapacity N p φ.qe) (piecesTable N p φ.qe) xs
      (fun t => pairsOf (presFairBoxes N p φ.qe t)) inputLen
      (fun t => C * inputLen t) (outPresExec N p φ) := by
  let E := fun j => signMat (wA N p φ.qe)
    (wH N p φ.qe (Function.invFun src j).1.1) (Function.invFun src j).2
  have g := assemble (wA N p φ.qe) (fun θ : Truth φ.qe => wH N p φ.qe θ.1)
    (acceptList φ.qe) (fun t : Fin p → ℤ => wb φ.qe t) (fun _ => wh φ.qe)
    (presSel N p φ.qe) (by unfold Stable; intros; rfl) (presCapacity N p φ.qe)
    inputLen one_le_inputLen xs (fun θ σ => src (θ,σ)) E
    (by intros; unfold E; rw [Function.leftInverse_invFun hs _]) hx
    (presTapeConst N p φ.qe) (fun t θ _ σ _ => piece_length N p φ.qe t θ σ)
  exact complete g one_le_inputLen _ (pres_runs N p φ)
    (fun _ => sample_nonempty _ _ _ _ _ _) _ hl

end
end Assembly

/-! ## Expected bit time for the full bank -/

namespace Assembly
noncomputable section

variable {ι : Type} {xs : ι → Fin n → List Bool} {L : ι → ℕ}
  {ps : ι → List (Pair m)} {N : ℕ} {cs : List Prg}

def Linear (k : ℕ) (cs : List Prg) (xs : ι → Fin n → List Bool)
    (F : ι → Set (Fin N → ℤ)) (L : ι → ℕ) (run : ι → Execution (Fin N → ℤ)) :=
  ∃ (D : Bank) (U : Type) (_ : Finite U) (z : State D U)
    (c : MultiTape.Code (.pair (combined n k) D) 1 (Controls n k cs × U))
    (budget : ι → Stream → ℝ≥0∞) (K : ℕ),
    ∀ i, (F i).Finite → (F i).Nonempty →
      (∫⁻ ω, budget i ω ∂fairBits) ≤ (K * L i : ℕ) ∧
      UniformOutput fairBits (run i).sample (F i) ∧
      ∀ᵐ ω ∂fairBits, ∀ o : List Bool, ∃ y z' s, ∃ u t : ℕ, (run i).sample ω = some y ∧
        (u : ℝ≥0∞) = (run i).bitsRead ω ∧ (t : ℝ≥0∞) ≤ budget i ω ∧
        okay (cs := cs) s = true ∧ outputTape s = ⟨(ordTuple y).reverse ++ o,[]⟩ ∧
        MultiTape.Runs c (join (raw k cs (xs i) o) z) ω (join s z') u t

theorem linear {F : ι → Set (Fin N → ℤ)} {run : ι → Execution (Fin N → ℤ)}
    (spec : SamplerSpec F L run) (pos : ∀ i, 1 ≤ L i) (C B : ℕ)
    (hm : ∀ i, payLen (rowsOf (ps i)) ≤ B*L i)
    (h : Complete k cs xs ps L (fun i => C*L i) run) :
    Linear k cs xs F L run := by
  obtain ⟨D,U,hU,z,c,K,g⟩ := h
  obtain ⟨J,hJ⟩ := tickBudget_linear spec n k cs (fun i => C*L i)
    (fun i => payLen (rowsOf (ps i))) C B (fun _ => le_rfl) hm pos
  let R := rate (.pair (combined n k) D) 1
  let cost := fun i ω => tickBudget n k cs (C*L i) (payLen (rowsOf (ps i))) ((run i).sampleCost ω)
  let budget := fun i ω => (R : ℝ≥0∞) * ((K * L i + 1 : ℕ) + cost i ω)
  refine ⟨D,U,hU,z,c,budget,R*(K+1+J),?_⟩
  intro i hf hn
  refine ⟨?_,spec.uniform i hf hn,?_⟩
  · unfold budget
    rw [lintegral_const_mul' _ _ (by simp),lintegral_add_left measurable_const,
      lintegral_const,measure_univ,mul_one]
    have e : K*L i+1 ≤ (K+1)*L i := by have := pos i; rw [Nat.add_mul]; omega
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (Nat.cast_le.mpr e) (hJ i hf hn)) bot_le).trans ?_
    push_cast
    exact le_of_eq (by ring)
  · have ae : ∀ᵐ ω ∂fairBits, (run i).sample ω ≠ none := by
      rw [ae_iff]
      simpa using spec.halts i hf hn
    filter_upwards [ae] with ω hw
    intro o
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp hw
    obtain ⟨z',s,u,b,hu,hb,hbit,ho,ex⟩ := (g i o ω).2 y hy
    refine ⟨y,z',s,u,R*b,hy,hu,?_,hbit,ho,b,ex,rfl⟩
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hb bot_le

end
end Assembly

namespace Assembly
noncomputable section

variable {l : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)
  (N p : ℕ) (φ : Formula)

theorem signed_linear (xs : Inputs k l → Fin n → List Bool)
    (src : (Fin m → Bool) → Fin n) (hs : Function.Injective src)
    (hx : ∀ y σ, trivialBranch A H σ = true →
      xs y (src σ) = Arithmetic.rest (stdOut (signMat A H σ) (signRhs y.1 y.2 σ)) [])
    (C : ℕ) (hl : ∀ y j, (xs y j).length ≤ C * signLen y) :
    Linear (signedCapacity A H) (signsTable A H signedSel) xs
      (fun y => ineqSet A H y.1 y.2) signLen (outSignedExec A H) := by
  refine linear (outSigned_spec A H).1 (fun _ => one_le_inputLen _) C
    ((m+m+m+l)*signedTapeConst A H) ?_ (signed_complete A H xs src hs hx C hl)
  intro y
  have e := signed_prepare_bound A H y.1 y.2
  rw [Nat.mul_assoc,signLen]
  omega

theorem pres_linear (xs : (Fin p → ℤ) → Fin n → List Bool)
    (src : Truth φ.qe × (Fin (nv N p φ.qe) → Bool) → Fin n)
    (hs : Function.Injective src)
    (hx : ∀ t θ, θ ∈ acceptList φ.qe → ∀ σ,
      trivialBranch (wA N p φ.qe) (wH N p φ.qe θ.1) σ = true →
      xs t (src (θ,σ)) = Arithmetic.rest (stdOut (signMat (wA N p φ.qe)
        (wH N p φ.qe θ.1) σ) (signRhs (wb φ.qe t) (wh φ.qe θ) σ)) [])
    (C : ℕ) (hl : ∀ t j, (xs t j).length ≤ C * inputLen t) :
    Linear (presCapacity N p φ.qe) (piecesTable N p φ.qe) xs
      (solSet N φ) inputLen (outPresExec N p φ) := by
  refine linear (outPres_spec (n := N) (p := p) φ).1 one_le_inputLen C
    (nz N p φ.qe * presTapeConst N p φ.qe) ?_ (pres_complete N p φ xs src hs hx C hl)
  intro y
  have e := pres_prepare_bound N p φ y
  rw [Nat.mul_assoc]
  omega

end
end Assembly

/-! ## Canonical input layouts -/

namespace Assembly
noncomputable section
open Prepare

variable {I ι : Type} [Fintype I] (E : I → Matrix (Fin k) (Fin m) ℤ)
  (b : ι → I → Fin k → ℤ) (on : I → Bool)

def originals (y : ι) (j : Fin (Fintype.card I)) :=
  let i := (Fintype.equivFin I).symm j
  if on i then Arithmetic.rest (stdOut (E i) (b y i)) [] else []

theorem originals_length (L : ι → ℕ) (C : ℕ)
    (hl : ∀ y i, (stdOut (E i) (b y i)).length ≤ C*L y) (y : ι) (j : Fin (Fintype.card I)) :
    (originals E b on y j).length ≤ ((∑ i, WW (E i))*C)*L y := by
  unfold originals
  dsimp only
  split
  · rw [length_rest,List.length_nil,Nat.add_zero,Nat.mul_assoc]
    exact Nat.mul_le_mul (Ingredients.le_sum_univ (fun i => WW (E i)) _) (hl _ _)
  · simp

variable {l : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)
  (N p : ℕ) (φ : Formula)

def signedTapes :=
  originals (signMat A H) (fun y : Inputs k l => signRhs y.1 y.2) (trivialBranch A H)

def presTapes :=
  originals (matrices (wA N p φ.qe) (fun θ : Truth φ.qe => wH N p φ.qe θ.1))
    (rhs (fun t : Fin p → ℤ => wb φ.qe t) (fun _ => wh φ.qe))
    (enabled (wA N p φ.qe) (fun θ : Truth φ.qe => wH N p φ.qe θ.1) (acceptList φ.qe))

theorem signed_sampler :
    Linear (signedCapacity A H) (signsTable A H signedSel) (signedTapes A H)
      (fun y => ineqSet A H y.1 y.2) signLen (outSignedExec A H) := by
  unfold signedTapes
  refine signed_linear A H _ (Fintype.equivFin _) (Equiv.injective _) ?_ _
    (originals_length _ _ _ signLen (signedTapeConst A H)
      (fun y σ => sign_length A H y.1 y.2 σ))
  intro y σ ht
  unfold originals
  rw [Equiv.symm_apply_apply]
  simp [ht]

theorem pres_sampler :
    Linear (presCapacity N p φ.qe) (piecesTable N p φ.qe) (presTapes N p φ)
      (solSet N φ) inputLen (outPresExec N p φ) := by
  unfold presTapes
  refine pres_linear N p φ _ (Fintype.equivFin _) (Equiv.injective _) ?_ _
    (originals_length _ _ _ inputLen (presTapeConst N p φ.qe)
      (fun t j => piece_length N p φ.qe t j.1 j.2))
  intro t θ hθ σ ht
  unfold originals
  rw [Equiv.symm_apply_apply]
  simp [enabled,rhs,matrices,hθ,ht]

end
end Assembly

end LinearFiber.MergedBank

namespace LinearFiber.MergedBank

/-! ## From ordinary inputs to the merged sampler -/

namespace Front

open MultiTape Cost SignedBank Assembly Signed Presburger Elimination Bounded
open InputEncoding Arithmetic BinaryOutput FairIntegration
open scoped Classical ENNReal

variable {B C : Bank} {Q : Type} [Finite Q] {ι : Type} {w k l m n d : ℕ}

theorem deterministic {c : MultiTape.Code B w Q} {s t : State B Q} {ω : Stream}
    {u b : ℕ} (h : Exec c s ω t u b) (hu : u = 0) : MultiTape.Pure c s t b := by
  induction h with
  | skip => exact fun _ => .skip
  | step => exact fun _ => .step
  | draw => contradiction
  | seq _ _ a b =>
    obtain ⟨h1,h2⟩ := Nat.add_eq_zero_iff.mp hu
    exact MultiTape.Pure.seq (a h1) (b h2)
  | branch _ a => exact fun ω => .branch (a hu ω)
  | done h => exact fun _ => .done h
  | more h _ _ a b =>
    obtain ⟨h1,h2⟩ := Nat.add_eq_zero_iff.mp hu
    exact MultiTape.Pure.more h (a h1) (b h2)

def swap (B C : Bank) : Lens (.pair B C) (.pair C B) 1 where
  get x := (x.2,x.1)
  set x _ := (x.2,x.1)
  win x := (x.2,x.1)
  acts x := (x.2,x.1)
  get_set _ _ := rfl
  set_set _ _ _ := rfl
  win_view _ := rfl
  move_acts _ _ := rfl

def resultLens : Lens .one (Reg k l m) 1 :=
  (((Lens.fst .one .one).comp (Lens.snd _ _)).comp (Lens.snd _ _)).comp (Lens.snd _ _)

def moveLens : Lens GB (.pair GB (Reg k l m)) 1 :=
  (swap .one .one).comp ((Lens.snd _ _).prod resultLens)

abbrev Flags := Bool × Bool

noncomputable section
variable (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)
  (σ : Fin m → Bool)

def updateFlags (b : Fin k → ℤ) (h : Fin l → ℤ) (q : Flags) :=
  (q.1 || (!trivialBranch A H σ && decide (branchFiber A H b h σ).Nonempty),
    q.2 || (trivialBranch A H σ && decide (branchFiber A H b h σ).Nonempty))

def exportWord (b : Fin k → ℤ) (h : Fin l → ℤ) :=
  if trivialBranch A H σ then
    Arithmetic.rest (stdOut (signMat A H σ) (signRhs b h σ)) [] else []

def branch : MultiTape.Code (.pair GB (Reg k l m)) 1 (Flags × RQ A H σ) :=
  .seq (lift ((Lens.fst _ _).prod (Lens.id _)) (CLens.id _) (branchCode A H σ))
    (if trivialBranch A H σ then
      lift moveLens (CLens.unit _) duplicate else .skip)

def emptyRegion : State (Reg k l m) (RQ A H σ) :=
  ((SignedBank.ctrl0,bconst none _,bconst none _),regionBlank)

def localState (b : Fin k → ℤ) (h : Fin l → ℤ) (q : Flags) (v : List Bool) : State GB Flags :=
  (q,⟨[],ordTuple (Fin.append b h)⟩,⟨v,[]⟩)

def localConst :=
  27+30*m + SignedBank.branchConst A H σ * (1+3*m) + 1 +
    (4 * (WW (signMat A H σ) * signedTapeConst A H) + 2)

theorem branch_exec (b : Fin k → ℤ) (h : Fin l → ℤ) (q : Flags) :
    ∃ z t, t ≤ localConst A H σ * inputLen (Fin.append b h) ∧
      MultiTape.Pure (branch A H σ)
        (join (localState b h q []) (emptyRegion A H σ))
        (join (localState b h (updateFlags A H σ b h q) (exportWord A H σ b h)) z) t := by
  obtain ⟨u,pt,pa,t,e,ok,ht⟩ := branchCode_exec (A := A) (H := H) σ b h q
    (bconst none _) (bconst none _) (fun _ => false)
  let z : State (Reg k l m) (RQ A H σ) := ((u.1,pt,pa),u.2)
  let s := join (localState b h q []) (emptyRegion A H σ)
  have p := lift_pure ((Lens.fst .one .one).prod (Lens.id _)) (CLens.id _)
    s.1 s.2 (deterministic e rfl)
  have le := (branchTicks_le (A := A) (H := H) σ b h).trans
    (Nat.mul_le_mul_left _ (inputLen_signRhs_le b h σ))
  have hg := SignedBank.genTicks_le b h σ
  have pos := one_le_inputLen (Fin.append b h)
  rw [← Nat.mul_assoc] at le
  unfold branch exportWord
  cases hs : trivialBranch A H σ with
  | false =>
    refine ⟨z,t+0,?_,MultiTape.Pure.seq p (fun _ => .skip)⟩
    unfold localConst
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega
  | true =>
    let x := Arithmetic.rest (stdOut (signMat A H σ) (signRhs b h σ)) []
    have hx : u.2.2.2.2.1 = ⟨x,[]⟩ := congrArg (fun a => a.2.1) (ok.2.1 hs)
    have len : x.length ≤ WW (signMat A H σ) * signedTapeConst A H *
        inputLen (Fin.append b h) := by
      unfold x
      rw [length_rest,List.length_nil,Nat.add_zero,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (sign_length A H b h σ)
    let r := join (localState b h (updateFlags A H σ b h q) []) z
    have cp := lift_pure (moveLens (k := k) (l := l) (m := m)) (CLens.unit (Flags × RQ A H σ))
      r.1 r.2 (duplicate_exec x)
    refine ⟨z,t+(4*x.length+2),?_,MultiTape.Pure.seq p ?_⟩
    · unfold localConst
      rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.add_mul (4 * _),
        Nat.mul_assoc 4]
      omega
    · simp only [emb,moveLens,swap,Lens.comp,Lens.prod,Lens.snd,Lens.fst,resultLens,
        CLens.unit,r,join,z,localState,← hx] at cp
      simp only [↓reduceIte]
      change MultiTape.Pure _ _ (join (localState b h (updateFlags A H σ b h q) x) z) _
      convert cp using 1
      all_goals first | rfl | exact Prod.ext rfl (Prod.ext (Prod.ext rfl hx.symm) rfl)
end

noncomputable section
variable {J : Type} [Fintype J]
  (A : Matrix (Fin k) (Fin m) ℤ) (H : J → Matrix (Fin l) (Fin m) ℤ)
  (b : ι → Fin k → ℤ) (h : ι → J → Fin l → ℤ)
  (sign : J → Fin m → Bool) (on : J → Bool)
  (words : ι → Fin n → Head) (L : ι → ℕ)

def flags (x : ι) (js : List J) :=
  js.foldr (fun j q => updateFlags A (H j) (sign j) (b x) (h x j) q) (false,false)

def boxHeads (x : ι) (js : List J) (i : Fin (Fintype.card J)) : Head :=
  let j := (Fintype.equivFin J).symm i
  ⟨if j ∈ js then exportWord A (H j) (sign j) (b x) (h x j) else [],[]⟩

def assembled (x : ι) (js : List J) : State (storage n (Fintype.card J)) Flags :=
  (flags A H b h sign x js,words x,boxHeads A H b h sign x js)

theorem fold_exec (C : ℕ)
    (hs : ∀ j, on j = true → ∃ i, ∀ x, words x i = ⟨[],ordTuple (Fin.append (b x) (h x j))⟩)
    (hl : ∀ x j, inputLen (Fin.append (b x) (h x j)) ≤ C * L x)
    (js : List J) (hn : js.Nodup) (ho : ∀ j ∈ js, on j = true) :
    Builds (fun _ => True) L (fun x => assembled A H b h sign words x [])
      (fun x => assembled A H b h sign words x js) := by
  induction js with
  | nil => exact basic .skip 0 (fun _ _ => ⟨0,Nat.zero_le _,fun _ => .skip⟩)
  | cons j js ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨i,hi⟩ := hs j (ho j (by simp))
    refine Assembly.seq (ih hn (fun u hu => ho u (by simp [hu]))) ?_
    let a := (Fintype.equivFin J) j
    let lens := ((atHead i).prod (atHead a)).prod (Lens.id (Reg k l m))
    refine ⟨_,_,inferInstance,emptyRegion A (H j) (sign j),
      lift lens (CLens.id _) (branch A (H j) (sign j)),localConst A (H j) (sign j)*C,?_⟩
    intro x _
    obtain ⟨z,t,ht,g⟩ := branch_exec A (H j) (sign j) (b x) (h x j) (flags A H b h sign x js)
    let s := join (assembled A H b h sign words x js) (emptyRegion A (H j) (sign j))
    have e := lift_pure lens (CLens.id _) s.1 s.2 g
    refine ⟨z,t,ht.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hl x j)),?_⟩
    have eq : (fun u => if u = i then words x i else words x u) = words x := by
      funext u; split <;> simp_all
    simp only [emb,lens,Lens.prod,Lens.id,atHead,CLens.id,localState,s,join,assembled,← hi,eq] at e
    convert e using 1
    · rfl
    all_goals
      refine Prod.ext rfl (Prod.ext (Prod.ext rfl ?_) rfl)
      funext v
      by_cases hv : v = a
      · subst v; simp [join,assembled,boxHeads,a,hj]
      · have ne : (Fintype.equivFin J).symm v ≠ j := by
          intro h'
          exact hv ((Fintype.equivFin J).symm_apply_eq.mp h')
        simp [join,assembled,boxHeads,hv,ne]
end

noncomputable section
variable {J : Type} [Fintype J]

def jobs (on : J → Bool) := (Finset.univ.filter fun j => on j = true).toList

@[simp] theorem in_jobs (on : J → Bool) (j : J) : j ∈ jobs on ↔ on j = true := by
  simp [jobs]

variable (A : Matrix (Fin k) (Fin m) ℤ) (H : J → Matrix (Fin l) (Fin m) ℤ)
  (b : ι → Fin k → ℤ) (h : ι → J → Fin l → ℤ) (sign : J → Fin m → Bool)

omit [Fintype J] in
theorem flags_iff (x : ι) (js : List J) :
    ((flags A H b h sign x js).1 = true ↔ ∃ j ∈ js,
      trivialBranch A (H j) (sign j) = false ∧
      (branchFiber A (H j) (b x) (h x j) (sign j)).Nonempty) ∧
    ((flags A H b h sign x js).2 = true ↔ ∃ j ∈ js,
      trivialBranch A (H j) (sign j) = true ∧
      (branchFiber A (H j) (b x) (h x j) (sign j)).Nonempty) := by
  induction js with
  | nil => simp [flags]
  | cons j js ih =>
    change ((updateFlags A (H j) (sign j) (b x) (h x j) (flags A H b h sign x js)).1 =
      true ↔ _) ∧ ((updateFlags A (H j) (sign j) (b x) (h x j)
      (flags A H b h sign x js)).2 = true ↔ _)
    simp [updateFlags,ih.1,ih.2,or_comm]

def Prepared (L : ι → ℕ) (inputs : ι → Fin n → Head) (out : ι → Fin d → List Bool)
    (answer : ι → Flags) :=
  Builds (fun _ => True) L (fun i => ((false,false),inputs i,fun _ => ⟨[],[]⟩) :
    ι → State (storage n d) Flags)
    (fun i => (answer i,inputs i,fun j => ⟨out i j,[]⟩))

theorem prepare_jobs (on : J → Bool) (words : ι → Fin n → Head) (L : ι → ℕ)
    (C : ℕ)
    (hs : ∀ j, on j = true → ∃ i, ∀ x, words x i = ⟨[],ordTuple (Fin.append (b x) (h x j))⟩)
    (hl : ∀ x j, inputLen (Fin.append (b x) (h x j)) ≤ C * L x) :
    Prepared L words
      (originals (fun j => signMat A (H j) (sign j))
        (fun x j => signRhs (b x) (h x j) (sign j))
        (fun j => on j && trivialBranch A (H j) (sign j)))
      (fun x => flags A H b h sign x (jobs on)) := by
  have g := fold_exec A H b h sign on words L C hs hl (jobs on)
    (Finset.nodup_toList _) (by simp)
  have eq (x : ι) : boxHeads A H b h sign x (jobs on) =
      fun i => (⟨originals (fun j => signMat A (H j) (sign j))
        (fun y j => signRhs (b y) (h y j) (sign j))
        (fun j => on j && trivialBranch A (H j) (sign j)) x i,[]⟩ : Head) := by
    funext i
    simp only [boxHeads,in_jobs,originals,exportWord]
    cases on ((Fintype.equivFin J).symm i) <;> simp
  have ez (x : ι) : boxHeads A H b h sign x [] = fun _ => (⟨[],[]⟩ : Head) := by
    funext i; simp [boxHeads]
  simp only [assembled,eq,ez] at g
  exact g

variable (G : Matrix (Fin l) (Fin m) ℤ)

def signedFlags (x : Inputs k l) := flags A (fun _ => G) Prod.fst (fun y _ => y.2)
  (id : (Fin m → Bool) → _) x (jobs (fun _ => true))

def signedInputs (x : Inputs k l) (_ : Fin 1) : Head :=
  ⟨[],ordTuple (Fin.append x.1 x.2)⟩

theorem signed_prepared :
    Prepared signLen signedInputs (signedTapes A G) (signedFlags A G) :=
  prepare_jobs A (fun _ => G) Prod.fst (fun y _ => y.2) id (fun _ => true)
    signedInputs signLen 1 (fun _ _ => ⟨0,fun _ => rfl⟩) (by simp [signLen])

theorem signed_decision (x : Inputs k l) :
    decOf (signedFlags A G x) = (outSignedExec A G x).decision := by
  have e : signedFlags A G x = foldAcc A G x.1 x.2 (allSigns m) (false,false) := by
    unfold signedFlags
    apply Prod.ext <;> rw [Bool.eq_iff_iff]
    · rw [(flags_iff _ _ _ _ _ _ _).1,(foldAcc_iff _ _ _ _).1]
      simp [mem_allSigns]
    · rw [(flags_iff _ _ _ _ _ _ _).2,(foldAcc_iff _ _ _ _).2]
      simp [mem_allSigns]
  rw [e]
  exact (signedCode_answer (A := A) (H := G) x.1 x.2).2.2.2

end

noncomputable section
variable (N p : ℕ) (q : QF)

def presFlags (t : Fin p → ℤ) :=
  flags (wA N p q) (fun j : Truth q × (Fin (nv N p q) → Bool) => wH N p q j.1.1)
    (wb q) (fun _ j => wh q j.1) Prod.snd t
    (jobs (fun j => decide (j.1 ∈ acceptList q)))

theorem pres_prepared (φ : Formula) :
    Prepared inputLen (PresburgerBank.pieceHeads φ.qe) (presTapes N p φ)
      (presFlags N p φ.qe) := by
  have g := prepare_jobs (wA N p φ.qe)
    (fun j : Truth φ.qe × (Fin (nv N p φ.qe) → Bool) => wH N p φ.qe j.1.1)
    (wb φ.qe) (fun _ j => wh φ.qe j.1) Prod.snd
    (fun j => decide (j.1 ∈ acceptList φ.qe)) (PresburgerBank.pieceHeads φ.qe) inputLen (wConst φ.qe) (by
      intro j hj
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp (of_decide_eq_true hj)
      exact ⟨i,fun t => by simp only [PresburgerBank.pieceHeads,PresburgerBank.accAt,hi]⟩)
    (fun t j => inputLen_wInput_le φ.qe t j.1)
  unfold presTapes presFlags
  convert g using 1
  funext t i
  simp only [originals,enabled,matrices,rhs]
  simp only [Bool.and_eq_true,decide_eq_true_eq]

theorem finite_boxes (A : Matrix (Fin k) (Fin m) ℤ) (G : Matrix (Fin l) (Fin m) ℤ) (b : Fin k → ℤ) (h : Fin l → ℤ)
    (hf : (ingredients A G).anyInfinite b h = false) :
    (∃ σ, trivialBranch A G σ = true ∧ (branchFiber A G b h σ).Nonempty) ↔
      signedFairBoxes A G b h ≠ [] := by
  have e := (signedCode_answer (A := A) (H := G) b h).2.2.2
  rw [← foldAcc_snd_iff]
  simp only [decOf,foldAcc_fst_eq_anyInfinite,hf,outSignedExec,outMergedExec,
    Bool.false_eq_true, ite_false,List.isEmpty_iff] at e
  by_cases hs : signedFairBoxes A G b h = [] <;>
    cases hb : (foldAcc A G b h (allSigns m) (false,false)).2 <;>
    simp [hs,hb,Execution.ofTrial] at e ⊢

theorem pres_decision (t : Fin p → ℤ) :
    decOf (presFlags N p q t) = (outQfExec N p q t).decision := by
  have hf : (presFlags N p q t).1 = presInf N p q t := by
    rw [Bool.eq_iff_iff]
    unfold presFlags presInf
    rw [(flags_iff _ _ _ _ _ _ _).1,decide_eq_true_iff]
    simp only [Prod.exists,in_jobs,decide_eq_true_eq,mem_acceptList]
    simp only [pieceIngr,← foldAcc_fst_eq_anyInfinite, (foldAcc_iff _ _ _ _).1,
      Bool.false_eq_true,false_or,mem_allSigns,true_and]
    grind
  unfold decOf outQfExec outMergedExec
  rw [hf]
  cases hi : presInf N p q t
  · have hs : (presFlags N p q t).2 = true ↔ presFairBoxes N p q t ≠ [] := by
      unfold presFlags presFairBoxes
      rw [(flags_iff _ _ _ _ _ _ _).2]
      simp only [Prod.exists,in_jobs,decide_eq_true_eq,mem_acceptList,
        ne_eq,List.flatMap_eq_nil_iff,not_forall]
      constructor
      · rintro ⟨a,b,σ,ha,hσ⟩
        exact ⟨a,b,ha,(finite_boxes _ _ _ _ (anyInfinite_false (θ := (a,b)) hi ha)).mp ⟨σ,hσ⟩⟩
      · rintro ⟨a,b,ha,hb⟩
        obtain ⟨σ,hσ⟩ := (finite_boxes _ _ _ _ (anyInfinite_false (θ := (a,b)) hi ha)).mpr hb
        exact ⟨a,b,σ,ha,hσ⟩
    simp only [hs,List.isEmpty_iff,Bool.false_eq_true,ite_false]
    split <;> simp_all [Execution.ofTrial]
  · rfl

end

noncomputable section
open PresburgerBank

def staged (r : List Bool) (f : Flags) (a : Fin n → Head) (x : Fin d → List Bool) :
    State (genBank n (.vec d)) Flags :=
  (f,⟨[],r⟩,a,fun j => ⟨x j,[]⟩)

def Ready (L : ι → ℕ) (r : ι → List Bool) (a : ι → Fin n → Head)
    (x : ι → Fin d → List Bool) (f : ι → Flags) :=
  Builds (fun _ => True) L
    (fun i => staged (n := n) (d := d) (r i) (false,false) (fun _ => blank) (fun _ => []))
    (fun i => staged (r i) (f i) (a i) (x i))

theorem ready {L : ι → ℕ} {a : ι → Fin n → Head}
    {x : ι → Fin d → List Bool} {f : ι → Flags} (h : Prepared L a x f)
    (r : ι → List Bool) (ts : List (Fin n × List Bool)) (hn : (ts.map Prod.fst).Nodup)
    (ha : ∀ i, fill (r i) (fun _ => blank) ts = a i)
    (hl : ∀ i, (r i).length ≤ 4 * (L i - 1)) (hp : ∀ i, 1 ≤ L i) :
    Ready L r a x f := by
  apply Assembly.seq (t := fun i => staged (d := d) (r i) (false,false) (a i) (fun _ => []))
  · let S := (ts.map (fun x => x.2.length)).sum
    apply basic (genList ts) (ts.length * (27 + 3*S))
    intro i _
    refine ⟨listTicks (r i) ts,?_,?_⟩
    · rw [Nat.mul_assoc]
      apply (listTicks_le _ _ S (fun y hy => List.single_le_sum (fun _ _ => Nat.zero_le _)
        _ (List.mem_map_of_mem hy))).trans
      apply Nat.mul_le_mul_left
      have := hl i
      have := hp i
      have hS := Nat.mul_le_mul_left S (hp i)
      rw [Nat.add_mul,Nat.mul_assoc]
      omega
    · have g := genList_exec (B := .vec d) (w := 1) ((false,false) : Flags) (r i)
        (fun _ => blank) ts (fun _ => blank) hn (fun _ _ => rfl)
      rw [ha] at g
      exact g
  · obtain ⟨D,U,hU,z,c,K,g⟩ := h
    let l := (Lens.snd (w := 1) .one (storage n d)).prod (Lens.id D)
    refine ⟨D,U,hU,z,lift l (CLens.id _) c,K,?_⟩
    intro i hi
    obtain ⟨y,b,hb,e⟩ := g i hi
    let s := join (staged (d := d) (r i) (false,false) (a i) (fun _ => [])) z
    exact ⟨y,b,hb,lift_pure l (CLens.id _) s.1 s.2 e⟩

theorem signed_ready (A : Matrix (Fin k) (Fin m) ℤ) (G : Matrix (Fin l) (Fin m) ℤ) :
    Ready signLen (fun x => ordTuple (Fin.append x.1 x.2)) signedInputs
      (signedTapes A G) (signedFlags A G) := by
  refine ready (signed_prepared A G) _ [(0,[])] (by simp) ?_
    (fun _ => (length_ordTuple_bounds _).2) (fun _ => one_le_inputLen _)
  intro x
  funext j
  fin_cases j
  simp [fill,signedInputs]

theorem pres_ready (N p : ℕ) (φ : Formula) :
    Ready inputLen ordTuple (pieceHeads φ.qe) (presTapes N p φ) (presFlags N p φ.qe) :=
  ready (pres_prepared N p φ) _ (presTargets φ.qe)
    (by rw [map_fst_presTargets]; exact List.nodup_finRange _) (fun _ => fill_presTargets _ _)
    (fun _ => (length_ordTuple_bounds _).2) one_le_inputLen

end

noncomputable section
open PresburgerBank MeasureTheory

abbrev whole (n d k : ℕ) (D F : Bank) :=
  Bank.pair (.pair (genBank n (.vec d)) D) (.pair (combined d k) F)

variable {D F : Bank} {U V : Type} [Finite U] [Finite V] {cs : List Prg} {N : ℕ}

/-- Static permutation of wires. No copying of the saved binary stacks. -/
def exchange {α : Type} (x : (whole n d k D F).data α) : (whole n d k D F).data α :=
  (((x.1.1.1,x.1.1.2.1,x.2.1.1.1),x.1.2),(( (x.1.1.2.2,x.2.1.1.2),x.2.1.2),x.2.2))

def wiring (n d k : ℕ) (D F : Bank) : Lens (whole n d k D F) (whole n d k D F) 1 where
  get := exchange
  set y _ := exchange y
  win := exchange
  acts := exchange
  get_set _ _ := rfl
  set_set _ _ _ := rfl
  win_view _ := rfl
  move_acts _ _ := rfl

abbrev Full (d k : ℕ) (cs : List Prg) (U V : Type) :=
  (Flags × U) × (Controls d k cs × V)

def start (n d k : ℕ) (cs : List Prg) (z : State D U) (w : State F V)
    (r o : List Bool) : State (whole n d k D F) (Full d k cs U V) :=
  join (join (staged r (false,false) (fun _ => blank) (fun _ => [])) z)
    (join (raw k cs (fun _ => []) o) w)

def Machine (n d k : ℕ) (cs : List Prg) (L : ι → ℕ) (r : ι → List Bool)
    (S : ι → Set (Fin N → ℤ)) (run : ι → Execution (Fin N → ℤ)) :=
  ∃ (D F : Bank) (U V : Type) (_ : Finite U) (_ : Finite V) (z : State D U) (w : State F V)
    (c : MultiTape.Code (whole n d k D F) 1 (Full d k cs U V))
    (budget : ι → Stream → ℝ≥0∞) (K : ℕ),
    ∀ i, ClassifiesAs (S i) (run i).decision ∧
      ((run i).decision ≠ .finite → ∀ ω o, ∃ s t, t ≤ K * L i ∧
        decOf s.1.1.1 = (run i).decision ∧ s.2.2.1.2.2.2.2.2 = (⟨o,[]⟩ : Head) ∧
        MultiTape.Runs c (start n d k cs z w (r i) o) ω s 0 t) ∧
      ((run i).decision = .finite →
        (∫⁻ ω, budget i ω ∂fairBits) ≤ (K * L i : ℕ) ∧
        UniformOutput fairBits (run i).sample (S i) ∧
        ∀ᵐ ω ∂fairBits, ∀ o : List Bool, ∃ y s, ∃ u t : ℕ, (run i).sample ω = some y ∧
          (u : ℝ≥0∞) = (run i).bitsRead ω ∧ (t : ℝ≥0∞) ≤ budget i ω ∧
          decOf s.1.1.1 = .finite ∧ s.2.2.1.2.2.2.2.2 = (⟨(ordTuple y).reverse ++ o,[]⟩ : Head) ∧
          MultiTape.Runs c (start n d k cs z w (r i) o) ω s u t)

theorem connect {L : ι → ℕ} {a : ι → Fin n → Head} {x : ι → Fin d → List Bool}
    {f : ι → Flags} {r : ι → List Bool} {S : ι → Set (Fin N → ℤ)}
    {run : ι → Execution (Fin N → ℤ)}
    (prep : Ready L r a x f) (hd : ∀ i, decOf (f i) = (run i).decision)
    (spec : SamplerSpec S L run) (pos : ∀ i, 1 ≤ L i)
    (sam : Assembly.Linear k cs x S L run) : Machine n d k cs L r S run := by
  obtain ⟨D,U,hU,z,c,K,g⟩ := prep
  obtain ⟨F,V,hV,w,p,budget,J,j⟩ := sam
  let R := rate (whole n d k D F) 1
  let l := (Lens.snd _ _).comp (wiring n d k D F)
  let test := fun q : Full d k cs U V => fun _ : (whole n d k D F).data Window =>
    decide (decOf q.1.1 = .finite)
  let code : MultiTape.Code (whole n d k D F) 1 (Full d k cs U V) :=
    .seq (lift (Lens.fst _ _) (CLens.fst _ _) c)
      (.branch test (lift l (CLens.snd _ _) p) .skip)
  let bound := fun i ω => (R : ℝ≥0∞) * ((K * L i + 1 : ℕ) + budget i ω)
  refine ⟨D,F,U,V,hU,hV,z,w,code,bound,R*(K+1+J),?_⟩
  intro i
  obtain ⟨z',b,hb,pre⟩ := g i trivial
  let mid := fun o => join (join (staged (r i) (f i) (a i) (x i)) z')
    (join (raw k cs (fun _ : Fin d => []) o) w)
  have first (o : List Bool) : MultiTape.Pure
      (lift (Lens.fst _ _) (CLens.fst _ _) c)
      (start n d k cs z w (r i) o) (mid o) b :=
    lift_pure (Lens.fst _ _) (CLens.fst _ _) (start n d k cs z w (r i) o).1
      (start n d k cs z w (r i) o).2 pre
  have e : K*L i+1 ≤ (K+1)*L i := by have := pos i; rw [Nat.add_mul]; omega
  refine ⟨spec.classify i,?_,?_⟩
  · intro hn ω o
    refine ⟨mid o,R*(b+1),?_,hd i,rfl,b+1,Exec.seq (m := 0) (first o ω) (.branch (c := 0) ?_),rfl⟩
    · rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      rw [Nat.add_mul (K+1)]
      omega
    · change Exec (if decide (decOf (f i) = .finite) then _ else _) _ _ _ _ _
      simp only [hd,decide_eq_true_eq,hn,ite_false]
      exact .skip
  · intro hfin
    have h := spec.classify i
    rw [hfin] at h
    obtain ⟨cost,hu,ae⟩ := j i h.1 h.2
    refine ⟨?_,hu,?_⟩
    · unfold bound
      rw [lintegral_const_mul' _ _ (by simp),lintegral_add_left measurable_const,
        lintegral_const,measure_univ,mul_one]
      refine (mul_le_mul_of_nonneg_left
        (add_le_add (Nat.cast_le.mpr e) cost) bot_le).trans ?_
      push_cast
      exact le_of_eq (by ring)
    filter_upwards [ae] with ω hw
    intro o
    obtain ⟨y,w',s,u,t,hy,he,ht,_,ho,v,ex,rfl⟩ := hw o
    have hx := lift_exec l (CLens.snd (Flags × U) _) (mid o).1 (mid o).2 ex
    let last := emb l (CLens.snd (Flags × U) _) (mid o).1 (mid o).2 (join s w')
    refine ⟨y,last,u,R*(b+(v+1)),hy,he,?_,(hd i).trans hfin,ho,b+(v+1),?_,rfl⟩
    · rw [Nat.cast_mul]
      apply mul_le_mul_of_nonneg_left _ bot_le
      rw [show b+(v+1) = b+1+v by omega,Nat.cast_add]
      exact add_le_add (Nat.cast_le.mpr (by omega))
        ((Nat.cast_le.mpr (Nat.le_mul_of_pos_left v (by unfold rate; omega))).trans ht)
    · rw [← Nat.zero_add u]
      refine Exec.seq (first o ω) (.branch ?_)
      change Exec (if decide (decOf (f i) = .finite) then _ else _) _ _ _ _ _
      simp only [hd,hfin,decide_true,ite_true,show shiftBits 0 ω = ω by funext j; simp [shiftBits]]
      exact hx

theorem signed_machine (A : Matrix (Fin k) (Fin m) ℤ) (G : Matrix (Fin l) (Fin m) ℤ) :
    Machine 1 (Fintype.card (Fin m → Bool)) (signedCapacity A G)
      (signsTable A G signedSel) signLen (fun x => ordTuple (Fin.append x.1 x.2))
      (fun x => ineqSet A G x.1 x.2) (outSignedExec A G) :=
  connect (signed_ready A G) (signed_decision A G) (outSigned_spec A G).1
    (fun _ => one_le_inputLen _) (signed_sampler A G)

theorem pres_machine (N p : ℕ) (φ : Formula) :
    Machine (nacc φ.qe) (Fintype.card (Truth φ.qe × (Fin (nv N p φ.qe) → Bool)))
      (presCapacity N p φ.qe) (piecesTable N p φ.qe) inputLen ordTuple
      (solSet N φ) (outPresExec N p φ) :=
  connect (pres_ready N p φ) (pres_decision N p φ.qe) (outPres_spec φ).1
    one_le_inputLen (pres_sampler N p φ)

end

end Front
end LinearFiber.MergedBank
