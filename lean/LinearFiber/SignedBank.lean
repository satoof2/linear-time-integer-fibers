module

public import LinearFiber.AlignmentBounds
public import LinearFiber.BranchInput
public import LinearFiber.BinaryOutput

/-!
# All sign branches of a fixed inequality system on independent heads

For fixed `A, H` the fiber `{x ∈ ℤ^m : A x = b, H x ≤ h}` is split into the `2^m` sign branches
`fiber (signMat A H σ) (signRhs b h σ)` (`LinearFiber.Signed`). This module builds one fixed code of
the independent-head model `LinearFiber.MultiTape` that reads the ordinary binary encoding
`ordTuple (Fin.append b h)` and decides every branch, the nontrivial cones included.

## Execution model

* **Bank.** One source head holding `ordTuple (Fin.append b h)`, followed by one fresh region per
  sign pattern `σ` (in the order of `Signed.allSigns m`). Each region has the shape
  `SerialTracks.bank K`, `K = k + l + m + m`. Regions are never reused, so no region is erased.
* **Input generation (per branch).** The source is copied into the input head of the region while
  it is read, the fixed word `BranchInput.signSuffix σ` is appended, and both heads are rewound.
  The region then holds `SerialTracks.initial (signRhs b h σ)` (`BranchInput.ordTuple_signRhs`).
  Reading, writing and rewinding are charged.
* **Branch decision.** On a trivial cone, the linear converter `SerialTracks.build` followed by
  `Bounded.stdProg` without its initial scan (compiled and lifted to the last two heads); the
  output heads end with `encode ⟨rest (stdOut G r) [], [], bit⟩`. On a nontrivial cone,
  `AlignmentBounds.alignAuxProg`; the output heads end with the auxiliary stage output. In both
  cases the register bit says whether the branch fiber is nonempty.
* **Widths.** The branch codes have widths `W G` and `W (auxMat G)`, which depend on `σ`. No common
  width is assumed: every code is first rewritten to width `1` (`widen`), each `w`-bit word being
  written by `w` single-bit puts, all decided from the window of the original tick and stored in
  the finite control. A tick of width `w` becomes `max w 1` ticks.
* **Fold.** After each branch one tick updates two bits of the control: the OR of the feasibility
  bits of the nontrivial cones, and the OR of the nonemptiness bits of the trivial cones. The answer
  is `infinite` if the first is set, otherwise `finite` if the second is set, otherwise `empty`.
* **Charge.** One bank, width `1`; every tick is charged `rate (bank) 1` once at the end. Times of
  the component codes are bounded by their tick counts (no rate is multiplied twice).
-/

@[expose] public section

open Matrix Set

namespace LinearFiber.SignedBank

open LinearFiber.MultiTape

/-! ## 1. Pointwise maps on a bank -/

section Pointwise

variable {α β γ : Type}

/-- Apply a function at every head. -/
def bmap (f : α → β) : (B : Bank) → B.data α → B.data β
  | .one, x => f x
  | .pair a b, (x, y) => (bmap f a x, bmap f b y)
  | .vec _, x => fun i => f (x i)

/-- Combine two values at every head. -/
def bzip (f : α → β → γ) : (B : Bank) → B.data α → B.data β → B.data γ
  | .one, x, y => f x y
  | .pair a b, (x, y), (u, v) => (bzip f a x u, bzip f b y v)
  | .vec _, x, y => fun i => f (x i) (y i)

/-- The same value at every head. -/
def bconst (x : α) : (B : Bank) → B.data α
  | .one => x
  | .pair a b => (bconst x a, bconst x b)
  | .vec _ => fun _ => x

theorem move_eq_bzip {w : ℕ} : ∀ (B : Bank) (hs : B.data Head) (as : B.data (Act w)),
    move B hs as = bzip act B hs as
  | .one, _, _ => rfl
  | .pair a b, (x, y), (u, v) => by
    simp only [move, bzip, move_eq_bzip a x u, move_eq_bzip b y v]; rfl
  | .vec _, _, _ => rfl

theorem bzip_bzip_self {δ : Type} (f : γ → β → δ) (g : α → β → γ) :
    ∀ (B : Bank) (x : B.data α) (y : B.data β),
      bzip f B (bzip g B x y) y = bzip (fun a b => f (g a b) b) B x y
  | .one, _, _ => rfl
  | .pair a b, (x, y), (u, v) => by
    simp only [bzip, bzip_bzip_self f g a x u, bzip_bzip_self f g b y v]; rfl
  | .vec _, _, _ => rfl

theorem bzip_bzip_bmap {δ ε ζ : Type} (f : γ → δ → ε) (g : α → ζ → γ) (u : β → ζ) (v : β → δ) :
    ∀ (B : Bank) (x : B.data α) (y : B.data β),
      bzip f B (bzip g B x (bmap u B y)) (bmap v B y) = bzip (fun a b => f (g a (u b)) (v b)) B x y
  | .one, _, _ => rfl
  | .pair a b, (x, y), (p, q) => by
    simp only [bzip, bmap, bzip_bzip_bmap f g u v a x p, bzip_bzip_bmap f g u v b y q]; rfl
  | .vec _, _, _ => rfl

theorem bzip_congr {f g : α → β → γ} (h : ∀ a b, f a b = g a b) :
    ∀ (B : Bank) (x : B.data α) (y : B.data β), bzip f B x y = bzip g B x y
  | .one, _, _ => h _ _
  | .pair a b, (x, y), (u, v) => by
    simp only [bzip, bzip_congr h a x u, bzip_congr h b y v]; rfl
  | .vec _, _, _ => funext fun _ => h _ _

theorem move_stay {w : ℕ} : ∀ (B : Bank) (hs : B.data Head),
    move B hs (bconst (Act.stay : Act w) B) = hs
  | .one, h => AlignmentBounds.act_stay h
  | .pair a b, (x, y) => by simp only [move, bconst, move_stay a x, move_stay b y]; rfl
  | .vec _, f => funext fun _ => AlignmentBounds.act_stay (w := w) _

end Pointwise

/-! ## 2. Lenses: running a code on part of a bank and of a control -/

/-- A part of the heads of `B'` with the shape `B`. Actions outside the part are `stay`. -/
structure Lens (B B' : Bank) (w : ℕ) where
  get : B'.data Head → B.data Head
  set : B.data Head → B'.data Head → B'.data Head
  win : B'.data Window → B.data Window
  acts : B.data (Act w) → B'.data (Act w)
  get_set : ∀ x hs, get (set x hs) = x
  set_set : ∀ x y hs, set y (set x hs) = set y hs
  win_view : ∀ hs, win (view B' hs) = view B (get hs)
  move_acts : ∀ hs a, move B' hs (acts a) = set (move B (get hs) a) hs

/-- A part of a finite control. -/
structure CLens (Q Q' : Type) where
  get : Q' → Q
  set : Q → Q' → Q'
  get_set : ∀ x q, get (set x q) = x
  set_set : ∀ x y q, set y (set x q) = set y q

variable {w : ℕ}

namespace Lens

def id (B : Bank) : Lens B B w where
  get := fun x => x
  set := fun x _ => x
  win := fun v => v
  acts := fun a => a
  get_set _ _ := rfl
  set_set _ _ _ := rfl
  win_view _ := rfl
  move_acts _ _ := rfl

def fst (a b : Bank) : Lens a (.pair a b) w where
  get := fun hs => hs.1
  set := fun x hs => (x, hs.2)
  win := fun v => v.1
  acts := fun u => (u, bconst .stay b)
  get_set _ _ := rfl
  set_set _ _ _ := rfl
  win_view _ := rfl
  move_acts hs _ := by
    obtain ⟨x, y⟩ := hs
    simp only [move, move_stay]; rfl

def snd (a b : Bank) : Lens b (.pair a b) w where
  get := fun hs => hs.2
  set := fun x hs => (hs.1, x)
  win := fun v => v.2
  acts := fun u => (bconst .stay a, u)
  get_set _ _ := rfl
  set_set _ _ _ := rfl
  win_view _ := rfl
  move_acts hs _ := by
    obtain ⟨x, y⟩ := hs
    simp only [move, move_stay]; rfl

def comp {A B C : Bank} (L₁ : Lens A B w) (L₂ : Lens B C w) : Lens A C w where
  get := fun hs => L₁.get (L₂.get hs)
  set := fun x hs => L₂.set (L₁.set x (L₂.get hs)) hs
  win := fun v => L₁.win (L₂.win v)
  acts := fun a => L₂.acts (L₁.acts a)
  get_set x hs := by simp only [L₂.get_set, L₁.get_set]
  set_set x y hs := by simp only [L₂.get_set, L₁.set_set, L₂.set_set]
  win_view hs := by simp only [L₂.win_view, L₁.win_view]
  move_acts hs a := by simp only [L₂.move_acts, L₁.move_acts]

def prod {a b a' b' : Bank} (L₁ : Lens a a' w) (L₂ : Lens b b' w) :
    Lens (.pair a b) (.pair a' b') w where
  get := fun hs => (L₁.get hs.1, L₂.get hs.2)
  set := fun x hs => (L₁.set x.1 hs.1, L₂.set x.2 hs.2)
  win := fun v => (L₁.win v.1, L₂.win v.2)
  acts := fun u => (L₁.acts u.1, L₂.acts u.2)
  get_set x hs := by
    obtain ⟨x₁, x₂⟩ := x
    simp only [L₁.get_set, L₂.get_set]; rfl
  set_set x y hs := by simp only [L₁.set_set, L₂.set_set]; rfl
  win_view hs := by
    obtain ⟨x, y⟩ := hs
    simp only [view, L₁.win_view, L₂.win_view]; rfl
  move_acts hs u := by
    obtain ⟨x, y⟩ := hs
    obtain ⟨u₁, u₂⟩ := u
    simp only [move, L₁.move_acts, L₂.move_acts]; rfl

end Lens

namespace CLens

def id (Q : Type) : CLens Q Q where
  get := fun q => q
  set := fun x _ => x
  get_set _ _ := rfl
  set_set _ _ _ := rfl

def unit (Q : Type) : CLens Unit Q where
  get := fun _ => ()
  set := fun _ q => q
  get_set _ _ := rfl
  set_set _ _ _ := rfl

def fst (Q R : Type) : CLens Q (Q × R) where
  get := fun q => q.1
  set := fun x q => (x, q.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

def snd (Q R : Type) : CLens R (Q × R) where
  get := fun q => q.2
  set := fun x q => (q.1, x)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

def comp {Q R S : Type} (C₁ : CLens Q R) (C₂ : CLens R S) : CLens Q S where
  get := fun q => C₁.get (C₂.get q)
  set := fun x q => C₂.set (C₁.set x (C₂.get q)) q
  get_set x q := by simp only [C₂.get_set, C₁.get_set]
  set_set x y q := by simp only [C₂.get_set, C₁.set_set, C₂.set_set]

end CLens

variable {B B' : Bank} {Q Q' : Type} [Finite Q] [Finite Q']

/-- Run a code on a part of the heads and of the control. -/
def lift (L : Lens B B' w) (C : CLens Q Q') : Code B w Q → Code B' w Q'
  | .skip => .skip
  | .step δ => .step fun q v =>
      let d := δ (C.get q) (L.win v)
      (C.set d.1 q, L.acts d.2)
  | .draw δ => .draw fun q x => C.set (δ (C.get q) x) q
  | .seq p q => .seq (lift L C p) (lift L C q)
  | .branch f p q => .branch (fun q v => f (C.get q) (L.win v)) (lift L C p) (lift L C q)
  | .loop f p => .loop (fun q v => f (C.get q) (L.win v)) (lift L C p)

theorem lift_ite (L : Lens B B' w) (C : CLens Q Q') (c : Bool) (p q : Code B w Q) :
    lift L C (if c then p else q) = if c then lift L C p else lift L C q := by
  cases c <;> rfl

/-- Embedding of a state into the surrounding heads `hs₀` and control `q₀`. -/
def emb (L : Lens B B' w) (C : CLens Q Q') (q₀ : Q') (hs₀ : B'.data Head) (s : State B Q) :
    State B' Q' :=
  (C.set s.1 q₀, L.set s.2 hs₀)

theorem lift_exec (L : Lens B B' w) (C : CLens Q Q') (q₀ : Q') (hs₀ : B'.data Head)
    {c : Code B w Q} {s t : State B Q} {ω : Cost.Stream} {n d : ℕ} (h : Exec c s ω t n d) :
    Exec (lift L C c) (emb L C q₀ hs₀ s) ω (emb L C q₀ hs₀ t) n d := by
  induction h with
  | skip => exact .skip
  | @step s ω δ =>
    have : update (fun q v => ((C.set (δ (C.get q) (L.win v)).1 q, L.acts (δ (C.get q)
        (L.win v)).2) : Q' × B'.data (Act w))) (emb L C q₀ hs₀ s) =
        emb L C q₀ hs₀ (update δ s) := by
      simp only [update, emb, C.get_set, L.win_view, L.get_set, C.set_set, L.move_acts,
        L.set_set]
    rw [← this]
    exact .step
  | @draw s ω δ =>
    have : ((C.set (δ (C.get (emb L C q₀ hs₀ s).1) (ω 0)) (emb L C q₀ hs₀ s).1,
        (emb L C q₀ hs₀ s).2) : State B' Q') = emb L C q₀ hs₀ (δ s.1 (ω 0), s.2) := by
      simp only [emb, C.get_set, C.set_set]
    rw [← this]
    exact .draw
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | @branch s ω t n c p q f _ ih =>
    rw [lift_ite] at ih
    refine .branch ?_
    simp only [emb, C.get_set, L.win_view, L.get_set] at ih ⊢
    exact ih
  | @done s ω p f hf =>
    refine .done ?_
    simp only [emb, C.get_set, L.win_view, L.get_set]
    exact hf
  | @more s ω t u n m c d p f hf _ _ ih₁ ih₂ =>
    refine .more ?_ ih₁ ih₂
    simp only [emb, C.get_set, L.win_view, L.get_set]
    exact hf

theorem lift_pure (L : Lens B B' w) (C : CLens Q Q') (q₀ : Q') (hs₀ : B'.data Head)
    {c : Code B w Q} {s t : State B Q} {d : ℕ} (h : Pure c s t d) :
    Pure (lift L C c) (emb L C q₀ hs₀ s) (emb L C q₀ hs₀ t) d :=
  fun ω => lift_exec L C q₀ hs₀ (h ω)

/-! ## 3. Writing a word bit by bit

A tick of width `w` is replaced by one tick that performs every action except the words, of which
it writes the first bit, and stores the words in the control; then `w - 1` ticks write the
remaining bits. -/

section Widen

variable {B : Bank} {Q : Type} [Finite Q] {w : ℕ}

/-- Words stored in the control, one per head. -/
abbrev Pend (B : Bank) (w : ℕ) := B.data (Option (Fin w → Bool))

def firstAct : Act w → Act 1
  | .stay => .stay
  | .next => .next
  | .back => .back
  | .pair => .pair
  | .erase => .erase
  | .put x => .put x
  | .replace x => .replace x
  | .word x => if h : 0 < w then .put (x ⟨0, h⟩) else .stay

def pendOf : Act w → Option (Fin w → Bool)
  | .word x => some x
  | _ => none

def flushAct (i : ℕ) : Option (Fin w → Bool) → Act 1
  | some x => if h : i < w then .put (x ⟨i, h⟩) else .stay
  | none => .stay

def flushStep (B : Bank) (Q : Type) [Finite Q] (w i : ℕ) : Code B 1 (Q × Pend B w) :=
  .step fun q _ => (q, bmap (flushAct i) B q.2)

def flushAll (B : Bank) (Q : Type) [Finite Q] (w : ℕ) : List ℕ → Code B 1 (Q × Pend B w)
  | [] => .skip
  | i :: is => .seq (flushStep B Q w i) (flushAll B Q w is)

/-- The positions written after the first tick. -/
def flushList (w : ℕ) : List ℕ := List.range' 1 (w - 1)

/-- The same code with words written bit by bit; the width becomes `1`. -/
def widen : Code B w Q → Code B 1 (Q × Pend B w)
  | .skip => .skip
  | .step δ => .seq (.step fun q v =>
      let d := δ q.1 v
      ((d.1, bmap pendOf B d.2), bmap firstAct B d.2)) (flushAll B Q w (flushList w))
  | .draw δ => .draw fun q x => (δ q.1 x, q.2)
  | .seq p q => .seq (widen p) (widen q)
  | .branch f p q => .branch (fun q v => f q.1 v) (widen p) (widen q)
  | .loop f p => .loop (fun q v => f q.1 v) (widen p)

theorem widen_ite (c : Bool) (p q : Code B w Q) :
    widen (if c then p else q) = if c then widen p else widen q := by
  cases c <;> rfl

/-- The heads after the remaining bits. -/
def flushHead (o : Option (Fin w → Bool)) (is : List ℕ) (h : Head) : Head :=
  is.foldl (fun h i => act h (flushAct i o)) h

theorem flushHead_none (is : List ℕ) (h : Head) : flushHead (w := w) none is h = h := by
  induction is generalizing h with
  | nil => rfl
  | cons i is ih =>
    simp only [flushHead, List.foldl_cons, flushAct, AlignmentBounds.act_stay] at ih ⊢
    exact ih h

theorem flushHead_busy (o : Option (Fin w → Bool)) (is : List ℕ) (l r : List Bool) (y : Bool) :
    flushHead o is ⟨l, y :: r⟩ = ⟨l, y :: r⟩ := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have : act ⟨l, y :: r⟩ (flushAct (w := w) i o) = ⟨l, y :: r⟩ := by
      unfold flushAct
      split
      · split <;> rfl
      · rfl
    simp only [flushHead, List.foldl_cons] at ih ⊢
    rw [this]
    exact ih

theorem flushHead_word (x : Fin w → Bool) : ∀ (n j : ℕ) (l : List Bool), j + n = w →
    flushHead (some x) (List.range' j n) ⟨l, []⟩ = ⟨((List.ofFn x).drop j).reverse ++ l, []⟩
  | 0, j, l, hj => by
    subst hj
    simp [flushHead]
  | n + 1, j, l, hj => by
    have hjw : j < w := by omega
    rw [List.range'_succ]
    simp only [flushHead, List.foldl_cons]
    have h1 : act ⟨l, []⟩ (flushAct (w := w) j (some x)) = ⟨x ⟨j, hjw⟩ :: l, []⟩ := by
      simp [flushAct, hjw, act]
    rw [h1]
    have ih := flushHead_word x n (j + 1) (x ⟨j, hjw⟩ :: l) (by omega)
    simp only [flushHead] at ih
    have hd : (List.ofFn x).drop j = x ⟨j, hjw⟩ :: (List.ofFn x).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (i := j) (by simp [hjw])]
      simp
    rw [ih, hd]
    simp

theorem flushHead_sim (h : Head) (a : Act w) :
    flushHead (pendOf a) (flushList w) (act h (firstAct a)) = act h a := by
  cases a with
  | word x =>
    obtain ⟨l, _ | ⟨y, r⟩⟩ := h
    · by_cases hw : 0 < w
      · have h1 : act ⟨l, []⟩ (firstAct (Act.word x)) = ⟨x ⟨0, hw⟩ :: l, []⟩ := by
          simp [firstAct, hw, act]
        rw [h1, pendOf, flushList, flushHead_word x (w - 1) 1 _ (by omega)]
        simp only [act]
        have : List.ofFn x = x ⟨0, hw⟩ :: (List.ofFn x).drop 1 := by
          have := List.drop_eq_getElem_cons (l := List.ofFn x) (i := 0) (by simp [hw])
          simpa using this
        conv_rhs => rw [this]
        simp
      · have hw0 : w = 0 := by omega
        subst hw0
        simp [firstAct, flushList, flushHead, act]
    · have : act ⟨l, y :: r⟩ (firstAct (Act.word x)) = ⟨l, y :: r⟩ := by
        show act _ (if h : 0 < w then Act.put (x ⟨0, h⟩) else Act.stay) = _
        split <;> rfl
      rw [this, pendOf, flushHead_busy]
      rfl
  | _ => exact (flushHead_none _ _).trans (by obtain ⟨l, _ | ⟨y, r⟩⟩ := h <;> rfl)

theorem bzip_bzip_bmap' {α β γ δ ζ : Type} (f : γ → β → δ) (g : α → ζ → γ) (u : β → ζ) :
    ∀ (B : Bank) (x : B.data α) (y : B.data β),
      bzip f B (bzip g B x (bmap u B y)) y = bzip (fun a b => f (g a (u b)) b) B x y
  | .one, _, _ => rfl
  | .pair a b, (x, y), (p, q) => by
    simp only [bzip, bmap, bzip_bzip_bmap' f g u a x p, bzip_bzip_bmap' f g u b y q]; rfl
  | .vec _, _, _ => rfl

theorem bzip_fst {α β : Type} : ∀ (B : Bank) (x : B.data α) (y : B.data β),
    bzip (fun a _ => a) B x y = x
  | .one, _, _ => rfl
  | .pair a b, (x, y), (u, v) => by simp only [bzip, bzip_fst a x u, bzip_fst b y v]; rfl
  | .vec _, _, _ => rfl

theorem flushAll_exec (is : List ℕ) (q : Q) (P : Pend B w) (hs : B.data Head)
    (ω : Cost.Stream) :
    Exec (flushAll B Q w is) ((q, P), hs) ω
      ((q, P), bzip (fun h o => flushHead o is h) B hs P) 0 is.length := by
  induction is generalizing hs ω with
  | nil =>
    rw [show (fun h o => flushHead o [] h) =
      (fun (h : Head) (_ : Option (Fin w → Bool)) => h) from rfl, bzip_fst]
    exact .skip
  | cons i is ih =>
    have h1 := ih (move B hs (bmap (flushAct i) B P)) (shiftBits 0 ω)
    have h0 : Exec (flushStep B Q w i) ((q, P), hs) ω
        ((q, P), move B hs (bmap (flushAct i) B P)) 0 1 := Exec.step
    rw [move_eq_bzip, bzip_bzip_bmap'] at h1
    rw [move_eq_bzip] at h0
    rw [List.length_cons, Nat.add_comm]
    exact .seq h0 h1

theorem widen_step_exec (δ : Q → B.data Window → Q × B.data (Act w)) (s : State B Q)
    (P : Pend B w) (ω : Cost.Stream) :
    Exec (widen (.step δ)) ((s.1, P), s.2) ω
      (((update δ s).1, bmap pendOf B (δ s.1 (view B s.2)).2), (update δ s).2) 0 (1 + (w - 1)) := by
  have h2 := flushAll_exec (flushList w) (δ s.1 (view B s.2)).1
    (bmap pendOf B (δ s.1 (view B s.2)).2) (move B s.2 (bmap firstAct B (δ s.1 (view B s.2)).2))
    (shiftBits 0 ω)
  rw [move_eq_bzip, bzip_bzip_bmap, bzip_congr (fun h a => flushHead_sim h a),
    ← move_eq_bzip, ← move_eq_bzip] at h2
  simp only [flushList, List.length_range'] at h2
  have h0 : Exec (Code.step (B := B) (w := 1) fun (q : Q × Pend B w) v =>
      let d := δ q.1 v
      ((d.1, bmap pendOf B d.2), bmap firstAct B d.2)) ((s.1, P), s.2) ω
      (((δ s.1 (view B s.2)).1, bmap pendOf B (δ s.1 (view B s.2)).2),
        move B s.2 (bmap firstAct B (δ s.1 (view B s.2)).2)) 0 1 := Exec.step
  exact .seq h0 h2

/-- **Width decomposition.** Every execution of width `w` is followed by the widened code with the
same heads, control, draws and stream; the extra control component holds stored words. A tick
becomes at most `max w 1` ticks. -/
theorem widen_exec {c : Code B w Q} {s t : State B Q} {ω : Cost.Stream} {n d : ℕ}
    (h : Exec c s ω t n d) : ∀ P : Pend B w, ∃ (P' : Pend B w) (d' : ℕ),
      Exec (widen c) ((s.1, P), s.2) ω ((t.1, P'), t.2) n d' ∧ d' ≤ (w - 1 + 1) * d := by
  induction h with
  | skip => exact fun P => ⟨P, 0, .skip, Nat.zero_le _⟩
  | @step s ω δ =>
    intro P
    exact ⟨_, _, widen_step_exec δ s P ω, by omega⟩
  | @draw s ω δ =>
    intro P
    exact ⟨P, 1, Exec.draw (δ := fun q x => (δ q.1 x, q.2)), by
      have := Nat.le_add_left 1 (w - 1); simp⟩
  | seq _ _ ih₁ ih₂ =>
    intro P
    obtain ⟨P₁, d₁, h₁, hd₁⟩ := ih₁ P
    obtain ⟨P₂, d₂, h₂, hd₂⟩ := ih₂ P₁
    exact ⟨P₂, d₁ + d₂, .seq h₁ h₂, by rw [Nat.mul_add]; omega⟩
  | @branch s ω t n c p q f _ ih =>
    intro P
    obtain ⟨P₁, d₁, h₁, hd₁⟩ := ih P
    rw [widen_ite] at h₁
    refine ⟨P₁, d₁ + 1, .branch h₁, ?_⟩
    rw [Nat.mul_add]
    have := Nat.le_add_left 1 (w - 1)
    omega
  | @done s ω p f hf =>
    intro P
    exact ⟨P, 1, .done (p := widen p) (f := fun (q : Q × Pend B w) v => f q.1 v) hf, by omega⟩
  | @more s ω t u n m c d p f hf _ _ ih₁ ih₂ =>
    intro P
    obtain ⟨P₁, d₁, h₁, hd₁⟩ := ih₁ P
    obtain ⟨P₂, d₂, h₂, hd₂⟩ := ih₂ P₁
    refine ⟨P₂, d₁ + d₂ + 1, .more (f := fun (q : Q × Pend B w) v => f q.1 v) hf h₁ h₂, ?_⟩
    rw [Nat.mul_add, Nat.mul_add]
    have := Nat.le_add_left 1 (w - 1)
    omega

/-- From a bank run of time `T` (charged at `rate B w ≥ 1` per tick), the widened code takes at
most `max w 1 · T` ticks. -/
theorem widen_of_runs {c : Code B w Q} {s t : State B Q} {ω : Cost.Stream} {n T : ℕ}
    (h : MultiTape.Runs c s ω t n T) (P : Pend B w) : ∃ (P' : Pend B w) (d' : ℕ),
      Exec (widen c) ((s.1, P), s.2) ω ((t.1, P'), t.2) n d' ∧ d' ≤ (w - 1 + 1) * T := by
  obtain ⟨d, hd, rfl⟩ := h
  obtain ⟨P', d', h', hle⟩ := widen_exec hd P
  refine ⟨P', d', h', hle.trans (Nat.mul_le_mul_left _ ?_)⟩
  exact Nat.le_mul_of_pos_left d (by unfold rate; omega)

end Widen

/-! ## 4. Input generation of one branch

On two heads (source, target): copy the source into the target while reading it, append a fixed
word, and rewind both heads. -/

section Generate

/-- Source and target heads. -/
abbrev GB := Bank.pair .one .one

def copyLoop : Code GB 1 Unit :=
  .loop (fun _ v => v.1.2.1.isSome) (.step fun _ v => ((), .next, .put (v.1.2.1.getD false)))

theorem copyLoop_exec (P T F : List Bool) :
    Pure copyLoop ((), ⟨P, F⟩, ⟨T, []⟩) ((), ⟨F.reverse ++ P, []⟩, ⟨F.reverse ++ T, []⟩)
      (2 * F.length + 1) := by
  induction F generalizing P T with
  | nil => exact fun _ => .done rfl
  | cons x F ih =>
    have h := ih (x :: P) (x :: T)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons] at h ⊢
    rw [show 2 * (F.length + 1) + 1 = 1 + (2 * F.length + 1) + 1 by omega]
    exact Pure.more (B := GB) (t := ((), ⟨x :: P, F⟩, ⟨x :: T, []⟩)) rfl (fun _ => .step) h

/-- Append a fixed word at the target. -/
def putList : List Bool → Code GB 1 Unit
  | [] => .skip
  | x :: xs => .seq (.step fun _ _ => ((), .stay, .put x)) (putList xs)

theorem putList_exec (S : Head) (T : List Bool) (xs : List Bool) :
    Pure (putList xs) ((), S, ⟨T, []⟩) ((), S, ⟨xs.reverse ++ T, []⟩) xs.length := by
  induction xs generalizing T with
  | nil => exact fun _ => .skip
  | cons x xs ih =>
    have h := ih (x :: T)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons] at h ⊢
    rw [Nat.add_comm]
    have h0 : Pure (B := GB) (w := 1) (.step fun (_ : Unit) _ => ((), .stay, .put x))
        ((), S, ⟨T, []⟩) ((), S, ⟨x :: T, []⟩) 1 := fun _ => by
      obtain ⟨l, r⟩ := S
      exact Exec.step
    exact Pure.seq h0 h

def rewindSrc : Code GB 1 Unit := lift (Lens.fst .one .one) (CLens.id Unit) (rewind 1)
def rewindTgt : Code GB 1 Unit := lift (Lens.snd .one .one) (CLens.id Unit) (rewind 1)

/-- The generator of a branch input: the source followed by a fixed word. -/
def genCode (suffix : List Bool) : Code GB 1 Unit :=
  .seq copyLoop (.seq (putList suffix) (.seq rewindTgt rewindSrc))

/-- Ticks of the generator for a source of length `n` and a fixed word of length `s`. -/
def genTicks (n s : ℕ) : ℕ := (2 * n + 1) + (s + ((2 * (s + n) + 1) + (2 * n + 1)))

theorem genCode_exec (src suffix : List Bool) :
    Pure (genCode suffix) ((), ⟨[], src⟩, ⟨[], []⟩) ((), ⟨[], src⟩, ⟨[], src ++ suffix⟩)
      (genTicks src.length suffix.length) := by
  have h1 := copyLoop_exec [] [] src
  have h2 := putList_exec ⟨src.reverse ++ [], []⟩ (src.reverse ++ []) suffix
  have h3 := lift_pure (Lens.snd .one .one) (CLens.id Unit) ()
    (⟨src.reverse ++ [], []⟩, ⟨[], []⟩) (rewind_exec (w := 1) (suffix.reverse ++ src.reverse) [])
  have h4 := lift_pure (Lens.fst .one .one) (CLens.id Unit) ()
    (⟨[], []⟩, ⟨[], src ++ suffix⟩) (rewind_exec (w := 1) src.reverse [])
  simp only [List.append_nil, List.length_append, List.length_reverse, List.reverse_append,
    List.reverse_reverse] at h1 h2 h3 h4
  exact Pure.seq h1 (Pure.seq h2 (Pure.seq h3 h4))

end Generate

/-! ## 5. The decision program of one branch -/

section TrivialCone

open LinearFiber.SerialTracks (bank Ctrl P S initial output build)
open LinearFiber.Arithmetic (rest)

variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ)

theorem tail_of_seq₂ {p r t₂ : Cost.Prog} {s u tf : Cost.Tape} {ω : Cost.Stream}
    {a n c : ℕ} (hp : Cost.Runs p s ω u 0 a)
    (h : Cost.Runs (.seq (.seq p r) t₂) s ω tf n c) :
    Cost.Runs (.seq r t₂) u ω tf n (c - a) ∧ a ≤ c := by
  cases h with
  | seq h₁ h₂ =>
    cases h₁ with
    | seq h₀ h₀' =>
      obtain ⟨rfl, rfl, rfl⟩ := hp.unique h₀
      have h0 : shiftBits 0 ω = ω := funext fun i => by simp [shiftBits]
      rw [h0] at h₀'
      simp only [Nat.zero_add] at h₂ ⊢
      refine ⟨?_, by omega⟩
      convert Cost.Runs.seq h₀' h₂ using 1
      omega

/-- `Bounded.stdProg G` without its initial scan. -/
noncomputable def stdSuffix : Cost.Prog :=
  .seq (Prepare.fullPrepareStage G).prog (OrdinaryMain.stdTail G)

theorem stdSuffix_runs (r : Fin k → ℤ) (ω : Cost.Stream) :
    Cost.Runs (stdSuffix G) ⟨rest (InputEncoding.inputCells G r) [], [], false⟩ ω
      ⟨rest (Bounded.stdOut G r) [], [], decide (Partition.partitionBoxes G r ≠ [])⟩ 0
      (Bounded.stdTime G r - OrdinaryMain.prepScanTime G r) := by
  have h := Bounded.stdProg_runs G r ω
  rw [show Bounded.stdProg G = .seq (.seq (.scan (.step .right))
    (Prepare.fullPrepareStage G).prog) (OrdinaryMain.stdTail G) from rfl] at h
  exact (tail_of_seq₂ (Arithmetic.runs_toRest (InputEncoding.inputCells G r) [] false ω) h).1

/-- Trivial cone: linear converter, then `stdProg` without its scan, lifted to the output heads. -/
noncomputable def trivProg : P k (Prepare.W G) :=
  .seq (build k (Prepare.W G)) (AlignmentBounds.lift (compile (stdSuffix G)))

/-- Time of the trivial-cone program on the bank. -/
noncomputable def trivTime (r : Fin k → ℤ) : ℕ :=
  AlignmentBounds.prepConvTime G r +
    AlignmentBounds.prepRate G * (Bounded.stdTime G r - OrdinaryMain.prepScanTime G r)

theorem trivProg_runs (r : Fin k → ℤ) (ω : Cost.Stream) :
    ∃ t, MultiTape.Runs (trivProg G) (initial r) ω t 0 (trivTime G r) ∧
      output t = encode ⟨rest (Bounded.stdOut G r) [], [],
        decide (Partition.partitionBoxes G r ≠ [])⟩ := by
  obtain ⟨u, hu, he⟩ := (AlignmentBounds.prepConvTime_spec G r).1
  exact ⟨_, AlignmentBounds.runs_seq_lift (AlignmentBounds.runs_replay hu ω) he
    (stdSuffix_runs G r ω), rfl⟩

/-- Time of the nontrivial-cone program on the bank. -/
noncomputable def auxBankTime (r : Fin k → ℤ) : ℕ :=
  AlignmentBounds.auxConvTime G r +
    AlignmentBounds.auxRate G * (Main.auxTime G r - OrdinaryMain.auxScanTime G r)

end TrivialCone

section Branch

open Classical
open LinearFiber.SerialTracks (bank Ctrl P S initial output build blank)
open LinearFiber.Arithmetic (rest)
open LinearFiber.InputEncoding (ordTuple)
open LinearFiber.Signed

variable {k l m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)

/-- The region of a branch. -/
abbrev Reg (k l m : ℕ) := bank (k + l + m + m)

/-- Control of a region: the converter control and the words stored by both widened codes. -/
abbrev RQ (σ : Fin m → Bool) :=
  Ctrl (k + l + m + m) × Pend (Reg k l m) (Prepare.W (signMat A H σ)) ×
    Pend (Reg k l m) (Prepare.W (Main.auxMat (signMat A H σ)))

/-- Control of a branch code: the two fold bits and the region control. -/
abbrev BQ (σ : Fin m → Bool) := (Bool × Bool) × RQ A H σ

/-- The source head and one region. -/
abbrev BB (k l m : ℕ) := Bank.pair .one (Reg k l m)

def genLens : Lens GB (BB k l m) 1 := Lens.prod (Lens.id .one) (Lens.fst .one _)

def trivC (σ : Fin m → Bool) :
    CLens (Ctrl (k + l + m + m) × Pend (Reg k l m) (Prepare.W (signMat A H σ))) (BQ A H σ) where
  get := fun q => (q.2.1, q.2.2.1)
  set := fun x q => (q.1, (x.1, x.2, q.2.2.2))
  get_set _ _ := rfl
  set_set _ _ _ := rfl

def auxC (σ : Fin m → Bool) :
    CLens (Ctrl (k + l + m + m) × Pend (Reg k l m) (Prepare.W (Main.auxMat (signMat A H σ))))
      (BQ A H σ) where
  get := fun q => (q.2.1, q.2.2.2)
  set := fun x q => (q.1, (x.1, q.2.2.1, x.2))
  get_set _ _ := rfl
  set_set _ _ _ := rfl

/-- One tick: fold the register bit of the region into the two bits. -/
def accStep (σ : Fin m → Bool) (tr : Bool) : Code (BB k l m) 1 (BQ A H σ) :=
  .step fun q _ => (((q.1.1 || (!tr && q.2.1.2), q.1.2 || (tr && q.2.1.2)), q.2),
    bconst .stay _)

/-- **The code of one branch.** Generate `ordTuple (signRhs b h σ)` in the region, decide the
branch there with the widened code of its cone type, and fold the register bit. -/
noncomputable def branchCode (σ : Fin m → Bool) : Code (BB k l m) 1 (BQ A H σ) :=
  .seq (lift genLens (CLens.unit _) (genCode (BranchInput.signSuffix σ)))
    (.seq (if trivialBranch A H σ then
        lift (Lens.snd .one _) (trivC A H σ) (widen (trivProg (signMat A H σ)))
      else lift (Lens.snd .one _) (auxC A H σ)
        (widen (AlignmentBounds.alignAuxProg (signMat A H σ))))
      (accStep A H σ (trivialBranch A H σ)))

/-- Fresh region heads. -/
def regionBlank : (Reg k l m).data Head := (blank, blank, fun _ => blank, blank, blank)

/-- Initial converter control. -/
def ctrl0 : Ctrl (k + l + m + m) := (fun _ => false, false)

/-- What a region holds after its branch: the register bit is the nonemptiness of the branch
fiber, and the output heads hold the trivial-cone output `stdOut` or the auxiliary output. -/
def RegionOK (σ : Fin m → Bool) (b : Fin k → ℤ) (h : Fin l → ℤ) (u : S (k + l + m + m)) : Prop :=
  u.1.2 = decide (branchFiber A H b h σ).Nonempty ∧
  (trivialBranch A H σ = true →
    output u =
      MultiTape.encode ⟨rest (Bounded.stdOut (signMat A H σ) (signRhs b h σ)) [], [], u.1.2⟩) ∧
  (trivialBranch A H σ = false →
    output u = MultiTape.encode ⟨rest ((Main.auxStage (signMat A H σ)).out
      (Main.inputTape (signMat A H σ) (signRhs b h σ))) [], [], u.1.2⟩)

/-- Ticks of the decision code of a branch, after widening. -/
noncomputable def branchTicks (σ : Fin m → Bool) (b : Fin k → ℤ) (h : Fin l → ℤ) : ℕ :=
  if trivialBranch A H σ then
    (Prepare.W (signMat A H σ) - 1 + 1) * trivTime (signMat A H σ) (signRhs b h σ)
  else (Prepare.W (Main.auxMat (signMat A H σ)) - 1 + 1) *
    auxBankTime (signMat A H σ) (signRhs b h σ)

theorem accStep_exec (σ : Fin m → Bool) (tr : Bool) (acc : Bool × Bool) (q : RQ A H σ)
    (hs : (BB k l m).data Head) (ω : Cost.Stream) :
    Exec (accStep A H σ tr) ((acc, q), hs) ω
      (((acc.1 || (!tr && q.1.2), acc.2 || (tr && q.1.2)), q), hs) 0 1 := by
  have e : update (B := BB k l m) (fun (q : BQ A H σ) (_ : (BB k l m).data Window) =>
      (((q.1.1 || (!tr && q.2.1.2), q.1.2 || (tr && q.2.1.2)), q.2),
        (bconst .stay (BB k l m) : (BB k l m).data (Act 1)))) ((acc, q), hs) =
      (((acc.1 || (!tr && q.1.2), acc.2 || (tr && q.1.2)), q), hs) :=
    Prod.ext rfl (move_stay _ hs)
  rw [← e]
  exact Exec.step

variable {A H}

theorem triv_bit {σ : Fin m → Bool} (hσ : trivialBranch A H σ = true) (b : Fin k → ℤ)
    (h : Fin l → ℤ) :
    decide (Partition.partitionBoxes (signMat A H σ) (signRhs b h σ) ≠ []) =
      decide (branchFiber A H b h σ).Nonempty := by
  have h1 := Bounded.stdProg_runs (signMat A H σ) (signRhs b h σ) Bounded.zeroStream
  have h2 := (branch_runs b h σ Bounded.zeroStream).1 hσ
  exact congrArg Cost.Tape.bit (h2.unique h1).1

theorem aux_bit (σ : Fin m → Bool) (b : Fin k → ℤ) (h : Fin l → ℤ) :
    (Main.auxStage (signMat A H σ)).bit (Main.inputTape (signMat A H σ) (signRhs b h σ)) =
      decide (branchFiber A H b h σ).Nonempty := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact Main.auxStage_bit _ _

/-- **One branch.** From the source `ordTuple (Fin.append b h)` and a fresh region, the branch code
reads no random bits, restores the source, leaves the region as in `RegionOK`, and folds the bit
`[branch fiber nonempty]` into the first bit (nontrivial cone) or the second bit (trivial cone). -/
theorem branchCode_exec (σ : Fin m → Bool) (b : Fin k → ℤ) (h : Fin l → ℤ) (acc : Bool × Bool)
    (pt : Pend (Reg k l m) (Prepare.W (signMat A H σ)))
    (pa : Pend (Reg k l m) (Prepare.W (Main.auxMat (signMat A H σ)))) (ω : Cost.Stream) :
    ∃ (u : S (k + l + m + m)) (pt' : Pend (Reg k l m) (Prepare.W (signMat A H σ)))
      (pa' : Pend (Reg k l m) (Prepare.W (Main.auxMat (signMat A H σ)))) (d : ℕ),
      Exec (branchCode A H σ) ((acc, (ctrl0, pt, pa)),
          (⟨[], ordTuple (Fin.append b h)⟩, regionBlank)) ω
        (((acc.1 || (!trivialBranch A H σ && decide (branchFiber A H b h σ).Nonempty),
            acc.2 || (trivialBranch A H σ && decide (branchFiber A H b h σ).Nonempty)),
          (u.1, pt', pa')), (⟨[], ordTuple (Fin.append b h)⟩, u.2)) 0 d ∧
      RegionOK A H σ b h u ∧
      d ≤ genTicks (ordTuple (Fin.append b h)).length (BranchInput.signSuffix σ).length +
        branchTicks A H σ b h + 1 := by
  set src : Head := ⟨[], ordTuple (Fin.append b h)⟩
  have hg := lift_pure (genLens (k := k) (l := l) (m := m)) (CLens.unit (BQ A H σ))
    (acc, (ctrl0, pt, pa)) (src, regionBlank)
    (genCode_exec (ordTuple (Fin.append b h)) (BranchInput.signSuffix σ)) ω
  rw [← BranchInput.ordTuple_signRhs] at hg
  cases hσ : trivialBranch A H σ
  · obtain ⟨t, ht, he⟩ :=
      AlignmentBounds.alignAuxProg_runs (signMat A H σ) (signRhs b h σ) (shiftBits 0 ω)
    obtain ⟨P', d', hx, hd'⟩ := widen_of_runs ht pa
    have hl := lift_exec (Lens.snd .one (Reg k l m)) (auxC A H σ) (acc, (ctrl0, pt, pa))
      (src, (initial (signRhs b h σ)).2) hx
    have hbit : t.1.2 = decide (branchFiber A H b h σ).Nonempty := by
      have := congrArg Prod.fst he
      simp only [output, MultiTape.encode, AlignmentBounds.auxFinal] at this
      rw [this, aux_bit]
    have ha := accStep_exec A H σ false acc (t.1, pt, P') (src, t.2) (shiftBits 0 (shiftBits 0 ω))
    refine ⟨t, pt, P', genTicks (ordTuple (Fin.append b h)).length
      (BranchInput.signSuffix σ).length + (d' + 1), ?_,
      ⟨hbit, fun h' => by simp [hσ] at h', fun _ => ?_⟩, ?_⟩
    · rw [hbit] at ha
      simp only [branchCode, hσ, Bool.false_eq_true, ite_false]
      exact .seq hg (.seq hl ha)
    · rw [he, hbit]
      simp only [AlignmentBounds.auxFinal, aux_bit]
    · simp only [branchTicks, hσ, Bool.false_eq_true, ite_false, auxBankTime]
      have := hd'
      omega
  · obtain ⟨t, ht, he⟩ := trivProg_runs (signMat A H σ) (signRhs b h σ) (shiftBits 0 ω)
    obtain ⟨P', d', hx, hd'⟩ := widen_of_runs ht pt
    have hl := lift_exec (Lens.snd .one (Reg k l m)) (trivC A H σ) (acc, (ctrl0, pt, pa))
      (src, (initial (signRhs b h σ)).2) hx
    have hbit : t.1.2 = decide (branchFiber A H b h σ).Nonempty := by
      have := congrArg Prod.fst he
      simp only [output, MultiTape.encode] at this
      rw [this, triv_bit hσ]
    have ha := accStep_exec A H σ true acc (t.1, P', pa) (src, t.2) (shiftBits 0 (shiftBits 0 ω))
    refine ⟨t, P', pa, genTicks (ordTuple (Fin.append b h)).length
      (BranchInput.signSuffix σ).length + (d' + 1), ?_,
      ⟨hbit, fun _ => ?_, fun h' => by simp [hσ] at h'⟩, ?_⟩
    · rw [hbit] at ha
      simp only [branchCode, hσ, ite_true]
      exact .seq hg (.seq hl ha)
    · rw [he, hbit, triv_bit hσ]
    · simp only [branchTicks, hσ, ite_true]
      have := hd'
      omega

end Branch

/-! ## 6. All branches, one fresh region each -/

section AllBranches

open Classical
open LinearFiber.SerialTracks (bank Ctrl S blank)
open LinearFiber.InputEncoding (ordTuple)
open LinearFiber.Signed

variable {k l m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)

/-- One region per branch of the list (and an unused head at the end). -/
def RB (k l m : ℕ) : List (Fin m → Bool) → Bank
  | [] => .one
  | _ :: σs => .pair (Reg k l m) (RB k l m σs)

/-- Region controls of a list of branches. -/
def QL : List (Fin m → Bool) → Type
  | [] => Unit
  | σ :: σs => RQ A H σ × QL σs

instance instFiniteQL : ∀ σs : List (Fin m → Bool), Finite (QL A H σs)
  | [] => inferInstanceAs (Finite Unit)
  | σ :: σs => haveI := instFiniteQL σs; inferInstanceAs (Finite (RQ A H σ × QL A H σs))

def headC (σ : Fin m → Bool) (σs : List (Fin m → Bool)) :
    CLens (BQ A H σ) ((Bool × Bool) × QL A H (σ :: σs)) where
  get := fun q => (q.1, q.2.1)
  set := fun x q => (x.1, (x.2, q.2.2))
  get_set _ _ := rfl
  set_set _ _ _ := rfl

def tailC (σ : Fin m → Bool) (σs : List (Fin m → Bool)) :
    CLens ((Bool × Bool) × QL A H σs) ((Bool × Bool) × QL A H (σ :: σs)) where
  get := fun q => (q.1, q.2.2)
  set := fun x q => (x.1, (q.2.1, x.2))
  get_set _ _ := rfl
  set_set _ _ _ := rfl

/-- The branches of the list in order, each in its own region. -/
noncomputable def listCode :
    (σs : List (Fin m → Bool)) → Code (.pair .one (RB k l m σs)) 1 ((Bool × Bool) × QL A H σs)
  | [] => .skip
  | σ :: σs => .seq
      (lift (Lens.prod (Lens.id .one) (Lens.fst (Reg k l m) (RB k l m σs))) (headC A H σ σs)
        (branchCode A H σ))
      (lift (Lens.prod (Lens.id .one) (Lens.snd (Reg k l m) (RB k l m σs))) (tailC A H σ σs)
        (listCode σs))

def initQ : (σs : List (Fin m → Bool)) → QL A H σs
  | [] => ()
  | _ :: σs => ((ctrl0, bconst none _, bconst none _), initQ σs)

def initH : (σs : List (Fin m → Bool)) → (RB k l m σs).data Head
  | [] => blank
  | _ :: σs => (regionBlank, initH σs)

/-- Every region is as in `RegionOK`. -/
def AllOK (b : Fin k → ℤ) (h : Fin l → ℤ) :
    (σs : List (Fin m → Bool)) → QL A H σs → (RB k l m σs).data Head → Prop
  | [], _, _ => True
  | σ :: σs, q, hs => RegionOK A H σ b h (q.1.1, hs.1) ∧ AllOK b h σs q.2 hs.2

/-- The two fold bits after a list of branches. -/
noncomputable def foldAcc (b : Fin k → ℤ) (h : Fin l → ℤ) (σs : List (Fin m → Bool))
    (acc : Bool × Bool) : Bool × Bool :=
  σs.foldl (fun a σ => (a.1 || (!trivialBranch A H σ && decide (branchFiber A H b h σ).Nonempty),
    a.2 || (trivialBranch A H σ && decide (branchFiber A H b h σ).Nonempty))) acc

/-- Tick bound of a list of branches. -/
noncomputable def listTicks (b : Fin k → ℤ) (h : Fin l → ℤ) (σs : List (Fin m → Bool)) : ℕ :=
  (σs.map fun σ => genTicks (ordTuple (Fin.append b h)).length (BranchInput.signSuffix σ).length +
    branchTicks A H σ b h + 1).sum

variable {A H}

theorem listCode_exec (b : Fin k → ℤ) (h : Fin l → ℤ) :
    ∀ (σs : List (Fin m → Bool)) (acc : Bool × Bool) (ω : Cost.Stream),
      ∃ (qs : QL A H σs) (hds : (RB k l m σs).data Head) (d : ℕ),
        Exec (listCode A H σs) ((acc, initQ A H σs), (⟨[], ordTuple (Fin.append b h)⟩, initH σs)) ω
          ((foldAcc A H b h σs acc, qs), (⟨[], ordTuple (Fin.append b h)⟩, hds)) 0 d ∧
        AllOK A H b h σs qs hds ∧ d ≤ listTicks A H b h σs
  | [], acc, _ => ⟨(), blank, 0, .skip, trivial, Nat.zero_le _⟩
  | σ :: σs, acc, ω => by
    obtain ⟨u, pt', pa', d₁, h₁, hok, hd₁⟩ :=
      branchCode_exec σ b h acc (bconst none _) (bconst none _) ω
    have l₁ := lift_exec (Lens.prod (Lens.id .one) (Lens.fst (Reg k l m) (RB k l m σs)))
      (headC A H σ σs) (acc, initQ A H (σ :: σs))
      ((⟨[], ordTuple (Fin.append b h)⟩ : Head), initH (k := k) (l := l) (σ :: σs)) h₁
    obtain ⟨qs, hds, d₂, h₂, hok₂, hd₂⟩ := listCode_exec b h σs
      ((acc.1 || (!trivialBranch A H σ && decide (branchFiber A H b h σ).Nonempty),
        acc.2 || (trivialBranch A H σ && decide (branchFiber A H b h σ).Nonempty)))
      (shiftBits 0 ω)
    have l₂ := lift_exec (Lens.prod (Lens.id .one) (Lens.snd (Reg k l m) (RB k l m σs)))
      (tailC A H σ σs)
      ((acc.1 || (!trivialBranch A H σ && decide (branchFiber A H b h σ).Nonempty),
        acc.2 || (trivialBranch A H σ && decide (branchFiber A H b h σ).Nonempty)),
        ((u.1, pt', pa'), initQ A H σs))
      ((⟨[], ordTuple (Fin.append b h)⟩ : Head), (u.2, initH (k := k) (l := l) σs)) h₂
    refine ⟨((u.1, pt', pa'), qs), (u.2, hds), d₁ + d₂, .seq l₁ l₂, ⟨hok, hok₂⟩, ?_⟩
    simp only [listTicks, List.map_cons, List.sum_cons] at hd₂ ⊢
    omega

end AllBranches

/-! ## 7. Classification by the two fold bits -/

section Classify

open Classical
open LinearFiber.Signed

variable {k l m : ℕ} {A : Matrix (Fin k) (Fin m) ℤ} {H : Matrix (Fin l) (Fin m) ℤ}

/-- The answer read from the two fold bits: a feasible nontrivial cone means infinite; otherwise a
nonempty trivial cone means finite; otherwise empty. -/
def decOf (a : Bool × Bool) : FiberClass :=
  if a.1 then .infinite else if a.2 then .finite else .empty

theorem foldAcc_iff (b : Fin k → ℤ) (h : Fin l → ℤ) (σs : List (Fin m → Bool)) :
    ∀ acc : Bool × Bool,
      ((foldAcc A H b h σs acc).1 = true ↔ acc.1 = true ∨
        ∃ σ ∈ σs, trivialBranch A H σ = false ∧ (branchFiber A H b h σ).Nonempty) ∧
      ((foldAcc A H b h σs acc).2 = true ↔ acc.2 = true ∨
        ∃ σ ∈ σs, trivialBranch A H σ = true ∧ (branchFiber A H b h σ).Nonempty) := by
  induction σs with
  | nil => intro acc; simp [foldAcc]
  | cons σ σs ih =>
    intro acc
    obtain ⟨ih₁, ih₂⟩ := ih
      (acc.1 || (!trivialBranch A H σ && decide (branchFiber A H b h σ).Nonempty),
        acc.2 || (trivialBranch A H σ && decide (branchFiber A H b h σ).Nonempty))
    have e : foldAcc A H b h (σ :: σs) acc = foldAcc A H b h σs
        (acc.1 || (!trivialBranch A H σ && decide (branchFiber A H b h σ).Nonempty),
          acc.2 || (trivialBranch A H σ && decide (branchFiber A H b h σ).Nonempty)) := rfl
    rw [e, ih₁, ih₂]
    constructor
    · constructor
      · rintro (h₀ | ⟨τ, hτ, h₁⟩)
        · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
            decide_eq_true_eq] at h₀
          rcases h₀ with h₀ | ⟨ht, hne⟩
          · exact Or.inl h₀
          · exact Or.inr ⟨σ, List.mem_cons_self, ht, hne⟩
        · exact Or.inr ⟨τ, List.mem_cons_of_mem _ hτ, h₁⟩
      · rintro (h₀ | ⟨τ, hτ, h₁⟩)
        · simp [h₀]
        · rcases List.mem_cons.1 hτ with rfl | hτ
          · left; simp [h₁]
          · exact Or.inr ⟨τ, hτ, h₁⟩
    · constructor
      · rintro (h₀ | ⟨τ, hτ, h₁⟩)
        · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₀
          rcases h₀ with h₀ | ⟨ht, hne⟩
          · exact Or.inl h₀
          · exact Or.inr ⟨σ, List.mem_cons_self, ht, hne⟩
        · exact Or.inr ⟨τ, List.mem_cons_of_mem _ hτ, h₁⟩
      · rintro (h₀ | ⟨τ, hτ, h₁⟩)
        · simp [h₀]
        · rcases List.mem_cons.1 hτ with rfl | hτ
          · left; simp [h₁]
          · exact Or.inr ⟨τ, hτ, h₁⟩

theorem ite_t {α : Type*} {c : Prop} [Decidable c] (hc : c) (a b : α) :
    (if c then a else b) = a := by simp [hc]

theorem ite_f {α : Type*} {c : Prop} [Decidable c] (hc : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [hc]

variable (A H) in
/-- The class of one branch. -/
noncomputable def branchClass (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) : FiberClass :=
  if (branchFiber A H b h σ).Nonempty then
    (if trivialBranch A H σ then .finite else .infinite)
  else .empty

theorem branchClass_classifies (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) :
    ClassifiesAs (branchFiber A H b h σ) (branchClass A H b h σ) := by
  unfold branchClass
  by_cases hne : (branchFiber A H b h σ).Nonempty
  · have hi := Cone.fiber_infinite_iff hne
    cases hσ : trivialBranch A H σ
    · simp only [hne, ↓reduceIte, Bool.false_eq_true]
      exact hi.2 hσ
    · simp only [hne, ↓reduceIte]
      refine ⟨Set.not_infinite.1 fun hinf => ?_, hne⟩
      have := hi.1 hinf
      unfold trivialBranch at hσ
      simp [hσ] at this
  · simp only [hne, ↓reduceIte]
    exact Set.not_nonempty_iff_eq_empty.1 hne

/-- **Correct classification from the fold bits** of all `2^m` branches. -/
theorem decOf_classifies (b : Fin k → ℤ) (h : Fin l → ℤ) :
    ClassifiesAs (ineqSet A H b h) (decOf (foldAcc A H b h (allSigns m) (false, false))) := by
  have key : decOf (foldAcc A H b h (allSigns m) (false, false)) =
      combineClass (branchClass A H b h) := by
    obtain ⟨h1, h2⟩ := foldAcc_iff (A := A) (H := H) b h (allSigns m) (false, false)
    simp only [Bool.false_eq_true, false_or, mem_allSigns, true_and] at h1 h2
    unfold decOf combineClass branchClass
    by_cases hi : ∃ σ, trivialBranch A H σ = false ∧ (branchFiber A H b h σ).Nonempty
    · obtain ⟨σ, hσ, hne⟩ := hi
      rw [ite_t (h1.2 ⟨σ, hσ, hne⟩), ite_t ⟨σ, by simp [hne, hσ]⟩]
    · have hf1 : (foldAcc A H b h (allSigns m) (false, false)).1 = false := by
        simpa using mt h1.1 hi
      have hn : ¬∃ σ, (if (branchFiber A H b h σ).Nonempty then
          (if trivialBranch A H σ then FiberClass.finite else .infinite) else .empty) =
            .infinite := by
        rintro ⟨σ, hσ⟩
        by_cases hne : (branchFiber A H b h σ).Nonempty
        · cases ht : trivialBranch A H σ
          · exact hi ⟨σ, ht, hne⟩
          · simp [hne, ht] at hσ
        · simp [hne] at hσ
      rw [ite_f (by simp [hf1]), ite_f hn]
      by_cases hf : ∃ σ, trivialBranch A H σ = true ∧ (branchFiber A H b h σ).Nonempty
      · obtain ⟨σ, hσ, hne⟩ := hf
        rw [ite_t (h2.2 ⟨σ, hσ, hne⟩), ite_f]
        intro hall
        have := hall σ
        simp [hne, hσ] at this
      · have hf2 : (foldAcc A H b h (allSigns m) (false, false)).2 = false := by
          simpa using mt h2.1 hf
        rw [ite_f (by simp [hf2]), ite_t]
        intro σ
        by_cases hne : (branchFiber A H b h σ).Nonempty
        · cases ht : trivialBranch A H σ
          · exact absurd ⟨σ, ht, hne⟩ hi
          · exact absurd ⟨σ, ht, hne⟩ hf
        · simp [hne]
  rw [key]
  exact classifiesAs_ineqSet (branchClass_classifies b h)

end Classify

/-! ## 8. The code of all branches: execution, answer and linear time -/

section Main

open Classical
open LinearFiber.SerialTracks (bank Ctrl S blank)
open LinearFiber.InputEncoding (ordTuple)
open LinearFiber.Signed

variable {k l m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)

/-- The bank: the source head and the regions of all `2^m` branches. -/
noncomputable abbrev SB (k l m : ℕ) := Bank.pair .one (RB k l m (allSigns m))

/-- Its control: the two fold bits and the region controls. -/
noncomputable abbrev SQ := (Bool × Bool) × QL A H (allSigns m)

/-- **The code.** Depends only on `A` and `H`. -/
noncomputable def signedCode : Code (SB k l m) 1 (SQ A H) := listCode A H (allSigns m)

/-- The start: `ordTuple (Fin.append b h)` on the source, fresh regions, fold bits `false`. -/
noncomputable def initState (b : Fin k → ℤ) (h : Fin l → ℤ) : State (SB k l m) (SQ A H) :=
  (((false, false), initQ A H (allSigns m)), (⟨[], ordTuple (Fin.append b h)⟩, initH _))

/-- The answer read from the control. -/
noncomputable def answer (q : SQ A H) : FiberClass := decOf q.1

/-- Constant of the auxiliary-stage time bound. -/
noncomputable def auxTimeConst {k' m' : ℕ} (G : Matrix (Fin k') (Fin m') ℤ) : ℕ :=
  Classical.choose (Main.auxTime_le G)

/-- Constant of one branch (both cone types added; only one is used). -/
noncomputable def branchConst (σ : Fin m → Bool) : ℕ :=
  (Prepare.W (signMat A H σ) - 1 + 1) *
      (AlignmentBounds.prepRate (signMat A H σ) * 11 +
        AlignmentBounds.prepRate (signMat A H σ) * Bounded.stdConst (signMat A H σ)) +
    (Prepare.W (Main.auxMat (signMat A H σ)) - 1 + 1) *
      (AlignmentBounds.auxRate (signMat A H σ) * (18 + 6 * (Main.padConst (signMat A H σ) - 2)) +
        AlignmentBounds.auxRate (signMat A H σ) * auxTimeConst (signMat A H σ))

/-- Constant of the whole code. -/
noncomputable def signedBankConst : ℕ :=
  rate (SB k l m) 1 * ∑ σ : Fin m → Bool, ((27 + 30 * m) + branchConst A H σ * (1 + 3 * m) + 1)

variable {A H}

theorem branchTicks_le (σ : Fin m → Bool) (b : Fin k → ℤ) (h : Fin l → ℤ) :
    branchTicks A H σ b h ≤ branchConst A H σ * inputLen (signRhs b h σ) := by
  set G := signMat A H σ
  set r := signRhs b h σ
  unfold branchTicks branchConst
  cases hσ : trivialBranch A H σ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 := (AlignmentBounds.auxConvTime_spec G r).2
    have h2 : Main.auxTime G r - OrdinaryMain.auxScanTime G r ≤ auxTimeConst G * inputLen r :=
      (Nat.sub_le _ _).trans (Classical.choose_spec (Main.auxTime_le G) r)
    have h3 : auxBankTime G r ≤ (AlignmentBounds.auxRate G * (18 + 6 * (Main.padConst G - 2)) +
        AlignmentBounds.auxRate G * auxTimeConst G) * inputLen r := by
      unfold auxBankTime
      have := Nat.mul_le_mul_left (AlignmentBounds.auxRate G) h2
      rw [Nat.add_mul, Nat.mul_assoc (AlignmentBounds.auxRate G) (auxTimeConst G)]
      omega
    calc _ ≤ (Prepare.W (Main.auxMat G) - 1 + 1) *
          ((AlignmentBounds.auxRate G * (18 + 6 * (Main.padConst G - 2)) +
            AlignmentBounds.auxRate G * auxTimeConst G) * inputLen r) :=
          Nat.mul_le_mul_left _ h3
      _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · simp only [↓reduceIte]
    have h1 := (AlignmentBounds.prepConvTime_spec G r).2
    have h2 : Bounded.stdTime G r - OrdinaryMain.prepScanTime G r ≤
        Bounded.stdConst G * inputLen r :=
      (Nat.sub_le _ _).trans (Bounded.stdTime_le_stdConst G r)
    have h3 : trivTime G r ≤ (AlignmentBounds.prepRate G * 11 +
        AlignmentBounds.prepRate G * Bounded.stdConst G) * inputLen r := by
      unfold trivTime
      have := Nat.mul_le_mul_left (AlignmentBounds.prepRate G) h2
      rw [Nat.add_mul, Nat.mul_assoc (AlignmentBounds.prepRate G) (Bounded.stdConst G)]
      omega
    calc _ ≤ (Prepare.W G - 1 + 1) * ((AlignmentBounds.prepRate G * 11 +
            AlignmentBounds.prepRate G * Bounded.stdConst G) * inputLen r) :=
          Nat.mul_le_mul_left _ h3
      _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem length_signSuffix_le (σ : Fin m → Bool) : (BranchInput.signSuffix σ).length ≤ 10 * m := by
  rw [BranchInput.length_signSuffix]
  have := (Finset.card_filter_le (Finset.univ : Finset (Fin m)) fun i => σ i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

theorem genTicks_le (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) :
    genTicks (ordTuple (Fin.append b h)).length (BranchInput.signSuffix σ).length ≤
      (27 + 30 * m) * inputLen (Fin.append b h) := by
  have h1 := (InputEncoding.length_ordTuple_bounds (Fin.append b h)).2
  have h2 := length_signSuffix_le σ
  have hL := one_le_inputLen (Fin.append b h)
  unfold genTicks
  have : 30 * m ≤ 30 * m * inputLen (Fin.append b h) := Nat.le_mul_of_pos_right _ hL
  rw [Nat.add_mul]
  omega

theorem listTicks_le (b : Fin k → ℤ) (h : Fin l → ℤ) :
    listTicks A H b h (allSigns m) ≤
      (∑ σ : Fin m → Bool, ((27 + 30 * m) + branchConst A H σ * (1 + 3 * m) + 1)) *
        inputLen (Fin.append b h) := by
  unfold listTicks allSigns
  rw [Finset.sum_map_toList, Finset.sum_mul]
  refine Finset.sum_le_sum fun σ _ => ?_
  have h1 := genTicks_le b h σ
  have h2 := (branchTicks_le σ b h).trans
    (Nat.mul_le_mul_left (branchConst A H σ) (inputLen_signRhs_le b h σ))
  have hL := one_le_inputLen (Fin.append b h)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

/-- **Execution of all branches.** For every input and every stream, the fixed code reads no
random bits, ends with the source restored, every region as in `RegionOK`, and the fold bits
`foldAcc … (allSigns m) (false, false)`, in time at most `signedBankConst A H · L`, charged at the
rate of the bank (width `1`). -/
theorem signedCode_runs (b : Fin k → ℤ) (h : Fin l → ℤ) (ω : Cost.Stream) :
    ∃ (t : State (SB k l m) (SQ A H)) (T : ℕ),
      MultiTape.Runs (signedCode A H) (initState A H b h) ω t 0 T ∧
      t.2.1 = ⟨[], ordTuple (Fin.append b h)⟩ ∧
      AllOK A H b h (allSigns m) t.1.2 t.2.2 ∧
      t.1.1 = foldAcc A H b h (allSigns m) (false, false) ∧
      T ≤ signedBankConst A H * inputLen (Fin.append b h) := by
  obtain ⟨qs, hds, d, hx, hok, hd⟩ := listCode_exec (A := A) (H := H) b h (allSigns m)
    (false, false) ω
  refine ⟨_, _, ⟨d, hx, rfl⟩, rfl, hok, rfl, ?_⟩
  unfold signedBankConst
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (hd.trans (listTicks_le b h))

/-- **The answer is correct**: it classifies `ineqSet A H b h`, and equals the decision of
`Signed.signedExec` and of `BinaryOutput.outSignedExec`. -/
theorem signedCode_answer (b : Fin k → ℤ) (h : Fin l → ℤ) :
    ClassifiesAs (ineqSet A H b h) (decOf (foldAcc A H b h (allSigns m) (false, false))) ∧
      decOf (foldAcc A H b h (allSigns m) (false, false)) = classOf (ineqSet A H b h) ∧
      decOf (foldAcc A H b h (allSigns m) (false, false)) = (signedExec A H (b, h)).decision ∧
      decOf (foldAcc A H b h (allSigns m) (false, false)) =
        (BinaryOutput.outSignedExec A H (b, h)).decision := by
  have hc := decOf_classifies (A := A) (H := H) b h
  exact ⟨hc, hc.eq_classOf, hc.unique ((ineqStatement_signedExec A H).classify (b, h)),
    hc.unique ((BinaryOutput.outSigned_spec A H).1.classify (b, h))⟩

/-- The first fold bit is `anyInfinite` of `Signed.signedExec`. -/
theorem foldAcc_fst_eq_anyInfinite (b : Fin k → ℤ) (h : Fin l → ℤ) :
    (foldAcc A H b h (allSigns m) (false, false)).1 = (ingredients A H).anyInfinite b h := by
  rw [Bool.eq_iff_iff, (foldAcc_iff b h (allSigns m) (false, false)).1, Ingredients.anyInfinite,
    decide_eq_true_iff]
  simp only [Bool.false_eq_true, false_or, mem_allSigns, true_and]
  refine exists_congr fun σ => and_congr_right fun _ => ?_
  exact (Main.auxStage_bit _ _).symm

/-- The second fold bit: some trivial-cone branch is nonempty. -/
theorem foldAcc_snd_iff (b : Fin k → ℤ) (h : Fin l → ℤ) :
    (foldAcc A H b h (allSigns m) (false, false)).2 = true ↔
      ∃ σ, trivialBranch A H σ = true ∧ (branchFiber A H b h σ).Nonempty := by
  rw [(foldAcc_iff b h (allSigns m) (false, false)).2]
  simp only [Bool.false_eq_true, false_or, mem_allSigns, true_and]

/-- **Main statement.** One fixed code of the independent-head model, depending only on `A, H`,
decides `ineqSet A H b h` from the ordinary binary input in time `O_{A,H}(L)` with no random
bits; the answer in its final control is the correct class. -/
theorem signedBank_decide :
    ∃ C : ℕ, ∀ (b : Fin k → ℤ) (h : Fin l → ℤ) (ω : Cost.Stream),
      ∃ (t : State (SB k l m) (SQ A H)) (T : ℕ),
        MultiTape.Runs (signedCode A H) (initState A H b h) ω t 0 T ∧
        T ≤ C * inputLen (Fin.append b h) ∧
        ClassifiesAs (ineqSet A H b h) (answer A H t.1) ∧
        answer A H t.1 = (signedExec A H (b, h)).decision := by
  refine ⟨signedBankConst A H, fun b h ω => ?_⟩
  obtain ⟨t, T, hr, -, -, hq, hT⟩ := signedCode_runs (A := A) (H := H) b h ω
  obtain ⟨hc, -, he, -⟩ := signedCode_answer (A := A) (H := H) b h
  refine ⟨t, T, hr, hT, ?_, ?_⟩ <;> unfold answer <;> rw [hq]
  · exact hc
  · exact he

end Main

/-! ## 9. Boundary examples -/

section Examples

open Classical
open LinearFiber.Signed

theorem answer_eq {k l m : ℕ} {A : Matrix (Fin k) (Fin m) ℤ} {H : Matrix (Fin l) (Fin m) ℤ}
    {b : Fin k → ℤ} {h : Fin l → ℤ} {c : FiberClass} (hc : ClassifiesAs (ineqSet A H b h) c) :
    decOf (foldAcc A H b h (allSigns m) (false, false)) = c :=
  (decOf_classifies b h).unique hc

theorem fst_of_decOf_infinite {a : Bool × Bool} (h : decOf a = .infinite) : a.1 = true := by
  unfold decOf at h
  cases h1 : a.1 <;> cases h2 : a.2 <;> simp_all

theorem bits_of_decOf_finite {a : Bool × Bool} (h : decOf a = .finite) :
    a.1 = false ∧ a.2 = true := by
  unfold decOf at h
  cases h1 : a.1 <;> cases h2 : a.2 <;> simp_all

theorem bits_of_decOf_empty {a : Bool × Bool} (h : decOf a = .empty) :
    a.1 = false ∧ a.2 = false := by
  unfold decOf at h
  cases h1 : a.1 <;> cases h2 : a.2 <;> simp_all

/-- Mixed, infinite: `x ≤ 5`. The negative branch has a nontrivial cone; the first fold bit is
set, and some nontrivial-cone branch is feasible. -/
example : decOf (foldAcc (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] 0 ![5] (allSigns 1)
      (false, false)) = .infinite ∧
    ∃ σ, trivialBranch (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] σ = false ∧
      (branchFiber (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] 0 ![5] σ).Nonempty := by
  have hne : (ineqSet (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] 0 ![5]).Nonempty :=
    ⟨![0], by simp [ineqSet]⟩
  have hinf := (Cone.ineqSet_infinite_iff hne).2 (by decide +kernel)
  have hd := answer_eq (c := .infinite) hinf
  refine ⟨hd, ?_⟩
  have := ((foldAcc_iff 0 ![5] (allSigns 1) (false, false)).1).1 (fst_of_decOf_infinite hd)
  simpa [mem_allSigns] using this

/-- All branches trivial, finite: `-2 ≤ x ≤ 3`. -/
example : (∀ σ, trivialBranch (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] σ = true) ∧
    decOf (foldAcc (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] 0 ![3, 2] (allSigns 1)
      (false, false)) = .finite := by
  refine ⟨by decide +kernel, answer_eq ⟨?_, ?_⟩⟩
  · rw [Signed.ineqSet_interval]
    exact (Set.finite_Icc (-2 : ℤ) 3).image _
  · rw [Signed.ineqSet_interval]; exact ⟨![0], 0, by norm_num, rfl⟩

/-- Empty with trivial cones: `3 ≤ x ≤ 2`; both fold bits stay `false`. -/
example : (foldAcc (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] 0 ![2, -3] (allSigns 1)
      (false, false)) = (false, false) := by
  have hd := answer_eq (c := .empty) Signed.ineqSet_reversed
  obtain ⟨h1, h2⟩ := bits_of_decOf_empty hd
  exact Prod.ext h1 h2

/-- Nontrivial cone but empty: `0 · x = 1`. Every branch has a nontrivial cone, the answer is
`empty` and the first fold bit stays `false`. -/
example : (∀ σ, trivialBranch !![(0 : ℤ)] (0 : Matrix (Fin 0) (Fin 1) ℤ) σ = false) ∧
    decOf (foldAcc !![(0 : ℤ)] (0 : Matrix (Fin 0) (Fin 1) ℤ) ![1] 0 (allSigns 1)
      (false, false)) = .empty := by
  refine ⟨by decide +kernel, answer_eq ?_⟩
  show ineqSet _ _ _ _ = ∅
  ext x
  simp [ineqSet, Matrix.mulVec, dotProduct, funext_iff]

/-- No variables (`m = 0`): one branch; `A x = 0` holds, `A x = 1` does not. -/
example (A : Matrix (Fin 1) (Fin 0) ℤ) :
    (allSigns 0).length = 1 ∧
    decOf (foldAcc A (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 (allSigns 0) (false, false)) = .finite ∧
    decOf (foldAcc A (0 : Matrix (Fin 0) (Fin 0) ℤ) ![1] 0 (allSigns 0) (false, false)) =
      .empty := by
  refine ⟨by rw [length_allSigns]; rfl, answer_eq ⟨Set.toFinite _, ⟨0, ?_⟩⟩, answer_eq ?_⟩
  · simp [ineqSet, Matrix.mulVec, dotProduct]
  · show ineqSet _ _ _ _ = ∅
    ext x
    simp [ineqSet, Matrix.mulVec, dotProduct, funext_iff]

/-- Empty input (`k + l = 0`): the source is empty, and with no constraint every `x` qualifies. -/
example : InputEncoding.ordTuple (Fin.append (0 : Fin 0 → ℤ) (0 : Fin 0 → ℤ)) = [] ∧
    decOf (foldAcc (0 : Matrix (Fin 0) (Fin 1) ℤ) (0 : Matrix (Fin 0) (Fin 1) ℤ) 0 0
      (allSigns 1) (false, false)) = .infinite := by
  refine ⟨rfl, answer_eq ?_⟩
  have : ineqSet (0 : Matrix (Fin 0) (Fin 1) ℤ) (0 : Matrix (Fin 0) (Fin 1) ℤ) 0 0 = Set.univ := by
    ext x; simp [ineqSet, Matrix.mulVec, dotProduct]
  show (ineqSet _ _ _ _).Infinite
  rw [this]
  exact Set.infinite_univ

end Examples

end LinearFiber.SignedBank
