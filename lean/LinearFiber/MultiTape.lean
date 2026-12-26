module

public import LinearFiber.Cost

/-!
Independent binary tapes. A head lies between two cells, with the nearest bit
first on each side. Ends are distinguished from both data bits. A local macro
can inspect one bit behind and two ahead. It can move two places, or append
one fixed-width word at the end. Popping erases only the last cell. These
bounded windows can be traversed and restored with constant overhead.
-/

@[expose] public section
namespace LinearFiber.MultiTape

open Cost

structure Head where
  past : List Bool
  future : List Bool
  deriving DecidableEq

abbrev Window := Option Bool × Option Bool × Option Bool

def see (h : Head) : Window :=
  (h.past.head?, h.future.head?, h.future.tail.head?)

inductive Act (w : ℕ)
  | stay | next | back | pair | erase | put (x : Bool) | replace (x : Bool)
  | word (x : Fin w → Bool)
  deriving Fintype

variable {w : ℕ}

def advance : Head → Head
  | ⟨l, x :: r⟩ => ⟨x :: l, r⟩
  | h => h

def retreat : Head → Head
  | ⟨x :: l, r⟩ => ⟨l, x :: r⟩
  | h => h

def act : Head → Act w → Head
  | h, .stay => h
  | h, .next => advance h
  | h, .back => retreat h
  | h, .pair => advance (advance h)
  | ⟨l, []⟩, .erase => ⟨l.tail, []⟩
  | ⟨l, []⟩, .put x => ⟨x :: l, []⟩
  | ⟨l, []⟩, .replace x => ⟨x :: l.tail, []⟩
  | ⟨l, []⟩, .word x => ⟨(List.ofFn x).reverse ++ l, []⟩
  | h, _ => h

/-- A fixed product of heads, with the same shape for windows and actions. -/
inductive Bank
  | one
  | pair (a b : Bank)
  | vec (k : ℕ)

def Bank.data (α : Type) : Bank → Type
  | .one => α
  | .pair a b => a.data α × b.data α
  | .vec k => Fin k → α

instance (B : Bank) (α : Type) [Finite α] : Finite (B.data α) := by
  induction B with
  | one => exact inferInstanceAs (Finite α)
  | pair a b ha hb => rw [Bank.data]; infer_instance
  | vec k => rw [Bank.data]; infer_instance

def Bank.count : Bank → ℕ
  | .one => 1
  | .pair a b => a.count + b.count
  | .vec k => k

def view : (B : Bank) → B.data Head → B.data Window
  | .one, h => see h
  | .pair a b, (x,y) => (view a x, view b y)
  | .vec _, f => fun i => see (f i)

def move : (B : Bank) → B.data Head → B.data (Act w) → B.data Head
  | .one, h, a => act h a
  | .pair a b, (x,y), (u,v) => (move a x u, move b y v)
  | .vec _, f, g => fun i => act (f i) (g i)

/-- Two bits encode each of false, true, left end and right end. Charge for
three reads, restoration, a width-w write and control on every head. -/
def rate (B : Bank) (w : ℕ) := 1 + B.count * (16 + 4 * w)

inductive Code (B : Bank) (w : ℕ) (Q : Type) [Finite Q]
  | skip
  | step (δ : Q → B.data Window → Q × B.data (Act w))
  | draw (δ : Q → Bool → Q)
  | seq (p q : Code B w Q)
  | branch (test : Q → B.data Window → Bool) (p q : Code B w Q)
  | loop (test : Q → B.data Window → Bool) (body : Code B w Q)

variable {B : Bank} {Q : Type} [Finite Q]

abbrev State (B : Bank) (Q : Type) := Q × B.data Head

def update (δ : Q → B.data Window → Q × B.data (Act w)) (s : State B Q) : State B Q :=
  let d := δ s.1 (view B s.2)
  (d.1, move B s.2 d.2)

/-- Indices are draws and local ticks. Every test includes the stopping test. -/
inductive Exec : Code B w Q → State B Q → Stream → State B Q → ℕ → ℕ → Prop
  | skip {s : State B Q} {ω : Stream} : Exec .skip s ω s 0 0
  | step {s : State B Q} {ω : Stream} {δ : Q → B.data Window → Q × B.data (Act w)} : Exec (.step δ) s ω (update δ s) 0 1
  | draw {s : State B Q} {ω : Stream} {δ : Q → Bool → Q} : Exec (.draw δ) s ω (δ s.1 (ω 0), s.2) 1 1
  | seq {s : State B Q} {ω : Stream} {t u : State B Q} {n m c d : ℕ} {p q : Code B w Q} : Exec p s ω t n c → Exec q t (shiftBits n ω) u m d →
      Exec (.seq p q) s ω u (n + m) (c + d)
  | branch {s : State B Q} {ω : Stream} {t : State B Q} {n c : ℕ} {p q : Code B w Q} {f : Q → B.data Window → Bool} : Exec (if f s.1 (view B s.2) then p else q) s ω t n c →
      Exec (.branch f p q) s ω t n (c + 1)
  | done {s : State B Q} {ω : Stream} {p : Code B w Q} {f : Q → B.data Window → Bool} : f s.1 (view B s.2) = false → Exec (.loop f p) s ω s 0 1
  | more {s : State B Q} {ω : Stream} {t u : State B Q} {n m c d : ℕ} {p : Code B w Q} {f : Q → B.data Window → Bool} : f s.1 (view B s.2) = true → Exec p s ω t n c →
      Exec (.loop f p) t (shiftBits n ω) u m d →
      Exec (.loop f p) s ω u (n + m) (c + d + 1)

def Runs (p : Code B w Q) (s : State B Q) (ω : Stream) (t : State B Q) (n time : ℕ) :=
  ∃ ticks, Exec p s ω t n ticks ∧ time = rate B w * ticks

/-- Deterministic fragments compose without resetting the heads or control. -/
def Pure (p : Code B w Q) (s t : State B Q) (d : ℕ) :=
  ∀ ω, Exec p s ω t 0 d

variable {p q : Code B w Q} {s t u : State B Q} {c d : ℕ}

theorem Pure.seq (a : Pure p s t c) (b : Pure q t u d) :
    Pure (.seq p q) s u (c+d) := fun ω => .seq (a ω) (b _)

theorem Pure.more {f : Q → B.data Window → Bool}
    (h : f s.1 (view B s.2) = true) (a : Pure p s t c)
    (b : Pure (.loop f p) t u d) : Pure (.loop f p) s u (c+d+1) :=
  fun ω => .more h (a ω) (b _)

def rewind (w : ℕ) : Code .one w Unit :=
  .loop (fun _ v => v.1.isSome) (.step fun _ _ => ((), .back))

theorem rewind_exec (l r : List Bool) :
    Pure (rewind w) ((), ⟨l,r⟩) ((), ⟨[], l.reverse ++ r⟩) (2*l.length+1) := by
  induction l generalizing r with
  | nil => exact fun _ => .done rfl
  | cons x l ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 2*(l.length+1)+1 = 1+(2*l.length+1)+1 by omega]
    unfold rewind
    refine Pure.more (B := .one) (t := ((), ⟨l,x::r⟩)) rfl (fun _ => .step) (ih (x::r))

def writeBack (w : ℕ) (x : Bool) : Code .one w Unit :=
  .seq (.step fun _ _ => ((), .put x)) (rewind w)

theorem writeBack_exec (l : List Bool) (x : Bool) :
    Pure (writeBack w x) ((), ⟨l,[]⟩) ((), ⟨[],l.reverse ++ [x]⟩) (2*l.length+4) := by
  have h := rewind_exec (w := w) (x::l) []
  rw [List.reverse_cons, List.append_nil] at h
  rw [show 2*l.length+4 = 1+(2*(x::l).length+1) by simp; omega]
  unfold writeBack
  exact Pure.seq (B := .one) (t := ((), ⟨x::l,[]⟩)) (fun _ => .step) h

abbrev stackBank := Bank.pair .one .one

def encode (s : Tape) : State stackBank Bool := (s.bit, ⟨s.left,[]⟩, ⟨s.right,[]⟩)

def localOp (op : Op) (b : Bool) (v : Window × Window) : Bool × Act 1 × Act 1 :=
  match op with
  | .read => (v.2.1.getD false, .stay, .stay)
  | .write => (b, .stay, .replace b)
  | .push x => (b, .stay, .put x)
  | .pop => (b, .stay, .erase)
  | .left => match v.1.1 with
    | none => (b, .stay, .stay)
    | some x => (b, .erase, .put x)
  | .right => match v.2.1 with
    | none => (b, .stay, .stay)
    | some x => (b, .put x, .erase)

def compile : Prog → Code stackBank 1 Bool
  | .skip => .skip
  | .step a => .step (localOp a)
  | .draw => .draw fun _ b => b
  | .seq a b => .seq (compile a) (compile b)
  | .branch a b => .branch (fun b _ => b) (compile a) (compile b)
  | .scan a => .loop (fun _ v => v.2.1.isSome) (compile a)

theorem localOp_correct (op : Op) (s : Tape) :
    update (B := stackBank) (localOp op) (encode s) = encode (op.apply s) := by
  obtain ⟨l,r,b⟩ := s
  cases op <;> cases l <;> cases r <;> rfl

theorem simulate {p : Prog} {s t : Tape} {ω : Stream} {n d : ℕ}
    (h : Cost.Runs p s ω t n d) : Exec (compile p) (encode s) ω (encode t) n d := by
  induction h with
  | skip => exact .skip
  | step => rw [compile, ← localOp_correct]; exact .step
  | draw => exact .draw
  | seq _ _ a b => exact .seq a b
  | @branch s ω p q t n c _ ih =>
    rw [compile]
    apply Exec.branch
    change Exec (if s.bit then compile p else compile q) _ _ _ _ _
    by_cases hb : s.bit = true <;> simp [hb] at ih ⊢ <;> exact ih
  | @done s _ _ e =>
    apply Exec.done
    change s.right.head?.isSome = false
    simp [e]
  | more e _ _ a b =>
    apply Exec.more _ a b
    simpa [encode, stackBank, view, see] using e

theorem simulate_bits {p : Prog} {s t : Tape} {ω : Stream} {n d : ℕ}
    (h : Cost.Runs p s ω t n d) :
    Runs (compile p) (encode s) ω (encode t) n (41*d) :=
  ⟨d, simulate h, rfl⟩

end LinearFiber.MultiTape
