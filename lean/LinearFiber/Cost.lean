module

public import LinearFiber.Core

/-!
# Bit programs

Two stacks represent the two sides of a tape. The first cell of the right stack
is under the head. The Boolean register holds the last bit read or drawn.
Programs cannot inspect counters or the random stream directly. Only terminating
runs have a derivation. Every loop test, including the last, costs one step.
-/

@[expose] public section
namespace LinearFiber.Cost

structure Tape where
  left : List Bool
  right : List Bool
  bit : Bool

inductive Op
  | read | write | left | right | push (b : Bool) | pop

/-- Empty reads return false. Writing at the end extends the tape. -/
def Op.apply (op : Op) (s : Tape) : Tape :=
  match op with
  | .read => { s with bit := s.right.headD false }
  | .write => { s with right := s.bit :: s.right.tail }
  | .push b => { s with right := b :: s.right }
  | .pop => { s with right := s.right.tail }
  | .left => match s.left with
    | [] => s
    | x :: xs => ⟨xs, x :: s.right, s.bit⟩
  | .right => match s.right with
    | [] => s
    | x :: xs => ⟨x :: s.left, xs, s.bit⟩

inductive Prog
  | skip
  | step (op : Op)
  | draw
  | seq (p q : Prog)
  | branch (yes no : Prog)
  | scan (body : Prog)

abbrev Stream := ℕ → Bool

/-- Indices after the program are initial tape, stream, final tape,
number of draws and bit time. Scan bodies must arrange their own progress. -/
inductive Runs : Prog → Tape → Stream → Tape → ℕ → ℕ → Prop
  | skip {s : Tape} {ω : Stream} : Runs .skip s ω s 0 0
  | step {s : Tape} {ω : Stream} {op : Op} : Runs (.step op) s ω (op.apply s) 0 1
  | draw {s : Tape} {ω : Stream} : Runs .draw s ω { s with bit := ω 0 } 1 1
  | seq {s : Tape} {ω : Stream} {p q : Prog} {t u : Tape} {n m c d : ℕ} : Runs p s ω t n c → Runs q t (shiftBits n ω) u m d →
      Runs (.seq p q) s ω u (n + m) (c + d)
  | branch {s : Tape} {ω : Stream} {p q : Prog} {t : Tape} {n c : ℕ} : Runs (if s.bit then p else q) s ω t n c →
      Runs (.branch p q) s ω t n (c + 1)
  | done {s : Tape} {ω : Stream} {p : Prog} : s.right = [] → Runs (.scan p) s ω s 0 1
  | more {s : Tape} {ω : Stream} {p : Prog} {t u : Tape} {n m c d : ℕ} : s.right ≠ [] → Runs p s ω t n c → Runs (.scan p) t (shiftBits n ω) u m d →
      Runs (.scan p) s ω u (n + m) (c + d + 1)

variable {p : Prog} {s t : Tape} {ω : Stream} {n c : ℕ}

theorem Runs.used_le (h : Runs p s ω t n c) : n ≤ c := by
  induction h <;> omega

theorem Runs.unique (h : Runs p s ω t n c) {u m d} (g : Runs p s ω u m d) :
    u = t ∧ m = n ∧ d = c := by
  induction h generalizing u m d with
  | skip | step | draw => cases g; exact ⟨rfl, rfl, rfl⟩
  | branch _ ih =>
    cases g with
    | branch a =>
      obtain ⟨rfl, rfl, rfl⟩ := ih a
      exact ⟨rfl, rfl, rfl⟩
  | seq _ _ ih j =>
    cases g with
    | seq a b =>
      obtain ⟨rfl, rfl, rfl⟩ := ih a
      obtain ⟨rfl, rfl, rfl⟩ := j b
      exact ⟨rfl, rfl, rfl⟩
  | done e =>
    cases g with
    | done => exact ⟨rfl, rfl, rfl⟩
    | more a => contradiction
  | more e _ _ ih j =>
    cases g with
    | done => contradiction
    | more _ a b =>
      obtain ⟨rfl, rfl, rfl⟩ := ih a
      obtain ⟨rfl, rfl, rfl⟩ := j b
      exact ⟨rfl, rfl, rfl⟩

theorem Runs.replay (h : Runs p s ω t n c) {v : Stream} (e : ∀ i < n, ω i = v i) :
    Runs p s v t n c := by
  induction h generalizing v with
  | skip => exact .skip
  | step => exact .step
  | draw => rw [e 0 (by decide)]; exact .draw
  | branch _ ih => exact .branch (ih e)
  | done a => exact .done a
  | seq _ _ ih j =>
    exact .seq (ih fun i hi => e i (by omega)) (j fun i hi => e _ (by omega))
  | more a _ _ ih j =>
    exact .more a (ih fun i hi => e i (by omega)) (j fun i hi => e _ (by omega))

/-- A complete forward pass includes an end test even on empty input. -/
theorem scan_right (xs ys : List Bool) (b : Bool) (w : Stream) :
    Runs (.scan (.step .right)) ⟨ys, xs, b⟩ w ⟨xs.reverse ++ ys, [], b⟩ 0
      (2 * xs.length + 1) := by
  induction xs generalizing ys w with
  | nil => exact .done rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    rw [show 2 * (xs.length + 1) + 1 = 1 + (2 * xs.length + 1) + 1 by omega]
    exact
      (Runs.more (s := ⟨ys, x :: xs, b⟩) (ω := w) (by simp)
        (Runs.step (op := .right)) (ih (x :: ys) (shiftBits 0 w)))


/-- A total attempt. The register signals success. On failure the program
must restore its initial tape, so restarting requires no bulk copy. -/
structure Attempt (p : Prog) (s : Tape) where
  final : Stream → Tape
  used : Stream → ℕ
  time : Stream → ℕ
  runs : ∀ w, Runs p s w (final w) (used w) (time w)
  restore : ∀ w, (final w).bit = false → final w = s

/-- The output is already written. Charge one extra test for the restart. -/
def Attempt.trial (a : Attempt p s) : Trial (List Bool) where
  result w := if (a.final w).bit then some (a.final w).right else none
  used := a.used
  cost w := a.time w + 1
  determined w v e := by
    obtain ⟨h, i, j⟩ := ((a.runs w).replay e).unique (a.runs v)
    simp only [h, i, j, and_self]

theorem Attempt.used_le_cost (a : Attempt p s) (w : Stream) :
    a.trial.used w ≤ a.trial.cost w :=
  (a.runs w).used_le.trans (Nat.le_succ _)

/-- Fixed code. Setup leaves its constants on the left stack before
the input arrives on the right. -/
structure Program where
  setup : Prog
  prepare : Prog
  sample : Prog

def classify (s : Tape) : FiberClass :=
  if s.bit then .finite else if s.right.isEmpty then .empty else .infinite

/-- Witnesses for one program on all binary inputs. Only the fixed setup
time is excluded. The decision test clears the register for sampling. -/
structure Realization (P : Program) where
  data : List Bool
  setupTime : ℕ
  setup : Runs P.setup ⟨[], [], false⟩ (fun _ => false) ⟨data, [], false⟩ 0 setupTime
  ready : List Bool → Tape
  time : List Bool → ℕ
  prepare : ∀ x, Runs P.prepare ⟨data, x, false⟩ (fun _ => false) (ready x) 0 (time x)
  attempt : ∀ x, Attempt P.sample { ready x with bit := false }

variable {P : Program}

theorem Realization.deterministic (r : Realization P) (x : List Bool) (w : Stream) :
    Runs P.prepare ⟨r.data, x, false⟩ w (r.ready x) 0 (r.time x) :=
  (r.prepare x).replay fun _ h => absurd h (Nat.not_lt_zero _)

/-- The sampler is observed only in the finite nonempty case. -/
noncomputable def Realization.execution (r : Realization P) (x : List Bool) :
    Execution (List Bool) :=
  Execution.ofTrial (classify (r.ready x)) (r.time x + 1) (r.attempt x).trial

example (s : Tape) (w : Stream) :
    Runs (.seq .draw (.step .write)) s w
      ⟨s.left, w 0 :: s.right.tail, w 0⟩ 1 2 :=
  .seq .draw .step

end LinearFiber.Cost

/-! ## Auxiliary unary work tapes

A fixed program may use a fixed number of separate stacks of marks. A pass
tests each input for exhaustion, pops at most one symbol per input, and
pushes at most one mark. Stacks are consumed in parallel. A reversed
output needs no reversal since all its symbols are identical. -/

@[expose] public section
namespace LinearFiber.Cost.Unary

abbrev Stack := List Unit

/-- Emit a mark for each set bit of a track. -/
def collect : List Bool → Stack
  | [] => []
  | b :: bs => if b then () :: collect bs else collect bs

/-- Two input stacks, one output. The three flags select emission when
both, only the left, or only the right stack is nonempty. -/
structure Mode where
  both : Bool
  left : Bool
  right : Bool

def unionMode : Mode := ⟨true, true, true⟩
def diffMode : Mode := ⟨false, true, false⟩

def emit (b : Bool) (s : Stack) : Stack := if b then () :: s else s

def scan (f : Mode) : Stack → Stack → Stack
  | [], [] => []
  | _ :: xs, [] => emit f.left (scan f xs [])
  | [], _ :: ys => emit f.right (scan f [] ys)
  | _ :: xs, _ :: ys => emit f.both (scan f xs ys)

/-- Charge two end tests, at most two pops, a push and control per
iteration, including a final test. -/
def scanTime : Stack → Stack → ℕ
  | [], [] => 2
  | _ :: xs, [] => 6 + scanTime xs []
  | [], _ :: ys => 6 + scanTime [] ys
  | _ :: xs, _ :: ys => 6 + scanTime xs ys

theorem scan_spec (x y : Stack) :
    (scan unionMode x y).length = max x.length y.length ∧
    (scan diffMode x y).length = x.length - y.length ∧
    scanTime x y = 6 * max x.length y.length + 2 := by
  induction x, y using scanTime.induct <;>
    simp_all [scan, scanTime, emit, unionMode, diffMode] <;> omega

/-- Consume one random bit per mark, even after seeing a one.
The Boolean register starts true and is cleared on a one. -/
def zeros : Stack → Stream → Bool
  | [], _ => true
  | _ :: xs, ω => (!ω 0) && zeros xs (shiftBits 1 ω)

def drawTime : Stack → ℕ
  | [] => 1
  | _ :: xs => 4 + drawTime xs

theorem drawTime_eq (x : Stack) : drawTime x = 4 * x.length + 1 := by
  induction x <;> simp_all [drawTime]; omega

theorem zeros_spec (x : Stack) (ω : Stream) :
    zeros x ω = true ↔ takeBits ω x.length = List.replicate x.length false := by
  induction x generalizing ω with
  | nil => simp [zeros, takeBits]
  | cons a x ih =>
    rw [List.length_cons, List.replicate_succ, zeros, Bool.and_eq_true, ih]
    have h : takeBits ω (x.length + 1) = ω 0 :: takeBits (shiftBits 1 ω) x.length := by
      simp [takeBits, List.ofFn_succ, shiftBits, Nat.add_comm]
    simp [h]

end LinearFiber.Cost.Unary

namespace LinearFiber.Cost

def Tape.space (s : Tape) := s.left.length + s.right.length

theorem Op.space_le (op : Op) (s : Tape) :
    (op.apply s).space ≤ s.space + 1 := by
  obtain ⟨l, r, b⟩ := s
  cases op <;> cases l <;> cases r <;> simp [Op.apply, Tape.space] <;> omega

/-- Every state visited by a run, including inside loops and sequences.
The left and right premises use the very same intermediate tape. -/
inductive Visits : Prog → Tape → Stream → Tape → ℕ → ℕ → Tape → Prop where
  | start {p s ω t n c} : Runs p s ω t n c → Visits p s ω t n c s
  | stop {p s ω t n c} : Runs p s ω t n c → Visits p s ω t n c t
  | branch {s : Tape} {ω p q t n c v} :
      Visits (if s.bit then p else q) s ω t n c v → Visits (.branch p q) s ω t n (c+1) v
  | seqLeft {p q s t u ω n m c d v} :
      Runs p s ω t n c → Runs q t (shiftBits n ω) u m d →
      Visits p s ω t n c v →
      Visits (.seq p q) s ω u (n+m) (c+d) v
  | seqRight {p q s t u ω n m c d v} :
      Runs p s ω t n c → Runs q t (shiftBits n ω) u m d →
      Visits q t (shiftBits n ω) u m d v →
      Visits (.seq p q) s ω u (n+m) (c+d) v
  | moreLeft {p} {s : Tape} {t u ω n m c d v} :
      s.right ≠ [] → Runs p s ω t n c → Runs (.scan p) t (shiftBits n ω) u m d →
      Visits p s ω t n c v →
      Visits (.scan p) s ω u (n+m) (c+d+1) v
  | moreRight {p} {s : Tape} {t u ω n m c d v} :
      s.right ≠ [] → Runs p s ω t n c → Runs (.scan p) t (shiftBits n ω) u m d →
      Visits (.scan p) t (shiftBits n ω) u m d v →
      Visits (.scan p) s ω u (n+m) (c+d+1) v

theorem Runs.space_le {p s ω t n c} (h : Runs p s ω t n c) :
    t.space ≤ s.space + c := by
  induction h with
  | step => exact Op.space_le _ _
  | draw => simp [Tape.space]
  | _ => omega

theorem Visits.space_le {p s ω t n c v} (h : Visits p s ω t n c v) :
    v.space ≤ s.space + c := by
  induction h with
  | start => omega
  | stop r => exact r.space_le
  | branch _ ih => omega
  | seqLeft _ _ _ ih | moreLeft _ _ _ _ ih => omega
  | seqRight a _ _ ih | moreRight _ a _ _ ih =>
    have := a.space_le
    omega

end LinearFiber.Cost
