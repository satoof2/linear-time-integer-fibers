module

public import LinearFiber.TrialRewind

/-!
# The `Cost.Unary` hybrid model against single `Cost.Runs` programs

`TrialCost.Family` and `TrialRewind` charge the unary work of a trial (`Cost.Unary.collect`,
`scan`, `zeros`) and the restart loop of `Execution.ofTrial` by formulas. This module compiles
these parts into pure `Cost.Prog` programs with exact `Cost.Runs` derivations, and separates
what is compiled from what is still only charged.

* `collectProg_runs`: `collect` on a bit list on `right`, `0` random bits,
  `collectProgTime l ≤ 6 * l.length + 1` steps.
* `diffProg_runs`: `scan diffMode x y` with `x` above a `false` sentinel on `left` and `y` on
  `right`, `0` random bits, exactly `6 * y.length + 1 ≤ scanTime x y` steps.
* `zerosProg_runs`: `zeros x ω` with the marks on `right`, exactly `x.length` random bits even
  after a `1`, `zerosProgTime x ω ≤ 8 * x.length + 6` steps.
* `diffZerosProg_runs`: the difference and the zero test as one program, reading the difference
  directly from `left`; exactly `(scan diffMode x y).length` bits, exact time `diffZerosTime x y`
  with `diffZerosTime_le : diffZerosTime x y ≤ 3 * (scanTime x y + drawTime _) + 5`.
* `ready_padBranch_runs`: for a prepared branch `r` and the payload stack `x`,
  `padBranchProg r.code.prog.prog` reads exactly `Family.draws x (some r) ω` bits, its output tracks
  read as `Family.body x (some r) ω`, and it takes at most `3 * Family.branchTime x ω (some r) + 3`
  steps.
* `restartProg_runs_of_attempt`, `restartProg_runs_output`: the restart loop of any
  `Cost.Attempt p s` with `s.right = []` and `(a.final v).right = []`; on every stream with a
  success it halts with `totalUsed` bits, within `4 * totalCost + 1` steps, and its right stack is
  `a.trial.output`.
* `runs_right_short_or_fast`, `attempt_right_short_or_fast`: a run ends with at most
  `progSize p` cells on `right`, or takes at most `progSize p` steps.

## Model boundary

Nothing here changes `Cost` or assumes an unproved bound. Not compiled into one program:
producing `unaryBits (longest rs) ++ false :: rest r.cs E` and `unaryBits r.marks` from the
prepared tapes (the multi-track extraction of `collect` and the three-stack `scan unionMode`),
the header dispatch between branches of different widths, restoring the tape after a rejected
padding test, and reading the output from the left stack. By `attempt_right_short_or_fast`, an
attempt with loops cannot leave a vector of unbounded length on `right`, so
`Realization.execution`, whose output is `final.right`, needs the output read from elsewhere.
-/

@[expose] public section

namespace LinearFiber.UnaryModel

open LinearFiber.Cost LinearFiber.Cost.Unary LinearFiber.Arithmetic
open LinearFiber.TrialCost LinearFiber.TrialRewind
open MeasureTheory
open scoped ENNReal

/-! ## 0. Run combinators with arithmetic side conditions -/

theorem runs_seq' {p q : Prog} {s t u : Tape} {ω : Stream} {n m c d N C : ℕ}
    (h₁ : Runs p s ω t n c) (h₂ : Runs q t (shiftBits n ω) u m d)
    (hN : n + m = N) (hC : c + d = C) : Runs (.seq p q) s ω u N C := by
  subst hN hC; exact Runs.seq h₁ h₂

theorem runs_branch' {p q : Prog} {s t : Tape} {ω : Stream} {n c C : ℕ}
    (h : Runs (if s.bit then p else q) s ω t n c) (hC : c + 1 = C) :
    Runs (.branch p q) s ω t n C := by
  subst hC; exact Runs.branch h

theorem runs_more' {p : Prog} {s t u : Tape} {ω : Stream} {n m c d N C : ℕ}
    (hs : s.right ≠ []) (h₁ : Runs p s ω t n c) (h₂ : Runs (.scan p) t (shiftBits n ω) u m d)
    (hN : n + m = N) (hC : c + d + 1 = C) : Runs (.scan p) s ω u N C := by
  subst hN hC; exact Runs.more hs h₁ h₂

theorem runs_step' {op : Op} {s t : Tape} {ω : Stream} (h : op.apply s = t) :
    Runs (.step op) s ω t 0 1 := by
  subst h; exact Runs.step

theorem runs_cast {p : Prog} {s t t' : Tape} {ω : Stream} {n c n' c' : ℕ}
    (h : Runs p s ω t n c) (ht : t = t') (hn : n = n') (hc : c = c') : Runs p s ω t' n' c' := by
  subst ht hn hc; exact h

theorem shiftBits_zero_fun (ω : Stream) : shiftBits 0 ω = ω := by
  funext i; simp [shiftBits]

/-! ## 1. Unary stack representation on `Cost.Tape` -/

/-- Represent a unary stack `x : Cost.Unary.Stack` as `x.length` copies of `true`. -/
def unaryBits (x : Stack) : List Bool := List.replicate x.length true

@[simp] theorem unaryBits_nil : unaryBits [] = [] := rfl

@[simp] theorem unaryBits_cons (u : Unit) (x : Stack) :
    unaryBits (u :: x) = true :: unaryBits x := rfl

@[simp] theorem length_unaryBits (x : Stack) : (unaryBits x).length = x.length :=
  List.length_replicate

theorem unaryBits_eq_of_length {x y : Stack} (h : x.length = y.length) :
    unaryBits x = unaryBits y := by
  simp [unaryBits, h]

/-! ## 2. Mask collection on a standalone bit-list (`collectProg`) -/

/-- One iteration of `collectProg`: read and pop a bit, and on `true` push a mark to `left`. -/
def collectBody : Prog :=
  .seq (.step .read) (.seq (.step .pop)
    (.branch (.seq (.step (.push true)) (.step .right)) .skip))

/-- Pure `Cost.Prog` collecting set bits of a bit-list on `right` into unary marks pushed onto
`left`. -/
def collectProg : Prog := .scan collectBody

/-- Exact bit time of `collectProg` on a bit-list `l`. -/
def collectProgTime : List Bool → ℕ
  | [] => 1
  | true :: l => 6 + collectProgTime l
  | false :: l => 4 + collectProgTime l

theorem collectProgTime_le (l : List Bool) : collectProgTime l ≤ 6 * l.length + 1 := by
  induction l with
  | nil => simp [collectProgTime]
  | cons b l ih => cases b <;> simp [collectProgTime] <;> omega

theorem unaryBits_collect_cons_true (l : List Bool) (E : List Bool) :
    unaryBits (collect l) ++ true :: E = unaryBits (collect (true :: l)) ++ E := by
  simp only [collect, ↓reduceIte, unaryBits, List.length_cons, List.replicate_succ']
  simp

/-- Exact `Cost.Runs` derivation of `collectProg`: consumes `0` random bits and pushes
`unaryBits (collect l)` onto `left` in `collectProgTime l ≤ 6 * l.length + 1` steps. -/
theorem collectProg_runs (l E : List Bool) (b : Bool) (ω : Stream) :
    ∃ b', Runs collectProg ⟨E, l, b⟩ ω ⟨unaryBits (collect l) ++ E, [], b'⟩ 0
      (collectProgTime l) := by
  induction l generalizing E b ω with
  | nil => exact ⟨b, Runs.done rfl⟩
  | cons x l ih =>
    cases x
    · obtain ⟨b', hrest⟩ := ih E false (shiftBits 0 ω)
      refine ⟨b', ?_⟩
      have hbody : Runs collectBody ⟨E, false :: l, b⟩ ω ⟨E, l, false⟩ 0 3 :=
        runs_seq' (runs_step' rfl)
          (runs_seq' (runs_step' rfl) (runs_branch' Runs.skip rfl) rfl rfl) rfl rfl
      exact runs_more' (by simp) hbody hrest rfl (by simp [collectProgTime]; omega)
    · obtain ⟨b', hrest⟩ := ih (true :: E) true (shiftBits 0 ω)
      refine ⟨b', ?_⟩
      have hbody : Runs collectBody ⟨E, true :: l, b⟩ ω ⟨true :: E, l, true⟩ 0 5 :=
        runs_seq' (runs_step' rfl)
          (runs_seq' (runs_step' rfl)
            (runs_branch' (runs_seq' (runs_step' rfl) (runs_step' rfl) rfl rfl) rfl) rfl rfl)
          rfl rfl
      have h := runs_more' (by simp) hbody hrest rfl rfl
      exact runs_cast h (by rw [unaryBits_collect_cons_true]) rfl
        (by simp [collectProgTime]; omega)

/-! ## 3. Unary stack difference `scan diffMode x y` (`diffProg`) -/

/-- One iteration of `diffProg`: pop a mark from `right`, move left, and pop the mark of `x` if
present; on the sentinel `false`, move back right. -/
def diffBody : Prog :=
  .seq (.step .pop) (.seq (.step .left) (.seq (.step .read)
    (.branch (.step .pop) (.step .right))))

/-- Pure `Cost.Prog` computing `scan diffMode x y` (`x.length - y.length`) on a single `Cost.Tape`
holding `unaryBits x ++ false :: E` on `left` and `unaryBits y` on `right`. -/
def diffProg : Prog := .scan diffBody

theorem scan_diff_length (x y : Stack) : (scan diffMode x y).length = x.length - y.length :=
  (scan_spec x y).2.1

/-- Exact `Cost.Runs` derivation of `diffProg`: consumes `0` random bits, leaves
`unaryBits (scan diffMode x y) ++ false :: E` on `left` and `[]` on `right`, in exact time
`6 * y.length + 1` steps. -/
theorem diffProg_runs (x y : Stack) (E : List Bool) (b : Bool) (ω : Stream) :
    ∃ b', Runs diffProg ⟨unaryBits x ++ false :: E, unaryBits y, b⟩ ω
      ⟨unaryBits (scan diffMode x y) ++ false :: E, [], b'⟩ 0 (6 * y.length + 1) := by
  induction y generalizing x b ω with
  | nil =>
    refine ⟨b, ?_⟩
    have h : Runs diffProg ⟨unaryBits x ++ false :: E, [], b⟩ ω
        ⟨unaryBits x ++ false :: E, [], b⟩ 0 1 := Runs.done rfl
    refine runs_cast h ?_ rfl rfl
    rw [unaryBits_eq_of_length (x := scan diffMode x []) (y := x) (by simp [scan_diff_length])]
  | cons u y ih =>
    cases x with
    | nil =>
      obtain ⟨b', hrest⟩ := ih [] false (shiftBits 0 ω)
      refine ⟨b', ?_⟩
      have hbody : Runs diffBody ⟨false :: E, true :: unaryBits y, b⟩ ω
          ⟨false :: E, unaryBits y, false⟩ 0 5 :=
        runs_seq' (runs_step' rfl) (runs_seq' (runs_step' rfl)
          (runs_seq' (runs_step' rfl) (runs_branch' (runs_step' rfl) rfl) rfl rfl) rfl rfl)
          rfl rfl
      have h := runs_more' (by simp) hbody hrest rfl rfl
      refine runs_cast h ?_ rfl (by simp; omega)
      rw [unaryBits_eq_of_length (x := scan diffMode [] y) (y := scan diffMode [] (u :: y))
        (by simp [scan_diff_length])]
    | cons v x =>
      obtain ⟨b', hrest⟩ := ih x true (shiftBits 0 ω)
      refine ⟨b', ?_⟩
      have hbody : Runs diffBody ⟨true :: (unaryBits x ++ false :: E), true :: unaryBits y, b⟩ ω
          ⟨unaryBits x ++ false :: E, unaryBits y, true⟩ 0 5 :=
        runs_seq' (runs_step' rfl) (runs_seq' (runs_step' rfl)
          (runs_seq' (runs_step' rfl) (runs_branch' (runs_step' rfl) rfl) rfl rfl) rfl rfl)
          rfl rfl
      have h := runs_more' (by simp) hbody hrest rfl rfl
      refine runs_cast h ?_ rfl (by simp; omega)
      rw [unaryBits_eq_of_length (x := scan diffMode x y) (y := scan diffMode (v :: x) (u :: y))
        (by simp [scan_diff_length])]

/-- The actual `Cost.Runs` time of `diffProg` is bounded by `Cost.Unary.scanTime x y`. -/
theorem diffProg_time_le_scanTime (x y : Stack) :
    6 * y.length + 1 ≤ scanTime x y := by
  rw [(scan_spec x y).2.2]
  have : y.length ≤ max x.length y.length := le_max_right _ _
  omega

/-! ## 4. Zero-padding consumption `Cost.Unary.zeros` (`zerosProg`) -/

/-- One iteration of `zerosProg`: pop a mark, draw one bit, and on `true` clear the flag cell
directly left of the head. -/
def zerosBody : Prog :=
  .seq (.step .pop) (.seq .draw
    (.branch (.seq (.step .left) (.seq (.step .pop)
      (.seq (.step (.push false)) (.step .right)))) .skip))

/-- Pure `Cost.Prog` implementing `Cost.Unary.zeros x ω` exactly:
pushes a `true` flag onto `left`, scans `right` popping one mark and drawing one random bit per
mark (clearing the flag on `left` if a `true` bit is drawn, while still consuming all remaining
marks), then reads and pops the flag back into the register. -/
def zerosProg : Prog :=
  .seq (.step (.push true))
    (.seq (.step .right)
      (.seq (.scan zerosBody)
        (.seq (.step .left) (.seq (.step .read) (.step .pop)))))

/-- Exact step count of the `scan` loop of `zerosProg` on `x` and `ω`. -/
def zerosLoopTime : Stack → Stream → ℕ
  | [], _ => 1
  | _ :: xs, ω => (if ω 0 then 8 else 4) + zerosLoopTime xs (shiftBits 1 ω)

theorem zerosLoopTime_le (x : Stack) (ω : Stream) :
    zerosLoopTime x ω ≤ 8 * x.length + 1 := by
  induction x generalizing ω with
  | nil => simp [zerosLoopTime]
  | cons _ xs ih =>
    simp only [zerosLoopTime, List.length_cons]
    have := ih (shiftBits 1 ω)
    split_ifs <;> omega

theorem zeros_cons (u : Unit) (xs : Stack) (ω : Stream) :
    zeros (u :: xs) ω = (!ω 0 && zeros xs (shiftBits 1 ω)) := rfl

private theorem zerosLoop_runs (x : Stack) (E : List Bool) (flag b : Bool) (ω : Stream) :
    ∃ b', Runs (.scan zerosBody) ⟨flag :: E, unaryBits x, b⟩ ω
      ⟨(flag && zeros x ω) :: E, [], b'⟩ x.length (zerosLoopTime x ω) := by
  induction x generalizing flag b ω with
  | nil => exact ⟨b, runs_cast (Runs.done rfl) (by simp [zeros]) rfl rfl⟩
  | cons u xs ih =>
    cases hω : ω 0
    · obtain ⟨b', hrest⟩ := ih flag false (shiftBits 1 ω)
      refine ⟨b', ?_⟩
      have hbody : Runs zerosBody ⟨flag :: E, true :: unaryBits xs, b⟩ ω
          ⟨flag :: E, unaryBits xs, false⟩ 1 3 := by
        have hbr : Runs (.branch (.seq (.step .left) (.seq (.step .pop)
            (.seq (.step (.push false)) (.step .right)))) .skip)
            ⟨flag :: E, unaryBits xs, false⟩ (shiftBits 1 (shiftBits 0 ω))
            ⟨flag :: E, unaryBits xs, false⟩ 0 1 := runs_branch' Runs.skip rfl
        have hd : Runs (.seq .draw (.branch (.seq (.step .left) (.seq (.step .pop)
            (.seq (.step (.push false)) (.step .right)))) .skip))
            ⟨flag :: E, unaryBits xs, b⟩ (shiftBits 0 ω)
            ⟨flag :: E, unaryBits xs, false⟩ 1 2 := by
          refine runs_seq' (m := 0) (d := 1) Runs.draw ?_ rfl rfl
          simpa [shiftBits_zero_fun, hω] using hbr
        exact runs_seq' (runs_step' rfl) hd rfl rfl
      have h := runs_more' (by simp) hbody hrest rfl rfl
      refine runs_cast h ?_ (by simp; omega) (by simp [zerosLoopTime, hω]; omega)
      simp [zeros_cons, hω]
    · obtain ⟨b', hrest⟩ := ih false true (shiftBits 1 ω)
      refine ⟨b', ?_⟩
      have hbody : Runs zerosBody ⟨flag :: E, true :: unaryBits xs, b⟩ ω
          ⟨false :: E, unaryBits xs, true⟩ 1 7 := by
        have hbr : Runs (.branch (.seq (.step .left) (.seq (.step .pop)
            (.seq (.step (.push false)) (.step .right)))) .skip)
            ⟨flag :: E, unaryBits xs, true⟩ (shiftBits 1 (shiftBits 0 ω))
            ⟨false :: E, unaryBits xs, true⟩ 0 5 :=
          runs_branch' (runs_seq' (runs_step' rfl) (runs_seq' (runs_step' rfl)
            (runs_seq' (runs_step' rfl) (runs_step' rfl) rfl rfl) rfl rfl) rfl rfl) rfl
        have hd : Runs (.seq .draw (.branch (.seq (.step .left) (.seq (.step .pop)
            (.seq (.step (.push false)) (.step .right)))) .skip))
            ⟨flag :: E, unaryBits xs, b⟩ (shiftBits 0 ω)
            ⟨false :: E, unaryBits xs, true⟩ 1 6 := by
          refine runs_seq' (m := 0) (d := 5) Runs.draw ?_ rfl rfl
          simpa [shiftBits_zero_fun, hω] using hbr
        exact runs_seq' (runs_step' rfl) hd rfl rfl
      have h := runs_more' (by simp) hbody hrest rfl rfl
      refine runs_cast h ?_ (by simp; omega) (by simp [zerosLoopTime, hω]; omega)
      simp [zeros_cons, hω]

/-- Exact bit time of `zerosProg` on `x` and `ω`. -/
def zerosProgTime (x : Stack) (ω : Stream) : ℕ := 5 + zerosLoopTime x ω

theorem zerosProgTime_le (x : Stack) (ω : Stream) :
    zerosProgTime x ω ≤ 8 * x.length + 6 := by
  unfold zerosProgTime
  have := zerosLoopTime_le x ω
  omega

/-- **Exact `Cost.Runs` realization of `Cost.Unary.zeros`.**
Consumes **exact** `x.length` random bits (even on early failure), leaves `Cost.Unary.zeros x ω`
in the register, restores `left = E` and `right = []`, and runs in `≤ 8 * x.length + 6` steps. -/
theorem zerosProg_runs (x : Stack) (E : List Bool) (b : Bool) (ω : Stream) :
    Runs zerosProg ⟨E, unaryBits x, b⟩ ω ⟨E, [], zeros x ω⟩ x.length (zerosProgTime x ω) := by
  obtain ⟨b', h3⟩ := zerosLoop_runs x E true b ω
  simp only [Bool.true_and] at h3
  have h4 : Runs (.seq (.step .left) (.seq (.step .read) (.step .pop)))
      ⟨zeros x ω :: E, [], b'⟩ (shiftBits x.length ω) ⟨E, [], zeros x ω⟩ 0 3 :=
    runs_seq' (runs_step' rfl) (runs_seq' (runs_step' rfl) (runs_step' rfl) rfl rfl) rfl rfl
  have h34 := runs_seq' h3 h4 rfl rfl
  have h2 : Runs (.seq (.step .right) (.seq (.scan zerosBody)
      (.seq (.step .left) (.seq (.step .read) (.step .pop)))))
      ⟨E, true :: unaryBits x, b⟩ ω ⟨E, [], zeros x ω⟩ x.length (zerosLoopTime x ω + 4) :=
    runs_seq' (runs_step' (op := .right) rfl) (by rw [shiftBits_zero_fun]; exact h34)
      (by simp) (by omega)
  exact runs_seq' (runs_step' (op := .push true) rfl) (by rw [shiftBits_zero_fun]; exact h2)
    (by simp) (by simp [zerosProgTime]; omega)

/-! ## 5. Outer restart loop for any `Cost.Attempt` (`restartProg`) -/

/-- Body of `restartProg p`: pop the sentinel, run one attempt, and push the sentinel back iff
the attempt failed. -/
def restartBody (p : Prog) : Prog :=
  .seq (.step .pop) (.seq p (.branch .skip (.step (.push true))))

/-- Pure `Cost.Prog` implementing the restart loop of an `Attempt p s` (with `s.right = []`):
pushes a `true` sentinel on `right`, and in each `scan` iteration pops it, runs `p`, and
re-pushes `true` iff `bit = false` (failure). -/
def restartProg (p : Prog) : Prog :=
  .seq (.step (.push true)) (.scan (restartBody p))

/-- Cumulative random bits read by attempts `0, 1, ..., k` of `a : Attempt p s`. -/
def attemptUsedThrough {p : Prog} {s : Tape} (a : Attempt p s) (ω : Stream) : ℕ → ℕ
  | 0 => a.used ω
  | k + 1 => a.used ω + attemptUsedThrough a (shiftBits (a.used ω) ω) k

/-- Cumulative bit steps of the loop of `restartProg p` through attempt `k`
(succeeding on attempt `k`), including the final loop test. -/
def attemptLoopTime {p : Prog} {s : Tape} (a : Attempt p s) (ω : Stream) : ℕ → ℕ
  | 0 => a.time ω + 4
  | k + 1 => (a.time ω + 4) + attemptLoopTime a (shiftBits (a.used ω) ω) k

theorem attempt_trial_attempt_succ {p : Prog} {s : Tape} (a : Attempt p s) (ω : Stream)
    (j : ℕ) : a.trial.attempt ω (j + 1) = a.trial.attempt (shiftBits (a.used ω) ω) j :=
  a.trial.attempt_succ ω j

private theorem restartLoop_runs {p : Prog} {l : List Bool} {b : Bool} (a : Attempt p ⟨l, [], b⟩)
    (hfr : ∀ v, (a.final v).right = []) :
    ∀ (k : ℕ) (ω : Stream),
      (∀ i < k, (a.final (a.trial.attempt ω i)).bit = false) →
      (a.final (a.trial.attempt ω k)).bit = true →
      Runs (.scan (restartBody p)) ⟨l, [true], b⟩ ω (a.final (a.trial.attempt ω k))
        (attemptUsedThrough a ω k) (attemptLoopTime a ω k)
  | 0, ω, _, hsucc => by
    rw [Trial.attempt_zero] at hsucc ⊢
    have hpop : Runs (.step .pop) ⟨l, [true], b⟩ ω ⟨l, [], b⟩ 0 1 := runs_step' rfl
    have hbr : Runs (.branch .skip (.step (.push true))) (a.final ω)
        (shiftBits (a.used ω) ω) (a.final ω) 0 1 :=
      runs_branch' (by simp only [hsucc, ↓reduceIte]; exact Runs.skip) rfl
    have hinner := runs_seq' (a.runs ω) hbr rfl rfl
    have hbody : Runs (restartBody p) ⟨l, [true], b⟩ ω (a.final ω) (a.used ω) (a.time ω + 2) :=
      runs_seq' hpop (by rw [shiftBits_zero_fun]; exact hinner) (by simp) (by omega)
    exact runs_more' (by simp) hbody (Runs.done (hfr ω)) (by simp [attemptUsedThrough])
      (by simp [attemptLoopTime])
  | k + 1, ω, hfail, hsucc => by
    have hf0 : (a.final ω).bit = false := by
      have := hfail 0 (Nat.zero_lt_succ k)
      rwa [Trial.attempt_zero] at this
    have hrest_tape : a.final ω = ⟨l, [], b⟩ := a.restore ω hf0
    have hb : b = false := by rw [hrest_tape] at hf0; exact hf0
    subst hb
    have hpop : Runs (.step .pop) ⟨l, [true], false⟩ ω ⟨l, [], false⟩ 0 1 := runs_step' rfl
    have hrun := a.runs ω
    rw [hrest_tape] at hrun
    have hbr : Runs (.branch .skip (.step (.push true))) ⟨l, [], false⟩
        (shiftBits (a.used ω) ω) ⟨l, [true], false⟩ 0 2 :=
      runs_branch' (runs_step' rfl) rfl
    have hinner := runs_seq' hrun hbr rfl rfl
    have hbody : Runs (restartBody p) ⟨l, [true], false⟩ ω ⟨l, [true], false⟩ (a.used ω)
        (a.time ω + 3) :=
      runs_seq' hpop (by rw [shiftBits_zero_fun]; exact hinner) (by simp) (by omega)
    have hfail' : ∀ i < k,
        (a.final (a.trial.attempt (shiftBits (a.used ω) ω) i)).bit = false := fun i hi => by
      rw [← attempt_trial_attempt_succ]; exact hfail (i + 1) (Nat.succ_lt_succ hi)
    have hsucc' : (a.final (a.trial.attempt (shiftBits (a.used ω) ω) k)).bit = true := by
      rw [← attempt_trial_attempt_succ]; exact hsucc
    have ih := restartLoop_runs a hfr k (shiftBits (a.used ω) ω) hfail' hsucc'
    rw [← attempt_trial_attempt_succ] at ih
    exact runs_more' (by simp) hbody ih (by simp [attemptUsedThrough])
      (by simp [attemptLoopTime]; omega)

/-- **Exact `Cost.Runs` realization of the restart loop for any `Cost.Attempt p s`.**
Whenever attempt `k` is the first successful attempt, `restartProg p` halts on
`a.final (a.trial.attempt ω k)`, consumes `attemptUsedThrough a ω k` bits, and takes
`attemptLoopTime a ω k + 1` bit steps. The hypothesis `(a.final v).right = []` is essential:
the loop exits only on an empty right stack. -/
theorem restartProg_runs_of_attempt {p : Prog} {s : Tape} (a : Attempt p s)
    (hsr : s.right = []) (hfr : ∀ v, (a.final v).right = [])
    (k : ℕ) (ω : Stream)
    (hfail : ∀ i < k, (a.final (a.trial.attempt ω i)).bit = false)
    (hsucc : (a.final (a.trial.attempt ω k)).bit = true) :
    Runs (restartProg p) s ω (a.final (a.trial.attempt ω k))
      (attemptUsedThrough a ω k) (attemptLoopTime a ω k + 1) := by
  obtain ⟨l, r, b⟩ := s
  simp only at hsr
  subst hsr
  have hloop := restartLoop_runs a hfr k ω hfail hsucc
  exact runs_seq' (runs_step' (op := .push true) rfl) (by rw [shiftBits_zero_fun]; exact hloop)
    (by simp) (by omega)

theorem attemptUsedThrough_eq_sum {p : Prog} {s : Tape} (a : Attempt p s) (ω : Stream) (k : ℕ) :
    attemptUsedThrough a ω k = ∑ j ∈ Finset.range (k + 1), a.used (a.trial.attempt ω j) := by
  induction k generalizing ω with
  | zero => simp [attemptUsedThrough]
  | succ k ih =>
    rw [attemptUsedThrough, ih, Finset.sum_range_succ' _ (k + 1)]
    simp only [attempt_trial_attempt_succ, Trial.attempt_zero]
    omega

theorem attemptLoopTime_eq_sum {p : Prog} {s : Tape} (a : Attempt p s) (ω : Stream) (k : ℕ) :
    attemptLoopTime a ω k = ∑ j ∈ Finset.range (k + 1), (a.time (a.trial.attempt ω j) + 4) := by
  induction k generalizing ω with
  | zero => simp [attemptLoopTime]
  | succ k ih =>
    rw [attemptLoopTime, ih, Finset.sum_range_succ' _ (k + 1)]
    simp only [attempt_trial_attempt_succ, Trial.attempt_zero]
    omega

/-- On any stream where attempt `k` is the first success, `attemptUsedThrough` equals
`a.trial.totalUsed ω`, and `attemptLoopTime + 1 ≤ 4 * a.trial.totalCost ω + 1`. -/
theorem attempt_cost_and_used_match {p : Prog} {s : Tape} (a : Attempt p s) (ω : Stream) (k : ℕ)
    (hfail : ∀ i < k, (a.final (a.trial.attempt ω i)).bit = false)
    (hsucc : (a.final (a.trial.attempt ω k)).bit = true) :
    ((attemptUsedThrough a ω k : ℕ) : ℝ≥0∞) = a.trial.totalUsed ω ∧
    ((attemptLoopTime a ω k + 1 : ℕ) : ℝ≥0∞) ≤ 4 * a.trial.totalCost ω + 1 := by
  classical
  have hF : ∀ j, a.trial.Fails ω j ↔ (a.final (a.trial.attempt ω j)).bit = false := by
    intro j
    simp only [Trial.Fails, Attempt.trial]
    cases (a.final (a.trial.attempt ω j)).bit <;> simp
  have hle : ∀ j, (∀ i < j, a.trial.Fails ω i) ↔ j ≤ k := by
    intro j
    constructor
    · intro h
      by_contra hgt
      have := (hF k).1 (h k (by omega))
      rw [hsucc] at this
      cases this
    · intro hj i hi
      exact (hF i).2 (hfail i (lt_of_lt_of_le hi hj))
  constructor
  · rw [attemptUsedThrough_eq_sum, Trial.totalUsed, tsum_eq_sum (s := Finset.range (k + 1))]
    · rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [ite_eq_left ((hle j).2 hjk)]
      rfl
    · intro j hj
      have hgt : ¬ j ≤ k := fun h => hj (Finset.mem_range.2 (Nat.lt_succ_of_le h))
      rw [ite_eq_right (fun h => hgt ((hle j).1 h))]
  · rw [attemptLoopTime_eq_sum, Trial.totalCost, tsum_eq_sum (s := Finset.range (k + 1))]
    · rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum, Finset.mul_sum]
      refine add_le_add_left (Finset.sum_le_sum fun j hj => ?_) 1
      have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [ite_eq_left ((hle j).2 hjk)]
      show ((a.time (a.trial.attempt ω j) + 4 : ℕ) : ℝ≥0∞) ≤
        4 * ((a.time (a.trial.attempt ω j) + 1 : ℕ) : ℝ≥0∞)
      norm_cast
      omega
    · intro j hj
      have hgt : ¬ j ≤ k := fun h => hj (Finset.mem_range.2 (Nat.lt_succ_of_le h))
      rw [ite_eq_right (fun h => hgt ((hle j).1 h))]

theorem attempt_fails_iff {p : Prog} {s : Tape} (a : Attempt p s) (ω : Stream) (j : ℕ) :
    a.trial.Fails ω j ↔ (a.final (a.trial.attempt ω j)).bit = false := by
  simp only [Trial.Fails, Attempt.trial]
  cases (a.final (a.trial.attempt ω j)).bit <;> simp

/-- **Restart loop against `Trial.output`.** On every stream with a successful attempt,
`restartProg p` halts with exactly the bits counted by `totalUsed`, within
`4 * totalCost + 1` steps, and its final right stack is the output of `a.trial`. -/
theorem restartProg_runs_output {p : Prog} {s : Tape} (a : Attempt p s)
    (hsr : s.right = []) (hfr : ∀ v, (a.final v).right = []) (ω : Stream)
    (h : ∃ j, ¬ a.trial.Fails ω j) :
    ∃ t n c, Runs (restartProg p) s ω t n c ∧ a.trial.output ω = some t.right ∧
      (n : ℝ≥0∞) = a.trial.totalUsed ω ∧ (c : ℝ≥0∞) ≤ 4 * a.trial.totalCost ω + 1 := by
  classical
  set k := Nat.find h
  have hsucc : (a.final (a.trial.attempt ω k)).bit = true := by
    have := Nat.find_spec h
    rw [attempt_fails_iff] at this
    simpa using this
  have hfail : ∀ i < k, (a.final (a.trial.attempt ω i)).bit = false := fun i hi =>
    (attempt_fails_iff a ω i).1 (not_not.1 (Nat.find_min h hi))
  obtain ⟨hu, hc⟩ := attempt_cost_and_used_match a ω k hfail hsucc
  refine ⟨_, _, _, restartProg_runs_of_attempt a hsr hfr k ω hfail hsucc, ?_, hu, hc⟩
  unfold Trial.output
  rw [dite_eq_left h]
  change (if (a.final (a.trial.attempt ω k)).bit then some (a.final (a.trial.attempt ω k)).right
    else none) = _
  rw [hsucc]
  rfl

/-- **Direct instantiation on `TrialRewind.slotTrialAttempt E h idx`.**
Restarting a single slot's rewind-equipped trial runs in pure `Cost.Runs` via
`restartProg (slotTrialRewind E idx).prog`, halting on the first successful attempt with exact
random-bit consumption and linear-factor bit cost. -/
theorem slotTrialRestart_runs {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ)
    (idx : Fin (Partition.maxBoxCount E)) (n : ℕ) (ω : Stream)
    (hfail : ∀ i < n,
      ((slotTrialAttempt E h idx).final ((slotTrialAttempt E h idx).trial.attempt ω i)).bit = false)
    (hsucc :
      ((slotTrialAttempt E h idx).final ((slotTrialAttempt E h idx).trial.attempt ω n)).bit = true) :
    Runs (restartProg (slotTrialRewind E idx).prog) ⟨rest (cleanOut E h) [], [], false⟩ ω
      ((slotTrialAttempt E h idx).final ((slotTrialAttempt E h idx).trial.attempt ω n))
      (attemptUsedThrough (slotTrialAttempt E h idx) ω n)
      (attemptLoopTime (slotTrialAttempt E h idx) ω n + 1) :=
  restartProg_runs_of_attempt (slotTrialAttempt E h idx) rfl (fun _ => rfl) n ω hfail hsucc

/-! ## 6. Difference followed by the zero test, without moving the marks (`diffZerosProg`)

`diffProg` leaves the difference on `left` above a `false` sentinel, while `zerosProg` expects its
marks on `right`. `zerosLeftProg` reads the difference directly from `left`, keeping a single
"all zero so far" flag on `right`. The branch on the flag selects one of two fixed copies
`zlHandle true` and `zlHandle false` of the per-mark code, so no extra register is assumed. -/

/-- Per-cell code with the flag value `a` known at compile time: move left onto the next cell; on
a mark, pop it, draw a bit and push the new flag `a && !bit`; on the sentinel, pop it and leave
`a` in the register with an empty right stack. -/
def zlHandle (a : Bool) : Prog :=
  .seq (.step .left) (.seq (.step .read) (.branch
    (.seq (.step .pop) (.seq .draw (.branch (.step (.push false)) (.step (.push a)))))
    (.seq (.step .pop) (setBit a))))

/-- Loop body: read and pop the flag, then dispatch on it. -/
def zlBody : Prog :=
  .seq (.step .read) (.seq (.step .pop) (.branch (zlHandle true) (zlHandle false)))

/-- Push the initial flag `true` and run the loop. -/
def zerosLeftProg : Prog := .seq (.step (.push true)) (.scan zlBody)

theorem zlHandle_mark (a c : Bool) (L : List Bool) (ω : Stream) :
    Runs (zlHandle a) ⟨true :: L, [], c⟩ ω ⟨L, [a && !ω 0], ω 0⟩ 1 7 := by
  have hin : Runs (.branch (.step (.push false)) (.step (.push a))) ⟨L, [], ω 0⟩
      (shiftBits 1 ω) ⟨L, [a && !ω 0], ω 0⟩ 0 2 := by
    refine runs_branch' ?_ rfl
    cases h : ω 0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      exact runs_step' (by simp [Op.apply])
  have hdraw : Runs (.seq .draw (.branch (.step (.push false)) (.step (.push a))))
      ⟨L, [], true⟩ ω ⟨L, [a && !ω 0], ω 0⟩ 1 3 := runs_seq' Runs.draw hin rfl rfl
  have hpop : Runs (.seq (.step .pop)
      (.seq .draw (.branch (.step (.push false)) (.step (.push a)))))
      ⟨L, [true], true⟩ ω ⟨L, [a && !ω 0], ω 0⟩ 1 4 :=
    runs_seq' (runs_step' rfl) (by rw [shiftBits_zero_fun]; exact hdraw) rfl rfl
  have hbr : Runs (.branch
      (.seq (.step .pop) (.seq .draw (.branch (.step (.push false)) (.step (.push a)))))
      (.seq (.step .pop) (setBit a))) ⟨L, [true], true⟩ ω ⟨L, [a && !ω 0], ω 0⟩ 1 5 :=
    runs_branch' hpop rfl
  have hread := runs_seq' (s := ⟨L, [true], c⟩) (runs_step' (op := .read) rfl)
    (by rw [shiftBits_zero_fun]; exact hbr) rfl rfl
  exact runs_seq' (runs_step' (op := .left) rfl) (by rw [shiftBits_zero_fun]; exact hread)
    rfl rfl

theorem zlHandle_sentinel (a c : Bool) (S : List Bool) (ω : Stream) :
    Runs (zlHandle a) ⟨false :: S, [], c⟩ ω ⟨S, [], a⟩ 0 7 := by
  have hset : Runs (setBit a) ⟨S, [], false⟩ ω ⟨S, [], a⟩ 0 3 :=
    runs_seq' (runs_step' rfl) (runs_seq' (runs_step' rfl) (runs_step' rfl) rfl rfl) rfl rfl
  have hpop : Runs (.seq (.step .pop) (setBit a)) ⟨S, [false], false⟩ ω ⟨S, [], a⟩ 0 4 :=
    runs_seq' (runs_step' rfl) (by rw [shiftBits_zero_fun]; exact hset) rfl rfl
  have hbr : Runs (.branch
      (.seq (.step .pop) (.seq .draw (.branch (.step (.push false)) (.step (.push a)))))
      (.seq (.step .pop) (setBit a))) ⟨S, [false], false⟩ ω ⟨S, [], a⟩ 0 5 :=
    runs_branch' hpop rfl
  have hread := runs_seq' (s := ⟨S, [false], c⟩) (runs_step' (op := .read) rfl)
    (by rw [shiftBits_zero_fun]; exact hbr) rfl rfl
  exact runs_seq' (runs_step' (op := .left) rfl) (by rw [shiftBits_zero_fun]; exact hread)
    rfl rfl

theorem zlBody_runs {L : List Bool} {a c : Bool} {ω : Stream} {t : Tape} {n k : ℕ}
    (h : Runs (zlHandle a) ⟨L, [], a⟩ ω t n k) :
    Runs zlBody ⟨L, [a], c⟩ ω t n (k + 3) := by
  have hbr : Runs (.branch (zlHandle true) (zlHandle false)) ⟨L, [], a⟩ ω t n (k + 1) :=
    runs_branch' (by cases a <;> exact h) rfl
  have hpop := runs_seq' (s := ⟨L, [a], a⟩) (runs_step' (op := .pop) rfl)
    (by rw [shiftBits_zero_fun]; exact hbr) rfl rfl
  exact runs_seq' (runs_step' (op := .read) rfl) (by rw [shiftBits_zero_fun]; exact hpop)
    (by simp) (by omega)

theorem zeros_replicate (x : Stack) (ω : Stream) : zeros (List.replicate x.length ()) ω = zeros x ω := by
  congr 1
  exact (List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩).symm

/-- The loop of `zerosLeftProg`: from `n` marks above the sentinel and the flag `a`, it consumes
exactly `n` random bits, removes the marks and the sentinel, and leaves `a && zeros` in the
register in exactly `11 * n + 12` steps. -/
theorem zerosLeftLoop_runs (S : List Bool) :
    ∀ (n : ℕ) (a b : Bool) (ω : Stream),
      Runs (.scan zlBody) ⟨List.replicate n true ++ false :: S, [a], b⟩ ω
        ⟨S, [], a && zeros (List.replicate n ()) ω⟩ n (11 * n + 12)
  | 0, a, b, ω => by
    have hbody := zlBody_runs (c := b) (zlHandle_sentinel a a S ω)
    have h := runs_more' (by simp) hbody (Runs.done rfl) rfl rfl
    exact runs_cast h (by simp [zeros]) rfl rfl
  | n + 1, a, b, ω => by
    have hbody := zlBody_runs (c := b) (zlHandle_mark a a (List.replicate n true ++ false :: S) ω)
    have ih := zerosLeftLoop_runs S n (a && !ω 0) (ω 0) (shiftBits 1 ω)
    have h := runs_more' (by simp) hbody ih rfl rfl
    refine runs_cast h ?_ (by omega) (by omega)
    simp [List.replicate_succ, zeros_cons, Bool.and_assoc]

/-- `diffProg` followed by `zerosLeftProg`. -/
def diffZerosProg : Prog := .seq diffProg zerosLeftProg

/-- Exact bit time of `diffZerosProg`. -/
def diffZerosTime (x y : Stack) : ℕ := 6 * y.length + 1 + (11 * (x.length - y.length) + 13)

/-- **Difference and zero test as one program.** From `unaryBits x ++ false :: S` on `left` and
`unaryBits y` on `right`, `diffZerosProg` consumes exactly `(scan diffMode x y).length` random bits,
restores `left = S`, empties `right`, and leaves `zeros (scan diffMode x y) ω` in the register. -/
theorem diffZerosProg_runs (x y : Stack) (S : List Bool) (b : Bool) (ω : Stream) :
    Runs diffZerosProg ⟨unaryBits x ++ false :: S, unaryBits y, b⟩ ω
      ⟨S, [], zeros (scan diffMode x y) ω⟩ (scan diffMode x y).length (diffZerosTime x y) := by
  obtain ⟨b', hdiff⟩ := diffProg_runs x y S b ω
  set d := scan diffMode x y with hd
  have hloop := zerosLeftLoop_runs S d.length true b' ω
  rw [Bool.true_and, zeros_replicate] at hloop
  have hz : Runs zerosLeftProg ⟨unaryBits d ++ false :: S, [], b'⟩ ω
      ⟨S, [], zeros d ω⟩ d.length (11 * d.length + 13) :=
    runs_seq' (runs_step' rfl) (by rw [shiftBits_zero_fun]; exact hloop) (by simp) (by omega)
  refine runs_seq' hdiff (by rw [shiftBits_zero_fun]; exact hz) (by simp) ?_
  simp [diffZerosTime, hd, scan_diff_length]

/-- The exact time is within a constant factor of the hybrid-model charge
`scanTime x y + drawTime (scan diffMode x y)` for the same work. -/
theorem diffZerosTime_le (x y : Stack) :
    diffZerosTime x y ≤ 3 * (scanTime x y + drawTime (scan diffMode x y)) + 5 := by
  rw [(scan_spec x y).2.2, drawTime_eq, scan_diff_length, diffZerosTime]
  have : y.length ≤ max x.length y.length := le_max_right _ _
  omega

/-! ## 7. Padding test followed by the selected branch (`padBranchProg`)

Every `RStage` runs on `rest cs E` for an arbitrary bottom `E` of the left stack. Placing the
unary marks and the sentinel above `rest cs E`, the zero test removes them and the branch runs on
exactly the tape it expects. On a failed zero test the branch is still run, so that the number of
random bits matches the fixed-length reference `Family.draws`, and the register is cleared. -/

/-- Zero test on the padding, then the branch program `p` on both outcomes. -/
def padBranchProg (p : Prog) : Prog := .seq diffZerosProg (.branch p (.seq p (setBit false)))

section padBranch
variable {w : ℕ} [NeZero w]

theorem padBranchProg_runs (S : RStage w) {cs : List (Cell w)} (hcs : Marked cs)
    (E : List Bool) (x y : Stack) (b : Bool) (ω : Stream) :
    Runs (padBranchProg S.prog) ⟨unaryBits x ++ false :: rest cs E, unaryBits y, b⟩ ω
      ⟨rest (S.out cs (shiftBits (scan diffMode x y).length ω)) E, [],
        zeros (scan diffMode x y) ω && S.bit cs (shiftBits (scan diffMode x y).length ω)⟩
      ((scan diffMode x y).length + S.used cs (shiftBits (scan diffMode x y).length ω))
      (diffZerosTime x y + (S.time cs (shiftBits (scan diffMode x y).length ω) +
        (if zeros (scan diffMode x y) ω then 1 else 4))) := by
  have hdz := diffZerosProg_runs x y (rest cs E) b ω
  set d := scan diffMode x y
  set ω' := shiftBits d.length ω
  have hS := S.runs hcs E (zeros d ω) ω'
  refine runs_seq' hdz ?_ rfl rfl
  cases hz : zeros d ω
  · have hset : Runs (setBit false) ⟨rest (S.out cs ω') E, [], S.bit cs ω'⟩
        (shiftBits (S.used cs ω') ω') ⟨rest (S.out cs ω') E, [], false⟩ 0 3 :=
      runs_seq' (runs_step' rfl) (runs_seq' (runs_step' rfl) (runs_step' rfl) rfl rfl) rfl rfl
    rw [hz] at hS
    exact runs_branch' (by simpa using runs_seq' hS hset rfl rfl) (by simp)
  · rw [hz] at hS
    exact runs_branch' (by simpa using hS) (by simp)

/-- Output of a final tape, read on the output tracks as `stageTrial` reads it. -/
def tapeOutput {m : ℕ} (outT : Fin m → Fin w) (cs : List (Cell w)) (ok : Bool) :
    Option (Fin m → ℕ) :=
  if ok then some fun i => (num (outT i) cs).toNat else none

end padBranch

attribute [local instance] TrialCost.Family.Code.nz in
open TrialCost.Family in
/-- **The selected branch of the fixed-length family as one program.** For a prepared branch `r`
and the common payload stack `x`, `padBranchProg r.code.prog.prog` started on
`unaryBits x ++ false :: rest r.cs E` with `unaryBits r.marks` on `right`:
* reads exactly `draws x (some r) ω` random bits,
* ends with output tracks whose reading equals `body x (some r) ω`,
* takes at most `3 * branchTime x ω (some r) + 3` steps. -/
theorem ready_padBranch_runs {m : ℕ} (r : Ready m) (x : Stack) (E : List Bool) (b : Bool)
    (ω : Stream) :
    ∃ cs' ok c,
      Runs (padBranchProg r.code.prog.prog)
        ⟨unaryBits x ++ false :: rest r.cs E, unaryBits r.marks, b⟩ ω
        ⟨rest cs' E, [], ok⟩ (draws x (some r) ω) c ∧
      tapeOutput r.code.outTracks cs' ok = body x (some r) ω ∧
      c ≤ 3 * branchTime x ω (some r) + 3 := by
  have h := padBranchProg_runs r.code.prog r.marked E x r.marks b ω
  refine ⟨_, _, _, h, ?_, ?_⟩
  · simp only [tapeOutput, body, pad, Ready.sample, stageTrial]
    by_cases hz : zeros (scan diffMode x r.marks) ω = true <;> simp [hz]
  · have hdz := diffZerosTime_le x r.marks
    simp only [branchTime, pad, Ready.sample, stageTrial]
    split_ifs <;> omega

/-! ## 8. What a single program can output on `right`

`Runs` exits a `scan` only on an empty right stack. Hence after the last loop of a run only the
straight-line remainder of the program can write to `right`, and the output
`(a.final ω).right` of `Attempt.trial` is short or the run is loop-free. This explains why the
existing attempts keep their output on `left` (`slotTrialAttempt` has `final.right = []`), and
why `Realization.execution`, whose output is `final.right`, cannot by itself carry a vector of
unbounded length. -/

/-- Number of constructors of a program. -/
def progSize : Prog → ℕ
  | .skip => 1
  | .step _ => 1
  | .draw => 1
  | .seq p q => progSize p + progSize q + 1
  | .branch p q => progSize p + progSize q + 1
  | .scan p => progSize p + 1

theorem op_right_length_le (op : Op) (s : Tape) :
    (op.apply s).right.length ≤ s.right.length + 1 := by
  obtain ⟨l, r, b⟩ := s
  cases op <;> cases l <;> cases r <;> simp [Op.apply] <;> omega

/-- Over a run, the right stack grows by at most one cell per step. -/
theorem runs_right_length_le {p : Prog} {s t : Tape} {ω : Stream} {n c : ℕ}
    (h : Runs p s ω t n c) : t.right.length ≤ s.right.length + c := by
  induction h with
  | step => exact op_right_length_le _ _
  | draw => simp
  | _ => omega

/-- A run of a loop ends on an empty right stack. -/
theorem runs_scan_right_nil {p : Prog} {s t : Tape} {ω : Stream} {n c : ℕ}
    (h : Runs (.scan p) s ω t n c) : t.right = [] := by
  generalize hq : Prog.scan p = q at h
  induction h with
  | done e => exact e
  | more _ _ _ _ ih => exact ih hq
  | _ => cases hq

/-- **Output length of a single program.** Either the final right stack has at most `progSize p`
cells, or the whole run took at most `progSize p` steps. -/
theorem runs_right_short_or_fast {p : Prog} {s t : Tape} {ω : Stream} {n c : ℕ}
    (h : Runs p s ω t n c) : t.right.length ≤ progSize p ∨ c ≤ progSize p := by
  induction h with
  | skip => right; simp [progSize]
  | step => right; simp [progSize]
  | draw => right; simp [progSize]
  | @branch s _ p q _ _ _ _ ih =>
    cases hb : s.bit <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at ih <;>
      simp only [progSize] <;> omega
  | done e => left; simp [e]
  | more _ _ h₂ =>
    left; rw [runs_scan_right_nil h₂]; simp
  | seq _ h₂ ih₁ ih₂ =>
    have g₂ := runs_right_length_le h₂
    simp only [progSize]
    omega

/-- For an attempt, an output on `right` longer than the program is only possible when the
attempt runs in at most `progSize p` steps and so reads at most `progSize p` random bits. -/
theorem attempt_right_short_or_fast {p : Prog} {s : Tape} (a : Attempt p s) (ω : Stream) :
    (a.final ω).right.length ≤ progSize p ∨ (a.used ω ≤ progSize p ∧ a.time ω ≤ progSize p) := by
  rcases runs_right_short_or_fast (a.runs ω) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨((a.runs ω).used_le).trans h, h⟩

/-! ## 9. Boundary examples: empty stacks, equal lengths, head failure, multiple rejections -/

section Examples

/-- Empty stack for `collectProg`, `diffProg`, and `zerosProg`. -/
theorem example_empty_stacks (E : List Bool) (b : Bool) (ω : Stream) :
    (∃ b', Runs collectProg ⟨E, [], b⟩ ω ⟨E, [], b'⟩ 0 1) ∧
    (∃ b', Runs diffProg ⟨false :: E, [], b⟩ ω ⟨false :: E, [], b'⟩ 0 1) ∧
    Runs zerosProg ⟨E, [], b⟩ ω ⟨E, [], true⟩ 0 6 :=
  ⟨collectProg_runs [] E b ω, by simpa [unaryBits, scan] using diffProg_runs [] [] E b ω,
    zerosProg_runs [] E b ω⟩

/-- Equal-length unary stacks for `diffProg`: produces an empty difference stack `[]` in
`6 * n + 1` steps with `0` random bits. -/
theorem example_equal_length_diff (n : ℕ) (E : List Bool) (b : Bool) (ω : Stream) :
    ∃ b', Runs diffProg ⟨List.replicate n true ++ false :: E, List.replicate n true, b⟩ ω
      ⟨false :: E, [], b'⟩ 0 (6 * n + 1) := by
  obtain ⟨b', h⟩ := diffProg_runs (List.replicate n ()) (List.replicate n ()) E b ω
  refine ⟨b', runs_cast (by simpa [unaryBits] using h) ?_ rfl rfl⟩
  have hlen : (scan diffMode (List.replicate n ()) (List.replicate n ())).length = 0 := by
    simp [scan_diff_length]
  simp [List.length_eq_zero_iff.1 hlen]

/-- Saturating subtraction `x < y`: `diffProg` leaves no marks and keeps the sentinel. -/
theorem example_diff_saturates (E : List Bool) (b : Bool) (ω : Stream) :
    ∃ b', Runs diffProg ⟨[true, false] ++ E, [true, true, true], b⟩ ω
      ⟨false :: E, [], b'⟩ 0 19 := by
  obtain ⟨b', h⟩ := diffProg_runs [()] [(), (), ()] E b ω
  exact ⟨b', by simpa [unaryBits, scan, emit, diffMode] using h⟩

/-- Head failure (`ω 0 = true`) on a nonempty unary stack of length `n + 1`: `zerosProg` still
consumes all `n + 1` random bits, restores `E`, and leaves `bit = false`. -/
theorem example_zeros_head_failure (n : ℕ) (E : List Bool) (b : Bool) (ω : Stream)
    (h0 : ω 0 = true) :
    Runs zerosProg ⟨E, List.replicate (n + 1) true, b⟩ ω ⟨E, [], false⟩ (n + 1)
      (zerosProgTime (List.replicate (n + 1) ()) ω) := by
  have h := zerosProg_runs (List.replicate (n + 1) ()) E b ω
  have hz : zeros (List.replicate (n + 1) ()) ω = false := by
    simp [List.replicate_succ, zeros_cons, h0]
  rw [hz] at h
  simpa [unaryBits] using h

/-- Concrete 1-bit `Attempt` (draws 1 random bit; succeeds iff `ω 0 = true`) illustrating
multiple rejections in `restartProg`. -/
def coinAttempt : Attempt .draw ⟨[], [], false⟩ where
  final ω := ⟨[], [], ω 0⟩
  used _ := 1
  time _ := 1
  runs _ := Runs.draw
  restore ω h := by
    simp only at h
    simp [h]

theorem coinAttempt_start (ω : Stream) (n : ℕ) : coinAttempt.trial.start ω n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show coinAttempt.trial.start ω n + 1 = n + 1
    rw [ih]

theorem coinAttempt_bit (ω : Stream) (i : ℕ) :
    (coinAttempt.final (coinAttempt.trial.attempt ω i)).bit = ω i := by
  show shiftBits (coinAttempt.trial.start ω i) ω 0 = ω i
  simp [shiftBits, coinAttempt_start]

/-- Two rejections then success on attempt `2`: `3` random bits and `3 * (1 + 4) + 1` steps. -/
theorem example_restart_two_rejections :
    Runs (restartProg .draw) ⟨[], [], false⟩ (fun i => decide (i = 2)) ⟨[], [], true⟩ 3 16 := by
  have hfail : ∀ i < 2,
      (coinAttempt.final (coinAttempt.trial.attempt (fun i => decide (i = 2)) i)).bit = false := by
    intro i hi
    rw [coinAttempt_bit]
    simp only [decide_eq_false_iff_not]
    omega
  have hsucc :
      (coinAttempt.final (coinAttempt.trial.attempt (fun i => decide (i = 2)) 2)).bit = true := by
    rw [coinAttempt_bit]; rfl
  have hr := restartProg_runs_of_attempt coinAttempt rfl (fun _ => rfl) 2 _ hfail hsucc
  refine runs_cast hr ?_ rfl rfl
  show (⟨[], [], _⟩ : Tape) = _
  rw [Tape.mk.injEq]
  exact ⟨rfl, rfl, hsucc⟩

/-- The region below the sentinel may begin with `true`: it is restored unchanged. -/
theorem example_diffZeros_true_below_sentinel (S : List Bool) (b : Bool) (ω : Stream) :
    Runs diffZerosProg ⟨[true, true, false, true] ++ S, [true], b⟩ ω
      ⟨true :: S, [], !ω 0⟩ 1 31 := by
  have h := diffZerosProg_runs [(), ()] [()] (true :: S) b ω
  simpa [unaryBits, scan, emit, diffMode, diffZerosTime, zeros_cons, zeros] using h

/-- A `1` at the head of the padding still consumes the whole padding: with two padding cells
and `ω 0 = true`, both bits are read and the test fails. -/
theorem example_diffZeros_head_one (S : List Bool) (b : Bool) (ω : Stream) (h0 : ω 0 = true) :
    Runs diffZerosProg ⟨[true, true, false] ++ S, [], b⟩ ω ⟨S, [], false⟩ 2 36 := by
  have h := diffZerosProg_runs [(), ()] [] S b ω
  simpa [unaryBits, scan, emit, diffMode, diffZerosTime, zeros_cons, h0] using h

/-- Invalid padding with a successful branch: the register is cleared all the same. -/
theorem example_padBranch_bad_padding {w : ℕ} [NeZero w] (S : RStage w) {cs : List (Cell w)}
    (hcs : Marked cs) (E : List Bool) (x y : Stack) (b : Bool) (ω : Stream)
    (hz : zeros (scan diffMode x y) ω = false) :
    ∃ t n c, Runs (padBranchProg S.prog) ⟨unaryBits x ++ false :: rest cs E, unaryBits y, b⟩ ω
      t n c ∧ t.bit = false :=
  ⟨_, _, _, padBranchProg_runs S hcs E x y b ω, by simp [hz]⟩

end Examples

end LinearFiber.UnaryModel
