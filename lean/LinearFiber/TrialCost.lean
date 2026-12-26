module

public import LinearFiber.Arithmetic
public import LinearFiber.Padding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One trial of the sampler on a prepared box

Programs of the bit machine of `LinearFiber.Cost`, on the track layout of
`LinearFiber.Arithmetic`, for one trial of Procedure 3 on a single prepared box: compute the field
lengths from the widths, read the word, decode the fields, test the sides, recover the point with
fixed coefficients and write it. No input-dependent numbers are multiplied: the field length of a
width is the bit length of `w - 1`, kept in unary as a mask, and the recovery uses only the fixed
matrix and denominator.

* `lenStage`: a right-to-left pass writes the unary mask of the bit length of a nonnegative number
  (`lenStage_mask`); with `w - 1` it gives `Padding.fieldLen w` cells (`prepJ_spec`).
* `DMachine`: a machine with finite control whose steps may draw one bit; `DMachine.rreach_scan`
  and `DMachine.rreach_prog` simulate it in the semantics of `Runs`, with two more bit steps per
  draw. `RStage` is a stage that draws bits; `RStage.seq`, `RStage.cond` compose them.
* `drawStage m t`: right to left, every cell of the mask on track `m` receives a fresh bit on track
  `t`. On a mask of `k` cells it reads exactly `k` bits, most significant first
  (`drawStage_mask`), so the field value is `Padding.ofBits` of the bits read (`sval_field`).
* `chain`: tests in turn, stopping at the first failure; `runChain_inv` evaluates it under an
  invariant.
* `trial Λ F`: prepare every coordinate, draw every field, test the sides (`ltJ`), integrality
  (`numR`) and signs (`signR`), then write the outputs `(g + G y) / D` (`outputs`).
* `trial_spec` and `trialOf_spec`: on a tape that `Encodes` a box with `Fits` headroom, a trial
  reads exactly `Padding.wordLen` bits and its result is `Padding.decode` of the single-box code
  on these bits (`decode_single`). `trialOf` is the trial as a `Trial` of `LinearFiber.Core`.
* `trial_linTime`, `trialOf_cost_le`: the time is at most `C` bit steps per cell for a constant `C`
  of the fixed data (number of tracks, matrix, denominator).

For several boxes, `Family.sampler` uses one prepared tape per branch and auxiliary unary
stacks. The header selects a branch, and parallel pops compute the padding length from the
maximum and the selected total. `Family.sampler_spec` and `Family.sampler_cost_le` cover
the fixed-length variant, including unused headers.
-/

@[expose] public section
namespace LinearFiber.TrialCost

open LinearFiber.Cost LinearFiber.Arithmetic

/-! ## Bit lengths in unary -/

/-- `sor s l`: entry `i` tells whether some bit of `l` at position `≥ i` is set, or `s`. -/
def sor (s : Bool) : List Bool → List Bool
  | [] => []
  | b :: l => (b || l.any id || s) :: sor s l

@[simp] theorem length_sor (s : Bool) (l : List Bool) : (sor s l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [sor, ih]

theorem any_eq_true_iff_uval_ne_zero (l : List Bool) : l.any id = true ↔ uval l ≠ 0 := by
  rw [Ne, uval_eq_zero_iff]
  simp

theorem size_uval_le (l : List Bool) : (uval l).size ≤ l.length := Nat.size_le.2 (uval_lt l)

theorem size_bit_add {b : Bool} {v : ℕ} (hv : v ≠ 0) : (b.toNat + 2 * v).size = v.size + 1 := by
  have e : Nat.bit b v = b.toNat + 2 * v := by cases b <;> simp [Nat.bit]; omega
  have h := Nat.size_bit (b := b) (n := v) (by rw [e]; omega)
  rw [e] at h
  exact h

/-- The suffix-or of a numeral is the unary mask of its bit length. -/
theorem sor_false_eq (l : List Bool) :
    sor false l = List.replicate (uval l).size true ++
      List.replicate (l.length - (uval l).size) false := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases hv : uval l = 0
    · have ha : l.any id = false := by
        rw [← Bool.not_eq_true, any_eq_true_iff_uval_ne_zero]; simpa using hv
      have hl : (uval l).size = 0 := by rw [hv]; rfl
      rw [sor, ih, ha, hl, uval_cons, hv]
      cases b <;> simp [List.replicate_succ]
    · have ha : l.any id = true := (any_eq_true_iff_uval_ne_zero l).2 hv
      have hle := size_uval_le l
      rw [sor, ih, ha, uval_cons, size_bit_add hv]
      rw [List.length_cons, show l.length + 1 - ((uval l).size + 1) = l.length - (uval l).size by
        omega]
      simp [List.replicate_succ]


theorem uval_eq_of_sval_nonneg {l : List Bool} (h : 0 ≤ sval l) : (uval l : ℤ) = sval l := by
  unfold sval at h ⊢
  cases hb : (l.getLast?.getD false) with
  | false => simp
  | true =>
    have : ((uval l : ℕ) : ℤ) < 2 ^ l.length := by exact_mod_cast uval_lt l
    rw [hb] at h
    simp at h
    omega

namespace Transducer
variable {w : ℕ} {S : Type} (T : LinearFiber.Arithmetic.Transducer w S)

theorem run_append (s : S) (A B : List (Cell w)) :
    T.run s (A ++ B) = ((T.run (T.run s A).1 B).1, (T.run s A).2 ++ (T.run (T.run s A).1 B).2) := by
  induction A generalizing s with
  | nil => rfl
  | cons c A ih => simp [ih]

end Transducer

section len
variable {w : ℕ}

/-- Right to left: track `t` receives whether track `u` has a set bit here or further right. -/
def lenT (u t : Fin w) : LinearFiber.Arithmetic.Transducer w Bool where
  code := Code.bool
  init := false
  step s c := (s || c u, Function.update c t (s || c u))
  step_dec _ _ := rfl

theorem lenT_run (u t : Fin w) (s : Bool) (cs : List (Cell w)) :
    ((lenT u t).run s cs.reverse).1 = ((track u cs).any id || s) ∧
      ∀ j, track j ((lenT u t).run s cs.reverse).2.reverse =
        if j = t then sor s (track u cs) else track j cs := by
  induction cs with
  | nil => simp [sor]
  | cons c cs ih =>
    obtain ⟨h₁, h₂⟩ := ih
    rw [List.reverse_cons, Transducer.run_append]
    simp only [LinearFiber.Arithmetic.Transducer.run_cons, LinearFiber.Arithmetic.Transducer.run_nil,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, track_cons, List.any_cons, h₁]
    refine ⟨by simp [lenT]; cases c u <;> simp, fun j => ?_⟩
    rw [h₂ j]
    by_cases hj : j = t
    · subst hj; simp [lenT, sor, Bool.or_comm, Bool.or_left_comm]
    · simp [lenT, hj]

variable [NeZero w]

/-- Track `t` receives the unary mask of the bit length of the nonnegative number on track `u`. -/
def lenStage (u t : Fin w) (ht : t ≠ 0) : Stage w :=
  (lenT u t).leftStage id (fun _ => rfl) (fun _ c => update_zero ht c _)

theorem lenStage_track (u : Fin w) {t : Fin w} (ht : t ≠ 0) (cs : List (Cell w)) (j : Fin w) :
    track j ((lenStage u t ht).out cs) = if j = t then sor false (track u cs) else track j cs :=
  (lenT_run u t false cs).2 j

theorem lenStage_length (u : Fin w) {t : Fin w} (ht : t ≠ 0) (cs : List (Cell w)) :
    ((lenStage u t ht).out cs).length = cs.length := by
  simp [lenStage, LinearFiber.Arithmetic.Transducer.leftStage]

theorem lenStage_time (u : Fin w) {t : Fin w} (ht : t ≠ 0) (cs : List (Cell w)) :
    (lenStage u t ht).time cs = LinearFiber.Arithmetic.Transducer.stageTime w 2 cs.length := rfl

/-- The mask of the bit length of a nonnegative number. -/
theorem lenStage_mask (u : Fin w) {t : Fin w} (ht : t ≠ 0) {cs : List (Cell w)}
    (h : 0 ≤ num u cs) :
    track t ((lenStage u t ht).out cs) = List.replicate (num u cs).toNat.size true ++
      List.replicate (cs.length - (num u cs).toNat.size) false := by
  have e : (num u cs).toNat = uval (track u cs) := by
    rw [num, ← uval_eq_of_sval_nonneg h]; simp
  simp only [lenStage_track, ↓reduceIte]
  rw [sor_false_eq, e, length_track]

end len


/-! ## Runs that draw bits -/

/-- `RReach p L R ω P k c`: from stacks `L`, `R` and any register, on the stream `ω`, `p` draws
`k` bits and stops after `c` steps in a tape satisfying `P`. -/
def RReach (p : Prog) (L R : List Bool) (ω : Stream) (P : Tape → Prop) (k c : ℕ) : Prop :=
  ∀ b, ∃ t, P t ∧ Runs p ⟨L, R, b⟩ ω t k c

theorem shiftBits_zero_eq (ω : Stream) : shiftBits 0 ω = ω := by
  funext i; simp [shiftBits]

theorem shiftBits_add_eq (a b : ℕ) (ω : Stream) : shiftBits b (shiftBits a ω) = shiftBits (a + b) ω := by
  funext i; simp [shiftBits, Nat.add_assoc]

section rreach
variable {p q : Prog} {L R L' R' : List Bool} {ω : Stream} {P Q : Tape → Prop} {k k' c c' : ℕ}

theorem rreach_of_reach (h : Reach p L R P c) (ω : Stream) : RReach p L R ω P 0 c := fun b => h b ω

theorem RReach.mono (h : RReach p L R ω P k c) (hPQ : ∀ t, P t → Q t) (hk : k = k') (hc : c = c') :
    RReach p L R ω Q k' c' := by
  intro b
  obtain ⟨t, ht, r⟩ := h b
  exact ⟨t, hPQ t ht, hk ▸ hc ▸ r⟩

theorem RReach.seq (h₁ : RReach p L R ω (At L' R') k c) (h₂ : RReach q L' R' (shiftBits k ω) P k' c') :
    RReach (.seq p q) L R ω P (k + k') (c + c') := by
  intro b
  obtain ⟨⟨L₁, R₁, v⟩, ⟨e₁, e₂⟩, r₁⟩ := h₁ b
  simp only at e₁ e₂
  subst e₁ e₂
  obtain ⟨t, ht, r₂⟩ := h₂ v
  exact ⟨t, ht, Runs.seq r₁ r₂⟩

theorem RReach.scan_more {body : Prog} {L₁ R₁ : List Bool} (hne : R ≠ [])
    (hb : RReach body L R ω (At L₁ R₁) k c) (hs : RReach (.scan body) L₁ R₁ (shiftBits k ω) P k' c') :
    RReach (.scan body) L R ω P (k + k') (c + c' + 1) := by
  intro b
  obtain ⟨⟨L₂, R₂, v⟩, ⟨e₁, e₂⟩, r₁⟩ := hb b
  simp only at e₁ e₂
  subst e₁ e₂
  obtain ⟨t, ht, r₂⟩ := hs v
  exact ⟨t, ht, Runs.more hne r₁ r₂⟩

theorem RReach.scan_done (body : Prog) (L : List Bool) (ω : Stream) :
    RReach (.scan body) L [] ω (At L []) 0 1 :=
  fun b => ⟨⟨L, [], b⟩, ⟨rfl, rfl⟩, .done rfl⟩

/-- A draw followed by a branch on the drawn bit. -/
theorem RReach.draw_branch {p₁ p₂ : Prog}
    (h : RReach (if ω 0 then p₁ else p₂) L R (shiftBits 1 ω) P k c) :
    RReach (.seq .draw (.branch p₁ p₂)) L R ω P (1 + k) (1 + (c + 1)) := by
  intro b
  obtain ⟨t, ht, r⟩ := h (ω 0)
  exact ⟨t, ht, Runs.seq Runs.draw (Runs.branch r)⟩

theorem rreach_decodeL {f : List Bool → Prog} (l : List Bool) (h : RReach (f l) L R ω P k c) :
    RReach (decodeL l.length f) (l ++ L) R ω P k (4 * l.length + c) := by
  induction l generalizing f with
  | nil => simpa [decodeL] using h
  | cons x l ih =>
    intro b
    obtain ⟨t, ht, r⟩ := ih (f := fun l => f (x :: l)) h x
    have rb : Runs (.branch (decodeL l.length fun l => f (true :: l))
        (decodeL l.length fun l => f (false :: l))) ⟨l ++ L, R, x⟩ (shiftBits 0 ω) t k
        (4 * l.length + c + 1) := by
      rw [shiftBits_zero_eq]; apply Runs.branch; cases x <;> exact r
    exact ⟨t, ht, runs_congr (Runs.seq (Runs.seq .step (.seq .step .step)) rb) (by simp)
      (by simp; omega)⟩

theorem rreach_decodeR {f : List Bool → Prog} (l : List Bool) (h : RReach (f l) L R ω P k c) :
    RReach (decodeR l.length f) L (l ++ R) ω P k (3 * l.length + c) := by
  induction l generalizing f with
  | nil => simpa [decodeR] using h
  | cons x l ih =>
    intro b
    obtain ⟨t, ht, r⟩ := ih (f := fun l => f (x :: l)) h x
    have rb : Runs (.branch (decodeR l.length fun l => f (true :: l))
        (decodeR l.length fun l => f (false :: l))) ⟨L, l ++ R, x⟩ (shiftBits 0 ω) t k
        (3 * l.length + c + 1) := by
      rw [shiftBits_zero_eq]; apply Runs.branch; cases x <;> exact r
    exact ⟨t, ht, runs_congr (Runs.seq (Runs.seq .step .step) rb) (by simp) (by simp; omega)⟩

end rreach

/-! ## Machines that draw bits

A step may draw one bit from the stream before acting; whether it draws depends only on the state
and the cell. -/

structure DMachine (w : ℕ) where
  Q : Type
  code : Code Q
  draws : Q → Cell w → Bool
  δ : Q → Cell w → Bool → Q × Cell w × Move
  δ_dec : ∀ q c x, code.enc (δ (code.dec (code.enc q)) c x).1 = code.enc (δ q c x).1 ∧
    (δ (code.dec (code.enc q)) c x).2 = (δ q c x).2
  draws_dec : ∀ q c, draws (code.dec (code.enc q)) c = draws q c

namespace DMachine
variable {w : ℕ} (M : DMachine w)

/-- Write the cell, move, push the new state. -/
def act (q : M.Q) (c : Cell w) (x : Bool) : Prog :=
  .seq (pushs (M.δ q c x).2.1.enc) (.seq ((M.δ q c x).2.2.prog w) (pushL (M.code.enc (M.δ q c x).1)))

def leaf (q : M.Q) (c : Cell w) : Prog :=
  if M.draws q c then .seq .draw (.branch (M.act q c true) (M.act q c false)) else M.act q c false

def body : Prog :=
  decodeL M.code.len fun qs => decodeR w fun cs => M.leaf (M.code.dec qs) (Cell.dec w cs)

/-- Bit steps of one loop body without a draw, test excluded. A draw adds two. -/
def cost : ℕ := 6 * M.code.len + 5 * w

/-- `Halts q L R ω q' L' n k`: as `Machine.Halts`, with `k` bits drawn from `ω`. -/
inductive Halts : M.Q → List (Cell w) → List (Cell w) → Stream → M.Q → List (Cell w) → ℕ → ℕ → Prop
  | halt {q : M.Q} {L : List (Cell w)} {ω : Stream} : Halts q L [] ω q L 0 0
  | right {q q₁ q' : M.Q} {L R L' : List (Cell w)} {c c' : Cell w} {ω : Stream} {n k : ℕ} :
      M.δ q c (M.draws q c && ω 0) = (q₁, c', .right) →
      Halts q₁ (c' :: L) R (if M.draws q c then shiftBits 1 ω else ω) q' L' n k →
      Halts q L (c :: R) ω q' L' (n + 1) (if M.draws q c then k + 1 else k)
  | left {q q₁ q' : M.Q} {L R L' : List (Cell w)} {c c' d : Cell w} {ω : Stream} {n k : ℕ} :
      M.δ q c (M.draws q c && ω 0) = (q₁, c', .left) →
      Halts q₁ L (d :: c' :: R) (if M.draws q c then shiftBits 1 ω else ω) q' L' n k →
      Halts q (d :: L) (c :: R) ω q' L' (n + 1) (if M.draws q c then k + 1 else k)

theorem Halts.congr {M : DMachine w} {q q' : M.Q} {L R L' : List (Cell w)} {ω : Stream} {n n' k k' : ℕ}
    (h : M.Halts q L R ω q' L' n k) (e : n = n') (e' : k = k') : M.Halts q L R ω q' L' n' k' :=
  e ▸ e' ▸ h

theorem reach_act_right {q q₁ : M.Q} {c c' : Cell w} {x : Bool} (h : M.δ q c x = (q₁, c', .right))
    (L R : List (Cell w)) (E : List Bool) :
    Reach (M.act q c x) (physL L ++ E) (physR R)
      (At (M.code.enc q₁ ++ (physL (c' :: L) ++ E)) (physR R)) (w + (w + 2 * M.code.len)) := by
  simp only [act, h, Move.prog]
  refine (reach_pushs _ _ _).mono (fun _ h => h) (by simp) |>.seq
    ((reach_moveR' (Cell.length_enc c') _ _).seq ?_)
  exact (reach_pushL _ _ _).mono (fun t h => by simpa [List.append_assoc] using h)
    (by rw [M.code.length_enc])

theorem reach_act_left {q q₁ : M.Q} {c c' d : Cell w} {x : Bool} (h : M.δ q c x = (q₁, c', .left))
    (L R : List (Cell w)) (E : List Bool) :
    Reach (M.act q c x) (physL (d :: L) ++ E) (physR R)
      (At (M.code.enc q₁ ++ (physL L ++ E)) (physR (d :: c' :: R))) (w + (w + 2 * M.code.len)) := by
  simp only [act, h, Move.prog, physL_cons, List.append_assoc]
  refine (reach_pushs _ _ _).mono (fun _ h => h) (by simp) |>.seq
    ((reach_moveL' (l := d.enc.reverse) (by simp) _ _).seq ?_)
  exact (reach_pushL _ _ _).mono (fun t h => by simpa [List.append_assoc] using h)
    (by rw [M.code.length_enc])

/-- The leaf after decoding: an optional draw, then the action. -/
theorem rreach_leaf {q : M.Q} {c : Cell w} {L R : List Bool} {ω : Stream} {P : Tape → Prop} {a : ℕ}
    (h : Reach (M.act q c (M.draws q c && ω 0)) L R P a) :
    RReach (M.leaf q c) L R ω P (if M.draws q c then 1 else 0)
      (if M.draws q c then a + 2 else a) := by
  unfold leaf
  cases hd : M.draws q c
  · simp only [hd, Bool.false_and] at h; simpa using rreach_of_reach h ω
  · simp only [hd, Bool.true_and] at h
    refine (RReach.draw_branch (k := 0) (c := a) ?_).mono (fun _ h => h) rfl (by simp; omega)
    cases hω : ω 0 <;> simpa [hω] using rreach_of_reach h _

theorem act_dec (q : M.Q) (c : Cell w) (x : Bool) :
    M.act (M.code.dec (M.code.enc q)) c x = M.act q c x := by
  simp only [act, (M.δ_dec q c x).1, (M.δ_dec q c x).2]

theorem leaf_dec (q : M.Q) (c : Cell w) : M.leaf (M.code.dec (M.code.enc q)) c = M.leaf q c := by
  simp only [leaf, act_dec, M.draws_dec]

theorem rreach_body {q : M.Q} {c : Cell w} {L R : List Bool} {ω : Stream} {P : Tape → Prop}
    {k a : ℕ} (h : RReach (M.leaf q c) L R ω P k a) :
    RReach M.body (M.code.enc q ++ L) (c.enc ++ R) ω P k (4 * M.code.len + (3 * w + a)) := by
  have h₁ : RReach ((fun cs => M.leaf (M.code.dec (M.code.enc q)) (Cell.dec w cs)) c.enc) L R ω P k a := by
    simpa only [Cell.dec_enc, leaf_dec] using h
  have h₂ := rreach_decodeR (f := fun cs => M.leaf (M.code.dec (M.code.enc q)) (Cell.dec w cs)) c.enc h₁
  rw [Cell.length_enc] at h₂
  have h₃ := rreach_decodeL (f := fun qs => decodeR w fun cs => M.leaf (M.code.dec qs) (Cell.dec w cs))
    (M.code.enc q) h₂
  rw [M.code.length_enc] at h₃
  exact h₃

theorem rreach_body_right {q q₁ : M.Q} {c c' : Cell w} {ω : Stream}
    (h : M.δ q c (M.draws q c && ω 0) = (q₁, c', .right)) (L R : List (Cell w)) (E : List Bool) :
    RReach M.body (M.code.enc q ++ (physL L ++ E)) (physR (c :: R)) ω
      (At (M.code.enc q₁ ++ (physL (c' :: L) ++ E)) (physR R))
      (if M.draws q c then 1 else 0) (if M.draws q c then M.cost + 2 else M.cost) := by
  have := M.rreach_body (rreach_leaf M (M.reach_act_right h L R E))
  exact this.mono (fun _ h => h) rfl (by unfold cost; split <;> ring)

theorem rreach_body_left {q q₁ : M.Q} {c c' d : Cell w} {ω : Stream}
    (h : M.δ q c (M.draws q c && ω 0) = (q₁, c', .left)) (L R : List (Cell w)) (E : List Bool) :
    RReach M.body (M.code.enc q ++ (physL (d :: L) ++ E)) (physR (c :: R)) ω
      (At (M.code.enc q₁ ++ (physL L ++ E)) (physR (d :: c' :: R)))
      (if M.draws q c then 1 else 0) (if M.draws q c then M.cost + 2 else M.cost) := by
  have := M.rreach_body (rreach_leaf M (M.reach_act_left (d := d) h L R E))
  exact this.mono (fun _ h => h) rfl (by unfold cost; split <;> ring)

/-- Simulation: `n` machine steps with `k` draws take `n * (cost + 1) + 2 * k + 1` bit steps. -/
theorem rreach_scan (hw : 0 < w) (E : List Bool) {q q' : M.Q} {L R L' : List (Cell w)} {ω : Stream}
    {n k : ℕ} (h : M.Halts q L R ω q' L' n k) :
    RReach (.scan M.body) (M.code.enc q ++ (physL L ++ E)) (physR R) ω
      (At (M.code.enc q' ++ (physL L' ++ E)) []) k (n * (M.cost + 1) + 2 * k + 1) := by
  have hne : ∀ (c : Cell w) R, physR (c :: R) ≠ [] := fun c R => by
    simp only [physR_cons, ne_eq, List.append_eq_nil_iff, not_and]
    intro hc; have := congrArg List.length hc; simp at this; omega
  induction h with
  | halt => exact (RReach.scan_done _ _ _).mono (fun _ h => h) rfl (by simp)
  | @right q q₁ q' L R L' c c' ω n k hδ _ ih =>
    have hb := M.rreach_body_right hδ L R E
    cases hd : M.draws q c
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hb ih ⊢
      exact (RReach.scan_more (hne _ _) hb (by rwa [shiftBits_zero_eq] : RReach _ _ _ (shiftBits 0 ω) _ _ _)).mono (fun _ h => h)
        (by simp) (by ring)
    · simp only [hd, ↓reduceIte] at hb ih ⊢
      exact (RReach.scan_more (hne _ _) hb ih).mono (fun _ h => h) (by ring) (by ring)
  | @left q q₁ q' L R L' c c' d ω n k hδ _ ih =>
    have hb := M.rreach_body_left (d := d) hδ L R E
    cases hd : M.draws q c
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hb ih ⊢
      exact (RReach.scan_more (hne _ _) hb (by rwa [shiftBits_zero_eq] : RReach _ _ _ (shiftBits 0 ω) _ _ _)).mono (fun _ h => h)
        (by simp) (by ring)
    · simp only [hd, ↓reduceIte] at hb ih ⊢
      exact (RReach.scan_more (hne _ _) hb ih).mono (fun _ h => h) (by ring) (by ring)

/-- A complete run from the rest position, as `Machine.prog`. -/
def prog (q₀ : M.Q) (post : M.Q → Bool) : Prog :=
  .seq (moveL w) (.seq (pushL (M.code.enc q₀))
    (.seq (.scan M.body) (decodeL M.code.len fun qs => setBit (post (M.code.dec qs)))))

/-- Bit steps of `prog` for `n` machine steps and `k` draws. -/
def progTime (n k : ℕ) : ℕ :=
  w + 2 * M.code.len + (n * (M.cost + 1) + 2 * k + 1) + (4 * M.code.len + 3)

theorem rreach_prog (hw : 0 < w) (E : List Bool) {q₀ q' : M.Q} {post : M.Q → Bool}
    (hpost : ∀ q, post (M.code.dec (M.code.enc q)) = post q) {ω : Stream}
    {xs L' : List (Cell w)} {z : Cell w} {n k : ℕ} (h : M.Halts q₀ xs.reverse [z] ω q' L' n k) :
    RReach (M.prog q₀ post) (physL (xs ++ [z]).reverse ++ E) [] ω
      (· = ⟨physL L' ++ E, [], post q'⟩) k (M.progTime n k) := by
  have h₁ : Reach (moveL w) (physL (xs ++ [z]).reverse ++ E) []
      (At (physL xs.reverse ++ E) (physR [z])) w := by
    have := reach_moveL' (l := z.enc.reverse) (n := w) (by simp) (physL xs.reverse ++ E) []
    simpa [List.append_assoc] using this
  have h₂ := reach_pushL (M.code.enc q₀) (physL xs.reverse ++ E) (physR [z])
  have h₃ := M.rreach_scan hw E h
  have h₄ : Reach (decodeL M.code.len fun qs => setBit (post (M.code.dec qs)))
      (M.code.enc q' ++ (physL L' ++ E)) [] (· = ⟨physL L' ++ E, [], post q'⟩)
      (4 * M.code.len + 3) := by
    have := reach_decodeL' (f := fun qs => setBit (post (M.code.dec qs))) (M.code.length_enc q')
      (reach_setBit (post (M.code.dec (M.code.enc q'))) (physL L' ++ E) [])
    simpa [hpost] using this
  have h₃₄ := h₃.seq (rreach_of_reach h₄ _)
  rw [← shiftBits_zero_eq ω] at h₃₄
  have h₂₃₄ := (rreach_of_reach (h₂.mono (fun _ h => h) (by rw [M.code.length_enc])) _).seq h₃₄
  rw [← shiftBits_zero_eq ω] at h₂₃₄
  have := (rreach_of_reach h₁ ω).seq h₂₃₄
  exact this.mono (fun _ h => h) (by simp) (by simp [progTime]; ring)

end DMachine


/-! ## Drawing a field under a mask -/

section draw
variable {w : ℕ}

/-- Over cells given last first: each cell whose bit on track `m` is set receives the next bit
of the stream on track `t`. -/
def dfill (m t : Fin w) : List (Cell w) → Stream → List (Cell w)
  | [], _ => []
  | c :: rs, ω =>
    if c m then Function.update c t (ω 0) :: dfill m t rs (shiftBits 1 ω) else c :: dfill m t rs ω

/-- Number of cells with the bit on track `m` set. -/
def mcount (m : Fin w) (cs : List (Cell w)) : ℕ := (track m cs).count true

@[simp] theorem mcount_nil (m : Fin w) : mcount m [] = 0 := rfl

theorem mcount_cons (m : Fin w) (c : Cell w) (cs : List (Cell w)) :
    mcount m (c :: cs) = (if c m then 1 else 0) + mcount m cs := by
  cases h : c m <;> simp [mcount, h]; omega

theorem mcount_reverse (m : Fin w) (cs : List (Cell w)) : mcount m cs.reverse = mcount m cs := by
  simp [mcount]

@[simp] theorem length_dfill (m t : Fin w) (rs : List (Cell w)) (ω : Stream) :
    (dfill m t rs ω).length = rs.length := by
  induction rs generalizing ω with
  | nil => rfl
  | cons c rs ih => unfold dfill; split <;> simp [ih]

theorem dfill_append (m t : Fin w) (A B : List (Cell w)) (ω : Stream) :
    dfill m t (A ++ B) ω = dfill m t A ω ++ dfill m t B (shiftBits (mcount m A) ω) := by
  induction A generalizing ω with
  | nil => simp [dfill, shiftBits_zero_eq]
  | cons c A ih =>
    simp only [List.cons_append, dfill, mcount_cons]
    cases h : c m
    · simp [ih]
    · simp [ih, shiftBits_add_eq]

theorem dfill_of_unmasked (m t : Fin w) {rs : List (Cell w)} (h : ∀ c ∈ rs, c m = false)
    (ω : Stream) : dfill m t rs ω = rs := by
  induction rs generalizing ω with
  | nil => rfl
  | cons c rs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp [dfill, h.1, ih h.2]

theorem mcount_of_unmasked (m : Fin w) {rs : List (Cell w)} (h : ∀ c ∈ rs, c m = false) :
    mcount m rs = 0 := by
  induction rs with
  | nil => rfl
  | cons c rs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp [mcount_cons, h.1, ih h.2]

theorem mcount_of_masked (m : Fin w) {rs : List (Cell w)} (h : ∀ c ∈ rs, c m = true) :
    mcount m rs = rs.length := by
  induction rs with
  | nil => rfl
  | cons c rs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp [mcount_cons, h.1, ih h.2]; omega

theorem track_dfill_of_masked (m t : Fin w) {rs : List (Cell w)} (h : ∀ c ∈ rs, c m = true)
    (ω : Stream) (j : Fin w) :
    track j (dfill m t rs ω) = if j = t then takeBits ω rs.length else track j rs := by
  induction rs generalizing ω with
  | nil => split <;> rfl
  | cons c rs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [dfill, h.1, ↓reduceIte, track_cons, ih h.2, List.length_cons]
    by_cases hj : j = t
    · subst hj
      simp only [Function.update_self, ↓reduceIte, takeBits, List.ofFn_succ, Fin.val_zero,
        Fin.val_succ, List.cons.injEq, true_and]
      simp [shiftBits, Nat.add_comm]
    · simp [hj]

theorem track_dfill_ne (m t : Fin w) (rs : List (Cell w)) (ω : Stream) {j : Fin w} (hj : j ≠ t) :
    track j (dfill m t rs ω) = track j rs := by
  induction rs generalizing ω with
  | nil => rfl
  | cons c rs ih =>
    unfold dfill
    split <;> simp [ih, Function.update_of_ne hj]

variable [NeZero w]

/-- Right to left, draw a bit for every masked cell, then return to the end of the tape. -/
def drawM (m t : Fin w) : DMachine w where
  Q := Bool
  code := Code.bool
  draws q c := !q && c m
  δ q c x :=
    if q then (true, c, .right)
    else if c 0 then (true, if c m then Function.update c t x else c, .right)
    else (false, if c m then Function.update c t x else c, .left)
  δ_dec _ _ _ := ⟨rfl, rfl⟩
  draws_dec _ _ := rfl

variable (m t : Fin w)

@[simp] theorem drawM_draws (q : Bool) (c : Cell w) : (drawM m t).draws q c = (!q && c m) := rfl

theorem drawM_δ (q : Bool) (c : Cell w) (x : Bool) : (drawM m t).δ q c x =
    if q then (true, c, .right)
    else if c 0 then (true, if c m then Function.update c t x else c, .right)
    else (false, if c m then Function.update c t x else c, .left) := rfl

theorem drawM_return (L R : List (Cell w)) (ω : Stream) :
    (drawM m t).Halts true L R ω true (R.reverse ++ L) R.length 0 := by
  induction R generalizing L with
  | nil => exact .halt
  | cons c R ih =>
    have := DMachine.Halts.right (M := drawM m t) (q := true) (c := c) (c' := c) (q₁ := true)
      (L := L) (ω := ω) (by simp [drawM_δ]; rfl) (by simpa using ih (c :: L))
    have h₂ := this.congr (n' := (c :: R).length) (by simp) (k' := 0) (by simp)
    simpa using h₂

theorem drawM_pass (L : List (Cell w)) (c : Cell w) (R : List (Cell w)) (ω : Stream)
    (hm : ∀ x ∈ (c :: L).getLast?, x 0 = true) (hu : ∀ x ∈ (c :: L).dropLast, x 0 = false) :
    (drawM m t).Halts false L (c :: R) ω true (R.reverse ++ dfill m t (c :: L) ω)
      (2 * L.length + 1 + R.length) (mcount m (c :: L)) := by
  induction L generalizing c R ω with
  | nil =>
    have hc : c 0 = true := hm c (by simp)
    cases hcm : c m
    · have := DMachine.Halts.right (M := drawM m t) (q := false) (c := c) (c' := c) (q₁ := true)
        (L := []) (ω := ω) (by simp [drawM_δ, hc, hcm]; rfl) (by simpa [hcm] using drawM_return m t [c] R ω)
      have h₂ := this.congr (n' := 2 * ([] : List (Cell w)).length + 1 + R.length) (by simp; omega)
        (k' := mcount m [c]) (by simp [hcm, mcount_cons])
      simpa [dfill, hcm] using h₂
    · have := DMachine.Halts.right (M := drawM m t) (q := false) (c := c)
        (c' := Function.update c t (ω 0)) (q₁ := true)
        (L := []) (ω := ω) (by simp [drawM_δ, hc, hcm]; rfl) (by
          simpa [hcm] using drawM_return m t [Function.update c t (ω 0)] R (shiftBits 1 ω))
      have h₂ := this.congr (n' := 2 * ([] : List (Cell w)).length + 1 + R.length) (by simp; omega)
        (k' := mcount m [c]) (by simp [hcm, mcount_cons])
      simpa [dfill, hcm] using h₂
  | cons d L ih =>
    have hc : c 0 = false := hu c (by simp)
    cases hcm : c m
    · have h₁ := ih d (c :: R) ω (by simpa using hm) (fun x hx => hu x (by simp_all))
      have := DMachine.Halts.left (M := drawM m t) (q := false) (c := c) (c' := c) (q₁ := false)
        (L := L) (d := d) (ω := ω) (by simp [drawM_δ, hc, hcm]; rfl) (by simpa [hcm] using h₁)
      have h₂ := this.congr (n' := 2 * (d :: L).length + 1 + R.length) (by simp; omega)
        (k' := mcount m (c :: d :: L)) (by simp [hcm, mcount_cons])
      simpa [dfill, hcm] using h₂
    · have h₁ := ih d (Function.update c t (ω 0) :: R) (shiftBits 1 ω) (by simpa using hm)
        (fun x hx => hu x (by simp_all))
      have := DMachine.Halts.left (M := drawM m t) (q := false) (c := c)
        (c' := Function.update c t (ω 0)) (q₁ := false)
        (L := L) (d := d) (ω := ω) (by simp [drawM_δ, hc, hcm]; rfl) (by simpa [hcm] using h₁)
      have h₂ := this.congr (n' := 2 * (d :: L).length + 1 + R.length) (by simp; omega)
        (k' := mcount m (c :: d :: L)) (by simp [hcm, mcount_cons]; omega)
      simpa [dfill, hcm] using h₂

theorem drawM_halts {cs xs : List (Cell w)} {z : Cell w} (hcs : Marked cs) (e : cs = xs ++ [z])
    (ω : Stream) :
    (drawM m t).Halts false xs.reverse [z] ω true (dfill m t cs.reverse ω) (2 * cs.length - 1)
      (mcount m cs) := by
  obtain ⟨c₀, u, rfl, hm, hu⟩ := hcs
  have hr : z :: xs.reverse = u.reverse ++ [c₀] := by
    have : (xs ++ [z]).reverse = (c₀ :: u).reverse := by rw [e]
    simpa using this
  have := drawM_pass m t xs.reverse z [] ω (by rw [hr]; simpa using hm) (by rw [hr]; simpa using hu)
  rw [hr] at this
  have hl : u.length = xs.length := by simpa using congrArg List.length e
  have hc : mcount m (u.reverse ++ [c₀]) = mcount m (c₀ :: u) := by
    rw [← List.reverse_cons, mcount_reverse]
  rw [hc] at this
  simpa [List.reverse_cons] using this.congr (by simp; omega) rfl

end draw


/-! ## Stages that draw bits

As `Stage`, from a marked tape at rest to a marked tape at rest, on any stream; the effect, the
number of bits drawn and the time may depend on the stream. -/

structure RStage (w : ℕ) [NeZero w] where
  prog : Prog
  out : List (Cell w) → Stream → List (Cell w)
  bit : List (Cell w) → Stream → Bool
  used : List (Cell w) → Stream → ℕ
  time : List (Cell w) → Stream → ℕ
  marked : ∀ cs ω, Marked cs → Marked (out cs ω)
  reach : ∀ cs E ω, Marked cs →
    RReach prog (rest cs E) [] ω (· = ⟨rest (out cs ω) E, [], bit cs ω⟩) (used cs ω) (time cs ω)

namespace RStage
variable {w : ℕ} [NeZero w]

/-- A deterministic stage draws nothing. -/
def ofStage (S : Stage w) : RStage w where
  prog := S.prog
  out cs _ := S.out cs
  bit cs _ := S.bit cs
  used _ _ := 0
  time cs _ := S.time cs
  marked cs _ h := S.marked cs h
  reach cs E ω h := rreach_of_reach (S.reach cs E h) ω

/-- Run `A`, then `B` on the unread bits. -/
def seq (A B : RStage w) : RStage w where
  prog := .seq A.prog B.prog
  out cs ω := B.out (A.out cs ω) (shiftBits (A.used cs ω) ω)
  bit cs ω := B.bit (A.out cs ω) (shiftBits (A.used cs ω) ω)
  used cs ω := A.used cs ω + B.used (A.out cs ω) (shiftBits (A.used cs ω) ω)
  time cs ω := A.time cs ω + B.time (A.out cs ω) (shiftBits (A.used cs ω) ω)
  marked cs ω h := B.marked _ _ (A.marked cs ω h)
  reach cs E ω h :=
    ((A.reach cs E ω h).mono (fun t ht => by subst ht; exact ⟨rfl, rfl⟩) rfl rfl).seq
      (B.reach _ E _ (A.marked cs ω h))

/-- Run `A`, then `Y` if it leaves `true` in the register and `N` otherwise. The branch costs
one step. -/
def cond (A Y N : RStage w) : RStage w where
  prog := .seq A.prog (.branch Y.prog N.prog)
  out cs ω := if A.bit cs ω then Y.out (A.out cs ω) (shiftBits (A.used cs ω) ω)
    else N.out (A.out cs ω) (shiftBits (A.used cs ω) ω)
  bit cs ω := if A.bit cs ω then Y.bit (A.out cs ω) (shiftBits (A.used cs ω) ω)
    else N.bit (A.out cs ω) (shiftBits (A.used cs ω) ω)
  used cs ω := A.used cs ω + if A.bit cs ω then Y.used (A.out cs ω) (shiftBits (A.used cs ω) ω)
    else N.used (A.out cs ω) (shiftBits (A.used cs ω) ω)
  time cs ω := A.time cs ω + ((if A.bit cs ω then Y.time (A.out cs ω) (shiftBits (A.used cs ω) ω)
    else N.time (A.out cs ω) (shiftBits (A.used cs ω) ω)) + 1)
  marked cs ω h := by
    split
    · exact Y.marked _ _ (A.marked cs ω h)
    · exact N.marked _ _ (A.marked cs ω h)
  reach cs E ω h := by
    intro b
    obtain ⟨t, rfl, r₁⟩ := A.reach cs E ω h b
    cases hb : A.bit cs ω
    · obtain ⟨u, hu, r₂⟩ := N.reach (A.out cs ω) E (shiftBits (A.used cs ω) ω) (A.marked cs ω h)
        (A.bit cs ω)
      refine ⟨u, by simpa [hb] using hu, ?_⟩
      have := Runs.seq r₁ (Runs.branch (p := Y.prog) (q := N.prog) (by simpa [hb] using r₂))
      simpa [hb] using this
    · obtain ⟨u, hu, r₂⟩ := Y.reach (A.out cs ω) E (shiftBits (A.used cs ω) ω) (A.marked cs ω h)
        (A.bit cs ω)
      refine ⟨u, by simpa [hb] using hu, ?_⟩
      have := Runs.seq r₁ (Runs.branch (p := Y.prog) (q := N.prog) (by simpa [hb] using r₂))
      simpa [hb] using this

/-- The run of a stage in the semantics of `Runs`. -/
theorem runs (S : RStage w) {cs : List (Cell w)} (h : Marked cs) (E : List Bool) (b : Bool)
    (ω : Stream) :
    Runs S.prog ⟨rest cs E, [], b⟩ ω ⟨rest (S.out cs ω) E, [], S.bit cs ω⟩ (S.used cs ω)
      (S.time cs ω) := by
  obtain ⟨t, rfl, r⟩ := S.reach cs E ω h b
  exact r

end RStage

section drawStage
variable {w : ℕ} [NeZero w]

/-- Right to left, every cell with the bit on track `m` set receives a fresh bit on track `t`. -/
def drawStage (m t : Fin w) (ht : t ≠ 0) : RStage w where
  prog := (drawM m t).prog false fun _ => false
  out cs ω := (dfill m t cs.reverse ω).reverse
  bit _ _ := false
  used cs _ := mcount m cs
  time cs _ := (drawM m t).progTime (2 * cs.length - 1) (mcount m cs)
  marked cs ω h := marked_of_map h (by
    rw [List.map_reverse]
    have := track_dfill_ne m t cs.reverse ω (Ne.symm ht)
    simp only [track] at this
    rw [this, List.map_reverse, List.reverse_reverse])
  reach cs E ω h := by
    obtain ⟨c₀, u, e, -⟩ := id h
    obtain ⟨xs, z, e'⟩ := exists_append_singleton (l := cs) (by simp [e])
    have := (drawM m t).rreach_prog (Nat.pos_of_neZero w) E (post := fun _ => false)
      (fun _ => rfl) (drawM_halts m t h e' ω)
    rw [← e'] at this
    exact this.mono (fun t ht => by simpa [rest] using ht) rfl rfl

theorem drawStage_track_ne (m : Fin w) {t : Fin w} (ht : t ≠ 0) (cs : List (Cell w)) (ω : Stream)
    {j : Fin w} (hj : j ≠ t) : track j ((drawStage m t ht).out cs ω) = track j cs := by
  simp only [drawStage, track_reverse, track_dfill_ne m t _ ω hj, List.reverse_reverse]

theorem drawStage_length (m : Fin w) {t : Fin w} (ht : t ≠ 0) (cs : List (Cell w)) (ω : Stream) :
    ((drawStage m t ht).out cs ω).length = cs.length := by
  simp [drawStage]

/-- On a mask of `k` set cells followed by clear cells, track `t` receives the first `k` bits of
the stream, the first bit in cell `k - 1` (most significant first), and nothing else changes. -/
theorem drawStage_mask (m : Fin w) {t : Fin w} (ht : t ≠ 0) {cs : List (Cell w)} {k : ℕ}
    (hk : k ≤ cs.length)
    (hm : track m cs = List.replicate k true ++ List.replicate (cs.length - k) false) (ω : Stream) :
    track t ((drawStage m t ht).out cs ω) = (takeBits ω k).reverse ++ (track t cs).drop k ∧
      (drawStage m t ht).used cs ω = k := by
  have hP : ∀ c ∈ cs.take k, c m = true := by
    intro c hc
    have : c m ∈ track m (cs.take k) := List.mem_map_of_mem hc
    rw [track, List.map_take, ← track, hm, List.take_left' (by simp)] at this
    exact (List.eq_of_mem_replicate this)
  have hQ : ∀ c ∈ cs.drop k, c m = false := by
    intro c hc
    have : c m ∈ track m (cs.drop k) := List.mem_map_of_mem hc
    rw [track, List.map_drop, ← track, hm, List.drop_left' (by simp)] at this
    exact (List.eq_of_mem_replicate this)
  have hlen : (cs.take k).length = k := by simp [hk]
  have e : cs.reverse = (cs.drop k).reverse ++ (cs.take k).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  refine ⟨?_, ?_⟩
  · simp only [drawStage]
    rw [e, dfill_append, dfill_of_unmasked m t (by simpa using hQ),
      mcount_of_unmasked m (by simpa using hQ), shiftBits_zero_eq, List.reverse_append,
      List.reverse_reverse, track_append, track_reverse,
      track_dfill_of_masked m t (by simpa using hP)]
    simp only [↓reduceIte, List.length_reverse, hlen, track, List.map_drop]
  · show mcount m cs = k
    rw [← List.take_append_drop k cs, mcount, track_append, List.count_append, ← mcount, ← mcount,
      mcount_of_masked m hP, mcount_of_unmasked m hQ, hlen, Nat.add_zero]

end drawStage


/-! ## Chains of tests -/

section chain
variable {w : ℕ} [NeZero w]

/-- Set the register to `v` and change nothing else. -/
def constStage (v : Bool) : Stage w where
  prog := setBit v
  out cs := cs
  bit _ := v
  time _ := 3
  marked _ h := h
  reach _ _ _ := reach_setBit v _ _

/-- Run the stages in turn while each leaves the expected bit. If all did, run `S` and end with
`true` in the register; at the first that did not, end with `false`. -/
def chain (S : Stage w) : List (Stage w × Bool) → RStage w
  | [] => RStage.ofStage (S.seq (constStage true))
  | (A, g) :: l => RStage.cond (RStage.ofStage A)
      (if g then chain S l else RStage.ofStage (constStage false))
      (if g then RStage.ofStage (constStage false) else chain S l)

/-- The tape after the tests if all pass. -/
def runChain : List (Stage w × Bool) → List (Cell w) → Option (List (Cell w))
  | [], cs => some cs
  | (A, g) :: l, cs => if A.bit cs = g then runChain l (A.out cs) else none

theorem chain_spec (S : Stage w) (l : List (Stage w × Bool)) (cs : List (Cell w)) (ω : Stream) :
    (chain S l).bit cs ω = (runChain l cs).isSome ∧ (chain S l).used cs ω = 0 ∧
      ∀ cs', runChain l cs = some cs' → (chain S l).out cs ω = S.out cs' := by
  induction l generalizing cs ω with
  | nil => simp [chain, runChain, RStage.ofStage, constStage, Stage.seq]
  | cons p l ih =>
    obtain ⟨A, g⟩ := p
    cases hA : A.bit cs <;> cases g <;>
      simp [chain, runChain, RStage.cond, RStage.ofStage, constStage, hA, ih, shiftBits_zero_eq] <;>
      exact fun cs' h => (ih _ _).2.2 cs' h

/-- Time of a chain, given a bound for each stage on tapes of the length at hand. -/
theorem chain_time_le (S : Stage w) (TS : ℕ) (l : List (Stage w × Bool)) (T : Stage w × Bool → ℕ)
    (n : ℕ)
    (hT : ∀ p ∈ l, ∀ cs : List (Cell w), cs.length = n → p.1.time cs ≤ T p ∧ (p.1.out cs).length = n)
    (hS : ∀ cs : List (Cell w), cs.length = n → S.time cs ≤ TS)
    (cs : List (Cell w)) (hn : cs.length = n) (ω : Stream) :
    (chain S l).time cs ω ≤ (l.map T).sum + 5 * l.length + TS + 3 := by
  induction l generalizing cs ω with
  | nil => simp [chain, RStage.ofStage, constStage, Stage.seq]; exact hS cs hn
  | cons p l ih =>
    obtain ⟨A, g⟩ := p
    have hA := hT (A, g) (by simp) cs hn
    have ih' := ih (fun p hp => hT p (by simp [hp])) (A.out cs) hA.2
    have hA₁ : A.time cs ≤ T (A, g) := hA.1
    have h0 := ih' (shiftBits 0 ω)
    simp only [chain, RStage.cond, RStage.ofStage, List.map_cons, List.sum_cons, List.length_cons]
    rcases Bool.eq_false_or_eq_true (A.bit cs) with hb | hb <;> cases g <;>
      simp [constStage, hb] <;> omega

/-- Tests whose effect keeps an invariant and whose bits are fixed under it: each entry is a stage,
the expected bit and the bit it leaves under the invariant. -/
theorem runChain_inv (Inv : List (Cell w) → Prop) (l : List (Stage w × Bool × Bool))
    (hl : ∀ p ∈ l, ∀ cs, Inv cs → Inv (p.1.out cs))
    (hb : ∀ p ∈ l, ∀ cs, Inv cs → p.1.bit cs = p.2.2) (cs : List (Cell w)) (h : Inv cs) :
    ((runChain (l.map fun p => (p.1, p.2.1)) cs).isSome = true ↔ ∀ p ∈ l, p.2.2 = p.2.1) ∧
      ∀ cs', runChain (l.map fun p => (p.1, p.2.1)) cs = some cs' → Inv cs' := by
  induction l generalizing cs with
  | nil => simp [runChain, h]
  | cons p l ih =>
    obtain ⟨A, g, v⟩ := p
    have hb₀ : A.bit cs = v := hb (A, g, v) (by simp) cs h
    have ih' := ih (fun p hp => hl p (by simp [hp])) (fun p hp => hb p (by simp [hp])) (A.out cs)
      (hl (A, g, v) (by simp) cs h)
    by_cases e : v = g
    · simp only [List.map_cons, runChain, hb₀, e, ↓reduceIte, List.mem_cons, forall_eq_or_imp,
        true_and]
      exact ih'
    · simp [runChain, hb₀, e]

/-- A chain keeps every property kept by its stages and by the final stage. -/
theorem chain_preserves (P : List (Cell w) → Prop) (S : Stage w) (l : List (Stage w × Bool))
    (hl : ∀ p ∈ l, ∀ cs, P cs → P (p.1.out cs)) (hS : ∀ cs, P cs → P (S.out cs))
    (cs : List (Cell w)) (h : P cs) (ω : Stream) : P ((chain S l).out cs ω) := by
  induction l generalizing cs ω with
  | nil => exact hS cs h
  | cons p l ih =>
    obtain ⟨A, g⟩ := p
    have hA : P (A.out cs) := hl (A, g) (by simp) cs h
    have ih' := ih (fun p hp => hl p (by simp [hp])) (A.out cs) hA
    simp only [chain, RStage.cond, RStage.ofStage]
    rcases Bool.eq_false_or_eq_true (A.bit cs) with hb | hb <;> cases g <;>
      simp [hb, constStage, hA, ih']

end chain


/-! ## One trial on one box

The prepared box is on tracks: widths `wⱼ` and offsets `gᵣ` of the affine recovery
`x = (g + G y) / D`. The matrix `G` and the denominator `D` are fixed data, in the program text
only. -/

/-- Fixed data of a box: the recovery matrix and denominator. -/
structure Shape (d m : ℕ) where
  linear : Matrix (Fin m) (Fin d) ℤ
  den : ℕ
  den_pos : 0 < den

/-- Input data of a box: widths and offsets. -/
structure BoxData (d m : ℕ) where
  width : Fin d → ℕ
  width_pos : ∀ j, 0 < width j
  offset : Fin m → ℤ

/-- The box with fixed shape and given data. -/
def Shape.box {d m : ℕ} (F : Shape d m) (B : BoxData d m) : AffineBox m where
  dim := d
  width := B.width
  width_pos := B.width_pos
  den := F.den
  den_pos := F.den_pos
  offset := B.offset
  linear := F.linear

/-- Headroom: every number of the trial fits in `n` bits. -/
def Fits {d m : ℕ} (F : Shape d m) (B : BoxData d m) (n : ℕ) : Prop :=
  (∀ j, (B.width j : ℤ) < 2 ^ (n - 1)) ∧
    ∀ r, |B.offset r| + ∑ j, |F.linear r j| * (2 * B.width j) < 2 ^ (n - 1)

/-- Tracks of the trial. -/
inductive Slot (d m : ℕ)
  | wid (j : Fin d)
  | off (r : Fin m)
  | dec (j : Fin d)
  | mask (j : Fin d)
  | field (j : Fin d)
  | num (r : Fin m)
  | out (r : Fin m)
  | tmp
  deriving DecidableEq

/-- An assignment of distinct unmarked tracks to the slots. -/
structure Layout (w d m : ℕ) [NeZero w] where
  idx : Slot d m → Fin w
  inj : Function.Injective idx
  ne_zero : ∀ s, idx s ≠ 0

section layout
variable {w : ℕ} [NeZero w]

/-- Stages in turn. -/
def seqList : List (Stage w) → Stage w
  | [] => constStage false
  | S :: l => S.seq (seqList l)

theorem seqList_preserves (P : List (Cell w) → Prop) (l : List (Stage w))
    (hl : ∀ S ∈ l, ∀ cs, P cs → P (S.out cs)) (cs : List (Cell w)) (h : P cs) :
    P ((seqList l).out cs) := by
  induction l generalizing cs with
  | nil => exact h
  | cons S l ih => exact ih (fun S' hS' => hl S' (by simp [hS'])) _ (hl S (by simp) cs h)

/-- Random stages in turn. -/
def rseqList : List (RStage w) → RStage w
  | [] => RStage.ofStage (constStage false)
  | S :: l => S.seq (rseqList l)

omit [NeZero w] in
theorem num_congr {i : Fin w} {cs cs' : List (Cell w)} (h : track i cs' = track i cs) :
    num i cs' = num i cs := by
  simp only [num, h]

omit [NeZero w] in
theorem eq_replicate_of_num_zero {i : Fin w} {cs : List (Cell w)} (h : num i cs = 0) :
    track i cs = List.replicate cs.length false := by
  rw [num, sval_eq_zero_iff] at h
  rw [← length_track i cs]
  exact List.eq_replicate_iff.2 ⟨rfl, h⟩

theorem inRange_zero {n : ℕ} : InRange n 0 := ⟨by simp, by positivity⟩

variable {d m : ℕ} (Λ : Layout w d m)

theorem Layout.ne {s s' : Slot d m} (h : s ≠ s') : Λ.idx s ≠ Λ.idx s' := Λ.inj.ne h

/-- Clear the field of coordinate `j` and write the mask of its bit length. -/
def prepJ (j : Fin d) : Stage w :=
  (affineStage 0 0 (Λ.idx (.field j)) (Λ.ne_zero _)).seq
    ((affineStage (Pi.single (Λ.idx (.wid j)) 1) (-1) (Λ.idx (.dec j)) (Λ.ne_zero _)).seq
      (lenStage (Λ.idx (.dec j)) (Λ.idx (.mask j)) (Λ.ne_zero _)))

/-- The unary mask of the field length of a width. -/
def maskOf (n w : ℕ) : List Bool :=
  List.replicate (Padding.fieldLen w) true ++ List.replicate (n - Padding.fieldLen w) false

theorem prepJ_spec (j : Fin d) {cs : List (Cell w)} (hcs : Marked cs) {wj : ℕ}
    (hw : num (Λ.idx (.wid j)) cs = wj) (hpos : 0 < wj) (hR : (wj : ℤ) < 2 ^ (cs.length - 1)) :
    ((prepJ Λ j).out cs).length = cs.length ∧
      (∀ i, i ≠ Λ.idx (.field j) → i ≠ Λ.idx (.dec j) → i ≠ Λ.idx (.mask j) →
        track i ((prepJ Λ j).out cs) = track i cs) ∧
      track (Λ.idx (.field j)) ((prepJ Λ j).out cs) = List.replicate cs.length false ∧
      track (Λ.idx (.mask j)) ((prepJ Λ j).out cs) = maskOf cs.length wj := by
  have hne : cs ≠ [] := by obtain ⟨_, _, rfl, -⟩ := hcs; simp
  set c₁ := (affineStage 0 0 (Λ.idx (.field j)) (Λ.ne_zero _)).out cs with hc₁
  set c₂ := (affineStage (Pi.single (Λ.idx (.wid j)) 1) (-1) (Λ.idx (.dec j)) (Λ.ne_zero _)).out c₁
    with hc₂
  have l₁ : c₁.length = cs.length := affineStage_length _ _ _ _
  have l₂ : c₂.length = cs.length := (affineStage_length _ _ _ _).trans l₁
  have ne₁ : c₁ ≠ [] := ne_nil_of_length_eq l₁ hne
  have hfd : Λ.idx (.field j) ≠ Λ.idx (.dec j) := Λ.ne (by simp)
  have hfm : Λ.idx (.field j) ≠ Λ.idx (.mask j) := Λ.ne (by simp)
  have hwf : Λ.idx (.wid j) ≠ Λ.idx (.field j) := Λ.ne (by simp)
  have hwd : Λ.idx (.wid j) ≠ Λ.idx (.dec j) := Λ.ne (by simp)
  have hdm : Λ.idx (.dec j) ≠ Λ.idx (.mask j) := Λ.ne (by simp)
  have f₁ : num (Λ.idx (.field j)) c₁ = 0 := by
    have := affineStage_num 0 0 (Λ.ne_zero (.field j)) cs hne (by simp)
    simpa using this
  have w₁ : num (Λ.idx (.wid j)) c₁ = wj := by
    rw [num_congr (affineStage_track _ _ _ _ hwf), hw]
  have d₂ : num (Λ.idx (.dec j)) c₂ = wj - 1 := by
    have := affineStage_num (Pi.single (Λ.idx (.wid j)) 1) (-1) (Λ.ne_zero (.dec j)) c₁ ne₁
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, w₁] at this
    rw [l₁] at this
    rw [this (by constructor <;> omega)]; ring
  have hout : (prepJ Λ j).out cs = (lenStage (Λ.idx (.dec j)) (Λ.idx (.mask j)) (Λ.ne_zero _)).out c₂ :=
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hout, lenStage_length, l₂]
  · intro i h₁ h₂ h₃
    rw [hout, lenStage_track, ite_eq_right_iff.2 (fun h => absurd h h₃), affineStage_track _ _ _ _ h₂, affineStage_track _ _ _ _ h₁]
  · rw [hout, lenStage_track, ite_eq_right_iff.2 (fun h => absurd h hfm), affineStage_track _ _ _ _ hfd,
      eq_replicate_of_num_zero f₁, l₁]
  · have e : ((wj : ℤ) - 1).toNat = wj - 1 := by omega
    rw [hout, lenStage_mask _ _ (by rw [d₂]; omega), d₂, l₂, maskOf, Padding.fieldLen, e]

/-- Prepare every coordinate of the list. -/
def prepL (L : List (Fin d)) : Stage w := seqList (L.map (prepJ Λ))

/-- The slots written by the preparation of coordinate `j`. -/
def PrepWrites (j : Fin d) (i : Fin w) : Prop :=
  i = Λ.idx (.field j) ∨ i = Λ.idx (.dec j) ∨ i = Λ.idx (.mask j)

theorem prepL_spec (W : Fin d → ℕ) (L : List (Fin d)) (hL : L.Nodup) {cs : List (Cell w)}
    (hcs : Marked cs) (hw : ∀ j ∈ L, num (Λ.idx (.wid j)) cs = W j) (hpos : ∀ j, 0 < W j)
    (hR : ∀ j, (W j : ℤ) < 2 ^ (cs.length - 1)) :
    ((prepL Λ L).out cs).length = cs.length ∧
      (∀ i, (∀ j ∈ L, ¬ PrepWrites Λ j i) → track i ((prepL Λ L).out cs) = track i cs) ∧
      ∀ j ∈ L, track (Λ.idx (.field j)) ((prepL Λ L).out cs) = List.replicate cs.length false ∧
        track (Λ.idx (.mask j)) ((prepL Λ L).out cs) = maskOf cs.length (W j) := by
  induction L generalizing cs with
  | nil => simp [prepL, seqList, constStage]
  | cons j L ih =>
    obtain ⟨hjL, hL'⟩ := List.nodup_cons.1 hL
    obtain ⟨l₁, t₁, f₁, m₁⟩ := prepJ_spec Λ j hcs (hw j (by simp)) (hpos j) (hR j)
    set cs₁ := (prepJ Λ j).out cs
    have hm₁ : Marked cs₁ := (prepJ Λ j).marked cs hcs
    have hw₁ : ∀ j' ∈ L, num (Λ.idx (.wid j')) cs₁ = W j' := by
      intro j' hj'
      rw [num_congr (t₁ _ (Λ.ne (by simp)) (Λ.ne (by simp)) (Λ.ne (by simp))),
        hw j' (by simp [hj'])]
    obtain ⟨l₂, t₂, v₂⟩ := ih hL' hm₁ hw₁ (by rw [l₁]; exact hR)
    have hout : (prepL Λ (j :: L)).out cs = (prepL Λ L).out cs₁ := rfl
    have nw : ∀ i, PrepWrites Λ j i → ∀ j' ∈ L, ¬ PrepWrites Λ j' i := by
      intro i hi j' hj' hi'
      have hne : j ≠ j' := fun h => hjL (h ▸ hj')
      rcases hi with rfl | rfl | rfl <;> rcases hi' with h | h | h <;>
        exact absurd (Λ.inj h) (by simp [hne])
    refine ⟨by rw [hout, l₂, l₁], fun i hi => ?_, fun j' hj' => ?_⟩
    · rw [hout, t₂ i (fun j' hj' => hi j' (by simp [hj']))]
      exact t₁ i (fun h => hi j (by simp) (Or.inl h)) (fun h => hi j (by simp) (Or.inr (Or.inl h)))
        (fun h => hi j (by simp) (Or.inr (Or.inr h)))
    · rcases List.mem_cons.1 hj' with rfl | hj'
      · rw [hout, t₂ _ (nw _ (Or.inl rfl)), t₂ _ (nw _ (Or.inr (Or.inr rfl))), f₁, m₁]
        exact ⟨rfl, rfl⟩
      · rw [hout, l₁] at *
        exact v₂ j' hj'

/-- The pieces of the stream read for the fields of the coordinates of `L`, in order. -/
def chunks (k : Fin d → ℕ) : List (Fin d) → Stream → List (List Bool)
  | [], _ => []
  | j :: L, ω => takeBits ω (k j) :: chunks k L (shiftBits (k j) ω)

theorem takeBits_add (ω : Stream) (a b : ℕ) :
    takeBits ω (a + b) = takeBits ω a ++ takeBits (shiftBits a ω) b := by
  apply List.ext_getElem (by simp [takeBits])
  intro i h₁ h₂
  simp only [takeBits, List.getElem_ofFn, List.getElem_append, List.length_ofFn, shiftBits]
  split
  · rfl
  · congr 1; omega

theorem split_takeBits (k : Fin d → ℕ) (L : List (Fin d)) (ω : Stream) :
    Padding.split (L.map k) (takeBits ω (L.map k).sum) = chunks k L ω := by
  induction L generalizing ω with
  | nil => rfl
  | cons j L ih =>
    simp only [List.map_cons, List.sum_cons, Padding.split, chunks, takeBits_add, ← ih]
    simp [takeBits]

/-- Draw the field of every coordinate of the list, in order. -/
def drawL (L : List (Fin d)) : RStage w :=
  rseqList (L.map fun j => drawStage (Λ.idx (.mask j)) (Λ.idx (.field j)) (Λ.ne_zero _))

theorem drawL_spec (W : Fin d → ℕ) (L : List (Fin d)) (hL : L.Nodup) {cs : List (Cell w)}
    (ω : Stream) (hcs : Marked cs) (hk : ∀ j, Padding.fieldLen (W j) < cs.length)
    (hm : ∀ j ∈ L, track (Λ.idx (.mask j)) cs = maskOf cs.length (W j))
    (hf : ∀ j ∈ L, track (Λ.idx (.field j)) cs = List.replicate cs.length false) :
    ((drawL Λ L).out cs ω).length = cs.length ∧
      (drawL Λ L).used cs ω = (L.map fun j => Padding.fieldLen (W j)).sum ∧
      (∀ i, (∀ j ∈ L, i ≠ Λ.idx (.field j)) → track i ((drawL Λ L).out cs ω) = track i cs) ∧
      ∀ (i : ℕ) (hi : i < L.length), track (Λ.idx (.field L[i])) ((drawL Λ L).out cs ω) =
        ((chunks (fun j => Padding.fieldLen (W j)) L ω).getD i []).reverse ++
          List.replicate (cs.length - Padding.fieldLen (W L[i])) false := by
  induction L generalizing cs ω with
  | nil => simp [drawL, rseqList, RStage.ofStage, constStage]
  | cons j L ih =>
    obtain ⟨hjL, hL'⟩ := List.nodup_cons.1 hL
    set S := drawStage (Λ.idx (.mask j)) (Λ.idx (.field j)) (Λ.ne_zero (.field j)) (w := w)
    have hkj := hk j
    obtain ⟨f₁, u₁⟩ := drawStage_mask (Λ.idx (.mask j)) (Λ.ne_zero (.field j)) (cs := cs)
      (k := Padding.fieldLen (W j)) hkj.le (hm j (by simp)) ω
    set cs₁ := S.out cs ω
    have l₁ : cs₁.length = cs.length := drawStage_length _ _ _ _
    have t₁ : ∀ i, i ≠ Λ.idx (.field j) → track i cs₁ = track i cs :=
      fun i hi => drawStage_track_ne _ _ _ _ hi
    have hm₁ : Marked cs₁ := S.marked cs ω hcs
    have ih' := ih hL' (shiftBits (S.used cs ω) ω) hm₁ (by rw [l₁]; exact hk)
      (fun j' hj' => by
        rw [t₁ _ (Λ.ne (by simp)), l₁]; exact hm j' (by simp [hj']))
      (fun j' hj' => by
        rw [t₁ _ (Λ.ne (by simp [show j' ≠ j from fun h => hjL (h ▸ hj')])), l₁]
        exact hf j' (by simp [hj']))
    obtain ⟨l₂, u₂, t₂, v₂⟩ := ih'
    have hout : (drawL Λ (j :: L)).out cs ω = (drawL Λ L).out cs₁ (shiftBits (S.used cs ω) ω) := rfl
    have hused : (drawL Λ (j :: L)).used cs ω =
        S.used cs ω + (drawL Λ L).used cs₁ (shiftBits (S.used cs ω) ω) := rfl
    rw [u₁] at hout hused v₂ u₂ t₂ l₂
    refine ⟨by rw [hout, l₂, l₁], by rw [hused, u₂]; simp, fun i hi => ?_, fun i hi => ?_⟩
    · rw [hout, t₂ i (fun j' hj' => hi j' (by simp [hj'])), t₁ i (hi j (by simp))]
    · cases i with
      | zero =>
        have hnot : ∀ j' ∈ L, Λ.idx (.field j) ≠ Λ.idx (.field j') :=
          fun j' hj' => Λ.ne (by simp; rintro rfl; exact hjL hj')
        simp only [List.getElem_cons_zero, chunks, List.getD_cons_zero]
        rw [hout, t₂ _ hnot, f₁, hf j (by simp), List.drop_replicate]
      | succ i =>
        simp only [List.getElem_cons_succ, chunks, List.getD_cons_succ]
        rw [hout, v₂ i (by simpa using hi), l₁]

/-! ### Values of the fields -/

omit [NeZero w] in
theorem uval_reverse (l : List Bool) : uval l.reverse = Padding.ofBits l := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.reverse_cons, uval_append_singleton, ih, Padding.ofBits,
      List.length_reverse]; ring

omit [NeZero w] in
theorem uval_append_replicate_false (l : List Bool) (r : ℕ) :
    uval (l ++ List.replicate r false) = uval l := by
  induction l with
  | nil => induction r with
    | zero => rfl
    | succ r ih => simpa [List.replicate_succ] using ih
  | cons b l ih => simp [ih]

omit [NeZero w] in
/-- A field read most significant bit first, below at least one clear cell, is its value. -/
theorem sval_field (l : List Bool) {r : ℕ} (hr : 0 < r) :
    sval (l.reverse ++ List.replicate r false) = Padding.ofBits l := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hr
  rw [sval, uval_append_replicate_false, uval_reverse]
  simp [List.replicate_succ', List.getLast?_append]

/-! ### Tests and recovery -/

/-- Coefficients of the numerator `gᵣ + ∑ⱼ Gᵣⱼ yⱼ` on the tracks. -/
def coefR (F : Shape d m) (r : Fin m) : Fin w → ℤ :=
  fun i => (Pi.single (Λ.idx (.off r)) (1 : ℤ) : Fin w → ℤ) i +
    ∑ j, (Pi.single (Λ.idx (.field j)) (F.linear r j) : Fin w → ℤ) i

theorem affVal_coefR (F : Shape d m) (r : Fin m) (cs : List (Cell w)) :
    affVal (coefR Λ F r) 0 cs =
      num (Λ.idx (.off r)) cs + ∑ j, F.linear r j * num (Λ.idx (.field j)) cs := by
  simp only [affVal, coefR, zero_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun x y => (Pi.single (Λ.idx (.field y)) (F.linear r y) : Fin w → ℤ) x *
    num x cs)]
  simp [Pi.single_apply]

/-- `yⱼ < wⱼ`, through the scratch track. -/
def ltJ (j : Fin d) : Stage w :=
  ltStage (Λ.idx (.wid j)) (Λ.idx (.field j)) (Λ.idx .tmp) (Λ.ne_zero _)

/-- The numerator of output `r` and its quotient by `D`; the register tells divisibility. -/
def numR (F : Shape d m) (r : Fin m) : Stage w :=
  (affineStage (coefR Λ F r) 0 (Λ.idx (.num r)) (Λ.ne_zero _)).seq
    (divideStage F.den (Λ.idx (.num r)) (Λ.idx (.out r)) (Λ.ne_zero _))

/-- The sign of the numerator of output `r`, recomputed on its scratch track. -/
def signR (F : Shape d m) (r : Fin m) : Stage w :=
  negStage (coefR Λ F r) 0 (Λ.idx (.num r)) (Λ.ne_zero _)

/-- All tests, in the order of the decoder: sides first, then integrality and sign. -/
def checks (F : Shape d m) : List (Stage w × Bool) :=
  (List.finRange d).map (fun j => (ltJ Λ j, true)) ++
    (List.finRange m).flatMap fun r => [(numR Λ F r, true), (signR Λ F r, false)]

/-- Write every output on success. -/
def outputs (F : Shape d m) : Stage w := seqList ((List.finRange m).map (numR Λ F))

/-- One trial: prepare, draw, test, write. -/
def trial (F : Shape d m) : RStage w :=
  (RStage.ofStage (prepL Λ (List.finRange d))).seq
    ((drawL Λ (List.finRange d)).seq (chain (outputs Λ F) (checks Λ F)))

/-! ### Effect of the tests -/

theorem negStage_track (coef : Fin w → ℤ) (e : ℤ) {u : Fin w} (hu : u ≠ 0) (cs : List (Cell w)) :
    ((negStage coef e u hu).out cs).length = cs.length ∧
      ∀ i, i ≠ u → track i ((negStage coef e u hu).out cs) = track i cs := by
  have h : (negStage coef e u hu).out cs = (affineStage coef e u hu).out cs := by
    show (signStage u).out _ = _; rw [signStage_out]
  rw [h]
  exact ⟨affineStage_length _ _ _ _, fun i hi => affineStage_track _ _ _ _ hi⟩

theorem ltJ_spec (j : Fin d) {cs : List (Cell w)} (hcs : cs ≠ [])
    (hR : InRange cs.length (num (Λ.idx (.field j)) cs - num (Λ.idx (.wid j)) cs)) :
    (ltJ Λ j).bit cs = decide (num (Λ.idx (.field j)) cs < num (Λ.idx (.wid j)) cs) ∧
      ((ltJ Λ j).out cs).length = cs.length ∧
      ∀ i, i ≠ Λ.idx .tmp → track i ((ltJ Λ j).out cs) = track i cs :=
  ⟨ltStage_bit (Λ.ne (by simp)) _ hcs hR, negStage_track _ _ _ _⟩

theorem signR_spec (F : Shape d m) (r : Fin m) {cs : List (Cell w)} (hcs : cs ≠ [])
    (hR : InRange cs.length (affVal (coefR Λ F r) 0 cs)) :
    (signR Λ F r).bit cs = decide (affVal (coefR Λ F r) 0 cs < 0) ∧
      ((signR Λ F r).out cs).length = cs.length ∧
      ∀ i, i ≠ Λ.idx (.num r) → track i ((signR Λ F r).out cs) = track i cs :=
  ⟨negStage_bit _ _ _ hcs hR, negStage_track _ _ _ _⟩

theorem numR_spec (F : Shape d m) (r : Fin m) {cs : List (Cell w)} (hcs : cs ≠ [])
    (hR : InRange cs.length (affVal (coefR Λ F r) 0 cs)) :
    (numR Λ F r).bit cs = decide (affVal (coefR Λ F r) 0 cs % F.den = 0) ∧
      num (Λ.idx (.out r)) ((numR Λ F r).out cs) = affVal (coefR Λ F r) 0 cs / F.den ∧
      ((numR Λ F r).out cs).length = cs.length ∧
      ∀ i, i ≠ Λ.idx (.num r) → i ≠ Λ.idx (.out r) → track i ((numR Λ F r).out cs) = track i cs := by
  set c₁ := (affineStage (coefR Λ F r) 0 (Λ.idx (.num r)) (Λ.ne_zero _)).out cs
  have l₁ : c₁.length = cs.length := affineStage_length _ _ _ _
  have ne₁ : c₁ ≠ [] := ne_nil_of_length_eq l₁ hcs
  have v₁ : num (Λ.idx (.num r)) c₁ = affVal (coefR Λ F r) 0 cs :=
    affineStage_affVal _ _ _ hcs hR
  obtain ⟨h₁, h₂⟩ := divideStage_num F.den_pos (Λ.idx (.num r)) (Λ.ne_zero (.out r)) ne₁
  refine ⟨?_, ?_, ?_, fun i hi hi' => ?_⟩
  · show (divideStage F.den (Λ.idx (.num r)) (Λ.idx (.out r)) (Λ.ne_zero _)).bit c₁ = _; rw [h₂, v₁]
  · show num _ ((divideStage F.den (Λ.idx (.num r)) (Λ.idx (.out r)) (Λ.ne_zero _)).out c₁) = _; rw [h₁, v₁]
  · show ((divideStage F.den (Λ.idx (.num r)) (Λ.idx (.out r)) (Λ.ne_zero _)).out c₁).length = _; rw [divideStage_length, l₁]
  · show track i ((divideStage F.den (Λ.idx (.num r)) (Λ.idx (.out r)) (Λ.ne_zero _)).out c₁) = _
    rw [divideStage_track F.den_pos _ _ ne₁ hi', affineStage_track _ _ _ _ hi]

/-- The outputs phase writes `numerᵣ / D` on track `out r` for every `r` of the list. -/
theorem outputs_spec (F : Shape d m) (L : List (Fin m)) (hL : L.Nodup) (V : Fin m → ℤ)
    {cs : List (Cell w)} (hcs : Marked cs)
    (hV : ∀ r ∈ L, ∀ cs' : List (Cell w), cs'.length = cs.length →
      (∀ j, track (Λ.idx (.field j)) cs' = track (Λ.idx (.field j)) cs) →
      (∀ r', track (Λ.idx (.off r')) cs' = track (Λ.idx (.off r')) cs) →
      affVal (coefR Λ F r) 0 cs' = V r)
    (hR : ∀ r ∈ L, InRange cs.length (V r)) :
    ((seqList (L.map (numR Λ F))).out cs).length = cs.length ∧
      (∀ j, track (Λ.idx (.field j)) ((seqList (L.map (numR Λ F))).out cs) =
        track (Λ.idx (.field j)) cs) ∧
      (∀ r', track (Λ.idx (.off r')) ((seqList (L.map (numR Λ F))).out cs) =
        track (Λ.idx (.off r')) cs) ∧
      ∀ r ∈ L, num (Λ.idx (.out r)) ((seqList (L.map (numR Λ F))).out cs) = V r / F.den := by
  induction L generalizing cs with
  | nil => simp [seqList, constStage]
  | cons r L ih =>
    obtain ⟨hrL, hL'⟩ := List.nodup_cons.1 hL
    have hne : cs ≠ [] := by obtain ⟨_, _, rfl, -⟩ := hcs; simp
    have hv := hV r (by simp) cs rfl (fun _ => rfl) (fun _ => rfl)
    obtain ⟨-, o₁, l₁, t₁⟩ := numR_spec Λ F r hne (hv ▸ hR r (by simp))
    set cs₁ := (numR Λ F r).out cs
    have f₁ : ∀ j, track (Λ.idx (.field j)) cs₁ = track (Λ.idx (.field j)) cs :=
      fun j => t₁ _ (Λ.ne (by simp)) (Λ.ne (by simp))
    have g₁ : ∀ r', track (Λ.idx (.off r')) cs₁ = track (Λ.idx (.off r')) cs :=
      fun r' => t₁ _ (Λ.ne (by simp)) (Λ.ne (by simp))
    obtain ⟨l₂, f₂, g₂, v₂⟩ := ih hL' ((numR Λ F r).marked cs hcs)
      (fun r' hr' cs' hl hf hg => hV r' (by simp [hr']) cs' (hl.trans l₁)
        (fun j => (hf j).trans (f₁ j)) (fun r'' => (hg r'').trans (g₁ r'')))
      (fun r' hr' => l₁ ▸ hR r' (by simp [hr']))
    have hout : (seqList ((r :: L).map (numR Λ F))).out cs = (seqList (L.map (numR Λ F))).out cs₁ :=
      rfl
    refine ⟨by rw [hout, l₂, l₁], fun j => by rw [hout, f₂, f₁], fun r' => by rw [hout, g₂, g₁],
      fun r' hr' => ?_⟩
    rcases List.mem_cons.1 hr' with rfl | hr'
    · have hnot : ∀ r'' ∈ L, r'' ≠ r' := fun r'' h e => hrL (e ▸ h)
      rw [hout]
      -- the later stages do not touch `out r'`
      have keep : ∀ (L' : List (Fin m)) (c : List (Cell w)), (∀ r'' ∈ L', r'' ≠ r') →
          track (Λ.idx (.out r')) ((seqList (L'.map (numR Λ F))).out c) =
            track (Λ.idx (.out r')) c := by
        intro L' c h
        induction L' generalizing c with
        | nil => rfl
        | cons a L' ih' =>
          have ha : a ≠ r' := h a (by simp)
          show track _ ((seqList (L'.map (numR Λ F))).out ((numR Λ F a).out c)) = _
          rw [ih' _ (fun r'' hr'' => h r'' (by simp [hr'']))]
          show track _ ((divideStage F.den (Λ.idx (.num a)) (Λ.idx (.out a)) (Λ.ne_zero _)).out _) = _
          by_cases hc : (affineStage (coefR Λ F a) 0 (Λ.idx (.num a)) (Λ.ne_zero _)).out c = []
          · have hc' : c = [] := by
              have := affineStage_length (coefR Λ F a) 0 (Λ.ne_zero (.num a)) c
              rw [hc] at this; exact List.eq_nil_of_length_eq_zero this.symm
            rw [hc]; subst hc'; rfl
          · rw [divideStage_track F.den_pos _ _ hc (Λ.ne (by simp [Ne.symm ha])),
              affineStage_track _ _ _ _ (Λ.ne (by simp))]
      rw [num_congr (keep L cs₁ hnot), o₁, hv]
    · exact v₂ r' hr'

end layout


/-! ## The decoder on one box -/

section decode
variable {d m : ℕ} (F : Shape d m) (B : BoxData d m)

/-- Field lengths of the box. -/
def lens : Fin d → ℕ := fun j => Padding.fieldLen (B.width j)

/-- The tuple read from the stream: field `j` is the `j`-th piece, most significant bit first. -/
def tupleOf (ω : Stream) : Fin d → ℕ :=
  fun j => Padding.ofBits ((chunks (lens B) (List.finRange d) ω).getD j [])

/-- The numerators `gᵣ + ∑ⱼ Gᵣⱼ yⱼ` of a tuple. -/
def numerOf (y : Fin d → ℕ) : Fin m → ℤ := fun r => B.offset r + ∑ j, F.linear r j * (y j : ℤ)

theorem wordLen_single : Padding.wordLen [(F.box B).toBox] = ∑ j, lens B j := by
  simp [Padding.wordLen, Padding.headerLen, Padding.payloadLen, Padding.boxLen, lens, Shape.box,
    AffineBox.toBox]

theorem sum_lens : ((List.finRange d).map (lens B)).sum = ∑ j, lens B j := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

theorem numer_box (y : Fin d → ℕ) (r : Fin m) : (F.box B).numer y r = numerOf F B y r := by
  simp [AffineBox.numer, numerOf, Shape.box, Matrix.mulVec, dotProduct]
  rfl

theorem test_box (y : Fin d → ℕ) :
    (F.box B).test y = true ↔ ∀ r, numerOf F B y r % F.den = 0 ∧ 0 ≤ numerOf F B y r := by
  simp only [AffineBox.test, decide_eq_true_eq, numer_box, Int.dvd_iff_emod_eq_zero]
  rfl

theorem out_box (y : Fin d → ℕ) (r : Fin m) (h : 0 ≤ numerOf F B y r) :
    (((F.box B).out y r : ℕ) : ℤ) = numerOf F B y r / F.den := by
  have hD : (0 : ℤ) < F.den := by exact_mod_cast F.den_pos
  have hd : (F.box B).den = F.den := rfl
  simp only [AffineBox.out, numer_box, hd]
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg h hD.le)]

/-- With a single box there is no header and no padding: the decoder reads the fields of the box,
tests the sides and the box, and returns the output. -/
theorem decode_single (ω : Stream) :
    Padding.decode [(F.box B).toBox] (takeBits ω (Padding.wordLen [(F.box B).toBox])) =
      if (∀ j, tupleOf B ω j < B.width j) ∧ (F.box B).test (tupleOf B ω) = true
      then some ((F.box B).out (tupleOf B ω)) else none := by
  have hsplit : Padding.split (Padding.fieldLens (F.box B).toBox)
      (takeBits ω (Padding.wordLen [(F.box B).toBox])) = chunks (lens B) (List.finRange d) ω := by
    rw [wordLen_single, ← sum_lens, ← split_takeBits]
    congr 1
    simp [Padding.fieldLens, List.ofFn_eq_map, lens, Shape.box, AffineBox.toBox]
  have htuple : Padding.decodeTuple (F.box B).toBox (takeBits ω (Padding.wordLen [(F.box B).toBox])) =
      tupleOf B ω := by
    funext j
    simp only [Padding.decodeTuple, hsplit, tupleOf]
  have hb : Padding.boxLen (F.box B).toBox = Padding.payloadLen [(F.box B).toBox] := by
    simp [Padding.payloadLen]
  simp only [Padding.decode, Padding.headerLen, List.length_singleton, Padding.fieldLen_one,
    List.take_zero, Padding.ofBits, List.getElem?_cons_zero, List.drop_zero, Padding.decodeBox,
    ← hb, Nat.sub_self, List.replicate_zero, true_and]
  rw [htuple]
  rfl

end decode


/-! ## Linear time -/

section time
variable {w : ℕ} [NeZero w]

/-- A stage keeps the length and takes at most `K` steps per cell. -/
def LinTime (S : Stage w) (K : ℕ) : Prop :=
  ∀ cs, Marked cs → S.time cs ≤ K * cs.length ∧ (S.out cs).length = cs.length

/-- The same for a stage that draws bits, on every stream. -/
def RLinTime (S : RStage w) (K : ℕ) : Prop :=
  ∀ cs ω, Marked cs → S.time cs ω ≤ K * cs.length ∧ (S.out cs ω).length = cs.length

theorem one_le_of_marked {cs : List (Cell w)} (h : Marked cs) : 1 ≤ cs.length := by
  obtain ⟨_, _, rfl, -⟩ := h; simp

theorem LinTime.mono {S : Stage w} {K K' : ℕ} (h : LinTime S K) (hK : K ≤ K') : LinTime S K' :=
  fun cs hc => ⟨(h cs hc).1.trans (Nat.mul_le_mul_right _ hK), (h cs hc).2⟩

theorem RLinTime.mono {S : RStage w} {K K' : ℕ} (h : RLinTime S K) (hK : K ≤ K') : RLinTime S K' :=
  fun cs ω hc => ⟨(h cs ω hc).1.trans (Nat.mul_le_mul_right _ hK), (h cs ω hc).2⟩

theorem LinTime.seq {A B : Stage w} {K₁ K₂ : ℕ} (hA : LinTime A K₁) (hB : LinTime B K₂) :
    LinTime (A.seq B) (K₁ + K₂) := by
  intro cs h
  obtain ⟨t₁, l₁⟩ := hA cs h
  obtain ⟨t₂, l₂⟩ := hB _ (A.marked cs h)
  rw [l₁] at t₂ l₂
  exact ⟨by show A.time cs + B.time _ ≤ _; nlinarith, l₂⟩

theorem RLinTime.ofStage {S : Stage w} {K : ℕ} (hS : LinTime S K) : RLinTime (RStage.ofStage S) K :=
  fun cs _ h => hS cs h

theorem RLinTime.seq {A B : RStage w} {K₁ K₂ : ℕ} (hA : RLinTime A K₁) (hB : RLinTime B K₂) :
    RLinTime (A.seq B) (K₁ + K₂) := by
  intro cs ω h
  obtain ⟨t₁, l₁⟩ := hA cs ω h
  obtain ⟨t₂, l₂⟩ := hB _ (shiftBits (A.used cs ω) ω) (A.marked cs ω h)
  rw [l₁] at t₂ l₂
  exact ⟨by show A.time cs ω + B.time _ _ ≤ _; nlinarith, l₂⟩

theorem RLinTime.cond {A Y N : RStage w} {Ka Ky Kn : ℕ} (hA : RLinTime A Ka) (hY : RLinTime Y Ky)
    (hN : RLinTime N Kn) : RLinTime (RStage.cond A Y N) (Ka + Ky + Kn + 1) := by
  intro cs ω h
  have hn := one_le_of_marked h
  obtain ⟨t₁, l₁⟩ := hA cs ω h
  obtain ⟨t₂, l₂⟩ := hY _ (shiftBits (A.used cs ω) ω) (A.marked cs ω h)
  obtain ⟨t₃, l₃⟩ := hN _ (shiftBits (A.used cs ω) ω) (A.marked cs ω h)
  rw [l₁] at t₂ l₂ t₃ l₃
  simp only [RStage.cond]
  split
  · exact ⟨by nlinarith, l₂⟩
  · exact ⟨by nlinarith, l₃⟩

theorem linTime_const (v : Bool) : LinTime (constStage v : Stage w) 3 :=
  fun cs h => ⟨by have := one_le_of_marked h; show 3 ≤ _; omega, rfl⟩

theorem linTime_affine (coef : Fin w → ℤ) (e : ℤ) {t : Fin w} (ht : t ≠ 0) :
    LinTime (affineStage coef e t ht) (36 * affBound coef e + 11 * w + 24) := fun cs h =>
  ⟨affineStage_time_le coef e ht (by obtain ⟨_, _, rfl, -⟩ := h; simp), affineStage_length _ _ _ _⟩

theorem linTime_divide (a : ℕ) (src : Fin w) {t : Fin w} (ht : t ≠ 0) :
    LinTime (divideStage a src t ht) (36 * a + 11 * w + 42) := fun cs h =>
  ⟨divideStage_time_le a src ht (by obtain ⟨_, _, rfl, -⟩ := h; simp), divideStage_length _ _ _ _⟩

theorem linTime_neg (coef : Fin w → ℤ) (e : ℤ) {u : Fin w} (hu : u ≠ 0) :
    LinTime (negStage coef e u hu) (36 * affBound coef e + 22 * w + 66) := fun cs h =>
  ⟨negStage_time_le coef e hu (by obtain ⟨_, _, rfl, -⟩ := h; simp), (negStage_track _ _ _ _).1⟩

theorem linTime_len (u : Fin w) {t : Fin w} (ht : t ≠ 0) :
    LinTime (lenStage u t ht) (11 * w + 42) := fun cs h => by
  refine ⟨?_, lenStage_length _ _ _⟩
  rw [lenStage_time]
  exact (LinearFiber.Arithmetic.Transducer.stageTime_le (one_le_of_marked h)).trans
    (le_of_eq (by ring))

omit [NeZero w] in
theorem mcount_le (m : Fin w) (cs : List (Cell w)) : mcount m cs ≤ cs.length := by
  have := List.count_le_length (a := true) (l := track m cs)
  simpa [mcount] using this

theorem rlinTime_draw (m : Fin w) {t : Fin w} (ht : t ≠ 0) :
    RLinTime (drawStage m t ht) (11 * w + 26) := fun cs ω h => by
  refine ⟨?_, drawStage_length _ _ _ _⟩
  have hn := one_le_of_marked h
  have hk := mcount_le m cs
  show (drawM m t).progTime (2 * cs.length - 1) (mcount m cs) ≤ _
  simp only [DMachine.progTime, DMachine.cost, drawM, Code.bool]
  obtain ⟨n, hn'⟩ := Nat.exists_eq_add_of_le hn
  rw [hn'] at hk ⊢
  rw [show 2 * (1 + n) - 1 = 2 * n + 1 by omega]
  nlinarith

theorem linTime_seqList (l : List (Stage w)) (K : Stage w → ℕ) (h : ∀ S ∈ l, LinTime S (K S)) :
    LinTime (seqList l) ((l.map K).sum + 3) := by
  induction l with
  | nil => simpa [seqList] using linTime_const false
  | cons S l ih =>
    have := (h S (by simp)).seq (ih fun S' hS' => h S' (by simp [hS']))
    simpa [seqList, Nat.add_assoc] using this

theorem rlinTime_rseqList (l : List (RStage w)) (K : RStage w → ℕ) (h : ∀ S ∈ l, RLinTime S (K S)) :
    RLinTime (rseqList l) ((l.map K).sum + 3) := by
  induction l with
  | nil => simpa [rseqList] using RLinTime.ofStage (linTime_const false)
  | cons S l ih =>
    have := (h S (by simp)).seq (ih fun S' hS' => h S' (by simp [hS']))
    simpa [rseqList, Nat.add_assoc] using this

theorem rlinTime_chain (S : Stage w) (KS : ℕ) (hS : LinTime S KS) (l : List (Stage w × Bool))
    (K : Stage w × Bool → ℕ) (h : ∀ p ∈ l, LinTime p.1 (K p)) :
    RLinTime (chain S l) ((l.map K).sum + 7 * l.length + KS + 3) := by
  induction l with
  | nil => simpa [chain] using RLinTime.ofStage (hS.seq (linTime_const true))
  | cons p l ih =>
    obtain ⟨A, g⟩ := p
    have ih' := ih fun p hp => h p (by simp [hp])
    have hA := RLinTime.ofStage (h (A, g) (by simp))
    have hc := RLinTime.ofStage (linTime_const false (w := w))
    have : RLinTime (chain S ((A, g) :: l))
        (K (A, g) + ((l.map K).sum + 7 * l.length + KS + 3) + 3 + 1) := by
      cases g
      · have := hA.cond hc ih'
        intro cs ω hcs
        obtain ⟨t, l'⟩ := this cs ω hcs
        exact ⟨t.trans (Nat.mul_le_mul_right _ (by omega)), l'⟩
      · exact hA.cond ih' hc
    intro cs ω hcs
    obtain ⟨t, l'⟩ := this cs ω hcs
    refine ⟨t.trans (Nat.mul_le_mul_right _ ?_), l'⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

end time

/-! ## Correctness of one trial -/

section main
variable {w : ℕ} [NeZero w] {d m : ℕ} (Λ : Layout w d m) (F : Shape d m) (B : BoxData d m)

/-- The tape is marked and carries the widths and offsets of the box. -/
structure Encodes (cs : List (Cell w)) : Prop where
  marked : Marked cs
  width : ∀ j, num (Λ.idx (.wid j)) cs = B.width j
  offset : ∀ r, num (Λ.idx (.off r)) cs = B.offset r

theorem fieldLen_lt {n v : ℕ} (hn : 1 ≤ n) (hv : (v : ℤ) < 2 ^ (n - 1)) : Padding.fieldLen v < n := by
  have : Padding.fieldLen v ≤ n - 1 := Padding.fieldLen_le_iff.2 (by exact_mod_cast hv.le)
  omega

theorem length_chunks (k : Fin d → ℕ) (L : List (Fin d)) (ω : Stream) (i : ℕ) (hi : i < L.length) :
    ((chunks k L ω).getD i []).length = k L[i] := by
  induction L generalizing ω i with
  | nil => simp at hi
  | cons j L ih =>
    cases i with
    | zero => simp [chunks, takeBits]
    | succ i => simpa [chunks] using ih (shiftBits (k j) ω) i (by simpa using hi)

theorem tupleOf_lt (ω : Stream) (j : Fin d) : tupleOf B ω j < 2 ^ lens B j := by
  have := Padding.ofBits_lt ((chunks (lens B) (List.finRange d) ω).getD j [])
  rwa [length_chunks _ _ _ _ (by simp), List.getElem_finRange] at this

theorem tupleOf_lt_two_mul (ω : Stream) (j : Fin d) : tupleOf B ω j < 2 * B.width j :=
  (tupleOf_lt B ω j).trans (Padding.two_pow_fieldLen_lt (B.width_pos j))

theorem abs_numerOf_lt {n : ℕ} (hfit : Fits F B n) (ω : Stream) (r : Fin m) :
    |numerOf F B (tupleOf B ω) r| < 2 ^ (n - 1) := by
  refine lt_of_le_of_lt ?_ (hfit.2 r)
  unfold numerOf
  calc |B.offset r + ∑ j, F.linear r j * (tupleOf B ω j : ℤ)|
      ≤ |B.offset r| + |∑ j, F.linear r j * (tupleOf B ω j : ℤ)| := abs_add_le _ _
    _ ≤ |B.offset r| + ∑ j, |F.linear r j * (tupleOf B ω j : ℤ)| := by
      gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ |B.offset r| + ∑ j, |F.linear r j| * (2 * B.width j) := by
      gcongr with j
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (tupleOf B ω j : ℕ))]
      have : ((tupleOf B ω j : ℕ) : ℤ) ≤ 2 * B.width j := by
        exact_mod_cast (tupleOf_lt_two_mul B ω j).le
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)

theorem inRange_of_abs_lt {n : ℕ} {x : ℤ} (h : |x| < 2 ^ (n - 1)) : InRange n x := by
  rw [abs_lt] at h; exact ⟨h.1.le, h.2⟩

/-- One trial reads exactly the `q` bits of a word; it succeeds exactly when the decoder accepts
the word, and then the output tracks hold the decoded point. -/
theorem trial_spec {cs : List (Cell w)} (h : Encodes Λ B cs) (hfit : Fits F B cs.length)
    (ω : Stream) :
    (trial Λ F).used cs ω = Padding.wordLen [(F.box B).toBox] ∧
      ((trial Λ F).bit cs ω = true ↔
        (∀ j, tupleOf B ω j < B.width j) ∧ (F.box B).test (tupleOf B ω) = true) ∧
      ((trial Λ F).bit cs ω = true → ∀ r,
        num (Λ.idx (.out r)) ((trial Λ F).out cs ω) = ((F.box B).out (tupleOf B ω) r : ℤ)) := by
  set n := cs.length with hn
  have hne : cs ≠ [] := by obtain ⟨_, _, rfl, -⟩ := h.marked; simp
  have hn1 : 1 ≤ n := List.length_pos_of_ne_nil hne
  have hnd := List.nodup_finRange d
  -- preparation
  obtain ⟨l₁, t₁, v₁⟩ := prepL_spec Λ B.width (List.finRange d) hnd h.marked
    (fun j _ => h.width j) B.width_pos hfit.1
  set cs₁ := (prepL Λ (List.finRange d)).out cs with hcs₁
  have hm₁ : Marked cs₁ := (prepL Λ (List.finRange d)).marked cs h.marked
  -- drawing
  obtain ⟨l₂, u₂, t₂, v₂⟩ := drawL_spec Λ B.width (List.finRange d) hnd ω hm₁
    (fun j => l₁ ▸ fieldLen_lt hn1 (hfit.1 j)) (fun j hj => by rw [l₁]; exact (v₁ j hj).2)
    (fun j hj => by rw [l₁]; exact (v₁ j hj).1)
  set cs₂ := (drawL Λ (List.finRange d)).out cs₁ ω with hcs₂
  have hm₂ : Marked cs₂ := (drawL Λ (List.finRange d)).marked cs₁ ω hm₁
  have hl₂ : cs₂.length = n := l₂.trans l₁
  have hy : ∀ j, num (Λ.idx (.field j)) cs₂ = tupleOf B ω j := by
    intro j
    have := v₂ j (by simp)
    simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at this
    rw [num, this, l₁, sval_field _ (by have := fieldLen_lt hn1 (hfit.1 j); omega)]
    rfl
  have keep₂ : ∀ s, (∀ j, s ≠ Slot.field j ∧ s ≠ Slot.dec j ∧ s ≠ Slot.mask j) →
      track (Λ.idx s) cs₂ = track (Λ.idx s) cs := by
    intro s hs
    rw [t₂ _ (fun j _ => Λ.ne (hs j).1), t₁ _ (fun j _ hj => by
      rcases hj with hj | hj | hj
      · exact (hs j).1 (Λ.inj hj)
      · exact (hs j).2.1 (Λ.inj hj)
      · exact (hs j).2.2 (Λ.inj hj))]
  have hwid : ∀ j, num (Λ.idx (.wid j)) cs₂ = B.width j := fun j => by
    rw [num_congr (keep₂ _ (fun _ => by simp)), h.width]
  have hoff : ∀ r, num (Λ.idx (.off r)) cs₂ = B.offset r := fun r => by
    rw [num_congr (keep₂ _ (fun _ => by simp)), h.offset]
  -- the tests
  set y := tupleOf B ω
  set N := numerOf F B y
  let Inv : List (Cell w) → Prop := fun c => Marked c ∧ c.length = n ∧
    (∀ j, track (Λ.idx (.wid j)) c = track (Λ.idx (.wid j)) cs₂) ∧
    (∀ j, track (Λ.idx (.field j)) c = track (Λ.idx (.field j)) cs₂) ∧
    (∀ r, track (Λ.idx (.off r)) c = track (Λ.idx (.off r)) cs₂)
  have hInv₂ : Inv cs₂ := ⟨hm₂, hl₂, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hval' : ∀ c : List (Cell w),
      (∀ j, track (Λ.idx (.field j)) c = track (Λ.idx (.field j)) cs₂) →
      (∀ r, track (Λ.idx (.off r)) c = track (Λ.idx (.off r)) cs₂) →
      ∀ r, affVal (coefR Λ F r) 0 c = N r := by
    intro c hf ho r
    rw [affVal_coefR, num_congr (ho r), hoff]
    simp only [N, numerOf]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [num_congr (hf j), hy]
  have hval : ∀ c, Inv c → ∀ r, affVal (coefR Λ F r) 0 c = N r :=
    fun c hc => hval' c hc.2.2.2.1 hc.2.2.2.2
  have hNR : ∀ r, InRange n (N r) := fun r => inRange_of_abs_lt (abs_numerOf_lt F B hfit ω r)
  have cne : ∀ c, Inv c → c ≠ [] := fun c hc => by obtain ⟨_, _, rfl, -⟩ := hc.1; simp
  let checksV : List (Stage w × Bool × Bool) :=
    (List.finRange d).map (fun j => (ltJ Λ j, true, decide (y j < B.width j))) ++
      (List.finRange m).flatMap fun r =>
        [(numR Λ F r, true, decide (N r % F.den = 0)), (signR Λ F r, false, decide (N r < 0))]
  have hchecks : checks Λ F = checksV.map fun p => (p.1, p.2.1) := by
    simp [checks, checksV, List.map_flatMap]
  have hl : ∀ p ∈ checksV, ∀ c, Inv c → Inv (p.1.out c) := by
    intro p hp c hc
    obtain ⟨hcm, hcl, hcw, hcf, hco⟩ := hc
    simp only [checksV, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨j, rfl⟩ | ⟨r, rfl | rfl⟩
    · obtain ⟨-, hl', ht⟩ := ltJ_spec Λ j (cne c ⟨hcm, hcl, hcw, hcf, hco⟩)
        (by rw [num_congr (hcf j), num_congr (hcw j), hy, hwid, hcl]
            exact inRange_of_abs_lt (by
              have h1 := tupleOf_lt B ω j
              have h2 : 2 ^ lens B j ≤ 2 ^ (n - 1) :=
                Nat.pow_le_pow_right (by norm_num) (by have := fieldLen_lt hn1 (hfit.1 j); simp [lens]; omega)
              have h3 := hfit.1 j
              have h4 := B.width_pos j
              rw [abs_lt]; constructor
              · omega
              · have : (y j : ℤ) < 2 ^ (n - 1) := by exact_mod_cast h1.trans_le h2
                omega))
      exact ⟨(ltJ Λ j).marked c hcm, hl'.trans hcl, fun j' => (ht _ (Λ.ne (by simp))).trans (hcw j'),
        fun j' => (ht _ (Λ.ne (by simp))).trans (hcf j'),
        fun r' => (ht _ (Λ.ne (by simp))).trans (hco r')⟩
    · obtain ⟨-, -, hl', ht⟩ := numR_spec Λ F r (cne c ⟨hcm, hcl, hcw, hcf, hco⟩)
        (by rw [hval c ⟨hcm, hcl, hcw, hcf, hco⟩, hcl]; exact hNR r)
      exact ⟨(numR Λ F r).marked c hcm, hl'.trans hcl,
        fun j' => (ht _ (Λ.ne (by simp)) (Λ.ne (by simp))).trans (hcw j'),
        fun j' => (ht _ (Λ.ne (by simp)) (Λ.ne (by simp))).trans (hcf j'),
        fun r' => (ht _ (Λ.ne (by simp)) (Λ.ne (by simp))).trans (hco r')⟩
    · obtain ⟨-, hl', ht⟩ := signR_spec Λ F r (cne c ⟨hcm, hcl, hcw, hcf, hco⟩)
        (by rw [hval c ⟨hcm, hcl, hcw, hcf, hco⟩, hcl]; exact hNR r)
      exact ⟨(signR Λ F r).marked c hcm, hl'.trans hcl,
        fun j' => (ht _ (Λ.ne (by simp))).trans (hcw j'),
        fun j' => (ht _ (Λ.ne (by simp))).trans (hcf j'),
        fun r' => (ht _ (Λ.ne (by simp))).trans (hco r')⟩
  have hb : ∀ p ∈ checksV, ∀ c, Inv c → p.1.bit c = p.2.2 := by
    intro p hp c hc
    simp only [checksV, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨j, rfl⟩ | ⟨r, rfl | rfl⟩
    · have hR : InRange c.length (num (Λ.idx (.field j)) c - num (Λ.idx (.wid j)) c) := by
        rw [num_congr (hc.2.2.2.1 j), num_congr (hc.2.2.1 j), hy, hwid, hc.2.1]
        refine inRange_of_abs_lt ?_
        have h1 := tupleOf_lt B ω j
        have h2 : 2 ^ lens B j ≤ 2 ^ (n - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by have := fieldLen_lt hn1 (hfit.1 j); simp [lens]; omega)
        have h3 := hfit.1 j
        have : (y j : ℤ) < 2 ^ (n - 1) := by exact_mod_cast h1.trans_le h2
        rw [abs_lt]; constructor <;> omega
      rw [(ltJ_spec Λ j (cne c hc) hR).1, num_congr (hc.2.2.2.1 j), num_congr (hc.2.2.1 j), hy, hwid]
      simp
    · rw [(numR_spec Λ F r (cne c hc) (by rw [hval c hc, hc.2.1]; exact hNR r)).1, hval c hc]
    · rw [(signR_spec Λ F r (cne c hc) (by rw [hval c hc, hc.2.1]; exact hNR r)).1, hval c hc]
  obtain ⟨hiff, hInv'⟩ := runChain_inv Inv checksV hl hb cs₂ hInv₂
  have hcond : (∀ p ∈ checksV, p.2.2 = p.2.1) ↔
      (∀ j, y j < B.width j) ∧ (F.box B).test y = true := by
    rw [test_box]
    simp only [checksV, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hp
      refine ⟨fun j => ?_, fun r => ?_⟩
      · simpa using hp _ (Or.inl ⟨j, rfl⟩)
      · have h1 := hp _ (Or.inr ⟨r, Or.inl rfl⟩)
        have h2 := hp _ (Or.inr ⟨r, Or.inr rfl⟩)
        simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at h1 h2
        exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩ p (⟨j, rfl⟩ | ⟨r, rfl | rfl⟩)
      · simpa using h1 j
      · simpa using (h2 r).1
      · simpa using (h2 r).2
  set ω' := shiftBits ((drawL Λ (List.finRange d)).used cs₁ ω) ω
  have hout : (trial Λ F).out cs ω = (chain (outputs Λ F) (checks Λ F)).out cs₂ ω' := by
    simp only [trial, RStage.seq, RStage.ofStage, shiftBits_zero_eq]; rfl
  have hbit : (trial Λ F).bit cs ω = (chain (outputs Λ F) (checks Λ F)).bit cs₂ ω' := by
    simp only [trial, RStage.seq, RStage.ofStage, shiftBits_zero_eq]; rfl
  have hused : (trial Λ F).used cs ω =
      (drawL Λ (List.finRange d)).used cs₁ ω + (chain (outputs Λ F) (checks Λ F)).used cs₂ ω' := by
    simp only [trial, RStage.seq, RStage.ofStage, shiftBits_zero_eq, zero_add]; rfl
  obtain ⟨cb, cu, co⟩ := chain_spec (outputs Λ F) (checks Λ F) cs₂ ω'
  refine ⟨?_, ?_, ?_⟩
  · rw [hused, u₂, cu, Nat.add_zero, wordLen_single, ← sum_lens]; rfl
  · rw [hbit, cb, hchecks, hiff, hcond]
    exact Iff.rfl
  · intro hbt r
    rw [hbit, cb, hchecks, hiff, hcond] at hbt
    have hsome : (runChain (checksV.map fun p => (p.1, p.2.1)) cs₂).isSome = true :=
      hiff.2 (hcond.2 hbt)
    obtain ⟨cs', hcs'⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨hm', hl', hw', hf', ho'⟩ := hInv' cs' hcs'
    obtain ⟨-, -, -, hv⟩ := outputs_spec Λ F (List.finRange m) (List.nodup_finRange m) N hm'
      (fun r _ c _ hf hg => hval' c (fun j => (hf j).trans (hf' j)) (fun r' => (hg r').trans (ho' r')) r)
      (fun r _ => hl' ▸ hNR r)
    rw [← hchecks] at hcs'
    rw [hout, co cs' hcs', show outputs Λ F = seqList ((List.finRange m).map (numR Λ F)) from rfl,
      hv r (List.mem_finRange r)]
    have hN : 0 ≤ N r := ((test_box F B y).1 hbt.2 r).2
    exact (out_box F B y r hN).symm

/-- A trial writes only its scratch tracks: afterwards the tape still encodes the box, so a
failed trial can be restarted on the tape it leaves. -/
theorem trial_encodes {cs : List (Cell w)} (h : Encodes Λ B cs) (hfit : Fits F B cs.length)
    (ω : Stream) : Encodes Λ B ((trial Λ F).out cs ω) := by
  have hnd := List.nodup_finRange d
  obtain ⟨l₁, t₁, v₁⟩ := prepL_spec Λ B.width (List.finRange d) hnd h.marked
    (fun j _ => h.width j) B.width_pos hfit.1
  have hn1 : 1 ≤ cs.length := one_le_of_marked h.marked
  set cs₁ := (prepL Λ (List.finRange d)).out cs
  have hm₁ : Marked cs₁ := (prepL Λ (List.finRange d)).marked cs h.marked
  obtain ⟨-, -, t₂, -⟩ := drawL_spec Λ B.width (List.finRange d) hnd ω hm₁
    (fun j => l₁ ▸ fieldLen_lt hn1 (hfit.1 j)) (fun j hj => by rw [l₁]; exact (v₁ j hj).2)
    (fun j hj => by rw [l₁]; exact (v₁ j hj).1)
  set cs₂ := (drawL Λ (List.finRange d)).out cs₁ ω
  have hm₂ : Marked cs₂ := (drawL Λ (List.finRange d)).marked cs₁ ω hm₁
  have keep : ∀ s, (∀ j, s ≠ Slot.field j ∧ s ≠ Slot.dec j ∧ s ≠ Slot.mask j) →
      track (Λ.idx s) cs₂ = track (Λ.idx s) cs := by
    intro s hs
    rw [t₂ _ (fun j _ => Λ.ne (hs j).1), t₁ _ (fun j _ hj => by
      rcases hj with hj | hj | hj
      · exact (hs j).1 (Λ.inj hj)
      · exact (hs j).2.1 (Λ.inj hj)
      · exact (hs j).2.2 (Λ.inj hj))]
  have h₂ : Encodes Λ B cs₂ := ⟨hm₂,
    fun j => by rw [num_congr (keep _ fun _ => by simp), h.width],
    fun r => by rw [num_congr (keep _ fun _ => by simp), h.offset]⟩
  -- a stage that writes only `num r`, `out r` or `tmp` keeps the encoding
  have pres : ∀ S : Stage w, (∀ c, Marked c → ∀ s, (∀ r, s ≠ Slot.num r ∧ s ≠ Slot.out r) →
      s ≠ Slot.tmp → track (Λ.idx s) (S.out c) = track (Λ.idx s) c) →
      ∀ c, Encodes Λ B c → Encodes Λ B (S.out c) := by
    intro S hS c hc
    exact ⟨S.marked c hc.marked,
      fun j => by rw [num_congr (hS c hc.marked _ (fun _ => by simp) (by simp)), hc.width],
      fun r => by rw [num_congr (hS c hc.marked _ (fun _ => by simp) (by simp)), hc.offset]⟩
  have hne : ∀ c : List (Cell w), Marked c → c ≠ [] := fun c hc => by
    obtain ⟨_, _, rfl, -⟩ := hc; simp
  have pnum : ∀ r c, Marked c → ∀ s, (∀ r, s ≠ Slot.num r ∧ s ≠ Slot.out r) → s ≠ Slot.tmp →
      track (Λ.idx s) ((numR Λ F r).out c) = track (Λ.idx s) c := by
    intro r c hc s hs _
    set c₁ := (affineStage (coefR Λ F r) 0 (Λ.idx (.num r)) (Λ.ne_zero _)).out c
    have ne₁ : c₁ ≠ [] := ne_nil_of_length_eq (affineStage_length _ _ _ _) (hne c hc)
    show track _ ((divideStage F.den (Λ.idx (.num r)) (Λ.idx (.out r)) (Λ.ne_zero _)).out c₁) = _
    rw [divideStage_track F.den_pos _ _ ne₁ (Λ.ne (hs r).2),
      affineStage_track _ _ _ _ (Λ.ne (hs r).1)]
  have hout : (trial Λ F).out cs ω = (chain (outputs Λ F) (checks Λ F)).out cs₂
      (shiftBits ((drawL Λ (List.finRange d)).used cs₁ ω) ω) := by
    simp only [trial, RStage.seq, RStage.ofStage, shiftBits_zero_eq]; rfl
  rw [hout]
  refine chain_preserves (Encodes Λ B) _ _ ?_ ?_ cs₂ h₂ _
  · intro p hp c hc
    simp only [checks, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨j, rfl⟩ | ⟨r, rfl | rfl⟩
    · exact pres _ (fun c _ s _ hs => (negStage_track _ _ _ _).2 _ (Λ.ne hs)) c hc
    · exact pres _ (pnum r) c hc
    · exact pres _ (fun c _ s hs _ => (negStage_track _ _ _ _).2 _ (Λ.ne (hs r).1)) c hc
  · intro c hc
    refine seqList_preserves (Encodes Λ B) _ (fun S hS c hc => ?_) c hc
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hS
    exact pres _ (pnum r) c hc

/-- One trial takes at most `C` bit steps per cell, for a constant `C` of the fixed data. -/
theorem prepL_length (L : List (Fin d)) {cs : List (Cell w)} (hcs : Marked cs) :
    ((prepL Λ L).out cs).length = cs.length := by
  induction L generalizing cs with
  | nil => rfl
  | cons j L ih =>
    have h1 : ((prepJ Λ j).out cs).length = cs.length :=
      (((linTime_affine _ _ _).seq ((linTime_affine _ _ _).seq (linTime_len _ _))) cs hcs).2
    exact (ih ((prepJ Λ j).marked cs hcs)).trans h1

theorem trial_linTime : ∃ C, RLinTime (trial Λ F) C := by
  let Kp : ℕ := Finset.univ.sup fun j : Fin d =>
    36 * affBound (0 : Fin w → ℤ) 0 + 11 * w + 24 +
      (36 * affBound (Pi.single (Λ.idx (.wid j)) (1 : ℤ) : Fin w → ℤ) (-1) + 11 * w + 24 +
        (11 * w + 42))
  let Kl : ℕ := Finset.univ.sup fun j : Fin d =>
    36 * affBound (subMul (Λ.idx (.field j)) (Λ.idx (.wid j)) 1) 0 + 22 * w + 66
  let Kn : ℕ := Finset.univ.sup fun r : Fin m =>
    36 * affBound (coefR Λ F r) 0 + 11 * w + 24 + (36 * F.den + 11 * w + 42) +
      (36 * affBound (coefR Λ F r) 0 + 22 * w + 66)
  have hp : ∀ S ∈ (List.finRange d).map (prepJ Λ), LinTime S Kp := by
    intro S hS
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
    exact ((linTime_affine _ _ _).seq ((linTime_affine _ _ _).seq (linTime_len _ _))).mono
      (Finset.le_sup (f := fun j : Fin d => 36 * affBound (0 : Fin w → ℤ) 0 + 11 * w + 24 +
        (36 * affBound (Pi.single (Λ.idx (.wid j)) (1 : ℤ) : Fin w → ℤ) (-1) + 11 * w + 24 +
          (11 * w + 42))) (Finset.mem_univ j))
  have hd : ∀ S ∈ (List.finRange d).map (fun j => drawStage (Λ.idx (.mask j)) (Λ.idx (.field j))
      (Λ.ne_zero _)), RLinTime S (11 * w + 26) := by
    intro S hS
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
    exact rlinTime_draw _ _
  have hc : ∀ p ∈ checks Λ F, LinTime p.1 (Kl + Kn) := by
    intro p hp
    simp only [checks, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨j, rfl⟩ | ⟨r, rfl | rfl⟩
    · exact (linTime_neg _ _ _).mono ((Finset.le_sup (f := fun j : Fin d =>
        36 * affBound (subMul (Λ.idx (.field j)) (Λ.idx (.wid j)) 1) 0 + 22 * w + 66)
        (Finset.mem_univ j)).trans (Nat.le_add_right _ _))
    · refine ((linTime_affine _ _ _).seq (linTime_divide _ _ _)).mono (le_trans ?_
        ((Finset.le_sup (f := fun r : Fin m => 36 * affBound (coefR Λ F r) 0 + 11 * w + 24 +
          (36 * F.den + 11 * w + 42) + (36 * affBound (coefR Λ F r) 0 + 22 * w + 66))
          (Finset.mem_univ r)).trans (Nat.le_add_left _ _)))
      omega
    · refine (linTime_neg _ _ _).mono (le_trans ?_
        ((Finset.le_sup (f := fun r : Fin m => 36 * affBound (coefR Λ F r) 0 + 11 * w + 24 +
          (36 * F.den + 11 * w + 42) + (36 * affBound (coefR Λ F r) 0 + 22 * w + 66))
          (Finset.mem_univ r)).trans (Nat.le_add_left _ _)))
      omega
  have ho : LinTime (outputs Λ F) (m * Kn + 3) := by
    have := linTime_seqList ((List.finRange m).map (numR Λ F)) (fun _ => Kn) (by
      intro S hS
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hS
      refine ((linTime_affine _ _ _).seq (linTime_divide _ _ _)).mono (le_trans ?_
        (Finset.le_sup (f := fun r : Fin m => 36 * affBound (coefR Λ F r) 0 + 11 * w + 24 +
          (36 * F.den + 11 * w + 42) + (36 * affBound (coefR Λ F r) 0 + 22 * w + 66))
          (Finset.mem_univ r)))
      omega)
    simpa [outputs, Function.comp_def, List.map_const', List.sum_replicate] using this
  exact ⟨_, (RLinTime.ofStage (linTime_seqList _ (fun _ => Kp) hp)).seq
    ((rlinTime_rseqList _ (fun _ => 11 * w + 26) hd).seq
      (rlinTime_chain _ _ ho _ (fun _ => Kl + Kn) hc))⟩

end main

/-! ## The trial as a procedure on the stream -/

section trialOf
variable {w : ℕ} [NeZero w] {d m : ℕ} (Λ : Layout w d m) (F : Shape d m)

omit [NeZero w] in
theorem physR_inj (hw : 0 < w) : ∀ {cs cs' : List (Cell w)}, physR cs = physR cs' → cs = cs'
  | [], [], _ => rfl
  | [], c :: cs, h => by
    have := congrArg List.length h; simp at this; omega
  | c :: cs, [], h => by
    have := congrArg List.length h; simp at this; omega
  | c :: cs, c' :: cs', h => by
    simp only [physR_cons] at h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp)
    rw [← Cell.dec_enc c, h₁, Cell.dec_enc, physR_inj hw h₂]

omit [NeZero w] in
theorem rest_inj (hw : 0 < w) {cs cs' : List (Cell w)} {E : List Bool} (h : rest cs E = rest cs' E) :
    cs = cs' := by
  rw [rest_eq, rest_eq] at h
  exact physR_inj hw (List.reverse_injective (List.append_cancel_right h))

/-- One trial of an `RStage` on a marked tape, reading its output from fixed tracks `outT`. The
cost counts one more step for the test that decides to restart. -/
def stageTrial {w m : ℕ} [NeZero w] (S : RStage w) (outT : Fin m → Fin w)
    {cs : List (Cell w)} (hcs : Marked cs) : Trial (Fin m → ℕ) where
  result ω := if S.bit cs ω then some fun r => (num (outT r) (S.out cs ω)).toNat else none
  used ω := S.used cs ω
  cost ω := S.time cs ω + 1
  determined ω ω' e := by
    have r := S.runs hcs [] false ω
    have r' := S.runs hcs [] false ω'
    obtain ⟨ht, hu, hc⟩ := (r.replay e).unique r'
    simp only [Tape.mk.injEq] at ht
    have ho := rest_inj (Nat.pos_of_neZero w) ht.1
    simp only [ho, ht.2, hu, hc, and_self]

/-- One trial on a marked tape, as a procedure reading a prefix of the stream. The result is the
point on the output tracks; the cost counts one more step for the test that decides to
restart. -/
def trialOf {cs : List (Cell w)} (hcs : Marked cs) : Trial (Fin m → ℕ) :=
  stageTrial (trial Λ F) (fun r => Λ.idx (.out r)) hcs

theorem trialOf_used {cs : List (Cell w)} (hcs : Marked cs) (ω : Stream) :
    (trialOf Λ F hcs).used ω = (trial Λ F).used cs ω := rfl

/-- **Correctness.** On a tape that encodes a box with enough headroom, one trial reads exactly the
`q` bits of a word of the single-box code and returns what the decoder of that code returns. -/
theorem trialOf_spec (B : BoxData d m) {cs : List (Cell w)} (h : Encodes Λ B cs)
    (hfit : Fits F B cs.length) (ω : Stream) :
    (trialOf Λ F h.marked).used ω = Padding.wordLen [(F.box B).toBox] ∧
      (trialOf Λ F h.marked).result ω =
        Padding.decode [(F.box B).toBox] (takeBits ω (Padding.wordLen [(F.box B).toBox])) := by
  obtain ⟨hu, hb, ho⟩ := trial_spec Λ F B h hfit ω
  refine ⟨hu, ?_⟩
  rw [decode_single]
  simp only [trialOf, stageTrial]
  by_cases hc : (∀ j, tupleOf B ω j < B.width j) ∧ (F.box B).test (tupleOf B ω) = true
  · rw [ite_eq_left_iff.2 (fun h' => absurd hc h')]
    simp only [hb.2 hc, ↓reduceIte, Option.some.injEq]
    funext r
    rw [ho (hb.2 hc) r, Int.toNat_natCast]
  · have hb' : (trial Λ F).bit cs ω = false := by
      cases e : (trial Λ F).bit cs ω
      · rfl
      · exact absurd (hb.1 e) hc
    simp only [hb', Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right_iff.2 (fun h' => absurd h' hc)]

/-- **Linear cost.** A constant `C` of the fixed data bounds the cost of a trial by `C` per cell. -/
theorem trialOf_cost_le : ∃ C, ∀ (cs : List (Cell w)) (hcs : Marked cs) (ω : Stream),
    (trialOf Λ F hcs).cost ω ≤ C * cs.length := by
  obtain ⟨C, hC⟩ := trial_linTime Λ F
  refine ⟨C + 1, fun cs hcs ω => ?_⟩
  have := (hC cs ω hcs).1
  have := one_le_of_marked hcs
  show (trial Λ F).time cs ω + 1 ≤ _
  nlinarith

end trialOf

/-! ## Families on separate prepared tapes -/

namespace Family
open Cost.Unary Padding
variable {m : ℕ}

/-- An empty box with zero coordinates and no valid tuples: it reads no bits and always rejects.
Used for inactive slots in fixed-header multi-slot families. -/
def emptyBox (m : ℕ) : Box (Fin m → ℕ) where
  dim := 0
  width := Fin.elim0
  width_pos j := j.elim0
  test _ := false
  out _ := fun _ => 0

@[simp] theorem emptyBox_dim (m : ℕ) : (emptyBox m).dim = 0 := rfl

@[simp] theorem emptyBox_size (m : ℕ) : (emptyBox m).size = 1 := rfl

@[simp] theorem emptyBox_validTuples (m : ℕ) : (emptyBox m).validTuples = ∅ := by
  simp only [Box.validTuples, emptyBox, Bool.false_eq_true, Finset.filter_false]
  rfl

@[simp] theorem emptyBox_validCount (m : ℕ) : (emptyBox m).validCount = 0 := by
  rw [Box.validCount, emptyBox_validTuples, Finset.card_empty]

@[simp] theorem emptyBox_image (m : ℕ) : (emptyBox m).image = ∅ := by
  rw [Box.image, emptyBox_validTuples, Finset.coe_empty, Set.image_empty]

@[simp] theorem boxLen_emptyBox (m : ℕ) : boxLen (emptyBox m) = 0 := by
  simp [boxLen, emptyBox]

@[simp] theorem decode_emptyBox (m : ℕ) : decode [emptyBox m] [] = none := by
  simp [decode, headerLen, fieldLen_one, payloadLen, decodeBox, emptyBox]

theorem collect_length_le (l : List Bool) : (collect l).length ≤ l.length := by
  induction l with
  | nil => simp [collect]
  | cons b l ih => cases b <;> simp [collect] <;> omega

theorem collect_replicate_false (n : ℕ) : collect (List.replicate n false) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, collect, ih]

/-- Fixed branch code: deterministic mask preparation stage, fixed list of mask tracks,
randomized trial stage, fixed output tracks, and linear-time certificates for both stages. -/
structure Code (m : ℕ) where
  w : ℕ
  [nz : NeZero w]
  prep : Stage w
  maskTracks : List (Fin w)
  prog : RStage w
  outTracks : Fin m → Fin w
  K : ℕ
  prep_bound : LinTime prep K
  bound : RLinTime prog K

attribute [local instance] Code.nz

theorem hasCode {w d : ℕ} [h : NeZero w] (l : Layout w d m) (f : Shape d m) :
    ∃ k, RLinTime (trial l f) k := trial_linTime l f

/-- Branch code for a single fixed box trial `trial l f`. -/
def Code.ofTrial {w d : ℕ} [NeZero w] (l : Layout w d m) (f : Shape d m)
    (K : ℕ) (bound : RLinTime (trial l f) K) : Code m where
  w := w
  prep := prepL l (List.finRange d)
  maskTracks := (List.finRange d).map fun j => l.idx (.mask j)
  prog := trial l f
  outTracks := fun r => l.idx (.out r)
  K := K
  prep_bound cs hcs :=
    ⟨le_trans (Nat.le_add_right _ _) (bound cs (fun _ => false) hcs).1, prepL_length l _ hcs⟩
  bound := bound

/-- One prepared branch on a marked tape, together with its fixed branch code and the
specification box it implements. -/
structure Ready (m : ℕ) where
  code : Code m
  cs : List (Cell code.w)
  marked : Marked cs
  box : Box (Fin m → ℕ)
  marks_eq : (code.maskTracks.flatMap fun t =>
    collect (track t (code.prep.out cs))).length = boxLen box
  sample_eq : ∀ ω,
    (stageTrial code.prog code.outTracks marked).used ω = boxLen box ∧
    (stageTrial code.prog code.outTracks marked).result ω =
      decode [box] (takeBits ω (boxLen box))

namespace Ready
variable (r : Ready m)

def sample := stageTrial r.code.prog r.code.outTracks r.marked
def prep := r.code.prep

/-- Copy one track per pass, pushing all marks onto a common stack.
The fields need no ordering on this stack. -/
def marks : Stack :=
  r.code.maskTracks.flatMap fun t => collect (track t (r.code.prep.out r.cs))

theorem collect_mask (n v : ℕ) : (collect (maskOf n v)).length = fieldLen v := by
  unfold maskOf
  generalize n - fieldLen v = z
  generalize fieldLen v = k
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    induction z <;> simp_all [List.replicate_succ, collect]
  | succ k ih => simp [List.replicate_succ, collect, ih]

theorem marks_length : r.marks.length = boxLen r.box := r.marks_eq

theorem sample_spec (ω : Stream) :
    r.sample.used ω = boxLen r.box ∧
    r.sample.result ω = decode [r.box] (takeBits ω (boxLen r.box)) :=
  r.sample_eq ω

/-- The mask preparation stage runs deterministically on `r.cs` in `r.prep.time r.cs` steps. -/
theorem prep_runs (b : Bool) (ω : Stream) :
    Runs r.code.prep.prog ⟨rest r.cs [], [], b⟩ ω
      ⟨rest (r.code.prep.out r.cs) [], [], r.code.prep.bit r.cs⟩ 0 (r.code.prep.time r.cs) :=
  r.code.prep.runs r.marked [] b ω

/-- The trial stage runs on `r.cs` using `r.sample.used ω` random bits in `r.code.prog.time r.cs ω`
steps. -/
theorem sample_runs (b : Bool) (ω : Stream) :
    Runs r.code.prog.prog ⟨rest r.cs [], [], b⟩ ω
      ⟨rest (r.code.prog.out r.cs ω) [], [], r.code.prog.bit r.cs ω⟩
      (r.sample.used ω) (r.code.prog.time r.cs ω) :=
  r.code.prog.runs r.marked [] b ω

/-- Reserve a copy and rewind, preparation, and a full pass and rewind
per mask track. Keep the source tape unchanged for restarts. -/
def work := r.prep.time r.cs + (r.code.maskTracks.length + 1) * (8 * r.code.w + 8) * r.cs.length

def weight (c : Code m) :=
  c.K + (c.maskTracks.length + 1) * (8 * c.w + 8) + c.maskTracks.length

private theorem flatMap_collect_le {w : ℕ} (ts : List (Fin w)) (cs : List (Cell w)) :
    (ts.flatMap fun t => collect (track t cs)).length ≤ ts.length * cs.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 : (collect (track t cs)).length ≤ cs.length :=
      (collect_length_le _).trans (by rw [length_track])
    omega

theorem bounds (ω : Stream) :
    r.work + r.marks.length ≤ weight r.code * r.cs.length ∧
    r.sample.cost ω ≤ weight r.code * r.cs.length + 1 := by
  have ht := (r.code.bound r.cs ω r.marked).1
  have ⟨hp, hlen⟩ := r.code.prep_bound r.cs r.marked
  have hm : r.marks.length ≤ r.code.maskTracks.length * r.cs.length := by
    rw [marks]
    simpa [hlen] using flatMap_collect_le r.code.maskTracks (r.code.prep.out r.cs)
  constructor
  · unfold work weight prep
    simp only [Nat.add_mul]
    omega
  · exact Nat.add_le_add_right (ht.trans (Nat.mul_le_mul_right _ (by unfold weight; omega))) _

/-- Build a prepared branch from a single fixed trial `trial l f`. -/
def ofTrial {w d : ℕ} [NeZero w] (l : Layout w d m) (f : Shape d m)
    (K : ℕ) (bound : RLinTime (trial l f) K) (cs : List (Cell w))
    (data : BoxData d m) (enc : Encodes l data cs) (fit : Fits f data cs.length) : Ready m where
  code := Code.ofTrial l f K bound
  cs := cs
  marked := enc.marked
  box := (f.box data).toBox
  marks_eq := by
    obtain ⟨_, _, hp⟩ := prepL_spec l data.width _ (List.nodup_finRange _)
      enc.marked (fun j _ => enc.width j) data.width_pos fit.1
    simp only [Code.ofTrial, List.flatMap_map, List.length_flatMap]
    change _ = ∑ j, lens data j
    rw [← sum_lens]
    congr 1
    apply List.map_congr_left
    intro j hj
    simp only [(hp j hj).2, collect_mask, lens]
  sample_eq ω := by
    have h := trialOf_spec l f data enc fit ω
    have e : wordLen [(f.box data).toBox] = boxLen (f.box data).toBox := by
      simp [wordLen, headerLen, payloadLen]
    rw [← e]
    exact h

end Ready

def longest : List (Ready m) → Stack
  | [] => []
  | r :: rs => scan unionMode r.marks (longest rs)

theorem longest_length (rs : List (Ready m)) :
    (longest rs).length = payloadLen (rs.map Ready.box) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [longest, (scan_spec _ _).1, Ready.marks_length, ih]
    rfl

/-- Fixed header decision tree. Neither stack is touched. -/
def dispatch : ℕ → (List Bool → Prog) → Prog
  | 0, f => f []
  | n+1, f => .seq .draw (.branch (dispatch n (fun l => f (true :: l)))
      (dispatch n (fun l => f (false :: l))))

theorem dispatch_runs {L R : List Bool} {P : Tape → Prop} {k t : ℕ}
    (n : ℕ) (f : List Bool → Prog) (ω : Stream)
    (h : RReach (f (takeBits ω n)) L R (shiftBits n ω) P k t) :
    RReach (dispatch n f) L R ω P (n + k) (2*n + t) := by
  induction n generalizing ω f with
  | zero => simpa [dispatch, takeBits, shiftBits_zero_eq] using h
  | succ n ih =>
    have e : takeBits ω (n+1) = ω 0 :: takeBits (shiftBits 1 ω) n := by
      simp [takeBits, List.ofFn_succ, shiftBits, Nat.add_comm]
    rw [e, Nat.add_comm n 1, ← shiftBits_add_eq] at h
    have g := ih (fun l => f (ω 0 :: l)) (shiftBits 1 ω) h
    rw [dispatch, show n+1+k = 1+(n+k) by omega, show 2*(n+1)+t = 1+(2*n+t+1) by omega]
    apply RReach.draw_branch
    cases he : ω 0 <;> simp [he] at g ⊢ <;> exact g

def header (rs : List (Ready m)) := fieldLen rs.length
def pick (rs : List (Ready m)) (ω : Stream) := rs[ofBits (takeBits ω (header rs))]?
def pad (x : Stack) : Option (Ready m) → Stack
  | none => x
  | some r => scan diffMode x r.marks

/-- The default branch consumes the whole payload and always rejects. -/
def body (x : Stack) (a : Option (Ready m)) (v : Stream) : Option (Fin m → ℕ) :=
  match a with
  | none => none
  | some r => if zeros (pad x (some r)) v then
      r.sample.result (shiftBits (pad x (some r)).length v) else none

def draws (x : Stack) (a : Option (Ready m)) (v : Stream) : ℕ :=
  match a with
  | none => x.length
  | some r => (pad x (some r)).length + r.sample.used (shiftBits (pad x (some r)).length v)

theorem split_prefix (ω : Stream) (i j : ℕ) :
    (takeBits ω (i+j)).take i = takeBits ω i ∧
    (takeBits ω (i+j)).drop i = takeBits (shiftBits i ω) j := by
  rw [takeBits_add]
  exact ⟨List.take_left' (by simp [takeBits]), List.drop_left' (by simp [takeBits])⟩

theorem pick_le {rs : List (Ready m)} {ω : Stream} {r : Ready m}
    (h : pick rs ω = some r) : boxLen r.box ≤ (longest rs).length := by
  rw [longest_length]
  exact boxLen_le_payloadLen (List.mem_map_of_mem (List.mem_of_getElem? h))

theorem pad_length (x : Stack) (r : Ready m) :
    (pad x (some r)).length = x.length - boxLen r.box := by
  rw [pad, (scan_spec _ _).2.1, Ready.marks_length]

theorem body_spec (x : Stack) (r : Ready m) (h : boxLen r.box ≤ x.length) (v : Stream) :
    body x (some r) v = decodeBox r.box x.length (takeBits v x.length) := by
  have eq : (takeBits v x.length).take (x.length - boxLen r.box) =
      takeBits v (x.length - boxLen r.box) ∧
      (takeBits v x.length).drop (x.length - boxLen r.box) =
        takeBits (shiftBits (x.length - boxLen r.box) v) (boxLen r.box) := by
    simpa only [Nat.sub_add_cancel h] using split_prefix v (x.length - boxLen r.box) (boxLen r.box)
  simp only [body, zeros_spec, pad_length, (r.sample_spec _).2]
  simp only [decode, headerLen, List.length_singleton, fieldLen_one, List.take_zero, ofBits,
    List.getElem?_cons_zero, List.drop_zero, payloadLen, List.map_singleton, List.foldr_cons,
    List.foldr_nil, Nat.max_zero, decodeBox, Nat.sub_self, List.replicate_zero, true_and,
    eq.1, eq.2]
  by_cases hz : takeBits v (x.length - boxLen r.box) = List.replicate (x.length - boxLen r.box) false <;> simp [hz]

theorem family_spec (rs : List (Ready m)) (ω : Stream) :
    header rs + draws (longest rs) (pick rs ω) (shiftBits (header rs) ω) =
      wordLen (rs.map Ready.box) ∧
    body (longest rs) (pick rs ω) (shiftBits (header rs) ω) =
      decode (rs.map Ready.box) (takeBits ω (wordLen (rs.map Ready.box))) := by
  have hh : headerLen (rs.map Ready.box) = header rs := by simp [headerLen, header]
  rw [wordLen, hh, ← longest_length, decode, ← longest_length, hh, (split_prefix _ _ _).1,
    (split_prefix _ _ _).2, List.getElem?_map]
  unfold pick
  cases h : rs[ofBits (takeBits ω (header rs))]? with
  | none => exact ⟨rfl, rfl⟩
  | some r =>
    have hl := pick_le (rs := rs) (ω := ω) h
    refine ⟨?_, body_spec _ _ hl _⟩
    rw [draws, (r.sample_spec _).1, pad_length, Nat.sub_add_cancel hl]

/-- Retain a copy of each unary length for the selected subtraction.
Each merge reads two stacks once. -/
def setupTime : List (Ready m) → ℕ
  | [] => 1
  | r :: rs => r.work + 4 * r.marks.length + 1 + setupTime rs +
      scanTime r.marks (longest rs)

def branchTime (x : Stack) (v : Stream) : Option (Ready m) → ℕ
  | none => drawTime x + 1
  | some r => scanTime x r.marks + drawTime (pad x (some r)) +
      r.sample.cost (shiftBits (pad x (some r)).length v) + 1

def time (rs : List (Ready m)) (ω : Stream) :=
  setupTime rs + 2 * header rs +
    branchTime (longest rs) (shiftBits (header rs) ω) (pick rs ω)

theorem time_congr (rs : List (Ready m)) (ω ω' : Stream)
    (h : ∀ i < wordLen (rs.map Ready.box), ω i = ω' i) : time rs ω' = time rs ω := by
  have e : wordLen (rs.map Ready.box) = header rs + (longest rs).length := by
    simp [wordLen, headerLen, header, longest_length]
  rw [e] at h
  have hp : pick rs ω' = pick rs ω := by
    unfold pick
    rw [Trial.takeBits_congr (ω := ω') (ω' := ω) (q := header rs)
      (fun i hi => (h i (by omega)).symm)]
  unfold time
  rw [hp]
  cases ha : pick rs ω with
  | none => rfl
  | some r =>
    have hl := pick_le ha
    simp only [branchTime, pad_length, shiftBits_add_eq]
    congr 3
    refine (r.sample.determined _ _ ?_).2.2
    intro i hi
    rw [(r.sample_spec _).1] at hi
    unfold shiftBits; apply h
    omega

/-- Fixed-word trial. Bad padding still runs the selected program, with
its success bit masked off. An unused header discards the payload. -/
def sampler (rs : List (Ready m)) : Trial (Fin m → ℕ) where
  result ω := body (longest rs) (pick rs ω) (shiftBits (header rs) ω)
  used ω := header rs + draws (longest rs) (pick rs ω) (shiftBits (header rs) ω)
  cost := time rs
  determined ω ω' h := by
    rw [(family_spec rs ω).1] at h
    rw [(family_spec rs ω').2, (family_spec rs ω).2, (family_spec rs ω').1,
      (family_spec rs ω).1, Trial.takeBits_congr h]
    exact ⟨rfl, rfl, time_congr rs ω ω' h⟩

theorem sampler_spec (rs : List (Ready m)) (ω : Stream) :
    (sampler rs).used ω = wordLen (rs.map Ready.box) ∧
    (sampler rs).result ω = decode (rs.map Ready.box) (takeBits ω (wordLen (rs.map Ready.box))) :=
  family_spec rs ω

/-- A bound computed entirely from the fixed branch codes. -/
def factor : List (Code m) → ℕ
  | [] => 1
  | c :: cs => 12 * (Ready.weight c + factor cs + 1)

theorem setup_bound (rs : List (Ready m)) (n : ℕ) (hn : 1 ≤ n)
    (hs : ∀ r ∈ rs, r.cs.length ≤ n) :
    setupTime rs ≤ factor (rs.map Ready.code) * n ∧
    (longest rs).length ≤ factor (rs.map Ready.code) * n ∧
    ∀ r ∈ rs, Ready.weight r.code * n ≤ factor (rs.map Ready.code) * n := by
  induction rs with
  | nil => simp [factor, setupTime, longest, hn]
  | cons r rs ih =>
    obtain ⟨ht, hl, hw⟩ := ih (fun s h => hs s (by simp [h]))
    have hb := (r.bounds (fun _ => false)).1.trans
      (Nat.mul_le_mul_left _ (hs r (by simp)))
    simp only [setupTime, longest, (scan_spec _ _).2.2, (scan_spec _ _).1,
      List.map_cons, factor, Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    refine ⟨by omega, by omega, ?_⟩
    intro s h
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := hw s h
      omega

theorem sampler_cost_le (codes : List (Code m)) :
    ∃ C, ∀ (rs : List (Ready m)), rs.map Ready.code = codes →
      ∀ n, 1 ≤ n → (∀ r ∈ rs, r.cs.length ≤ n) → ∀ ω, (sampler rs).cost ω ≤ C * n := by
  refine ⟨12 * factor codes + 2 * fieldLen codes.length + 6, ?_⟩
  intro rs he n hn hs ω
  subst codes
  obtain ⟨ht, hl, hw⟩ := setup_bound rs n hn hs
  have hh := Nat.mul_le_mul_left (2 * header rs) hn
  change time rs ω ≤ _
  rw [time, List.length_map, ← show header rs = fieldLen rs.length from rfl,
      Nat.add_mul, Nat.add_mul, Nat.mul_assoc 12]
  cases ha : pick rs ω with
  | none => rw [branchTime, drawTime_eq]; omega
  | some r =>
    have hm : r ∈ rs := List.mem_of_getElem? ha
    have hb := (r.bounds (shiftBits (pad (longest rs) (some r)).length
      (shiftBits (header rs) ω))).2
    have hu := (Nat.mul_le_mul_left (Ready.weight r.code) (hs r hm)).trans (hw r hm)
    have hp := pick_le ha
    rw [branchTime, drawTime_eq, (scan_spec _ _).2.2, Ready.marks_length, max_eq_left hp]
    have hd := pad_length (longest rs) r
    omega

/-- Original stacks plus one fresh bit per charged step. A bit program
can increase its footprint by at most one per step (Visits.space_le),
and each unary iteration allocates at most one mark. -/
def spaceBudget (rs : List (Ready m)) (ω : Stream) :=
  (rs.map fun r => (rest r.cs []).length).sum + (sampler rs).cost ω

theorem spaceBudget_le (codes : List (Code m)) :
    ∃ C, ∀ (rs : List (Ready m)), rs.map Ready.code = codes →
      ∀ n, 1 ≤ n → (∀ r ∈ rs, r.cs.length ≤ n) → ∀ ω, spaceBudget rs ω ≤ C * n := by
  obtain ⟨K, hk⟩ := sampler_cost_le codes
  refine ⟨(codes.map Code.w).sum + K, ?_⟩
  intro rs he n hn hs ω
  rw [spaceBudget, Nat.add_mul]
  refine Nat.add_le_add ?_ (hk rs he n hn hs ω)
  rw [← he]
  clear he
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, length_rest, List.length_nil,
      Nat.add_zero]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hs r (by simp)))
      (by simpa only [length_rest, List.length_nil, Nat.add_zero] using ih (fun s h => hs s (by simp [h])))

theorem header_eq_of_map_code {rs : List (Ready m)} {codes : List (Code m)}
    (h : rs.map Ready.code = codes) : header rs = fieldLen codes.length := by
  rw [header, ← h, List.length_map]

theorem pick_code_eq {rs : List (Ready m)} {codes : List (Code m)}
    (h : rs.map Ready.code = codes) (ω : Stream) :
    (pick rs ω).map Ready.code = codes[ofBits (takeBits ω (fieldLen codes.length))]? := by
  rw [pick, header_eq_of_map_code h, ← h, List.getElem?_map]

theorem trial_visit_le (r : Ready m) (ω : Stream) {v : Tape}
    (h : Visits r.code.prog.prog ⟨rest r.cs [], [], false⟩ ω
      ⟨rest (r.code.prog.out r.cs ω) [], [], r.code.prog.bit r.cs ω⟩
      (r.sample.used ω) (r.code.prog.time r.cs ω) v) :
    v.space ≤ (r.code.w + r.code.K) * r.cs.length := by
  rw [Nat.add_mul]
  have hv := h.space_le
  simp only [Tape.space, length_rest, List.length_nil, Nat.add_zero] at hv
  exact hv.trans (Nat.add_le_add_left (r.code.bound r.cs ω r.marked).1 _)

end Family

end LinearFiber.TrialCost

/-! ## Boundary examples -/

namespace LinearFiber.TrialCost.Examples
open LinearFiber.Cost LinearFiber.Arithmetic LinearFiber.TrialCost

-- The bit length of `5 = 101₂` is three, in unary.
example : sor false [true, false, true, false] = [true, true, true, false] := by decide
-- A width of one has the empty field; widths `5` and `4` have fields of three and two bits.
example : maskOf 4 1 = [false, false, false, false] := by decide
example : maskOf 4 5 = [true, true, true, false] := by decide
example : maskOf 4 4 = [true, true, false, false] := by decide

-- Drawing under a mask of two cells (given last cell first): the first bit read lands in the
-- higher cell, so the field is read most significant bit first.
example :
    (dfill (w := 2) 1 0 ([![false, false], ![false, true], ![false, true]] : List (Cell 2))
      (fun i => decide (i = 0))).map (· 0) = [false, true, false] := by decide

/-- A box with one coordinate of width `3` and recovery `x = y`. -/
def F₁ : Shape 1 1 := ⟨!![1], 1, by decide⟩
def B₁ : BoxData 1 1 := ⟨![3], by decide, ![0]⟩

-- Two field bits; `10₂ = 2` is accepted, `11₂ = 3` is outside the side.
example : Padding.wordLen [(F₁.box B₁).toBox] = 2 := by decide
example : Padding.decode [(F₁.box B₁).toBox] [true, false] = some ![2] := by decide
example : Padding.decode [(F₁.box B₁).toBox] [true, true] = none := by decide

/-- A point: no coordinates, output `7`. -/
def F₀ : Shape 0 1 := ⟨0, 1, by decide⟩
def B₀ : BoxData 0 1 := ⟨Fin.elim0, fun j => j.elim0, ![7]⟩

-- No bits are read and the point is returned.
example : Padding.wordLen [(F₀.box B₀).toBox] = 0 := by decide
example : Padding.decode [(F₀.box B₀).toBox] [] = some ![7] := by decide

/-- Integrality: `x = (1 + y) / 2` with `y < 4`; odd numerators are rejected. -/
def F₂ : Shape 1 1 := ⟨!![1], 2, by decide⟩
def B₂ : BoxData 1 1 := ⟨![4], by decide, ![1]⟩

example : Padding.decode [(F₂.box B₂).toBox] [false, true] = some ![1] := by decide
example : Padding.decode [(F₂.box B₂).toBox] [true, false] = none := by decide

/-- Nine tracks for one coordinate and one output. -/
def Λ₁ : Layout 9 1 1 where
  idx
    | .wid _ => 1 | .off _ => 2 | .dec _ => 3 | .mask _ => 4 | .field _ => 5
    | .num _ => 6 | .out _ => 7 | .tmp => 8
  inj a b h := by
    cases a <;> cases b <;> simp_all <;> exact Subsingleton.elim _ _
  ne_zero s := by cases s <;> simp

/-- A cell with given bits on the mark track and on track `1`. -/
def cell₁ (b₀ b₁ : Bool) : Cell 9 := fun t => if t = 0 then b₀ else if t = 1 then b₁ else false

/-- The tape of four cells for `B₁`: the mark, the width `3 = 0011₂` and the offset `0`. -/
def cs₁ : List (Cell 9) := [cell₁ true true, cell₁ false true, cell₁ false false, cell₁ false false]

theorem marked_cs₁ : Marked cs₁ := ⟨_, _, rfl, rfl, by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> rfl⟩

theorem fits₁ : Fits F₁ B₁ cs₁.length := by unfold Fits; decide
theorem enc₁ : Encodes Λ₁ B₁ cs₁ := ⟨marked_cs₁, by decide, by decide⟩

-- The whole machine on this tape: the stream `1, 0, …` gives the word `10₂`, the point `2`, after
-- reading two bits; the stream `1, 1, …` is rejected after the same two bits.
example : (trialOf Λ₁ F₁ marked_cs₁).result (fun i => decide (i = 0)) = some ![2] := by decide
example : (trialOf Λ₁ F₁ marked_cs₁).used (fun i => decide (i = 0)) = 2 := by decide
example : (trialOf Λ₁ F₁ marked_cs₁).result (fun i => decide (i < 2)) = none := by decide

-- A width-one branch needs two padding bits alongside the width-three branch.
def shortData : BoxData 1 1 := ⟨![1], by decide, ![0]⟩
def shortTape : List (Cell 9) :=
  [cell₁ true true, cell₁ false false, cell₁ false false, cell₁ false false]

theorem shortEnc : Encodes Λ₁ shortData shortTape :=
  ⟨⟨_, _, rfl, rfl, by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> rfl⟩, by decide, by decide⟩

theorem shortFits : Fits F₁ shortData shortTape.length := by unfold Fits; decide

def branches {k : ℕ} (hk : RLinTime (trial Λ₁ F₁) k) : List (Family.Ready 1) :=
  [Family.Ready.ofTrial Λ₁ F₁ k hk cs₁ B₁ enc₁ fits₁,
   Family.Ready.ofTrial Λ₁ F₁ k hk shortTape shortData shortEnc shortFits]

theorem boxes_branches {k} (hk : RLinTime (trial Λ₁ F₁) k) :
    (branches hk).map Family.Ready.box = [(F₁.box B₁).toBox, (F₁.box shortData).toBox] := rfl

example {k} (hk : RLinTime (trial Λ₁ F₁) k) :
    (Family.sampler (branches hk)).result (fun i => decide (i = 0)) = some ![0] := by
  rw [(Family.sampler_spec _ _).2]
  rw [boxes_branches]
  decide

example {k} (hk : RLinTime (trial Λ₁ F₁) k) :
    (Family.sampler (branches hk)).result (fun i => decide (i < 2)) = none ∧
    (Family.sampler (branches hk)).used (fun i => decide (i < 2)) = 3 := by
  rw [(Family.sampler_spec _ _).2, (Family.sampler_spec _ _).1]
  rw [boxes_branches]
  decide

example {k} (hk : RLinTime (trial Λ₁ F₁) k) :
    (Family.sampler (branches hk ++ (branches hk).take 1)).result (fun _ => true) = none := by
  rw [(Family.sampler_spec _ _).2]
  rw [List.map_append, List.map_take, boxes_branches]
  decide

end LinearFiber.TrialCost.Examples
