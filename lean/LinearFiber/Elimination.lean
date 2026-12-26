module

public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Ring.Int

/-!
# Effective Presburger elimination

Variables use de Bruijn indices. For a witness nearest zero, moving one
common period towards zero either crosses zero or changes an inequality.
In the latter case the linear form at the witness is within one stride of
zero. Enumerate those offsets and test every bound at the resulting rational
candidate, clearing denominators and requiring integrality.
-/

@[expose] public section
namespace LinearFiber.Elimination

abbrev Env := ℕ → ℤ

def bind (y : ℤ) (x : Env) : Env
  | 0 => y
  | i+1 => x i

inductive Term
  | const (c : ℤ)
  | var (i : ℕ)
  | add (s t : Term)
  | mul (a : ℤ) (t : Term)

namespace Term

def eval (x : Env) : Term → ℤ
  | const c => c
  | var i => x i
  | add s t => eval x s + eval x t
  | mul a t => a * eval x t

def coeff : Term → ℤ
  | const _ => 0
  | var i => if i = 0 then 1 else 0
  | add s t => coeff s + coeff t
  | mul a t => a * coeff t

def rest : Term → Term
  | const c => const c
  | var 0 => const 0
  | var (i+1) => var i
  | add s t => add (rest s) (rest t)
  | mul a t => mul a (rest t)

theorem split_eval (x : Env) (y : ℤ) (t : Term) :
    eval (bind y x) t = t.coeff * y + eval x t.rest := by
  induction t with
  | var i => cases i <;> simp [eval, bind, coeff, rest]
  | const => simp [eval, coeff, rest]
  | add | mul => simp_all [eval, coeff, rest]; ring

def clear (a : ℤ) (u t : Term) : Term :=
  add (mul (a * t.coeff) u) (mul (a*a) t.rest)

theorem clear_eval (x : Env) (y a : ℤ) (u t : Term) (h : eval x u = a*y) :
    eval x (clear a u t) = a*a * eval (bind y x) t := by
  rw [split_eval]
  simp only [clear, eval, h]
  ring

end Term

inductive QF
  | le (t : Term)
  | dvd (m : ℤ) (pos : 0 < m) (t : Term)
  | neg (p : QF)
  | conj (p q : QF)

namespace QF

def Holds (x : Env) : QF → Prop
  | le t => t.eval x ≤ 0
  | dvd m _ t => m ∣ t.eval x
  | neg p => ¬ Holds x p
  | conj p q => Holds x p ∧ Holds x q

def subst (a : ℤ) (ha : a ≠ 0) (u : Term) : QF → QF
  | le t => le (Term.clear a u t)
  | dvd m hm t => dvd (a*a*m) (mul_pos (mul_self_pos.mpr ha) hm) (Term.clear a u t)
  | neg p => neg (subst a ha u p)
  | conj p q => conj (subst a ha u p) (subst a ha u q)

theorem subst_spec (p : QF) (x : Env) (y a : ℤ) (ha : a ≠ 0) (u : Term)
    (h : u.eval x = a*y) :
    Holds x (subst a ha u p) ↔ Holds (bind y x) p := by
  have hp : 0 < a*a := mul_self_pos.mpr ha
  induction p with
  | le t =>
    simp only [subst, Holds, Term.clear_eval x y a u t h]
    simpa using (mul_le_mul_iff_right₀ hp (b := t.eval (bind y x)) (c := 0))
  | dvd m hm t =>
    simp only [subst, Holds, Term.clear_eval x y a u t h, Int.mul_dvd_mul_iff_left hp.ne']
  | _ => simp_all [subst, Holds]

/-- Test the candidate y = u/a. Zero coefficients give no candidate. -/
def test (p : QF) (a : ℤ) (u : Term) : QF :=
  if ha : a = 0 then le (.const 1)
  else conj (dvd a.natAbs (by omega) u) (subst a ha u p)

theorem test_spec (p : QF) (x : Env) (a : ℤ) (u : Term) :
    Holds x (test p a u) ↔ a ≠ 0 ∧ ∃ y, u.eval x = a*y ∧ Holds (bind y x) p := by
  unfold test
  split
  · simp [*, Holds, Term.eval]
  · rename_i ha
    simp only [Holds, Int.natAbs_dvd, ha, ne_eq, not_false_eq_true, true_and]
    constructor
    · rintro ⟨⟨y, h⟩, g⟩
      exact ⟨y, h, (subst_spec p x y a ha u h).mp g⟩
    · rintro ⟨y, h, g⟩
      exact ⟨⟨y, h⟩, (subst_spec p x y a ha u h).mpr g⟩

def period : QF → ℤ
  | le _ => 1
  | dvd m _ _ => m
  | neg p => period p
  | conj p q => period p * period q

theorem period_pos (p : QF) : 0 < p.period := by
  induction p with
  | le => exact Int.one_pos
  | dvd _ h => exact h
  | neg _ h => exact h
  | conj _ _ h g => exact mul_pos h g

def bounds : QF → List Term
  | le t => [t]
  | dvd .. => []
  | neg p => bounds p
  | conj p q => bounds p ++ bounds q

theorem stable (p : QF) (x : Env) (y z : ℤ) (h : p.period ∣ y-z)
    (e : ∀ t ∈ p.bounds, t.eval (bind y x) ≤ 0 ↔ t.eval (bind z x) ≤ 0) :
    Holds (bind y x) p ↔ Holds (bind z x) p := by
  induction p with
  | le t => exact e t (by simp [bounds])
  | dvd m hm t =>
    have d : m ∣ t.eval (bind y x) - t.eval (bind z x) := by
      rw [Term.split_eval, Term.split_eval x z, add_sub_add_right_eq_sub, ← mul_sub]
      exact dvd_mul_of_dvd_right h _
    exact ⟨fun g => by simpa [Holds] using Int.dvd_sub (show m ∣ t.eval (bind y x) from g) d,
      fun g => by simpa [Holds] using Int.dvd_add d (show m ∣ t.eval (bind z x) from g)⟩
  | neg _ ih => exact not_congr (ih h e)
  | conj p q ih j =>
    simp only [bounds, List.mem_append] at e
    exact and_congr (ih (dvd_trans (dvd_mul_right _ _) h) fun t ht => e t (.inl ht))
      (j (dvd_trans (dvd_mul_left _ _) h) fun t ht => e t (.inr ht))

def anyOf {α : Type} (f : α → QF) : List α → QF
  | [] => le (.const 1)
  | a :: l => neg (conj (neg (f a)) (neg (anyOf f l)))

theorem anyOf_spec {α : Type} (x : Env) (f : α → QF) (l : List α) :
    Holds x (anyOf f l) ↔ ∃ a ∈ l, Holds x (f a) := by
  classical
  induction l with
  | nil => simp [anyOf, Holds, Term.eval]
  | cons a l ih =>
    simp only [anyOf, Holds, ih, List.mem_cons]
    grind

def offsets (d : ℤ) : List ℤ :=
  (List.range (2*d.natAbs+1)).map fun i : ℕ => (i : ℤ) - d.natAbs

theorem mem_offsets {d v : ℤ} (h : v.natAbs ≤ d.natAbs) : v ∈ offsets d := by
  unfold offsets
  apply List.mem_map.mpr
  exact ⟨(v + d.natAbs).toNat, List.mem_range.mpr (by omega), by omega⟩

def eliminate (p : QF) : QF :=
  anyOf (fun t : Term =>
    anyOf (fun r => test p t.coeff (.add (.const r) (.mul (-1) t.rest)))
      (offsets (t.coeff * p.period))) (.var 0 :: p.bounds)

theorem candidate (p : QF) (x : Env) (y : ℤ) (hy : Holds (bind y x) p)
    (t : Term) (ht : t ∈ (Term.var 0 :: p.bounds)) (ha : t.coeff ≠ 0)
    (hv : (t.eval (bind y x)).natAbs ≤ (t.coeff * p.period).natAbs) :
    Holds x p.eliminate := by
  unfold eliminate
  rw [anyOf_spec]
  refine ⟨t, ht, (anyOf_spec ..).mpr ⟨_, mem_offsets hv, (test_spec ..).mpr
    ⟨ha, y, ?_, hy⟩⟩⟩
  simp only [Term.eval, Term.split_eval x y]
  ring

theorem crossing (p : QF) (x : Env) (y z : ℤ) (hy : Holds (bind y x) p)
    (hz : ¬ Holds (bind z x) p) (step : y-z = p.period ∨ y-z = -p.period) :
    Holds x p.eliminate := by
  have hd : p.period ∣ y-z := by rcases step with h|h <;> simp [h]
  by_contra no
  apply hz
  apply (stable p x y z hd ?_).mp hy
  intro t ht
  by_contra bad
  have diff : t.eval (bind y x) - t.eval (bind z x) = t.coeff * (y-z) := by
    rw [Term.split_eval, Term.split_eval x z]
    ring
  apply no
  apply candidate p x y hy t (List.mem_cons_of_mem _ ht)
  · intro h
    rw [h, zero_mul] at diff
    omega
  · rcases step with h|h <;> rw [h] at diff
    · omega
    · rw [mul_neg] at diff
      omega

theorem eliminate_spec (p : QF) (x : Env) :
    Holds x p.eliminate ↔ ∃ y, Holds (bind y x) p := by
  constructor
  · intro h
    unfold eliminate at h
    obtain ⟨t, _, g⟩ := (anyOf_spec ..).mp h
    obtain ⟨r, _, f⟩ := (anyOf_spec ..).mp g
    obtain ⟨_, y, _, hy⟩ := (test_spec ..).mp f
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    have hp := p.period_pos
    induction y using (measure Int.natAbs).wf.induction with
    | h y ih =>
      by_cases small : y.natAbs ≤ p.period.natAbs
      · apply candidate p x y hy (.var 0) (by simp) (by simp [Term.coeff])
        simpa [Term.eval, bind, Term.coeff] using small
      let z := if 0 ≤ y then y - p.period else y + p.period
      have step : y-z = p.period ∨ y-z = -p.period := by unfold z; split <;> omega
      by_cases hz : Holds (bind z x) p
      · apply ih z _ hz
        change z.natAbs < y.natAbs
        unfold z
        split <;> omega
      · exact crossing p x y z hy hz step

/-- Executable interpretation of the output syntax. -/
def check (x : Env) : QF → Bool
  | le t => decide (t.eval x ≤ 0)
  | dvd m _ t => decide (m ∣ t.eval x)
  | neg p => !(check x p)
  | conj p q => check x p && check x q

theorem check_spec (p : QF) (x : Env) : p.check x = true ↔ p.Holds x := by
  induction p <;> simp_all [check, Holds, Bool.eq_false_iff]

end QF

/-- Atom blocks may use any quantifier-free combination. -/
inductive Formula
  | atom (p : QF)
  | neg (p : Formula)
  | conj (p q : Formula)
  | ex (p : Formula)
  | all (p : Formula)

namespace Formula

def Holds (x : Env) : Formula → Prop
  | atom p => p.Holds x
  | neg p => ¬ Holds x p
  | conj p q => Holds x p ∧ Holds x q
  | ex p => ∃ y, Holds (bind y x) p
  | all p => ∀ y, Holds (bind y x) p

def qe : Formula → QF
  | atom p => p
  | neg p => .neg (qe p)
  | conj p q => .conj (qe p) (qe q)
  | ex p => (qe p).eliminate
  | all p => .neg (QF.neg (qe p)).eliminate

theorem qe_spec (p : Formula) (x : Env) : p.qe.Holds x ↔ p.Holds x := by
  induction p generalizing x <;> simp_all [qe, Holds, QF.Holds, QF.eliminate_spec]

example (x : Env) :
    (ex (atom (.dvd 2 (by decide) (.var 0)))).qe.Holds x := by
  rw [qe_spec]
  exact ⟨0, dvd_zero _⟩

example (x : Env) :
    ¬ (all (atom (.le (.var 0)))).qe.Holds x := by
  rw [qe_spec]
  intro h
  exact (by decide : ¬ (1 : ℤ) ≤ 0) (h 1)

theorem decide_spec (p : Formula) (x : Env) : p.qe.check x = true ↔ p.Holds x :=
  (QF.check_spec _ _).trans (qe_spec _ _)

/-- Two opposite bounds encode 2y = x. -/
private def evenInput : Formula :=
  let t := Term.add (.mul 2 (.var 0)) (.mul (-1) (.var 1))
  ex (atom (.conj (.le t) (.le (.mul (-1) t))))

example : evenInput.qe.check (fun _ => -8) = true := by decide
example : evenInput.qe.check (fun _ => 7) = false := by decide
example : (ex (atom (.le (.const 1)))).qe.check (fun _ => 0) = false := by decide

end Formula
end LinearFiber.Elimination
