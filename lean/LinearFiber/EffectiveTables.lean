module

public import LinearFiber.AuxInput
public import LinearFiber.EarlyControl
public import LinearFiber.BaselineBound
public import LinearFiber.DecodedRestart

/-!
# Explicit constants for the one-row decision

For a row `c : Fin m → ℤ` and a natural `n`, write `Rep c n` when `n = ∑ j, c j * x j` for some
`x : Fin m → ℕ`. Fix the first positive coefficient `p = c j₀`. Reducing every coordinate of a
representation modulo `p` and moving the quotients into coordinate `j₀` shows:

* with a negative coefficient too, `Rep c n` iff `p ∣ n - ∑ j, c j * r j` for some `r` in the box
  `[0, p)^m` (`rep_iff_mixed`); a negative multiple of `p` is again represented, since
  `-p = (b - 1) p + p (-b)` for a coefficient `-b < 0`;
* with no negative coefficient, the same with the extra condition `∑ j, c j * r j ≤ n`
  (`rep_iff_nonneg`);
* with no positive coefficient, only `n = 0` (`rep_iff_nonpos`).

`sideFeas c n` evaluates this test by a search over the finite box, whose size `p ^ m` depends on
the row only. It is an ordinary (computable) definition, not a choice. Hence `ePer` and `eThr` are
explicit closed formulas in the row, and above `eThr` membership depends on `n` modulo
`ePer + 1` only (`sideFeas_periodic`, `eff_period_spec`).

The automaton of the one-row decision is rebuilt from these constants (`eStep`, `eOut`) and handed
to `AuxInput.DFA.prog_runs`: `effProg_runs` decides `fiber A b` from the ordinary input with zero
random bits in time `effTime A b ≤ (6 K + 10) * inputLen b`, where `K = effCodeLen A` is the
explicit formula `2 (eThr A + 1)² (ePer A + 1)²`.

Only the binary code of the control state is taken from the finite-type code of `AuxInput.DFA`
(`Fintype.equivFin`), which Lean does not compute; period, threshold, transitions and output table
are computable.
-/

@[expose] public section

open Matrix

namespace LinearFiber.EffectiveTables

open Cost Arithmetic InputEncoding InputConversion AuxInput

/-! ## Representations by one row -/

section Rep

variable {m : ℕ} (c : Fin m → ℤ)

/-- `n` is a nonnegative integer combination of the entries of `c`. -/
def Rep (n : ℤ) : Prop := ∃ x : Fin m → ℕ, ∑ j, c j * (x j : ℤ) = n

variable {c}

theorem rep_add {n n' : ℤ} (h : Rep c n) (h' : Rep c n') : Rep c (n + n') := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h'
  exact ⟨x + y, by simp [mul_add, Finset.sum_add_distrib, hx, hy]⟩

variable (c)

theorem rep_vec (r : Fin m → ℕ) : Rep c (∑ j, c j * (r j : ℤ)) := ⟨r, rfl⟩

theorem rep_gen (j : Fin m) (k : ℕ) : Rep c (k * c j) := by
  refine ⟨Pi.single j k, ?_⟩
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp [mul_comm]

theorem rep_zero : Rep c 0 := ⟨0, by simp⟩

theorem rep_neg_iff (n : ℤ) : Rep (-c) n ↔ Rep c (-n) := by
  constructor
  · rintro ⟨x, hx⟩; exact ⟨x, by simp [← hx, Finset.sum_neg_distrib]⟩
  · rintro ⟨x, hx⟩; exact ⟨x, by simp [Finset.sum_neg_distrib, hx]⟩

/-- Split every coordinate into its residue and quotient modulo `p`. -/
theorem sum_split (x : Fin m → ℕ) (p : ℕ) :
    ∑ j, c j * (x j : ℤ) =
      ∑ j, c j * ((x j % p : ℕ) : ℤ) + p * ∑ j, c j * ((x j / p : ℕ) : ℤ) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← Nat.mod_add_div (x j) p]
  push_cast
  ring

/-- The sum over a box vector. -/
def boxSum {p : ℕ} (r : Fin m → Fin p) : ℤ := ∑ j, c j * ((r j : ℕ) : ℤ)

/-- A box vector plus a multiple of the coefficient `p = c j₀` is represented. -/
theorem rep_of_box {j₀ : Fin m} {p : ℕ} (r : Fin m → Fin p) (X : ℕ) :
    Rep c (boxSum c r + X * c j₀) :=
  rep_add (rep_vec c _) (rep_gen c j₀ X)

/-- The residues of a representation, as a box vector. -/
theorem box_of_rep {p : ℕ} (hp : 0 < p) (x : Fin m → ℕ) :
    ∃ r : Fin m → Fin p, ∑ j, c j * (x j : ℤ) =
      boxSum c r + p * ∑ j, c j * ((x j / p : ℕ) : ℤ) :=
  ⟨fun j => ⟨x j % p, Nat.mod_lt _ hp⟩, sum_split c x p⟩

variable {c}

/-- With a positive coefficient `c j₀` and a negative coefficient `c j₁`. -/
theorem rep_iff_mixed {j₀ j₁ : Fin m} (h₀ : 0 < c j₀) (h₁ : c j₁ < 0) (n : ℤ) :
    Rep c n ↔ ∃ r : Fin m → Fin (c j₀).toNat, c j₀ ∣ n - boxSum c r := by
  have hp : ((c j₀).toNat : ℤ) = c j₀ := Int.toNat_of_nonneg h₀.le
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨r, hr⟩ := box_of_rep c (p := (c j₀).toNat) (by omega) x
    exact ⟨r, ⟨∑ j, c j * ((x j / (c j₀).toNat : ℕ) : ℤ), by rw [hr, hp]; ring⟩⟩
  · rintro ⟨r, Y, hY⟩
    rcases le_or_gt 0 Y with hY0 | hY0
    · have := rep_of_box c (j₀ := j₀) r Y.toNat
      rwa [Int.toNat_of_nonneg hY0, show boxSum c r + Y * c j₀ = n by linarith] at this
    · have e1 : ((-Y * (-c j₁ - 1)).toNat : ℤ) = -Y * (-c j₁ - 1) :=
        Int.toNat_of_nonneg (mul_nonneg (by omega) (by omega))
      have e2 : ((-Y * c j₀).toNat : ℤ) = -Y * c j₀ :=
        Int.toNat_of_nonneg (mul_nonneg (by omega) h₀.le)
      have := rep_add (rep_add (rep_vec c (fun j => (r j : ℕ)))
        (rep_gen c j₀ (-Y * (-c j₁ - 1)).toNat)) (rep_gen c j₁ (-Y * c j₀).toNat)
      rw [e1, e2] at this
      convert this using 1
      simp only [boxSum] at hY
      linear_combination hY

/-- With a positive coefficient `c j₀` and no negative coefficient. -/
theorem rep_iff_nonneg {j₀ : Fin m} (h₀ : 0 < c j₀) (h₁ : ∀ j, 0 ≤ c j) (n : ℤ) :
    Rep c n ↔ ∃ r : Fin m → Fin (c j₀).toNat, boxSum c r ≤ n ∧ c j₀ ∣ n - boxSum c r := by
  have hp : ((c j₀).toNat : ℤ) = c j₀ := Int.toNat_of_nonneg h₀.le
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨r, hr⟩ := box_of_rep c (p := (c j₀).toNat) (by omega) x
    refine ⟨r, ?_, ⟨∑ j, c j * ((x j / (c j₀).toNat : ℕ) : ℤ), by rw [hr, hp]; ring⟩⟩
    rw [hr]
    have : 0 ≤ ∑ j, c j * ((x j / (c j₀).toNat : ℕ) : ℤ) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (h₁ j) (Int.natCast_nonneg _)
    nlinarith
  · rintro ⟨r, hle, Y, hY⟩
    have hY0 : 0 ≤ Y := by
      by_contra hneg
      have : c j₀ * Y < 0 := mul_neg_of_pos_of_neg h₀ (by omega)
      linarith
    have := rep_of_box c (j₀ := j₀) r Y.toNat
    rwa [Int.toNat_of_nonneg hY0, show boxSum c r + Y * c j₀ = n by linarith] at this

/-- Without a positive coefficient only zero among the naturals is represented. -/
theorem rep_iff_nonpos (h : ∀ j, ¬ 0 < c j) (n : ℕ) : Rep c n ↔ n = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    have : ∑ j, c j * (x j : ℤ) ≤ 0 :=
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (not_lt.1 (h j))
        (Int.natCast_nonneg _)
    omega
  · rintro rfl; exact rep_zero c

end Rep

/-! ## The finite test on one side -/

section Side

variable {m : ℕ} (c : Fin m → ℤ)

/-- The first positive coefficient. -/
def firstPos : Option (Fin m) := (List.finRange m).find? fun j => decide (0 < c j)

theorem firstPos_some {j : Fin m} (h : firstPos c = some j) : 0 < c j := by
  simpa using List.find?_some h

theorem firstPos_none (h : firstPos c = none) (j : Fin m) : ¬ 0 < c j := by
  have := List.find?_eq_none.1 h j (List.mem_finRange j)
  simpa using this

/-- The period on one side: the first positive coefficient, or `1` if there is none. -/
def sidePer : ℕ :=
  match firstPos c with
  | none => 1
  | some j => (c j).toNat

/-- Decision of `Rep c n` for a natural `n` by a search over the box `[0, p)^m`. -/
def sideFeas (n : ℕ) : Bool :=
  match firstPos c with
  | none => decide (n = 0)
  | some j =>
    if decide (∃ i, c i < 0) then decide (∃ r : Fin m → Fin (c j).toNat, c j ∣ n - boxSum c r)
    else decide (∃ r : Fin m → Fin (c j).toNat, boxSum c r ≤ n ∧ c j ∣ n - boxSum c r)

theorem sidePer_pos : 0 < sidePer c := by
  unfold sidePer
  cases h : firstPos c with
  | none => exact Nat.one_pos
  | some j => have := firstPos_some c h; simp only; omega

theorem sideFeas_iff (n : ℕ) : sideFeas c n = true ↔ Rep c n := by
  unfold sideFeas
  cases h : firstPos c with
  | none => simp only [decide_eq_true_eq]; exact (rep_iff_nonpos (firstPos_none c h) n).symm
  | some j =>
    have h₀ := firstPos_some c h
    simp only
    by_cases hneg : ∃ i, c i < 0
    · obtain ⟨i, hi⟩ := hneg
      simp only [show decide (∃ i, c i < 0) = true from decide_eq_true ⟨i, hi⟩, ↓reduceIte,
        decide_eq_true_eq]
      exact (rep_iff_mixed h₀ hi n).symm
    · simp only [show decide (∃ i, c i < 0) = false from decide_eq_false hneg,
        Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      push Not at hneg
      exact (rep_iff_nonneg h₀ hneg n).symm

/-- The sum of the absolute values of the entries. -/
def sumAbs : ℕ := ∑ j, (c j).natAbs

theorem sumAbs_neg : sumAbs (-c) = sumAbs c := by simp [sumAbs]

theorem boxSum_le {p : ℕ} (r : Fin m → Fin p) : boxSum c r ≤ (sumAbs c * p : ℕ) := by
  unfold boxSum sumAbs
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : ((r j : ℕ) : ℤ) ≤ p := by exact_mod_cast (r j).isLt.le
  have h2 : (0 : ℤ) ≤ ((r j : ℕ) : ℤ) := Int.natCast_nonneg _
  nlinarith [le_abs_self (c j), abs_nonneg (c j)]

/-- Above `sumAbs c * sidePer c` the test depends only on the residue modulo `sidePer c`. -/
theorem sideFeas_periodic {n n' : ℕ} (hn : sumAbs c * sidePer c < n)
    (hn' : sumAbs c * sidePer c < n') (hmod : n % sidePer c = n' % sidePer c) :
    sideFeas c n = sideFeas c n' := by
  unfold sideFeas
  unfold sidePer at hn hn' hmod
  cases h : firstPos c with
  | none =>
    rw [h] at hn hn'
    simp only at hn hn' ⊢
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]
  | some j =>
    rw [h] at hn hn' hmod
    simp only at hn hn' hmod ⊢
    have h₀ := firstPos_some c h
    have hp : ((c j).toNat : ℤ) = c j := Int.toNat_of_nonneg h₀.le
    have hd : c j ∣ (n' : ℤ) - n := hp ▸ (Nat.modEq_iff_dvd.1 hmod)
    have hdvd : ∀ S : ℤ, c j ∣ (n : ℤ) - S ↔ c j ∣ (n' : ℤ) - S := fun S => by
      rw [show (n' : ℤ) - S = ((n' : ℤ) - n) + (n - S) by ring, dvd_add_right hd]
    have hle : ∀ (r : Fin m → Fin (c j).toNat) (k : ℕ), sumAbs c * (c j).toNat < k →
        boxSum c r ≤ k := fun r k hk => by
      have := boxSum_le c r
      have : ((sumAbs c * (c j).toNat : ℕ) : ℤ) < k := by exact_mod_cast hk
      linarith
    congr 1
    · simp only [decide_eq_decide]
      exact exists_congr fun r => hdvd _
    · simp only [decide_eq_decide]
      exact exists_congr fun r =>
        ⟨fun ⟨_, d⟩ => ⟨hle r n' hn', (hdvd _).1 d⟩, fun ⟨_, d⟩ => ⟨hle r n hn, (hdvd _).2 d⟩⟩

end Side

/-! ## Explicit period and threshold of a one-row matrix -/

section Constants

open Classical

variable {m : ℕ} (A : Matrix (Fin 1) (Fin m) ℤ)

/-- The row seen from the side of sign `s` (`true`: negative right-hand sides). -/
def sideOf (s : Bool) : Fin m → ℤ := if s then -A 0 else A 0

/-- The common period minus one: product of both side periods, minus one. -/
def ePer : ℕ := sidePer (A 0) * sidePer (-A 0) - 1

/-- The threshold. -/
def eThr : ℕ := sumAbs (A 0) * (ePer A + 1) + 1

theorem ePer_succ : ePer A + 1 = sidePer (A 0) * sidePer (-A 0) := by
  have := Nat.mul_pos (sidePer_pos (A 0)) (sidePer_pos (-A 0))
  unfold ePer; omega

theorem sidePer_dvd (s : Bool) : sidePer (sideOf A s) ∣ ePer A + 1 := by
  rw [ePer_succ]
  cases s
  · exact Dvd.intro _ rfl
  · exact Dvd.intro_left _ rfl

theorem sumAbs_sideOf (s : Bool) : sumAbs (sideOf A s) = sumAbs (A 0) := by
  cases s <;> simp [sideOf, sumAbs_neg]

theorem feas_iff_rep (z : ℤ) : Feas A z ↔ Rep (A 0) z := by
  unfold Feas Rep
  exact exists_congr fun x => mem_fiber_one A

/-- The finite test on the side of `s` decides the signed right-hand side. -/
theorem sideFeas_sideOf (s : Bool) (n : ℕ) :
    sideFeas (sideOf A s) n = decide (Feas A (if s then -(n : ℤ) else n)) := by
  rw [Bool.eq_iff_iff, sideFeas_iff, decide_eq_true_eq, feas_iff_rep]
  cases s
  · rfl
  · exact rep_neg_iff (A 0) n

/-- **Explicit period and threshold.** The witnesses of `AuxInput.exists_period` given by closed
formulas in the row. -/
theorem eff_period_spec (s : Bool) (n n' : ℕ) (hn : eThr A ≤ n) (hn' : eThr A ≤ n')
    (hmod : n % (ePer A + 1) = n' % (ePer A + 1)) :
    Feas A (if s then -(n : ℤ) else n) ↔ Feas A (if s then -(n' : ℤ) else n') := by
  rw [← decide_eq_decide, ← sideFeas_sideOf, ← sideFeas_sideOf]
  have hd := sidePer_dvd A s
  have hle : sumAbs (sideOf A s) * sidePer (sideOf A s) < eThr A := by
    rw [sumAbs_sideOf, eThr]
    have := Nat.le_of_dvd (by omega) hd
    have := Nat.mul_le_mul_left (sumAbs (A 0)) this
    omega
  exact sideFeas_periodic _ (by omega) (by omega)
    (by rw [← Nat.mod_mod_of_dvd n hd, ← Nat.mod_mod_of_dvd n' hd, hmod])

theorem exists_period_explicit :
    ∃ P T : ℕ, ∀ s : Bool, ∀ n n' : ℕ, T ≤ n → T ≤ n' → n % (P + 1) = n' % (P + 1) →
      (Feas A (if s then -(n : ℤ) else n) ↔ Feas A (if s then -(n' : ℤ) else n')) :=
  ⟨ePer A, eThr A, eff_period_spec A⟩

/-- Side periods are bounded by the entries. -/
theorem sidePer_le {m : ℕ} (c : Fin m → ℤ) : sidePer c ≤ sumAbs c + 1 := by
  unfold sidePer
  cases h : firstPos c with
  | none => simp
  | some j =>
    simp only
    have : (c j).natAbs ≤ sumAbs c :=
      Finset.single_le_sum (f := fun j => (c j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    omega

theorem ePer_succ_le : ePer A + 1 ≤ (sumAbs (A 0) + 1) ^ 2 := by
  rw [ePer_succ, sq]
  have h1 := sidePer_le (A 0)
  have h2 := sidePer_le (-A 0)
  rw [sumAbs_neg] at h2
  exact Nat.mul_le_mul h1 h2

end Constants

/-! ## The automaton with explicit constants -/

section Automaton

variable (T P : ℕ)

/-- Control state: sign, magnitude capped at `T`, power of two capped at `T`, magnitude and power
of two modulo `P + 1`. -/
abbrev St := Bool × Fin (T + 1) × Fin (T + 1) × Fin (P + 1) × Fin (P + 1)

/-- The state after reading the magnitude bits `l` under sign `s`. -/
def stOf (s : Bool) (l : List Bool) : St T P :=
  (s, ⟨min (uval l) T, by omega⟩, ⟨min (2 ^ l.length) T, by omega⟩,
    ⟨uval l % (P + 1), Nat.mod_lt _ (by omega)⟩,
    ⟨2 ^ l.length % (P + 1), Nat.mod_lt _ (by omega)⟩)

/-- Transition on the next (more significant) magnitude bit. -/
def stStep (q : St T P) (x : Bool) : St T P :=
  (q.1, ⟨min (q.2.1.val + x.toNat * q.2.2.1.val) T, by omega⟩,
    ⟨min (2 * q.2.2.1.val) T, by omega⟩,
    ⟨(q.2.2.2.1.val + x.toNat * q.2.2.2.2.val) % (P + 1), Nat.mod_lt _ (by omega)⟩,
    ⟨2 * q.2.2.2.2.val % (P + 1), Nat.mod_lt _ (by omega)⟩)

theorem stStep_stOf (s : Bool) (l : List Bool) (x : Bool) :
    stStep T P (stOf T P s l) x = stOf T P s (l ++ [x]) := by
  simp only [stStep, stOf, uval_append_singleton, List.length_append, List.length_singleton]
  refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_)
    (Fin.ext ?_))))
  · simp only
    have : 2 ^ l.length ≥ 1 := Nat.one_le_two_pow
    cases x <;> simp; omega
  · simp only [pow_succ]
    omega
  · exact Nat.ModEq.add (Nat.mod_modEq _ _) (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _))
  · simp only [pow_succ]
    exact (Nat.ModEq.mul_left 2 (Nat.mod_modEq _ _)).trans (by rw [Nat.mul_comm])

theorem foldl_stOf (s : Bool) (l pre : List Bool) :
    l.foldl (stStep T P) (stOf T P s pre) = stOf T P s (pre ++ l) := by
  induction l generalizing pre with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, stStep_stOf, ih]
    simp

theorem card_St : Fintype.card (St T P) = 2 * (T + 1) ^ 2 * (P + 1) ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

end Automaton

section OneRow

open Classical

variable {m : ℕ} (A : Matrix (Fin 1) (Fin m) ℤ)

/-- Output table: exact test below the threshold, the residue class at or above it. Computable. -/
def eOut (q : St (eThr A) (ePer A)) : Bool :=
  let n := if q.2.1.val < eThr A then q.2.1.val else eThr A * (ePer A + 1) + q.2.2.2.1.val
  sideFeas (sideOf A q.1) n

theorem eOut_stOf (z : ℤ) :
    eOut A (stOf (eThr A) (ePer A) (decide (z < 0)) (magBits z.natAbs)) =
      decide (Feas A z) := by
  have hz : (if decide (z < 0) then -(z.natAbs : ℤ) else z.natAbs) = z := by
    rcases Int.natAbs_eq z with h | h <;> by_cases hz : z < 0 <;>
      simp only [hz, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> omega
  simp only [eOut, stOf, uval_magBits]
  by_cases hlt : z.natAbs < eThr A
  · rw [min_eq_left hlt.le]
    simp only [hlt, ↓reduceIte]
    rw [sideFeas_sideOf, hz]
  · rw [min_eq_right (by omega)]
    simp only [lt_irrefl, ↓reduceIte]
    have hT : eThr A ≤ eThr A * (ePer A + 1) + z.natAbs % (ePer A + 1) :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.le_add_right _ _)
    have key := eff_period_spec A (decide (z < 0)) _ z.natAbs hT (by omega)
      (by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod])
    rw [hz] at key
    rw [sideFeas_sideOf]
    exact decide_eq_decide.2 key

/-- The fixed program for the one-row matrix `A`, with explicit constants. -/
noncomputable def effProg : Prog :=
  DFA.prog (fun s => stOf (eThr A) (ePer A) s []) (stStep (eThr A) (ePer A)) (eOut A)

/-- The code length of the control, as a formula in the explicit constants. -/
def effCodeLen : ℕ := 2 * (eThr A + 1) ^ 2 * (ePer A + 1) ^ 2

/-- The exact bit time of `effProg A`. -/
def effTime (b : Fin 1 → ℤ) : ℕ := DFA.time (effCodeLen A) (b 0).natAbs.size

/-- The constant of the linear time bound. -/
def effConst : ℕ := 6 * effCodeLen A + 10

/-- **Decision from the ordinary input with explicit constants.** For every right-hand side and
every stream, `effProg A` reads `ordInput b` completely, draws no random bit, and halts with empty
stacks and register `true` exactly when `fiber A b` is nonempty. -/
theorem effProg_runs (b : Fin 1 → ℤ) (ω : Stream) :
    Runs (effProg A) (ordInput b) ω ⟨[], [], decide (fiber A b).Nonempty⟩ 0 (effTime A b) := by
  have h := DFA.prog_runs (fun s => stOf (eThr A) (ePer A) s []) (stStep (eThr A) (ePer A))
    (eOut A) (decide (b 0 < 0)) (magBits (b 0).natAbs) ω
  rw [foldl_stOf, List.nil_append, eOut_stOf, length_magBits, card_St] at h
  rw [ordInput, ordTuple_one, effProg, effTime, effCodeLen, fiber_eq_const]
  exact h

theorem effTime_le (b : Fin 1 → ℤ) : effTime A b ≤ effConst A * inputLen b := by
  rw [effTime, DFA.time, effConst, inputLen_one]
  nlinarith

theorem effProg_linear :
    ∀ b ω, ∃ d, Runs (effProg A) (ordInput b) ω
      ⟨[], [], decide (fiber A b).Nonempty⟩ 0 d ∧ d ≤ effConst A * inputLen b :=
  fun b ω => ⟨_, effProg_runs A b ω, effTime_le A b⟩

/-- The final tape agrees with that of the choice-based `AuxInput.oneProg`. -/
theorem effProg_agrees (b : Fin 1 → ℤ) (ω : Stream) {t : Tape} {n c : ℕ}
    (h : Runs (oneProg A) (ordInput b) ω t n c) :
    Runs (effProg A) (ordInput b) ω t 0 (effTime A b) := by
  obtain ⟨rfl, -, -⟩ := oneProg_unique A h
  exact effProg_runs A b ω

/-- On a nontrivial cone the register classifies the fiber; it equals the bit of the auxiliary
stage on the padded layout. -/
theorem effProg_classify (hc : Cone.fiberTrivial A = false) (b : Fin 1 → ℤ) :
    ClassifiesAs (fiber A b) (if decide (fiber A b).Nonempty then .infinite else .empty) ∧
      decide (fiber A b).Nonempty = (Main.auxStage A).bit (Main.inputTape A b) :=
  ⟨oneProg_classify A hc b, oneProg_bit_eq_auxStage A b⟩

/-- The code length is bounded by a polynomial in the sum of absolute values of the row. -/
theorem effCodeLen_le :
    effCodeLen A ≤ 2 * ((sumAbs (A 0) + 1) ^ 3 + 2) ^ 2 * (sumAbs (A 0) + 1) ^ 4 := by
  have hP := ePer_succ_le A
  have hT : eThr A + 1 ≤ (sumAbs (A 0) + 1) ^ 3 + 2 := by
    unfold eThr
    have := Nat.mul_le_mul_left (sumAbs (A 0)) hP
    have : sumAbs (A 0) * (sumAbs (A 0) + 1) ^ 2 ≤ (sumAbs (A 0) + 1) ^ 3 := by
      rw [pow_succ' _ 2]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega
  unfold effCodeLen
  have h1 := Nat.pow_le_pow_left hT 2
  have h2 := Nat.pow_le_pow_left hP 2
  rw [← pow_mul] at h2
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2

end OneRow

/-! ## Evaluations of the explicit constants -/

/-- Row `(2, 3)`: period `2·1`, threshold `5·2 + 1`. -/
example : ePer !![(2 : ℤ), 3] = 1 ∧ eThr !![(2 : ℤ), 3] = 11 := by decide

example : sideFeas ![(2 : ℤ), 3] 1 = false ∧ sideFeas ![(2 : ℤ), 3] 5 = true := by decide

/-- Row `(2, -3)`: mixed signs, every integer is feasible. -/
example : sideFeas ![(2 : ℤ), -3] 1 = true ∧ sideFeas ![(-2 : ℤ), 3] 1 = true := by decide

/-- Row `(4, 6)`: only even values. -/
example : sideFeas ![(4 : ℤ), 6] 2 = false ∧ sideFeas ![(4 : ℤ), 6] 10 = true := by decide

end LinearFiber.EffectiveTables

/-! ## Reading a directory from the tracks

`directDetails_eq` reconstructs the original list, including its order, from the clipped tags,
residues, threshold tests and length counters. `Registers` gives a computable transition on
those fields. `Output` separates the order of the keys from the computation of each row.

There are two uses of this construction below. `Selection`, `Packing` and `Generation` construct
all the data from the matrix with a specified choice of coefficients and a sorted key order.
`Execution` proves the sampling and cost bounds for those data. `Signature` makes the finite
tables explicit, and `Original` compares the two readers when supplied with the original
parameters. The two different choices of coefficients need not have the same denominators.

`Bounds` gives numerical upper bounds on the widths and costs. `Compact` computes a reached
row as numeric entries, without expanding the full table, empty slots, or program trees.
-/

namespace LinearFiber.EffectiveTables

open LinearFiber.Cost LinearFiber.Arithmetic LinearFiber.TrialCost
open LinearFiber.Fair LinearFiber.Fair.Tape LinearFiber.FairReset
open LinearFiber.Padding LinearFiber.Prefix LinearFiber.Boundary
open LinearFiber.FairIntegration LinearFiber.Bounded LinearFiber.Main
open LinearFiber.Prepare Arithmetic.Transducer EarlyControl EarlyControl.Directory

noncomputable section
variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) [Headroom A]

def clipped (u : Digit A) : ℤ := (u.1.1.val : ℤ) - limit A

theorem clipped_digit (z : ℤ) : clipped A (digit A z) = clampInt (limit A) z := by
  simp only [clipped, digit, basic, clampInt]
  omega

def smallIndex (n : ℕ) : Small A :=
  ⟨min n (Partition.uniformDen A), Nat.lt_succ_of_le (min_le_right ..)⟩

def readGap (u : Digit A) (d r : ℕ) : ℕ :=
  if ∃ t : Small A, 0 < t.val ∧ t.val ≤ r ∧ u.2.1 (smallIndex A d) t = true
  then 1 else 0

theorem readGap_digit (w d r : ℕ) (hd : d ≤ Partition.uniformDen A) (hr : r < d) :
    readGap A (digit A w) d r = gap d w r := by
  have e : (∃ t : Small A, 0 < t.val ∧ t.val ≤ r ∧
      (digit A w).2.1 (smallIndex A d) t = true) ↔ bits d w r < bits d w 0 := by
    rw [loss_iff hr]
    simp only [digit, smallIndex, min_eq_left hd, decide_eq_true_eq]
    constructor
    · rintro ⟨t, h, g, a⟩
      exact ⟨t.val, h, g, a⟩
    · rintro ⟨t, h, g, a⟩
      exact ⟨⟨t, by omega⟩, h, g, a⟩
  have := bits_bounds (w := w) hr
  unfold readGap gap
  split
  · next h => have := e.mp h; omega
  · next h => have := mt e.mpr h; omega

variable {d w : ℕ} [NeZero w]

def trackKeys (F : Shape d m) (U : Fin d → Digit A) (V : Fin m → Digit A) :=
  (Residue.residues F.den (fun i => ((V i).1.2.val : ℤ)) F.linear).filter
    (fun r => ∀ j, r j < (clipped A (U j)).toNat)

theorem trackKeys_eq (F : Shape d m) (X : BoxData d m)
    (hd : F.den ∣ Partition.uniformDen A) :
    trackKeys A F (fun j => digit A (X.width j)) (fun i => digit A (X.offset i)) =
      Normalize.keys (F.box X) := by
  have res : Residue.residues F.den (fun i => ((digit A (X.offset i)).1.2.val : ℤ))
      F.linear = Residue.residues F.den X.offset F.linear := by
    apply Residue.residues_congr _ (fun _ _ => Int.ModEq.refl _)
    intro i
    apply Int.ModEq.of_dvd (show (F.den : ℤ) ∣ Partition.uniformDen A by exact_mod_cast hd)
    have pos : (0 : ℤ) < Partition.uniformDen A := by exact_mod_cast Partition.uniformDen_pos A
    simp only [digit, basic, Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne'), Int.ModEq,
      Int.emod_emod]
  unfold trackKeys
  rw [res]
  ext r
  change r ∈ _ ↔ r ∈ (Residue.residues F.den X.offset F.linear).filter
    (fun v => ∀ j, v j < X.width j)
  rw [Finset.mem_filter, Finset.mem_filter]
  apply and_congr_right
  intro h
  apply forall_congr'
  intro j
  rw [clipped_digit]
  have := Residue.lt_of_mem_residues h j
  have bound := Nat.le_of_dvd (Partition.uniformDen_pos A) hd
  unfold clampInt limit
  omega

def trackBundle (Λ : Layout w d m) (F : Shape d m)
    (U : Fin d → Digit A) (V : Fin m → Digit A) :=
  (trackKeys A F U V).attach.toList.map fun r =>
    ((RStage.cond ((RStage.ofStage (extendBy (extCells F))).seq (boxR Λ F r.val))
      (constR true) (RStage.ofStage (restoreStage (extCells F) (workP Λ) (workP_zero Λ)))).prog,
      ∑ j, readGap A (U j) F.den (r.val j),
      (∑ j, ((U j).2.2 (smallIndex A F.den) false).val) % period A)

theorem trackBundle_eq (Λ : Layout w d m) (F : Shape d m) (X : BoxData d m)
    (hd : F.den ∣ Partition.uniformDen A) :
    trackBundle A Λ F (fun j => digit A (X.width j)) (fun i => digit A (X.offset i)) =
      bundle A Λ F X.width (Normalize.keys (F.box X)) := by
  unfold trackBundle bundle
  rw [trackKeys_eq A F X hd]
  apply List.map_congr_left
  intro r _
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [loss]
    apply Finset.sum_congr rfl
    intro j _
    exact readGap_digit A _ _ _ (Nat.le_of_dvd (Partition.uniformDen_pos A) hd)
      (key_bound (F.box X) r j)
  · simp only [digit, counter, smallIndex, min_eq_left (Nat.le_of_dvd
      (Partition.uniformDen_pos A) hd), Int.toNat_natCast, Bool.toNat_false, Nat.add_zero]
    rw [← Finset.sum_nat_mod]

def trackSlot (u : Fin (WW A) → Digit A) (idx : Fin (Partition.maxBoxCount A))
    (t : ℤ) : Option (List (Prog × ℕ × ℕ)) :=
  if t ≤ 0 then none else
    match (shapeList m)[t.toNat - 1]? with
    | none => none
    | some (S, l) =>
      if hl : ∀ i, i ∈ l then
        some (trackBundle A (slotLayout A idx (slotDim A S l) (slotDim_le A S hl))
          (slotShape A S l hl)
          (fun j => u (Fin.castAdd (trialExtra A) (widT A idx
            ⟨j.val, lt_of_lt_of_le j.isLt (slotDim_le A S hl)⟩)))
          (fun i => u (Fin.castAdd (trialExtra A) (offT A idx i))))
      else none

variable (rhs : Fin k → ℤ)

def tracks (j : Fin (WW A)) := digit A (num j (stdOut A rhs))

theorem trackSlot_eq (idx : Fin (Partition.maxBoxCount A)) (t : ℤ) :
    trackSlot A (tracks A rhs) idx t = slotGroup A rhs idx t := by
  unfold trackSlot slotGroup
  split
  · rfl
  split
  · split <;> first | rfl | grind
  next S l hp =>
    split
    next hl =>
      split
      · grind
      next S2 l2 hp2 =>
        rw [hp] at hp2
        cases hp2
        rw [dite_eq_left hl]
        have hm := List.mem_of_getElem? hp
        obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hm
        obtain ⟨_, hperm, he⟩ := List.mem_map.mp h
        have perm : l.Perm (List.finRange m) := by
          cases he
          exact List.mem_permutations.mp hperm
        have hd : (slotShape A S l hl).den ∣ Partition.uniformDen A :=
          Partition.recovery_den_dvd_uniformDen A S perm hl
        apply congrArg some
        simp only [tracks, stdOut, num_castAdd_map_widenCell]
        refine Eq.trans ?_ (trackBundle_eq A (slotLayout A idx _ (slotDim_le A S hl))
          _ (slotData A rhs idx S l hl) hd)
        apply congrArg (fun U => trackBundle A (slotLayout A idx _ (slotDim_le A S hl)) (slotShape A S l hl) U (fun i => digit A (num (offT A idx i) (postCells A rhs))))
        funext j
        simp only [slotData, Int.toNat_of_nonneg
          (le_trans (by decide : (0 : ℤ) ≤ 1) (one_le_num_widT_postCells A rhs idx _))]
    · split <;> grind

def directDetails (s : Memory A) : List (Prog × ℕ × ℕ) :=
  match s with
  | none => []
  | some u => ((List.finRange (Partition.maxBoxCount A)).filterMap fun i =>
      trackSlot A u i (clipped A (u (tagW A i)))).flatten

theorem directDetails_eq :
    directDetails A (signature A rhs) = (branches A rhs).map (detail A) := by
  have sig : signature A rhs = some (tracks A rhs) := by
    simp only [signature, state, ne_nil_of_marked (marked_stdOut A rhs), ↓reduceIte]
    rfl
  rw [sig, map_groups]
  unfold stdFairBoxes
  rw [List.map_filterMap]
  apply congrArg List.flatten
  apply List.filterMap_congr
  intro i _
  rw [trackSlot_eq, map_slot]
  unfold tracks
  rw [clipped_digit, num_tagW_stdOut]
  generalize num (tagT A i) (prepCells A rhs) = t
  unfold clampInt limit
  by_cases neg : t ≤ 0
  · rw [slotGroup, slotGroup, ite_eq_left (by omega), ite_eq_left neg]
  by_cases high : (shapeList m).length < t
  · rw [slotGroup_high A rhs i (by omega), slotGroup_high A rhs i high]
  congr 1
  omega

open Classical in
def directTag (s : Memory A) :=
  toBits (width A) ((EarlyControl.Directory.entries A).idxOf ((directDetails A s).map Prod.fst))

theorem directTag_eq : directTag A (signature A rhs) = tag A rhs := by
  rw [directTag, directDetails_eq, List.map_map]
  rfl

def directMask (i : ℕ) (s : Memory A) :=
  toBits (maskWidth A) (recoverPad A (directDetails A s) i)

theorem directMask_eq (i : ℕ) : directMask A i (signature A rhs) =
    toBits (maskWidth A) (recoverPad A ((branches A rhs).map (detail A)) i) := by
  rw [directMask, directDetails_eq]

end
end LinearFiber.EffectiveTables

namespace LinearFiber.EffectiveTables
open LinearFiber.Arithmetic Arithmetic.Transducer LinearFiber.Prepare LinearFiber.Main
open EarlyControl EarlyControl.Directory
noncomputable section
variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) [Headroom A]

def nextScaled (u : Digit A) (b : Bool) (d r : Small A) : Bool :=
  decide ((b.toNat : ℤ) + 2 * clipped A u = (d.val : ℤ) + r.val) ||
    (decide (r.val % 2 = b.toNat) && u.2.1 d ⟨r.val / 2, by omega⟩)

theorem nextScaled_eq (z : ℤ) (b : Bool) (d r : Small A) :
    nextScaled A (digit A z) b d r = true ↔ scaled (b.toNat + 2*z) d r := by
  rw [nextScaled, clipped_digit]
  simp only [Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, digit]
  have hb : (b.toNat : ℤ) ≤ 1 := by cases b <;> decide
  unfold clampInt limit
  constructor
  · rintro (h | ⟨h, n, hn⟩)
    · exact ⟨0, by simp only [pow_zero, mul_one]; omega⟩
    · exact ⟨n+1, by rw [pow_succ, ← mul_assoc]; omega⟩
  · rintro ⟨_ | n, h⟩
    · left
      simp only [pow_zero, mul_one] at h
      omega
    · rw [pow_succ, ← mul_assoc] at h
      exact Or.inr ⟨by omega, n, by omega⟩

def nextCounter (u : Digit A) (b : Bool) (d : Small A) (c : Bool) : Fin (period A) :=
  if 0 < d.val ∧ (d.val : ℤ) < clipped A u then
    ⟨((u.2.2 d (b || c)).val + 1) % period A, Nat.mod_lt _ (Nat.succ_pos _)⟩
  else counter A (b.toNat + 2 * clipped A u) d c

theorem nextCounter_eq (z : ℤ) (b : Bool) (d : Small A) (c : Bool) :
    nextCounter A (digit A z) b d c = counter A (b.toNat + 2*z) d c := by
  rw [nextCounter, clipped_digit]
  unfold clampInt limit
  apply Fin.ext
  split
  · exact (counter_step A d b c (by omega) (by omega : (d.val : ℤ) < z)).symm
  · by_cases h : d.val = 0
    · simp [counter, bits, h]
    have hb : (b.toNat : ℤ) ≤ 1 := by cases b <;> decide
    simp only [counter]
    have eq : (b.toNat + 2 * clampInt (limit A) z : ℤ).toNat = (b.toNat + 2*z : ℤ).toNat := by
      unfold clampInt limit
      omega
    unfold clampInt limit at eq
    rw [eq]

def nextDigit (u : Digit A) (b : Bool) : Digit A :=
  (((basic A (b.toNat + 2 * clipped A u)).1,
    (basic A (b.toNat + 2 * (u.1.2.val : ℤ))).2), nextScaled A u b, nextCounter A u b)

theorem nextDigit_eq (z : ℤ) (b : Bool) :
    nextDigit A (digit A z) b = digit A (b.toNat + 2*z) := by
  unfold nextDigit
  rw [clipped_digit]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · apply Fin.ext
    simp only [digit, basic, clampInt]
    cases b <;> simp <;> omega
  · have pos : (0 : ℤ) < Partition.uniformDen A := by exact_mod_cast Partition.uniformDen_pos A
    have h : (((digit A z).1.2.val : ℤ)) ≡ z [ZMOD (Partition.uniformDen A : ℤ)] := by
      simp only [digit, basic, Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne'), Int.ModEq,
        Int.emod_emod]
    apply Fin.ext
    exact congrArg Int.toNat (show _ % _ = _ % _ from
      Int.ModEq.add (Int.ModEq.refl (b.toNat : ℤ)) (h.mul_left 2))
  · funext d r
    apply Bool.eq_iff_iff.mpr
    exact (nextScaled_eq A z b d r).trans (by simp [digit])
  · exact funext fun d => funext fun c => nextCounter_eq A z b d c

end

def scaledTest (z : ℤ) (d r : ℕ) : Bool :=
  decide (∃ n : Fin (z.toNat + 1), z = d * (2 : ℤ)^n.val + r)

theorem scaledTest_eq (z : ℤ) (d r : ℕ) : scaledTest z d r = true ↔ scaled z d r := by
  simp only [scaledTest, decide_eq_true_eq]
  constructor
  · rintro ⟨n, h⟩
    exact ⟨n.val, h⟩
  · rintro ⟨n, h⟩
    by_cases hd : d = 0
    · exact ⟨⟨0, by omega⟩, by simpa [hd] using h⟩
    have hn : (n : ℤ) < 2^n := by exact_mod_cast Nat.lt_two_pow_self
    have he : (2 : ℤ)^n ≤ d * (2 : ℤ)^n :=
      le_mul_of_one_le_left (by positivity) (by omega)
    exact ⟨⟨n, by omega⟩, h⟩

noncomputable section
variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) [Headroom A]

def initialDigit (z : ℤ) : Digit A :=
  (basic A z, fun d r => scaledTest z d r, counter A z)

theorem initialDigit_eq (z : ℤ) : initialDigit A z = digit A z := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext d r
  apply Bool.eq_iff_iff.mpr
  simp [initialDigit, digit, scaledTest_eq]

open LinearFiber.Bounded LinearFiber.FairIntegration LinearFiber.Cost LinearFiber.TrialCost
open LinearFiber.Fair LinearFiber.Fair.Tape LinearFiber.Padding
open LinearFiber.Prefix LinearFiber.Boundary
def directAdvance (s : Memory A) (c : Cell (WW A)) : Memory A :=
  some fun j => match s with
    | none => initialDigit A (-(c j).toNat : ℤ)
    | some u => nextDigit A (u j) (c j)

theorem directAdvance_state (cs : List (Cell (WW A))) (c : Cell (WW A)) :
    directAdvance A (state A cs) c = state A (c :: cs) := by
  cases cs with
  | nil => simp [directAdvance, initialDigit_eq, state, num, track]
  | cons x xs =>
    simp only [state, List.cons_ne_nil, ↓reduceIte, directAdvance, Option.some.injEq]
    funext j
    conv_rhs => rw [num, track, List.map_cons, sval_cons (by simp)]
    exact nextDigit_eq A _ _

variable {S : Type} [Fintype S]

def decodeFinite (fallback : S) (bs : List Bool) : S :=
  if h : ofBits bs < Fintype.card S then (Fintype.equivFin S).symm ⟨_, h⟩ else fallback

theorem decodeFinite_encode (fallback s : S) : decodeFinite fallback (encode s) = s := by
  unfold decodeFinite Directory.encode
  simp only [ofBits_toBits_of_lt (((Fintype.equivFin S) s).isLt.trans_le
    (le_two_pow_fieldLen _)), (Fintype.equivFin S s).isLt, ↓reduceDIte,
    Fin.eta, Equiv.symm_apply_apply]

def directCode (fallback : S) : Arithmetic.Code S where
  len := fieldLen (Fintype.card S)
  enc := encode
  dec := decodeFinite fallback
  length_enc _ := length_toBits _ _
  enc_dec_enc s := congrArg Directory.encode (decodeFinite_encode fallback s)

def directMachine : Transducer (WW A) (Memory A) where
  code := directCode none
  init := none
  step s c := (directAdvance A s c, c)
  step_dec s c := by
    change (directAdvance A (decodeFinite none (encode s)) c, c) = _
    rw [decodeFinite_encode]

theorem directMachine_run (xs ys : List (Cell (WW A))) :
    (directMachine A).run (state A ys) xs = (state A (xs.reverse ++ ys), xs) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [run_cons]
    change (((directMachine A).run (directAdvance A (state A ys) x) xs).1,
      x :: ((directMachine A).run (directAdvance A (state A ys) x) xs).2) = _
    rw [directAdvance_state, ih]
    simp

def directQuery (f : Memory A → Bool) : Stage (WW A) :=
  (directMachine A).leftStage f
    (fun s => congrArg f (decodeFinite_encode none s)) (fun _ _ => rfl)

variable (rhs : Fin k → ℤ)

theorem directQuery_runs (f : Memory A → Bool) (b : Bool) (v : ℕ → Bool) :
    Runs (directQuery A f).prog ⟨left A rhs, [], b⟩ v
      ⟨left A rhs, [], f (signature A rhs)⟩ 0 (passTime A rhs) := by
  have g := directMachine_run A (stdOut A rhs).reverse []
  rw [List.reverse_reverse, List.append_nil] at g
  change (directMachine A).run (directMachine A).init (stdOut A rhs).reverse =
    (signature A rhs, (stdOut A rhs).reverse) at g
  have r := (directQuery A f).runs (marked_stdOut A rhs) [] b v
  simp only [directQuery, Transducer.leftStage, g, List.reverse_reverse] at r
  exact r

theorem directTagBit_runs (i : ℕ) (b : Bool) (v : ℕ → Bool) :
    Runs (directQuery A (fun s => (directTag A s)[i]?.getD false)).prog
      ⟨left A rhs, [], b⟩ v ⟨left A rhs, [], (tag A rhs)[i]?.getD false⟩
      0 (passTime A rhs) := by
  simpa only [directTag_eq] using
    directQuery_runs A rhs (fun s => (directTag A s)[i]?.getD false) b v

theorem directMaskBit_runs (i j : ℕ) (b : Bool) (v : ℕ → Bool) :
    Runs (directQuery A (fun s => (directMask A i s)[j]?.getD false)).prog
      ⟨left A rhs, [], b⟩ v
      ⟨left A rhs, [], (toBits (maskWidth A)
        (recoverPad A ((branches A rhs).map (detail A)) i))[j]?.getD false⟩
      0 (passTime A rhs) := by
  simpa only [directMask_eq] using
    directQuery_runs A rhs (fun s => (directMask A i s)[j]?.getD false) b v

end
end LinearFiber.EffectiveTables

namespace LinearFiber.EffectiveTables
open Arithmetic Arithmetic.Transducer Padding EarlyControl EarlyControl.Directory
open Bounded FairIntegration Main Prepare Cost TrialCost

/-- An explicit numbering, with no enumeration of the inhabitants of a type. -/
structure Numbering (S : Type) where
  count : ℕ
  index : S ≃ Fin count

namespace Numbering
variable {S T : Type}

def fin (n : ℕ) : Numbering (Fin n) := ⟨n, Equiv.refl _⟩
def bool : Numbering Bool := ⟨2, finTwoEquiv.symm⟩

def pair (a : Numbering S) (b : Numbering T) : Numbering (S × T) :=
  ⟨a.count * b.count, (Equiv.prodCongr a.index b.index).trans finProdFinEquiv⟩

def table (a : Numbering S) (b : Numbering T) : Numbering (S → T) :=
  ⟨b.count ^ a.count, (Equiv.arrowCongr a.index b.index).trans finFunctionFinEquiv⟩

def optional (a : Numbering S) : Numbering (Option S) :=
  ⟨a.count + 1, (Equiv.optionCongr a.index).trans (finSuccEquiv _).symm⟩

def write (a : Numbering S) (s : S) := toBits (fieldLen a.count) (a.index s).val

def read (a : Numbering S) (fallback : S) (bs : List Bool) : S :=
  if h : ofBits bs < a.count then a.index.symm ⟨_, h⟩ else fallback

theorem read_write (a : Numbering S) (fallback s : S) :
    a.read fallback (a.write s) = s := by
  unfold read write
  simp only [ofBits_toBits_of_lt ((a.index s).isLt.trans_le (le_two_pow_fieldLen _)),
    (a.index s).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

def code (a : Numbering S) (fallback : S) : Arithmetic.Code S where
  len := fieldLen a.count
  enc := a.write
  dec := a.read fallback
  length_enc _ := length_toBits _ _
  enc_dec_enc s := congrArg a.write (a.read_write fallback s)

theorem code_roundtrip (a : Numbering S) (fallback s : S) :
    (a.code fallback).dec ((a.code fallback).enc s) = s := a.read_write fallback s

theorem count_eq (a : Numbering S) [Fintype S] : a.count = Fintype.card S := by
  simpa only [Fintype.card_fin] using (Fintype.card_congr a.index).symm

def registers (L D P W : ℕ) :=
  let small := fin (D + 1)
  let basic := pair (fin (2 * L + 1)) (fin D)
  let flags := table small (table small bool)
  let counters := table small (table bool (fin P))
  optional (table (fin W) (pair basic (pair flags counters)))

end Numbering

noncomputable section
variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) [Headroom A]

def memoryNumbering : Numbering (Memory A) :=
  Numbering.registers (limit A) (Partition.uniformDen A) (period A) (WW A)

def numberedMachine : Transducer (WW A) (Memory A) where
  code := (memoryNumbering A).code none
  init := none
  step s c := (directAdvance A s c, c)
  step_dec s c := by
    rw [Numbering.code_roundtrip]

theorem numberedMachine_run (xs ys : List (Cell (WW A))) :
    (numberedMachine A).run (state A ys) xs = (state A (xs.reverse ++ ys), xs) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [run_cons]
    change (((numberedMachine A).run (directAdvance A (state A ys) x) xs).1,
      x :: ((numberedMachine A).run (directAdvance A (state A ys) x) xs).2) = _
    rw [directAdvance_state, ih]
    simp

def numberedQuery (f : Memory A → Bool) : Stage (WW A) :=
  (numberedMachine A).leftStage f
    (fun s => congrArg f ((memoryNumbering A).code_roundtrip none s)) (fun _ _ => rfl)

/-- This expression for the pass time does not mention a machine or its decoder.
The cardinality is the count of the explicit numbering. -/
def Original.probeTime (rhs : Fin k → ℤ) :=
  stageTime (WW A) (fieldLen (Fintype.card (Memory A)) + 1) (stdOut A rhs).length

theorem Original.probeTime_numbered (rhs : Fin k → ℤ) :
    Original.probeTime A rhs =
      stageTime (WW A) (fieldLen (memoryNumbering A).count + 1) (stdOut A rhs).length := by
  rw [Numbering.count_eq]
  rfl

theorem numberedQuery_at (rhs : Fin k → ℤ) (f : Memory A → Bool) (b : Bool) (v : ℕ → Bool) :
    Runs (numberedQuery A f).prog ⟨left A rhs, [], b⟩ v
      ⟨left A rhs, [], f (signature A rhs)⟩ 0 (Original.probeTime A rhs) := by
  have g := numberedMachine_run A (stdOut A rhs).reverse []
  rw [List.reverse_reverse, List.append_nil] at g
  change (numberedMachine A).run (numberedMachine A).init (stdOut A rhs).reverse =
    (signature A rhs, (stdOut A rhs).reverse) at g
  have r := (numberedQuery A f).runs (marked_stdOut A rhs) [] b v
  have len : (numberedMachine A).code.len = fieldLen (Fintype.card (Memory A)) :=
    congrArg fieldLen (memoryNumbering A).count_eq
  simp only [numberedQuery, Transducer.leftStage, g, List.reverse_reverse, len] at r
  exact r

theorem numberedQuery_runs (rhs : Fin k → ℤ) (f : Memory A → Bool) (b : Bool) (v : ℕ → Bool) :
    Runs (numberedQuery A f).prog ⟨left A rhs, [], b⟩ v
      ⟨left A rhs, [], f (signature A rhs)⟩ 0 (passTime A rhs) :=
  numberedQuery_at A rhs f b v

end
end LinearFiber.EffectiveTables

namespace LinearFiber.EffectiveTables
open Arithmetic Arithmetic.Transducer EarlyControl EarlyControl.Directory
open Bounded FairIntegration Main Prepare Cost TrialCost

namespace Registers
variable (L D P W : ℕ)

abbrev Field := (Fin (2 * L + 1) × Fin D) ×
  (Fin (D + 1) → Fin (D + 1) → Bool) × (Fin (D + 1) → Bool → Fin P)

abbrev Bank := Option (Fin W → Field L D P)

def low (z : ℤ) : Fin (2 * L + 1) :=
  ⟨(clampInt L z + L).toNat, by unfold clampInt; omega⟩

def residue (hD : 0 < D) (z : ℤ) : Fin D :=
  ⟨(z % (D : ℤ)).toNat, by
    have := Int.emod_lt_of_pos z (show (0 : ℤ) < D by exact_mod_cast hD)
    omega⟩

def count (hP : 0 < P) (z : ℤ) (d : Fin (D + 1)) (b : Bool) : Fin P :=
  ⟨(((z.toNat + b.toNat - 1 - 0) / d.val).size) % P, Nat.mod_lt _ hP⟩

def start (hD : 0 < D) (hP : 0 < P) (z : ℤ) : Field L D P :=
  ((low L z, residue D hD z), fun d r => scaledTest z d r, count D P hP z)

def step (hD : 0 < D) (hP : 0 < P) (u : Field L D P) (b : Bool) : Field L D P :=
  let x := (u.1.1.val : ℤ) - L
  let y := (b.toNat : ℤ) + 2 * x
  ((low L y, residue D hD (b.toNat + 2 * (u.1.2.val : ℤ))),
    (fun d r => decide (y = (d.val : ℤ) + r.val) ||
      (decide (r.val % 2 = b.toNat) && u.2.1 d ⟨r.val / 2, by omega⟩)),
    fun d c => if 0 < d.val ∧ (d.val : ℤ) < x then
      ⟨((u.2.2 d (b || c)).val + 1) % P, Nat.mod_lt _ hP⟩
    else count D P hP y d c)

def advance (hD : 0 < D) (hP : 0 < P) (s : Bank L D P W) (c : Cell W) :
    Bank L D P W :=
  some fun j => match s with
    | none => start L D P hD hP (-(c j).toNat : ℤ)
    | some u => step L D P hD hP (u j) (c j)

def machine (hD : 0 < D) (hP : 0 < P) : Transducer W (Bank L D P W) where
  code := (Numbering.registers L D P W).code none
  init := none
  step s c := (advance L D P W hD hP s c, c)
  step_dec s c := by rw [Numbering.code_roundtrip]

end Registers

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) [Headroom A]

theorem registers_advance (s : Memory A) (c : Cell (WW A)) :
    Registers.advance (limit A) (Partition.uniformDen A) (period A) (WW A)
      (Partition.uniformDen_pos A) (Nat.succ_pos _) s c = directAdvance A s c := by
  cases s <;> rfl

theorem registers_machine :
    Registers.machine (limit A) (Partition.uniformDen A) (period A) (WW A)
      (Partition.uniformDen_pos A) (Nat.succ_pos _) = numberedMachine A := by
  have e := funext fun s => funext fun c => registers_advance A s c
  unfold Registers.machine numberedMachine
  simp only [e]
  rfl

/-- Compile a read-only pass from four numeric bounds and an output bit function. -/
def Registers.query (L D P W : ℕ) [NeZero W] (hD : 0 < D) (hP : 0 < P)
    (f : Registers.Bank L D P W → Bool) : Stage W :=
  (Registers.machine L D P W hD hP).leftStage f
    (fun s => congrArg f ((Numbering.registers L D P W).code_roundtrip none s))
    (fun _ _ => rfl)

theorem registers_query_at (rhs : Fin k → ℤ) (f : Memory A → Bool) (b : Bool)
    (v : ℕ → Bool) :
    Runs (Registers.query (limit A) (Partition.uniformDen A) (period A) (WW A)
      (Partition.uniformDen_pos A) (Nat.succ_pos _) f).prog
      ⟨left A rhs, [], b⟩ v ⟨left A rhs, [], f (signature A rhs)⟩ 0 (Original.probeTime A rhs) := by
  have h := numberedQuery_at A rhs f b v
  simp only [Registers.query, numberedQuery, Transducer.leftStage] at h ⊢
  rw [← registers_machine A] at h
  exact h

theorem registers_query_runs (rhs : Fin k → ℤ) (f : Memory A → Bool) (b : Bool)
    (v : ℕ → Bool) :
    Runs (Registers.query (limit A) (Partition.uniformDen A) (period A) (WW A)
      (Partition.uniformDen_pos A) (Nat.succ_pos _) f).prog
      ⟨left A rhs, [], b⟩ v ⟨left A rhs, [], f (signature A rhs)⟩ 0 (passTime A rhs) :=
  registers_query_at A rhs f b v

example : (Numbering.registers 0 1 1 1).count = 17 := by decide
example : (Numbering.registers 0 1 1 1).read none
    ((Numbering.registers 0 1 1 1).write none) = none := by decide

end LinearFiber.EffectiveTables

namespace LinearFiber.EffectiveTables
open Cost Padding EarlyControl EarlyControl.Directory

namespace Output

def sameOp : Op → Op → Bool
  | .read, .read | .write, .write | .left, .left | .right, .right | .pop, .pop => true
  | .push a, .push b => a == b
  | _, _ => false

theorem sameOp_iff (a b : Op) : sameOp a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [sameOp]

def sameProg : Prog → Prog → Bool
  | .skip, .skip | .draw, .draw => true
  | .step a, .step b => sameOp a b
  | .seq a b, .seq c d | .branch a b, .branch c d => sameProg a c && sameProg b d
  | .scan a, .scan b => sameProg a b
  | _, _ => false

theorem sameProg_iff (a b : Prog) : sameProg a b = true ↔ a = b := by
  induction a generalizing b <;> cases b <;> simp_all [sameProg, sameOp_iff]

def sameList : List Prog → List Prog → Bool
  | [], [] => true
  | a :: as, b :: bs => sameProg a b && sameList as bs
  | _, _ => false

theorem sameList_iff (a b : List Prog) : sameList a b = true ↔ a = b := by
  induction a generalizing b <;> cases b <;> simp_all [sameList, sameProg_iff]

abbrev Details := List (Prog × ℕ × ℕ)

def directory (xs : List Prog) : ℕ → List (List Prog)
  | 0 => [[]]
  | n+1 => [] :: xs.flatMap fun x => (directory xs n).map (x :: ·)

theorem directory_eq (xs : List Prog) (n : ℕ) : directory xs n = lists xs n := by
  induction n <;> simp_all [directory, lists]

def tagBits (es : List (List Prog)) (xs : Details) :=
  toBits (fieldLen es.length) (es.findIdx fun ys => sameList ys (xs.map Prod.fst))

open Classical in
theorem tagBits_eq (es : List (List Prog)) (xs : Details) :
    tagBits es xs = toBits (fieldLen es.length) (es.idxOf (xs.map Prod.fst)) := by
  have h : (fun ys => sameList ys (xs.map Prod.fst)) =
      (fun ys => ys == xs.map Prod.fst) := by
    funext ys
    apply Bool.eq_iff_iff.mpr
    rw [sameList_iff, beq_iff_eq]
  rw [tagBits, h]
  rfl

def distanceFrom (R : ℕ) (a b : Prog × ℕ × ℕ) :=
  let P := 2 * R + 1
  let x := b.2.2 + a.2.1 + R
  let y := a.2.2 + b.2.1
  (x + P - y % P) % P - R

def maskBits (R : ℕ) (xs : Details) (i : ℕ) :=
  toBits (fieldLen (R + 1)) (match xs[i]? with
    | none => 0
    | some a => (xs.map (distanceFrom R a)).foldr max 0)

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) [Headroom A]

theorem tagBits_direct (s : Memory A) :
    tagBits (directory (catalog A) (capacity A)) (directDetails A s) = directTag A s := by
  rw [directory_eq, tagBits_eq]
  rfl

theorem maskBits_direct (s : Memory A) (i : ℕ) :
    maskBits (radius A) (directDetails A s) i = directMask A i s := by
  unfold directMask maskBits recoverPad
  cases (directDetails A s)[i]? <;> rfl

end Output
end LinearFiber.EffectiveTables

namespace LinearFiber.EffectiveTables.Output
open LinearFiber.Cost LinearFiber.Arithmetic LinearFiber.TrialCost
open LinearFiber.Fair LinearFiber.Fair.Tape LinearFiber.FairReset
open LinearFiber.Padding LinearFiber.Prefix LinearFiber.Boundary
open LinearFiber.FairIntegration LinearFiber.Bounded LinearFiber.Main
open LinearFiber.Prepare Arithmetic.Transducer EarlyControl EarlyControl.Directory

abbrev KeyOrder := ∀ {d : ℕ} (ks : Finset (Fin d → ℕ)), List ↥ks

@[instance_reducible] def keyOrd {d : ℕ} (ks : Finset (Fin d → ℕ)) : LinearOrder ↥ks :=
  LinearOrder.lift' (fun r => List.ofFn r.val)
    (fun _ _ h => Subtype.ext (List.ofFn_injective h))

def sortedKeys : KeyOrder := fun ks =>
  letI : LinearOrder ↥ks := keyOrd ks
  letI : LE ↥ks := (keyOrd ks).toLE
  ks.attach.sort

noncomputable def existingKeys : KeyOrder := fun ks => ks.attach.toList

theorem sortedKeys_perm {d : ℕ} (ks : Finset (Fin d → ℕ)) :
    (sortedKeys ks).Perm (existingKeys ks) := by
  let _ : LinearOrder ↥ks := keyOrd ks
  let _ : LE ↥ks := (keyOrd ks).toLE
  exact Finset.sort_perm_toList ks.attach (· ≤ ·)

variable {w d m : ℕ} [NeZero w] (L D P : ℕ)

def keys (F : Shape d m) (U : Fin d → Registers.Field L D P)
    (V : Fin m → Registers.Field L D P) :=
  (Residue.residues F.den (fun i => ((V i).1.2.val : ℤ)) F.linear).filter
    (fun r => ∀ j, r j < ((↑(U j).1.1.val : ℤ) - L).toNat)

def program (Λ : Layout w d m) (F : Shape d m) (r : Fin d → ℕ) :=
  (RStage.cond ((RStage.ofStage (extendBy (extCells F))).seq (boxR Λ F r))
    (constR true) (RStage.ofStage (restoreStage (extCells F) (workP Λ) (workP_zero Λ)))).prog

def row (Λ : Layout w d m) (F : Shape d m) (U : Fin d → Registers.Field L D P)
    (r : Fin d → ℕ) : Prog × ℕ × ℕ :=
  let n : Fin (D + 1) := ⟨min F.den D, Nat.lt_succ_of_le (min_le_right ..)⟩
  (program Λ F r,
    ∑ j, if ∃ t : Fin (D + 1), 0 < t.val ∧ t.val ≤ r j ∧ (U j).2.1 n t = true
      then 1 else 0,
    (∑ j, ((U j).2.2 n false).val) % P)

def rows (order : KeyOrder) (Λ : Layout w d m) (F : Shape d m)
    (U : Fin d → Registers.Field L D P) (V : Fin m → Registers.Field L D P) : Details :=
  (order (keys L D P F U V)).map fun r => row L D P Λ F U r.val

theorem rows_perm (Λ : Layout w d m) (F : Shape d m)
    (U : Fin d → Registers.Field L D P) (V : Fin m → Registers.Field L D P) :
    (rows L D P sortedKeys Λ F U V).Perm (rows L D P existingKeys Λ F U V) :=
  (sortedKeys_perm (keys L D P F U V)).map _

variable {k : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) [Headroom A]

theorem rows_eq (Λ : Layout w d m) (F : Shape d m) (U : Fin d → Digit A)
    (V : Fin m → Digit A) :
    rows (limit A) (Partition.uniformDen A) (period A) existingKeys Λ F U V =
      trackBundle A Λ F U V := by
  rfl

/-- One fixed shape at a slot, including the indices of its input tracks. -/
structure Template (w m : ℕ) [NeZero w] where
  dim : ℕ
  layout : Layout w dim m
  shape : Shape dim m
  widths : Fin dim → Fin w
  offsets : Fin m → Fin w

structure Slot (w m : ℕ) [NeZero w] where
  tagTrack : Fin w
  shapes : List (Option (Template w m))

def evaluateAt (order : KeyOrder) (u : Fin w → Registers.Field L D P)
    (slot : Slot w m) (t : ℤ) : Details :=
  if t ≤ 0 then [] else
    match slot.shapes[t.toNat - 1]? with
    | some (some e) =>
      rows L D P order e.layout e.shape (fun j => u (e.widths j)) (fun i => u (e.offsets i))
    | _ => []

def evaluate (order : KeyOrder) (u : Fin w → Registers.Field L D P)
    (slot : Slot w m) : Details :=
  evaluateAt L D P order u slot (((u slot.tagTrack).1.1.val : ℤ) - L)

def details (order : KeyOrder) (slots : List (Slot w m)) (s : Registers.Bank L D P w) :
    Details :=
  match s with
  | none => []
  | some u => slots.flatMap (evaluate L D P order u)

theorem evaluate_perm (u : Fin w → Registers.Field L D P) (slot : Slot w m) :
    (evaluate L D P sortedKeys u slot).Perm (evaluate L D P existingKeys u slot) := by
  unfold evaluate evaluateAt
  split
  · exact .refl _
  split
  · exact rows_perm ..
  · exact .refl _

theorem details_perm (slots : List (Slot w m)) (s : Registers.Bank L D P w) :
    (details L D P sortedKeys slots s).Perm (details L D P existingKeys slots s) := by
  cases s with
  | none => exact .refl _
  | some u =>
    unfold details
    induction slots with
    | nil => exact .refl _
    | cons a as ih =>
      simp only [List.flatMap_cons] at ih ⊢
      exact (evaluate_perm L D P u a).append ih

noncomputable def templateOf (idx : Fin (Partition.maxBoxCount A))
    (a : Finset (Fin m) × List (Fin m)) : Option (Template (WW A) m) :=
  if hl : ∀ i, i ∈ a.2 then
    some ⟨slotDim A a.1 a.2, slotLayout A idx _ (slotDim_le A a.1 hl),
      slotShape A a.1 a.2 hl,
      fun j => Fin.castAdd (trialExtra A) (widT A idx
        ⟨j.val, lt_of_lt_of_le j.isLt (slotDim_le A a.1 hl)⟩),
      fun i => Fin.castAdd (trialExtra A) (offT A idx i)⟩
  else none

noncomputable def slotOf (idx : Fin (Partition.maxBoxCount A)) : Slot (WW A) m :=
  ⟨tagW A idx, (shapeList m).map (templateOf A idx)⟩

noncomputable def slotsOf := (List.finRange (Partition.maxBoxCount A)).map (slotOf A)

theorem evaluateAt_eq (u : Fin (WW A) → Digit A) (idx : Fin (Partition.maxBoxCount A)) (t : ℤ) :
    evaluateAt (limit A) (Partition.uniformDen A) (period A) existingKeys u (slotOf A idx) t =
      (trackSlot A u idx t).getD [] := by
  simp only [evaluateAt, slotOf, List.getElem?_map, trackSlot]
  by_cases h : t ≤ 0
  · simp only [h, ↓reduceIte, Option.getD_none]
  simp only [h, ↓reduceIte]
  cases (shapeList m)[t.toNat - 1]? with
  | none => rfl
  | some a =>
    rcases a with ⟨S, l⟩
    simp only [Option.map_some, templateOf]
    by_cases hl : ∀ i, i ∈ l
    · simp only [dite_eq_left hl]; rfl
    · simp only [dite_eq_right hl]; rfl

theorem evaluate_eq (u : Fin (WW A) → Digit A) (idx : Fin (Partition.maxBoxCount A)) :
    evaluate (limit A) (Partition.uniformDen A) (period A) existingKeys u (slotOf A idx) =
      (trackSlot A u idx (clipped A (u (tagW A idx)))).getD [] :=
  evaluateAt_eq A u idx _

theorem details_eq (s : Memory A) :
    details (limit A) (Partition.uniformDen A) (period A) existingKeys (slotsOf A) s =
      directDetails A s := by
  cases s with
  | none => rfl
  | some u =>
    simp only [details, slotsOf, directDetails, List.flatMap_map]
    generalize List.finRange (Partition.maxBoxCount A) = xs
    induction xs with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons, evaluate_eq, ih, List.filterMap_cons]
      cases trackSlot A u i (clipped A (u (tagW A i))) <;> rfl

theorem sortedDetails_perm (rhs : Fin k → ℤ) :
    (details (limit A) (Partition.uniformDen A) (period A) sortedKeys (slotsOf A)
      (signature A rhs)).Perm ((branches A rhs).map (detail A)) := by
  rw [← directDetails_eq, ← details_eq]
  exact details_perm ..


noncomputable def sortedDetails (s : Memory A) :=
  details (limit A) (Partition.uniformDen A) (period A) sortedKeys (slotsOf A) s

theorem lookup_sorted (rhs : Fin k → ℤ) :
    lookup A (tagBits (directory (catalog A) (capacity A)) (sortedDetails A (signature A rhs))) =
      (sortedDetails A (signature A rhs)).map Prod.fst := by
  classical
  have perm : ((sortedDetails A (signature A rhs)).map Prod.fst).Perm
      ((branches A rhs).map code) := by
    have p := (sortedDetails_perm A rhs).map Prod.fst
    rw [List.map_map] at p
    exact p
  have mem : (sortedDetails A (signature A rhs)).map Prod.fst ∈ Directory.entries A := by
    apply mem_lists
    · rw [perm.length_eq, List.length_map]
      exact count A rhs
    · intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hy)
      exact in_catalog A rhs hp
  rw [directory_eq, tagBits_eq]
  have h := List.idxOf_lt_length_iff.mpr mem
  unfold Directory.entries at *
  rw [lookup, Directory.entries, ofBits_toBits_of_lt (h.trans_le (le_two_pow_fieldLen _)),
    List.getElem?_idxOf mem]
  rfl

theorem max_perm {xs ys : List ℕ} (h : xs.Perm ys) :
    xs.foldr max 0 = ys.foldr max 0 := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.foldr_cons, ih]
  | swap a b xs => simp only [List.foldr_cons, max_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem sortedMask (rhs : Fin k → ℤ) (h : Spread A rhs) {i : ℕ} {p : Pair m}
    (hp : p ∈ branches A rhs)
    (hi : (sortedDetails A (signature A rhs))[i]? = some (detail A p)) :
    maskBits (radius A) (sortedDetails A (signature A rhs)) i =
      toBits (maskWidth A) (padLen (rowsOf (branches A rhs)) p.row) := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
  rw [← recoverPad_eq A rhs h hj, recoverPad, List.getElem?_map, hj, maskBits, hi]
  apply congrArg (toBits (maskWidth A))
  exact max_perm ((sortedDetails_perm A rhs).map (distance A (detail A p)))

def programs (e : Template w m) : List Prog :=
  (List.finRange (e.shape.den ^ e.dim)).map fun n =>
    program e.layout e.shape (fun j => (finFunctionFinEquiv.symm n j).val)

def allPrograms (slots : List (Slot w m)) : List Prog :=
  slots.flatMap fun slot => slot.shapes.flatMap fun opt =>
    match opt with
    | none => []
    | some e => programs e

theorem mem_programs (e : Template w m) {p : Prog} (h : p ∈ pool e.layout e.shape) :
    p ∈ programs e := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
  refine List.mem_map.mpr ⟨finFunctionFinEquiv r, List.mem_finRange _, ?_⟩
  rw [Equiv.symm_apply_apply]
  rfl

omit [Headroom A] in
theorem mem_allPrograms {p : Prog} (hp : p ∈ catalog A) : p ∈ allPrograms (slotsOf A) := by
  obtain ⟨idx, hi, h⟩ := List.mem_flatMap.mp hp
  obtain ⟨⟨S,l⟩, ha, h⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨slotOf A idx, List.mem_map.mpr ⟨idx, hi, rfl⟩,
    List.mem_flatMap.mpr ⟨templateOf A idx (S,l), List.mem_map.mpr ⟨(S,l), ha, rfl⟩, ?_⟩⟩
  simp only [templateOf]
  split at h
  next hl =>
    simp only [dite_eq_left hl]
    apply mem_programs
    exact h
  · contradiction

def decodeTag (es : List (List Prog)) (bs : List Bool) :=
  (es[ofBits bs]?).getD []

theorem decodeTag_eq (es : List (List Prog)) (xs : Details) (h : xs.map Prod.fst ∈ es) :
    decodeTag es (tagBits es xs) = xs.map Prod.fst := by
  classical
  have lt := List.idxOf_lt_length_iff.mpr h
  rw [decodeTag, tagBits_eq, ofBits_toBits_of_lt (lt.trans_le (le_two_pow_fieldLen _)),
    List.getElem?_idxOf h]
  rfl

def makeEntries (slots : List (Slot w m)) (cap : ℕ) := directory (allPrograms slots) cap

def makeTag (slots : List (Slot w m)) (cap : ℕ) (s : Registers.Bank L D P w) :=
  tagBits (makeEntries slots cap) (details L D P sortedKeys slots s)

def makeMask (slots : List (Slot w m)) (R i : ℕ) (s : Registers.Bank L D P w) :=
  maskBits R (details L D P sortedKeys slots s) i

theorem decode_makeTag (rhs : Fin k → ℤ) :
    decodeTag (makeEntries (slotsOf A) (capacity A))
      (makeTag (limit A) (Partition.uniformDen A) (period A) (slotsOf A) (capacity A)
        (signature A rhs)) = (sortedDetails A (signature A rhs)).map Prod.fst := by
  have perm : ((sortedDetails A (signature A rhs)).map Prod.fst).Perm
      ((branches A rhs).map code) := by
    have p := (sortedDetails_perm A rhs).map Prod.fst
    rw [List.map_map] at p
    exact p
  apply decodeTag_eq _ (sortedDetails A (signature A rhs))
  rw [makeEntries, directory_eq]
  apply mem_lists
  · rw [perm.length_eq, List.length_map]
    exact count A rhs
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hy)
    exact mem_allPrograms A (in_catalog A rhs hp)

/-- Each emitted program and the padding at the same position describe a common branch. -/
theorem output_row (rhs : Fin k → ℤ) (h : Spread A rhs) (i : ℕ) (q : Prog)
    (hq : (decodeTag (makeEntries (slotsOf A) (capacity A))
      (makeTag (limit A) (Partition.uniformDen A) (period A) (slotsOf A) (capacity A)
        (signature A rhs)))[i]? = some q) :
    ∃ p ∈ branches A rhs, code p = q ∧
      makeMask (limit A) (Partition.uniformDen A) (period A) (slotsOf A) (radius A) i
        (signature A rhs) = toBits (maskWidth A) (padLen (rowsOf (branches A rhs)) p.row) := by
  rw [decode_makeTag, List.getElem?_map] at hq
  cases hi : (sortedDetails A (signature A rhs))[i]? with
  | none => simp [hi] at hq
  | some t =>
    have ht := (sortedDetails_perm A rhs).mem_iff.mp (List.mem_of_getElem? hi)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    refine ⟨p, hp, ?_, sortedMask A rhs h hp hi⟩
    rw [hi, Option.map_some, Option.some.injEq] at hq
    exact hq

def tagPass (slots : List (Slot w m)) (cap : ℕ) (hD : 0 < D) (hP : 0 < P) (j : ℕ) :=
  Registers.query L D P w hD hP fun s => (makeTag L D P slots cap s)[j]?.getD false

def maskPass (slots : List (Slot w m)) (R i : ℕ) (hD : 0 < D) (hP : 0 < P) (j : ℕ) :=
  Registers.query L D P w hD hP fun s => (makeMask L D P slots R i s)[j]?.getD false

theorem tagPass_runs (rhs : Fin k → ℤ) (j : ℕ) (b : Bool) (v : ℕ → Bool) :
    Runs (tagPass (limit A) (Partition.uniformDen A) (period A) (slotsOf A) (capacity A)
        (Partition.uniformDen_pos A) (Nat.succ_pos _) j).prog
      ⟨left A rhs, [], b⟩ v
      ⟨left A rhs, [], (makeTag (limit A) (Partition.uniformDen A) (period A) (slotsOf A)
        (capacity A) (signature A rhs))[j]?.getD false⟩ 0 (passTime A rhs) :=
  registers_query_runs A rhs (fun s => (makeTag (limit A) (Partition.uniformDen A) (period A)
    (slotsOf A) (capacity A) s)[j]?.getD false) b v

theorem maskPass_runs (rhs : Fin k → ℤ) (i j : ℕ) (b : Bool) (v : ℕ → Bool) :
    Runs (maskPass (limit A) (Partition.uniformDen A) (period A) (slotsOf A) (radius A) i
        (Partition.uniformDen_pos A) (Nat.succ_pos _) j).prog
      ⟨left A rhs, [], b⟩ v
      ⟨left A rhs, [], (makeMask (limit A) (Partition.uniformDen A) (period A) (slotsOf A)
        (radius A) i (signature A rhs))[j]?.getD false⟩ 0 (passTime A rhs) :=
  registers_query_runs A rhs (fun s => (makeMask (limit A) (Partition.uniformDen A) (period A)
    (slotsOf A) (radius A) i s)[j]?.getD false) b v

end LinearFiber.EffectiveTables.Output

namespace LinearFiber.EffectiveTables.Selection

/-! ## Computable shape data, dimensions, denominators and fixed track numbers -/

open LinearFiber.Vertices LinearFiber.Order Submodule
variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ)

/-- A dependent set that becomes independent on deletion of i witnesses a kernel
vector nonzero at i. Forbid previously selected coordinates in its support. -/
def keep (acc : List (Fin m)) (i : Fin m) : Bool :=
  decide (∃ B : Finset (Fin m), B ∉ bases G ∧ B.erase i ∈ bases G ∧ ∀ j ∈ acc, j ∉ B)

theorem keep_sound (acc : List (Fin m)) (i : Fin m) (h : keep G acc i = true) :
    coordFun (cmat ℚ G) i ∉ span ℚ (coordFun (cmat ℚ G) '' {j | j ∈ acc}) := by
  simp only [keep, decide_eq_true_eq] at h
  obtain ⟨B, hB, he, ha⟩ := h
  intro hs
  apply hB
  apply (mem_bases_iff (K := ℚ)).mpr
  intro v hv hz
  have hi : v i = 0 := by
    let x : kernel (cmat ℚ G) := ⟨v, (mem_kernel _).mpr hv⟩
    apply apply_eq_zero_of_mem_span hs (v := x)
    rintro _ ⟨j, hj, rfl⟩
    exact hz j (ha j hj)
  apply (mem_bases_iff (K := ℚ)).mp he v hv
  intro j hj
  by_cases e : j = i
  · exact e.symm ▸ hi
  · exact hz j fun hj' => hj (Finset.mem_erase.mpr ⟨e, hj'⟩)

theorem keep_complete (l : List (Fin m)) (i : Fin m)
    (h : coordFun (cmat ℚ G) i ∉ span ℚ (coordFun (cmat ℚ G) ''
      {j | j ∈ select (cmat ℚ G) l})) :
    keep G (select (cmat ℚ G) l) i = true := by
  let M := cmat ℚ G
  let full := l ++ i :: List.finRange m
  have hall : ∀ j, j ∈ full := fun j => List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_finRange j))
  have inc : ∀ j ∈ select M l ++ [i], j ∈ select M full := by
    intro j hj
    unfold select full
    rw [List.foldl_append, List.foldl_cons]
    change j ∈ (List.finRange m).foldl (step M) (step M (select M l) i)
    rw [step_of_notMem h]
    exact mem_foldl_of_mem hj
  have hi := inc i (by simp)
  let B := Finset.univ.filter fun j => j = i ∨ j ∉ select M full
  have hb (j) : j ∈ B ↔ j = i ∨ j ∉ select M full := by simp [B]
  rw [keep, decide_eq_true_eq]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro hB
    obtain ⟨x, hx⟩ := restrict_surjective (G := M) hall
      (fun t => if (select M full).get t = i then 1 else 0)
    have val (j) (hj : j ∈ select M full) : x.val j = if j = i then 1 else 0 := by
      obtain ⟨t, rfl⟩ := List.get_of_mem hj
      exact congrFun hx t
    have zero := (mem_bases_iff (K := ℚ)).mp hB x.val ((mem_kernel M).mp x.property)
      (fun j hj => by
        rw [hb, not_or, not_not] at hj
        rw [val j hj.2, ite_eq_right hj.1])
    have := val i hi
    simp [zero] at this
  · apply (mem_bases_iff (K := ℚ)).mpr
    intro v hv hz
    let x : kernel M := ⟨v, (mem_kernel M).mpr hv⟩
    have hx : restrict M full x = restrict M full 0 := by
      funext t
      have ht := (select M full).get_mem t
      rw [map_zero]
      apply hz
      simp only [Finset.mem_erase, hb]
      tauto
    exact congrArg Subtype.val (restrict_injective hall hx)
  · intro j hj
    have ne : j ≠ i := by
      rintro rfl
      exact h (subset_span ⟨j, hj, rfl⟩)
    rw [hb]
    exact fun a => a.elim ne (fun hn => hn (inc j (List.mem_append_left _ hj)))

def scan (acc : List (Fin m)) (i : Fin m) :=
  if keep G acc i then acc ++ [i] else acc

theorem scan_eq (l : List (Fin m)) (i : Fin m) :
    scan G (select (cmat ℚ G) l) i = step (cmat ℚ G) (select (cmat ℚ G) l) i := by
  unfold scan
  split
  next h => exact (step_of_notMem (keep_sound G _ _ h)).symm
  next h => exact (step_of_mem (by_contra fun hn => h (keep_complete G l i hn))).symm

def coordinates (l : List (Fin m)) := l.foldl (scan G) []

theorem coordinates_eq (l : List (Fin m)) : coordinates G l = select (cmat ℚ G) l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l i ih =>
    unfold coordinates select at *
    rw [List.foldl_append, List.foldl_append, ih]
    exact scan_eq G l i

def dimension := (coordinates G (List.finRange m)).length

theorem dimension_eq : dimension G = Branches.kernelDim G := by
  rw [dimension, coordinates_eq, length_select List.mem_finRange]
  rfl

theorem slotDim_eq (S : Finset (Fin m)) (l : List (Fin m)) :
    (coordinates (Branches.augMat G S) l).length = Bounded.slotDim G S l := by
  rw [coordinates_eq]
  rfl

open Matrix

def remaining (l : List (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun j => j ∉ l

theorem remaining_basis {l : List (Fin m)} (hl : ∀ j, j ∈ l) :
    remaining (select (cmat ℚ G) l) ∈ bases G := by
  apply (mem_bases_iff (K := ℚ)).mpr
  intro v hv hz
  let x : kernel (cmat ℚ G) := ⟨v, (mem_kernel _).mpr hv⟩
  have hx : restrict (cmat ℚ G) l x = restrict (cmat ℚ G) l 0 := by
    rw [map_zero]
    funext t
    apply hz
    simp [remaining]
  exact congrArg Subtype.val (restrict_injective hl hx)

def residual (B : Finset (Fin m)) (j : Fin m) : Fin m → ℚ :=
  Pi.single j 1 - cand ℚ G (fun a => G a j) B

theorem residual_eq {l : List (Fin m)} (hl : ∀ j, j ∈ l)
    (t : Fin (select (cmat ℚ G) l).length) :
    residual G (remaining (select (cmat ℚ G) l)) ((select (cmat ℚ G) l).get t) =
      fun i => (recovery (cmat ℚ G) hl).coef i t := by
  let J := select (cmat ℚ G) l
  let P := recovery (cmat ℚ G) hl
  let v := fun i => P.coef i t
  have hv : cmat ℚ G *ᵥ v = 0 := by
    have e := P.mulVec_coef (Pi.single t 1)
    rw [mulVec_single_one] at e
    exact e
  have hc : cand ℚ G (fun a => G a (J.get t)) (remaining J) = Pi.single (J.get t) 1 - v := by
    apply cand_eq_of_support (remaining_basis G hl)
    · rw [mulVec_sub, hv, sub_zero, mulVec_single_one]
      rfl
    intro j hj
    simp only [remaining, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    obtain ⟨s, rfl⟩ := List.get_of_mem hj
    have inj : Function.Injective J.get := (List.nodup_iff_injective_get.mp (nodup_select _ _))
    change (Pi.single (J.get t) 1 : Fin m → ℚ) (J.get s) - P.coef (J.get s) t = 0
    rw [Pi.single_apply, P.coef_sel]
    simp only [inj.eq_iff]
    exact sub_self _
  unfold residual
  rw [hc, sub_sub_cancel]

def coefficients (l : List (Fin m)) : Matrix (Fin m) (Fin l.length) ℚ :=
  fun i t => residual G (remaining l) (l.get t) i

theorem coefficients_eq {l : List (Fin m)} (hl : ∀ j, j ∈ l) :
    coefficients G (select (cmat ℚ G) l) = (recovery (cmat ℚ G) hl).coef := by
  ext i t
  exact congrFun (residual_eq G hl t) i

theorem base_mul_eq {l : List (Fin m)} (hl : ∀ j, j ∈ l) :
    vertexMap ℚ G (remaining (select (cmat ℚ G) l)) * cmat ℚ G =
      (recovery (cmat ℚ G) hl).base * cmat ℚ G := by
  let P := recovery (cmat ℚ G) hl
  ext i j
  let g := fun a => G a j
  have feasible : ∃ x, cmat ℚ G *ᵥ x = cvec ℚ g := by
    exact ⟨Pi.single j 1, by rw [mulVec_single_one]; rfl⟩
  have e : cand ℚ G g (remaining (select (cmat ℚ G) l)) = P.base *ᵥ cvec ℚ g := by
    apply cand_eq_of_support (remaining_basis G hl) (P.mulVec_base feasible)
    intro a ha
    simp only [remaining, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
    obtain ⟨t, rfl⟩ := List.get_of_mem ha
    exact congrFun (P.base_comp feasible) t
  exact congrFun e i

def explicitRecovery {l : List (Fin m)} (hl : ∀ j, j ∈ l) :
    Recovery (cmat ℚ G) (coordinates G l).get where
  base := vertexMap ℚ G (remaining (coordinates G l))
  coef := coefficients G (coordinates G l)
  base_mul_add := by
    rw [coordinates_eq, coefficients_eq G hl, base_mul_eq G hl]
    exact (recovery (cmat ℚ G) hl).base_mul_add
  mul_coef := by
    rw [coordinates_eq, coefficients_eq G hl]
    exact (recovery (cmat ℚ G) hl).mul_coef
  selMat_mul_coef := by
    rw [coordinates_eq, coefficients_eq G hl]
    exact (recovery (cmat ℚ G) hl).selMat_mul_coef

open LinearFiber.Prepare LinearFiber.Branches

def shape (S : Finset (Fin m)) (l : List (Fin m)) (hl : ∀ j, j ∈ l) :
    TrialCost.Shape (coordinates (augMat G S) l).length m :=
  let P := explicitRecovery (augMat G S) hl
  ⟨P.coefNum, P.den, P.den_pos⟩

def denominator (a : Finset (Fin m) × List (Fin m)) : ℕ :=
  if h : ∀ j, j ∈ a.2 then (shape G a.1 a.2 h).den else 1

def commonDen := ((shapeList m).map (denominator G)).prod

theorem commonDen_pos : 0 < commonDen G := by
  apply List.prod_pos
  intro n hn
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hn
  unfold denominator
  split
  · exact (explicitRecovery _ _).den_pos
  · exact Nat.one_pos

theorem shape_dvd (S : Finset (Fin m)) {l : List (Fin m)}
    (hp : l.Perm (List.finRange m)) (hl : ∀ j, j ∈ l) :
    (shape G S l hl).den ∣ commonDen G := by
  apply List.dvd_prod
  exact List.mem_map.mpr ⟨(S,l), mem_shapeList S hp, by
    simp only [denominator, dite_eq_left hl]⟩

theorem recovery_point {l : List (Fin m)} (hl : ∀ j, j ∈ l)
    (x : Fin m → ℚ) :
    (explicitRecovery G hl).base *ᵥ (cmat ℚ G *ᵥ x) =
      (recovery (cmat ℚ G) hl).base *ᵥ (cmat ℚ G *ᵥ x) := by
  simp only [explicitRecovery, mulVec_mulVec, coordinates_eq, base_mul_eq G hl]

def weight (a : Finset (Fin m) × List (Fin m)) : ℚ :=
  let C := coefficients (augMat G a.1) (coordinates (augMat G a.1) a.2)
  ∑ i, ∑ j, |C i j|

theorem weight_nonneg (a : Finset (Fin m) × List (Fin m)) : 0 ≤ weight G a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

def bound : ℚ := max 1 ((shapeList m).map (weight G)).sum

theorem row_le (S : Finset (Fin m)) {l : List (Fin m)}
    (hp : l.Perm (List.finRange m)) (hl : ∀ i, i ∈ l) (i : Fin m) :
    (∑ t, |(explicitRecovery (augMat G S) hl).coef i t|) ≤ bound G := by
  have h : weight G (S,l) ≤ ((shapeList m).map (weight G)).sum := by
    apply List.single_le_sum
    · intro x hx
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact weight_nonneg G a
    · exact List.mem_map.mpr ⟨(S,l), mem_shapeList S hp, rfl⟩
  refine le_trans ?_ (h.trans (le_max_right _ _))
  exact Finset.single_le_sum (f := fun j => ∑ t, |(explicitRecovery (augMat G S) hl).coef j t|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

def threshold := max 1 ⌈(commonDen G : ℚ) / Inner.delta m (bound G)⌉₊

theorem threshold_spec :
    1 ≤ threshold G ∧ (commonDen G : ℚ) / Inner.delta m (bound G) ≤ (threshold G : ℚ) := by
  refine ⟨le_max_left _ _, (Nat.le_ceil _).trans ?_⟩
  exact_mod_cast le_max_right 1 ⌈(commonDen G : ℚ) / Inner.delta m (bound G)⌉₊

def slotCount := threshold G ^ dimension G

namespace Tracks
variable (k m n s : ℕ)
abbrev extra := 3 * n + 2 * m + 1
abbrev width := numTracks k m n s + extra m n
variable {s}
def widT (idx : Fin s) (j : Fin n) := trackIdx (Track.boxWid idx j : Track k m n s)
def offT (idx : Fin s) (i : Fin m) := trackIdx (Track.boxOff idx i : Track k m n s)

def slotIdx (idx : Fin s) (d : ℕ)
    (hd : d ≤ n) : TrialCost.Slot d m → Fin (width k m n s)
  | .wid j => Fin.castAdd (extra m n) (widT k m n idx ⟨j.val, lt_of_lt_of_le j.isLt hd⟩)
  | .off r => Fin.castAdd (extra m n) (offT k m n idx r)
  | .dec j => Fin.natAdd (numTracks k m n s) ⟨j.val, by have := j.isLt; unfold extra; omega⟩
  | .mask j => Fin.natAdd (numTracks k m n s) ⟨n + j.val, by
      have := j.isLt; unfold extra; omega⟩
  | .field j => Fin.natAdd (numTracks k m n s) ⟨2 * n + j.val, by
      have := j.isLt; unfold extra; omega⟩
  | .num r => Fin.natAdd (numTracks k m n s) ⟨3 * n + r.val, by
      have := r.isLt; unfold extra; omega⟩
  | .out r => Fin.natAdd (numTracks k m n s) ⟨3 * n + m + r.val, by
      have := r.isLt; unfold extra; omega⟩
  | .tmp => Fin.natAdd (numTracks k m n s) ⟨3 * n + 2 * m, by unfold extra; omega⟩

theorem slotIdx_injective (idx : Fin s) (d : ℕ)
    (hd : d ≤ n) : Function.Injective (slotIdx k m n idx d hd) := by
  intro a b hab
  rcases a with j|r|j|j|j|r|r|_ <;> rcases b with j'|r'|j'|j'|j'|r'|r'|_ <;>
    simp only [slotIdx] at hab
  all_goals (try have := j.isLt); (try have := j'.isLt); (try have := r.isLt); (try have := r'.isLt)
  all_goals first
    | rfl
    | exact absurd hab (Bounded.castAdd_ne_natAdd _ _)
    | exact absurd hab.symm (Bounded.castAdd_ne_natAdd _ _)
    | (have he := Fin.castAdd_injective _ _ hab
       simp only [widT, offT] at he
       have ht := trackIdx_injective he
       first | (cases ht; rfl) | cases ht)
    | (have h' := Fin.castAdd_injective _ _ hab
       simp only [widT] at h'
       have h'' := trackIdx_injective h'
       simp only [Track.boxWid.injEq, Fin.mk.injEq, true_and] at h''
       congr 1; exact Fin.ext h'')
    | (have h' := Fin.natAdd_injective _ _ hab
       simp only [Fin.mk.injEq] at h'
       first | (congr 1; exact Fin.ext (by omega)) | (exfalso; omega))

theorem slotIdx_ne_zero (idx : Fin s) (d : ℕ)
    (hd : d ≤ n) (q : TrialCost.Slot d m) : slotIdx k m n idx d hd q ≠ 0 := by
  intro h0
  have hv := congrArg Fin.val h0
  have hW : 0 < numTracks k m n s := NeZero.pos _
  cases q <;> simp only [slotIdx, Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero] at hv
  · exact (trackIdx_ne_zero (by simp) (show trackIdx (Track.boxWid idx _ : Track k m n s) = 0 from Fin.ext hv))
  · exact (trackIdx_ne_zero (by simp) (show trackIdx (Track.boxOff idx _ : Track k m n s) = 0 from Fin.ext hv))
  all_goals omega

def slotLayout (idx : Fin s) (d : ℕ)
    (hd : d ≤ n) : TrialCost.Layout (width k m n s) d m where
  idx := slotIdx k m n idx d hd
  inj := slotIdx_injective k m n idx d hd
  ne_zero := slotIdx_ne_zero k m n idx d hd

end Tracks

abbrev tapeWidth := Tracks.width k m (dimension G) (slotCount G)

theorem shape_dim_le (S : Finset (Fin m)) (l : List (Fin m)) (hl : ∀ j, j ∈ l) :
    (coordinates (augMat G S) l).length ≤ dimension G := by
  rw [dimension_eq, slotDim_eq]
  exact Bounded.slotDim_le G S hl

def template (idx : Fin (slotCount G)) (a : Finset (Fin m) × List (Fin m)) :
    Option (Output.Template (tapeWidth G) m) :=
  if h : ∀ i, i ∈ a.2 then
    let layout := Tracks.slotLayout k m (dimension G) idx _ (shape_dim_le G a.1 a.2 h)
    some ⟨_, layout, shape G a.1 a.2 h, fun j => layout.idx (.wid j),
      fun i => layout.idx (.off i)⟩
  else none

def slots : List (Output.Slot (tapeWidth G) m) :=
  (List.finRange (slotCount G)).map fun idx =>
    ⟨Fin.castAdd (Tracks.extra m (dimension G))
      (trackIdx (Track.boxTag idx : Track k m (dimension G) (slotCount G))),
      (shapeList m).map (template G idx)⟩

theorem slots_length : (slots G).length = slotCount G := by simp [slots]

def limit := (shapeList m).length + 2 * commonDen G + 1
def radius (extra : ℕ) := dimension G + limit G + extra
def period (extra : ℕ) := 2 * radius G extra + 1
def capacity := slotCount G * commonDen G ^ dimension G

def tagPass (extra j : ℕ) :=
  Output.tagPass (limit G) (commonDen G) (period G extra) (slots G) (capacity G)
    (commonDen_pos G) (Nat.succ_pos _) j

def maskPass (extra i j : ℕ) :=
  Output.maskPass (limit G) (commonDen G) (period G extra) (slots G) (radius G extra) i
    (commonDen_pos G) (Nat.succ_pos _) j

end LinearFiber.EffectiveTables.Selection

namespace LinearFiber.EffectiveTables.Output
open Cost EarlyControl.Directory
variable {w m : ℕ} [NeZero w] (L D P : ℕ)

theorem rows_spec (e : Template w m) (u : Fin w → Registers.Field L D P) :
    let xs := rows L D P sortedKeys e.layout e.shape
      (fun j => u (e.widths j)) (fun i => u (e.offsets i))
    xs.length ≤ e.shape.den ^ e.dim ∧ ∀ x ∈ xs, x.1 ∈ programs e := by
  dsimp only [rows]
  constructor
  · rw [List.length_map, (sortedKeys_perm _).length_eq, existingKeys, Finset.length_toList,
      Finset.card_attach]
    exact (Finset.card_filter_le _ _).trans Residue.card_residues_le
  · intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    let a : Fin e.dim → Fin e.shape.den := fun j =>
      ⟨r.val j, Residue.lt_of_mem_residues (Finset.mem_filter.mp r.property).1 j⟩
    apply mem_programs
    exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩

def Fits (slot : Slot w m) (cap : ℕ) :=
  ∀ e, some e ∈ slot.shapes → e.shape.den ^ e.dim ≤ cap

theorem evaluate_spec (slot : Slot w m) (cap : ℕ) (h : Fits slot cap)
    (u : Fin w → Registers.Field L D P) :
    let xs := evaluate L D P sortedKeys u slot
    xs.length ≤ cap ∧ ∀ x ∈ xs, x.1 ∈ allPrograms [slot] := by
  unfold evaluate evaluateAt
  dsimp only
  split
  · simp
  split
  next e he =>
    have hm := List.mem_of_getElem? he
    have hs := rows_spec L D P e u
    refine ⟨hs.1.trans (h e hm), fun x hx => ?_⟩
    exact List.mem_flatMap.mpr ⟨slot, by simp,
      List.mem_flatMap.mpr ⟨some e, hm, hs.2 x hx⟩⟩
  · simp

theorem details_spec (slots : List (Slot w m)) (cap : ℕ)
    (h : ∀ slot ∈ slots, Fits slot cap) (s : Registers.Bank L D P w) :
    let xs := details L D P sortedKeys slots s
    xs.length ≤ slots.length * cap ∧ ∀ x ∈ xs, x.1 ∈ allPrograms slots := by
  cases s with
  | none => simp [details]
  | some u =>
    simp only [details]
    induction slots with
    | nil => simp
    | cons a as ih =>
      have ha := evaluate_spec L D P a cap (h a (by simp)) u
      have hb := ih fun b h' => h b (List.mem_cons_of_mem _ h')
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      refine ⟨Nat.add_le_add hb.1 ha.1, fun x hx => ?_⟩
      rw [allPrograms, List.flatMap_cons, List.mem_append]
      rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl (by simpa only [allPrograms, List.flatMap_singleton] using ha.2 x hx)
      · exact Or.inr (hb.2 x hx)

theorem decode_of_fits (slots : List (Slot w m)) (cap : ℕ)
    (h : ∀ slot ∈ slots, Fits slot cap) (s : Registers.Bank L D P w) :
    decodeTag (makeEntries slots (slots.length * cap))
      (makeTag L D P slots (slots.length * cap) s) =
      (details L D P sortedKeys slots s).map Prod.fst := by
  apply decodeTag_eq
  rw [makeEntries, directory_eq]
  have hs := details_spec L D P slots cap h s
  apply mem_lists (by rw [List.length_map]; exact hs.1)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact hs.2 x hx

end LinearFiber.EffectiveTables.Output

namespace LinearFiber.EffectiveTables.Selection
open LinearFiber.Prepare
variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ)

theorem slots_fit (slot : Output.Slot (tapeWidth G) m) (hs : slot ∈ slots G) :
    Output.Fits slot (commonDen G ^ dimension G) := by
  obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hs
  intro e he
  obtain ⟨⟨S,l⟩, ha, he⟩ := List.mem_map.mp he
  have hp : l.Perm (List.finRange m) := by
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp ha
    obtain ⟨_, hi, eq⟩ := List.mem_map.mp h
    cases eq
    exact List.mem_permutations.mp hi
  have hl : ∀ i, i ∈ l := fun i => hp.symm.subset (List.mem_finRange i)
  simp only [template, dite_eq_left hl, Option.some.injEq] at he
  subst e
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd (commonDen_pos G) (shape_dvd G S hp hl)) _).trans
    (Nat.pow_le_pow_right (commonDen_pos G) (shape_dim_le G S l hl))

theorem decode_generated (extra : ℕ)
    (s : Registers.Bank (limit G) (commonDen G) (period G extra) (tapeWidth G)) :
    Output.decodeTag (Output.makeEntries (slots G) (capacity G))
      (Output.makeTag (limit G) (commonDen G) (period G extra) (slots G) (capacity G) s) =
      (Output.details (limit G) (commonDen G) (period G extra) Output.sortedKeys
        (slots G) s).map Prod.fst := by
  have h := Output.decode_of_fits (limit G) (commonDen G) (period G extra)
    (slots G) _ (slots_fit G) s
  rw [slots_length] at h
  exact h


open Arithmetic Arithmetic.Transducer Cost

abbrev State (extra : ℕ) :=
  Registers.Bank (limit G) (commonDen G) (period G extra) (tapeWidth G)

def reader (extra : ℕ) := Registers.machine (limit G) (commonDen G) (period G extra)
  (tapeWidth G) (commonDen_pos G) (Nat.succ_pos _)

def readState (extra : ℕ) (cs : List (Cell (tapeWidth G))) : State G extra :=
  cs.foldr (fun c s => Registers.advance (limit G) (commonDen G) (period G extra)
    (tapeWidth G) (commonDen_pos G) (Nat.succ_pos _) s c) none

theorem reader_run (extra : ℕ) (xs ys : List (Cell (tapeWidth G))) :
    (reader G extra).run (readState G extra ys) xs =
      (readState G extra (xs.reverse ++ ys), xs) := by
  induction xs generalizing ys with
  | nil => simp
  | cons c xs ih =>
    rw [run_cons]
    change (((reader G extra).run (readState G extra (c :: ys)) xs).1,
      c :: ((reader G extra).run (readState G extra (c :: ys)) xs).2) = _
    rw [ih]
    simp

def readTime (extra n : ℕ) := stageTime (tapeWidth G) ((reader G extra).code.len + 1) n

theorem readTime_le (extra n : ℕ) (hn : 1 ≤ n) :
    readTime G extra n ≤
      (18 * ((reader G extra).code.len + 1) + 11 * tapeWidth G + 6) * n :=
  stageTime_le hn

variable (extra : ℕ) {cs : List (Cell (tapeWidth G))}

theorem read_runs (f : State G extra → Bool) (h : Marked cs) (E : List Bool)
    (b : Bool) (v : ℕ → Bool) :
    Runs (Registers.query (limit G) (commonDen G) (period G extra) (tapeWidth G)
      (commonDen_pos G) (Nat.succ_pos _) f).prog ⟨rest cs E, [], b⟩ v
      ⟨rest cs E, [], f (readState G extra cs)⟩ 0 (readTime G extra cs.length) := by
  have g := reader_run G extra cs.reverse []
  rw [List.reverse_reverse, List.append_nil] at g
  change (reader G extra).run (reader G extra).init cs.reverse =
    (readState G extra cs, cs.reverse) at g
  have r := (Registers.query (limit G) (commonDen G) (period G extra) (tapeWidth G)
    (commonDen_pos G) (Nat.succ_pos _) f).runs h E b v
  unfold reader at g
  simp only [Registers.query, Transducer.leftStage, g, List.reverse_reverse] at r
  exact r

theorem tagPass_runs (j : ℕ) (h : Marked cs) (E : List Bool) (b : Bool) (v : ℕ → Bool) :
    Runs (tagPass G extra j).prog ⟨rest cs E, [], b⟩ v
      ⟨rest cs E, [], (Output.makeTag (limit G) (commonDen G) (period G extra) (slots G)
        (capacity G) (readState G extra cs))[j]?.getD false⟩ 0 (readTime G extra cs.length) :=
  read_runs G extra (fun s => (Output.makeTag (limit G) (commonDen G) (period G extra)
    (slots G) (capacity G) s)[j]?.getD false) h E b v

theorem maskPass_runs (i j : ℕ) (h : Marked cs) (E : List Bool) (b : Bool) (v : ℕ → Bool) :
    Runs (maskPass G extra i j).prog ⟨rest cs E, [], b⟩ v
      ⟨rest cs E, [], (Output.makeMask (limit G) (commonDen G) (period G extra) (slots G)
        (radius G extra) i (readState G extra cs))[j]?.getD false⟩ 0 (readTime G extra cs.length) :=
  read_runs G extra (fun s => (Output.makeMask (limit G) (commonDen G) (period G extra)
    (slots G) (radius G extra) i s)[j]?.getD false) h E b v

end LinearFiber.EffectiveTables.Selection

namespace LinearFiber.EffectiveTables.Registers
open Arithmetic EarlyControl.Directory
variable {L D P : ℕ} (hD : 0 < D) (hP : 0 < P)

theorem low_eq (L : ℕ) (z : ℤ) : ((low L z).val : ℤ) - L = clampInt L z := by
  unfold low clampInt
  simp only
  omega

theorem residue_eq (z : ℤ) : ((residue D hD z).val : ℤ) ≡ z [ZMOD (D : ℤ)] := by
  have pos : (0 : ℤ) < D := by exact_mod_cast hD
  simp only [residue, Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne'), Int.ModEq, Int.emod_emod]

theorem count_eq (z : ℤ) (d : Fin (D+1)) (b : Bool) :
    (Registers.count D P hP z d b).val = bits d.val (z.toNat + b.toNat) 0 % P := rfl

theorem step_start (hL : 2 * D < L) (z : ℤ) (b : Bool) :
    step L D P hD hP (start L D P hD hP z) b =
      start L D P hD hP (b.toNat + 2*z) := by
  simp only [step, start, low_eq]
  have hb : (b.toNat : ℤ) ≤ 1 := by cases b <;> decide
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · apply Fin.ext
    simp only [low, clampInt]
    omega
  · apply Fin.ext
    exact congrArg Int.toNat (show _ % _ = _ % _ from
      Int.ModEq.add (Int.ModEq.refl (b.toNat : ℤ)) ((residue_eq hD z).mul_left 2))
  · funext d r
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, scaledTest_eq]
    unfold clampInt
    constructor
    · rintro (h | ⟨h, n, hn⟩)
      · exact ⟨0, by simp only [pow_zero, mul_one]; omega⟩
      · exact ⟨n+1, by rw [pow_succ, ← mul_assoc]; omega⟩
    · rintro ⟨_ | n, h⟩
      · left
        simp only [pow_zero, mul_one] at h
        omega
      · rw [pow_succ, ← mul_assoc] at h
        exact Or.inr ⟨by omega, n, by omega⟩
  · funext d c
    apply Fin.ext
    dsimp only
    unfold clampInt
    split
    · simp only [count_eq, Nat.mod_add_mod]
      symm
      congr 1
      apply twice_bits (by omega) <;> cases b <;> cases c <;> simp <;> omega
    · by_cases h : d.val = 0
      · simp [count_eq, bits, h]
      have eq : (b.toNat + 2 * clampInt L z : ℤ).toNat = (b.toNat + 2*z : ℤ).toNat := by
        unfold clampInt
        omega
      unfold clampInt at eq
      simp only [count_eq, eq]

end LinearFiber.EffectiveTables.Registers

namespace LinearFiber.EffectiveTables.Selection
open Arithmetic Arithmetic.Transducer
variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ) (extra : ℕ)

theorem limit_large : 2 * commonDen G < limit G := by unfold limit; omega

def field (z : ℤ) := Registers.start (limit G) (commonDen G) (period G extra)
  (commonDen_pos G) (Nat.succ_pos _) z

theorem readState_eq (cs : List (Cell (tapeWidth G))) (h : cs ≠ []) :
    readState G extra cs = some (fun j => field G extra (num j cs)) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    cases cs with
    | nil => simp [readState, Registers.advance, field, num, track]
    | cons x xs =>
      have e := ih (by simp)
      unfold readState at *
      rw [List.foldr_cons, e]
      simp only [Registers.advance, Option.some.injEq]
      funext j
      conv_rhs => rw [num, track, List.map_cons, sval_cons (by simp)]
      exact Registers.step_start _ _ (limit_large G) _ _

end LinearFiber.EffectiveTables.Selection

namespace LinearFiber.EffectiveTables.Output
open Arithmetic EarlyControl.Directory TrialCost Cost
variable {L D P w m d : ℕ} [NeZero w] (hD : 0 < D) (hP : 0 < P)

def rawKeys (F : Shape d m) (W : Fin d → ℤ) (V : Fin m → ℤ) :=
  (Residue.residues F.den V F.linear).filter (fun r => ∀ j, r j < (W j).toNat)

theorem keys_start (hL : 2 * D < L) (F : Shape d m) (hd : F.den ∣ D)
    (W : Fin d → ℤ) (V : Fin m → ℤ) :
    keys L D P F (Registers.start L D P hD hP ∘ W) (Registers.start L D P hD hP ∘ V) =
      rawKeys F W V := by
  simp only [keys, rawKeys, Function.comp_apply, Registers.start, Registers.low_eq]
  rw [Residue.residues_congr (off' := V)
    (fun i => Int.ModEq.of_dvd (by exact_mod_cast hd) (Registers.residue_eq hD (V i)))
    (fun _ _ => Int.ModEq.refl _)]
  ext r
  rw [Finset.mem_filter, Finset.mem_filter]
  apply and_congr_right
  intro hr
  apply forall_congr'
  intro j
  have := Residue.lt_of_mem_residues hr j
  have bound := Nat.le_of_dvd hD hd
  unfold clampInt
  omega

structure FullRow where
  prog : Prog
  base : ℕ
  size : ℕ

def FullRow.pack (P : ℕ) (x : FullRow) := (x.prog, x.base - x.size, x.base % P)

def fullRow (Λ : Layout w d m) (F : Shape d m) (W : Fin d → ℤ) (r : Fin d → ℕ) : FullRow :=
  ⟨program Λ F r, ∑ j, bits F.den (W j).toNat 0, ∑ j, bits F.den (W j).toNat (r j)⟩

theorem gap_test {z : ℤ} {n r : ℕ} (hz : 0 ≤ z) (hn : n ≤ D) (hr : r < n) :
    (if ∃ t : Fin (D+1), 0 < t.val ∧ t.val ≤ r ∧ scaledTest z (min n D) t = true
      then 1 else 0) = gap n z.toNat r := by
  have e : (∃ t : Fin (D+1), 0 < t.val ∧ t.val ≤ r ∧ scaledTest z (min n D) t = true) ↔
      bits n z.toNat r < bits n z.toNat 0 := by
    rw [loss_iff hr, Int.toNat_of_nonneg hz]
    simp only [min_eq_left hn, scaledTest_eq]
    constructor
    · rintro ⟨t, a, b, c⟩
      exact ⟨t.val, a, b, c⟩
    · rintro ⟨t, a, b, c⟩
      exact ⟨⟨t, by omega⟩, a, b, c⟩
  have := bits_bounds (w := z.toNat) hr
  unfold gap
  split
  · next h => have := e.mp h; omega
  · next h => have := mt e.mpr h; omega

theorem row_start (L : ℕ) (Λ : Layout w d m) (F : Shape d m) (hd : F.den ∣ D)
    (W : Fin d → ℤ) (V : Fin m → ℤ) (r : Fin d → ℕ) (hr : r ∈ rawKeys F W V) :
    row L D P Λ F (Registers.start L D P hD hP ∘ W) r = (fullRow Λ F W r).pack P := by
  have hn := Nat.le_of_dvd hD hd
  obtain ⟨ha, hw⟩ := Finset.mem_filter.mp hr
  simp only [row, Function.comp_apply, Registers.start, FullRow.pack, fullRow,
    Prod.mk.injEq, true_and]
  constructor
  · rw [← Finset.sum_tsub_distrib Finset.univ (fun j _ =>
      (bits_bounds (w := (W j).toNat) (Residue.lt_of_mem_residues ha j)).1)]
    apply Finset.sum_congr rfl
    intro j _
    exact gap_test (by have := hw j; omega) hn (Residue.lt_of_mem_residues ha j)
  · simp only [Registers.count_eq, min_eq_left hn, Bool.toNat_false, Nat.add_zero]
    rw [← Finset.sum_nat_mod]

def fullRows (Λ : Layout w d m) (F : Shape d m) (W : Fin d → ℤ) (V : Fin m → ℤ) :=
  (sortedKeys (rawKeys F W V)).map fun r => fullRow Λ F W r.val

theorem rows_start (hL : 2 * D < L) (Λ : Layout w d m) (F : Shape d m) (hd : F.den ∣ D)
    (W : Fin d → ℤ) (V : Fin m → ℤ) :
    rows L D P sortedKeys Λ F (Registers.start L D P hD hP ∘ W)
      (Registers.start L D P hD hP ∘ V) = (fullRows Λ F W V).map (FullRow.pack P) := by
  rw [rows, keys_start hD hP hL F hd W V, fullRows, List.map_map]
  apply List.map_congr_left
  intro r _
  exact row_start hD hP L Λ F hd W V r.val r.property

def fullSlot (z : Fin w → ℤ) (slot : Slot w m) : List FullRow :=
  let t := z slot.tagTrack
  if t ≤ 0 then [] else
    match slot.shapes[t.toNat - 1]? with
    | some (some e) => fullRows e.layout e.shape (z ∘ e.widths) (z ∘ e.offsets)
    | _ => []

def Valid (L D : ℕ) (slot : Slot w m) : Prop :=
  slot.shapes.length < L ∧ ∀ e, some e ∈ slot.shapes → e.shape.den ∣ D

theorem evaluate_start (hL : 2 * D < L) (z : Fin w → ℤ) (slot : Slot w m)
    (hv : Valid L D slot) :
    evaluate L D P sortedKeys (Registers.start L D P hD hP ∘ z) slot =
      (fullSlot z slot).map (FullRow.pack P) := by
  simp only [evaluate, Function.comp_apply, Registers.start, Registers.low_eq]
  unfold evaluateAt fullSlot
  dsimp only
  have len := hv.1
  by_cases neg : z slot.tagTrack ≤ 0
  · have hn : clampInt L (z slot.tagTrack) ≤ 0 := by unfold clampInt; omega
    simp only [hn, neg, ↓reduceIte, List.map_nil]
  have pos : ¬ clampInt L (z slot.tagTrack) ≤ 0 := by unfold clampInt; omega
  simp only [neg, pos, ↓reduceIte]
  by_cases high : (slot.shapes.length : ℤ) < z slot.tagTrack
  · have e : slot.shapes.length ≤ (clampInt L (z slot.tagTrack)).toNat - 1 := by
      unfold clampInt; omega
    rw [List.getElem?_eq_none e, List.getElem?_eq_none (by omega)]
    rfl
  rw [show clampInt L (z slot.tagTrack) = z slot.tagTrack by unfold clampInt; omega]
  split
  next e he =>
    exact rows_start hD hP hL e.layout e.shape (hv.2 e (List.mem_of_getElem? he))
      (z ∘ e.widths) (z ∘ e.offsets)
  · rfl

theorem details_start (hL : 2 * D < L) (z : Fin w → ℤ) (slots : List (Slot w m))
    (hv : ∀ slot ∈ slots, Valid L D slot) :
    details L D P sortedKeys slots (some (Registers.start L D P hD hP ∘ z)) =
      (slots.flatMap (fullSlot z)).map (FullRow.pack P) := by
  rw [details, List.map_flatMap]
  apply List.flatMap_congr
  intro slot hs
  exact evaluate_start hD hP hL z slot (hv _ hs)

end LinearFiber.EffectiveTables.Output

namespace LinearFiber.EffectiveTables.Output
open EarlyControl.Directory Padding
variable {w m d : ℕ} [NeZero w]

theorem fullSlot_size (z : Fin w → ℤ) (slot : Slot w m) (x : FullRow)
    (hx : x ∈ fullSlot z slot) : x.size ≤ x.base := by
  unfold fullSlot at hx
  dsimp only at hx
  split at hx
  · contradiction
  split at hx
  next e _ =>
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    simp only [fullRow]
    apply Finset.sum_le_sum
    intro j _
    exact (bits_bounds (Residue.lt_of_mem_residues
      (Finset.mem_filter.mp r.property).1 j)).1
  · contradiction

def longest (xs : List FullRow) := (xs.map FullRow.size).foldr max 0

def BoundedPadding (R : ℕ) (xs : List FullRow) :=
  ∀ x ∈ xs, longest xs - x.size ≤ R

theorem le_longest {xs : List FullRow} {x : FullRow} (hx : x ∈ xs) : x.size ≤ longest xs :=
  Bounded.le_foldr_max_of_mem (List.mem_map_of_mem hx)

theorem distance_pack {R : ℕ} {xs : List FullRow} (h : BoundedPadding R xs)
    (hb : ∀ a ∈ xs, a.size ≤ a.base) {a b : FullRow} (ha : a ∈ xs) (hc : b ∈ xs) :
    distanceFrom R (a.pack (2*R+1)) (b.pack (2*R+1)) = b.size - a.size := by
  have pa := h a ha
  have pb := h b hc
  have la := le_longest ha
  have lb := le_longest hc
  have ea := hb a ha
  have eb := hb b hc
  let P := 2*R+1
  let x := b.base + (a.base - a.size) + R
  let y := a.base + (b.base - b.size)
  have e : delta P (b.base % P + (a.base - a.size) + R)
      (a.base % P + (b.base - b.size)) = delta P x y := by
    unfold delta x y
    rw [Nat.mod_add_mod]
    let r := (a.base + (b.base - b.size)) % P
    have hr : r < P := Nat.mod_lt _ (Nat.succ_pos _)
    change (_ + P - r) % P = (_ + P - r) % P
    apply Nat.ModEq.add_right_cancel' r
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
    exact (((Nat.mod_modEq _ _).add_right _).add_right _).add_right _
  change delta P (b.base % P + (a.base - a.size) + R)
      (a.base % P + (b.base - b.size)) - R = _
  rw [e, delta_eq (by unfold x y; omega) (by unfold x y P; omega)]
  unfold x y
  omega

theorem maskBits_pack {R : ℕ} {xs : List FullRow} (h : BoundedPadding R xs)
    (hb : ∀ a ∈ xs, a.size ≤ a.base) {i : ℕ} {a : FullRow} (ha : xs[i]? = some a) :
    maskBits R (xs.map (FullRow.pack (2*R+1))) i =
      toBits (fieldLen (R+1)) (longest xs - a.size) := by
  rw [maskBits, List.getElem?_map, ha]
  simp only [Option.map_some, List.map_map]
  have e : xs.map (distanceFrom R (a.pack (2*R+1)) ∘ FullRow.pack (2*R+1)) =
      xs.map (fun b => b.size - a.size) := by
    apply List.map_congr_left
    intro b hmem
    exact distance_pack h hb (List.mem_of_getElem? ha) hmem
  rw [e]
  apply congrArg (toBits _)
  unfold longest
  clear h hb ha e
  induction xs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    omega

end LinearFiber.EffectiveTables.Output

namespace LinearFiber.EffectiveTables.Selection
open Arithmetic Arithmetic.Transducer Prepare Padding Cost
variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ)

theorem valid_slots (slot : Output.Slot (tapeWidth G) m) (hs : slot ∈ slots G) :
    Output.Valid (limit G) (commonDen G) slot := by
  obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hs
  constructor
  · simp only [List.length_map, limit]
    omega
  intro e he
  obtain ⟨⟨S,l⟩, ha, he⟩ := List.mem_map.mp he
  have hp : l.Perm (List.finRange m) := by
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp ha
    obtain ⟨_, hi, eq⟩ := List.mem_map.mp h
    cases eq
    exact List.mem_permutations.mp hi
  have hl : ∀ i, i ∈ l := fun i => hp.symm.subset (List.mem_finRange i)
  simp only [template, dite_eq_left hl, Option.some.injEq] at he
  subst e
  exact shape_dvd G S hp hl

/-- Reference list from unbounded signed tracks, without finite register truncation. -/
def tapeRows (cs : List (Cell (tapeWidth G))) :=
  (slots G).flatMap (Output.fullSlot (fun j => num j cs))

theorem tapeRows_size (cs : List (Cell (tapeWidth G))) (x : Output.FullRow)
    (hx : x ∈ tapeRows G cs) : x.size ≤ x.base := by
  obtain ⟨slot, _, he⟩ := List.mem_flatMap.mp hx
  exact Output.fullSlot_size _ slot x he

variable (extra : ℕ) {cs : List (Cell (tapeWidth G))}

theorem tape_details (h : cs ≠ []) :
    Output.details (limit G) (commonDen G) (period G extra) Output.sortedKeys (slots G)
      (readState G extra cs) = (tapeRows G cs).map (Output.FullRow.pack (period G extra)) := by
  rw [readState_eq G extra cs h]
  exact Output.details_start (commonDen_pos G) (Nat.succ_pos _) (limit_large G)
    (fun j => num j cs) (slots G) (valid_slots G)

def tapeTag (cs : List (Cell (tapeWidth G))) :=
  Output.makeTag (limit G) (commonDen G) (period G extra) (slots G)
    (capacity G) (readState G extra cs)

def tapeMask (cs : List (Cell (tapeWidth G))) (i : ℕ) :=
  Output.makeMask (limit G) (commonDen G) (period G extra) (slots G)
    (radius G extra) i (readState G extra cs)

theorem tapeTag_decode (h : cs ≠ []) :
    Output.decodeTag (Output.makeEntries (slots G) (capacity G)) (tapeTag G extra cs) =
      (tapeRows G cs).map Output.FullRow.prog := by
  rw [tapeTag, decode_generated, tape_details G extra h, List.map_map]
  rfl

theorem tapeMask_eq (h : cs ≠ [])
    (hp : Output.BoundedPadding (radius G extra) (tapeRows G cs))
    {i : ℕ} {a : Output.FullRow} (ha : (tapeRows G cs)[i]? = some a) :
    tapeMask G extra cs i = toBits (fieldLen (radius G extra + 1))
      (Output.longest (tapeRows G cs) - a.size) := by
  rw [tapeMask, Output.makeMask, tape_details G extra h]
  exact Output.maskBits_pack hp (tapeRows_size G cs) ha

theorem tapeMask_decode (h : cs ≠ [])
    (hp : Output.BoundedPadding (radius G extra) (tapeRows G cs))
    {i : ℕ} {a : Output.FullRow} (ha : (tapeRows G cs)[i]? = some a) :
    ofBits (tapeMask G extra cs i) = Output.longest (tapeRows G cs) - a.size := by
  rw [tapeMask_eq G extra h hp ha]
  exact ofBits_toBits_of_lt ((Nat.lt_succ_of_le (hp a (List.mem_of_getElem? ha))).trans_le
    (le_two_pow_fieldLen _))

theorem maskPass_padding_runs (h : Marked cs)
    (hp : Output.BoundedPadding (radius G extra) (tapeRows G cs))
    {i : ℕ} {a : Output.FullRow} (ha : (tapeRows G cs)[i]? = some a)
    (j : ℕ) (E : List Bool) (b : Bool) (v : ℕ → Bool) :
    Runs (maskPass G extra i j).prog ⟨rest cs E, [], b⟩ v
      ⟨rest cs E, [], (toBits (fieldLen (radius G extra + 1))
        (Output.longest (tapeRows G cs) - a.size))[j]?.getD false⟩
      0 (readTime G extra cs.length) := by
  rw [← tapeMask_eq G extra (ne_nil_of_marked h) hp ha]
  exact maskPass_runs G extra i j h E b v

end LinearFiber.EffectiveTables.Selection

namespace LinearFiber.EffectiveTables.Output
open Arithmetic TrialCost Fair Fair.Tape FairIntegration FairReset Padding
open EarlyControl.Directory
variable {w m : ℕ} [NeZero w]

def active (cs : List (Cell w)) (s : Slot w m) : Option (Template w m) :=
  let t := num s.tagTrack cs
  if t ≤ 0 then none else s.shapes[t.toNat - 1]?.join

def templateRows (cs : List (Cell w)) (e : Template w m) :=
  fullRows e.layout e.shape (fun j => num (e.widths j) cs) (fun i => num (e.offsets i) cs)

theorem active_rows (cs : List (Cell w)) (slots : List (Slot w m)) :
    slots.flatMap (fullSlot (fun j => num j cs)) =
      (slots.filterMap (active cs)).flatMap (templateRows cs) := by
  induction slots with
  | nil => rfl
  | cons s ss ih =>
    rw [List.flatMap_cons, ih, List.filterMap_cons]
    simp only [fullSlot, active]
    split
    · rfl
    cases s.shapes[(num s.tagTrack cs).toNat - 1]? with
    | none => rfl
    | some e => cases e <;> rfl

/-- A template uses exactly the tracks of the encoded box. -/
def Prepared (cs : List (Cell w)) (e : Template w m) (X : FairBox m) : Prop :=
  ∃ (B : BoxData e.dim m) (enc : Encodes e.layout B cs) (fit : TrialCost.Fits e.shape B cs.length),
    e.widths = (fun j => e.layout.idx (.wid j)) ∧
    e.offsets = (fun i => e.layout.idx (.off i)) ∧
    X = ⟨w, e.dim, e.layout, e.shape, B, cs, enc, fit⟩

noncomputable def branchRow (p : Pair m) : FullRow :=
  ⟨code p, baseline p.1, boxLen p.row.box⟩

theorem templateRows_perm {cs : List (Cell w)} {e : Template w m} {X : FairBox m}
    (h : Prepared cs e X) :
    (templateRows cs e).Perm ((pairsOf [X]).map branchRow) := by
  obtain ⟨B, enc, fit, hw, ho, rfl⟩ := h
  let Y : FairBox m := ⟨w, e.dim, e.layout, e.shape, B, cs, enc, fit⟩
  have widths : (fun j => num (e.widths j) cs) = fun j => (B.width j : ℤ) := by
    rw [hw]
    exact funext enc.width
  have offsets : (fun i => num (e.offsets i) cs) = B.offset := by
    rw [ho]
    exact funext enc.offset
  have ks : rawKeys e.shape (fun j => (B.width j : ℤ)) B.offset = Normalize.keys Y.affine := by
    simp only [rawKeys, Int.toNat_natCast]
    rfl
  rw [templateRows, widths, offsets, fullRows, ks]
  refine ((sortedKeys_perm _).map _).trans ?_
  simp only [pairsOf, List.flatMap_singleton, List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro r _
  let p : Pair m := ⟨Y,r⟩
  have len : boxLen p.row.box = ∑ j, bits e.shape.den (B.width j) (r.val j) := by
    unfold boxLen
    apply Finset.sum_congr rfl
    intro j _
    change fieldLen ((B.width j - 1 - r.val j) / e.shape.den + 1) = _
    rw [fieldLen, Nat.add_sub_cancel]
    rfl
  change fullRow e.layout e.shape _ r.val = branchRow p
  simp only [fullRow, branchRow, len, Int.toNat_natCast]
  rfl

theorem prepared_perm {cs : List (Cell w)} {es : List (Template w m)} {Xs : List (FairBox m)}
    (h : List.Forall₂ (Prepared cs) es Xs) :
    (es.flatMap (templateRows cs)).Perm ((pairsOf Xs).map branchRow) := by
  induction h with
  | nil => exact .refl _
  | cons h _ ih =>
    have p := templateRows_perm h
    simp only [pairsOf, List.flatMap_nil, List.append_nil, List.flatMap_cons, List.map_append] at p ih ⊢
    exact p.append ih

end LinearFiber.EffectiveTables.Output

namespace LinearFiber.EffectiveTables.Selection
open Arithmetic Arithmetic.Transducer Fair Fair.Tape FairIntegration FairReset Padding
open EarlyControl.Directory
variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ)
  {cs : List (Cell (tapeWidth G))} {Xs : List (FairBox m)}

def PreparedTape (cs : List (Cell (tapeWidth G))) (Xs : List (FairBox m)) :=
  List.Forall₂ (Output.Prepared cs) ((slots G).filterMap (Output.active cs)) Xs

theorem tapeRows_perm (h : PreparedTape G cs Xs) :
    (tapeRows G cs).Perm ((pairsOf Xs).map Output.branchRow) := by
  rw [tapeRows, Output.active_rows]
  exact Output.prepared_perm h

theorem longest_eq (h : PreparedTape G cs Xs) :
    Output.longest (tapeRows G cs) = payLen (rowsOf (pairsOf Xs)) := by
  have p := (tapeRows_perm G h).map Output.FullRow.size
  rw [List.map_map] at p
  rw [Output.longest, Output.max_perm p, payLen, payloadLen, rowsOf,
    List.map_map, List.map_map]
  rfl

theorem tag_programs (extra : ℕ) (hc : cs ≠ []) (h : PreparedTape G cs Xs) :
    (Output.decodeTag (Output.makeEntries (slots G) (capacity G)) (tapeTag G extra cs)).Perm
      ((pairsOf Xs).map code) := by
  rw [tapeTag_decode G extra hc]
  have p := (tapeRows_perm G h).map Output.FullRow.prog
  rw [List.map_map] at p
  exact p

theorem padding_bound (extra : ℕ) (h : PreparedTape G cs Xs)
    (hs : ∀ p ∈ pairsOf Xs, padLen (rowsOf (pairsOf Xs)) p.row ≤ radius G extra) :
    Output.BoundedPadding (radius G extra) (tapeRows G cs) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((tapeRows_perm G h).mem_iff.mp hx)
  rw [longest_eq G h]
  exact hs p hp

theorem prepared_output (extra : ℕ) (hc : cs ≠ []) (h : PreparedTape G cs Xs)
    (hs : ∀ p ∈ pairsOf Xs, padLen (rowsOf (pairsOf Xs)) p.row ≤ radius G extra)
    (i : ℕ) (q : Cost.Prog)
    (hq : (Output.decodeTag (Output.makeEntries (slots G) (capacity G))
      (tapeTag G extra cs))[i]? = some q) :
    ∃ p ∈ pairsOf Xs, code p = q ∧ ofBits (tapeMask G extra cs i) =
      padLen (rowsOf (pairsOf Xs)) p.row := by
  rw [tapeTag_decode G extra hc, List.getElem?_map] at hq
  cases hi : (tapeRows G cs)[i]? with
  | none => simp [hi] at hq
  | some x =>
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp
      ((tapeRows_perm G h).mem_iff.mp (List.mem_of_getElem? hi))
    refine ⟨p, hp, ?_, ?_⟩
    · rw [hi, Option.map_some, Option.some.injEq] at hq
      exact hq
    · rw [tapeMask_decode G extra hc (padding_bound G extra h hs) hi, longest_eq G h]
      rfl

/-- Decoded in dispatch order, keeping each program together with its own padding. -/
def dispatchRows (extra : ℕ) (cs : List (Cell (tapeWidth G))) :=
  (Output.decodeTag (Output.makeEntries (slots G) (capacity G)) (tapeTag G extra cs)).mapIdx
    fun i q => (q, ofBits (tapeMask G extra cs i))

theorem dispatchRows_perm (extra : ℕ) (hc : cs ≠ []) (h : PreparedTape G cs Xs)
    (hs : ∀ p ∈ pairsOf Xs, padLen (rowsOf (pairsOf Xs)) p.row ≤ radius G extra) :
    (dispatchRows G extra cs).Perm
      ((pairsOf Xs).map fun p => (code p, padLen (rowsOf (pairsOf Xs)) p.row)) := by
  let f := fun a : Output.FullRow => (a.prog, Output.longest (tapeRows G cs) - a.size)
  have e : dispatchRows G extra cs = (tapeRows G cs).map f := by
    rw [dispatchRows, tapeTag_decode G extra hc, List.mapIdx_eq_iff]
    intro i
    rw [List.getElem?_map, List.getElem?_map]
    cases hi : (tapeRows G cs)[i]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some, tapeMask_decode G extra hc (padding_bound G extra h hs) hi]
      rfl
  rw [e]
  have p := (tapeRows_perm G h).map f
  unfold f at p
  rw [List.map_map, longest_eq G h] at p
  unfold f
  rw [longest_eq G h]
  exact p

open TrialCost

def Active (cs : List (Cell (tapeWidth G))) :=
  (slots G).filterMap (Output.active cs)

theorem active_layout (e : Output.Template (tapeWidth G) m) (he : e ∈ Active G cs) :
    e.widths = (fun j => e.layout.idx (.wid j)) ∧
    e.offsets = (fun i => e.layout.idx (.off i)) := by
  obtain ⟨slot, hs, ht⟩ := List.mem_filterMap.mp he
  have hm : some e ∈ slot.shapes := by
    unfold Output.active at ht
    dsimp only at ht
    split at ht
    · contradiction
    cases hh : slot.shapes[(num slot.tagTrack cs).toNat - 1]? with
    | none => simp [hh] at ht
    | some t =>
      rw [hh] at ht
      change t = some e at ht
      rw [← ht]
      exact List.mem_of_getElem? hh
  obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hs
  obtain ⟨a, _, eq⟩ := List.mem_map.mp hm
  unfold template at eq
  split at eq
  · cases eq
    exact ⟨rfl, rfl⟩
  · contradiction

def Positive (cs : List (Cell (tapeWidth G))) (e : Output.Template (tapeWidth G) m) :=
  ∀ j, 0 < num (e.widths j) cs

def data (cs : List (Cell (tapeWidth G))) (e : Output.Template (tapeWidth G) m)
    (hp : Positive G cs e) : BoxData e.dim m where
  width j := (num (e.widths j) cs).toNat
  width_pos j := by have := hp j; omega
  offset i := num (e.offsets i) cs

theorem prepared_of_tracks (hc : Marked cs)
    (hp : ∀ e ∈ Active G cs, Positive G cs e)
    (hf : ∀ e (he : e ∈ Active G cs), Fits e.shape (data G cs e (hp e he)) cs.length) :
    ∃ Xs, PreparedTape G cs Xs := by
  have build (es : List (Output.Template (tapeWidth G) m)) (sub : es ⊆ Active G cs) :
      ∃ ys, List.Forall₂ (Output.Prepared cs) es ys := by
    induction es with
    | nil => exact ⟨[], .nil⟩
    | cons e es ih =>
      have he := sub (List.mem_cons_self ..)
      obtain ⟨ys, hy⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      obtain ⟨hw, ho⟩ := active_layout G e he
      have enc : Encodes e.layout (data G cs e (hp e he)) cs := by
        refine ⟨hc, fun j => ?_, fun i => ?_⟩
        · change _ = ((num (e.widths j) cs).toNat : ℤ)
          rw [Int.toNat_of_nonneg (hp e he j).le, hw]
        · change _ = num (e.offsets i) cs
          rw [ho]
      exact ⟨⟨_, _, _, _, _, _, enc, hf e he⟩ :: ys,
        .cons ⟨_, enc, hf e he, hw, ho, rfl⟩ hy⟩
  exact build (Active G cs) (fun _ h => h)

/-- The fit and padding assumptions concern the input tracks, independently of the
finite-state computation. No ordering or distinctness of branch programs is assumed. -/
theorem dispatch_of_tracks (extra : ℕ) (hc : Marked cs)
    (hp : ∀ e ∈ Active G cs, Positive G cs e)
    (hf : ∀ e (he : e ∈ Active G cs), Fits e.shape (data G cs e (hp e he)) cs.length)
    (hb : Output.BoundedPadding (radius G extra) (tapeRows G cs)) :
    ∃ Xs, PreparedTape G cs Xs ∧
      (dispatchRows G extra cs).Perm
        ((pairsOf Xs).map fun p => (code p, padLen (rowsOf (pairsOf Xs)) p.row)) := by
  obtain ⟨ys, hy⟩ := prepared_of_tracks G hc hp hf
  refine ⟨ys, hy, dispatchRows_perm G extra (Prepare.ne_nil_of_marked hc) hy ?_⟩
  intro p h
  have hm := (tapeRows_perm G hy).mem_iff.mpr
    (List.mem_map.mpr ⟨p, h, rfl⟩ : Output.branchRow p ∈ (pairsOf ys).map Output.branchRow)
  have bound := hb _ hm
  rw [longest_eq G hy] at bound
  exact bound

end LinearFiber.EffectiveTables.Selection

namespace LinearFiber.EffectiveTables.Packing

/-! ## A marked tape containing the input fields and zero work tracks -/

open Arithmetic Arithmetic.Transducer Prepare TrialCost Fair Fair.Tape FairIntegration
open Selection

variable {w m : ℕ} [NeZero w]

/-- One sign bit above the magnitude bound suffices, including for zero. -/
def write (z : Fin w → ℤ) (n : ℕ) : List (Cell w) :=
  List.ofFn fun i : Fin (n+1) => fun j =>
    if j = 0 then decide (i.val = 0) else (tcBits (n+1) (z j)).getD i false

theorem write_marked (z : Fin w → ℤ) (n : ℕ) : Marked (write z n) := by
  refine ⟨_, _, List.ofFn_succ, by simp, fun c hc => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  simp

theorem write_num (z : Fin w → ℤ) (n : ℕ) (j : Fin w) (hj : j ≠ 0)
    (hz : (z j).natAbs < 2^n) : num j (write z n) = z j := by
  have ht : track j (write z n) = tcBits (n+1) (z j) := by
    apply List.ext_getElem (by simp [track, write])
    intro i h₁ h₂
    simp only [track, write, List.getElem_map, List.getElem_ofFn, hj, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]
  rw [num, ht, sval_tcBits (Nat.succ_pos _)]
  have bound : ((z j).natAbs : ℤ) < 2^n := by exact_mod_cast hz
  unfold InRange
  rw [Nat.succ_sub_one]
  omega

def rowCost (e : Output.Template w m) (z : Fin w → ℤ) (i : Fin m) : ℤ :=
  |z (e.offsets i)| + ∑ j, |e.shape.linear i j| * (2 * ((z (e.widths j)).toNat : ℤ))

def room (es : List (Output.Template w m)) (z : Fin w → ℤ) : ℕ :=
  (∑ j, (z j).natAbs) + (es.map fun e => ∑ i, (rowCost e z i).natAbs).sum

theorem track_small (es : List (Output.Template w m)) (z : Fin w → ℤ) (j : Fin w) :
    (z j).natAbs < 2 ^ (room es z).size := by
  apply lt_of_le_of_lt _ (Nat.size_le.mp le_rfl)
  exact (Finset.single_le_sum (f := fun i => (z i).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (Nat.le_add_right _ _)

theorem row_small (es : List (Output.Template w m)) (z : Fin w → ℤ)
    {e : Output.Template w m} (he : e ∈ es) (i : Fin m) :
    rowCost e z i < 2 ^ (room es z).size := by
  have ha : (rowCost e z i).natAbs ≤ ∑ j, (rowCost e z j).natAbs :=
    Finset.single_le_sum (f := fun j => (rowCost e z j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hb : (∑ j, (rowCost e z j).natAbs) ≤ room es z := by
    apply le_trans _ (Nat.le_add_left _ _)
    apply List.single_le_sum (fun _ _ => Nat.zero_le _)
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hc : (rowCost e z i).natAbs < 2 ^ (room es z).size :=
    lt_of_le_of_lt (ha.trans hb) (Nat.size_le.mp le_rfl)
  have hd : ((rowCost e z i).natAbs : ℤ) < 2 ^ (room es z).size := by exact_mod_cast hc
  omega

variable {k : ℕ} (G : Matrix (Fin k) (Fin m) ℤ)

def templates := (slots G).flatMap fun s => s.shapes.filterMap id

def tape (z : Fin (tapeWidth G) → ℤ) :=
  write z (room (templates G) z).size

theorem marked (z : Fin (tapeWidth G) → ℤ) : Marked (tape G z) := write_marked _ _

theorem value (z : Fin (tapeWidth G) → ℤ) {j : Fin (tapeWidth G)} (hj : j ≠ 0) :
    num j (tape G z) = z j := write_num z _ j hj (track_small _ z j)

theorem active_mem {cs : List (Cell (tapeWidth G))} {e : Output.Template (tapeWidth G) m}
    (he : e ∈ Active G cs) : e ∈ templates G := by
  obtain ⟨s, hs, eq⟩ := List.mem_filterMap.mp he
  refine List.mem_flatMap.mpr ⟨s, hs, List.mem_filterMap.mpr ⟨some e, ?_, rfl⟩⟩
  unfold Output.active at eq
  dsimp only at eq
  split at eq
  · contradiction
  cases hh : s.shapes[(num s.tagTrack cs).toNat - 1]? with
  | none => simp [hh] at eq
  | some t =>
    rw [hh] at eq
    change t = some e at eq
    rw [← eq]
    exact List.mem_of_getElem? hh

theorem fits (z : Fin (tapeWidth G) → ℤ) (e : Output.Template (tapeWidth G) m)
    (he : e ∈ Active G (tape G z)) (hp : Positive G (tape G z) e) :
    Fits e.shape (data G (tape G z) e hp) (tape G z).length := by
  obtain ⟨hw, ho⟩ := active_layout G e he
  have ew (j) : num (e.widths j) (tape G z) = z (e.widths j) :=
    value G z (by rw [hw]; exact e.layout.ne_zero _)
  have eo (i) : num (e.offsets i) (tape G z) = z (e.offsets i) :=
    value G z (by rw [ho]; exact e.layout.ne_zero _)
  have len : (tape G z).length = (room (templates G) z).size + 1 := List.length_ofFn
  simp only [Fits, data, ew, eo, len, Nat.add_sub_cancel]
  constructor
  · intro j
    have h : ((z (e.widths j)).natAbs : ℤ) < 2 ^ (room (templates G) z).size := by
      exact_mod_cast track_small (templates G) z (e.widths j)
    omega
  · exact row_small (templates G) z (active_mem G he)


abbrev Address := Track k m (dimension G) (slotCount G)

def address (a : Address G) : Fin (tapeWidth G) :=
  Fin.castAdd (Tracks.extra m (dimension G)) (trackIdx a)

theorem address_inj : Function.Injective (address G) := by
  intro a b h
  exact trackIdx_injective (Fin.castAdd_injective _ _ h)

theorem address_ne {a : Address G} (ha : a ≠ .mark) : address G a ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  exact trackIdx_ne_zero ha (Fin.ext hv)

structure Fields where
  tag : Fin (slotCount G) → ℕ
  width : Fin (slotCount G) → Fin (dimension G) → ℕ
  positive : ∀ i j, 0 < width i j
  offset : Fin (slotCount G) → Fin m → ℤ

def values (x : Fields G) (j : Fin (tapeWidth G)) : ℤ :=
  ∑ i : Fin (slotCount G),
    ((if address G (.boxTag i) = j then (x.tag i : ℤ) else 0) +
     (∑ t, if address G (.boxWid i t) = j then (x.width i t : ℤ) else 0) +
     (∑ r, if address G (.boxOff i r) = j then x.offset i r else 0))

def pack (x : Fields G) := tape G (values G x)

theorem tag_num (x : Fields G) (i : Fin (slotCount G)) :
    num (address G (.boxTag i)) (pack G x) = (x.tag i : ℤ) := by
  rw [pack, value G _ (address_ne G (by simp))]
  simp [values, (address_inj G).eq_iff]

theorem width_num (x : Fields G) (i : Fin (slotCount G)) (j : Fin (dimension G)) :
    num (address G (.boxWid i j)) (pack G x) = (x.width i j : ℤ) := by
  rw [pack, value G _ (address_ne G (by simp))]
  simp [values, (address_inj G).eq_iff, ite_and]

theorem offset_num (x : Fields G) (i : Fin (slotCount G)) (r : Fin m) :
    num (address G (.boxOff i r)) (pack G x) = x.offset i r := by
  rw [pack, value G _ (address_ne G (by simp))]
  simp [values, (address_inj G).eq_iff, ite_and]

theorem active_positive (x : Fields G) (e : Output.Template (tapeWidth G) m)
    (he : e ∈ Active G (pack G x)) : Positive G (pack G x) e := by
  obtain ⟨s, hs, hm⟩ := List.mem_flatMap.mp (active_mem G he)
  obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hs
  obtain ⟨a, ha, eq⟩ := List.mem_filterMap.mp hm
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
  change template G idx u = some e at eq
  unfold template at eq
  split at eq
  next hl =>
    cases eq
    intro j
    let t : Fin (dimension G) := ⟨j.val, lt_of_lt_of_le j.isLt (shape_dim_le G u.1 u.2 hl)⟩
    change 0 < num (address G (.boxWid idx t)) (pack G x)
    rw [width_num]
    exact_mod_cast x.positive idx t
  · contradiction

theorem pack_prepared (x : Fields G) :
    ∃ Xs, PreparedTape G (pack G x) Xs :=
  prepared_of_tracks G (marked G _) (active_positive G x)
    (fun e he => fits G _ e he _)


/-- A slot carries data for the explicit recovery of a fixed set and a coordinate order. -/
structure InputFor (dim : Finset (Fin m) → List (Fin m) → ℕ) where
  fixed : Finset (Fin m)
  order : List (Fin m)
  perm : order.Perm (List.finRange m)
  boxData : BoxData (dim fixed order) m

abbrev Input := InputFor (m := m) (fun S l => (coordinates (Branches.augMat G S) l).length)

theorem Input.all (x : Input G) : ∀ i, i ∈ x.order :=
  fun i => x.perm.symm.subset (List.mem_finRange i)

def affine (x : Input G) : AffineBox m :=
  (shape G x.fixed x.order (Input.all G x)).box x.boxData

abbrev Assignment := Fin (slotCount G) → Option (Input G)

def fields (a : Assignment G) : Fields G where
  tag i := match a i with
    | none => 0
    | some x => (shapeList m).idxOf (x.fixed, x.order) + 1
  width i j := match a i with
    | none => 1
    | some x => if h : j.val < (coordinates (Branches.augMat G x.fixed) x.order).length
        then x.boxData.width ⟨_, h⟩ else 1
  positive i j := by
    split
    · exact Nat.one_pos
    next x _ =>
      split
      · exact x.boxData.width_pos _
      · exact Nat.one_pos
  offset i r := match a i with
    | none => 0
    | some x => x.boxData.offset r

def prepare (a : Assignment G) := pack G (fields G a)

def slot (idx : Fin (slotCount G)) : Output.Slot (tapeWidth G) m :=
  ⟨address G (.boxTag idx), (shapeList m).map (template G idx)⟩

def readBox (cs : List (Cell (tapeWidth G))) (e : Output.Template (tapeWidth G) m) :
    AffineBox m :=
  e.shape.box {
    width := fun j => max 1 (num (e.widths j) cs).toNat
    width_pos := fun _ => lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
    offset := fun i => num (e.offsets i) cs }

theorem readBox_of_data {cs : List (Cell (tapeWidth G))} (e : Output.Template (tapeWidth G) m)
    (B : BoxData e.dim m) (hw : ∀ j, num (e.widths j) cs = (B.width j : ℤ))
    (ho : ∀ i, num (e.offsets i) cs = B.offset i) :
    readBox G cs e = e.shape.box B := by
  unfold readBox
  apply congrArg e.shape.box
  have ew : (fun j => max 1 (num (e.widths j) cs).toNat) = B.width := by
    funext j
    simp only [hw, Int.toNat_natCast]
    exact max_eq_right (B.width_pos j)
  have eo := funext ho
  cases B
  simp only at ew eo
  subst_vars
  rfl

theorem readBox_eq {cs : List (Cell (tapeWidth G))} {e : Output.Template (tapeWidth G) m}
    {X : FairBox m} (h : Output.Prepared cs e X) : readBox G cs e = X.affine := by
  obtain ⟨B, enc, fit, hw, ho, rfl⟩ := h
  exact readBox_of_data G e B (by rw [hw]; exact enc.width) (by rw [ho]; exact enc.offset)

def inputTemplate (i : Fin (slotCount G)) (x : Input G) : Output.Template (tapeWidth G) m :=
  let Λ := Tracks.slotLayout k m (dimension G) i _ (shape_dim_le G x.fixed x.order (Input.all G x))
  ⟨_, Λ, shape G x.fixed x.order (Input.all G x), fun j => Λ.idx (.wid j),
    fun r => Λ.idx (.off r)⟩

theorem active_slot (a : Assignment G) (i : Fin (slotCount G)) :
    Output.active (prepare G a) (slot G i) = (a i).map (inputTemplate G i) := by
  simp only [Output.active, slot, prepare, tag_num, List.getElem?_map]
  cases hi : a i with
  | none => simp [fields, hi]
  | some x =>
    have mem := mem_shapeList x.fixed x.perm
    simp only [fields, hi, Nat.cast_add, Nat.cast_one,
      show ¬ ((↑((shapeList m).idxOf (x.fixed, x.order)) : ℤ) + 1 ≤ 0) by omega,
      ↓reduceIte]
    rw [show ((↑((shapeList m).idxOf (x.fixed, x.order)) : ℤ) + 1).toNat - 1 =
        (shapeList m).idxOf (x.fixed, x.order) by omega, List.getElem?_idxOf mem]
    simp only [Option.map_some, Option.join_some, template, dite_eq_left (Input.all G x)]
    rfl

theorem input_tracks (a : Assignment G) (i : Fin (slotCount G)) (x : Input G)
    (hi : a i = some x) :
    let e := inputTemplate G i x
    (∀ j, num (e.widths j) (prepare G a) = (x.boxData.width j : ℤ)) ∧
    ∀ r, num (e.offsets r) (prepare G a) = x.boxData.offset r := by
  constructor
  · intro j
    let hd := shape_dim_le G x.fixed x.order (Input.all G x)
    let t : Fin (dimension G) := ⟨j.val, lt_of_lt_of_le j.isLt hd⟩
    change num (address G (.boxWid i t)) (pack G (fields G a)) = _
    rw [width_num]
    simp only [fields, hi, t]
    rw [dite_eq_left (show j.val < (coordinates (Branches.augMat G x.fixed) x.order).length from j.isLt)]
    rfl
  · intro r
    change num (address G (.boxOff i r)) (pack G (fields G a)) = _
    rw [offset_num]
    simp only [fields, hi]

theorem selected (a : Assignment G) (i : Fin (slotCount G)) :
    (Output.active (prepare G a) (slot G i)).map (readBox G (prepare G a)) =
      (a i).map (affine G) := by
  rw [active_slot]
  cases hi : a i with
  | none => rfl
  | some x =>
    obtain ⟨hw, ho⟩ := input_tracks G a i x hi
    exact congrArg some (readBox_of_data G (cs := prepare G a) (inputTemplate G i x)
      x.boxData hw ho)

def boxes (a : Assignment G) :=
  (List.finRange (slotCount G)).filterMap fun i => (a i).map (affine G)

theorem active_boxes (a : Assignment G) :
    (Active G (prepare G a)).map (readBox G (prepare G a)) = boxes G a := by
  change (((List.finRange (slotCount G)).map (slot G)).filterMap
    (Output.active (prepare G a))).map _ = _
  rw [List.map_filterMap, List.filterMap_map, boxes]
  exact List.filterMap_congr fun i _ => selected G a i

theorem read_prepared {cs : List (Cell (tapeWidth G))} {es : List (Output.Template (tapeWidth G) m)}
    {Xs : List (FairBox m)} (h : List.Forall₂ (Output.Prepared cs) es Xs) :
    es.map (readBox G cs) = Xs.map FairBox.affine := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, readBox_eq G h, ih]

theorem prepare_spec (a : Assignment G) :
    Marked (prepare G a) ∧ ∃ Xs, PreparedTape G (prepare G a) Xs ∧
      Xs.map FairBox.affine = boxes G a := by
  obtain ⟨xs, hx⟩ := pack_prepared G (fields G a)
  exact ⟨marked G _, xs, hx, (read_prepared G hx).symm.trans (active_boxes G a)⟩

open EarlyControl.Directory

def baseLength (B : AffineBox m) : ℕ := ∑ j, bits B.den (B.width j) 0

def Close (extra : ℕ) (bs : List (AffineBox m)) : Prop :=
  ∀ B ∈ bs, ∀ C ∈ bs, baseLength C ≤ baseLength B + Selection.limit G + extra

theorem dim_bound (a : Assignment G) (B : AffineBox m) (h : B ∈ boxes G a) :
    B.dim ≤ dimension G := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h
  obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp hi
  exact shape_dim_le G x.fixed x.order (Input.all G x)

theorem pad_bound {a : Assignment G} {Xs : List (FairBox m)}
    (hx : Xs.map FairBox.affine = boxes G a) {extra : ℕ} (h : Close G extra (boxes G a))
    (p : Pair m) (hp : p ∈ pairsOf Xs) :
    padLen (rowsOf (pairsOf Xs)) p.row ≤ Selection.radius G extra := by
  have mem {q : Pair m} (hq : q ∈ pairsOf Xs) : q.1.affine ∈ boxes G a := by
    rw [← hx]
    exact List.mem_map_of_mem (mem_pairsOf hq)
  have hd : p.1.d ≤ dimension G := dim_bound G a _ (mem hp)
  have hdef := (deficit_spec p).2
  have le (q : Pair m) (hq : q ∈ pairsOf Xs) :
      baseline q.1 + deficit p - (baseline p.1 + deficit q) ≤ Selection.radius G extra := by
    have b : baseline q.1 ≤ baseline p.1 + Selection.limit G + extra :=
      h _ (mem hp) _ (mem hq)
    unfold Selection.radius
    omega
  rw [pad_formula _ hp]
  suffices ∀ ns : List ℕ, (∀ n ∈ ns, n ≤ Selection.radius G extra) →
      ns.foldr max 0 ≤ Selection.radius G extra by
    apply this
    intro n hn
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
    exact le q hq
  intro ns
  induction ns with
  | nil => exact fun _ => Nat.zero_le _
  | cons n ns ih =>
    intro hl
    exact max_le (hl n (by simp)) (ih fun t ht => hl t (List.mem_cons_of_mem _ ht))

theorem dispatch (a : Assignment G) (extra : ℕ) (h : Close G extra (boxes G a)) :
    ∃ Xs, PreparedTape G (prepare G a) Xs ∧ Xs.map FairBox.affine = boxes G a ∧
      (dispatchRows G extra (prepare G a)).Perm
        ((pairsOf Xs).map fun p => (code p, padLen (rowsOf (pairsOf Xs)) p.row)) := by
  obtain ⟨hc, xs, hs, hx⟩ := prepare_spec G a
  exact ⟨xs, hs, hx, dispatchRows_perm G extra (ne_nil_of_marked hc) hs (pad_bound G hx h)⟩

def assign (xs : List (Input G)) : Assignment G := fun i => xs[i.val]?

theorem collect {α β : Type} (f : α → β) (xs : List α) (n : ℕ) :
    ((List.finRange n).filterMap fun i => xs[i.val]?.map f) = (xs.take n).map f := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
    cases xs with
    | nil => simp
    | cons a as =>
      simp only [Fin.val_zero, List.getElem?_cons_zero, Option.map_some, List.take_succ_cons,
        List.map_cons]
      exact congrArg (f a :: ·) (ih as)

theorem boxes_assign (xs : List (Input G)) (h : xs.length ≤ slotCount G) :
    boxes G (assign G xs) = xs.map (affine G) := by
  unfold boxes assign
  rw [collect, List.take_of_length_le h]

theorem dispatch_list (xs : List (Input G)) (h : xs.length ≤ slotCount G)
    (extra : ℕ) (hc : Close G extra (xs.map (affine G))) :
    ∃ Xs, PreparedTape G (prepare G (assign G xs)) Xs ∧ Xs.map FairBox.affine = xs.map (affine G) ∧
      (dispatchRows G extra (prepare G (assign G xs))).Perm
        ((pairsOf Xs).map fun p => (code p, padLen (rowsOf (pairsOf Xs)) p.row)) := by
  simpa only [boxes_assign G xs h] using dispatch G (assign G xs) extra
    (by rwa [boxes_assign G xs h])

theorem dispatch_single (x : Input G) :
    ∃ Xs, PreparedTape G (prepare G (assign G [x])) Xs ∧ Xs.map FairBox.affine = [affine G x] ∧
      (dispatchRows G 0 (prepare G (assign G [x]))).Perm
        ((pairsOf Xs).map fun p => (code p, padLen (rowsOf (pairsOf Xs)) p.row)) := by
  apply dispatch_list G [x] (show 0 < slotCount G from pow_pos (threshold_spec G).1 _) 0
  simp [Close]

end LinearFiber.EffectiveTables.Packing

namespace LinearFiber.EffectiveTables.Generation

/-! ## Generating the slots, a sufficient padding radius, and the tag and mask programs -/

open Branches Vertices LinearFiber.Order Density Selection Packing Matrix Residue
variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)

def maxima (i : Fin m) : ℚ :=
  if h : (feasible ℚ G b).Nonempty then (feasible ℚ G b).sup' h fun c => c i else 0

theorem maxima_eq : maxima G b = maxCoord ℚ G b := by
  funext i
  unfold maxima maxCoord
  split <;> rfl

def tree : ℕ → Node m → BranchTree m
  | 0, n => .empty n
  | depth+1, n =>
    if (feasible ℚ (n.mat G) (n.rhs b)).Nonempty then
      let M := maxima (n.mat G) (n.rhs b)
      match (coordinates (n.mat G) (order M)).find? (fun j => decide (M j < (threshold G : ℚ))) with
      | none => .leaf n
      | some j => .split n j ((List.range (⌊M j⌋₊ + 1)).map fun t => tree depth (n.fix j t))
    else .empty n

theorem tree_eq (depth : ℕ) (n : Node m) (hd : kernelDim (n.mat G) < depth) :
    tree G b depth n = buildTree G b (threshold G) n := by
  induction depth generalizing n with
  | zero => omega
  | succ depth ih =>
    rw [tree, buildTree]
    simp only [maxima_eq, coordinates_eq, cmat]
    split
    · split
      next h =>
        split
        · rfl
        · grind
      next j h =>
        split
        · grind
        next j' h' =>
          have eq : j = j' := by grind
          subst j'
          congr 1
          apply List.map_congr_left
          intro t _
          exact ih _ (lt_of_lt_of_le (kernelDim_fix_lt (List.mem_of_find?_eq_some h) t)
            (Nat.le_of_lt_succ hd))
    · rfl

def leaves := (tree G b (dimension G + 1) (Node.root m)).leaves

theorem leaves_eq : leaves G b = branchLeaves G b (threshold G) := by
  unfold leaves branchLeaves rootTree
  rw [tree_eq]
  rw [dimension_eq]
  exact Nat.lt_succ_of_le (Partition.kernelDim_augMat_le G _)

def leafWith (n : Node m) (M : Fin m → ℚ) : Input G :=
  let l := order M
  let P := explicitRecovery (n.mat G) (mem_order M)
  ⟨n.fixed, l, perm_order M, ⟨outerWidth M (coordinates (n.mat G) l).get,
    outerWidth_pos _ _, P.baseNum *ᵥ n.rhs b⟩⟩

def leaf (n : Node m) := leafWith G b n (maxima (n.mat G) (n.rhs b))

theorem leaf_eq (n : Node m) :
    affine G (leaf G b n) =
      outerAffineBox (explicitRecovery (n.mat G)
        (mem_order (maxCoord ℚ (n.mat G) (n.rhs b)))) (n.rhs b) := by
  unfold leaf
  rw [maxima_eq]
  rfl

def hasKey (n : Node m) := decide (boxResidues (affine G (leaf G b n))).Nonempty

def retained := (leaves G b).filter (hasKey G b)
def inputs := (retained G b).map (leaf G b)
def boxes := (inputs G b).map (affine G)
def output := prepare G (assign G (inputs G b))

theorem length_le : (inputs G b).length ≤ slotCount G := by
  rw [inputs, List.length_map, retained, leaves_eq, slotCount, dimension_eq]
  exact (List.length_filter_le _ _).trans (branchLeaves_length_le (threshold_spec G).1)

theorem leaf_fraction (hb : Bornology.IsBounded (relax G b)) {n : Node m}
    (hn : n ∈ leaves G b) :
    let B := (affine G (leaf G b n)).toBox
    B.image = n.fiber G b ∧ Set.InjOn B.out ↑B.validTuples ∧
      ((n.fiber G b).Nonempty ↔ hasKey G b n = true) ∧
      (hasKey G b n = true → 0 < B.validCount ∧
        (Inner.delta m (bound G : ℝ) / (2 * (commonDen G : ℝ))) ^ B.dim *
          (B.size : ℝ) ≤ (B.validCount : ℝ)) := by
  rw [leaves_eq] at hn
  have hb_root : Bornology.IsBounded ((Node.root m).relax G b) := by rwa [relax_root]
  have hbn : Bornology.IsBounded (n.relax G b) := leaf_relax_isBounded hb_root hn
  have hne : (n.relax G b).Nonempty := leaf_relax_nonempty (Node.root m) n hn
  let M := maxCoord ℚ (n.mat G) (n.rhs b)
  let l := order M
  have hl := mem_order M
  have hp := perm_order M
  have hM : ∀ t, (threshold G : ℚ) ≤ M ((select (cmat ℚ (n.mat G)) l).get t) :=
    fun t => leaf_maxCoord_ge (Node.root m) n hn _ (List.get_mem _ _)
  simp only [hasKey, decide_eq_true_eq, leaf_eq]
  suffices ∀ (J : List (Fin m)), J = select (cmat ℚ (n.mat G)) l →
      ∀ P : Recovery (cmat ℚ (n.mat G)) J.get,
      (∀ i, ∑ t, |P.coef i t| ≤ bound G) → P.den ≤ commonDen G →
      let B := (outerAffineBox P (n.rhs b)).toBox
      B.image = n.fiber G b ∧ Set.InjOn B.out ↑B.validTuples ∧
        ((n.fiber G b).Nonempty ↔ (recResidues P (n.rhs b)).Nonempty) ∧
        ((recResidues P (n.rhs b)).Nonempty → 0 < B.validCount ∧
        (Inner.delta m (bound G : ℝ) / (2 * (commonDen G : ℝ))) ^ B.dim *
          (B.size : ℝ) ≤ (B.validCount : ℝ)) by
    exact this _ (coordinates_eq (n.mat G) l) (explicitRecovery (n.mat G) hl)
      (row_le G n.fixed hp hl) (Nat.le_of_dvd (commonDen_pos G) (shape_dvd G n.fixed hp hl))
  rintro J rfl P hc hd
  have r := relax_fraction hbn hne hl (pairwise_order_le M) P
    (show 1 ≤ bound G from le_max_left _ _) hc hd (threshold_spec G).2 hM
  exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2⟩

theorem leaf_spec (hb : Bornology.IsBounded (relax G b)) {n : Node m}
    (hn : n ∈ leaves G b) :
    let B := (affine G (leaf G b n)).toBox
    B.image = n.fiber G b ∧ Set.InjOn B.out ↑B.validTuples ∧
      ((n.fiber G b).Nonempty ↔ hasKey G b n = true) ∧
      (hasKey G b n = true → 0 < B.validCount) := by
  have h := leaf_fraction G b hb hn
  exact ⟨h.1, h.2.1, h.2.2.1, fun hh => (h.2.2.2 hh).1⟩

theorem represents (hb : Bornology.IsBounded (relax G b)) :
    Box.Represents ((boxes G b).map AffineBox.toBox) (fiber G b) := by
  simp only [boxes, inputs, List.map_map, Function.comp_def]
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hB
    exact (leaf_spec G b hb (List.mem_of_mem_filter hn)).2.1
  · rw [List.pairwise_map]
    have pair := pairwise_disjoint_branchLeaves_fiber (E := G) (h := b) (K := threshold G)
    rw [← leaves_eq, List.pairwise_map] at pair
    refine (pair.filter (hasKey G b)).imp_of_mem fun {x y} hx hy hxy => ?_
    rw [(leaf_spec G b hb (List.mem_of_mem_filter hx)).1,
      (leaf_spec G b hb (List.mem_of_mem_filter hy)).1]
    exact hxy
  · rw [fiber_eq_biUnion_leaves (K := threshold G) hb, ← leaves_eq]
    ext x
    simp only [Set.mem_iUnion, List.mem_map, exists_prop]
    constructor
    · rintro ⟨n, hn, hx⟩
      have spec := leaf_spec G b hb hn
      refine ⟨_, ⟨n, List.mem_filter.mpr ⟨hn, spec.2.2.1.mp ⟨x, hx⟩⟩, rfl⟩, ?_⟩
      rwa [spec.1]
    · rintro ⟨_, ⟨n, hn, rfl⟩, hx⟩
      have hm := List.mem_of_mem_filter hn
      rw [(leaf_spec G b hb hm).1] at hx
      exact ⟨n, hm, hx⟩

theorem retained_spec (hb : Bornology.IsBounded (relax G b)) :
    Box.Retained ((boxes G b).map AffineBox.toBox) := by
  simp only [boxes, inputs, List.map_map, Function.comp_def]
  intro B hB
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hB
  obtain ⟨hm, hk⟩ := List.mem_filter.mp hn
  exact (leaf_spec G b hb hm).2.2.2 hk

open AlignedWidths Padding

/-- Removing a nonzero coordinate from a minimal support leaves an independent
column set. Its normal equations recover the vector normalized at that coordinate. -/
theorem residual_normalized {x : Fin m → ℚ} (hx : Elem (cmat ℚ G) x)
    {j : Fin m} (hj : x j ≠ 0) :
    residual G ((AlignedWidths.supp x).erase j) j = (x j)⁻¹ • x := by
  let B := (AlignedWidths.supp x).erase j
  have hb : B ∈ bases G := by
    apply (mem_bases_iff (K := ℚ)).mpr
    intro v hv hz
    apply hx.2.2 v hv
    have sub : AlignedWidths.supp v ⊆ B := by
      intro t ht
      by_contra hn
      exact (AlignedWidths.mem_supp.mp ht) (hz t hn)
    exact lt_of_le_of_lt sub (Finset.erase_ssubset (AlignedWidths.mem_supp.mpr hj))
  have hc : cand ℚ G (fun i => G i j) B =
      (Pi.single j 1 : Fin m → ℚ) - (x j)⁻¹ • x := by
    apply cand_eq_of_support hb
    · rw [mulVec_sub, mulVec_single_one, mulVec_smul, hx.2.1, smul_zero, sub_zero]
      rfl
    intro t ht
    by_cases h : t = j
    · subst t
      simp [hj]
    have ht' : x t = 0 := by
      by_contra hn
      exact ht (Finset.mem_erase.mpr ⟨h, AlignedWidths.mem_supp.mpr hn⟩)
    simp [h, ht']
  rw [Selection.residual, hc, sub_sub_cancel]

def slope := ∑ i : Fin m, ∑ j : Fin m, ∑ S : Finset (Fin m), |residual G (S.erase j) j i|

theorem slope_le : dropConst G ≤ slope G := by
  unfold dropConst elemBound slope
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro S _
  unfold AlignedWidths.ratio
  split
  next h =>
    obtain ⟨hx, hs, hj⟩ := h.choose_spec
    have eq := (congrArg (fun T : Finset (Fin m) => Selection.residual G (T.erase j) j) hs.symm).trans
      (residual_normalized G hx hj)
    rw [eq, Pi.smul_apply, smul_eq_mul,
      abs_mul, abs_inv, div_eq_mul_inv, mul_comm]
  · exact abs_nonneg _

def shift := ⌈(threshold G : ℚ) * (slope G + 1)⌉₊

theorem shift_ge : (threshold G : ℚ) * (dropConst G + 1) ≤ shift G :=
  (mul_le_mul_of_nonneg_left (add_le_add_left (slope_le G) 1)
    (Nat.cast_nonneg (threshold G))).trans (Nat.le_ceil _)

theorem count_le (hb : Bornology.IsBounded (relax G b)) {x y : Node m}
    (hx : x ∈ leaves G b) (hy : y ∈ leaves G b) {a : ℚ} (ha : 0 ≤ a) :
    nodeCount G b x (a + ((kernelDim G * shift G : ℕ) : ℚ)) ≤ nodeCount G b y a := by
  rw [leaves_eq] at hx hy
  have hb' : Bornology.IsBounded ((Node.root m).relax G b) := by rwa [relax_root]
  have L := nodeCount_leaves (shift_ge G) (Node.root m) hb'
  have h₁ := (L x hx (a + ((kernelDim G * shift G : ℕ) : ℚ)) (by positivity)).2
  have h₂ := (L y hy a ha).1
  rw [kernelDim_root] at h₂
  exact h₁.trans h₂

theorem width_le (hb : Bornology.IsBounded (relax G b)) {x y : Node m}
    (hx : x ∈ leaves G b) (hy : y ∈ leaves G b) {r : ℕ} (hr : r < kernelDim G) :
    alignedWidth G b x r ≤ alignedWidth G b y r + kernelDim G * shift G := by
  have pos {n : Node m} (hn : n ∈ leaves G b) (j : Fin m) :
      0 ≤ maxCoord ℚ (n.mat G) (n.rhs b) j := by
    rw [leaves_eq] at hn
    exact Center.maxCoord_nonneg (feasible_nonempty_iff.1 (relax_nonempty_iff.1
      (leaf_relax_nonempty (Node.root m) n hn))) j
  refine le_of_card_filter_le (alignedWidth_anti G b x) (alignedWidth_anti G b y)
    (one_le_alignedWidth G b y) (fun c hc => ?_) hr
  rw [card_alignedWidth (nodeSel_length_le G b x) (fun j _ => pos hx j)
      (show 1 ≤ c + kernelDim G * shift G by omega),
    card_alignedWidth (nodeSel_length_le G b y) (fun j _ => pos hy j) hc]
  have h := count_le G b hb hx hy (a := (c : ℚ)) (Nat.cast_nonneg c)
  push_cast at h ⊢
  exact h

def rounding := fieldLen (dimension G * shift G + 1)
def extra := dimension G * (rounding G + fieldLen (commonDen G))

theorem leaf_len (n : Node m) : boxLen (affine G (leaf G b n)).toBox =
    boxLen (Partition.leafBox G b n) := by
  rw [leaf_eq]
  change (∑ j, fieldLen (outerWidth (maxCoord ℚ (n.mat G) (n.rhs b))
      (coordinates (n.mat G) (Partition.leafOrder G b n)).get j)) = _
  rw [coordinates_eq]
  rfl

theorem len_le (hb : Bornology.IsBounded (relax G b)) {x y : Node m}
    (hx : x ∈ leaves G b) (hy : y ∈ leaves G b) :
    boxLen (affine G (leaf G b x)).toBox ≤
      boxLen (affine G (leaf G b y)).toBox + dimension G * rounding G := by
  rw [leaf_len, leaf_len, BaselineBound.boxLen_leafBox, BaselineBound.boxLen_leafBox,
    rounding, dimension_eq]
  calc
    _ ≤ ∑ r : Fin (kernelDim G), (fieldLen (alignedWidth G b y r) +
        fieldLen (kernelDim G * shift G + 1)) :=
      Finset.sum_le_sum fun r _ => fieldLen_le_add (one_le_alignedWidth G b y r)
        (width_le G b hb hx hy r.isLt)
    _ = _ := by simp [Finset.sum_add_distrib]

theorem base_le (B : AffineBox m) : baseLength B ≤ boxLen B.toBox :=
  Finset.sum_le_sum fun _ _ => BaselineBound.bits_le_fieldLen _ _

theorem len_base (n : Node m) :
    boxLen (affine G (leaf G b n)).toBox ≤
      baseLength (affine G (leaf G b n)) + dimension G * fieldLen (commonDen G) := by
  let B := affine G (leaf G b n)
  have hd : B.dim ≤ dimension G :=
    shape_dim_le G _ _ (Packing.Input.all G (leaf G b n))
  have hden : B.den ≤ commonDen G := Nat.le_of_dvd (commonDen_pos G)
    (shape_dvd G _ (leaf G b n).perm (Packing.Input.all G (leaf G b n)))
  calc
    _ ≤ ∑ j : Fin B.dim, (EarlyControl.Directory.bits B.den (B.width j) 0 +
        fieldLen (commonDen G)) :=
      Finset.sum_le_sum fun _ _ => BaselineBound.fieldLen_le_bits B.den_pos hden _
    _ = baseLength B + B.dim * fieldLen (commonDen G) := by simp [Finset.sum_add_distrib, baseLength]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _

theorem close (hb : Bornology.IsBounded (relax G b)) : Close G (extra G) (boxes G b) := by
  intro B hB C hC
  simp only [boxes, inputs, List.mem_map] at hB hC
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hB
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hC
  have h₁ := base_le (affine G (leaf G b y))
  have h₂ := len_le G b hb (List.mem_of_mem_filter hy) (List.mem_of_mem_filter hx)
  have h₃ := len_base G b x
  rw [extra, Nat.mul_add]
  omega

open Fair Fair.Tape FairIntegration EarlyControl.Directory Arithmetic Arithmetic.Transducer

/-- The program family and all of its bounds are fixed before the right-hand side. -/
def tagProgram (j : ℕ) := Selection.tagPass G (extra G) j
def maskProgram (i j : ℕ) := Selection.maskPass G (extra G) i j

theorem output_spec (hb : Bornology.IsBounded (relax G b)) :
    Marked (output G b) ∧
    ∃ Xs, PreparedTape G (output G b) Xs ∧ Xs.map FairBox.affine = boxes G b ∧
      Box.Represents ((Xs.map FairBox.affine).map AffineBox.toBox) (fiber G b) ∧
      Box.Retained ((Xs.map FairBox.affine).map AffineBox.toBox) ∧
      (dispatchRows G (extra G) (output G b)).Perm
        ((pairsOf Xs).map fun p => (code p, padLen (rowsOf (pairsOf Xs)) p.row)) := by
  obtain ⟨Xs, h, hx, hp⟩ := dispatch_list G (inputs G b) (length_le G b) (extra G) (close G b hb)
  refine ⟨(prepare_spec G _).1, Xs, h, hx, ?_, ?_, hp⟩
  · rw [hx]
    exact represents G b hb
  · rw [hx]
    exact retained_spec G b hb

open Cost

structure Tables where
  directory : List (List Prog)
  tag : List Prog
  masks : List (List Prog)

def tagWidth := fieldLen (Output.makeEntries (slots G) (Selection.capacity G)).length
def maskWidth := fieldLen (Selection.radius G (extra G) + 1)

def tables : Tables where
  directory := Output.makeEntries (slots G) (Selection.capacity G)
  tag := (List.range (tagWidth G)).map fun j => (tagProgram G j).prog
  masks := (List.range (Selection.capacity G)).map fun i =>
    (List.range (maskWidth G)).map fun j => (maskProgram G i j).prog

def tagWord := tapeTag G (extra G) (output G b)
def maskWords := (List.range (Selection.capacity G)).map (tapeMask G (extra G) (output G b))

def assemble (T : Tables) (tag : List Bool) (masks : List (List Bool)) :=
  (Output.decodeTag T.directory tag).mapIdx fun i q => (q, ofBits (masks[i]?.getD []))

theorem assemble_eq :
    assemble (tables G) (tagWord G b) (maskWords G b) =
      dispatchRows G (extra G) (output G b) := by
  let s := readState G (extra G) (output G b)
  have len : (Output.decodeTag (tables G).directory (tagWord G b)).length ≤
      Selection.capacity G := by
    change (Output.decodeTag (Output.makeEntries (slots G) (Selection.capacity G))
      (Output.makeTag (Selection.limit G) (commonDen G) (Selection.period G (extra G))
        (slots G) (Selection.capacity G) s)).length ≤ _
    rw [decode_generated, List.length_map]
    have h := (Output.details_spec (Selection.limit G) (commonDen G)
      (Selection.period G (extra G)) (slots G) _ (slots_fit G) s).1
    rw [slots_length] at h
    exact h
  unfold assemble dispatchRows
  apply List.ext_getElem (by simp only [List.length_mapIdx]; rfl)
  intro i hi _
  rw [List.length_mapIdx] at hi
  have lt := lt_of_lt_of_le hi len
  simp only [List.getElem_mapIdx, maskWords, List.getElem?_map, List.getElem?_eq_getElem
    (show i < (List.range (Selection.capacity G)).length by simpa using lt), List.getElem_range,
    Option.map_some, Option.getD_some]
  rfl

def Reads (ps : List Prog) (bs : List Bool) : Prop :=
  ps.length = bs.length ∧ ∀ (i : ℕ) (hi : i < ps.length) (E : List Bool) (bit : Bool)
    (v : ℕ → Bool), Runs ps[i] ⟨rest (output G b) E, [], bit⟩ v
      ⟨rest (output G b) E, [], bs[i]?.getD false⟩ 0
      (readTime G (extra G) (output G b).length)

theorem tag_reads : Reads G b (tables G).tag (tagWord G b) := by
  constructor
  · simp only [tables, List.length_map, List.length_range, tagWord, tapeTag, Output.makeTag,
      Output.tagBits, length_toBits, tagWidth]
  intro i hi E bit v
  simp only [tables, List.getElem_map, List.getElem_range]
  exact Selection.tagPass_runs G (extra G) i (marked G _) E bit v

theorem masks_read : List.Forall₂ (Reads G b) (tables G).masks (maskWords G b) := by
  unfold tables maskWords
  generalize List.range (Selection.capacity G) = is
  induction is with
  | nil => exact .nil
  | cons i is ih =>
    refine .cons ⟨?_, ?_⟩ ih
    · simp only [List.length_map, List.length_range, tapeMask, Output.makeMask,
        Output.maskBits, length_toBits, maskWidth]
    intro j hj E bit v
    rw [List.getElem_map, List.getElem_range]
    exact Selection.maskPass_runs G (extra G) i j (marked G _) E bit v

/-- Matrix-only finite tables. Each entry reads one bit, preserving the prepared tape.
The decoded pairs carry the full multiplicity of the normalized branches. -/
theorem tables_spec (hb : Bornology.IsBounded (relax G b)) :
    Marked (output G b) ∧ Reads G b (tables G).tag (tagWord G b) ∧
    List.Forall₂ (Reads G b) (tables G).masks (maskWords G b) ∧
    ∃ Xs, PreparedTape G (output G b) Xs ∧
      Box.Represents ((Xs.map FairBox.affine).map AffineBox.toBox) (fiber G b) ∧
      Box.Retained ((Xs.map FairBox.affine).map AffineBox.toBox) ∧
      (assemble (tables G) (tagWord G b) (maskWords G b)).Perm
        ((pairsOf Xs).map fun p => (code p, padLen (rowsOf (pairsOf Xs)) p.row)) := by
  rw [assemble_eq]
  obtain ⟨hc, Xs, ht, _, hr, hn, hp⟩ := output_spec G b hb
  exact ⟨hc, tag_reads G b, masks_read G b, Xs, ht, hr, hn, hp⟩

end LinearFiber.EffectiveTables.Generation

namespace LinearFiber.EffectiveTables.Generation
open Prepare Branches Vertices Selection Packing Matrix

variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)

/-- Evaluate the denominator product used by the rational vertex maps. -/
def vertexScale :=
  ∏ S : Finset (Fin m), ∏ B : Finset (Fin m), ∏ i : Fin m, ∏ r : Fin (k + m),
    (vertexMap ℚ (augMat G S) B i r).den

def scaledVertex (S B : Finset (Fin m)) : Matrix (Fin m) (Fin (k + m)) ℤ :=
  fun i r => ((vertexScale G / (vertexMap ℚ (augMat G S) B i r).den : ℕ) : ℤ) *
    (vertexMap ℚ (augMat G S) B i r).num

def vertexNorm :=
  Finset.univ.sup fun S : Finset (Fin m) =>
    Finset.univ.sup fun B : Finset (Fin m) => matRowBound (scaledVertex G S B)

def offsetNormAt (a : Finset (Fin m) × List (Fin m)) :=
  if h : ∀ i, i ∈ a.2 then matRowBound (explicitRecovery (augMat G a.1) h).baseNum else 0

def offsetNorm := ((shapeList m).map (offsetNormAt G)).sum

def magnitude :=
  (shapeList m).length + 1 + vertexNorm G * threshold G + offsetNorm G * threshold G

theorem fixed_small {n : Node m} (hn : n ∈ leaves G b) :
    ∀ i ∈ n.fixed, n.val i < threshold G := by
  rw [leaves_eq] at hn
  exact leaf_val_lt (E := G) (h := b) (threshold_spec G).1 (Node.root m)
    (by simp [Node.root]) n hn

theorem floor_le {n : Node m} (hn : n ∈ leaves G b) (i : Fin m) :
    ⌊maxima (n.mat G) (n.rhs b) i⌋₊ ≤ vertexNorm G * threshold G * 2 ^ inputLen b := by
  have hf := fixed_small G b hn
  rw [leaves_eq] at hn
  have hne := feasible_nonempty_iff.1 (relax_nonempty_iff.1
    (leaf_relax_nonempty (E := G) (h := b) (K := threshold G) (Node.root m) n hn))
  obtain ⟨c, hc, eq⟩ := exists_feasible_maxCoord hne i
  have hpos := Center.maxCoord_nonneg hne i
  rw [maxima_eq, ← eq]
  rw [← eq] at hpos
  obtain ⟨B, _, rfl⟩ := (mem_feasible.mp hc).1
  have hnorm : matRowBound (vertexNum G n.fixed B) ≤ vertexNorm G := by
    unfold vertexNorm
    apply le_trans _ (Finset.le_sup (f := fun S => Finset.univ.sup fun T =>
      matRowBound (scaledVertex G S T)) (Finset.mem_univ n.fixed))
    exact Finset.le_sup (f := fun T => matRowBound (scaledVertex G n.fixed T)) (Finset.mem_univ B)
  have hz := natAbs_mulVec_augRhs_le (vertexNum G n.fixed B) n b (threshold_spec G).1 hf i
  refine le_trans ?_ (hz.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hnorm)))
  have hd : (1 : ℚ) ≤ vertexDen G := by exact_mod_cast vertexDen_pos G
  have hcand := le_mul_of_one_le_left hpos hd
  rw [← cast_vertexNum_mulVec] at hcand
  have hle := (Nat.floor_le hpos).trans hcand
  have hInt : (⌊cand ℚ (n.mat G) (n.rhs b) B i⌋₊ : ℤ) ≤
      (vertexNum G n.fixed B *ᵥ n.rhs b) i := by exact_mod_cast hle
  omega

theorem input_bounds (x : Packing.Input G) (hx : x ∈ inputs G b) :
    (∀ j, x.boxData.width j ≤ magnitude G * 2 ^ inputLen b) ∧
    (∀ i, (x.boxData.offset i).natAbs ≤ magnitude G * 2 ^ inputLen b) := by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
  have hm := List.mem_of_mem_filter hn
  let M := maxima (n.mat G) (n.rhs b)
  let P := explicitRecovery (n.mat G) (Order.mem_order M)
  have hnorm : matRowBound P.baseNum ≤ offsetNorm G := by
    apply List.single_le_sum (fun _ _ => Nat.zero_le _)
    refine List.mem_map.mpr ⟨(n.fixed, Order.order M), mem_shapeList _ (Order.perm_order M), ?_⟩
    simp only [offsetNormAt, dite_eq_left (Order.mem_order M)]
    rfl
  constructor
  · intro j
    let i := (coordinates (n.mat G) (Order.order M)).get j
    change ⌊M i⌋₊ + 1 ≤ _
    have h : ⌊M i⌋₊ ≤ _ := floor_le G b hm i
    have := Nat.one_le_two_pow (n := inputLen b)
    simp only [magnitude, Nat.add_mul, one_mul]
    omega
  · intro i
    have h := (natAbs_mulVec_augRhs_le P.baseNum n b (threshold_spec G).1
      (fixed_small G b hm) i).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hnorm))
    exact h.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

def fieldData := fields G (assign G (inputs G b))

theorem field_bounds (i : Fin (slotCount G)) :
    let u := magnitude G * 2 ^ inputLen b
    (fieldData G b).tag i ≤ u ∧ (∀ t, (fieldData G b).width i t ≤ u) ∧
      ∀ r, ((fieldData G b).offset i r).natAbs ≤ u := by
  have hu : (shapeList m).length + 1 ≤ magnitude G * 2 ^ inputLen b := by
    have := Nat.one_le_two_pow (n := inputLen b)
    apply le_trans _ (Nat.le_mul_of_pos_right (magnitude G) this)
    unfold magnitude
    omega
  unfold fieldData fields assign
  cases h : (inputs G b)[i.val]? with
  | none => simp [h]; omega
  | some x =>
    have he := input_bounds G b x (List.mem_of_getElem? h)
    have ht := List.idxOf_lt_length_of_mem (mem_shapeList x.fixed x.perm)
    refine ⟨?_, ?_, ?_⟩
    · simp only [h]
      omega
    · intro t
      simp only [h]
      split
      · exact he.1 _
      · omega
    · simpa only [h] using he.2

theorem abs_sum {ι : Type} [Fintype ι] (f : ι → ℤ) (u : ℕ) (hf : ∀ j, (f j).natAbs ≤ u) :
    (∑ j, f j).natAbs ≤ Fintype.card ι * u := by
  have h := Finset.abs_sum_le_sum_abs f (Finset.univ : Finset ι)
  simp only [Int.abs_eq_natAbs] at h
  calc
    _ ≤ ∑ j, (f j).natAbs := by exact_mod_cast h
    _ ≤ ∑ _j : ι, u := Finset.sum_le_sum fun j _ => hf j
    _ = _ := by simp

def trackFactor := slotCount G * ((1 + dimension G + m) * magnitude G)

theorem values_le (j : Fin (tapeWidth G)) :
    (values G (fieldData G b) j).natAbs ≤ trackFactor G * 2 ^ inputLen b := by
  let u := magnitude G * 2 ^ inputLen b
  unfold trackFactor values
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul, Nat.add_mul, one_mul]
  refine (abs_sum _ (u + dimension G * u + m * u) ?_).trans (by simp [u])
  intro i
  obtain ⟨ht, hw, ho⟩ := field_bounds G b i
  apply le_trans (Int.natAbs_add_le _ _)
  apply Nat.add_le_add
  · apply le_trans (Int.natAbs_add_le _ _)
    apply Nat.add_le_add
    · split <;> simp [ht, u]
    · simpa only [Fintype.card_fin] using
        abs_sum (fun t => if address G (.boxWid i t) = j then
          ((fieldData G b).width i t : ℤ) else 0) u (by intro t; split <;> simp [u, hw])
  · simpa only [Fintype.card_fin] using
      abs_sum (fun r => if address G (.boxOff i r) = j then
        (fieldData G b).offset i r else 0) u (by intro r; split <;> simp [u, ho])

section Room
variable {w : ℕ} [NeZero w]

def rowFactor (e : Output.Template w m) (i : Fin m) :=
  1 + ∑ j, (e.shape.linear i j).natAbs * 2

theorem rowCost_le (e : Output.Template w m) (i : Fin m) (z : Fin w → ℤ) (u : ℕ)
    (hz : ∀ j, (z j).natAbs ≤ u) : (rowCost e z i).natAbs ≤ rowFactor e i * u := by
  unfold rowCost rowFactor
  rw [Nat.add_mul, one_mul, Finset.sum_mul]
  have hn : 0 ≤ |z (e.offsets i)| + ∑ j, |e.shape.linear i j| *
      (2 * ((z (e.widths j)).toNat : ℤ)) := by
    exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (by positivity))
  rw [← Int.ofNat_le, Int.natCast_natAbs, abs_of_nonneg hn, Nat.cast_add, Nat.cast_sum]
  apply add_le_add
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast hz (e.offsets i)
  · apply Finset.sum_le_sum
    intro j _
    rw [Int.abs_eq_natAbs, ← mul_assoc]
    have h : (z (e.widths j)).toNat ≤ u := by have := hz (e.widths j); omega
    exact_mod_cast Nat.mul_le_mul_left ((e.shape.linear i j).natAbs * 2) h

def roomFactor (es : List (Output.Template w m)) :=
  w + (es.map fun e => ∑ i, rowFactor e i).sum

theorem room_le (es : List (Output.Template w m)) (z : Fin w → ℤ) (u : ℕ)
    (hz : ∀ j, (z j).natAbs ≤ u) : room es z ≤ roomFactor es * u := by
  unfold room roomFactor
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hz j))
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.add_mul, Finset.sum_mul]
    exact Nat.add_le_add (Finset.sum_le_sum fun i _ => rowCost_le e i z u hz) ih
end Room

def overhead := (roomFactor (templates G) * trackFactor G).size + 1

theorem output_length : (output G b).length ≤ inputLen b + overhead G := by
  let z := values G (fieldData G b)
  change (write z (room (templates G) z).size).length ≤ _
  rw [write, List.length_ofFn, overhead, ← Nat.add_assoc]
  apply Nat.succ_le_succ
  apply Nat.size_le.mpr
  have h := room_le (templates G) z _ (values_le G b)
  rw [← Nat.mul_assoc] at h
  rw [Nat.add_comm (inputLen b), pow_add]
  exact lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity))

open Cost Arithmetic Arithmetic.Transducer

def readsBit (p : Prog) (x : Bool) :=
  ∀ (E : List Bool) (bit : Bool) (v : ℕ → Bool),
    Runs p ⟨rest (output G b) E, [], bit⟩ v ⟨rest (output G b) E, [], x⟩ 0
      (readTime G (extra G) (output G b).length)

theorem reads_each {ps : List Prog} {xs : List Bool} (h : Reads G b ps xs) :
    List.Forall₂ (readsBit G b) ps xs := by
  refine List.forall₂_iff_get.mpr ⟨h.1, ?_⟩
  intro i hi hj
  unfold readsBit
  simpa only [List.get_eq_getElem, List.getElem?_eq_getElem hj, Option.getD_some] using h.2 i hi

def passes := (tables G).tag ++ (tables G).masks.flatten
def message := tagWord G b ++ (maskWords G b).flatten

theorem reads_all : List.Forall₂ (readsBit G b) (passes G) (message G b) := by
  apply List.rel_append (reads_each G b (tag_reads G b))
  have h := masks_read G b
  generalize (tables G).masks = ps, maskWords G b = xs at h ⊢
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact List.rel_append (reads_each G b h) ih

/-- Hold the prefix in finite control until the last read, then emit the whole word. -/
def emit : List Prog → (List Bool → List Bool) → Prog
  | [], k => pushs (k [])
  | p :: ps, k => .seq p (.branch (emit ps (fun l => k (true :: l)))
      (emit ps (fun l => k (false :: l))))

/-- Combine a list of single-bit readers without needing a spare stack.
Each reader must leave the left stack intact. -/
theorem emit_at (L : List Bool) (T : ℕ) {ps : List Prog} {xs : List Bool}
    (h : List.Forall₂ (fun p x => ∀ bit v, Runs p ⟨L, [], bit⟩ v ⟨L, [], x⟩ 0 T) ps xs)
    (f : List Bool → List Bool) :
    Reach (emit ps f) L [] (At L (f xs)) (ps.length * (T + 1) + (f xs).length) := by
  induction h generalizing f with
  | nil => simpa [emit] using reach_pushs (f []) L []
  | @cons p x ps xs h _ ih =>
    intro bit v
    have q := h bit v
    obtain ⟨t, ht, r⟩ := ih (fun l => f (x :: l)) x (shiftBits 0 v)
    refine ⟨t, ht, ?_⟩
    rw [emit, List.length_cons, Nat.succ_mul, show
      ps.length * (T + 1) + (T + 1) + (f (x :: xs)).length =
      T + (ps.length * (T + 1) + (f (x :: xs)).length + 1) by omega]
    cases x <;> exact Runs.seq q (.branch r)

theorem emit_reach (E : List Bool) {ps : List Prog} {xs : List Bool}
    (h : List.Forall₂ (readsBit G b) ps xs) (f : List Bool → List Bool) :
    Reach (emit ps f) (rest (output G b) E) [] (At (rest (output G b) E) (f xs))
      (ps.length * (readTime G (extra G) (output G b).length + 1) + (f xs).length) := by
  exact emit_at _ _ (h.imp fun _ _ r => r E) f

def program := emit (passes G) id

def time := (passes G).length * (readTime G (extra G) (output G b).length + 2)

theorem program_reach (E : List Bool) :
    Reach (program G) (rest (output G b) E) [] (At (rest (output G b) E) (message G b))
      (time G b) := by
  have h := reads_all G b
  have r := emit_reach G b E h id
  simp only [id_eq, ← h.length_eq] at r
  unfold time program
  convert r using 1

def linearFactor :=
  (passes G).length * ((18 * ((reader G (extra G)).code.len + 1) + 11 * tapeWidth G + 6) *
    (1 + overhead G) + 2)

theorem time_le : time G b ≤ linearFactor G * inputLen b := by
  have hn : 1 ≤ (output G b).length :=
    List.length_pos_iff.mpr (ne_nil_of_marked (marked G _))
  have hb := one_le_inputLen b
  have hlen : (output G b).length ≤ (1 + overhead G) * inputLen b := by
    rw [Nat.add_mul, one_mul]
    exact (output_length G b).trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hb) _)
  unfold time linearFactor
  rw [Nat.mul_assoc (passes G).length, Nat.add_mul, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add ((readTime_le G _ _ hn).trans (Nat.mul_le_mul_left _ hlen))
    (Nat.le_mul_of_pos_right _ hb)

/-- Split the emitted mask bits at the statically known word boundaries. -/
def splitWords : List (List Prog) → List Bool → List (List Bool)
  | [], _ => []
  | p :: ps, xs => xs.take p.length :: splitWords ps (xs.drop p.length)

theorem splitWords_eq {ps : List (List Prog)} {xs : List (List Bool)}
    (h : List.Forall₂ (Reads G b) ps xs) : splitWords ps xs.flatten = xs := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [List.flatten_cons, splitWords, h.1, List.take_left, List.drop_left, ih]

def decode (T : Tables) (xs : List Bool) :=
  assemble T (xs.take T.tag.length) (splitWords T.masks (xs.drop T.tag.length))

theorem decode_eq : decode (tables G) (message G b) =
    dispatchRows G (extra G) (output G b) := by
  rw [decode, message, (tag_reads G b).1, List.take_left, List.drop_left,
    splitWords_eq G b (masks_read G b), assemble_eq]

open Fair Fair.Tape FairIntegration EarlyControl.Directory

/-- From the prepared tape, one fixed program emits the complete directory tag and
all padding words in linear time. The output uses no random bits. -/
theorem program_spec (hb : Bornology.IsBounded (relax G b)) (E : List Bool) :
    Reach (program G) (rest (output G b) E) [] (At (rest (output G b) E) (message G b))
      (time G b) ∧ time G b ≤ linearFactor G * inputLen b ∧
    ∃ Xs, PreparedTape G (output G b) Xs ∧
      Box.Represents ((Xs.map FairBox.affine).map AffineBox.toBox) (fiber G b) ∧
      Box.Retained ((Xs.map FairBox.affine).map AffineBox.toBox) ∧
      (decode (tables G) (message G b)).Perm
        ((pairsOf Xs).map fun p => (code p, padLen (rowsOf (pairsOf Xs)) p.row)) := by
  obtain ⟨_, Xs, ht, _, hr, hn, hp⟩ := output_spec G b hb
  rw [decode_eq]
  exact ⟨program_reach G b E, time_le G b, Xs, ht, hr, hn, hp⟩

end LinearFiber.EffectiveTables.Generation

namespace LinearFiber.EffectiveTables.Execution

/-! ## Running the generated program and decoding its final tape -/

open Arithmetic Arithmetic.Transducer Cost TrialCost Fair Fair.Tape FairIntegration FairReset
open EarlyControl EarlyControl.Directory Selection Packing LeftDecode Prepare Padding
variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)

/-- The preparation writes only the input tracks. The whole work suffix is zero. -/
theorem work_zero (x : Fields G) (r : Fin (Tracks.extra m (dimension G)))
    (c : Cell (tapeWidth G)) (hc : c ∈ pack G x) :
    c (Fin.natAdd (numTracks k m (dimension G) (slotCount G)) r) = false := by
  let j := Fin.natAdd (numTracks k m (dimension G) (slotCount G)) r
  have hn (a : Address G) : address G a ≠ j := Bounded.castAdd_ne_natAdd _ _
  have hzero : values G x j = 0 := by simp [values, hn]
  have hj : j ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [j, Fin.val_natAdd, Fin.val_zero, numTracks] at hv
    omega
  have bits (n : ℕ) : tcBits n 0 = List.replicate n false := by
    induction n with
    | zero => rfl
    | succ n ih => simp [tcBits, ih, List.replicate_succ]
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  change (if j = 0 then decide (i.val = 0) else
    (tcBits _ (values G x j)).getD i false) = false
  simp [hj, hzero, bits, List.getD_eq_getElem?_getD, List.getElem?_replicate, Option.getD_eq_iff]
  omega

def outTrack (i : Fin m) : Fin (tapeWidth G) :=
  Fin.natAdd (numTracks k m (dimension G) (slotCount G))
    ⟨3 * dimension G + m + i.val, by unfold Tracks.extra; omega⟩

def result (t : Tape) := outDecode (outTrack G) t

def Ready (X : FairBox m) : Prop :=
  FairBox.Clean X ∧ (∀ E, rest X.cs E = rest (Generation.output G b) E) ∧
    ∀ cs : List (Cell X.w), result G ⟨rest cs [], [], true⟩ =
      fun i => (num (X.Λ.idx (.out i)) cs).toNat

set_option maxHeartbeats 1600000 in
theorem ready {Xs : List (FairBox m)} (h : PreparedTape G (Generation.output G b) Xs)
    {X : FairBox m} (hx : X ∈ Xs) : Ready G b X := by
  have pre : ∃ e ∈ Active G (Generation.output G b),
      Output.Prepared (Generation.output G b) e X := by
    change List.Forall₂ _ (Active G (Generation.output G b)) Xs at h
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    have hi : i.val < (Active G (Generation.output G b)).length :=
      h.length_eq.symm ▸ i.isLt
    exact ⟨_, List.get_mem _ ⟨i.val, hi⟩, h.get hi i.isLt⟩
  obtain ⟨e, he, B, enc, fit, _, _, rfl⟩ := pre
  obtain ⟨s, hs, hm⟩ := List.mem_flatMap.mp (active_mem G he)
  obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hs
  obtain ⟨a, ha, eq⟩ := List.mem_filterMap.mp hm
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
  change template G idx u = some e at eq
  unfold template at eq
  split at eq
  next hl =>
    have hz : ∀ c ∈ Generation.output G b, ∀ r : Fin (Tracks.extra m (dimension G)),
        c (Fin.natAdd (numTracks k m (dimension G) (slotCount G)) r) = false :=
      fun c hc r => work_zero G (Generation.fieldData G b) r c hc
    cases eq
    refine ⟨?_, fun _ => rfl, ?_⟩
    · intro j hj c hc
      simp only [workP, workList, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hj
      rcases hj with ((⟨t, rfl | rfl | rfl⟩ | ⟨r, rfl | rfl⟩) | rfl) <;>
        (simp only [Tracks.slotLayout, Tracks.slotIdx]; apply hz c hc)
    · intro cs
      change List (Cell (tapeWidth G)) at cs
      change outDecode (outTrack G) ⟨rest cs [], [], true⟩ =
        fun i => (num (outTrack G i) cs).toNat
      funext i
      simp [outDecode, leftCells_rest (Nat.pos_of_neZero (tapeWidth G))]
  · contradiction


open Prefix Boundary

def fromRows (xs : List (Prog × ℕ)) : Prog :=
  Family.dispatch (fieldLen xs.length) fun l =>
    match xs[ofBits l]? with
    | none => setBit false
    | some p => checkPad p.2 p.1

theorem fromRows_eq (ps : List (Pair m)) :
    fromRows (ps.map fun p => (code p, padLen (rowsOf ps) p.row)) = control ps := by
  simp only [fromRows, EarlyControl.control, hdrLen, Padding.headerLen, rowsOf, List.length_map]
  congr 1
  funext l
  rw [leaf, List.getElem?_map]
  cases ps[ofBits l]? <;> rfl

theorem reorder {xs : List (Prog × ℕ)} {ps : List (Pair m)}
    (h : xs.Perm (ps.map fun p => (code p, padLen (rowsOf ps) p.row))) :
    ∃ qs, qs.Perm ps ∧ fromRows xs = control qs := by
  let f := fun p : Pair m => (code p, padLen (rowsOf ps) p.row)
  have aux : ∃ qs : List (Pair m), xs = qs.map f ∧ qs.Perm ps :=
    Eq.mpr (congrFun (congrFun (List.eq_map_comp_perm f) xs) ps) h
  obtain ⟨qs, rfl, hp⟩ := aux
  have pay : payLen (rowsOf ps) = payLen (rowsOf qs) :=
    Output.max_perm (((hp.symm.map Pair.row).map RowBox.box).map boxLen)
  refine ⟨qs, hp, ?_⟩
  unfold f padLen
  rw [pay]
  exact fromRows_eq qs


def table (l : List Bool) := fromRows (Generation.decode (Generation.tables G) l)

def attempt : Prog :=
  .seq (Generation.program G) (decodeR (Generation.passes G).length (table G))

def left := rest (Generation.output G b) []

def fixedCost :=
  3 * (Generation.passes G).length + fieldLen (Selection.capacity G) +
    4 * Selection.radius G (Generation.extra G) + 7

theorem overhead_le {Xs : List (FairBox m)} {ps : List (Pair m)}
    (hb : Bornology.IsBounded (relax G b))
    (hx : Xs.map FairBox.affine = Generation.boxes G b)
    (perm : ps.Perm (pairsOf Xs))
    (len : (dispatchRows G (Generation.extra G) (Generation.output G b)).length =
      (pairsOf Xs).length) (ω : ℕ → Bool) :
    3 * (Generation.passes G).length + overhead ps ω ≤ fixedCost G := by
  have size : ps.length ≤ Selection.capacity G := by
    rw [perm.length_eq, ← len, dispatchRows, List.length_mapIdx, tapeTag, decode_generated,
      List.length_map]
    have h := (Output.details_spec (Selection.limit G) (commonDen G)
      (Selection.period G (Generation.extra G)) (slots G) _ (slots_fit G)
      (readState G (Generation.extra G) (Generation.output G b))).1
    rw [slots_length] at h
    exact h
  have head : hdrLen (rowsOf ps) ≤ fieldLen (Selection.capacity G) := by
    simp only [hdrLen, Padding.headerLen, rowsOf, List.length_map]
    exact Nat.size_le_size (Nat.sub_le_sub_right size 1)
  unfold fixedCost overhead
  split
  · omega
  next p hp =>
    have pay : payLen (rowsOf ps) = payLen (rowsOf (pairsOf Xs)) :=
      Output.max_perm (((perm.map Pair.row).map RowBox.box).map boxLen)
    have bound : padLen (rowsOf ps) p.row ≤ Selection.radius G (Generation.extra G) := by
      unfold padLen
      rw [pay]
      have he := boxes_assign G _ (Generation.length_le G b)
      have hc := Generation.close G b hb
      change Close G _ ((Generation.inputs G b).map (affine G)) at hc
      rw [← he] at hc
      exact pad_bound G (hx.trans he.symm) hc p (perm.mem_iff.mp (List.mem_of_getElem? hp))
    rw [Nat.add_assoc (3 * _) (fieldLen _) _, Nat.add_assoc (3 * _) _ _, Nat.add_assoc (fieldLen _) _ _]
    apply Nat.add_le_add_left
    apply Nat.add_le_add head
    exact Nat.add_le_add (Nat.mul_le_mul_left 4 bound) (by split <;> decide)

theorem attempt_data (hb : Bornology.IsBounded (relax G b)) :
    ∃ (Xs : List (FairBox m)) (ps : List (Pair m)),
      PreparedTape G (Generation.output G b) Xs ∧ Xs.map FairBox.affine = Generation.boxes G b ∧
      Box.Represents ((Xs.map FairBox.affine).map AffineBox.toBox) (fiber G b) ∧
      Box.Retained ((Xs.map FairBox.affine).map AffineBox.toBox) ∧ ps.Perm (pairsOf Xs) ∧
      (∀ ω, Generation.time G b + (3 * (Generation.passes G).length + overhead ps ω) ≤
        (Generation.linearFactor G + fixedCost G) * inputLen b) ∧
      ∀ ω bit, ∃ u : Tape, u.right = [] ∧ (u.bit = false → u = ⟨left G b, [], false⟩) ∧
        (resetT ps).result ω = (if u.bit then some (result G u) else none) ∧
        Runs (attempt G) ⟨left G b, [], bit⟩ ω u ((resetT ps).used ω)
          (Generation.time G b + (3 * (Generation.passes G).length +
            ((resetT ps).cost ω + overhead ps ω))) := by
  have place := Generation.program_reach G b []
  obtain ⟨_, Xs, ht, hx, hr, hn, hp⟩ := Generation.output_spec G b hb
  rw [← Generation.decode_eq] at hp
  obtain ⟨ps, perm, eq⟩ := reorder hp
  have ok (p : Pair m) (hp : p ∈ ps) := ready G b ht (mem_pairsOf (perm.mem_iff.mp hp))
  refine ⟨Xs, ps, ht, hx, hr, hn, perm, ?_, ?_⟩
  · intro ω
    have len := hp.length_eq
    rw [Generation.decode_eq, List.length_map] at len
    rw [Nat.add_mul]
    exact Nat.add_le_add (Generation.time_le G b)
      ((overhead_le G b hb hx perm len ω).trans (Nat.le_mul_of_pos_right _ (by
        unfold inputLen; omega)))
  intro ω bit
  have r : RReach (table G (Generation.message G b)) (left G b) [] ω
      (EndState (left G b) ps [] ω) ((resetT ps).used ω)
      ((resetT ps).cost ω + overhead ps ω) := by
    rw [table, eq]
    exact control_runs _ ps [] (fun p h => ⟨(ok p h).1, (ok p h).2.1 []⟩) ω
  have a := rreach_decodeR (f := table G) (Generation.message G b) r
  rw [List.append_nil] at a
  obtain ⟨⟨l, r', z⟩, ⟨el, er⟩, h⟩ := place bit ω
  dsimp only at el er
  subst l r'
  obtain ⟨u, hu, g⟩ := a z
  have done : u.right = [] ∧ (u.bit = false → u = ⟨left G b, [], false⟩) ∧
      (resetT ps).result ω = (if u.bit then some (result G u) else none) := by
    unfold EndState at hu
    cases he : (resetT ps).result ω <;> rw [he] at hu
    · change u = _ at hu
      subst u
      exact ⟨rfl, fun _ => rfl, rfl⟩
    · obtain ⟨p, hp, _, rfl, rfl⟩ := hu
      exact ⟨rfl, by simp, congrArg some ((ok p (List.mem_of_getElem? hp)).2.2 _).symm⟩
  refine ⟨u, done.1, done.2.1, done.2.2, ?_⟩
  rw [attempt, (Generation.reads_all G b).length_eq]
  simpa [left] using Runs.seq h (by rw [shiftBits_zero_eq]; exact g :
    Runs (decodeR (Generation.message G b).length (table G)) _ (shiftBits 0 ω) u
      ((resetT ps).used ω)
      (3 * (Generation.message G b).length + ((resetT ps).cost ω + overhead ps ω)))

theorem attempt_runs (hb : Bornology.IsBounded (relax G b)) :
    ∃ (Xs : List (FairBox m)) (ps : List (Pair m)),
      Box.Represents ((Xs.map FairBox.affine).map AffineBox.toBox) (fiber G b) ∧
      Box.Retained ((Xs.map FairBox.affine).map AffineBox.toBox) ∧ ps.Perm (pairsOf Xs) ∧
      (∀ ω, Generation.time G b + (3 * (Generation.passes G).length + overhead ps ω) ≤
        (Generation.linearFactor G + fixedCost G) * inputLen b) ∧
      ∀ ω bit, ∃ u : Tape, u.right = [] ∧ (u.bit = false → u = ⟨left G b, [], false⟩) ∧
        (resetT ps).result ω = (if u.bit then some (result G u) else none) ∧
        Runs (attempt G) ⟨left G b, [], bit⟩ ω u ((resetT ps).used ω)
          (Generation.time G b + (3 * (Generation.passes G).length +
            ((resetT ps).cost ω + overhead ps ω))) := by
  obtain ⟨Xs, ps, _, _, h⟩ := attempt_data G b hb
  exact ⟨Xs, ps, h⟩

open UnaryModel DecodedRestart MeasureTheory
open scoped ENNReal

theorem represents {Xs : List (FairBox m)} {ps : List (Pair m)}
    (hr : Box.Represents ((Xs.map FairBox.affine).map AffineBox.toBox) (fiber G b))
    (hp : ps.Perm (pairsOf Xs)) :
    Box.Represents ((rowsOf ps).map RowBox.box) (fiber G b) := by
  have h : Box.Represents ((rowsOf (pairsOf Xs)).map RowBox.box) (fiber G b) := by
    rw [rowsOf_pairsOf, map_box_normCode]
    exact Normalize.represents hr
  have e : ((rowsOf ps).map RowBox.box).Perm ((rowsOf (pairsOf Xs)).map RowBox.box) :=
    (hp.map Pair.row).map RowBox.box
  refine ⟨fun B hb => h.injOn B (e.mem_iff.mp hb),
    e.symm.pairwise h.pairwise (fun d => d.symm), ?_⟩
  rw [h.cover]
  simp only [e.mem_iff]

def initial : Tape := ⟨left G b, [], false⟩
def sampler : Prog := restartProg (attempt G)
def budget := (Generation.linearFactor G + fixedCost G) * inputLen b

/-- The trial witness is used only for the proof. The program depends on G alone. -/
theorem simulation_data (hf : (fiber G b).Finite) (hn : (fiber G b).Nonempty) :
    ∃ (ps : List (Pair m)) (a : Attempt (attempt G) (initial G b)),
      (∃ Xs, PreparedTape G (Generation.output G b) Xs ∧
        Xs.map FairBox.affine = Generation.boxes G b ∧ ps.Perm (pairsOf Xs)) ∧
      Box.Represents ((rowsOf ps).map RowBox.box) (fiber G b) ∧
      Decodes a (resetT ps) (result G) ∧
      (∀ v, (a.final v).right = []) ∧
      ∀ v, a.time v ≤ 1 * (resetT ps).cost v + budget G b := by
  have hc : Cone.fiberTrivial G = true := by
    cases h : Cone.fiberTrivial G
    · exact absurd hf ((Cone.fiber_infinite_iff hn).2 h)
    · rfl
  obtain ⟨Xs, ps, ht, hx, hr, _, hp, bound, run⟩ := attempt_data G b (Cone.isBounded_relax hc)
  choose final prop using fun v => run v false
  let a : Attempt (attempt G) (initial G b) := {
    final := final
    used := (resetT ps).used
    time := fun v => Generation.time G b + (3 * (Generation.passes G).length +
      ((resetT ps).cost v + overhead ps v))
    runs := fun v => (prop v).2.2.2
    restore := fun v => (prop v).2.1 }
  refine ⟨ps, a, ⟨Xs, ht, hx, hp⟩, represents G b hr hp, ⟨fun v => (prop v).2.2.1, fun _ => rfl⟩,
    fun v => (prop v).1, ?_⟩
  intro v
  dsimp only [a, budget]
  have := bound v
  omega

theorem simulation (hf : (fiber G b).Finite) (hn : (fiber G b).Nonempty) :
    ∃ (ps : List (Pair m)) (a : Attempt (attempt G) (initial G b)),
      Box.Represents ((rowsOf ps).map RowBox.box) (fiber G b) ∧
      Decodes a (resetT ps) (result G) ∧
      (∀ v, (a.final v).right = []) ∧
      ∀ v, a.time v ≤ 1 * (resetT ps).cost v + budget G b := by
  obtain ⟨ps, a, _, h⟩ := simulation_data G b hf hn
  exact ⟨ps, a, h⟩

open Classical in
theorem sampler_spec (hf : (fiber G b).Finite) (hn : (fiber G b).Nonempty) :
    (∀ x, fairBits {ω | ∃ t n c, Runs (sampler G) (initial G b) ω t n c ∧ result G t = x} =
      if x ∈ fiber G b then ((fiber G b).ncard : ℝ≥0∞)⁻¹ else 0) ∧
    ∃ ps : List (Pair m), Box.Represents ((rowsOf ps).map RowBox.box) (fiber G b) ∧
      ∀ᵐ ω ∂fairBits, ∃ t n c, Runs (sampler G) (initial G b) ω t n c ∧
        (resetT ps).output ω = some (result G t) ∧ (n : ℝ≥0∞) = (resetT ps).totalUsed ω ∧
        (c : ℝ≥0∞) ≤ (resetT ps).totalCost ω +
          ((budget G b : ℝ≥0∞) + 4) * ((resetT ps).trials ω : ℝ≥0∞) + 1 := by
  obtain ⟨ps, a, rep, dec, right, cost⟩ := simulation G b hf hn
  have hr := fun v => (resetT_spec ps v).2
  constructor
  · intro x
    have e := dec.runs_decode_mem_eq rfl right {x}
    have law := uniform_of_mach (rowsOf ps) hr rep x
    simpa [sampler, Set.preimage] using (congrArg fairBits e).trans (by
      simpa [Set.preimage] using law :
      fairBits {ω | ∃ y ∈ ({x} : Set (Fin m → ℕ)), (resetT ps).output ω = some y} = _)
  · have pos := (Trial.fairBits_output_none_iff _).1 (halts_of_mach (rowsOf ps) hr rep hn)
    refine ⟨ps, rep, ?_⟩
    simpa only [Nat.cast_one, one_mul, sampler] using dec.ae_runs rfl right cost pos

end LinearFiber.EffectiveTables.Execution

namespace LinearFiber.EffectiveTables.Execution

/-! ## Uniform bounds on the success probability, expected steps and expected random bits -/

open Fair Fair.Tape FairIntegration FairReset Selection Packing TrialCost Density Branches _root_.LinearFiber.Inner
open scoped ENNReal
variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)

noncomputable def density := (delta m (bound G : ℝ) / (2 * (commonDen G : ℝ))) ^ dimension G

theorem density_pos : 0 < density G := by
  unfold density
  rw [dimension_eq]
  rcases Nat.eq_zero_or_pos (kernelDim G) with hd | hd
  · simp [hd]
  have hm := Partition.pos_of_kernelDim_pos hd
  have hc : (0 : ℝ) < (bound G : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (show (1 : ℚ) ≤ bound G from le_max_left _ _))
  have hδ := delta_pos hm hc
  have hD := commonDen_pos G
  positivity

theorem dim {B : AffineBox m} (h : B ∈ Generation.boxes G b) : B.dim ≤ dimension G := by
  apply dim_bound G (assign G (Generation.inputs G b)) B
  rw [boxes_assign G _ (Generation.length_le G b)]
  exact h

theorem density_bound (hb : Bornology.IsBounded (relax G b)) :
    Box.DensityBound ((Generation.boxes G b).map AffineBox.toBox) (density G) := by
  intro B hB
  obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hB
  have hd := dim G b hP
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hP
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hn, hk⟩ := List.mem_filter.mp hn
  refine le_trans ?_ ((Generation.leaf_fraction G b hb hn).2.2.2 hk).2
  have hC : (1 : ℝ) ≤ (bound G : ℝ) := by
    exact_mod_cast (show (1 : ℚ) ≤ bound G from le_max_left _ _)
  have hδ := delta_nonneg (m := m) (show 0 ≤ (bound G : ℝ) by linarith)
  have hD : (1 : ℝ) ≤ commonDen G := by exact_mod_cast commonDen_pos G
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity)
    ((div_le_one (by linarith)).2 (by linarith [delta_le_one m hC])) hd) (by positivity)

/-- Evaluate the finite maximum without using the noncomputable declaration maxKOn. -/
def residueWork (e : Output.Template (tapeWidth G) m) : ℕ :=
  let Λ := e.layout
  let F := e.shape
  let w := tapeWidth G
  Finset.univ.sup fun r : Fin e.dim → Fin F.den =>
    let κ := fun j => (r j).val
    prepAllK Λ F κ + (testK Λ F κ + roundK Λ F κ + 9) +
      phaseCK Λ F κ + (4 * w + (2 * (extCells F * w + w) + 3))

theorem residueWork_eq (e : Output.Template (tapeWidth G) m) :
    residueWork G e = maxKOn e.layout e.shape := rfl

def weight (e : Output.Template (tapeWidth G) m) : ℕ :=
  (1 + ∑ i, ∑ j, (e.shape.linear i j).natAbs * e.shape.den) +
    residueWork G e + extCells e.shape +
    restoreConst (w := tapeWidth G) (extCells e.shape)

def scale := ((templates G).map (weight G)).sum

theorem scales {Xs : List (FairBox m)} (ht : PreparedTape G (Generation.output G b) Xs)
    {X : FairBox m} (hx : X ∈ Xs) :
    X.affine.den ^ X.affine.dim ≤ commonDen G ^ dimension G ∧
    coefBound X.affine ≤ scale G ∧ X.cs.length ≤ inputLen b + Generation.overhead G ∧
    maxKOn X.Λ X.F ≤ scale G ∧ extCells X.F ≤ scale G ∧
    restoreConst (w := X.w) (extCells X.F) ≤ scale G := by
  have pre : ∃ e ∈ Active G (Generation.output G b),
      Output.Prepared (Generation.output G b) e X := by
    change List.Forall₂ _ (Active G (Generation.output G b)) Xs at ht
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    have hi : i.val < (Active G (Generation.output G b)).length :=
      ht.length_eq.symm ▸ i.isLt
    exact ⟨_, List.get_mem _ ⟨i.val, hi⟩, ht.get hi i.isLt⟩
  obtain ⟨e, he, B, enc, fit, _, _, rfl⟩ := pre
  have hm := active_mem G he
  have w : weight G e ≤ scale G :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := weight G) hm)
  obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp hm
  obtain ⟨a, ha, eq⟩ := List.mem_filterMap.mp h
  change a = some e at eq
  subst a
  refine ⟨slots_fit G s hs e ha, ?_, Generation.output_length G b, ?_⟩
  · exact le_trans (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (Nat.le_add_right _ _)) w
  · unfold weight at w
    rw [residueWork_eq] at w
    change maxKOn e.layout e.shape ≤ scale G ∧ extCells e.shape ≤ scale G ∧
      restoreConst (w := tapeWidth G) (extCells e.shape) ≤ scale G
    exact ⟨by omega, by omega, by omega⟩


open Boundary Padding Prefix Cost UnaryModel DecodedRestart MeasureTheory

noncomputable def rounds := ((dimension G : ℝ) + m) * (2 * dimension G + (scale G : ℝ))

def step (n : ℕ) :=
  scale G * (n + Generation.overhead G + scale G) +
    (scale G * (n + Generation.overhead G) + 4)

def words (n : ℕ) := Selection.capacity G + dimension G * (n + Generation.overhead G)

noncomputable def target := (2 : ℝ) ^ (dimension G + 1) * Selection.capacity G * (density G)⁻¹

theorem estimates (hb : Bornology.IsBounded (relax G b)) (hn : (fiber G b).Nonempty)
    {c : ℕ} (hc : target G ≤ 2 ^ c) {Xs : List (FairBox m)} {ps : List (Pair m)}
    (ht : PreparedTape G (Generation.output G b) Xs)
    (hx : Xs.map FairBox.affine = Generation.boxes G b) (perm : ps.Perm (pairsOf Xs))
    (rep : Box.Represents ((rowsOf ps).map RowBox.box) (fiber G b)) :
    (2⁻¹ : ℝ≥0∞) ^ c ≤ (resetT ps).succProb ∧
    (∫⁻ ω, (resetT ps).totalUsed ω ∂fairBits) ≤
      ENNReal.ofReal (Real.logb 2 (fiber G b).ncard +
        (c + 1 + ((Selection.capacity G : ℝ) + 2 + 2 * dimension G * rounds G) * 2 ^ c)) ∧
    (∫⁻ ω, (resetT ps).totalCost ω ∂fairBits) ≤
      ((words G (inputLen b) + 2 + step G (inputLen b) : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal (2 * rounds G) + 2) * ENNReal.ofReal (2 ^ c) := by
  let bs := Xs.map FairBox.affine
  have hlen : Xs.length ≤ slotCount G := by
    rw [← List.length_map (f := FairBox.affine), hx, Generation.boxes, List.length_map]
    exact Generation.length_le G b
  have hd (X : FairBox m) (h : X ∈ Xs) : X.affine.dim ≤ dimension G :=
    dim G b (hx ▸ List.mem_map_of_mem h)
  have den (X : FairBox m) (h : X ∈ Xs) := (scales G b ht h).1
  have hmd : Box.maxDim (Normalize.boxes bs) ≤ dimension G :=
    Normalize.dimension.trans (Fair.maxDim_le fun B hB => by
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hB
      obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hP
      exact hd X hX)
  have cnt : (Normalize.boxes bs).length ≤ Selection.capacity G :=
    (Normalize.count fun P hP => by
      obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hP
      exact den X hX).trans (Nat.mul_le_mul_right _ (by simpa [bs] using hlen))
  have r : Box.Represents (bs.map AffineBox.toBox) (fiber G b) := by
    unfold bs
    rw [hx]
    exact Generation.represents G b hb
  have size : Box.SizeBound (bs.map AffineBox.toBox) (density G)⁻¹ (fiber G b) := by
    unfold bs
    rw [hx]
    exact (density_bound G b hb).sizeBound (density_pos G) (Generation.represents G b hb)
  have rate := Normalize.rate (c := c) r hn size (by
    refine le_trans ?_ hc
    unfold target
    have := density_pos G
    gcongr
    norm_num)
  have pm := perm.map Pair.row
  have he : hdrLen (rowsOf ps) = hdrLen (rowsOf (pairsOf Xs)) := by
    simp only [hdrLen, Padding.headerLen, rowsOf, List.length_map, perm.length_eq]
  have leq : len (rowsOf ps) = len (rowsOf (pairsOf Xs)) := by
    rw [len_eq, len_eq, he]
    exact congrArg (_ + ·) (Output.max_perm ((pm.map RowBox.box).map boxLen))
  have head : hdrLen (rowsOf ps) ≤ Selection.capacity G := by
    rw [he, hdrLen, rowsOf_pairsOf, map_box_normCode]
    exact (fieldLen_le_self _).trans cnt
  have hq : len (rowsOf ps) ≤ c + Nat.clog 2 (fiber G b).ncard := by
    rw [leq, rowsOf_pairsOf, len_normCode]
    exact rate.1
  have hp : (2⁻¹ : ℝ≥0∞) ^ c ≤ (fairTrial (rowsOf ps)).succProb := by
    rw [fairTrial_succProb _ rep, Boundary.natCast_mul_two_inv_pow, leq, rowsOf_pairsOf,
      len_normCode, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal rate.2
  have rs (R : RowBox (Fin m → ℕ)) (hR : R ∈ rowsOf ps) :
      R.box.dim ≤ dimension G ∧ roundConst R.rows ≤ rounds G := by
    have hm : R ∈ rowsOf (pairsOf Xs) := pm.mem_iff.mp hR
    rw [rowsOf_pairsOf] at hm
    obtain ⟨P, hP, r, rfl⟩ := mem_normCode hm
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hP
    refine ⟨hd X hX, (roundConst_normRows_le X.affine).trans ?_⟩
    unfold rounds
    gcongr
    all_goals first | exact hd X hX | exact (scales G b ht hX).2.1
  have cost (p : Pair m) (h : p ∈ ps) :
      p.1.K p.2 * (p.1.cs.length + extCells p.1.F) +
      (restoreConst (w := p.1.w) (extCells p.1.F) * p.1.cs.length + 4) ≤ step G (inputLen b) := by
    obtain ⟨_, _, l, u, e, z⟩ := scales G b ht (mem_pairsOf (perm.mem_iff.mp h))
    have hk := (fairBox_K_le_maxKOn p.2).trans u
    unfold step
    gcongr
  have hl : len (rowsOf ps) ≤ words G (inputLen b) := by
    rw [leq]
    exact len_rowsOf_pairsOf_le Xs hlen den hd (fun X h => (scales G b ht h).2.2.1)
  have pos : 0 ≤ rounds G := by unfold rounds; positivity
  obtain ⟨_, _, bits, time⟩ := resetT_refinement ps rep hn pos hq hp
    (fun R h => (rs R h).1) (fun R h => (rs R h).2) cost
  refine ⟨?_, bits.trans ?_, time.trans ?_⟩
  · rw [succProb_eq_of_mach _ (fun ω => (resetT_spec ps ω).2)]
    exact hp
  · gcongr
  · gcongr

def unitWork := words G 1 + 2 + step G 1

theorem work_le (n : ℕ) (hn : 1 ≤ n) :
    words G n + 2 + step G n ≤ unitWork G * n := by
  have base (x : ℕ) : x ≤ x * n := Nat.le_mul_of_pos_right _ hn
  unfold unitWork step words
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (base _)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (base _) _))) (base _))
    (Nat.add_le_add (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.add_le_add_left (base _) _) (base _)))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left (base _) _)) (base _)))

noncomputable def timeFactor (c : ℕ) :=
  unitWork G * (⌈2 * rounds G⌉₊ + 2) * 2 ^ c +
    (Generation.linearFactor G + fixedCost G + 4) * 2 ^ c + 1

theorem expected_cost {c : ℕ} {ps : List (Pair m)} {a : Attempt (attempt G) (initial G b)}
    (dec : Decodes a (resetT ps) (result G))
    (cost : ∀ v, a.time v ≤ 1 * (resetT ps).cost v + budget G b)
    (hp : (2⁻¹ : ℝ≥0∞) ^ c ≤ (resetT ps).succProb)
    (ht : (∫⁻ ω, (resetT ps).totalCost ω ∂fairBits) ≤
      ((words G (inputLen b) + 2 + step G (inputLen b) : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal (2 * rounds G) + 2) * ENNReal.ofReal (2 ^ c)) :
    (∫⁻ ω, restartTime a ω ∂fairBits) ≤ ((timeFactor G c * inputLen b : ℕ) : ℝ≥0∞) := by
  have htime := dec.lintegral_restartTime_le cost
  rw [← Trial.lintegral_totalCost, Nat.cast_one, one_mul] at htime
  have inv : (resetT ps).succProb⁻¹ ≤ ((2^c : ℕ) : ℝ≥0∞) := by
    simpa [ENNReal.inv_pow] using ENNReal.inv_le_inv.mpr hp
  have hc : ENNReal.ofReal (2 * rounds G) ≤ (⌈2 * rounds G⌉₊ : ℝ≥0∞) := by
    simpa using ENNReal.ofReal_le_ofReal (Nat.le_ceil (2 * rounds G))
  have pow : ENNReal.ofReal (2 ^ c) = ((2 ^ c : ℕ) : ℝ≥0∞) := by simp
  rw [pow] at ht
  have pos : 1 ≤ inputLen b := by unfold inputLen; omega
  refine htime.trans (le_trans (add_le_add (add_le_add (ht.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hc le_rfl) bot_le) bot_le))
    (mul_le_mul_of_nonneg_left inv bot_le)) le_rfl) ?_)
  norm_cast
  have hb : budget G b + 4 ≤ (Generation.linearFactor G + fixedCost G + 4) * inputLen b := by
    rw [budget, Nat.add_mul _ 4]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _
  unfold timeFactor
  conv_rhs => rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm _ (2^c),
    Nat.mul_right_comm (Generation.linearFactor G + fixedCost G + 4) (2^c),
    Nat.mul_right_comm (unitWork G)]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (work_le G _ pos)))
    (Nat.mul_le_mul_right _ hb)) pos

/-- A natural upper bound for the reciprocal success probability before rounding. -/
def rateBound :=
  2 ^ (dimension G + 1) * Selection.capacity G * (2 * threshold G) ^ dimension G

def exponent := (rateBound G).size

theorem target_le : target G ≤ 2 ^ exponent G := by
  have ht : (commonDen G : ℝ) / Inner.delta m (bound G : ℝ) ≤ (threshold G : ℝ) := by
    have h := (threshold_spec G).2
    unfold Inner.delta at h ⊢
    exact_mod_cast h
  have hi : (density G)⁻¹ ≤ ((2 : ℝ) * threshold G) ^ dimension G := by
    rw [density, ← inv_pow, inv_div, mul_div_assoc]
    have hn : 0 ≤ (bound G : ℝ) := by
      exact_mod_cast (show (0 : ℚ) ≤ bound G from le_trans zero_le_one (le_max_left _ _))
    have hδ := Inner.delta_nonneg (m := m) hn
    exact pow_le_pow_left₀ (by positivity) (by gcongr) _
  calc
    target G ≤ (rateBound G : ℝ) := by
      unfold target rateBound
      push_cast
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ 2 ^ exponent G := by exact_mod_cast (Nat.lt_size_self (rateBound G)).le

def roundBound := (dimension G + m) * (2 * dimension G + scale G)

theorem rounds_eq : rounds G = (roundBound G : ℝ) := by
  simp [rounds, roundBound]

def bitAllowance :=
  exponent G + 1 + (Selection.capacity G + 2 + 2 * dimension G * roundBound G) * 2 ^ exponent G

def stepFactor :=
  unitWork G * (2 * roundBound G + 2) * 2 ^ exponent G +
    (Generation.linearFactor G + fixedCost G + 4) * 2 ^ exponent G + 1

theorem stepFactor_eq : stepFactor G = timeFactor G (exponent G) := by
  have h : ⌈2 * rounds G⌉₊ = 2 * roundBound G := by
    rw [rounds_eq, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Nat.ceil_natCast]
  rw [timeFactor, h, stepFactor]

/-- All numerical bounds are evaluated from the same matrix as the program. -/
theorem generated_complexity (hf : (fiber G b).Finite) (hn : (fiber G b).Nonempty) :
    ∃ bits time : (ℕ → Bool) → ℝ≥0∞,
      (∀ᵐ ω ∂fairBits, ∃ t n c, Runs (sampler G) (initial G b) ω t n c ∧
        bits ω = n ∧ time ω = c) ∧
      (∫⁻ ω, bits ω ∂fairBits) ≤ ENNReal.ofReal (Real.logb 2 (fiber G b).ncard + bitAllowance G) ∧
      (∫⁻ ω, time ω ∂fairBits) ≤ ((stepFactor G * inputLen b : ℕ) : ℝ≥0∞) := by
  have hc := target_le G
  rw [stepFactor_eq]
  obtain ⟨ps, a, ⟨Xs, ht, hx, perm⟩, rep, dec, right, cost⟩ := simulation_data G b hf hn
  have trivial : Cone.fiberTrivial G = true := by
    cases h : Cone.fiberTrivial G
    · exact absurd hf ((Cone.fiber_infinite_iff hn).2 h)
    · rfl
  obtain ⟨hp, bits, time⟩ := estimates G b (Cone.isBounded_relax trivial) hn hc ht hx perm rep
  refine ⟨(resetT ps).totalUsed, restartTime a, ?_, ?_, expected_cost G b dec cost hp time⟩
  rotate_left
  · simpa only [bitAllowance, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, rounds_eq] using bits
  have pos : (resetT ps).succProb ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (pos_iff_ne_zero.mpr (pow_ne_zero (exponent G) (by norm_num)) : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞)^(exponent G)) hp)
  filter_upwards [dec.ae_runs rfl right cost pos] with ω hw
  obtain ⟨t, n, d, hr, _, hu, _⟩ := hw
  exact ⟨t, n, d, hr, hu.symm, (dec.of_runs rfl right hr).2.2⟩

/-- Expected bit and time bounds for actual runs from the generated tape. -/
theorem sampler_complexity :
    ∃ (C : ℕ) (D : ℝ), ∀ b, (fiber G b).Finite → (fiber G b).Nonempty →
      ∃ bits time : (ℕ → Bool) → ℝ≥0∞,
        (∀ᵐ ω ∂fairBits, ∃ t n c, Runs (sampler G) (initial G b) ω t n c ∧
          bits ω = n ∧ time ω = c) ∧
        (∫⁻ ω, bits ω ∂fairBits) ≤ ENNReal.ofReal (Real.logb 2 (fiber G b).ncard + D) ∧
        (∫⁻ ω, time ω ∂fairBits) ≤ ((C * inputLen b : ℕ) : ℝ≥0∞) := by
  exact ⟨stepFactor G, bitAllowance G, fun b => generated_complexity G b⟩


/-- The preparer may have any input encoding. Its final tape and zero draws
are sufficient for the exact run correspondence. -/
theorem prepend_iff {P : Prog} {s t : Tape} {ω : ℕ → Bool} {d n c : ℕ}
    (h : Runs P s ω (initial G b) 0 d) :
    Runs (.seq P (sampler G)) s ω t n c ↔
      ∃ z, Runs (sampler G) (initial G b) ω t n z ∧ c = d + z := by
  constructor
  · intro run
    cases run with
    | seq prep tail =>
      obtain ⟨rfl, rfl, rfl⟩ := h.unique prep
      rw [shiftBits_zero_eq] at tail
      simp only [Nat.zero_add]
      exact ⟨_, tail, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    simpa using Runs.seq h (by rw [shiftBits_zero_eq]; exact hz :
      Runs (sampler G) (initial G b) (shiftBits 0 ω) t n z)

open Classical in
theorem with_preparation (hf : (fiber G b).Finite) (hn : (fiber G b).Nonempty)
    {P : Prog} {s : Tape} {d L : ℕ} (prep : ∀ ω, Runs P s ω (initial G b) 0 d)
    (cost : d ≤ L * inputLen b) :
    (∀ x, fairBits {ω | ∃ t n c, Runs (.seq P (sampler G)) s ω t n c ∧ result G t = x} =
      if x ∈ fiber G b then ((fiber G b).ncard : ℝ≥0∞)⁻¹ else 0) ∧
    ∃ bits time : (ℕ → Bool) → ℝ≥0∞,
      (∀ᵐ ω ∂fairBits, ∃ t n c, Runs (.seq P (sampler G)) s ω t n c ∧
        bits ω = n ∧ time ω = c) ∧
      (∫⁻ ω, bits ω ∂fairBits) ≤ ENNReal.ofReal (Real.logb 2 (fiber G b).ncard + bitAllowance G) ∧
      (∫⁻ ω, time ω ∂fairBits) ≤ (((L + stepFactor G) * inputLen b : ℕ) : ℝ≥0∞) := by
  constructor
  · intro x
    rw [← (sampler_spec G b hf hn).1 x]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, n, c, run, eq⟩
      obtain ⟨z, tail, _⟩ := (prepend_iff G b (prep ω)).mp run
      exact ⟨t, n, z, tail, eq⟩
    · rintro ⟨t, n, z, tail, eq⟩
      exact ⟨t, n, d + z, (prepend_iff G b (prep ω)).mpr ⟨z, tail, rfl⟩, eq⟩
  · obtain ⟨bits, time, runs, hb, ht⟩ := generated_complexity G b hf hn
    refine ⟨bits, fun ω => d + time ω, ?_, hb, ?_⟩
    · filter_upwards [runs] with ω hw
      obtain ⟨t, n, z, tail, hu, hc⟩ := hw
      refine ⟨t, n, d + z, (prepend_iff G b (prep ω)).mpr ⟨z, tail, rfl⟩, hu, ?_⟩
      rw [hc, Nat.cast_add]
    · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        Nat.add_mul, Nat.cast_add]
      exact add_le_add (by exact_mod_cast cost) ht

end LinearFiber.EffectiveTables.Execution

/-! ## Explicit state and output tables

The program generator above can use the expressions for the transition and output functions
directly. Here we also give a table representation with one row for every state and a column
for every cell. Recompiling it gives the very same generated program. The enumeration is
finite and can be arbitrarily large.
-/
namespace LinearFiber.EffectiveTables.Numbering
variable {S T : Type}

/-- Enumerate all states in code order. The entry at position i uses the explicit inverse
of the numbering at i. No test for whether the state occurs on a prepared tape is needed. -/
def tabulate (a : Numbering S) (f : S → T) : List T :=
  List.ofFn fun i => f (a.index.symm i)

theorem length_tabulate (a : Numbering S) (f : S → T) :
    (a.tabulate f).length = a.count := List.length_ofFn

theorem get_tabulate (a : Numbering S) (f : S → T) (s : S) :
    (a.tabulate f)[(a.index s).val]? = some (f s) := by
  simp [tabulate, (a.index s).isLt]

def unrank (a : Numbering S) (fallback : S) (i : ℕ) : S :=
  if h : i < a.count then a.index.symm ⟨i, h⟩ else fallback

theorem unrank_index (a : Numbering S) (fallback s : S) :
    a.unrank fallback (a.index s).val = s := by
  simp [unrank, (a.index s).isLt]

end LinearFiber.EffectiveTables.Numbering

namespace LinearFiber.EffectiveTables.Signature
open Arithmetic Arithmetic.Transducer Cost Padding

/-- One row for one register state. Each column of next is a state number. -/
structure Row where
  next : List ℕ
  output : Output.Details

/-- A finite data representation. The table contains no functions, proofs, or input tapes. -/
structure Data where
  directory : List (List Prog)
  rows : List Row

variable (L D P W : ℕ)

abbrev State := Registers.Bank L D P W

def states : Numbering (State L D P W) := Numbering.registers L D P W
def cells : Numbering (Cell W) := Numbering.table (Numbering.fin W) Numbering.bool

variable (hD : 0 < D) (hP : 0 < P)
  (out : State L D P W → Output.Details)

def rowFor (s : State L D P W) : Row :=
  ⟨(cells W).tabulate fun c =>
    ((states L D P W).index (Registers.advance L D P W hD hP s c)).val, out s⟩

def build (dir : List (List Prog)) : Data :=
  ⟨dir, (states L D P W).tabulate (rowFor L D P W hD hP out)⟩

variable (dir : List (List Prog))

theorem build_size :
    let data := build L D P W hD hP out dir
    data.rows.length = (states L D P W).count ∧
    ∀ r ∈ data.rows, r.next.length = 2 ^ W ∧ ∀ n ∈ r.next, n < data.rows.length := by
  simp only [build, Numbering.length_tabulate]
  refine ⟨trivial, ?_⟩
  intro r hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  refine ⟨?_, ?_⟩
  · rw [rowFor, Numbering.length_tabulate]
    rfl
  · intro n hn
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hn
    exact Fin.isLt _

def row (data : Data) (s : State L D P W) :=
  (data.rows[((states L D P W).index s).val]?).getD ⟨[], []⟩

def next (data : Data) (s : State L D P W) (c : Cell W) :=
  (states L D P W).unrank none
    (((row L D P W data s).next[((cells W).index c).val]?).getD 0)

theorem row_build (s : State L D P W) :
    row L D P W (build L D P W hD hP out dir) s = rowFor L D P W hD hP out s := by
  simp only [row, build, Numbering.get_tabulate, Option.getD_some]

theorem next_build (s : State L D P W) (c : Cell W) :
    next L D P W (build L D P W hD hP out dir) s c =
      Registers.advance L D P W hD hP s c := by
  simp only [next, row_build, rowFor, Numbering.get_tabulate, Option.getD_some,
    Numbering.unrank_index]

def machine (data : Data) : Transducer W (State L D P W) where
  code := (states L D P W).code none
  init := none
  step s c := (next L D P W data s c, c)
  step_dec s c := by rw [Numbering.code_roundtrip]

theorem machine_build :
    machine L D P W (build L D P W hD hP out dir) = Registers.machine L D P W hD hP := by
  unfold machine
  simp only [next_build]
  rfl

variable [NeZero W]

def query (data : Data) (f : Output.Details → Bool) : Prog :=
  ((machine L D P W data).leftStage (fun s => f (row L D P W data s).output)
    (fun s => by simp only [machine, Numbering.code_roundtrip])
    (fun _ _ => rfl)).prog

theorem query_build (f : Output.Details → Bool) :
    query L D P W (build L D P W hD hP out dir) f =
      (Registers.query L D P W hD hP (fun s => f (out s))).prog := by
  simp only [query, Registers.query, Transducer.leftStage, row_build, rowFor]
  exact congrArg (fun T : Transducer W (State L D P W) =>
    T.leftward.prog (false, T.init) (fun q => f (out q.2))) (machine_build L D P W hD hP out dir)

def probes (data : Data) (f : Output.Details → List Bool) (indices : List ℕ) : List Prog :=
  indices.map fun j => query L D P W data (fun xs => (f xs)[j]?.getD false)

theorem probes_build (f : Output.Details → List Bool) (indices : List ℕ) :
    probes L D P W (build L D P W hD hP out dir) f indices =
      indices.map fun j =>
        (Registers.query L D P W hD hP (fun s => (f (out s))[j]?.getD false)).prog := by
  simp only [probes, query_build]

/-- All parameters besides the directory and the rows are natural numbers. -/
structure Image where
  limit : ℕ
  denominator : ℕ
  radius : ℕ
  tracks : ℕ
  positive : 0 < tracks
  capacity : ℕ
  data : Data

def Image.read (a : Image) (f : Output.Details → List Bool) (n : ℕ) : List Prog :=
  letI : NeZero a.tracks := ⟨a.positive.ne'⟩
  probes a.limit a.denominator (2 * a.radius + 1) a.tracks a.data f (List.range n)

def Image.tag (a : Image) :=
  a.read (Output.tagBits a.data.directory) (fieldLen a.data.directory.length)

def Image.mask (a : Image) (i : ℕ) :=
  a.read (fun xs => Output.maskBits a.radius xs i) (fieldLen (a.radius + 1))

def Image.tables (a : Image) : Generation.Tables :=
  ⟨a.data.directory, a.tag, (List.range a.capacity).map (fun i => a.mask i)⟩

/-- The version that reads every mask before dispatch. -/
def compile (T : Generation.Tables) : Prog :=
  let ps := T.tag ++ T.masks.flatten
  .seq (Generation.emit ps id)
    (decodeR ps.length fun l => Execution.fromRows (Generation.decode T l))

def Image.sampler (a : Image) := UnaryModel.restartProg (compile a.tables)

variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ)

open Selection in
def generate : Image where
  limit := limit G
  denominator := commonDen G
  radius := radius G (Generation.extra G)
  tracks := tapeWidth G
  positive := Nat.pos_of_neZero _
  capacity := capacity G
  data := build (limit G) (commonDen G) (period G (Generation.extra G)) (tapeWidth G)
    (commonDen_pos G) (Nat.succ_pos _)
    (Output.details _ _ _ Output.sortedKeys (slots G))
    (Output.makeEntries (slots G) (capacity G))

open Selection in
theorem tables_generate : (generate G).tables = Generation.tables G := by
  unfold Image.tables Image.tag Image.mask Image.read
  simp only [generate, period, probes_build]
  rfl

theorem compile_generate : compile (generate G).tables = Execution.attempt G := by
  rw [tables_generate]
  rfl

theorem sampler_generate : (generate G).sampler = Execution.sampler G :=
  congrArg UnaryModel.restartProg (compile_generate G)

end LinearFiber.EffectiveTables.Signature

/-! ### Bounds on indices and decoded words, including unreachable rows -/
namespace LinearFiber.EffectiveTables.Signature
open Arithmetic Cost Padding

/-- Cardinality of the bank including the initial state with no digits. -/
def stateCount (L D P W : ℕ) :=
  ((2 * L + 1) * D * (2 ^ ((D + 1) * (D + 1)) * P ^ (2 * (D + 1)))) ^ W + 1

theorem states_count (L D P W : ℕ) : (states L D P W).count = stateCount L D P W := by
  unfold stateCount
  rw [pow_mul 2 (D + 1) (D + 1), pow_mul P 2 (D + 1)]
  rfl

/-- Syntactic validity applies also to states that no input ever visits.
It does not assert that arbitrary rows describe well-formed boxes. -/
def Valid (a : Image) : Prop :=
  a.data.rows.length = stateCount a.limit a.denominator (2 * a.radius + 1) a.tracks ∧
  ∀ r ∈ a.data.rows, r.next.length = 2 ^ a.tracks ∧
    (∀ n ∈ r.next, n < a.data.rows.length) ∧
    r.output.length ≤ a.capacity ∧ r.output.map Prod.fst ∈ a.data.directory

theorem valid_build (L D R W cap : ℕ) (hW : 0 < W) (hD : 0 < D)
    (out : State L D (2 * R + 1) W → Output.Details) (dir : List (List Prog))
    (h : ∀ s, (out s).length ≤ cap ∧ (out s).map Prod.fst ∈ dir) :
    Valid ⟨L, D, R, W, hW, cap, build L D (2 * R + 1) W hD (Nat.succ_pos _) out dir⟩ := by
  have size := build_size L D (2 * R + 1) W hD (Nat.succ_pos _) out dir
  refine ⟨size.1.trans (states_count ..), fun r hr => ?_⟩
  refine ⟨(size.2 r hr).1, (size.2 r hr).2, ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  exact h ((states L D (2 * R + 1) W).index.symm i)

open Selection EarlyControl.Directory in
theorem valid_generate {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ) : Valid (generate G) := by
  apply valid_build
  intro s
  have hs := Output.details_spec (Selection.limit G) (commonDen G)
    (Selection.period G (Generation.extra G)) (slots G) _ (slots_fit G) s
  rw [slots_length] at hs
  refine ⟨hs.1, ?_⟩
  rw [Output.makeEntries, Output.directory_eq]
  apply mem_lists (by rw [List.length_map]; exact hs.1)
  intro q hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  exact hs.2 x hx

theorem mask_le (R : ℕ) (xs : Output.Details) (i : ℕ) :
    ofBits (Output.maskBits R xs i) ≤ R := by
  have decode (d : ℕ) (hd : d ≤ R) : ofBits (toBits (fieldLen (R + 1)) d) ≤ R := by
    rw [ofBits_toBits_of_lt ((Nat.lt_succ_of_le hd).trans_le (le_two_pow_fieldLen _))]
    exact hd
  unfold Output.maskBits
  cases xs[i]? with
  | none => exact decode _ (Nat.zero_le _)
  | some x =>
    apply decode
    suffices ∀ ys : Output.Details, (ys.map (Output.distanceFrom R x)).foldr max 0 ≤ R from
      this xs
    intro ys
    induction ys with
    | nil => exact Nat.zero_le _
    | cons y ys ih =>
      rw [List.map_cons, List.foldr_cons]
      refine max_le ?_ ih
      unfold Output.distanceFrom
      dsimp only
      apply Nat.sub_le_iff_le_add.mpr
      rw [← two_mul]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

theorem outputs {a : Image} (h : Valid a) {r : Row} (hr : r ∈ a.data.rows) :
    Output.decodeTag a.data.directory (Output.tagBits a.data.directory r.output) =
      r.output.map Prod.fst ∧
    r.output.length ≤ a.capacity ∧
    ∀ i, ofBits (Output.maskBits a.radius r.output i) ≤ a.radius :=
  ⟨Output.decodeTag_eq _ _ (h.2 r hr).2.2.2, (h.2 r hr).2.2.1, mask_le _ _⟩

end LinearFiber.EffectiveTables.Signature

/-! ### Selection with a single mask read and exact equality of runs -/
namespace LinearFiber.EffectiveTables.Signature

open Arithmetic Cost TrialCost Padding EarlyControl EarlyControl.Directory

/-- Read a single mask on demand, as in the original directory. -/
def Image.load (a : Image) (i : ℕ) :=
  Generation.emit (a.mask i) fun word => List.replicate (ofBits word) true

def Image.select (a : Image) := Generation.emit a.tag id

def Image.selective (a : Image) : Prog :=
  .seq a.select (decodeR (Padding.fieldLen a.data.directory.length)
    fun l => dynamic a.load (Output.decodeTag a.data.directory l))

/-- Equality of runs includes the terminal register, the bit count and the exact cost.
The initial stacks are fixed, but both initial registers and all random streams are allowed. -/
def Same (L R : List Bool) (p q : Prog) :=
  ∀ b v t n c, Runs p ⟨L, R, b⟩ v t n c ↔ Runs q ⟨L, R, b⟩ v t n c

namespace Same

variable {L R : List Bool} {p p' q q' : Prog}

theorem refl (L R : List Bool) (p : Prog) : Same L R p p :=
  fun _ _ _ _ _ => Iff.rfl

theorem of_runs (h : ∀ b v, ∃ t n c,
    Runs p ⟨L, R, b⟩ v t n c ∧ Runs q ⟨L, R, b⟩ v t n c) : Same L R p q := by
  intro b v t n c
  obtain ⟨u, k, d, hp, hq⟩ := h b v
  constructor
  · intro r
    obtain ⟨rfl, rfl, rfl⟩ := hp.unique r
    exact hq
  · intro r
    obtain ⟨rfl, rfl, rfl⟩ := hq.unique r
    exact hp

theorem seq (h : Same L R p p') (g : ∀ b v t n c, Runs p ⟨L, R, b⟩ v t n c →
    Same t.left t.right q q') : Same L R (.seq p q) (.seq p' q') := by
  intro b v t n c
  constructor
  · intro r
    cases r with
    | seq f a => exact .seq ((h _ _ _ _ _).mp f) ((g _ _ _ _ _ f _ _ _ _ _).mp a)
  · intro r
    cases r with
    | seq f a =>
      have e := (h _ _ _ _ _).mpr f
      exact .seq e ((g _ _ _ _ _ e _ _ _ _ _).mpr a)

theorem seq_left (h : Same L R p p') (q : Prog) : Same L R (.seq p q) (.seq p' q) :=
  h.seq fun _ _ _ _ _ _ => refl _ _ _

theorem branch (h : Same L R p p') (g : Same L R q q') :
    Same L R (.branch p q) (.branch p' q') := by
  intro b v t n c
  have e (d : ℕ) : Runs (if b then p else q) ⟨L, R, b⟩ v t n d ↔
      Runs (if b then p' else q') ⟨L, R, b⟩ v t n d := by
    cases b
    · exact g false v t n d
    · exact h true v t n d
  constructor
  · intro r
    cases r with
    | branch a => exact .branch ((e _).mp a)
  · intro r
    cases r with
    | branch a => exact .branch ((e _).mpr a)

theorem decode (xs : List Bool) {f g : List Bool → Prog} (h : ∀ l, Same L [] (f l) (g l)) :
    Same L xs (decodeR xs.length f) (decodeR xs.length g) := by
  induction xs generalizing f g with
  | nil => exact h []
  | cons x xs ih =>
    rw [List.length_cons, decodeR, decodeR]
    refine (refl _ _ _).seq ?_
    intro b v t n c r
    cases r with
    | seq read pop =>
      cases read
      cases pop
      exact branch (ih (fun l => h (true :: l))) (ih (fun l => h (false :: l)))

theorem dispatch (n : ℕ) {f g : List Bool → Prog} (h : ∀ l, Same L R (f l) (g l)) :
    Same L R (Family.dispatch n f) (Family.dispatch n g) := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    rw [Family.dispatch, Family.dispatch]
    refine (refl _ _ _).seq ?_
    intro b v t n c r
    cases r
    exact branch (ih (fun l => h (true :: l))) (ih (fun l => h (false :: l)))

theorem dynamic {load load' : ℕ → Prog} (h : ∀ i, Same L [] (load i) (load' i))
    (xs : List Prog) : Same L [] (Directory.dynamic load xs) (Directory.dynamic load' xs) := by
  apply dispatch
  intro l
  rw [dynamicLeaf, dynamicLeaf]
  cases xs[ofBits l]? with
  | none => exact refl _ _ _
  | some q => exact ((h _).seq_left _).seq_left _

end Same
end LinearFiber.EffectiveTables.Signature

/-! ### Lifting equality of attempts through the restart loop -/
namespace LinearFiber.EffectiveTables.Signature.Same
open Cost UnaryModel

variable {L : List Bool} {p q : Prog}

/-- A rejected trial restores the initial configuration, while a successful one
leaves an empty right stack for the outer scan. -/
def CleanEnd (L : List Bool) (p : Prog) :=
  ∀ v t n c, Runs p ⟨L, [], false⟩ v t n c →
    t.right = [] ∧ (t.bit = false → t = ⟨L, [], false⟩)

private theorem after_trial {s t : Tape} {v : Stream} {n c : ℕ}
    (hs : s.right = [] ∧ (s.bit = false → s = ⟨L, [], false⟩))
    (h : Runs (.branch .skip (.step (.push true))) s v t n c) :
    t.right = [] ∨ t = ⟨L, [true], false⟩ := by
  cases h with
  | branch a =>
    cases hb : s.bit
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at a
      cases a
      rw [hs.2 hb]
      exact Or.inr rfl
    · simp only [hb, ↓reduceIte] at a
      cases a
      exact Or.inl hs.1

private theorem loop (e : Same L [] p q) (clean : CleanEnd L p)
    {s t : Tape} {v : Stream} {n c : ℕ}
    (hs : s.right = [] ∨ s = ⟨L, [true], false⟩)
    (r : Runs (.scan (restartBody p)) s v t n c) :
    Runs (.scan (restartBody q)) s v t n c := by
  induction c using Nat.strong_induction_on generalizing s v n with
  | ind c ih =>
    cases r with
    | done h => exact .done h
    | more ne body tail =>
      obtain rfl := hs.resolve_left ne
      cases body with
      | seq pop rest =>
        cases pop
        cases rest with
        | seq trial test =>
          have next := after_trial (clean _ _ _ _ trial) test
          exact .more ne (.seq .step (.seq ((e _ _ _ _ _).mp trial) test))
            (ih _ (by omega) next tail)

private theorem restart_imp (e : Same L [] p q) (clean : CleanEnd L p)
    {v : Stream} {t : Tape} {n c : ℕ} (r : Runs (restartProg p) ⟨L, [], false⟩ v t n c) :
    Runs (restartProg q) ⟨L, [], false⟩ v t n c := by
  cases r with
  | seq push tail =>
    cases push
    exact .seq .step (loop e clean (Or.inr rfl) tail)

theorem restart (e : Same L [] p q) (clean : CleanEnd L q)
    (v : Stream) (t : Tape) (n c : ℕ) :
    Runs (restartProg p) ⟨L, [], false⟩ v t n c ↔
      Runs (restartProg q) ⟨L, [], false⟩ v t n c := by
  have clean' : CleanEnd L p := fun _ _ _ _ r => clean _ _ _ _ ((e _ _ _ _ _).mp r)
  exact ⟨restart_imp e clean', restart_imp (fun b ω u i j => (e b ω u i j).symm) clean⟩

theorem prepend {s u : Tape} {pre : Prog} {v : Stream} {k d : ℕ}
    (h : Runs pre s v u k d)
    (e : ∀ ω t n c, Runs p u ω t n c ↔ Runs q u ω t n c)
    (t : Tape) (n c : ℕ) :
    Runs (.seq pre p) s v t n c ↔ Runs (.seq pre q) s v t n c := by
  constructor
  · intro r
    cases r with
    | seq head tail =>
      obtain ⟨rfl, _, _⟩ := h.unique head
      exact .seq head ((e _ _ _ _).mp tail)
  · intro r
    cases r with
    | seq head tail =>
      obtain ⟨rfl, _, _⟩ := h.unique head
      exact .seq head ((e _ _ _ _).mpr tail)

end LinearFiber.EffectiveTables.Signature.Same

/-! ### Compatibility with the original directory

The original directory fixes a particular key order and shape data using noncomputable choices.
With those same parameters we tabulate the outputs directly from register values and prove an
exact comparison on the original input tapes. Only the comparison proof uses the old
representative-selection lemma. The independent matrix-only construction uses sorted keys.
-/
namespace LinearFiber.EffectiveTables.Original

open Arithmetic Cost Padding EarlyControl EarlyControl.Directory Bounded FairIntegration Signature

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) [Headroom A] (b : Fin k → ℤ)

/-- Use the original shape, program and key order. These old parameters are
noncomputable. The output of a row is calculated from the row's own fields. -/
noncomputable def image : Image where
  limit := limit A
  denominator := Partition.uniformDen A
  radius := radius A
  tracks := WW A
  positive := Nat.pos_of_neZero _
  capacity := capacity A
  data := build (limit A) (Partition.uniformDen A) (period A) (WW A)
    (Partition.uniformDen_pos A) (Nat.succ_pos _) (directDetails A) (Directory.entries A)

theorem row_output (s : Memory A) :
    (row (limit A) (Partition.uniformDen A) (period A) (WW A) (image A).data s).output =
      directDetails A s := by
  exact congrArg Row.output (row_build (limit A) (Partition.uniformDen A) (period A) (WW A)
    (Partition.uniformDen_pos A) (Nat.succ_pos _) (directDetails A) (Directory.entries A) s)

theorem row_signature :
    (row (limit A) (Partition.uniformDen A) (period A) (WW A) (image A).data
      (signature A b)).output = (branches A b).map (detail A) := by
  rw [row_output, directDetails_eq]

noncomputable def tagCost := width A * (probeTime A b + 1) + width A
noncomputable def maskCost := maskWidth A * (probeTime A b + 1) + radius A
noncomputable def readerCost := tagCost A b + 3 * width A + maskCost A b

noncomputable def passFactor :=
  (18 * (fieldLen (memoryNumbering A).count + 1) + 11 * WW A + 6) * stdTapeConst A + 1

noncomputable def readerFactor :=
  (width A + maskWidth A) * passFactor A + (4 * width A + radius A)

theorem probeTime_le : probeTime A b + 1 ≤ passFactor A * inputLen b := by
  have pos := one_le_inputLen b
  have hn : 1 ≤ (stdOut A b).length := by rw [length_stdOut]; omega
  have cells : (stdOut A b).length ≤ stdTapeConst A * inputLen b := by
    rw [length_stdOut]
    unfold stdTapeConst
    nlinarith
  rw [probeTime_numbered, passFactor, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  exact Nat.add_le_add ((Arithmetic.Transducer.stageTime_le hn).trans
    (Nat.mul_le_mul_left _ cells)) pos

theorem readerCost_le : readerCost A b ≤ readerFactor A * inputLen b := by
  have h := Nat.mul_le_mul_left (width A + maskWidth A) (probeTime_le A b)
  have g := Nat.le_mul_of_pos_right (4 * width A + radius A) (one_le_inputLen b)
  rw [readerFactor, Nat.add_mul, Nat.mul_assoc]
  unfold readerCost tagCost maskCost
  exact le_trans (le_of_eq (by ring)) (Nat.add_le_add h g)

/-- The operational proof for the new reader uses only the computed output at
the current signature. It does not compare the program with the old reader. -/
theorem read_reach (f : Output.Details → List Bool) (word : List Bool)
    (h : f (directDetails A (signature A b)) = word) (n : ℕ) (hn : word.length = n)
    (post : List Bool → List Bool) :
    Reach (Generation.emit ((image A).read f n) post) (left A b) []
      (At (left A b) (post word)) (n * (probeTime A b + 1) + (post word).length) := by
  let ps := probes (limit A) (Partition.uniformDen A) (period A) (WW A)
    (image A).data f (List.range n)
  have hps : ps.length = n := by simp only [ps, probes, List.length_map, List.length_range]
  have reads : List.Forall₂ (fun p x => ∀ bit v, Runs p ⟨left A b, [], bit⟩ v
      ⟨left A b, [], x⟩ 0 (probeTime A b)) ps word := by
    unfold ps
    simp only [image]
    rw [probes_build (limit A) (Partition.uniformDen A) (period A) (WW A)
      (Partition.uniformDen_pos A) (Nat.succ_pos _) (directDetails A) (Directory.entries A)]
    refine List.forall₂_iff_get.mpr ⟨by simp [hn], ?_⟩
    intro j hj hw bit v
    have run := registers_query_at A b
      (fun s => (f (directDetails A s))[j]?.getD false) bit v
    simpa only [List.get_eq_getElem, List.getElem_map, List.getElem_range, h,
      List.getElem?_eq_getElem hw, Option.getD_some] using run
  have r := Generation.emit_at _ _ reads post
  rw [hps] at r
  exact r

theorem read_tag :
    Reach (image A).select (left A b) [] (At (left A b) (tag A b)) (tagCost A b) := by
  have h : Output.tagBits (Directory.entries A) (directDetails A (signature A b)) = tag A b := by
    rw [← directTag_eq, ← Output.tagBits_direct, Output.directory_eq]
    rfl
  have r := read_reach A b _ _ h _ (tag_length A b) id
  rw [id_eq, tag_length] at r
  exact r

theorem read_marks (h : Spread A b) :
    Places (left A b) (branches A b) (image A).load (maskCost A b) := by
  intro i p hp
  let d := Fair.padLen (Fair.Tape.rowsOf (branches A b)) p.row
  have le : d ≤ radius A := h p (List.mem_of_getElem? hp)
  have e : Output.maskBits (radius A) (directDetails A (signature A b)) i =
      toBits (maskWidth A) d := by
    rw [Output.maskBits_direct, directMask_eq, recoverPad_eq A b h hp]
  have r := read_reach A b (fun xs => Output.maskBits (radius A) xs i) _ e _
    (length_toBits _ _) (fun word => List.replicate (ofBits word) true)
  have lt : d < 2 ^ maskWidth A :=
    (Nat.lt_succ_of_le le).trans_le (le_two_pow_fieldLen _)
  rw [ofBits_toBits_of_lt lt, List.length_replicate] at r
  exact ⟨_, Nat.add_le_add le_rfl le, r⟩

theorem implements (h : Spread A b) :
    EarlyRestart.Implements A b (image A).selective (readerCost A b) :=
  fun v => run_spec A b (read_tag A b) (read_marks A b h) v false

theorem readerCost_eq : readerCost A b = fixedBudget A b := rfl

/-! ### Pointwise comparison with the old reader -/

theorem emit_same (f : Output.Details → List Bool) (g : Memory A → List Bool)
    (h : f (directDetails A (signature A b)) = g (signature A b))
    (is : List ℕ) (post : List Bool → List Bool) :
    Same (left A b) []
      (Generation.emit (probes (limit A) (Partition.uniformDen A) (period A) (WW A)
        (image A).data f is) post) (Directory.emit A g is post) := by
  simp only [image]
  rw [probes_build (limit A) (Partition.uniformDen A) (period A) (WW A)
    (Partition.uniformDen_pos A) (Nat.succ_pos _) (directDetails A) (Directory.entries A)]
  induction is generalizing post with
  | nil => exact Same.refl _ _ _
  | cons j js ih =>
    rw [List.map_cons, Generation.emit, Directory.emit]
    have run := registers_query_runs A b (fun s => (f (directDetails A s))[j]?.getD false)
    refine Same.seq (Same.of_runs ?_) ?_
    · intro bit v
      refine ⟨_, _, _, run bit v, ?_⟩
      rw [h]
      exact query_runs A b (fun s => (g s)[j]?.getD false) bit v
    · intro bit v t n c r
      rw [((run bit v).unique r).1]
      exact Same.branch (ih _) (ih _)

theorem select_same : Same (left A b) [] (image A).select (Directory.select A) := by
  have h : Output.tagBits (Directory.entries A) (directDetails A (signature A b)) =
      tagOf A (signature A b) := by
    rw [tagOf_eq, ← directTag_eq, ← Output.tagBits_direct, Output.directory_eq]
    rfl
  exact emit_same A b _ _ h (List.range (width A)) id

theorem load_same (i : ℕ) : Same (left A b) [] ((image A).load i) (Directory.load A i) := by
  have h : Output.maskBits (radius A) (directDetails A (signature A b)) i =
      maskCode A i (signature A b) := by
    -- The old maskCode chooses a representative. Its whole detail list is invariant.
    rw [Output.maskBits_direct, directMask_eq, maskCode,
      details_same A (Function.invFun_eq (f := fun x => signature A x)
        (b := signature A b) ⟨b, rfl⟩)]
  exact emit_same A b (fun xs => Output.maskBits (radius A) xs i) _ h
    (List.range (maskWidth A)) (fun word => List.replicate (ofBits word) true)

/-- No bound on payload spread is needed to compare the two programs. They perform the
same operations on the stacks, even if the encoded mask would not be a valid padding. -/
theorem selective_same : Same (left A b) [] (image A).selective (Directory.fixed A) := by
  change Same _ _ (Directory.run A (image A).select (image A).load) _
  unfold Directory.fixed Directory.run
  refine (select_same A b).seq ?_
  intro bit v t n c r
  obtain ⟨u, hu, run⟩ := select_reach A b bit v
  obtain ⟨rfl, _, _⟩ := run.unique ((select_same A b _ _ _ _ _).mp r)
  unfold At at hu
  rw [hu.1, hu.2, ← tag_length A b]
  exact Same.decode _ (fun l => Same.dynamic (load_same A b) _)

end LinearFiber.EffectiveTables.Original

namespace LinearFiber.EffectiveTables.Original
open EarlyControl EarlyControl.Directory Bounded FairIntegration Prepare Signature
variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)

theorem slot_option_fits (slot : Output.Slot (WW A) m) (hs : slot ∈ Output.slotsOf A) :
    Output.Fits slot (Partition.uniformDen A ^ Branches.kernelDim A) := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
  intro e he
  obtain ⟨⟨S, l⟩, ha, he⟩ := List.mem_map.mp he
  have perm : l.Perm (List.finRange m) := by
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp ha
    obtain ⟨_, hi, eq⟩ := List.mem_map.mp h
    cases eq
    exact List.mem_permutations.mp hi
  have hl : ∀ j, j ∈ l := fun j => perm.symm.subset (List.mem_finRange j)
  simp only [Output.templateOf, dite_eq_left hl, Option.some.injEq] at he
  subst e
  exact (Nat.pow_le_pow_left (Partition.recovery_den_le_uniformDen A S perm hl) _).trans
    (Nat.pow_le_pow_right (Partition.uniformDen_pos A) (slotDim_le A S hl))

theorem in_catalog_of_generated {q : Cost.Prog} (hq : q ∈ Output.allPrograms (Output.slotsOf A)) :
    q ∈ catalog A := by
  obtain ⟨slot, hs, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
  obtain ⟨e, he, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨⟨S, l⟩, ha, rfl⟩ := List.mem_map.mp he
  refine List.mem_flatMap.mpr ⟨i, hi, List.mem_flatMap.mpr ⟨(S, l), ha, ?_⟩⟩
  dsimp only [Output.templateOf] at hq ⊢
  by_cases hl : ∀ j, j ∈ l
  · simp only [dite_eq_left hl] at hq ⊢
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
    exact List.mem_map.mpr ⟨finFunctionFinEquiv.symm r, Finset.mem_toList.mpr
      (Finset.mem_univ _), rfl⟩
  · simp [hl] at hq

theorem valid_image [Headroom A] : Valid (image A) := by
  apply valid_build
  intro s
  have spec := Output.details_spec (limit A) (Partition.uniformDen A) (period A)
    (Output.slotsOf A) _ (slot_option_fits A) s
  have perm := Output.details_perm (limit A) (Partition.uniformDen A) (period A)
    (Output.slotsOf A) s
  have perm := perm.trans (List.Perm.of_eq (Output.details_eq A s))
  have size : (directDetails A s).length ≤ capacity A := by
    rw [← perm.length_eq]
    simpa only [Output.slotsOf, List.length_map, List.length_finRange, capacity] using spec.1
  refine ⟨size, mem_lists (by rw [List.length_map]; exact size) ?_⟩
  intro q hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  exact in_catalog_of_generated A (spec.2 x (perm.mem_iff.mpr hx))

end LinearFiber.EffectiveTables.Original

namespace LinearFiber.EffectiveTables.Original

open Arithmetic Cost EarlyControl EarlyControl.Directory Bounded FairIntegration Main Signature

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)

section
variable [Headroom A]

/-- The bit count, cost and whole terminal tape match on every finite run,
including after any number of rejected attempts. -/
theorem program_iff (h : Spread A b) (v : Stream) (t : Tape) (n c : ℕ) :
    Runs (EarlyRestart.program A (image A).selective) (prepInput A b) v t n c ↔
      Runs (EarlyRestart.fixedProgram A) (prepInput A b) v t n c := by
  have clean : Same.CleanEnd (left A b) (Directory.fixed A) := by
    intro ω u i j r
    obtain ⟨u', j', he, g, _⟩ := fixed_runs_spread A b h ω false
    rw [(g.unique r).1]
    exact ⟨(EarlyRestart.end_spec A b he).1, (EarlyRestart.end_spec A b he).2.1⟩
  refine Same.prepend (stdProg_runs A b v) ?_ t n c
  intro ω
  have clear : Runs (setBit false)
      ⟨Arithmetic.rest (stdOut A b) [], [], decide (Partition.partitionBoxes A b ≠ [])⟩
      ω (EarlyRestart.initial A b) 0 3 := .seq .step (.seq .step .step)
  exact Same.prepend clear ((selective_same A b).restart clean)

end

noncomputable def program : Prog :=
  let _ : Headroom A := ⟨BaselineBound.padBound A⟩
  EarlyRestart.program A (image A).selective

theorem program_runs_iff (hf : (fiber A b).Finite) (hn : (fiber A b).Nonempty)
    (v : Stream) (t : Tape) (n c : ℕ) :
    Runs (program A) (prepInput A b) v t n c ↔
      Runs (EarlyRestart.forPadding A (BaselineBound.padBound A)) (prepInput A b) v t n c := by
  let cfg : Headroom A := ⟨BaselineBound.padBound A⟩
  exact program_iff A b (spread_of_fits A b (BaselineBound.fits_of_fiber A b hf hn)) v t n c

/-- Compatibility with the original input encoding and the original branch order.
The matrix-only generator with its own computable shape data is Signature.generate. -/
theorem guarantees :
    ∃ (K : ℕ) (D : ℝ), ∀ b, (fiber A b).Finite → (fiber A b).Nonempty →
      EarlyRestart.Guarantees A b (program A) K D := by
  let cfg : Headroom A := ⟨BaselineBound.padBound A⟩
  obtain ⟨K, D, g⟩ := EarlyRestart.guarantees A (readerFactor A)
  exact ⟨K, D, fun b hf hn => g b hf hn (implements A b
    (spread_of_fits A b (BaselineBound.fits_of_fiber A b hf hn))) (readerCost_le A b)⟩

end LinearFiber.EffectiveTables.Original

/-! ## Numerical bounds without materializing the table

Evaluating the length of a directory by constructing every list of programs in it can be
prohibitive, even for small matrices. The following bounds use the number of shapes, the common
denominator, and the slot and track counts. No register bank, directory or program is enumerated
to compute a code width or number of passes.
-/

namespace LinearFiber.EffectiveTables.Bounds
open Arithmetic Cost Padding Prepare Selection

/-- One digit stores a clipped value and a residue, the Boolean threshold matrix and
two counters for each possible denominator. One more bit suffices for the initial state. -/
def stateWidth (L D P W : ℕ) :=
  (fieldLen ((2 * L + 1) * D) + ((D + 1) * (D + 1) + fieldLen P * (2 * (D + 1)))) * W + 1

theorem stateWidth_spec (L D P W : ℕ) :
    fieldLen (Signature.stateCount L D P W) ≤ stateWidth L D P W := by
  let M := (D + 1) * (D + 1)
  let N := 2 * (D + 1)
  let B := (2 * L + 1) * D
  have h : (B * (2 ^ M * P ^ N)) ^ W ≤
      2 ^ ((fieldLen B + (M + fieldLen P * N)) * W) := by
    conv_rhs => rw [pow_mul, pow_add, pow_add 2 M, pow_mul 2 (fieldLen P) N]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (le_two_pow_fieldLen B)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_two_pow_fieldLen P) N))) W
  apply fieldLen_le_iff.mpr
  change (B * (2 ^ M * P ^ N)) ^ W + 1 ≤ 2 ^ ((fieldLen B + (M + fieldLen P * N)) * W + 1)
  rw [pow_succ]
  have := Nat.two_pow_pos ((fieldLen B + (M + fieldLen P * N)) * W)
  omega

private theorem length_blocks {α β : Type} {xs : List α} {f : α → List β} {c : ℕ}
    (h : ∀ x ∈ xs, (f x).length ≤ c) : (xs.flatMap f).length ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun y hy => h y (List.mem_cons_of_mem x hy))) (h x (by simp))

theorem directory_length (pool : List Prog) (n : ℕ) :
    (Output.directory pool n).length ≤ (pool.length + 1) ^ n := by
  induction n with
  | zero => simp [Output.directory]
  | succ n ih =>
    rw [Output.directory, List.length_cons, pow_succ', Nat.add_mul, Nat.one_mul]
    refine Nat.add_le_add (length_blocks ?_) (Nat.one_le_pow _ _ (Nat.succ_pos _))
    intro p _
    rw [List.length_map]
    exact ih

variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ)

def poolSize := slotCount G * ((shapeList m).length * commonDen G ^ dimension G)

theorem poolSize_spec : (Output.allPrograms (slots G)).length ≤ poolSize G := by
  conv_rhs => rw [poolSize, ← slots_length]
  rw [Output.allPrograms]
  apply length_blocks
  intro slot hs
  have sl : slot.shapes.length = (shapeList m).length := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
    exact List.length_map _
  rw [← sl]
  apply length_blocks
  intro opt ho
  cases opt with
  | none => exact Nat.zero_le _
  | some e =>
    change (Output.programs e).length ≤ _
    rw [Output.programs, List.length_map, List.length_finRange]
    exact slots_fit G slot hs e ho

def tagWidth := fieldLen (poolSize G + 1) * Selection.capacity G

theorem tagWidth_spec : Generation.tagWidth G ≤ tagWidth G := by
  apply fieldLen_le_iff.mpr
  rw [tagWidth, pow_mul]
  exact (directory_length (Output.allPrograms (slots G)) (Selection.capacity G)).trans
    (Nat.pow_le_pow_left ((Nat.add_le_add_right (poolSize_spec G) 1).trans
      (le_two_pow_fieldLen _)) _)

def passes := tagWidth G + Selection.capacity G * Generation.maskWidth G

theorem passes_eq : (Generation.passes G).length =
    Generation.tagWidth G + Selection.capacity G * Generation.maskWidth G := by
  simp [Generation.passes, Generation.tables, List.length_flatten, Function.comp_def,
    List.map_const', List.sum_replicate]

theorem passes_spec : (Generation.passes G).length ≤ passes G := by
  rw [passes_eq]
  exact Nat.add_le_add_right (tagWidth_spec G) _

def readerWidth :=
  stateWidth (Selection.limit G) (commonDen G) (Selection.period G (Generation.extra G))
    (tapeWidth G)

theorem readerWidth_spec :
    (reader G (Generation.extra G)).code.len ≤ readerWidth G := by
  change fieldLen (Signature.states _ _ _ _).count ≤ _
  rw [Signature.states_count]
  exact stateWidth_spec _ _ _ _

def readFactor := passes G * ((18 * (readerWidth G + 1) + 11 * tapeWidth G + 6) *
    (1 + Generation.overhead G) + 2)

theorem readFactor_spec : Generation.linearFactor G ≤ readFactor G := by
  unfold Generation.linearFactor readFactor
  have hp := passes_spec G
  have hw := readerWidth_spec G
  gcongr

def fixedCost := 3 * passes G + fieldLen (Selection.capacity G) +
  4 * Selection.radius G (Generation.extra G) + 7

theorem fixedCost_spec : Execution.fixedCost G ≤ fixedCost G := by
  unfold Execution.fixedCost fixedCost
  have := passes_spec G
  gcongr

/-- A bound for the expected bit time coefficient that does not construct program trees. -/
def timeFactor :=
  Execution.unitWork G * (2 * Execution.roundBound G + 2) * 2 ^ Execution.exponent G +
    (readFactor G + fixedCost G + 4) * 2 ^ Execution.exponent G + 1

theorem timeFactor_spec : Execution.stepFactor G ≤ timeFactor G := by
  unfold Execution.stepFactor timeFactor
  have hr := readFactor_spec G
  have hf := fixedCost_spec G
  gcongr

theorem read_time (b : Fin k → ℤ) :
    Generation.time G b ≤ readFactor G * inputLen b :=
  (Generation.time_le G b).trans (Nat.mul_le_mul_right _ (readFactor_spec G))

open MeasureTheory
open scoped ENNReal

/-- The numerical constants apply to the program compiled from the data. -/
theorem sampler_complexity (b : Fin k → ℤ) (hf : (fiber G b).Finite)
    (hn : (fiber G b).Nonempty) :
    ∃ bits time : Stream → ℝ≥0∞,
      (∀ᵐ ω ∂fairBits, ∃ t n c,
        Runs (Signature.generate G).sampler (Execution.initial G b) ω t n c ∧
        bits ω = n ∧ time ω = c) ∧
      (∫⁻ ω, bits ω ∂fairBits) ≤
        ENNReal.ofReal (Real.logb 2 (fiber G b).ncard + Execution.bitAllowance G) ∧
      (∫⁻ ω, time ω ∂fairBits) ≤ ((timeFactor G * inputLen b : ℕ) : ℝ≥0∞) := by
  rw [Signature.sampler_generate]
  obtain ⟨bits, time, runs, hu, ht⟩ := Execution.generated_complexity G b hf hn
  exact ⟨bits, time, runs, hu, ht.trans (by
    exact_mod_cast Nat.mul_le_mul_right (inputLen b) (timeFactor_spec G))⟩

end LinearFiber.EffectiveTables.Bounds

namespace LinearFiber.EffectiveTables.Compact

/-! ## Computing the output of a reached row without expanding the table

The program in each detail is identified by its slot, the one-based shape tag
and a key. The two numerical fields are the deficit and the baseline modulo the
period. Only the occupied prefix of the slot list is needed for generated tapes. -/

open Arithmetic Arithmetic.Transducer Cost Prepare TrialCost
open EarlyControl.Directory (bits bits_bounds code)
open Selection Packing
variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ)

structure Entry where
  index : ℕ
  tag : ℕ
  key : List ℕ
  loss : ℕ
  counter : ℕ
  deriving Repr, DecidableEq

/-- Reconstruct a program when needed. The defaults are irrelevant on emitted entries. -/
def program (r : Entry) : Prog :=
  if hi : r.index < slotCount G then
    match (shapeList m)[r.tag - 1]? with
    | none => .skip
    | some a =>
      match template G ⟨r.index, hi⟩ a with
      | none => .skip
      | some e => Output.program e.layout e.shape (fun j => r.key[j.val]?.getD 0)
  else .skip

def detail (r : Entry) := (program G r, r.loss, r.counter)

def entry {d : ℕ} (P i t : ℕ) (F : Shape d m) (W : Fin d → ℤ) (r : Fin d → ℕ) : Entry :=
  let base := ∑ j, bits F.den (W j).toNat 0
  let size := ∑ j, bits F.den (W j).toNat (r j)
  ⟨i, t, List.ofFn r, base - size, base % P⟩

def bundle (P : ℕ) (i : Fin (slotCount G)) (x : Input G) :=
  let F := shape G x.fixed x.order (Input.all G x)
  let W := fun j => (x.boxData.width j : ℤ)
  let t := (shapeList m).idxOf (x.fixed, x.order) + 1
  (Output.sortedKeys (Output.rawKeys F W x.boxData.offset)).map fun r =>
    entry P i.val t F W r.val

theorem detail_entry (P : ℕ) (i : Fin (slotCount G)) (x : Input G)
    (r : Fin (coordinates (Branches.augMat G x.fixed) x.order).length → ℕ) :
    let F := shape G x.fixed x.order (Input.all G x)
    let W := fun j => (x.boxData.width j : ℤ)
    let t := (shapeList m).idxOf (x.fixed, x.order) + 1
    let Λ := Tracks.slotLayout k m (dimension G) i _ (shape_dim_le G x.fixed x.order (Input.all G x))
    detail G (entry P i.val t F W r) = (Output.fullRow Λ F W r).pack P := by
  have mem := mem_shapeList x.fixed x.perm
  have eq : (fun j : Fin (coordinates (Branches.augMat G x.fixed) x.order).length =>
      (List.ofFn r)[j.val]?.getD 0) = r := by
    funext j
    simp [j.isLt]
  simp only [detail, program, entry, i.isLt, ↓reduceDIte, Nat.add_sub_cancel,
    List.getElem?_idxOf mem, template, dite_eq_left (Input.all G x), eq]
  rfl

theorem bundle_eq (P : ℕ) (i : Fin (slotCount G)) (x : Input G) :
    let F := shape G x.fixed x.order (Input.all G x)
    let W := fun j => (x.boxData.width j : ℤ)
    let Λ := Tracks.slotLayout k m (dimension G) i _ (shape_dim_le G x.fixed x.order (Input.all G x))
    (bundle G P i x).map (detail G) =
      (Output.fullRows Λ F W x.boxData.offset).map (Output.FullRow.pack P) := by
  simp only [bundle, Output.fullRows, List.map_map]
  exact List.map_congr_left fun r _ => detail_entry G P i x r.val

/-- Enumerate just the occupied slots, preserving their original indices. -/
def occupied {α : Type} (n : ℕ) (xs : List α) (h : xs.length ≤ n) : List (Fin n × α) :=
  xs.mapFinIdx fun i x hi => (⟨i, hi.trans_le h⟩, x)

theorem occupied_eq {α : Type} (n : ℕ) (xs : List α) (h : xs.length ≤ n) :
    occupied n xs h = (List.finRange n).filterMap (fun i => xs[i.val]?.map (i, ·)) := by
  induction n generalizing xs with
  | zero =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    rfl
  | succ n ih =>
    cases xs with
    | nil => simp [occupied]
    | cons x xs =>
      have hs := Nat.le_of_succ_le_succ h
      have eq := congrArg (List.map (fun p : Fin n × α => (p.1.succ, p.2))) (ih xs hs)
      rw [List.map_filterMap] at eq
      rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
      simp only [Fin.val_zero, List.getElem?_cons_zero, Option.map_some, Fin.val_succ,
        List.getElem?_cons_succ, Function.comp_def, Option.map_map] at eq ⊢
      unfold occupied at eq ⊢
      rw [List.mapFinIdx_cons]
      apply congrArg ((0, x) :: ·)
      refine Eq.trans ?_ eq
      apply List.ext_getElem (by simp)
      intro i hi hi'
      simp

def collect (P : ℕ) (xs : List (Input G)) (h : xs.length ≤ slotCount G) :=
  (occupied (slotCount G) xs h).flatMap fun p => bundle G P p.1 p.2

theorem active_eq (xs : List (Input G)) (h : xs.length ≤ slotCount G) :
    Active G (prepare G (assign G xs)) =
      (occupied (slotCount G) xs h).map (fun p => inputTemplate G p.1 p.2) := by
  change (((List.finRange (slotCount G)).map (slot G)).filterMap
    (Output.active (prepare G (assign G xs)))) = _
  rw [occupied_eq, List.map_filterMap, List.filterMap_map]
  apply List.filterMap_congr
  intro i _
  rw [Function.comp_apply, active_slot, Option.map_map]
  rfl

theorem collect_eq (P : ℕ) (xs : List (Input G)) (h : xs.length ≤ slotCount G) :
    (collect G P xs h).map (detail G) =
      (tapeRows G (prepare G (assign G xs))).map (Output.FullRow.pack P) := by
  rw [collect, List.map_flatMap, tapeRows, Output.active_rows]
  change _ = ((Active G (prepare G (assign G xs))).flatMap _).map _
  rw [active_eq G xs h, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  rintro ⟨i,x⟩ hx
  rw [occupied_eq] at hx
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hx
  obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp hj
  have hi : assign G xs i = some x := by cases he; exact hy
  obtain ⟨hw, ho⟩ := input_tracks G (assign G xs) i x hi
  simp only [Output.templateRows, hw, ho]
  exact bundle_eq G P i x

open Padding
variable (b : Fin k → ℤ)

/-- Evaluate only actual rows. No enumeration of states, slots or program trees. -/
def entries :=
  collect G (period G (Generation.extra G)) (Generation.inputs G b) (Generation.length_le G b)

theorem entries_eq :
    Output.details (limit G) (commonDen G) (period G (Generation.extra G))
      Output.sortedKeys (slots G) (readState G (Generation.extra G) (Generation.output G b)) =
    (entries G b).map (detail G) := by
  rw [entries, collect_eq]
  exact tape_details G (Generation.extra G) (cs := Generation.output G b)
    (ne_nil_of_marked (marked G _))

theorem row_eq :
    (Signature.row (limit G) (commonDen G) (period G (Generation.extra G)) (tapeWidth G)
      (Signature.generate G).data
      (readState G (Generation.extra G) (Generation.output G b))).output =
        (entries G b).map (detail G) := by
  refine Eq.trans (congrArg Signature.Row.output (Signature.row_build
    (limit G) (commonDen G) (period G (Generation.extra G)) (tapeWidth G)
    (commonDen_pos G) (Nat.succ_pos _)
    (Output.details _ _ _ Output.sortedKeys (slots G))
    (Output.makeEntries (slots G) (Selection.capacity G))
    (readState G (Generation.extra G) (Generation.output G b)))) ?_
  exact entries_eq G b

theorem tag_eq :
    Output.decodeTag (Generation.tables G).directory (Generation.tagWord G b) =
      (entries G b).map (program G) := by
  unfold Generation.tagWord tapeTag
  change Output.decodeTag (Output.makeEntries (slots G) (Selection.capacity G)) _ = _
  rw [decode_generated, entries_eq, List.map_map]
  rfl

/-- The mask uses only the last two fields, so a constant program suffices. -/
def mask (R : ℕ) (xs : List Entry) (i : ℕ) :=
  Output.maskBits R (xs.map fun r => (.skip, r.loss, r.counter)) i

theorem mask_detail (R : ℕ) (xs : List Entry) (i : ℕ) :
    Output.maskBits R (xs.map (detail G)) i = mask R xs i := by
  simp only [mask, Output.maskBits, List.getElem?_map]
  cases xs[i]? with
  | none => rfl
  | some _ => simp only [Option.map_some, List.map_map]; rfl

theorem mask_eq (i : ℕ) :
    tapeMask G (Generation.extra G) (Generation.output G b) i =
      mask (Selection.radius G (Generation.extra G)) (entries G b) i := by
  rw [tapeMask, Output.makeMask, entries_eq, mask_detail]

/-- Numeric records and their padding, in dispatch order. -/
def dispatch :=
  let xs := entries G b
  let R := Selection.radius G (Generation.extra G)
  xs.mapIdx fun i r => (r, ofBits (mask R xs i))

theorem dispatch_eq :
    Generation.decode (Generation.tables G) (Generation.message G b) =
      (dispatch G b).map (fun p => (program G p.1, p.2)) := by
  rw [Generation.decode_eq, dispatchRows]
  have ht := tag_eq G b
  change Output.decodeTag (Output.makeEntries (slots G) (Selection.capacity G))
    (tapeTag G (Generation.extra G) (Generation.output G b)) = _ at ht
  rw [ht, List.mapIdx_eq_iff]
  intro i
  simp only [dispatch, List.getElem?_map, List.getElem?_mapIdx, Option.map_map, mask_eq]
  rfl

/-- On generated entries the fallback cases of the program decoder cannot occur. -/
def Valid (P : ℕ) (a : Entry) : Prop :=
  0 < a.tag ∧ a.counter < P ∧
    ∃ (hi : a.index < slotCount G) (u : Finset (Fin m) × List (Fin m))
        (e : Output.Template (tapeWidth G) m),
      (shapeList m)[a.tag - 1]? = some u ∧ template G ⟨a.index, hi⟩ u = some e ∧
      a.key.length = e.dim ∧ (∀ v ∈ a.key, v < e.shape.den) ∧ a.loss ≤ e.dim

theorem bundle_valid {P : ℕ} (hp : 0 < P) (i : Fin (slotCount G)) (x : Input G)
    {a : Entry} (ha : a ∈ bundle G P i x) : Valid G P a := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
  let F := shape G x.fixed x.order (Input.all G x)
  let d := (coordinates (Branches.augMat G x.fixed) x.order).length
  let W := fun j => (x.boxData.width j : ℤ)
  have hr (j : Fin d) : r.val j < F.den :=
    Residue.lt_of_mem_residues (Finset.mem_filter.mp r.property).1 j
  refine ⟨Nat.succ_pos _, Nat.mod_lt _ hp, i.isLt, (x.fixed,x.order), inputTemplate G i x,
    ?_, ?_, List.length_ofFn, ?_, ?_⟩
  · simp only [entry, Nat.add_sub_cancel, List.getElem?_idxOf (mem_shapeList x.fixed x.perm)]
  · simp only [entry, template, dite_eq_left (Input.all G x)]
    rfl
  · intro v hv
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    exact hr j
  · change (∑ j, bits F.den (W j).toNat 0) - (∑ j, bits F.den (W j).toNat (r.val j)) ≤ d
    rw [Nat.sub_le_iff_le_add']
    calc
      _ ≤ ∑ j : Fin d, (bits F.den (W j).toNat (r.val j) + 1) :=
        Finset.sum_le_sum fun j _ => (bits_bounds (hr j)).2
      _ = _ := by simp [Finset.sum_add_distrib, d]

theorem entries_valid {a : Entry} (ha : a ∈ entries G b) :
    Valid G (period G (Generation.extra G)) a := by
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp ha
  exact bundle_valid G (Nat.succ_pos _) p.1 p.2 hp

open Fair Fair.Tape FairIntegration

/-- Under boundedness, the computed padding is the actual branch padding. -/
theorem dispatch_spec (hb : Bornology.IsBounded (relax G b)) :
    ∃ Xs : List (FairBox m), PreparedTape G (Generation.output G b) Xs ∧
      Box.Represents ((Xs.map FairBox.affine).map AffineBox.toBox) (fiber G b) ∧
      Box.Retained ((Xs.map FairBox.affine).map AffineBox.toBox) ∧
      ((dispatch G b).map (fun p => (program G p.1, p.2))).Perm
        ((pairsOf Xs).map fun p => (code p, padLen (rowsOf (pairsOf Xs)) p.row)) := by
  obtain ⟨_, Xs, ht, _, hr, hk, h⟩ := Generation.output_spec G b hb
  rw [← dispatch_eq, Generation.decode_eq]
  exact ⟨Xs, ht, hr, hk, h⟩

end LinearFiber.EffectiveTables.Compact
