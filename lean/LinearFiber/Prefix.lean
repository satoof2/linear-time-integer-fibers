module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Deciding linear tests on a prefix of a word

A word consists of `d` binary fields; field `j` has `k j` bits and holds a natural number
`W j < 2 ^ k j`, read most significant bit first. A test is a list of rows `a · W ≤ b` with
integer coefficients.

* A partial field with value `v` and `l` unread bits has the integer completions
  `[v 2^l, (v + 1) 2^l - 1]` (`completes_iff`, `lo`, `hi`). The value of the first `r` bits of a
  `k`-bit field is `W / 2 ^ (k - r)` (`bitsVal_take`).
* `rowMin` and `rowMax` are the exact extrema of `a · W` over the product of completion intervals
  (`rowMin_le_dot`, `dot_le_rowMax`, `dot_argMin`, `dot_argMax`); their difference is
  `∑ |a j| (2 ^ l j - 1)` (`rowMax_sub_rowMin`).
* `step` rejects when some minimum exceeds its threshold, accepts when every maximum passes,
  and asks for more bits otherwise. A rejected prefix has no passing completion
  (`not_passes_of_step_eq_reject`), an accepted prefix has only passing completions
  (`passes_of_step_eq_accept`), and once all fields are read the step is decided
  (`step_of_rest_eq_zero`). Another round is only needed when some row is unresolved
  (`exists_unresolved_of_step_eq_more`).
* In rounds on a full word, `decisionRound` is the first decided round. It is at most the
  longest field length (`decisionRound_le_maxLen`), and its verdict agrees with the test on the
  full word (`outcome_eq`) and on every word sharing the prefix read so far
  (`passes_iff_of_round_eq_accept`, `not_passes_of_round_eq_reject`). The loop `refine` computes
  the verdict and the round (`refine_eq`).

These statements concern the decision only; the probability that a round is unresolved and the
bit cost of the procedure are treated elsewhere.
-/

@[expose] public section

namespace LinearFiber.Prefix

/-! ### Bits of a field -/

/-- The value of a most-significant-bit-first list of bits. -/
def bitsVal (bs : List Bool) : ℕ := bs.foldl (fun acc x => 2 * acc + x.toNat) 0

theorem foldl_bits (ys : List Bool) (a : ℕ) :
    ys.foldl (fun acc x => 2 * acc + x.toNat) a = a * 2 ^ ys.length + bitsVal ys := by
  induction ys generalizing a with
  | nil => simp [bitsVal]
  | cons y ys ih =>
    simp only [List.foldl_cons, List.length_cons, bitsVal]
    rw [ih, ih (2 * 0 + y.toNat)]
    ring

@[simp] theorem bitsVal_nil : bitsVal [] = 0 := rfl

theorem bitsVal_append (xs ys : List Bool) :
    bitsVal (xs ++ ys) = bitsVal xs * 2 ^ ys.length + bitsVal ys := by
  rw [bitsVal, List.foldl_append, foldl_bits]
  rfl

theorem bitsVal_lt (bs : List Bool) : bitsVal bs < 2 ^ bs.length := by
  induction bs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [bitsVal_append, List.length_append, List.length_singleton, pow_succ]
    have : bitsVal [x] = x.toNat := by cases x <;> rfl
    have hx : x.toNat ≤ 1 := Bool.toNat_le x
    simp only [this]
    omega

/-- The first `r` bits of a field of length `k` have the value `W / 2 ^ (k - r)`. For `r ≥ k`
this is the whole field. -/
theorem bitsVal_take (bs : List Bool) (r : ℕ) :
    bitsVal (bs.take r) = bitsVal bs / 2 ^ (bs.length - r) := by
  have h := bitsVal_append (bs.take r) (bs.drop r)
  rw [List.take_append_drop, List.length_drop] at h
  have hpos : 0 < 2 ^ (bs.length - r) := by positivity
  have hlt : bitsVal (bs.drop r) < 2 ^ (bs.length - r) := by
    simpa using bitsVal_lt (bs.drop r)
  rw [h, Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]

/-! ### Completion intervals -/

variable {d n : ℕ}

/-- `W` completes the prefix values `v` when `l j` bits of field `j` are still unread. -/
def Completes (v l W : Fin d → ℕ) : Prop := ∀ j, W j / 2 ^ l j = v j

instance (v l W : Fin d → ℕ) : Decidable (Completes v l W) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- Smallest completion `L_j = v_j 2^{l_j}` of field `j`. -/
def lo (v l : Fin d → ℕ) (j : Fin d) : ℕ := v j * 2 ^ l j

/-- Largest completion `U_j = (v_j + 1) 2^{l_j} - 1` of field `j`. -/
def hi (v l : Fin d → ℕ) (j : Fin d) : ℕ := (v j + 1) * 2 ^ l j - 1

theorem div_eq_iff {x v l : ℕ} : x / 2 ^ l = v ↔ v * 2 ^ l ≤ x ∧ x ≤ (v + 1) * 2 ^ l - 1 := by
  have hp : 0 < 2 ^ l := by positivity
  have hq : 0 < (v + 1) * 2 ^ l := Nat.mul_pos (Nat.succ_pos v) hp
  constructor
  · rintro rfl
    refine ⟨Nat.div_mul_le_self x _, ?_⟩
    have h2 : x < (x / 2 ^ l + 1) * 2 ^ l := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    omega
  · rintro ⟨h1, h2⟩
    have hlt : x < (v + 1) * 2 ^ l := by omega
    have := (Nat.le_div_iff_mul_le hp).mpr h1
    have := (Nat.div_lt_iff_lt_mul hp).mpr hlt
    omega

/-- The interval `[L_j, U_j]` contains exactly the integer completions of field `j`. -/
theorem completes_iff {v l W : Fin d → ℕ} :
    Completes v l W ↔ ∀ j, lo v l j ≤ W j ∧ W j ≤ hi v l j := by
  simp only [Completes, lo, hi, div_eq_iff]

theorem lo_le_hi (v l : Fin d → ℕ) (j : Fin d) : lo v l j ≤ hi v l j := by
  have hp : 0 < 2 ^ l j := by positivity
  simp only [lo, hi, add_mul, one_mul]
  omega

theorem hi_cast (v l : Fin d → ℕ) (j : Fin d) :
    (hi v l j : ℤ) = lo v l j + 2 ^ l j - 1 := by
  have hp : 0 < 2 ^ l j := by positivity
  have : 1 ≤ (v j + 1) * 2 ^ l j := Nat.mul_pos (Nat.succ_pos _) hp
  simp only [hi, lo, Nat.cast_sub this]
  push_cast
  ring

/-- With no unread bits the only completion is the prefix itself. -/
theorem completes_zero_iff {v W : Fin d → ℕ} : Completes v 0 W ↔ W = v := by
  simp [Completes, funext_iff]

/-! ### Row extrema -/

/-- The value `a · W` of a row. -/
def dot (a : Fin d → ℤ) (W : Fin d → ℕ) : ℤ := ∑ j, a j * (W j : ℤ)

/-- `m_a`: the minimum of `a · W` over the completions. -/
def rowMin (a : Fin d → ℤ) (v l : Fin d → ℕ) : ℤ :=
  ∑ j, if 0 < a j then a j * (lo v l j : ℤ) else a j * (hi v l j : ℤ)

/-- `M_a`: the maximum of `a · W` over the completions. -/
def rowMax (a : Fin d → ℤ) (v l : Fin d → ℕ) : ℤ :=
  ∑ j, if 0 < a j then a j * (hi v l j : ℤ) else a j * (lo v l j : ℤ)

/-- A completion attaining `rowMin`. -/
def argMin (a : Fin d → ℤ) (v l : Fin d → ℕ) (j : Fin d) : ℕ :=
  if 0 < a j then lo v l j else hi v l j

/-- A completion attaining `rowMax`. -/
def argMax (a : Fin d → ℤ) (v l : Fin d → ℕ) (j : Fin d) : ℕ :=
  if 0 < a j then hi v l j else lo v l j

theorem rowMin_le_dot {a : Fin d → ℤ} {v l W : Fin d → ℕ} (h : Completes v l W) :
    rowMin a v l ≤ dot a W := by
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨h1, h2⟩ := completes_iff.mp h j
  have h1' : (lo v l j : ℤ) ≤ W j := by exact_mod_cast h1
  have h2' : (W j : ℤ) ≤ hi v l j := by exact_mod_cast h2
  split_ifs with ha
  · exact mul_le_mul_of_nonneg_left h1' ha.le
  · exact mul_le_mul_of_nonpos_left h2' (not_lt.mp ha)

theorem dot_le_rowMax {a : Fin d → ℤ} {v l W : Fin d → ℕ} (h : Completes v l W) :
    dot a W ≤ rowMax a v l := by
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨h1, h2⟩ := completes_iff.mp h j
  have h1' : (lo v l j : ℤ) ≤ W j := by exact_mod_cast h1
  have h2' : (W j : ℤ) ≤ hi v l j := by exact_mod_cast h2
  split_ifs with ha
  · exact mul_le_mul_of_nonneg_left h2' ha.le
  · exact mul_le_mul_of_nonpos_left h1' (not_lt.mp ha)

theorem completes_argMin (a : Fin d → ℤ) (v l : Fin d → ℕ) : Completes v l (argMin a v l) := by
  refine completes_iff.mpr fun j => ?_
  have := lo_le_hi v l j
  unfold argMin; split_ifs <;> omega

theorem completes_argMax (a : Fin d → ℤ) (v l : Fin d → ℕ) : Completes v l (argMax a v l) := by
  refine completes_iff.mpr fun j => ?_
  have := lo_le_hi v l j
  unfold argMax; split_ifs <;> omega

theorem dot_argMin (a : Fin d → ℤ) (v l : Fin d → ℕ) : dot a (argMin a v l) = rowMin a v l := by
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold argMin; split_ifs <;> rfl

theorem dot_argMax (a : Fin d → ℤ) (v l : Fin d → ℕ) : dot a (argMax a v l) = rowMax a v l := by
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold argMax; split_ifs <;> rfl

/-- The extrema are exact: `rowMin` is the least value of the row over the completions. -/
theorem isLeast_rowMin (a : Fin d → ℤ) (v l : Fin d → ℕ) :
    IsLeast {z | ∃ W, Completes v l W ∧ dot a W = z} (rowMin a v l) :=
  ⟨⟨_, completes_argMin a v l, dot_argMin a v l⟩, fun _ ⟨_, hW, hz⟩ => hz ▸ rowMin_le_dot hW⟩

/-- The extrema are exact: `rowMax` is the greatest value of the row over the completions. -/
theorem isGreatest_rowMax (a : Fin d → ℤ) (v l : Fin d → ℕ) :
    IsGreatest {z | ∃ W, Completes v l W ∧ dot a W = z} (rowMax a v l) :=
  ⟨⟨_, completes_argMax a v l, dot_argMax a v l⟩, fun _ ⟨_, hW, hz⟩ => hz ▸ dot_le_rowMax hW⟩

/-- `M_a - m_a = ∑ |a_j| (2^{l_j} - 1)`; fields with no unread bit contribute zero. -/
theorem rowMax_sub_rowMin (a : Fin d → ℤ) (v l : Fin d → ℕ) :
    rowMax a v l - rowMin a v l = ∑ j, |a j| * ((2 : ℤ) ^ l j - 1) := by
  rw [rowMax, rowMin, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hi_cast]
  split_ifs with ha
  · rw [abs_of_pos ha]; ring
  · rw [abs_of_nonpos (not_lt.mp ha)]; ring

theorem rowMin_le_rowMax (a : Fin d → ℤ) (v l : Fin d → ℕ) : rowMin a v l ≤ rowMax a v l :=
  (rowMin_le_dot (completes_argMin a v l)).trans (dot_le_rowMax (completes_argMin a v l))

/-- Once every field is read both extrema equal the row value of the prefix. -/
theorem rowMin_zero (a : Fin d → ℤ) (v : Fin d → ℕ) : rowMin a v 0 = dot a v := by
  have := rowMin_le_dot (a := a) (completes_zero_iff.mpr (rfl : v = v))
  have h2 := dot_le_rowMax (a := a) (completes_zero_iff.mpr (rfl : v = v))
  have h3 := rowMax_sub_rowMin a v 0
  simp only [Pi.zero_apply, pow_zero, sub_self, mul_zero, Finset.sum_const_zero] at h3
  omega

theorem rowMax_zero (a : Fin d → ℤ) (v : Fin d → ℕ) : rowMax a v 0 = dot a v := by
  have h3 := rowMax_sub_rowMin a v 0
  simp only [Pi.zero_apply, pow_zero, sub_self, mul_zero, Finset.sum_const_zero] at h3
  rw [← rowMin_zero a v]; omega

/-- A row value strictly inside a straddling interval is within its width of the threshold. This
holds for completions that pass as well as for those that fail. -/
theorem abs_dot_sub_le {a : Fin d → ℤ} {v l W : Fin d → ℕ} {b : ℤ} (h : Completes v l W)
    (h1 : rowMin a v l ≤ b) (h2 : b ≤ rowMax a v l) :
    |dot a W - b| ≤ rowMax a v l - rowMin a v l := by
  have := rowMin_le_dot (a := a) h
  have := dot_le_rowMax (a := a) h
  rw [abs_le]; constructor <;> linarith

/-! ### The two decisions -/

/-- A row test passes on a full word. -/
def Passes (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (W : Fin d → ℕ) : Prop :=
  ∀ i, dot (A i) W ≤ b i

instance (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (W : Fin d → ℕ) : Decidable (Passes A b W) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- Outcome of one comparison of a prefix with the rows. -/
inductive Verdict
  | reject
  | accept
  | more
  deriving DecidableEq, Repr

/-- Step 3 and Step 4 of the refinement: reject if some minimum exceeds its threshold, accept if
every maximum passes, and otherwise ask for one more bit of each unfinished field. -/
def step (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (v l : Fin d → ℕ) : Verdict :=
  if ∃ i, b i < rowMin (A i) v l then .reject
  else if ∀ i, rowMax (A i) v l ≤ b i then .accept
  else .more

/-- A rejected prefix has no passing completion. -/
theorem not_passes_of_step_eq_reject {A : Fin n → Fin d → ℤ} {b : Fin n → ℤ} {v l W : Fin d → ℕ}
    (hs : step A b v l = .reject) (hW : Completes v l W) : ¬ Passes A b W := by
  unfold step at hs
  split_ifs at hs with h
  obtain ⟨i, hi⟩ := h
  exact fun hp => absurd (hp i) (not_le.mpr (hi.trans_le (rowMin_le_dot hW)))

/-- An accepted prefix has only passing completions. -/
theorem passes_of_step_eq_accept {A : Fin n → Fin d → ℤ} {b : Fin n → ℤ} {v l W : Fin d → ℕ}
    (hs : step A b v l = .accept) (hW : Completes v l W) : Passes A b W := by
  unfold step at hs
  split_ifs at hs with h1 h2
  exact fun i => (dot_le_rowMax hW).trans (h2 i)

/-- A rejection means some single row fails on every completion. -/
theorem exists_row_of_step_eq_reject {A : Fin n → Fin d → ℤ} {b : Fin n → ℤ} {v l : Fin d → ℕ}
    (hs : step A b v l = .reject) : ∃ i, ∀ W, Completes v l W → b i < dot (A i) W := by
  unfold step at hs
  split_ifs at hs with h
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun W hW => hi.trans_le (rowMin_le_dot hW)⟩

/-- Another round is needed only if every minimum passes and some row is unresolved,
`m_a ≤ b < M_a`. -/
theorem exists_unresolved_of_step_eq_more {A : Fin n → Fin d → ℤ} {b : Fin n → ℤ}
    {v l : Fin d → ℕ} (hs : step A b v l = .more) :
    (∀ i, rowMin (A i) v l ≤ b i) ∧ ∃ i, rowMin (A i) v l ≤ b i ∧ b i < rowMax (A i) v l := by
  unfold step at hs
  split_ifs at hs with h1 h2
  push Not at h1 h2
  obtain ⟨i, hi⟩ := h2
  exact ⟨h1, i, h1 i, hi⟩

/-- Once all fields are read, the step is the test on the prefix itself; it is never `more`. -/
theorem step_of_rest_eq_zero (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (v : Fin d → ℕ) :
    step A b v 0 = if Passes A b v then .accept else .reject := by
  unfold step Passes
  simp only [rowMin_zero, rowMax_zero]
  by_cases h : ∀ i, dot (A i) v ≤ b i
  · have : ¬ ∃ i, b i < dot (A i) v := by push Not; exact h
    simp [this, h]
  · have : ∃ i, b i < dot (A i) v := by push Not at h; exact h
    simp [this, h]

/-! ### Rounds on a full word -/

/-- The value of the first `min (r, k j)` bits of each field after round `r`. -/
def pre (k W : Fin d → ℕ) (r : ℕ) (j : Fin d) : ℕ := W j / 2 ^ (k j - r)

/-- The number `(k j - r)₊` of unread bits of each field after round `r`. -/
def rest (k : Fin d → ℕ) (r : ℕ) (j : Fin d) : ℕ := k j - r

/-- Every field fits in its length. -/
def InRange (k W : Fin d → ℕ) : Prop := ∀ j, W j < 2 ^ k j

/-- The longest field; after this many rounds every field is read. -/
def maxLen (k : Fin d → ℕ) : ℕ := Finset.univ.sup k

theorem completes_pre (k W : Fin d → ℕ) (r : ℕ) : Completes (pre k W r) (rest k r) W :=
  fun _ => rfl

/-- A word completes the round-`r` prefix of `W` exactly when it agrees with `W` on that prefix. -/
theorem completes_pre_iff {k W W' : Fin d → ℕ} {r : ℕ} :
    Completes (pre k W r) (rest k r) W' ↔ pre k W' r = pre k W r := by
  simp [Completes, pre, rest, funext_iff]

/-- At round zero every prefix value is zero. -/
theorem pre_zero {k W : Fin d → ℕ} (h : InRange k W) : pre k W 0 = 0 := by
  funext j
  simp [pre, Nat.div_eq_of_lt (h j)]

theorem rest_eq_zero {k : Fin d → ℕ} {r : ℕ} (hr : maxLen k ≤ r) : rest k r = 0 := by
  funext j
  have : k j ≤ maxLen k := Finset.le_sup (f := k) (Finset.mem_univ j)
  simp only [rest, Pi.zero_apply]
  omega

theorem pre_of_maxLen_le {k : Fin d → ℕ} (W : Fin d → ℕ) {r : ℕ} (hr : maxLen k ≤ r) :
    pre k W r = W := by
  funext j
  have := congrFun (rest_eq_zero hr) j
  simp only [rest, Pi.zero_apply] at this
  simp [pre, this]

/-- The comparison made after round `r`. -/
def round (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (k W : Fin d → ℕ) (r : ℕ) : Verdict :=
  step A b (pre k W r) (rest k r)

theorem round_of_maxLen_le (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) {k : Fin d → ℕ}
    (W : Fin d → ℕ) {r : ℕ} (hr : maxLen k ≤ r) :
    round A b k W r = if Passes A b W then .accept else .reject := by
  rw [round, rest_eq_zero hr, pre_of_maxLen_le W hr, step_of_rest_eq_zero]

/-- The final round always decides. -/
theorem round_maxLen_ne_more (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (k W : Fin d → ℕ) :
    round A b k W (maxLen k) ≠ .more := by
  rw [round_of_maxLen_le A b W le_rfl]; split_ifs <;> simp

theorem exists_round_ne_more (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (k W : Fin d → ℕ) :
    ∃ r, round A b k W r ≠ .more :=
  ⟨_, round_maxLen_ne_more A b k W⟩

/-- The first round at which a decision is reached. -/
def decisionRound (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (k W : Fin d → ℕ) : ℕ :=
  Nat.find (exists_round_ne_more A b k W)

/-- The verdict of the refinement on the full word `W`. -/
def outcome (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (k W : Fin d → ℕ) : Verdict :=
  round A b k W (decisionRound A b k W)

theorem decisionRound_le_maxLen (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (k W : Fin d → ℕ) :
    decisionRound A b k W ≤ maxLen k :=
  Nat.find_min' _ (round_maxLen_ne_more A b k W)

theorem round_eq_more_of_lt {A : Fin n → Fin d → ℤ} {b : Fin n → ℤ} {k W : Fin d → ℕ} {r : ℕ}
    (hr : r < decisionRound A b k W) : round A b k W r = .more :=
  not_not.mp (Nat.find_min _ hr)

theorem outcome_ne_more (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (k W : Fin d → ℕ) :
    outcome A b k W ≠ .more :=
  Nat.find_spec (exists_round_ne_more A b k W)

/-- A rejection at any round is correct for every word sharing the prefix read so far. -/
theorem not_passes_of_round_eq_reject {A : Fin n → Fin d → ℤ} {b : Fin n → ℤ}
    {k W W' : Fin d → ℕ} {r : ℕ} (h : round A b k W r = .reject) (hW' : pre k W' r = pre k W r) :
    ¬ Passes A b W' :=
  not_passes_of_step_eq_reject h (completes_pre_iff.mpr hW')

/-- After an acceptance any completion of the prefix read so far, for example by fresh bits,
passes the test on the full word. -/
theorem passes_of_round_eq_accept {A : Fin n → Fin d → ℤ} {b : Fin n → ℤ}
    {k W W' : Fin d → ℕ} {r : ℕ} (h : round A b k W r = .accept) (hW' : pre k W' r = pre k W r) :
    Passes A b W' :=
  passes_of_step_eq_accept h (completes_pre_iff.mpr hW')

/-- The same statements as an equality of verdicts with the full-word test. -/
theorem round_eq_of_ne_more {A : Fin n → Fin d → ℤ} {b : Fin n → ℤ} {k W W' : Fin d → ℕ}
    {r : ℕ} (h : round A b k W r ≠ .more) (hW' : pre k W' r = pre k W r) :
    round A b k W r = if Passes A b W' then .accept else .reject := by
  cases hv : round A b k W r with
  | reject => simp [not_passes_of_round_eq_reject hv hW']
  | accept => simp [passes_of_round_eq_accept hv hW']
  | more => exact absurd hv h

/-- The refinement agrees with the test on the full word. -/
theorem outcome_eq (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (k W : Fin d → ℕ) :
    outcome A b k W = if Passes A b W then .accept else .reject :=
  round_eq_of_ne_more (outcome_ne_more A b k W) rfl

theorem passes_iff_outcome_eq_accept (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (k W : Fin d → ℕ) :
    Passes A b W ↔ outcome A b k W = .accept := by
  rw [outcome_eq]; split_ifs with h <;> simp [h]

/-- If a further round is needed after round `r`, some row is unresolved at round `r`. -/
theorem exists_unresolved_of_lt_decisionRound {A : Fin n → Fin d → ℤ} {b : Fin n → ℤ}
    {k W : Fin d → ℕ} {r : ℕ} (hr : r < decisionRound A b k W) :
    ∃ i, rowMin (A i) (pre k W r) (rest k r) ≤ b i ∧ b i < rowMax (A i) (pre k W r) (rest k r) :=
  (exists_unresolved_of_step_eq_more (round_eq_more_of_lt hr)).2

/-- The refinement loop: starting at round `r`, compare and read further bits while the verdict is
`more`, for at most `fuel` additional rounds. Returns the verdict and the round where it stopped. -/
def refine (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (k W : Fin d → ℕ) : ℕ → ℕ → Verdict × ℕ
  | r, 0 => (round A b k W r, r)
  | r, fuel + 1 =>
    match round A b k W r with
    | .more => refine A b k W (r + 1) fuel
    | v => (v, r)

theorem refine_eq_of_le {A : Fin n → Fin d → ℤ} {b : Fin n → ℤ} {k W : Fin d → ℕ} :
    ∀ fuel r, r ≤ decisionRound A b k W → decisionRound A b k W ≤ r + fuel →
      refine A b k W r fuel = (outcome A b k W, decisionRound A b k W) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r h1 h2
    have : r = decisionRound A b k W := by omega
    subst this; rfl
  | succ fuel ih =>
    intro r h1 h2
    rcases h1.lt_or_eq with h | h
    · rw [refine, round_eq_more_of_lt h]
      exact ih (r + 1) h (by omega)
    · subst h
      have hne := outcome_ne_more A b k W
      unfold outcome at hne ⊢
      rw [refine]
      split <;> simp_all

/-- Started at round zero with as many rounds as the longest field, the loop returns the
verdict of the refinement and the first decided round. -/
theorem refine_eq (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (k W : Fin d → ℕ) :
    refine A b k W 0 (maxLen k) = (outcome A b k W, decisionRound A b k W) :=
  refine_eq_of_le _ _ (Nat.zero_le _) (by simpa using decisionRound_le_maxLen A b k W)

theorem refine_fst (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (k W : Fin d → ℕ) :
    (refine A b k W 0 (maxLen k)).1 = if Passes A b W then .accept else .reject := by
  rw [refine_eq, outcome_eq]

/-! ### Boundary examples -/

-- Paper notation for one field of length 3 with prefix `10` read: completions `[4, 5]`.
example : lo ![2] ![1] 0 = 4 ∧ hi ![2] ![1] 0 = 5 := by decide

-- The first two bits of `101` have value `5 / 2 = 2`.
example : bitsVal ([true, false, true].take 2) = 2 := by decide

-- Two fields of lengths 2 and 3, `W = (2, 5)`, rows `x₁ - x₂ ≤ 0` and `x₂ ≤ 6`.
-- Round 0: intervals [0,3] × [0,7]; both rows unresolved. Round 1: [2,3] × [4,7]; still
-- unresolved. Round 2: {2} × [4,5]; both maxima pass, accept with one unread bit.
example : round ![![1, -1], ![0, 1]] ![0, 6] ![2, 3] ![2, 5] 0 = .more := by decide
example : round ![![1, -1], ![0, 1]] ![0, 6] ![2, 3] ![2, 5] 1 = .more := by decide
example : round ![![1, -1], ![0, 1]] ![0, 6] ![2, 3] ![2, 5] 2 = .accept := by decide
example : refine ![![1, -1], ![0, 1]] ![0, 6] ![2, 3] ![2, 5] 0 3 = (.accept, 2) := by decide

-- Each row has a feasible completion but no completion passes both: `x ≤ 0` and `-x ≤ -1` on
-- a one-bit field. Round 0 continues; the final round rejects.
example : round ![![1], ![-1]] ![0, -1] ![1] ![0] 0 = .more := by decide
example : refine ![![1], ![-1]] ![0, -1] ![1] ![0] 0 1 = (.reject, 1) := by decide
example : refine ![![1], ![-1]] ![0, -1] ![1] ![1] 0 1 = (.reject, 1) := by decide

-- Early rejection: `x ≥ 4` on a 2-bit field is rejected at round 0 without reading a bit.
example : refine ![![-1]] ![-4] ![2] ![3] 0 2 = (.reject, 0) := by decide

-- No fields: the test is decided at round 0 by the signs of the thresholds.
example : refine (n := 2) (d := 0) ![![], ![]] ![0, 3] ![] ![] 0 0 = (.accept, 0) := by decide
example : refine (n := 1) (d := 0) ![![]] ![-1] ![] ![] 0 0 = (.reject, 0) := by decide

-- A zero row is decided by its threshold at round 0; a field of length 0 is read at round 0.
example : refine ![![0, 0]] ![0] ![0, 4] ![0, 9] 0 4 = (.accept, 0) := by decide

-- No rows: accept at round 0.
example : refine (n := 0) ![] ![] ![3] ![5] 0 3 = (.accept, 0) := by decide

end LinearFiber.Prefix
