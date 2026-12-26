module

public import LinearFiber.InputConversion

/-!
# Deciding a one-row system from the ordinary input

For one row `a = A 0` the right-hand sides `z` with `fiber A (fun _ => z)` nonempty form the
monoid `{a ⬝ x : x ∈ ℕ^m}` of `ℤ`. On each side of zero its membership is eventually periodic: a
positive coefficient `p` maps members `n` to members `n + p`, and without one no positive value is
a member (`exists_period`). Hence a finite automaton reading the sign and the magnitude bits of the
ordinary encoding decides feasibility. It keeps the magnitude capped at a threshold `T`, the
current power of two capped at `T`, and both modulo a period `P` (`step`, `state_spec`).

* `DFA.prog`: a generic fixed bit program running a finite automaton over `ordTuple` of one integer.
  The control state is kept on the left stack in a fixed binary code. Zero random bits; time
  `(6 K + 7) (n + 1) + 6 K + 10` for `n` magnitude bits and code length `K` (`DFA.prog_runs`).
* `oneProg_runs`: for every `A : Matrix (Fin 1) (Fin m) ℤ`, every `b` and every stream, the fixed
  program `oneProg A` goes from `ordInput b` to `⟨[], [], decide (fiber A b).Nonempty⟩` with zero
  random bits in `oneTime A b ≤ oneConst A * inputLen b` steps (`oneTime_le`).
* `oneProg_classify`: on a nontrivial cone the register gives the classification `empty` or
  `infinite`; it agrees with the bit of the auxiliary stage on the padded layout
  (`oneProg_bit_eq_auxStage`).

The threshold and the period are obtained by choice (`exists_period`); the module proves that the
program exists and is fixed for each matrix, not how to compute its constants. The decision does
not use the cone test, so it holds for every one-row matrix; only the classification uses a
nontrivial cone. Systems with several rows are not treated here.
-/

@[expose] public section

open Matrix

namespace LinearFiber.AuxInput

open Cost Arithmetic InputEncoding InputConversion

/-! ## Binary codes of a finite control -/

/-- The `K` low bits of `i`, least significant first. -/
def binList : ℕ → ℕ → List Bool
  | 0, _ => []
  | K + 1, i => decide (i % 2 = 1) :: binList K (i / 2)

theorem length_binList : ∀ (K i : ℕ), (binList K i).length = K
  | 0, _ => rfl
  | K + 1, i => by simp [binList, length_binList K]

theorem uval_binList : ∀ (K i : ℕ), uval (binList K i) = i % 2 ^ K
  | 0, i => by simp [binList, Nat.mod_one]
  | K + 1, i => by
    rw [binList, uval_cons, uval_binList K, pow_succ', Nat.mod_mul]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

section Code

variable {α : Type} [Fintype α] [Nonempty α]

/-- Fixed-length binary code of a finite type. -/
noncomputable def enc (a : α) : List Bool :=
  binList (Fintype.card α) (Fintype.equivFin α a)

open Classical in
/-- Decoding of `enc`. -/
noncomputable def dec (l : List Bool) : α :=
  if h : uval l < Fintype.card α then (Fintype.equivFin α).symm ⟨uval l, h⟩
  else Classical.choice inferInstance

omit [Nonempty α] in
theorem length_enc (a : α) : (enc a).length = Fintype.card α := length_binList _ _

theorem dec_enc (a : α) : dec (enc a) = a := by
  have hlt : ((Fintype.equivFin α a : ℕ)) < 2 ^ Fintype.card α :=
    (Fintype.equivFin α a).isLt.trans Nat.lt_two_pow_self
  have hu : uval (enc a) = Fintype.equivFin α a := by
    rw [enc, uval_binList, Nat.mod_eq_of_lt hlt]
  unfold dec
  rw [dite_eq_left_of_eq_true (eq_true (hu ▸ (Fintype.equivFin α a).isLt))]
  apply (Fintype.equivFin α).injective
  simp [hu]

end Code

/-! ## A finite automaton over one ordinary integer -/

namespace DFA

variable {α : Type} [Fintype α] [Nonempty α]

/-- One loop iteration: decode the state, read a pair; on `[true, x]` take the transition `x`,
on the end pair `[false, false]` keep the state. -/
noncomputable def body (δ : α → Bool → α) : Prog :=
  decodeL (Fintype.card α) fun st =>
    decodeR 2 fun pr =>
      if pr.headD false then pushL (enc (δ (dec (α := α) st) (pr.tail.headD false)))
      else pushL (enc (dec (α := α) st))

/-- The fixed program: read the frame bit and the sign, push the initial state, run the
automaton over the magnitude frame and leave the output in the register. -/
noncomputable def prog (q₀ : Bool → α) (δ : α → Bool → α) (out : α → Bool) : Prog :=
  decodeR 2 fun pr =>
    .seq (pushL (enc (q₀ (pr.tail.headD false))))
      (.seq (.scan (body δ)) (decodeL (Fintype.card α) fun st => setBit (out (dec (α := α) st))))

/-- Exact bit time on `n` magnitude bits. -/
def time (K n : ℕ) : ℕ := (6 * K + 7) * (n + 1) + 6 * K + 10

theorem reach_body_bit (δ : α → Bool → α) (q : α) (x : Bool) (L R : List Bool) :
    Reach (body δ) (enc q ++ L) (true :: x :: R) (At (enc (δ q x) ++ L) R)
      (6 * Fintype.card α + 6) := by
  have hp := reach_pushL (enc (δ q x)) L R
  rw [length_enc] at hp
  have hR := reach_decodeR' (l := [true, x]) (k := 2) rfl (L := L) (R := R)
    (f := fun pr =>
      if pr.headD false then pushL (enc (δ (dec (enc q)) (pr.tail.headD false)))
      else pushL (enc (dec (α := α) (enc q))))
    (by simpa [dec_enc] using hp)
  have hL := reach_decodeL' (l := enc q) (length_enc q) (L := L) (R := true :: x :: R)
    (f := fun st =>
      decodeR 2 fun pr =>
        if pr.headD false then pushL (enc (δ (dec (α := α) st) (pr.tail.headD false)))
        else pushL (enc (dec (α := α) st))) hR
  exact hL.mono (fun _ h => h) (by ring)

theorem reach_body_end (δ : α → Bool → α) (q : α) (L : List Bool) :
    Reach (body δ) (enc q ++ L) [false, false] (At (enc q ++ L) [])
      (6 * Fintype.card α + 6) := by
  have hp := reach_pushL (enc q) L []
  rw [length_enc] at hp
  have hR := reach_decodeR' (l := [false, false]) (k := 2) rfl (L := L) (R := [])
    (f := fun pr =>
      if pr.headD false then pushL (enc (δ (dec (enc q)) (pr.tail.headD false)))
      else pushL (enc (dec (α := α) (enc q))))
    (P := At (enc q ++ L) []) (c := 2 * Fintype.card α) (by simpa [dec_enc] using hp)
  have hL := reach_decodeL' (l := enc q) (length_enc q) (L := L) (R := [false, false])
    (f := fun st =>
      decodeR 2 fun pr =>
        if pr.headD false then pushL (enc (δ (dec (α := α) st) (pr.tail.headD false)))
        else pushL (enc (dec (α := α) st))) hR
  exact hL.mono (fun _ h => h) (by ring)

theorem reach_loop (δ : α → Bool → α) (l : List Bool) (q : α) (L : List Bool) :
    Reach (.scan (body δ)) (enc q ++ L) (frame l) (At (enc (l.foldl δ q) ++ L) [])
      ((6 * Fintype.card α + 7) * (l.length + 1) + 1) := by
  induction l generalizing q with
  | nil =>
    exact (Reach.scan_more (by simp) (reach_body_end δ q L)
      (Reach.scan_done _ _)).mono (fun _ h => h) (by simp)
  | cons x l ih =>
    rw [frame_cons]
    exact (Reach.scan_more (by simp) (reach_body_bit δ q x L (frame l)) (ih (δ q x))).mono
      (fun _ h => by simpa using h) (by simp; ring)

theorem prog_runs (q₀ : Bool → α) (δ : α → Bool → α) (out : α → Bool) (s : Bool)
    (l : List Bool) (ω : Stream) :
    Runs (prog q₀ δ out) ⟨[], true :: s :: frame l, false⟩ ω
      ⟨[], [], out (l.foldl δ (q₀ s))⟩ 0 (time (Fintype.card α) l.length) := by
  have hp := reach_pushL (enc (q₀ s)) [] (frame l)
  rw [length_enc] at hp
  have hloop := reach_loop δ l (q₀ s) []
  have hend := reach_decodeL' (l := enc (l.foldl δ (q₀ s))) (length_enc _) (L := []) (R := [])
    (f := fun st => setBit (out (dec (α := α) st)))
    (by simpa [dec_enc] using reach_setBit (out (l.foldl δ (q₀ s))) [] [])
  have hall := reach_decodeR' (l := [true, s]) (k := 2) rfl (L := []) (R := frame l)
    (f := fun pr =>
      .seq (pushL (enc (q₀ (pr.tail.headD false))))
        (.seq (.scan (body δ)) (decodeL (Fintype.card α) fun st => setBit (out (dec (α := α) st)))))
    ((hp.mono (fun t ht => by simpa using ht) rfl).seq
      (hloop.seq (hend.mono (fun t ht => by simpa using ht) rfl)))
  obtain ⟨t, rfl, hr⟩ := hall false ω
  exact runs_congr hr rfl (by simp [time]; ring)

end DFA

/-! ## Eventual periodicity of one-row feasibility -/

section Period

/-- A set of naturals closed under adding `p > 0` is eventually periodic modulo `p`. -/
theorem eventually_periodic_of_closed (f : ℕ → Prop) (p : ℕ) (hp : 0 < p)
    (hc : ∀ n, f n → f (n + p)) :
    ∃ T, ∀ n n', T ≤ n → T ≤ n' → n % p = n' % p → (f n ↔ f n') := by
  classical
  have iter : ∀ n j, f n → f (n + p * j) := by
    intro n j h
    induction j with
    | zero => simpa using h
    | succ j ih => simpa [Nat.mul_succ, Nat.add_assoc] using hc _ ih
  -- `wit r` is some member of the residue class `r` if there is one.
  let wit : ℕ → ℕ := fun r => if h : ∃ j, f (r + p * j) then r + p * h.choose else 0
  let T := ∑ r ∈ Finset.range p, wit r
  have hwit : ∀ r < p, wit r ≤ T := fun r hr =>
    Finset.single_le_sum (f := wit) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hr)
  -- membership propagates upward in a residue class, and down to `T`
  have up : ∀ n n', n ≤ n' → n % p = n' % p → f n → f n' := by
    intro n n' hle hmod h
    obtain ⟨j, hj⟩ : p ∣ n' - n := (Nat.modEq_iff_dvd' hle).1 hmod
    have := iter n j h
    rwa [← hj, Nat.add_sub_cancel' hle] at this
  have down : ∀ n n', T ≤ n → n % p = n' % p → f n' → f n := by
    intro n n' hT hmod h
    have hr : n' % p < p := Nat.mod_lt _ hp
    have hex : ∃ j, f (n' % p + p * j) := ⟨n' / p, by rwa [Nat.mod_add_div]⟩
    have hw : wit (n' % p) = n' % p + p * hex.choose := by simp [wit, hex]
    have hle : n' % p + p * hex.choose ≤ n := hw ▸ (hwit _ hr).trans hT
    refine up _ n hle ?_ hex.choose_spec
    rw [hmod, Nat.add_mul_mod_self_left, Nat.mod_mod]
  exact ⟨T, fun n n' hn hn' hmod =>
    ⟨fun h => down n' n hn' hmod.symm h, fun h => down n n' hn hmod h⟩⟩

/-- Eventual periodicity modulo `p` gives eventual periodicity modulo any multiple. -/
theorem periodic_mul {f : ℕ → Prop} {p T : ℕ}
    (h : ∀ n n', T ≤ n → T ≤ n' → n % p = n' % p → (f n ↔ f n')) (q : ℕ) :
    ∀ n n', T ≤ n → T ≤ n' → n % (p * q) = n' % (p * q) → (f n ↔ f n') :=
  fun n n' hn hn' hmod => h n n' hn hn' (by
    rw [← Nat.mod_mod_of_dvd n (Dvd.intro q rfl), ← Nat.mod_mod_of_dvd n' (Dvd.intro q rfl), hmod])

variable {m : ℕ} (A : Matrix (Fin 1) (Fin m) ℤ)

/-- Feasibility of the right-hand side `z`. -/
def Feas (z : ℤ) : Prop := (fiber A fun _ => z).Nonempty

theorem fiber_eq_const (b : Fin 1 → ℤ) : fiber A b = fiber A fun _ => b 0 := by
  congr 1
  funext i
  rw [Subsingleton.elim i 0]

theorem mem_fiber_one {z : ℤ} {x : Fin m → ℕ} :
    x ∈ fiber A (fun _ => z) ↔ ∑ j, A 0 j * (x j : ℤ) = z := by
  rw [mem_fiber]
  constructor
  · intro h; exact congrFun h 0
  · intro h; funext i; rw [Subsingleton.elim i 0]; exact h

/-- Adding a unit of coordinate `j` adds `A 0 j` to the right-hand side. -/
theorem feas_add {z : ℤ} (hz : Feas A z) (j : Fin m) : Feas A (z + A 0 j) := by
  obtain ⟨x, hx⟩ := hz
  refine ⟨Function.update x j (x j + 1), (mem_fiber_one A).2 ?_⟩
  rw [(mem_fiber_one A).1 hx |>.symm]
  have : ∀ i, ((Function.update x j (x j + 1) i : ℕ) : ℤ) = x i + if i = j then 1 else 0 := by
    intro i
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  simp only [this, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- On each side of zero, feasibility is eventually periodic. -/
theorem exists_side_period (s : Bool) :
    ∃ p T : ℕ, 0 < p ∧ ∀ n n' : ℕ, T ≤ n → T ≤ n' → n % p = n' % p →
      (Feas A (if s then -(n : ℤ) else n) ↔ Feas A (if s then -(n' : ℤ) else n')) := by
  by_cases hj : ∃ j, 0 < (if s then -A 0 j else A 0 j)
  · obtain ⟨j, hj⟩ := hj
    set p := (if s then -A 0 j else A 0 j).toNat with hp
    have hp0 : 0 < p := by omega
    obtain ⟨T, hT⟩ := eventually_periodic_of_closed
      (fun n => Feas A (if s then -(n : ℤ) else n)) p hp0 fun n h => by
        have := feas_add A h j
        convert this using 2
        cases s <;> simp at hj hp ⊢ <;> omega
    exact ⟨p, T, hp0, hT⟩
  · push Not at hj
    refine ⟨1, 1, one_pos, fun n n' hn hn' _ => ?_⟩
    have hno : ∀ n : ℕ, 1 ≤ n → ¬ Feas A (if s then -(n : ℤ) else n) := by
      rintro n hn ⟨x, hx⟩
      have h := (mem_fiber_one A).1 hx
      have hle : ∀ i, (if s then -1 else 1) * (A 0 i * (x i : ℤ)) ≤ 0 := fun i => by
        have := hj i
        have hx0 : (0 : ℤ) ≤ x i := Int.natCast_nonneg _
        cases s <;> simp at this ⊢ <;> nlinarith
      have hsum : (if s then -1 else 1) * ∑ i, A 0 i * (x i : ℤ) ≤ 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_nonpos fun i _ => hle i
      rw [h] at hsum
      cases s <;> simp at hsum <;> omega
    exact ⟨fun h => absurd h (hno n hn), fun h => absurd h (hno n' hn')⟩

/-- A common period `P + 1` and threshold `T` for both signs. -/
theorem exists_period :
    ∃ P T : ℕ, ∀ s : Bool, ∀ n n' : ℕ, T ≤ n → T ≤ n' → n % (P + 1) = n' % (P + 1) →
      (Feas A (if s then -(n : ℤ) else n) ↔ Feas A (if s then -(n' : ℤ) else n')) := by
  obtain ⟨p₁, T₁, hp₁, h₁⟩ := exists_side_period A false
  obtain ⟨p₂, T₂, hp₂, h₂⟩ := exists_side_period A true
  refine ⟨p₁ * p₂ - 1, max T₁ T₂, fun s n n' hn hn' hmod => ?_⟩
  have hP : p₁ * p₂ - 1 + 1 = p₁ * p₂ := by have := Nat.mul_pos hp₁ hp₂; omega
  rw [hP] at hmod
  cases s
  · exact periodic_mul h₁ p₂ n n' (le_of_max_le_left hn) (le_of_max_le_left hn') hmod
  · rw [Nat.mul_comm] at hmod
    exact periodic_mul h₂ p₁ n n' (le_of_max_le_right hn) (le_of_max_le_right hn') hmod

/-- The period minus one. -/
noncomputable def per : ℕ := (exists_period A).choose

/-- The threshold. -/
noncomputable def thr : ℕ := (exists_period A).choose_spec.choose

theorem per_spec (s : Bool) (n n' : ℕ) (hn : thr A ≤ n) (hn' : thr A ≤ n')
    (hmod : n % (per A + 1) = n' % (per A + 1)) :
    Feas A (if s then -(n : ℤ) else n) ↔ Feas A (if s then -(n' : ℤ) else n') :=
  (exists_period A).choose_spec.choose_spec s n n' hn hn' hmod

end Period

/-! ## The automaton -/

section Automaton

open Classical

variable {m : ℕ} (A : Matrix (Fin 1) (Fin m) ℤ)

/-- Control state: sign, magnitude capped at `T`, power of two capped at `T`, magnitude and power
of two modulo `P + 1`. -/
abbrev State := Bool × Fin (thr A + 1) × Fin (thr A + 1) × Fin (per A + 1) × Fin (per A + 1)

/-- The state after reading the magnitude bits `l` under sign `s`. -/
noncomputable def stateOf (s : Bool) (l : List Bool) : State A :=
  (s, ⟨min (uval l) (thr A), by omega⟩, ⟨min (2 ^ l.length) (thr A), by omega⟩,
    ⟨uval l % (per A + 1), Nat.mod_lt _ (by omega)⟩,
    ⟨2 ^ l.length % (per A + 1), Nat.mod_lt _ (by omega)⟩)

/-- Initial state. -/
noncomputable def init (s : Bool) : State A := stateOf A s []

/-- Transition on the next (more significant) magnitude bit. -/
noncomputable def step (q : State A) (x : Bool) : State A :=
  (q.1, ⟨min (q.2.1.val + x.toNat * q.2.2.1.val) (thr A), by omega⟩,
    ⟨min (2 * q.2.2.1.val) (thr A), by omega⟩,
    ⟨(q.2.2.2.1.val + x.toNat * q.2.2.2.2.val) % (per A + 1), Nat.mod_lt _ (by omega)⟩,
    ⟨2 * q.2.2.2.2.val % (per A + 1), Nat.mod_lt _ (by omega)⟩)

/-- Output: exact lookup below the threshold, the residue class at or above it. -/
noncomputable def out (q : State A) : Bool :=
  let n := if q.2.1.val < thr A then q.2.1.val else thr A * (per A + 1) + q.2.2.2.1.val
  decide (Feas A (if q.1 then -(n : ℤ) else n))

theorem step_stateOf (s : Bool) (l : List Bool) (x : Bool) :
    step A (stateOf A s l) x = stateOf A s (l ++ [x]) := by
  simp only [step, stateOf, uval_append_singleton, List.length_append, List.length_singleton]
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

theorem foldl_stateOf (s : Bool) (l pre : List Bool) :
    l.foldl (step A) (stateOf A s pre) = stateOf A s (pre ++ l) := by
  induction l generalizing pre with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, step_stateOf, ih]
    simp

theorem out_stateOf (z : ℤ) :
    out A (stateOf A (decide (z < 0)) (magBits z.natAbs)) = decide (Feas A z) := by
  have hz : (if decide (z < 0) then -(z.natAbs : ℤ) else z.natAbs) = z := by
    rcases Int.natAbs_eq z with h | h <;> by_cases hz : z < 0 <;>
      simp only [hz, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> omega
  simp only [out, stateOf, uval_magBits]
  congr 1
  apply propext
  by_cases hlt : z.natAbs < thr A
  · rw [min_eq_left hlt.le]
    simp only [hlt, ↓reduceIte, hz]
  · rw [min_eq_right (by omega)]
    simp only [lt_irrefl, ↓reduceIte]
    have hT : thr A ≤ thr A * (per A + 1) + z.natAbs % (per A + 1) :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.le_add_right _ _)
    rw [per_spec A _ _ z.natAbs hT (by omega) (by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod]),
      hz]

end Automaton

/-! ## The program for one row -/

section OneRow

open Classical

variable {m : ℕ} (A : Matrix (Fin 1) (Fin m) ℤ)

/-- The fixed program for the one-row matrix `A`. -/
noncomputable def oneProg : Prog := DFA.prog (init A) (step A) (out A)

/-- The code length of the control. -/
noncomputable def codeLen : ℕ := Fintype.card (State A)

/-- The exact bit time of `oneProg A`. -/
noncomputable def oneTime (b : Fin 1 → ℤ) : ℕ := DFA.time (codeLen A) (b 0).natAbs.size

/-- The constant of the linear time bound. -/
noncomputable def oneConst : ℕ := 6 * codeLen A + 10

theorem ordTuple_one (b : Fin 1 → ℤ) :
    ordTuple b = true :: decide (b 0 < 0) :: frame (magBits (b 0).natAbs) := by
  simp [ordTuple, ordBits, frame_cons]

theorem inputLen_one (b : Fin 1 → ℤ) : inputLen b = (b 0).natAbs.size + 2 := by
  unfold inputLen intLen; simp; omega

/-- **Decision from the ordinary input.** For every right-hand side and every stream, the fixed
program `oneProg A` reads `ordInput b` completely, draws no random bit, and halts with empty stacks
and register `true` exactly when `fiber A b` is nonempty. -/
theorem oneProg_runs (b : Fin 1 → ℤ) (ω : Stream) :
    Runs (oneProg A) (ordInput b) ω ⟨[], [], decide (fiber A b).Nonempty⟩ 0 (oneTime A b) := by
  have h := DFA.prog_runs (init A) (step A) (out A) (decide (b 0 < 0))
    (magBits (b 0).natAbs) ω
  rw [init, foldl_stateOf, List.nil_append, out_stateOf, length_magBits] at h
  rw [ordInput, ordTuple_one, oneProg, oneTime, codeLen, fiber_eq_const]
  exact h

/-- The time is linear in the input length. -/
theorem oneTime_le (b : Fin 1 → ℤ) : oneTime A b ≤ oneConst A * inputLen b := by
  rw [oneTime, DFA.time, oneConst, inputLen_one]
  nlinarith

/-- The decision as a statement with explicit constant: one fixed program, zero random bits,
linear time. -/
theorem oneProg_linear :
    ∃ C : ℕ, ∀ b ω, ∃ d, Runs (oneProg A) (ordInput b) ω
      ⟨[], [], decide (fiber A b).Nonempty⟩ 0 d ∧ d ≤ C * inputLen b :=
  ⟨oneConst A, fun b ω => ⟨_, oneProg_runs A b ω, oneTime_le A b⟩⟩

/-- Any run of `oneProg A` from the ordinary input is this one. -/
theorem oneProg_unique {b : Fin 1 → ℤ} {ω : Stream} {t : Tape} {n c : ℕ}
    (h : Runs (oneProg A) (ordInput b) ω t n c) :
    t = ⟨[], [], decide (fiber A b).Nonempty⟩ ∧ n = 0 ∧ c = oneTime A b :=
  (oneProg_runs A b ω).unique h

/-- **Agreement with the auxiliary stage.** The register equals the bit of `Main.auxStage A` on
the padded layout `Main.inputTape A b`. -/
theorem oneProg_bit_eq_auxStage (b : Fin 1 → ℤ) :
    decide (fiber A b).Nonempty = (Main.auxStage A).bit (Main.inputTape A b) := by
  have := Main.auxStage_bit A b
  cases h : (Main.auxStage A).bit (Main.inputTape A b)
  · rw [h] at this; simpa using fun hne => absurd (this.2 hne) (by simp)
  · rw [h] at this; simpa using this.1 rfl

/-- **Classification on a nontrivial cone.** The register selects `infinite` or `empty`. -/
theorem oneProg_classify (hc : Cone.fiberTrivial A = false) (b : Fin 1 → ℤ) :
    ClassifiesAs (fiber A b)
      (if decide (fiber A b).Nonempty then .infinite else .empty) := by
  by_cases hne : (fiber A b).Nonempty
  · simp only [hne, decide_true, ite_true]
    exact (Cone.fiber_infinite_iff hne).2 hc
  · simp only [hne, decide_false]
    exact Set.not_nonempty_iff_eq_empty.1 hne

/-- The decision of `Main.coneExec A` is the one read from the register of `oneProg A`. -/
theorem coneExec_decision_eq (b : Fin 1 → ℤ) :
    (Main.coneExec A b).decision =
      if decide (fiber A b).Nonempty then .infinite else .empty := by
  rw [oneProg_bit_eq_auxStage]; rfl

/-- `Main.coneExec A` with the decision cost of `oneProg A` on the ordinary input. -/
noncomputable def oneConeExec (b : Fin 1 → ℤ) : Execution (Fin m → ℕ) :=
  { Main.coneExec A b with decideCost := oneTime A b }

theorem oneConeExec_classify (hc : Cone.fiberTrivial A = false) (b : Fin 1 → ℤ) :
    ClassifiesAs (fiber A b) (oneConeExec A b).decision := by
  show ClassifiesAs (fiber A b) (Main.coneExec A b).decision
  rw [coneExec_decision_eq]
  exact oneProg_classify A hc b

/-! ### Boundary cases -/

/-- Zero is always feasible. -/
theorem oneProg_zero_rhs : decide (fiber A fun _ => 0).Nonempty = true :=
  decide_eq_true ⟨0, (mem_fiber_one A).2 (by simp)⟩

/-- The zero row: feasible exactly for the zero right-hand side. -/
theorem zeroRow_feasible_iff (b : Fin 1 → ℤ) :
    (fiber (0 : Matrix (Fin 1) (Fin m) ℤ) b).Nonempty ↔ b 0 = 0 := by
  rw [fiber_eq_const]
  constructor
  · rintro ⟨x, hx⟩
    simpa using ((mem_fiber_one _).1 hx).symm
  · intro h
    exact ⟨0, (mem_fiber_one _).2 (by simp [h])⟩

/-- The row `(1, 0)` has a nontrivial cone. Its fiber is nonempty exactly for `b ≥ 0`; for
instance `-1` is rejected and `3` accepted. -/
theorem row10_feasible_iff (b : Fin 1 → ℤ) :
    (fiber !![(1 : ℤ), 0] b).Nonempty ↔ 0 ≤ b 0 := by
  rw [fiber_eq_const]
  constructor
  · rintro ⟨x, hx⟩
    have := (mem_fiber_one _).1 hx
    simp [Fin.sum_univ_two] at this
    omega
  · intro h
    refine ⟨![(b 0).toNat, 0], (mem_fiber_one _).2 ?_⟩
    simp [Fin.sum_univ_two]
    omega

theorem row10_nontrivial : Cone.fiberTrivial !![(1 : ℤ), 0] = false := by decide +kernel

end OneRow

end LinearFiber.AuxInput
