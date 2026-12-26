module

public import LinearFiber.Core
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The recession cone of a fixed system

For a system `A x = b, H x ≤ h` the fixed cone is `C = {v : A v = 0, H v ≤ 0}`; it does not depend
on the right-hand side `(b, h)`.

* Fourier–Motzkin elimination (`Sys`, `sol`, `elim`, `check`, `solve`) for systems `a ⬝ᵥ x ≤ c`
  over any ordered field. `check_iff`: `check` decides whether a system is feasible; `solve_mem`:
  `solve` returns a solution of a feasible system (back substitution by the largest lower bound,
  else the smallest upper bound, else `0`). For a rational system the answer of `check` does not
  depend on the ordered field (`check_mapSys`), so a rational system with a real solution has a
  rational one (`sol_mapSys_nonempty_iff`).
* `coneIn F A H` is the cone over an ordered field `F`, `cone A H` the real cone, `intCone A H` its
  integer points. A cone is nonzero exactly when one of the `2 m` systems `v ∈ C, v i ≥ 1` or
  `v ∈ C, v i ≤ -1` is feasible (`coneSys`, `exists_ne_zero_coneIn_iff`).
* `coneTrivial A H : Bool` is computable from the fixed data and decides `C = {0}` over every
  ordered field and over the integers (`coneTrivial_iff_coneIn`, `coneTrivial_iff_cone`,
  `coneTrivial_iff_intCone`). `direction A H` clears the denominators of the rational solution of the
  first feasible system: it is in `intCone A H` and it is nonzero exactly when the cone is nontrivial
  (`direction_mem_intCone`, `direction_ne_zero_iff`).
* Boundedness (`poly A H b h` is the real feasible set). If the cone is trivial there is `c > 0`
  depending on `A, H` only with `c ‖x‖ ≤ ‖A x‖ + ∑ max ((H x)ᵢ, 0)` for all `x`
  (`exists_gauge_bound`), so `‖x‖ ≤ c⁻¹ (‖b‖ + ∑ max (hᵢ, 0))` on every `poly A H b h`
  (`exists_norm_le_of_mem_poly`, `isBounded_poly`). If it is not, a nonempty `poly A H b h` contains
  a ray and is unbounded (`not_isBounded_poly`, `isBounded_poly_iff`).
* Integer points: a nonzero integer direction generates infinitely many points `x + t v`, `t ∈ ℕ`,
  from one point `x` of `ineqSet A H b h` (`add_smul_mem_ineqSet`, `ineqSet_infinite_of_mem`); with a
  trivial cone `ineqSet A H b h` is finite. Hence a nonempty `ineqSet A H b h` is infinite exactly
  when `coneTrivial A H = false` (`ineqSet_infinite_iff`).
* Standard form `x ≥ 0` (the cone `{v ≥ 0 : A v = 0}`, `H = -1`): `fiberTrivial A`,
  `fiberDirection A : Fin m → ℕ`, `isBounded_relax`, `relax_isBounded_iff`, `add_smul_mem_fiber`,
  `fiber_finite`, `fiber_infinite_iff`.

The test runs before any right-hand side is supplied: its cost depends on `A` and `H` only.
-/

@[expose] public section

open Matrix

namespace LinearFiber.Cone

/-! ## Fourier–Motzkin elimination -/

section Fold

variable {α : Type*} [LinearOrder α]

theorem foldl_max_spec (a : α) (l : List α) :
    l.foldl max a ∈ a :: l ∧ ∀ z ∈ a :: l, z ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := ih (max a b)
    simp only [List.foldl_cons]
    refine ⟨?_, fun z hz => ?_⟩
    · rcases List.mem_cons.1 h1 with h | h
      · rw [h]; rcases max_choice a b with h' | h' <;> simp [h']
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact (le_max_left _ _).trans (h2 _ List.mem_cons_self)
      rcases List.mem_cons.1 hz with rfl | hz
      · exact (le_max_right _ _).trans (h2 _ List.mem_cons_self)
      · exact h2 z (List.mem_cons_of_mem _ hz)

theorem foldl_min_le (a : α) (l : List α) : ∀ z ∈ a :: l, l.foldl min a ≤ z := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    intro z hz
    have h2 := ih (min a b)
    simp only [List.foldl_cons] at h2 ⊢
    rcases List.mem_cons.1 hz with rfl | hz
    · exact (h2 _ List.mem_cons_self).trans (min_le_left _ _)
    rcases List.mem_cons.1 hz with rfl | hz
    · exact (h2 _ List.mem_cons_self).trans (min_le_right _ _)
    · exact h2 z (List.mem_cons_of_mem _ hz)

end Fold

section FourierMotzkin

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

/-- A system of linear inequalities in `n` variables: each row `(a, c)` means `a ⬝ᵥ x ≤ c`. -/
abbrev Sys (F : Type*) (n : ℕ) := List ((Fin n → F) × F)

/-- The solutions of a system. -/
def sol (S : Sys F n) : Set (Fin n → F) := {x | ∀ r ∈ S, r.1 ⬝ᵥ x ≤ r.2}

/-- Rows whose first coefficient vanishes. -/
def zeroRows (S : Sys F (n + 1)) : Sys F (n + 1) := S.filter fun r => r.1 0 = 0

/-- Rows giving an upper bound on the first variable. -/
def posRows (S : Sys F (n + 1)) : Sys F (n + 1) := S.filter fun r => 0 < r.1 0

/-- Rows giving a lower bound on the first variable. -/
def negRows (S : Sys F (n + 1)) : Sys F (n + 1) := S.filter fun r => r.1 0 < 0

/-- A row without its first coefficient. -/
def drop (r : (Fin (n + 1) → F) × F) : (Fin n → F) × F := (Fin.tail r.1, r.2)

/-- The nonnegative combination of an upper-bound row `p` and a lower-bound row `q` that cancels the
first variable. -/
def comb (p q : (Fin (n + 1) → F) × F) : (Fin n → F) × F :=
  ((-q.1 0) • Fin.tail p.1 + p.1 0 • Fin.tail q.1, -q.1 0 * p.2 + p.1 0 * q.2)

/-- One step of Fourier–Motzkin elimination: eliminate the first variable. -/
def elim (S : Sys F (n + 1)) : Sys F n :=
  (zeroRows S).map drop ++ (posRows S).flatMap fun p => (negRows S).map (comb p)

/-- Feasibility test: eliminate all variables and check the constants. -/
def check : (n : ℕ) → Sys F n → Bool
  | 0, S => S.all fun r => 0 ≤ r.2
  | n + 1, S => check n (elim S)

/-- The bound on the first variable given by a row at the remaining variables `x`. -/
def bnd (x : Fin n → F) (r : (Fin (n + 1) → F) × F) : F := (r.2 - Fin.tail r.1 ⬝ᵥ x) / r.1 0

/-- The largest lower bound, else the smallest upper bound, else `0`. -/
def pickVal : List F → List F → F
  | a :: l, _ => l.foldl max a
  | [], a :: l => l.foldl min a
  | [], [] => 0

/-- The value of the first variable chosen in back substitution. -/
def pick (S : Sys F (n + 1)) (x : Fin n → F) : F :=
  pickVal ((negRows S).map (bnd x)) ((posRows S).map (bnd x))

/-- Back substitution: a solution of every feasible system (`solve_mem`). -/
def solve : (n : ℕ) → Sys F n → Fin n → F
  | 0, _ => fun i => i.elim0
  | n + 1, S => Fin.cons (pick S (solve n (elim S))) (solve n (elim S))

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem dot_cons (a : Fin (n + 1) → F) (x₀ : F) (x : Fin n → F) :
    a ⬝ᵥ (Fin.cons x₀ x : Fin (n + 1) → F) = a 0 * x₀ + Fin.tail a ⬝ᵥ x := by
  simp [dotProduct, Fin.sum_univ_succ, Fin.tail]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem dot_eq_cons (a x : Fin (n + 1) → F) : a ⬝ᵥ x = a 0 * x 0 + Fin.tail a ⬝ᵥ Fin.tail x := by
  conv_lhs => rw [← Fin.cons_self_tail x]
  exact dot_cons a _ _

omit [IsStrictOrderedRing F] in
theorem mem_zeroRows {S : Sys F (n + 1)} {r} : r ∈ zeroRows S ↔ r ∈ S ∧ r.1 0 = 0 := by
  simp [zeroRows]

omit [IsStrictOrderedRing F] in
theorem mem_posRows {S : Sys F (n + 1)} {r} : r ∈ posRows S ↔ r ∈ S ∧ 0 < r.1 0 := by
  simp [posRows]

omit [IsStrictOrderedRing F] in
theorem mem_negRows {S : Sys F (n + 1)} {r} : r ∈ negRows S ↔ r ∈ S ∧ r.1 0 < 0 := by
  simp [negRows]

/-- Soundness of one elimination step: every row of `elim S` is a nonnegative combination. -/
theorem tail_mem_sol_elim {S : Sys F (n + 1)} {x : Fin (n + 1) → F} (hx : x ∈ sol S) :
    Fin.tail x ∈ sol (elim S) := by
  have key : ∀ r ∈ S, r.1 0 * x 0 + Fin.tail r.1 ⬝ᵥ Fin.tail x ≤ r.2 := fun r hr => by
    rw [← dot_eq_cons]; exact hx r hr
  intro r hr
  simp only [elim, List.mem_append, List.mem_map, List.mem_flatMap, mem_zeroRows, mem_posRows,
    mem_negRows] at hr
  rcases hr with ⟨r, ⟨hr, h0⟩, rfl⟩ | ⟨p, ⟨hp, hp0⟩, q, ⟨hq, hq0⟩, rfl⟩
  · simpa [drop, h0] using key r hr
  · have h1 := mul_le_mul_of_nonneg_left (key p hp) (neg_nonneg.2 hq0.le)
    have h2 := mul_le_mul_of_nonneg_left (key q hq) hp0.le
    simp only [comb, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith

omit [IsStrictOrderedRing F] in
theorem le_pickVal {lo up : List F} {z : F} (hz : z ∈ lo) : z ≤ pickVal lo up := by
  cases lo with
  | nil => simp at hz
  | cons a l => exact (foldl_max_spec a l).2 z hz

omit [IsStrictOrderedRing F] in
theorem pickVal_mem {lo up : List F} (h : lo ≠ []) : pickVal lo up ∈ lo := by
  cases lo with
  | nil => exact absurd rfl h
  | cons a l => exact (foldl_max_spec a l).1

omit [IsStrictOrderedRing F] in
theorem pickVal_le {up : List F} {z : F} (hz : z ∈ up) : pickVal [] up ≤ z := by
  cases up with
  | nil => simp at hz
  | cons a l => exact foldl_min_le a l z hz

/-- Completeness of one elimination step: a solution of `elim S` extends by `pick`. -/
theorem cons_pick_mem_sol {S : Sys F (n + 1)} {x : Fin n → F} (hx : x ∈ sol (elim S)) :
    (Fin.cons (pick S x) x : Fin (n + 1) → F) ∈ sol S := by
  have hzero : ∀ r ∈ S, r.1 0 = 0 → Fin.tail r.1 ⬝ᵥ x ≤ r.2 := fun r hr h0 =>
    hx (drop r) (List.mem_append_left _ (List.mem_map_of_mem (mem_zeroRows.2 ⟨hr, h0⟩)))
  have hpair : ∀ p ∈ S, 0 < p.1 0 → ∀ q ∈ S, q.1 0 < 0 →
      -q.1 0 * (Fin.tail p.1 ⬝ᵥ x) + p.1 0 * (Fin.tail q.1 ⬝ᵥ x) ≤ -q.1 0 * p.2 + p.1 0 * q.2 := by
    intro p hp hp0 q hq hq0
    have := hx (comb p q) (List.mem_append_right _ (List.mem_flatMap.2
      ⟨p, mem_posRows.2 ⟨hp, hp0⟩, List.mem_map_of_mem (mem_negRows.2 ⟨hq, hq0⟩)⟩))
    simpa [comb, add_dotProduct, smul_dotProduct] using this
  intro r hr
  rw [dot_cons]
  set x₀ := pick S x with hx₀
  rcases lt_trichotomy (r.1 0) 0 with hneg | hz | hpos
  · have hle : bnd x r ≤ x₀ :=
      le_pickVal (List.mem_map_of_mem (mem_negRows.2 ⟨hr, hneg⟩))
    rw [bnd, div_le_iff_of_neg hneg] at hle
    linarith
  · rw [hz, zero_mul, zero_add]; exact hzero r hr hz
  · suffices x₀ ≤ bnd x r by
      rw [bnd, le_div_iff₀ hpos] at this; linarith
    by_cases hlo : (negRows S).map (bnd x) = []
    · rw [hx₀, pick, hlo]
      exact pickVal_le (List.mem_map_of_mem (mem_posRows.2 ⟨hr, hpos⟩))
    · obtain ⟨q, hq, hqx⟩ := List.mem_map.1 (pickVal_mem (up := (posRows S).map (bnd x)) hlo)
      obtain ⟨hq, hq0⟩ := mem_negRows.1 hq
      have hc := hpair r hr hpos q hq hq0
      have hqe : x₀ * q.1 0 = q.2 - Fin.tail q.1 ⬝ᵥ x := by
        rw [hx₀, pick, ← hqx, bnd, div_mul_cancel₀ _ hq0.ne]
      rw [bnd, le_div_iff₀ hpos]
      by_contra hlt
      replace hlt := not_le.1 hlt
      nlinarith [mul_lt_mul_of_pos_left hlt (neg_pos.2 hq0)]

theorem sol_elim_nonempty_iff {S : Sys F (n + 1)} :
    (sol (elim S)).Nonempty ↔ (sol S).Nonempty :=
  ⟨fun ⟨_, hx⟩ => ⟨_, cons_pick_mem_sol hx⟩, fun ⟨_, hx⟩ => ⟨_, tail_mem_sol_elim hx⟩⟩

omit [IsStrictOrderedRing F] in
theorem sol_zero_nonempty_iff {S : Sys F 0} : (sol S).Nonempty ↔ ∀ r ∈ S, 0 ≤ r.2 := by
  have h0 : ∀ (a x : Fin 0 → F), a ⬝ᵥ x = 0 := fun _ _ => by simp [dotProduct]
  constructor
  · rintro ⟨x, hx⟩ r hr
    simpa [h0] using hx r hr
  · intro h
    exact ⟨fun i => i.elim0, fun r hr => by simpa [h0] using h r hr⟩

/-- `check` decides feasibility. -/
theorem check_iff : ∀ {n : ℕ} (S : Sys F n), check n S = true ↔ (sol S).Nonempty
  | 0, S => by simp [check, sol_zero_nonempty_iff]
  | n + 1, S => by rw [check, check_iff, sol_elim_nonempty_iff]

/-- `solve` returns a solution of every feasible system. -/
theorem solve_mem : ∀ {n : ℕ} {S : Sys F n}, (sol S).Nonempty → solve n S ∈ sol S
  | 0, S, ⟨x, hx⟩ => by
    have : solve 0 S = x := funext fun i => i.elim0
    rw [this]; exact hx
  | n + 1, S, hS => cons_pick_mem_sol (solve_mem (sol_elim_nonempty_iff.2 hS))

/-! ### Rational systems in other ordered fields -/

/-- A rational row cast to `F`. -/
def castRow (r : (Fin n → ℚ) × ℚ) : (Fin n → F) × F := (fun j => (r.1 j : F), (r.2 : F))

/-- A rational system cast to `F`. -/
def mapSys (S : Sys ℚ n) : Sys F n := S.map castRow

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem drop_castRow (r : (Fin (n + 1) → ℚ) × ℚ) : drop (castRow (F := F) r) = castRow (drop r) :=
  rfl

theorem comb_castRow (p q : (Fin (n + 1) → ℚ) × ℚ) :
    comb (castRow (F := F) p) (castRow q) = castRow (comb p q) := by
  ext j <;> simp [comb, castRow, Fin.tail]

theorem elim_mapSys (S : Sys ℚ (n + 1)) : elim (mapSys (F := F) S) = mapSys (elim S) := by
  have hz : zeroRows (mapSys (F := F) S) = mapSys (zeroRows S) := by
    simp only [zeroRows, mapSys, List.filter_map]
    congr 1; apply List.filter_congr; intro r _; simp [castRow]
  have hp : posRows (mapSys (F := F) S) = mapSys (posRows S) := by
    simp only [posRows, mapSys, List.filter_map]
    congr 1; apply List.filter_congr; intro r _; simp [castRow]
  have hn : negRows (mapSys (F := F) S) = mapSys (negRows S) := by
    simp only [negRows, mapSys, List.filter_map]
    congr 1; apply List.filter_congr; intro r _; simp [castRow]
  rw [elim, elim, hz, hp, hn]
  unfold mapSys
  rw [List.map_append, List.map_map, List.map_map, List.flatMap_map, List.map_flatMap]
  congr 1
  refine List.flatMap_congr fun p _ => ?_
  simp only [List.map_map]
  exact List.map_congr_left fun q _ => comb_castRow p q

/-- The answer of `check` on a rational system does not depend on the ordered field. -/
theorem check_mapSys : ∀ {n : ℕ} (S : Sys ℚ n), check n (mapSys (F := F) S) = check n S
  | 0, S => by simp [check, mapSys, castRow, Function.comp_def]
  | n + 1, S => by rw [check, check, elim_mapSys, check_mapSys]

/-- A rational system is feasible over `F` exactly when it is feasible over `ℚ`. -/
theorem sol_mapSys_nonempty_iff (S : Sys ℚ n) :
    (sol (mapSys (F := F) S)).Nonempty ↔ (sol S).Nonempty := by
  rw [← check_iff, ← check_iff, check_mapSys]

theorem mapSys_rat (S : Sys ℚ n) : mapSys (F := ℚ) S = S :=
  (List.map_congr_left fun r _ => by simp [castRow]).trans (List.map_id S)

end FourierMotzkin

/-! ## The cone and its computable test -/

section ConeTest

variable {k l m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)

/-- The recession cone `{v ∈ F^m : A v = 0, H v ≤ 0}` over an ordered field `F`. -/
def coneIn (F : Type*) [Field F] [LinearOrder F] : Set (Fin m → F) :=
  {v | A.map (Int.cast : ℤ → F) *ᵥ v = 0 ∧ ∀ i, (H.map (Int.cast : ℤ → F) *ᵥ v) i ≤ 0}

/-- The real recession cone `C = {v ∈ ℝ^m : A v = 0, H v ≤ 0}`. -/
noncomputable abbrev cone : Set (Fin m → ℝ) := coneIn A H ℝ

/-- The integer points of the cone. -/
def intCone : Set (Fin m → ℤ) := {v | A *ᵥ v = 0 ∧ ∀ i, (H *ᵥ v) i ≤ 0}

/-- The sign `+1` (`true`) or `-1` (`false`). -/
def sgn (s : Bool) : ℚ := if s then 1 else -1

/-- The rational system `A v = 0, H v ≤ 0, sgn s * v i ≥ 1`. -/
def coneSys (i : Fin m) (s : Bool) : Sys ℚ m :=
  (List.finRange k).map (fun r => (fun j => (A r j : ℚ), 0)) ++
  (List.finRange k).map (fun r => (fun j => -(A r j : ℚ), 0)) ++
  (List.finRange l).map (fun r => (fun j => (H r j : ℚ), 0)) ++
  [(fun j => if j = i then -sgn s else 0, -1)]

/-- The cone is trivial: computed from `A` and `H` by Fourier–Motzkin elimination over `ℚ`. -/
def coneTrivial : Bool :=
  (List.finRange m).all fun i => !check m (coneSys A H i true) && !check m (coneSys A H i false)

/-- The `2 m` candidate systems, in order. -/
def coneCands (m : ℕ) : List (Fin m × Bool) :=
  (List.finRange m).flatMap fun i => [(i, true), (i, false)]

/-- A rational point of the first feasible candidate system, or `0` if there is none. -/
def ratDirection : Fin m → ℚ :=
  match (coneCands m).find? (fun c => check m (coneSys A H c.1 c.2)) with
  | some c => solve m (coneSys A H c.1 c.2)
  | none => 0

/-- Clearing denominators: `q ↦ (∏ⱼ den qⱼ) q`. -/
def clearDen (q : Fin m → ℚ) : Fin m → ℤ :=
  fun j => (q j).num * ((∏ i, (q i).den) / (q j).den : ℕ)

/-- The integer direction: `ratDirection` with cleared denominators. -/
def direction : Fin m → ℤ := clearDen (ratDirection A H)

variable {A H}

section Field

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem dot_neg_fun (a v : Fin m → F) : (fun j => -a j) ⬝ᵥ v = -(a ⬝ᵥ v) := by
  simp [dotProduct]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem mulVec_map_apply (M : Matrix (Fin k) (Fin m) ℤ) (v : Fin m → F) (r : Fin k) :
    (M.map (Int.cast : ℤ → F) *ᵥ v) r = (fun j => (M r j : F)) ⬝ᵥ v := rfl

theorem smul_mem_coneIn {v : Fin m → F} (hv : v ∈ coneIn A H F) {t : F} (ht : 0 ≤ t) :
    t • v ∈ coneIn A H F := by
  refine ⟨by rw [mulVec_smul, hv.1, smul_zero], fun i => ?_⟩
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos ht (hv.2 i)

omit [IsStrictOrderedRing F] in
theorem zero_mem_coneIn : (0 : Fin m → F) ∈ coneIn A H F := ⟨mulVec_zero _, fun i => by simp⟩

theorem mem_sol_coneSys {i : Fin m} {s : Bool} {v : Fin m → F} :
    v ∈ sol (mapSys (coneSys A H i s)) ↔ v ∈ coneIn A H F ∧ 1 ≤ (sgn s : F) * v i := by
  have hlast : (fun j => (((if j = i then -sgn s else 0 : ℚ)) : F)) ⬝ᵥ v = -(sgn s : F) * v i := by
    simp [dotProduct, apply_ite (Rat.cast : ℚ → F)]
  simp only [sol, mapSys, coneSys, List.map_append, List.mem_append, List.mem_map,
    List.mem_finRange, true_and, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · intro h
    have hA1 : ∀ r, (fun j => (A r j : F)) ⬝ᵥ v ≤ 0 := fun r => by
      simpa [castRow] using h _ (Or.inl (Or.inl (Or.inl ⟨_, ⟨r, rfl⟩, rfl⟩)))
    have hA2 : ∀ r, -((fun j => (A r j : F)) ⬝ᵥ v) ≤ 0 := fun r => by
      have := h _ (Or.inl (Or.inl (Or.inr ⟨_, ⟨r, rfl⟩, rfl⟩)))
      simpa [castRow, dot_neg_fun] using this
    have hH : ∀ r, (fun j => (H r j : F)) ⬝ᵥ v ≤ 0 := fun r => by
      simpa [castRow] using h _ (Or.inl (Or.inr ⟨_, ⟨r, rfl⟩, rfl⟩))
    have hs := h _ (Or.inr rfl)
    simp only [castRow] at hs
    rw [hlast] at hs
    refine ⟨⟨funext fun r => ?_, fun r => ?_⟩, ?_⟩
    · rw [mulVec_map_apply, Pi.zero_apply]
      exact le_antisymm (hA1 r) (by linarith [hA2 r])
    · rw [mulVec_map_apply]; exact hH r
    · push_cast at hs; linarith
  · rintro ⟨⟨hA, hH⟩, hs⟩ r hr
    have hA' : ∀ r, (fun j => (A r j : F)) ⬝ᵥ v = 0 := fun r => by
      rw [← mulVec_map_apply, hA, Pi.zero_apply]
    rcases hr with ((⟨_, ⟨r', rfl⟩, rfl⟩ | ⟨_, ⟨r', rfl⟩, rfl⟩) | ⟨_, ⟨r', rfl⟩, rfl⟩) | rfl
    · simp [castRow, hA' r']
    · simp [castRow, dot_neg_fun, hA' r']
    · simpa [castRow, mulVec_map_apply] using hH r'
    · simp only [castRow]; rw [hlast]; push_cast; linarith

/-- The cone has a nonzero point exactly when one of the `2 m` systems is feasible. -/
theorem exists_ne_zero_coneIn_iff :
    (∃ v ∈ coneIn A H F, v ≠ 0) ↔ ∃ i s, (sol (mapSys (F := F) (coneSys A H i s))).Nonempty := by
  constructor
  · rintro ⟨v, hv, hv0⟩
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (funext h)
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · refine ⟨i, false, (-v i)⁻¹ • v, mem_sol_coneSys.2
        ⟨smul_mem_coneIn hv (inv_nonneg.2 (neg_nonneg.2 hneg.le)), ?_⟩⟩
      simp [sgn, inv_neg, hi]
    · refine ⟨i, true, (v i)⁻¹ • v, mem_sol_coneSys.2
        ⟨smul_mem_coneIn hv (inv_nonneg.2 hpos.le), ?_⟩⟩
      simp [sgn, hi]
  · rintro ⟨i, s, v, hv⟩
    obtain ⟨hv, hs⟩ := mem_sol_coneSys.1 hv
    refine ⟨v, hv, fun h => ?_⟩
    rw [h, Pi.zero_apply, mul_zero] at hs
    exact absurd hs (not_le.2 one_pos)

omit [IsStrictOrderedRing F] in
theorem coneIn_eq_zero_iff : coneIn A H F = {0} ↔ ¬ ∃ v ∈ coneIn A H F, v ≠ 0 := by
  rw [Set.eq_singleton_iff_unique_mem]
  simp [zero_mem_coneIn]

theorem coneTrivial_eq_true_iff :
    coneTrivial A H = true ↔ ∀ i s, check m (coneSys A H i s) = false := by
  simp only [coneTrivial, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    Bool.not_eq_true']
  exact ⟨fun h i s => by cases s <;> simp [h i], fun h i => ⟨h i true, h i false⟩⟩

/-- `coneTrivial` decides whether the cone over any ordered field is `{0}`. -/
theorem coneTrivial_iff_coneIn : coneTrivial A H = true ↔ coneIn A H F = {0} := by
  rw [coneTrivial_eq_true_iff, coneIn_eq_zero_iff, exists_ne_zero_coneIn_iff]
  simp only [← check_iff, check_mapSys, not_exists, Bool.not_eq_true]

end Field

/-- `coneTrivial` decides whether the real recession cone is `{0}`. -/
theorem coneTrivial_iff_cone : coneTrivial A H = true ↔ cone A H = {0} := coneTrivial_iff_coneIn

instance : Decidable (cone A H = {0}) := decidable_of_iff _ coneTrivial_iff_cone

theorem ratDirection_mem (h : coneTrivial A H = false) :
    ratDirection A H ∈ coneIn A H ℚ ∧ ratDirection A H ≠ 0 := by
  have hex : ∃ c ∈ coneCands m, check m (coneSys A H c.1 c.2) = true := by
    by_contra hno
    push Not at hno
    have : coneTrivial A H = true := coneTrivial_eq_true_iff.2 fun i s => by
      have := hno (i, s) (by cases s <;> simp [coneCands])
      simpa using this
    simp [this] at h
  obtain ⟨c, hc⟩ : ∃ c, (coneCands m).find? (fun c => check m (coneSys A H c.1 c.2)) = some c := by
    rcases hfind : (coneCands m).find? (fun c => check m (coneSys A H c.1 c.2)) with _ | c
    · obtain ⟨c, hc, hcheck⟩ := hex
      exact absurd hcheck (by simpa using List.find?_eq_none.1 hfind c hc)
    · exact ⟨c, hfind⟩
  have hcheck : check m (coneSys A H c.1 c.2) = true := by simpa using List.find?_some hc
  have hsol := solve_mem ((check_iff _).1 hcheck)
  have hsol' : solve m (coneSys A H c.1 c.2) ∈ sol (mapSys (coneSys A H c.1 c.2)) := by
    rw [mapSys_rat]; exact hsol
  obtain ⟨hmem, hs⟩ := mem_sol_coneSys.1 hsol'
  have hdir : ratDirection A H = solve m (coneSys A H c.1 c.2) := by
    simp only [ratDirection, hc]
  rw [hdir]
  refine ⟨hmem, fun h0 => ?_⟩
  rw [h0, Pi.zero_apply, mul_zero] at hs
  exact absurd hs (by norm_num)

theorem ratDirection_eq_zero (h : coneTrivial A H = true) : ratDirection A H = 0 := by
  have hnone : (coneCands m).find? (fun c => check m (coneSys A H c.1 c.2)) = none :=
    List.find?_eq_none.2 fun c _ => by simp [coneTrivial_eq_true_iff.1 h c.1 c.2]
  simp only [ratDirection, hnone]

theorem den_dvd_prod (q : Fin m → ℚ) (j : Fin m) : (q j).den ∣ ∏ i, (q i).den :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ j)

theorem prod_den_pos (q : Fin m → ℚ) : 0 < ∏ i, (q i).den :=
  Finset.prod_pos fun i _ => (q i).den_pos

theorem cast_clearDen (q : Fin m → ℚ) (j : Fin m) :
    ((clearDen q j : ℤ) : ℚ) = ((∏ i, (q i).den : ℕ) : ℚ) * q j := by
  have hd := den_dvd_prod q j
  have hden : ((q j).den : ℚ) ≠ 0 := by exact_mod_cast (q j).den_nz
  simp only [clearDen, Int.cast_mul, Int.cast_natCast, Nat.cast_div hd hden]
  rw [← Rat.mul_den_eq_num]
  field_simp

theorem cast_clearDen_eq (q : Fin m → ℚ) :
    (fun j => ((clearDen q j : ℤ) : ℚ)) = ((∏ i, (q i).den : ℕ) : ℚ) • q :=
  funext fun j => by rw [cast_clearDen, Pi.smul_apply, smul_eq_mul]

theorem intCast_mulVec {F : Type*} [Ring F] {k' : ℕ} (M : Matrix (Fin k') (Fin m) ℤ)
    (v : Fin m → ℤ) (r : Fin k') :
    (((M *ᵥ v) r : ℤ) : F) = (M.map (Int.cast : ℤ → F) *ᵥ fun j => (v j : F)) r :=
  RingHom.map_mulVec (Int.castRingHom F) M v r

/-- Integer points of the cone are points of the cone over every ordered field. -/
theorem intCast_mem_coneIn {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {v : Fin m → ℤ} (hv : v ∈ intCone A H) : (fun j => (v j : F)) ∈ coneIn A H F := by
  refine ⟨funext fun r => ?_, fun r => ?_⟩
  · rw [← intCast_mulVec, hv.1]; simp
  · rw [← intCast_mulVec]; exact_mod_cast hv.2 r

theorem clearDen_mem_intCone {q : Fin m → ℚ} (hq : q ∈ coneIn A H ℚ) : clearDen q ∈ intCone A H := by
  have hD : (0 : ℚ) ≤ ((∏ i, (q i).den : ℕ) : ℚ) := Nat.cast_nonneg _
  have hmem := smul_mem_coneIn hq hD
  rw [← cast_clearDen_eq] at hmem
  refine ⟨funext fun r => ?_, fun r => ?_⟩
  · have := congrFun hmem.1 r
    rw [← intCast_mulVec, Pi.zero_apply] at this
    rw [Pi.zero_apply]
    exact_mod_cast this
  · have := hmem.2 r
    rw [← intCast_mulVec] at this
    exact_mod_cast this

theorem clearDen_ne_zero {q : Fin m → ℚ} (hq : q ≠ 0) : clearDen q ≠ 0 := by
  intro h
  apply hq
  funext j
  have := cast_clearDen q j
  rw [h, Pi.zero_apply, Int.cast_zero, eq_comm, mul_eq_zero] at this
  rcases this with h0 | h0
  · exact absurd h0 (by exact_mod_cast (prod_den_pos q).ne')
  · exact h0

theorem direction_mem_intCone : direction A H ∈ intCone A H := by
  cases h : coneTrivial A H
  · exact clearDen_mem_intCone (ratDirection_mem h).1
  · rw [direction, ratDirection_eq_zero h]
    exact clearDen_mem_intCone zero_mem_coneIn

theorem direction_eq_zero (h : coneTrivial A H = true) : direction A H = 0 := by
  rw [direction, ratDirection_eq_zero h]
  funext j; simp [clearDen]

theorem direction_ne_zero (h : coneTrivial A H = false) : direction A H ≠ 0 :=
  clearDen_ne_zero (ratDirection_mem h).2

/-- The computed integer direction is nonzero exactly when the cone is nontrivial. -/
theorem direction_ne_zero_iff : direction A H ≠ 0 ↔ coneTrivial A H = false := by
  cases h : coneTrivial A H
  · simpa using direction_ne_zero h
  · simpa using direction_eq_zero h

/-- `coneTrivial` also decides whether the integer cone is `{0}`. -/
theorem coneTrivial_iff_intCone : coneTrivial A H = true ↔ intCone A H = {0} := by
  rw [Set.eq_singleton_iff_unique_mem]
  constructor
  · intro h
    refine ⟨⟨by simp, fun i => by simp⟩, fun v hv => ?_⟩
    have hc := (coneTrivial_iff_coneIn (F := ℚ)).1 h
    have := intCast_mem_coneIn (F := ℚ) hv
    rw [hc] at this
    funext j
    have := congrFun (Set.mem_singleton_iff.1 this) j
    rw [Pi.zero_apply] at this ⊢
    exact_mod_cast this
  · intro ⟨_, h0⟩
    by_contra h
    exact direction_ne_zero (Bool.eq_false_iff.2 h) (h0 _ direction_mem_intCone)

end ConeTest

/-! ## Boundedness of the real feasible sets -/

section Bounded

variable {k l m : ℕ} {A : Matrix (Fin k) (Fin m) ℤ} {H : Matrix (Fin l) (Fin m) ℤ}
  {b : Fin k → ℤ} {h : Fin l → ℤ}

variable (A H) in
/-- The real feasible set `{x ∈ ℝ^m : A x = b, H x ≤ h}`. -/
def poly (b : Fin k → ℤ) (h : Fin l → ℤ) : Set (Fin m → ℝ) :=
  {x | A.map (Int.cast : ℤ → ℝ) *ᵥ x = (fun i => (b i : ℝ)) ∧
    ∀ i, (H.map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤ h i}

variable (A H) in
/-- How far `x` is from the cone: `‖A x‖ + ∑ᵢ max ((H x)ᵢ, 0)`. -/
noncomputable def gauge (x : Fin m → ℝ) : ℝ :=
  ‖A.map (Int.cast : ℤ → ℝ) *ᵥ x‖ + ∑ i, max ((H.map (Int.cast : ℤ → ℝ) *ᵥ x) i) 0

variable (b h) in
/-- The size `‖b‖ + ∑ᵢ max (hᵢ, 0)` of a right-hand side. -/
noncomputable def rhsSize : ℝ := ‖fun i => (b i : ℝ)‖ + ∑ i, max (h i : ℝ) 0

theorem sum_max_nonneg {l' : ℕ} (y : Fin l' → ℝ) : 0 ≤ ∑ i, max (y i) 0 :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem gauge_nonneg (x : Fin m → ℝ) : 0 ≤ gauge A H x :=
  add_nonneg (norm_nonneg _) (sum_max_nonneg _)

theorem gauge_smul {t : ℝ} (ht : 0 ≤ t) (x : Fin m → ℝ) : gauge A H (t • x) = t * gauge A H x := by
  simp only [gauge, mulVec_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, Pi.smul_apply,
    smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_max_of_nonneg _ _ ht, mul_zero]

theorem continuous_gauge : Continuous (gauge A H) := by
  have hc : ∀ {k' : ℕ} (M : Matrix (Fin k') (Fin m) ℝ), Continuous fun x : Fin m → ℝ => M *ᵥ x :=
    fun _ => continuous_const.matrix_mulVec continuous_id
  exact (hc _).norm.add (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (hc _)).max continuous_const)

theorem mem_cone_of_gauge_nonpos {x : Fin m → ℝ} (hx : gauge A H x ≤ 0) : x ∈ cone A H := by
  have hs := sum_max_nonneg ((H.map (Int.cast : ℤ → ℝ) *ᵥ x))
  have hn := norm_nonneg (A.map (Int.cast : ℤ → ℝ) *ᵥ x)
  unfold gauge at hx
  refine ⟨norm_le_zero_iff.1 (by linarith), fun i => ?_⟩
  have h1 : max ((H.map (Int.cast : ℤ → ℝ) *ᵥ x) i) 0 ≤
      ∑ j, max ((H.map (Int.cast : ℤ → ℝ) *ᵥ x) j) 0 :=
    Finset.single_le_sum (f := fun j => max ((H.map (Int.cast : ℤ → ℝ) *ᵥ x) j) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ i)
  linarith [le_max_left ((H.map (Int.cast : ℤ → ℝ) *ᵥ x) i) 0]

/-- With a trivial cone, `c ‖x‖ ≤ gauge x` for a constant `c > 0` depending on `A` and `H` only
(compactness of the unit sphere and homogeneity). -/
theorem exists_gauge_bound (hc : cone A H = {0}) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ gauge A H x := by
  rcases (Metric.sphere (0 : Fin m → ℝ) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x => ?_⟩
    have : x = 0 := by
      by_contra hx
      have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin m → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
      rw [he] at hmem
      exact hmem
    subst this
    simpa using gauge_nonneg (A := A) (H := H) 0
  · obtain ⟨u, hu, hmin⟩ :=
      (isCompact_sphere (0 : Fin m → ℝ) 1).exists_isMinOn hne continuous_gauge.continuousOn
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    have hpos : 0 < gauge A H u := by
      by_contra hle
      have := mem_cone_of_gauge_nonpos (not_lt.1 hle)
      rw [hc, Set.mem_singleton_iff] at this
      rw [this, norm_zero] at hu1
      exact zero_ne_one hu1
    refine ⟨gauge A H u, hpos, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simpa using gauge_nonneg (A := A) (H := H) 0
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin m → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
    have := isMinOn_iff.1 hmin _ hmem
    rw [gauge_smul (inv_nonneg.2 hxpos.le)] at this
    calc gauge A H u * ‖x‖ ≤ ‖x‖⁻¹ * gauge A H x * ‖x‖ := by gcongr
      _ = gauge A H x := by field_simp

theorem gauge_le_of_mem_poly {x : Fin m → ℝ} (hx : x ∈ poly A H b h) :
    gauge A H x ≤ rhsSize b h := by
  unfold gauge rhsSize
  rw [hx.1]
  gcongr with i
  exact hx.2 i

/-- With a trivial cone, `‖x‖ ≤ C (‖b‖ + ∑ max (hᵢ, 0))` on every feasible set, for one constant
`C` depending on `A` and `H` only. -/
theorem exists_norm_le_of_mem_poly (hc : cone A H = {0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Fin k → ℤ) (h : Fin l → ℤ), ∀ x ∈ poly A H b h,
      ‖x‖ ≤ C * rhsSize b h := by
  obtain ⟨c, hc0, hc⟩ := exists_gauge_bound hc
  refine ⟨c⁻¹, inv_pos.2 hc0, fun b h x hx => ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀ hc0, mul_comm]
  exact (hc x).trans (gauge_le_of_mem_poly hx)

/-- A trivial cone makes every feasible set bounded (the empty one included). -/
theorem isBounded_poly (hc : cone A H = {0}) : Bornology.IsBounded (poly A H b h) := by
  obtain ⟨C, -, hC⟩ := exists_norm_le_of_mem_poly hc
  exact isBounded_iff_forall_norm_le.2 ⟨C * rhsSize b h, hC b h⟩

theorem add_smul_mem_poly {x v : Fin m → ℝ} (hx : x ∈ poly A H b h) (hv : v ∈ cone A H) {t : ℝ}
    (ht : 0 ≤ t) : x + t • v ∈ poly A H b h := by
  have hv' := smul_mem_coneIn hv ht
  refine ⟨by rw [mulVec_add, hv'.1, add_zero, hx.1], fun i => ?_⟩
  rw [mulVec_add, Pi.add_apply]
  linarith [hx.2 i, hv'.2 i]

/-- A nonempty feasible set with a nontrivial cone contains a ray and is unbounded. -/
theorem not_isBounded_poly (hc : cone A H ≠ {0}) (hne : (poly A H b h).Nonempty) :
    ¬ Bornology.IsBounded (poly A H b h) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ cone A H, v ≠ 0 := by
    by_contra hno
    exact hc (coneIn_eq_zero_iff.2 hno)
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hxC := hC x hx
  have ht : 0 ≤ (C + ‖x‖ + 1) / ‖v‖ := div_nonneg (by linarith [norm_nonneg x]) hvpos.le
  have h1 := hC _ (add_smul_mem_poly hx hv ht)
  have h2 : ‖((C + ‖x‖ + 1) / ‖v‖) • v‖ = C + ‖x‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, div_mul_cancel₀ _ hvpos.ne']
  have h3 : ‖((C + ‖x‖ + 1) / ‖v‖) • v‖ ≤ ‖x + ((C + ‖x‖ + 1) / ‖v‖) • v‖ + ‖x‖ := by
    have := norm_sub_le (x + ((C + ‖x‖ + 1) / ‖v‖) • v) x
    rwa [add_sub_cancel_left] at this
  linarith

/-- For a nonempty feasible set: bounded exactly when the cone is trivial. -/
theorem isBounded_poly_iff (hne : (poly A H b h).Nonempty) :
    Bornology.IsBounded (poly A H b h) ↔ coneTrivial A H = true := by
  rw [coneTrivial_iff_cone]
  exact ⟨fun hb => by_contra fun hc => not_isBounded_poly hc hne hb, isBounded_poly⟩

end Bounded

/-! ## Integer points -/

section Integer

variable {k l m : ℕ} {A : Matrix (Fin k) (Fin m) ℤ} {H : Matrix (Fin l) (Fin m) ℤ}
  {b : Fin k → ℤ} {h : Fin l → ℤ}

theorem intCast_mem_poly {x : Fin m → ℤ} (hx : x ∈ ineqSet A H b h) :
    (fun j => (x j : ℝ)) ∈ poly A H b h :=
  ⟨funext fun r => by rw [← intCast_mulVec, hx.1],
    fun r => by rw [← intCast_mulVec]; exact_mod_cast hx.2 r⟩

/-- Adding a nonnegative multiple of an integer direction keeps a point feasible. -/
theorem add_smul_mem_ineqSet {x v : Fin m → ℤ} (hx : x ∈ ineqSet A H b h) (hv : v ∈ intCone A H)
    (t : ℕ) : x + t • v ∈ ineqSet A H b h := by
  refine ⟨by rw [mulVec_add, mulVec_smul, hv.1, smul_zero, add_zero, hx.1], fun i => ?_⟩
  rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  have := hx.2 i
  have := hv.2 i
  nlinarith [(Nat.cast_nonneg t : (0 : ℤ) ≤ t)]

theorem add_smul_injective {x v : Fin m → ℤ} (hv0 : v ≠ 0) :
    Function.Injective fun t : ℕ => x + t • v := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hv0 (funext hno)
  intro s t hst
  have := congrFun hst j
  simp only at this
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul,
    add_right_inj] at this
  exact_mod_cast mul_right_cancel₀ hj this

/-- One feasible integer point and a nonzero integer direction give infinitely many points. -/
theorem ineqSet_infinite_of_mem {x v : Fin m → ℤ} (hx : x ∈ ineqSet A H b h)
    (hv : v ∈ intCone A H) (hv0 : v ≠ 0) : (ineqSet A H b h).Infinite :=
  Set.infinite_of_injective_forall_mem (add_smul_injective hv0) (add_smul_mem_ineqSet hx hv)

/-- With a trivial cone the integer points form a finite set. -/
theorem ineqSet_finite (hc : coneTrivial A H = true) : (ineqSet A H b h).Finite := by
  obtain ⟨C, -, hC⟩ := exists_norm_le_of_mem_poly (coneTrivial_iff_cone.1 hc)
  refine (Set.Finite.pi (t := fun _ : Fin m => Set.Icc (-⌈C * rhsSize b h⌉) ⌈C * rhsSize b h⌉)
    fun _ => Set.finite_Icc _ _).subset fun x hx => ?_
  rw [Set.mem_univ_pi]
  intro j
  have h1 := (norm_le_pi_norm (fun j => (x j : ℝ)) j).trans (hC b h _ (intCast_mem_poly hx))
  rw [Real.norm_eq_abs] at h1
  have h2 := h1.trans (Int.le_ceil _)
  rw [abs_le] at h2
  constructor
  · exact_mod_cast h2.1
  · exact_mod_cast h2.2

/-- A nonempty set of integer points is infinite exactly when the cone is nontrivial. -/
theorem ineqSet_infinite_iff (hne : (ineqSet A H b h).Nonempty) :
    (ineqSet A H b h).Infinite ↔ coneTrivial A H = false := by
  constructor
  · intro hinf
    by_contra hc
    exact hinf (ineqSet_finite (Bool.eq_true_of_not_eq_false hc))
  · intro hc
    obtain ⟨x, hx⟩ := hne
    exact ineqSet_infinite_of_mem hx direction_mem_intCone (direction_ne_zero hc)

end Integer

/-! ## Standard form: nonnegative variables -/

section Fiber

variable {k m : ℕ} {A : Matrix (Fin k) (Fin m) ℤ} {b : Fin k → ℤ}

variable (A) in
/-- The cone `{v ≥ 0 : A v = 0}` of the standard form is trivial. -/
def fiberTrivial : Bool := coneTrivial A (-1 : Matrix (Fin m) (Fin m) ℤ)

variable (A) in
/-- A nonnegative integer direction of the standard form: nonzero exactly when `fiberTrivial A`
is false. -/
def fiberDirection : Fin m → ℕ := fun j => (direction A (-1 : Matrix (Fin m) (Fin m) ℤ) j).toNat

theorem negOne_map_mulVec {F : Type*} [Ring F] (x : Fin m → F) :
    (-1 : Matrix (Fin m) (Fin m) ℤ).map (Int.cast : ℤ → F) *ᵥ x = -x := by
  rw [Matrix.map_neg _ Int.cast_neg, Matrix.map_one _ Int.cast_zero Int.cast_one, neg_mulVec,
    one_mulVec]

theorem mem_intCone_negOne {v : Fin m → ℤ} :
    v ∈ intCone A (-1 : Matrix (Fin m) (Fin m) ℤ) ↔ A *ᵥ v = 0 ∧ ∀ j, 0 ≤ v j := by
  simp [intCone, neg_mulVec]

theorem cast_fiberDirection :
    (fun j => (fiberDirection A j : ℤ)) = direction A (-1 : Matrix (Fin m) (Fin m) ℤ) :=
  funext fun j => Int.toNat_of_nonneg ((mem_intCone_negOne.1 direction_mem_intCone).2 j)

theorem mulVec_fiberDirection : A *ᵥ (fun j => (fiberDirection A j : ℤ)) = 0 := by
  rw [cast_fiberDirection]
  exact (mem_intCone_negOne.1 direction_mem_intCone).1

theorem fiberDirection_ne_zero_iff : fiberDirection A ≠ 0 ↔ fiberTrivial A = false := by
  rw [fiberTrivial, ← direction_ne_zero_iff, ← cast_fiberDirection, not_iff_not]
  constructor
  · intro h; funext j; simp [h]
  · intro h; funext j; have := congrFun h j; simpa using this

theorem relax_eq_poly : relax A b = poly A (-1 : Matrix (Fin m) (Fin m) ℤ) b 0 := by
  ext x
  simp [relax, poly, negOne_map_mulVec]

/-- A trivial standard-form cone makes every relaxation bounded. -/
theorem isBounded_relax (hc : fiberTrivial A = true) : Bornology.IsBounded (relax A b) := by
  rw [relax_eq_poly]
  exact isBounded_poly (coneTrivial_iff_cone.1 hc)

/-- A nonempty relaxation is bounded exactly when the standard-form cone is trivial. -/
theorem relax_isBounded_iff (hne : (relax A b).Nonempty) :
    Bornology.IsBounded (relax A b) ↔ fiberTrivial A = true := by
  rw [relax_eq_poly] at hne ⊢
  exact isBounded_poly_iff hne

theorem add_smul_mem_fiber {x : Fin m → ℕ} (hx : x ∈ fiber A b) (t : ℕ) :
    x + t • fiberDirection A ∈ fiber A b := by
  rw [mem_fiber] at hx ⊢
  have : (fun j => ((x + t • fiberDirection A) j : ℤ)) =
      (fun j => (x j : ℤ)) + t • (fun j => (fiberDirection A j : ℤ)) := by
    funext j; simp
  rw [this, mulVec_add, mulVec_smul, mulVec_fiberDirection, smul_zero, add_zero, hx]

theorem natCast_injective : Function.Injective fun (x : Fin m → ℕ) j => (x j : ℤ) :=
  fun _ _ hxy => funext fun j => by have := congrFun hxy j; simp only at this; exact_mod_cast this

/-- With a trivial standard-form cone every fiber is finite. -/
theorem fiber_finite (hc : fiberTrivial A = true) : (fiber A b).Finite := by
  have hfin : ((fun (x : Fin m → ℕ) j => (x j : ℤ)) '' fiber A b).Finite := by
    rw [image_fiber_eq_ineqSet]
    exact ineqSet_finite hc
  exact hfin.of_finite_image natCast_injective.injOn

/-- A nonempty fiber is infinite exactly when the standard-form cone is nontrivial; then the
points `x + t • fiberDirection A`, `t ∈ ℕ`, are distinct points of the fiber. -/
theorem fiber_infinite_iff (hne : (fiber A b).Nonempty) :
    (fiber A b).Infinite ↔ fiberTrivial A = false := by
  constructor
  · intro hinf
    by_contra hc
    exact hinf (fiber_finite (Bool.eq_true_of_not_eq_false hc))
  · intro hc
    obtain ⟨x, hx⟩ := hne
    refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => x + t • fiberDirection A)
      (fun s t hst => ?_) (add_smul_mem_fiber hx)
    have := congrArg (fun y : Fin m → ℕ => fun j => (y j : ℤ)) hst
    simp only at this
    have h' : (fun j => (x j : ℤ)) + s • (fun j => (fiberDirection A j : ℤ)) =
        (fun j => (x j : ℤ)) + t • (fun j => (fiberDirection A j : ℤ)) := by
      convert this using 1 <;> funext j <;> simp
    have hne0 : (fun j => (fiberDirection A j : ℤ)) ≠ 0 := by
      rw [cast_fiberDirection, direction_ne_zero_iff]; exact hc
    exact add_smul_injective hne0 h'

end Fiber

/-! ## Boundary examples

The decisions below are evaluated by the kernel (`decide +kernel`), not by compiled code. -/

section Examples

/-- `x₁ + x₂ = b, x ≥ 0`: trivial cone, so every relaxation is bounded (the empty relaxation of
`b = -1` too) and every fiber finite. -/
example : fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
example : Bornology.IsBounded (relax !![(1 : ℤ), 1] ![-1]) := isBounded_relax (by decide +kernel)
example (b : Fin 1 → ℤ) : (fiber !![(1 : ℤ), 1] b).Finite := fiber_finite (by decide +kernel)

/-- `x₁ - x₂ = b, x ≥ 0`: nontrivial cone with direction `(1, 1)`; the fiber of `0` is infinite
and its relaxation unbounded. -/
example : fiberTrivial !![(1 : ℤ), -1] = false := by decide +kernel
example : fiberDirection !![(1 : ℤ), -1] = ![1, 1] := by decide +kernel
example : (fiber !![(1 : ℤ), -1] ![0]).Infinite :=
  (fiber_infinite_iff ⟨0, by simp [mem_fiber]⟩).2 (by decide +kernel)
example : ¬ Bornology.IsBounded (relax !![(1 : ℤ), -1] ![0]) := fun hb => by
  have := (relax_isBounded_iff ⟨0, by simp [mem_relax]; rfl⟩).1 hb
  revert this
  decide +kernel

/-- `2 x₁ - 3 x₂ = b, x ≥ 0`: back substitution gives the rational point `(1, 2/3)`, and clearing
denominators gives the integer direction `(3, 2)`. -/
example : ratDirection !![(2 : ℤ), -3] (-1 : Matrix (Fin 2) (Fin 2) ℤ) = ![1, 2 / 3] := by decide +kernel
example : fiberDirection !![(2 : ℤ), -3] = ![3, 2] := by decide +kernel

/-- No columns: the cone is `{0}` for every matrix. -/
example (A : Matrix (Fin 2) (Fin 0) ℤ) (H : Matrix (Fin 3) (Fin 0) ℤ) : coneTrivial A H = true :=
  rfl

/-- No rows and one column: the cone is the half-line, with direction `1`. -/
example : fiberTrivial (0 : Matrix (Fin 0) (Fin 1) ℤ) = false := by decide +kernel
example : fiberDirection (0 : Matrix (Fin 0) (Fin 1) ℤ) = ![1] := by decide +kernel

/-- Signed variables. `x₁ = b₁, x₂ = b₂` without inequalities: a single point, trivial cone. -/
example : coneTrivial (1 : Matrix (Fin 2) (Fin 2) ℤ) (0 : Matrix (Fin 0) (Fin 2) ℤ) = true := by
  decide +kernel

/-- Signed variables. `x₁ - x₂ = b` without inequalities: the line has direction `(1, 1)` and the
integer points of `b = 0` are infinite. -/
example : direction !![(1 : ℤ), -1] (0 : Matrix (Fin 0) (Fin 2) ℤ) = ![1, 1] := by decide +kernel
example : (ineqSet !![(1 : ℤ), -1] (0 : Matrix (Fin 0) (Fin 2) ℤ) ![0] ![]).Infinite :=
  (ineqSet_infinite_iff ⟨0, by simp [ineqSet]⟩).2 (by decide +kernel)

/-- Signed variables. Only inequalities `x₁ + x₂ ≤ h₁, x₁ ≥ -h₂, x₂ ≥ -h₃`: a triangle. -/
example :
    coneTrivial (0 : Matrix (Fin 0) (Fin 2) ℤ) !![(1 : ℤ), 1; -1, 0; 0, -1] = true := by
  decide +kernel

/-- Signed variables. `x₁ + x₂ + x₃ = b, x₁ ≥ -h₁, x₂ ≤ h₂`: the first feasible candidate is
`v₁ ≥ 1`, with direction `(1, -1, 0)`. -/
example : direction !![(1 : ℤ), 1, 1] !![(-1 : ℤ), 0, 0; 0, 1, 0] = ![1, -1, 0] := by
  decide +kernel

end Examples

end LinearFiber.Cone
