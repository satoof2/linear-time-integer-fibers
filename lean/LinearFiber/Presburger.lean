module

public import LinearFiber.Signed
public import LinearFiber.Elimination

/-!
# Sets defined by a fixed Presburger formula

A formula `φ` of `LinearFiber.Elimination.Formula` with free variables `x` (indices `0 … n-1`)
and parameters `t` (indices `n … n+p-1`) defines `solSet n φ t = {x ∈ ℤ^n : φ(x; t)}`.
Quantifiers are eliminated first (`Formula.qe`, fixed syntax), so auxiliary witnesses are never
sampled and each output is counted once (`solSet_eq_qfSet`).

* **Residue pieces** (the construction of the text). A piece `π = (r, τ)` fixes the residue of
  every `x i` modulo the common multiple `modulus q` of the moduli and the truth value of every
  inequality atom. Every point lies in exactly one piece (`eq_pieceOf`, `piece_disjoint`), the
  truth of `q` on a piece is `good q t π` (`holds_iff_good`, `qfSet_eq_iUnion`), and with
  `x = D z + r` the quotient and the residue are unique (`lift_unique`, `lift_inj`,
  `piece_eq_image`, `solSet_eq_biUnion`). The right-hand sides `zRhs` are affine in `t` with
  length `O(L(t))` (`inputLen_zRhs_le`).
* **Truth vectors with congruence quotients** (used by the sampler). A piece `θ = (τ, κ)` fixes
  the truth value of every inequality atom and of every congruence atom `m ∣ T`; whether `q`
  holds is then the fixed Boolean `accept q θ`, independent of `t` (`holds_iff_accept`,
  `qfSet_eq_iUnion_region`). The piece is the set of outputs of the fixed linear system
  `wSet n q t θ` in `w = (x, v, u, s)`: `v = t`, `m_i u_i + s_i = T_i(x, v)`, `s_i = 0` for a
  true congruence and `1 ≤ s_i ≤ m_i - 1` for a false one, `T ≤ 0` or `-T ≤ -1` for the
  inequality atoms (`mem_wSet_iff`). The quotients and remainders are unique, so `w` is
  determined by `x` (`eq_canon_of_mem`); the common projection `projX` is injective on the union
  of all pieces (`injOn_projX`, `wSet_disjoint`, `qfSet_eq_projX_image`). The equality matrix
  `wA` does not depend on the piece, the inequality matrix `wH` only on `τ`, and the input of a
  piece is `t` followed by fixed constants, of length at most `wConst q · L(t)`
  (`inputLen_wInput_le`).
* **The sampler** (`presExec n p φ`). Each accepted piece is handled by the branch procedures of
  the theorem on fixed linear constraints (`Signed.ingredients`). Some infinite piece gives
  `infinite`; otherwise the ready boxes of all accepted pieces, which live in one common space,
  are concatenated into a single list and drawn by one padded proposal (`Signed.mergedExec`)
  with the common output `presOut z = projX (conv z)`. No piece is chosen with equal
  probability. `presStatement : SamplerSpec (solSet n φ) inputLen (presExec n p φ)`: correct
  classification in deterministic `O_φ(L)` time (`presTime_le`; the time is that of the fixed
  branch programs, `presTime_eq`), exactly uniform output, almost sure termination and expected
  sampling time `O_φ(L)`; `totalTime_presExec_linear` includes classification.
* **Input convention.** As for the theorem on fixed linear constraints, the inputs of the fixed
  branch programs are given in their layouts. Here they are the layouts of `(wb q t, wh q θ)`,
  that is `t` followed by fixed constants, for the fixed finite set of accepted pieces, so
  forming them involves no arithmetic on `t`, and the selection of the pieces is fixed data.
-/

@[expose] public section

open Matrix

namespace LinearFiber.Presburger

open LinearFiber.Elimination

variable {n p : ℕ}

/-! ## Free variables and parameters -/

/-- The environment of `φ(x; t)`: `x` at indices `0 … n-1`, `t` at `n … n+p-1`, zero beyond. -/
def envOf (x : Fin n → ℤ) (t : Fin p → ℤ) : Env := fun i =>
  if h : i < n then x ⟨i, h⟩ else if h' : i - n < p then t ⟨i - n, h'⟩ else 0

/-- The set `F_t = {x : φ(x; t)}`. -/
def solSet (n : ℕ) (φ : Formula) (t : Fin p → ℤ) : Set (Fin n → ℤ) :=
  {x | φ.Holds (envOf x t)}

/-- The set defined by a quantifier-free formula. -/
def qfSet (n : ℕ) (q : QF) (t : Fin p → ℤ) : Set (Fin n → ℤ) :=
  {x | q.Holds (envOf x t)}

/-- Quantifiers are eliminated before any piece is formed: witnesses carry no multiplicity. -/
theorem solSet_eq_qfSet (φ : Formula) (t : Fin p → ℤ) : solSet n φ t = qfSet n φ.qe t := by
  ext x
  exact (Formula.qe_spec φ _).symm

/-! ## Linear forms -/

/-- Coefficient of the variable with index `i`. -/
def termCoef (i : ℕ) : Term → ℤ
  | .const _ => 0
  | .var j => if j = i then 1 else 0
  | .add s u => termCoef i s + termCoef i u
  | .mul a s => a * termCoef i s

/-- Constant part. -/
def termCst : Term → ℤ
  | .const c => c
  | .var _ => 0
  | .add s u => termCst s + termCst u
  | .mul a s => a * termCst s

/-- Coefficients of the outputs. -/
def cx (n : ℕ) (T : Term) : Fin n → ℤ := fun i => termCoef i T

/-- Coefficients of the parameters. -/
def ct (n p : ℕ) (T : Term) : Fin p → ℤ := fun j => termCoef (n + j) T

theorem sum_indicator (j : ℕ) (f : Fin n → ℤ) :
    ∑ i : Fin n, (if j = (i : ℕ) then (1 : ℤ) else 0) * f i =
      if h : j < n then f ⟨j, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro b _ hb
      split_ifs with e
      · exact absurd (Fin.ext e.symm) hb
      · exact zero_mul _
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with e
    · omega
    · exact zero_mul _

theorem sum_indicator_add (j : ℕ) (f : Fin p → ℤ) :
    ∑ i : Fin p, (if j = n + (i : ℕ) then (1 : ℤ) else 0) * f i =
      if h : n ≤ j ∧ j - n < p then f ⟨j - n, h.2⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j - n, h.2⟩]
    · simp only [ite_mul, one_mul, zero_mul, ite_eq_left_iff]
      omega
    · intro b _ hb
      split_ifs with e
      · exact absurd (Fin.ext (by simp only; omega)) hb
      · exact zero_mul _
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with e
    · omega
    · exact zero_mul _

/-- A term is affine in the outputs and parameters. -/
theorem eval_envOf (T : Term) (x : Fin n → ℤ) (t : Fin p → ℤ) :
    T.eval (envOf x t) = termCst T + cx n T ⬝ᵥ x + ct n p T ⬝ᵥ t := by
  induction T with
  | const c => simp [Term.eval, termCst, cx, ct, termCoef, dotProduct]
  | var j =>
    simp only [Term.eval, termCst, cx, ct, termCoef, dotProduct, sum_indicator,
      sum_indicator_add, zero_add]
    unfold envOf
    by_cases h1 : j < n
    · have h3 : ¬ (n ≤ j ∧ j - n < p) := by omega
      simp only [h1, h3, dite_true, dite_false, add_zero]
    · by_cases h2 : j - n < p
      · have h4 : n ≤ j := by omega
        simp only [h1, h2, h4, and_self, dite_true, dite_false, zero_add]
      · simp only [h1, h2, and_false, dite_false, add_zero]
  | add s u hs hu =>
    simp only [Term.eval, termCst, cx, ct, termCoef, dotProduct] at hs hu ⊢
    rw [hs, hu]
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  | mul a s hs =>
    simp only [Term.eval, termCst, cx, ct, termCoef, dotProduct] at hs ⊢
    rw [hs]
    simp only [mul_add, Finset.mul_sum, mul_assoc]

theorem eval_envOf_sub (T : Term) (x y : Fin n → ℤ) (t : Fin p → ℤ) :
    T.eval (envOf x t) - T.eval (envOf y t) = cx n T ⬝ᵥ (x - y) := by
  rw [eval_envOf, eval_envOf, dotProduct_sub]
  ring

/-! ## Atoms of a quantifier-free formula -/

/-- Number of inequality atoms. -/
def nle : QF → ℕ
  | .le _ => 1
  | .dvd .. => 0
  | .neg q => nle q
  | .conj q r => nle q + nle r

/-- The inequality atoms `T ≤ 0`, in order. -/
def lits : (q : QF) → Fin (nle q) → Term
  | .le T => fun _ => T
  | .dvd .. => Fin.elim0
  | .neg q => lits q
  | .conj q r => Fin.append (lits q) (lits r)

/-- The least common multiple of the moduli, `1` without congruences. -/
def modulus : QF → ℕ
  | .le _ => 1
  | .dvd m _ _ => m.natAbs
  | .neg q => modulus q
  | .conj q r => Nat.lcm (modulus q) (modulus r)

theorem modulus_pos : ∀ q : QF, 0 < modulus q
  | .le _ => Nat.one_pos
  | .dvd _ h _ => Int.natAbs_pos.mpr h.ne'
  | .neg q => modulus_pos q
  | .conj q r => Nat.lcm_pos (modulus_pos q) (modulus_pos r)

/-- Truth value of `q` when the inequality atoms take the values `τ` and the congruences are
evaluated in `e`. -/
def evalTV : (q : QF) → (Fin (nle q) → Bool) → Env → Bool
  | .le _, τ, _ => τ ⟨0, Nat.one_pos⟩
  | .dvd m _ T, _, e => decide (m ∣ T.eval e)
  | .neg q, τ, e => !evalTV q τ e
  | .conj q r, τ, e =>
    evalTV q (fun i => τ (Fin.castAdd (nle r) i)) e &&
      evalTV r (fun i => τ (Fin.natAdd (nle q) i)) e

/-- If every inequality atom has the truth value `τ` at `e'`, and `e'` agrees with `e` modulo
`modulus q` on every term, then `q` holds at `e'` exactly when `evalTV q τ e`. -/
theorem evalTV_iff (q : QF) (τ : Fin (nle q) → Bool) (e e' : Env)
    (he : ∀ T : Term, (modulus q : ℤ) ∣ T.eval e' - T.eval e)
    (hτ : ∀ j, τ j = true ↔ (lits q j).eval e' ≤ 0) :
    evalTV q τ e = true ↔ q.Holds e' := by
  induction q with
  | le T => exact hτ ⟨0, Nat.one_pos⟩
  | dvd m hm T =>
    have h1 : m ∣ T.eval e' - T.eval e := (Int.dvd_natAbs.mpr dvd_rfl).trans (he T)
    simp only [evalTV, QF.Holds, decide_eq_true_eq]
    constructor
    · intro h
      simpa using dvd_add h1 h
    · intro h
      simpa using dvd_sub h h1
  | neg q ih =>
    simp only [evalTV, QF.Holds, Bool.not_eq_true', ← ih τ he hτ, Bool.not_eq_true]
  | conj q r ihq ihr =>
    have hq : (modulus q : ℤ) ∣ (modulus (q.conj r) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left _ _)
    have hr : (modulus r : ℤ) ∣ (modulus (q.conj r) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right _ _)
    simp only [evalTV, QF.Holds, Bool.and_eq_true]
    rw [ihq _ (fun T => hq.trans (he T)) (fun i => by simpa [lits] using hτ (Fin.castAdd _ i)),
      ihr _ (fun T => hr.trans (he T)) (fun i => by simpa [lits] using hτ (Fin.natAdd _ i))]

/-! ## Truth-value pieces -/

/-- A piece: residues of the outputs modulo `modulus q` and truth values of the inequality
atoms. -/
abbrev Piece (n : ℕ) (q : QF) := (Fin n → Fin (modulus q)) × (Fin (nle q) → Bool)

/-- The residues as integers. -/
def resid {D : ℕ} (r : Fin n → Fin D) : Fin n → ℤ := fun i => ((r i : ℕ) : ℤ)

theorem resid_nonneg {D : ℕ} (r : Fin n → Fin D) (i : Fin n) : 0 ≤ resid r i :=
  Int.natCast_nonneg _

theorem resid_lt {D : ℕ} (r : Fin n → Fin D) (i : Fin n) : resid r i < D := by
  unfold resid
  exact_mod_cast (r i).isLt

/-- The points of the piece `π`. -/
def piece (q : QF) (t : Fin p → ℤ) (π : Piece n q) : Set (Fin n → ℤ) :=
  {x | (∀ i, x i % (modulus q : ℤ) = resid π.1 i) ∧
    ∀ j, (π.2 j = true ↔ (lits q j).eval (envOf x t) ≤ 0)}

/-- Whether `q` holds on the piece `π`: computed from the residues, the truth vector and `t`. -/
def good (q : QF) (t : Fin p → ℤ) (π : Piece n q) : Bool :=
  evalTV q π.2 (envOf (resid π.1) t)

/-- The piece of a point. -/
def pieceOf (q : QF) (t : Fin p → ℤ) (x : Fin n → ℤ) : Piece n q :=
  (fun i => ⟨(x i % (modulus q : ℤ)).toNat, by
      have h0 := modulus_pos q
      have h1 := Int.emod_nonneg (x i) (b := (modulus q : ℤ)) (by omega)
      have h2 := Int.emod_lt_of_pos (x i) (b := (modulus q : ℤ)) (by omega)
      omega⟩,
    fun j => decide ((lits q j).eval (envOf x t) ≤ 0))

theorem mem_piece_pieceOf (q : QF) (t : Fin p → ℤ) (x : Fin n → ℤ) :
    x ∈ piece q t (pieceOf q t x) := by
  refine ⟨fun i => ?_, fun j => by simp [pieceOf]⟩
  have h0 := modulus_pos q
  have h1 := Int.emod_nonneg (x i) (b := (modulus q : ℤ)) (by omega)
  simp only [pieceOf, resid]
  omega

/-- The piece of a point is unique. -/
theorem eq_pieceOf {q : QF} {t : Fin p → ℤ} {x : Fin n → ℤ} {π : Piece n q}
    (hx : x ∈ piece q t π) : π = pieceOf q t x := by
  obtain ⟨hr, hτ⟩ := hx
  refine Prod.ext (funext fun i => Fin.ext ?_) (funext fun j => ?_)
  · have := hr i
    simp only [pieceOf, resid] at this ⊢
    omega
  · simp only [pieceOf]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact hτ j

theorem piece_disjoint {q : QF} (t : Fin p → ℤ) {π π' : Piece n q} (h : π ≠ π') :
    Disjoint (piece q t π) (piece q t π') :=
  Set.disjoint_left.mpr fun _ hx hx' => h ((eq_pieceOf hx).trans (eq_pieceOf hx').symm)

/-- The residue condition makes every term agree with its value at the residues. -/
theorem modulus_dvd_eval_sub {q : QF} {t : Fin p → ℤ} {x : Fin n → ℤ}
    {r : Fin n → Fin (modulus q)}
    (hr : ∀ i, x i % (modulus q : ℤ) = resid r i) (T : Term) :
    (modulus q : ℤ) ∣ T.eval (envOf x t) - T.eval (envOf (resid r) t) := by
  rw [eval_envOf_sub]
  refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ _
  rw [Pi.sub_apply, ← hr i, Int.emod_def]
  simp

/-- On a piece the formula holds exactly when the piece is good. -/
theorem holds_iff_good {q : QF} {t : Fin p → ℤ} {x : Fin n → ℤ} {π : Piece n q}
    (hx : x ∈ piece q t π) : q.Holds (envOf x t) ↔ good q t π = true :=
  (evalTV_iff q π.2 _ _ (modulus_dvd_eval_sub hx.1) hx.2).symm

/-- **Truth-value partition**: the set is the union of the good pieces, which are pairwise
disjoint by `piece_disjoint`. -/
theorem qfSet_eq_iUnion (q : QF) (t : Fin p → ℤ) :
    qfSet n q t = ⋃ (π : Piece n q) (_ : good q t π = true), piece q t π := by
  ext x
  simp only [qfSet, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · intro h
    exact ⟨pieceOf q t x, (holds_iff_good (mem_piece_pieceOf q t x)).mp h,
      mem_piece_pieceOf q t x⟩
  · rintro ⟨π, hg, hx⟩
    exact (holds_iff_good hx).mpr hg

/-! ## The unique quotient -/

/-- `x = D z + r`. -/
def lift (D : ℕ) (r : Fin n → Fin D) (z : Fin n → ℤ) : Fin n → ℤ :=
  fun i => (D : ℤ) * z i + resid r i

theorem lift_emod {D : ℕ} (r : Fin n → Fin D) (z : Fin n → ℤ) (i : Fin n) :
    lift D r z i % (D : ℤ) = resid r i := by
  unfold lift
  rw [add_comm, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (resid_nonneg r i) (resid_lt r i)

/-- **Uniqueness of the quotient**: `D z + r` determines `r` and `z`. -/
theorem lift_unique {D : ℕ} {r r' : Fin n → Fin D} {z z' : Fin n → ℤ}
    (h : lift D r z = lift D r' z') : r = r' ∧ z = z' := by
  have hr : ∀ i, resid r i = resid r' i := fun i => by
    rw [← lift_emod r z i, ← lift_emod r' z' i, h]
  refine ⟨funext fun i => Fin.ext ?_, funext fun i => ?_⟩
  · have := hr i
    simp only [resid] at this
    exact_mod_cast this
  have hD : (D : ℤ) ≠ 0 := by
    have := (r i).pos
    omega
  have := congrFun h i
  simp only [lift, hr i, add_left_inj] at this
  exact mul_left_cancel₀ hD this

theorem div_lift {D : ℕ} (x : Fin n → ℤ) (r : Fin n → Fin D)
    (hr : ∀ i, x i % (D : ℤ) = resid r i) : lift D r (fun i => x i / D) = x := by
  funext i
  simp only [lift, ← hr i]
  exact Int.mul_ediv_add_emod (x i) D

/-- The matrix of the piece: the row of the atom `T ≤ 0` is `D · cx T`, negated when the atom is
false. It depends only on the formula and the truth vector. -/
def zMat (q : QF) (τ : Fin (nle q) → Bool) : Matrix (Fin (nle q)) (Fin n) ℤ :=
  fun j i => (if τ j then 1 else -1) * ((modulus q : ℤ) * termCoef i (lits q j))

/-- The right-hand side of the piece: `-v` for a true atom and `v - 1` for a false one, where
`v = T(r, t)`. It is affine in `t`. -/
def zRhs (q : QF) (t : Fin p → ℤ) (π : Piece n q) : Fin (nle q) → ℤ := fun j =>
  if π.2 j then -(lits q j).eval (envOf (resid π.1) t)
  else (lits q j).eval (envOf (resid π.1) t) - 1

/-- The quotients of the piece, a set of the form of the theorem on fixed linear constraints. -/
def zSet (q : QF) (t : Fin p → ℤ) (π : Piece n q) : Set (Fin n → ℤ) :=
  ineqSet (0 : Matrix (Fin 0) (Fin n) ℤ) (zMat q π.2) 0 (zRhs q t π)

theorem eval_lift (T : Term) {D : ℕ} (r : Fin n → Fin D) (z : Fin n → ℤ)
    (t : Fin p → ℤ) :
    T.eval (envOf (lift D r z) t) = (D : ℤ) * (cx n T ⬝ᵥ z) + T.eval (envOf (resid r) t) := by
  have h := eval_envOf_sub T (lift D r z) (resid r) t
  have hl : lift D r z - resid r = (D : ℤ) • z := by
    funext i
    simp [lift]
  rw [hl, dotProduct_smul, smul_eq_mul] at h
  linarith

theorem zMat_mulVec (q : QF) (τ : Fin (nle q) → Bool) (z : Fin n → ℤ) (j : Fin (nle q)) :
    (zMat q τ *ᵥ z) j =
      (if τ j then 1 else -1) * ((modulus q : ℤ) * (cx n (lits q j) ⬝ᵥ z)) := by
  simp only [mulVec, dotProduct, zMat, cx, Finset.mul_sum, mul_assoc]

theorem row_iff (b : Bool) (u v : ℤ) :
    ((if b then 1 else -1) * u ≤ if b then -v else v - 1) ↔ (b = true ↔ u + v ≤ 0) := by
  cases b <;> simp <;> omega

theorem mem_zSet_iff {q : QF} {t : Fin p → ℤ} {π : Piece n q} {z : Fin n → ℤ} :
    z ∈ zSet q t π ↔
      ∀ j, (π.2 j = true ↔ (lits q j).eval (envOf (lift _ π.1 z) t) ≤ 0) := by
  have hA : (0 : Matrix (Fin 0) (Fin n) ℤ) *ᵥ z = 0 := funext fun i => i.elim0
  simp only [zSet, ineqSet, Set.mem_ofPred_eq, zMat_mulVec, zRhs, eval_lift, hA, true_and]
  refine forall_congr' fun j => ?_
  have := row_iff (π.2 j) ((modulus q : ℤ) * (cx n (lits q j) ⬝ᵥ z))
    ((lits q j).eval (envOf (resid π.1) t))
  convert this using 2

/-- A piece is the image of its quotient set under `z ↦ D z + r`. -/
theorem piece_eq_image (q : QF) (t : Fin p → ℤ) (π : Piece n q) :
    piece q t π = lift _ π.1 '' zSet q t π := by
  ext x
  constructor
  · rintro ⟨hr, hτ⟩
    refine ⟨fun i => x i / modulus q, ?_, div_lift x π.1 hr⟩
    rw [mem_zSet_iff, div_lift x π.1 hr]
    exact hτ
  · rintro ⟨z, hz, rfl⟩
    exact ⟨lift_emod π.1 z, mem_zSet_iff.mp hz⟩

/-- Distinct pieces or distinct quotients give distinct outputs. -/
theorem lift_inj {q : QF} {t : Fin p → ℤ} {π π' : Piece n q} {z z' : Fin n → ℤ}
    (hz : z ∈ zSet q t π) (hz' : z' ∈ zSet q t π') (h : lift _ π.1 z = lift _ π'.1 z') :
    π = π' ∧ z = z' := by
  have hx : lift _ π.1 z ∈ piece q t π := by rw [piece_eq_image]; exact ⟨z, hz, rfl⟩
  have hx' : lift _ π'.1 z' ∈ piece q t π' := by rw [piece_eq_image]; exact ⟨z', hz', rfl⟩
  rw [h] at hx
  have hπ : π = π' := (eq_pieceOf hx).trans (eq_pieceOf hx').symm
  subst hπ
  exact ⟨rfl, (lift_unique h).2⟩

theorem lift_injective {D : ℕ} (r : Fin n → Fin D) : Function.Injective (lift D r) :=
  fun _ _ h => (lift_unique h).2

/-- **The solution set as a disjoint union** of images of the quotient sets of the good pieces. -/
theorem solSet_eq_biUnion (φ : Formula) (t : Fin p → ℤ) :
    solSet n φ t =
      ⋃ (π : Piece n φ.qe) (_ : good φ.qe t π = true), lift _ π.1 '' zSet φ.qe t π := by
  rw [solSet_eq_qfSet, qfSet_eq_iUnion]
  simp only [piece_eq_image]

/-- The good pieces, a set computed from `t`. -/
def goodPieces (q : QF) (t : Fin p → ℤ) : Finset (Piece n q) :=
  Finset.univ.filter fun π => good q t π = true

theorem mem_goodPieces {q : QF} {t : Fin p → ℤ} {π : Piece n q} :
    π ∈ goodPieces q t ↔ good q t π = true := by
  simp [goodPieces]

/-- The number of pieces depends only on the formula and `n`. -/
theorem card_piece (q : QF) : Fintype.card (Piece n q) = modulus q ^ n * 2 ^ nle q := by
  simp [Fintype.card_prod]

/-! ## Length of the transformed parameters -/

/-- An affine form with fixed coefficients has length linear in the length of its argument. -/
theorem intLen_affine_le (a : Fin p → ℤ) (c : ℤ) (t : Fin p → ℤ) :
    intLen (a ⬝ᵥ t + c) ≤ (2 + (∑ j, (a j).natAbs + c.natAbs).size) * inputLen t := by
  set L := inputLen t
  set A := ∑ j, (a j).natAbs + c.natAbs
  have hL : 1 ≤ L := one_le_inputLen t
  have ht : ∀ j, |t j| ≤ 2 ^ L := fun j => by
    have := natAbs_lt_two_pow_inputLen t j
    have : ((t j).natAbs : ℤ) < 2 ^ L := by exact_mod_cast this
    rw [Int.natCast_natAbs] at this
    exact this.le
  have hpow : (1 : ℤ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  have hv : |a ⬝ᵥ t + c| ≤ (A : ℤ) * 2 ^ L := by
    calc |a ⬝ᵥ t + c| ≤ |a ⬝ᵥ t| + |c| := abs_add_le _ _
      _ ≤ ∑ j, |a j| * |t j| + |c| := by
          gcongr
          simpa [dotProduct, abs_mul] using Finset.abs_sum_le_sum_abs (fun j => a j * t j) _
      _ ≤ ∑ j, |a j| * 2 ^ L + |c| * 2 ^ L := by
          gcongr with j _
          · exact ht j
          · exact le_mul_of_one_le_right (abs_nonneg c) hpow
      _ = (A : ℤ) * 2 ^ L := by
          simp only [A, Nat.cast_add, Nat.cast_sum, Int.natCast_natAbs, add_mul, Finset.sum_mul]
  have hlt : (a ⬝ᵥ t + c).natAbs < 2 ^ (A.size + L) := by
    have h1 : ((a ⬝ᵥ t + c).natAbs : ℤ) ≤ (A : ℤ) * 2 ^ L := by rwa [Int.natCast_natAbs]
    have h2 : (a ⬝ᵥ t + c).natAbs ≤ A * 2 ^ L := by exact_mod_cast h1
    calc (a ⬝ᵥ t + c).natAbs ≤ A * 2 ^ L := h2
      _ < 2 ^ A.size * 2 ^ L :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self A) (Nat.two_pow_pos L)
      _ = 2 ^ (A.size + L) := (pow_add 2 _ _).symm
  have hs : (a ⬝ᵥ t + c).natAbs.size ≤ A.size + L := Nat.size_le.mpr hlt
  have hm : A.size ≤ A.size * L := Nat.le_mul_of_pos_right _ hL
  unfold intLen
  rw [add_mul]
  omega

/-- Each entry of the right-hand side is an affine form of `t` with fixed coefficients. -/
theorem zRhs_eq (q : QF) (t : Fin p → ℤ) (π : Piece n q) (j : Fin (nle q)) :
    zRhs q t π j =
      (if π.2 j then -ct n p (lits q j) else ct n p (lits q j)) ⬝ᵥ t +
        (if π.2 j then -(termCst (lits q j) + cx n (lits q j) ⬝ᵥ resid π.1)
          else termCst (lits q j) + cx n (lits q j) ⬝ᵥ resid π.1 - 1) := by
  unfold zRhs
  rw [eval_envOf]
  split_ifs <;> (try simp only [neg_dotProduct]) <;> ring

/-- The constant of `inputLen_zRhs_le` for one piece and one atom. -/
def rhsConst (q : QF) (π : Piece n q) (j : Fin (nle q)) : ℕ :=
  2 + (∑ i, ((if π.2 j then -ct n p (lits q j) else ct n p (lits q j)) i).natAbs +
    (if π.2 j then -(termCst (lits q j) + cx n (lits q j) ⬝ᵥ resid π.1)
      else termCst (lits q j) + cx n (lits q j) ⬝ᵥ resid π.1 - 1).natAbs).size

/-- The constant of `inputLen_zRhs_le`, depending only on the formula, `n` and `p`. -/
def zRhsConst (n p : ℕ) (q : QF) : ℕ :=
  ∑ π : Piece n q, (1 + ∑ j, rhsConst (p := p) q π j)

/-- **Parameter transformation**: every right-hand side has length `O(L(t))`. -/
theorem inputLen_zRhs_le (q : QF) (t : Fin p → ℤ) (π : Piece n q) :
    inputLen (zRhs q t π) ≤ zRhsConst n p q * inputLen t := by
  have hL : 1 ≤ inputLen t := one_le_inputLen t
  have h1 : inputLen (zRhs q t π) ≤ (1 + ∑ j, rhsConst (p := p) q π j) * inputLen t := by
    unfold inputLen
    rw [add_mul, one_mul, Finset.sum_mul]
    have : ∑ j, intLen (zRhs q t π j) ≤
        ∑ j, rhsConst (p := p) q π j * (1 + ∑ i, intLen (t i)) :=
      Finset.sum_le_sum fun j _ => by
        rw [zRhs_eq]
        exact intLen_affine_le _ _ t
    unfold inputLen at hL
    omega
  refine h1.trans (Nat.mul_le_mul_right _ ?_)
  exact Finset.single_le_sum (f := fun π : Piece n q => 1 + ∑ j, rhsConst (p := p) q π j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ π)


/-! ## Congruence atoms and truth vectors

For the sampler a piece fixes the truth value of every atom, congruences included. The truth of
`q` is then a fixed Boolean function of the piece (`accept`), independent of `t`. -/

/-- Number of congruence atoms. -/
def ndvd : QF → ℕ
  | .le _ => 0
  | .dvd .. => 1
  | .neg q => ndvd q
  | .conj q r => ndvd q + ndvd r

/-- The moduli of the congruence atoms `m ∣ T`, in order. -/
def dmod : (q : QF) → Fin (ndvd q) → ℤ
  | .le _ => Fin.elim0
  | .dvd m _ _ => fun _ => m
  | .neg q => dmod q
  | .conj q r => Fin.append (dmod q) (dmod r)

/-- The terms of the congruence atoms `m ∣ T`, in order. -/
def dterm : (q : QF) → Fin (ndvd q) → Term
  | .le _ => Fin.elim0
  | .dvd _ _ T => fun _ => T
  | .neg q => dterm q
  | .conj q r => Fin.append (dterm q) (dterm r)

theorem dmod_pos : ∀ (q : QF) (i : Fin (ndvd q)), 0 < dmod q i
  | .le _, i => i.elim0
  | .dvd _ h _, _ => h
  | .neg q, i => dmod_pos q i
  | .conj q r, i => by
    induction i using Fin.addCases with
    | left i => simpa [dmod] using dmod_pos q i
    | right i => simpa [dmod] using dmod_pos r i

/-- Truth value of `q` from the truth values `τ` of the inequality atoms and `κ` of the
congruence atoms. -/
def evalAtoms : (q : QF) → (Fin (nle q) → Bool) → (Fin (ndvd q) → Bool) → Bool
  | .le _, τ, _ => τ ⟨0, Nat.one_pos⟩
  | .dvd .., _, κ => κ ⟨0, Nat.one_pos⟩
  | .neg q, τ, κ => !evalAtoms q τ κ
  | .conj q r, τ, κ =>
    evalAtoms q (fun i => τ (Fin.castAdd (nle r) i)) (fun i => κ (Fin.castAdd (ndvd r) i)) &&
      evalAtoms r (fun i => τ (Fin.natAdd (nle q) i)) (fun i => κ (Fin.natAdd (ndvd q) i))

theorem evalAtoms_iff (q : QF) (τ : Fin (nle q) → Bool) (κ : Fin (ndvd q) → Bool) (e : Env)
    (hτ : ∀ j, τ j = true ↔ (lits q j).eval e ≤ 0)
    (hκ : ∀ i, κ i = true ↔ dmod q i ∣ (dterm q i).eval e) :
    evalAtoms q τ κ = true ↔ q.Holds e := by
  induction q with
  | le T => exact hτ ⟨0, Nat.one_pos⟩
  | dvd m hm T => exact hκ ⟨0, Nat.one_pos⟩
  | neg q ih =>
    simp only [evalAtoms, QF.Holds, Bool.not_eq_true', ← ih τ κ hτ hκ, Bool.not_eq_true]
  | conj q r ihq ihr =>
    simp only [evalAtoms, QF.Holds, Bool.and_eq_true]
    rw [ihq _ _ (fun i => by simpa [lits] using hτ (Fin.castAdd _ i))
        (fun i => by simpa [dmod, dterm] using hκ (Fin.castAdd _ i)),
      ihr _ _ (fun i => by simpa [lits] using hτ (Fin.natAdd _ i))
        (fun i => by simpa [dmod, dterm] using hκ (Fin.natAdd _ i))]

/-- A truth vector: values of the inequality atoms and of the congruence atoms. -/
abbrev Truth (q : QF) := (Fin (nle q) → Bool) × (Fin (ndvd q) → Bool)

/-- The truth vector of a point. -/
def truthOf (q : QF) (t : Fin p → ℤ) (x : Fin n → ℤ) : Truth q :=
  (fun j => decide ((lits q j).eval (envOf x t) ≤ 0),
    fun i => decide (dmod q i ∣ (dterm q i).eval (envOf x t)))

/-- Whether `q` holds on the points with truth vector `θ`: fixed data, independent of `t`. -/
def accept (q : QF) (θ : Truth q) : Bool := evalAtoms q θ.1 θ.2

theorem holds_iff_accept (q : QF) (t : Fin p → ℤ) (x : Fin n → ℤ) :
    q.Holds (envOf x t) ↔ accept q (truthOf q t x) = true :=
  (evalAtoms_iff q _ _ _ (fun j => by simp [truthOf]) (fun i => by simp [truthOf])).symm

/-- The points with truth vector `θ`. They are pairwise disjoint and cover `ℤ^n`. -/
def region (q : QF) (t : Fin p → ℤ) (θ : Truth q) : Set (Fin n → ℤ) :=
  {x | truthOf q t x = θ}

theorem qfSet_eq_iUnion_region (q : QF) (t : Fin p → ℤ) :
    qfSet n q t = ⋃ (θ : Truth q) (_ : accept q θ = true), region q t θ := by
  ext x
  simp only [qfSet, region, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · intro h
    exact ⟨_, (holds_iff_accept q t x).mp h, rfl⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact (holds_iff_accept q t x).mpr hθ

/-! ## Unique quotients of the congruences

On the piece `θ` the variables are `w = (x, v, u, s) ∈ ℤ^(n + p + d + d)`, with `d` congruence
atoms. The equalities are `v = t` and `m_i u_i + s_i = T_i(x, v)`; a true congruence has
`s_i = 0`, a false one `1 ≤ s_i ≤ m_i - 1`; a true inequality atom `T ≤ 0` gives the row `T ≤ 0`,
a false one `-T ≤ -1`. Then `u_i = ⌊T_i / m_i⌋` and `s_i = T_i mod m_i` are unique, so `w` is
determined by `x` (`eq_canon_of_mem`). The equality matrix does not depend on the piece, the
inequality matrix only on `τ`, and the right-hand sides are `(t, c)` and a fixed vector: forming
them copies `t`. -/

theorem dot_append {k k' : ℕ} (a c : Fin k → ℤ) (b d : Fin k' → ℤ) :
    Fin.append a b ⬝ᵥ Fin.append c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fin.sum_univ_add]

/-- Number of variables of a piece. -/
abbrev nv (n p : ℕ) (q : QF) : ℕ := n + p + ndvd q + ndvd q

/-- The vector `(x, v, u, s)`. -/
def wvec {α : Type*} {d : ℕ} (x : Fin n → α) (v : Fin p → α) (u s : Fin d → α) :
    Fin (n + p + d + d) → α :=
  Fin.append (Fin.append (Fin.append x v) u) s

/-- The output block `x` of `(x, v, u, s)`. -/
def projX {d : ℕ} (w : Fin (n + p + d + d) → ℤ) : Fin n → ℤ :=
  fun i => w (Fin.castAdd d (Fin.castAdd d (Fin.castAdd p i)))

/-- The parameter block `v`. -/
def projV {d : ℕ} (w : Fin (n + p + d + d) → ℤ) : Fin p → ℤ :=
  fun j => w (Fin.castAdd d (Fin.castAdd d (Fin.natAdd n j)))

/-- The quotient block `u`. -/
def projU {d : ℕ} (w : Fin (n + p + d + d) → ℤ) : Fin d → ℤ :=
  fun i => w (Fin.castAdd d (Fin.natAdd (n + p) i))

/-- The remainder block `s`. -/
def projS {d : ℕ} (w : Fin (n + p + d + d) → ℤ) : Fin d → ℤ :=
  fun i => w (Fin.natAdd (n + p + d) i)

theorem wvec_eta {d : ℕ} (w : Fin (n + p + d + d) → ℤ) :
    wvec (projX w) (projV w) (projU w) (projS w) = w := by
  funext k
  induction k using Fin.addCases with
  | left k =>
    induction k using Fin.addCases with
    | left k =>
      induction k using Fin.addCases with
      | left k => simp [wvec, projX]
      | right k => simp [wvec, projV]
    | right k => simp [wvec, projU]
  | right k => simp [wvec, projS]

@[simp] theorem projX_wvec {d : ℕ} (x : Fin n → ℤ) (v : Fin p → ℤ) (u s : Fin d → ℤ) :
    projX (wvec x v u s) = x := by
  funext i
  simp [projX, wvec]

theorem dot_wvec {d : ℕ} (a x : Fin n → ℤ) (b v : Fin p → ℤ) (c u e s : Fin d → ℤ) :
    wvec a b c e ⬝ᵥ wvec x v u s = a ⬝ᵥ x + b ⬝ᵥ v + c ⬝ᵥ u + e ⬝ᵥ s := by
  simp only [wvec, dot_append]

/-- Equalities `v_j = t_j` and `-cx_i·x - ct_i·v + m_i u_i + s_i = cst_i`. -/
def wA (n p : ℕ) (q : QF) : Matrix (Fin (p + ndvd q)) (Fin (nv n p q)) ℤ :=
  Fin.append (fun j => wvec 0 (Pi.single j 1) 0 0)
    (fun i => wvec (-cx n (dterm q i)) (-ct n p (dterm q i)) (Pi.single i (dmod q i))
      (Pi.single i 1))

/-- Right-hand side of the equalities: a copy of `t`, then fixed constants. -/
def wb (q : QF) (t : Fin p → ℤ) : Fin (p + ndvd q) → ℤ :=
  Fin.append t fun i => termCst (dterm q i)

/-- Inequality rows: the signed atoms on `(x, v)`, then `s_i` and `-s_i`. -/
def wH (n p : ℕ) (q : QF) (τ : Fin (nle q) → Bool) :
    Matrix (Fin (nle q + (ndvd q + ndvd q))) (Fin (nv n p q)) ℤ :=
  Fin.append
    (fun j => wvec ((if τ j then 1 else -1) • cx n (lits q j))
      ((if τ j then 1 else -1) • ct n p (lits q j)) 0 0)
    (Fin.append (fun i => wvec 0 0 0 (Pi.single i 1)) (fun i => wvec 0 0 0 (Pi.single i (-1))))

/-- Right-hand side of the inequalities: fixed by the piece. -/
def wh (q : QF) (θ : Truth q) : Fin (nle q + (ndvd q + ndvd q)) → ℤ :=
  Fin.append (fun j => if θ.1 j then -termCst (lits q j) else termCst (lits q j) - 1)
    (Fin.append (fun i => if θ.2 i then 0 else dmod q i - 1) (fun i => if θ.2 i then 0 else -1))

/-- The piece `θ` as a set of the theorem on fixed linear constraints. -/
def wSet (n : ℕ) (q : QF) (t : Fin p → ℤ) (θ : Truth q) : Set (Fin (nv n p q) → ℤ) :=
  ineqSet (wA n p q) (wH n p q θ.1) (wb q t) (wh q θ)

theorem wA_mulVec_v (q : QF) (x : Fin n → ℤ) (v : Fin p → ℤ) (u s : Fin (ndvd q) → ℤ)
    (j : Fin p) :
    (wA n p q *ᵥ wvec x v u s) (Fin.castAdd _ j) = v j := by
  simp [mulVec, wA, dot_wvec, single_dotProduct]

theorem wA_mulVec_d (q : QF) (x : Fin n → ℤ) (v : Fin p → ℤ) (u s : Fin (ndvd q) → ℤ)
    (i : Fin (ndvd q)) :
    (wA n p q *ᵥ wvec x v u s) (Fin.natAdd _ i) =
      -(cx n (dterm q i) ⬝ᵥ x) - ct n p (dterm q i) ⬝ᵥ v + dmod q i * u i + s i := by
  simp only [mulVec, wA, Fin.append_right, dot_wvec, single_dotProduct, neg_dotProduct]
  ring

theorem wH_mulVec_le (q : QF) (τ : Fin (nle q) → Bool) (x : Fin n → ℤ) (v : Fin p → ℤ)
    (u s : Fin (ndvd q) → ℤ) (j : Fin (nle q)) :
    (wH n p q τ *ᵥ wvec x v u s) (Fin.castAdd _ j) =
      (if τ j then 1 else -1) * (cx n (lits q j) ⬝ᵥ x + ct n p (lits q j) ⬝ᵥ v) := by
  simp only [mulVec, wH, Fin.append_left, dot_wvec, smul_dotProduct, smul_eq_mul,
    zero_dotProduct, add_zero]
  ring

theorem wH_mulVec_s (q : QF) (τ : Fin (nle q) → Bool) (x : Fin n → ℤ) (v : Fin p → ℤ)
    (u s : Fin (ndvd q) → ℤ) (i : Fin (ndvd q)) :
    (wH n p q τ *ᵥ wvec x v u s) (Fin.natAdd _ (Fin.castAdd _ i)) = s i ∧
      (wH n p q τ *ᵥ wvec x v u s) (Fin.natAdd _ (Fin.natAdd _ i)) = -s i := by
  simp only [mulVec, wH, Fin.append_right, Fin.append_left, dot_wvec, single_dotProduct,
    zero_dotProduct, zero_add]
  exact ⟨one_mul _, by ring⟩

/-- Membership in a piece, row by row. -/
theorem mem_wSet_iff {q : QF} {t : Fin p → ℤ} {θ : Truth q} {x : Fin n → ℤ}
    {v : Fin p → ℤ}
    {u s : Fin (ndvd q) → ℤ} :
    wvec x v u s ∈ wSet n q t θ ↔ v = t ∧
      (∀ i, dmod q i * u i + s i = (dterm q i).eval (envOf x t)) ∧
      (∀ i, if θ.2 i then s i = 0 else 1 ≤ s i ∧ s i ≤ dmod q i - 1) ∧
      ∀ j, (θ.1 j = true ↔ (lits q j).eval (envOf x t) ≤ 0) := by
  simp only [wSet, ineqSet, Set.mem_ofPred_eq, funext_iff, Fin.forall_fin_add, wA_mulVec_v,
    wA_mulVec_d, wH_mulVec_le, (wH_mulVec_s _ _ _ _ _ _ _).1, (wH_mulVec_s _ _ _ _ _ _ _).2, wb, wh,
    Fin.append_left, Fin.append_right, eval_envOf]
  constructor
  · rintro ⟨⟨hv, hd⟩, hl, hs1, hs2⟩
    have hv' : v = t := funext hv
    subst hv'
    refine ⟨fun _ => rfl, fun i => by linarith [hd i], fun i => ?_, fun j => ?_⟩
    · have h1 := hs1 i
      have h2 := hs2 i
      split_ifs at h1 h2 ⊢ <;> omega
    · have := (row_iff (θ.1 j) (cx n (lits q j) ⬝ᵥ x + ct n p (lits q j) ⬝ᵥ v)
        (termCst (lits q j))).mp (hl j)
      rw [this]
      constructor <;> intro h <;> linarith
  · rintro ⟨hv, hd, hs, hl⟩
    have hv' : v = t := funext hv
    subst hv'
    refine ⟨⟨fun _ => rfl, fun i => by linarith [hd i]⟩, fun j => ?_, fun i => ?_,
      fun i => ?_⟩
    · refine (row_iff (θ.1 j) (cx n (lits q j) ⬝ᵥ x + ct n p (lits q j) ⬝ᵥ v)
        (termCst (lits q j))).mpr ?_
      rw [hl j]
      constructor <;> intro h <;> linarith
    · have := hs i
      split_ifs at this ⊢ <;> omega
    · have := hs i
      split_ifs at this ⊢ <;> omega

/-- The vector of a point: `v = t`, the quotients and the remainders of the congruence terms. -/
def canon (q : QF) (t : Fin p → ℤ) (x : Fin n → ℤ) : Fin (nv n p q) → ℤ :=
  wvec x t (fun i => (dterm q i).eval (envOf x t) / dmod q i)
    (fun i => (dterm q i).eval (envOf x t) % dmod q i)

theorem canon_mem (q : QF) (t : Fin p → ℤ) (x : Fin n → ℤ) :
    canon q t x ∈ wSet n q t (truthOf q t x) := by
  refine mem_wSet_iff.mpr ⟨rfl, fun i => Int.mul_ediv_add_emod _ _, fun i => ?_,
    fun j => by simp [truthOf]⟩
  have hm := dmod_pos q i
  have h0 := Int.emod_nonneg ((dterm q i).eval (envOf x t)) hm.ne'
  have h1 := Int.emod_lt_of_pos ((dterm q i).eval (envOf x t)) hm
  simp only [truthOf]
  by_cases h : dmod q i ∣ (dterm q i).eval (envOf x t)
  · simp only [h, decide_true, ↓reduceIte]
    exact Int.emod_eq_zero_of_dvd h
  · have h2 : (dterm q i).eval (envOf x t) % dmod q i ≠ 0 := fun e =>
      h (Int.dvd_of_emod_eq_zero e)
    simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

/-- **Uniqueness of the quotients**: a point of a piece is determined by its output, and the piece
by the truth vector of the output. -/
theorem eq_canon_of_mem {q : QF} {t : Fin p → ℤ} {θ : Truth q} {w : Fin (nv n p q) → ℤ}
    (hw : w ∈ wSet n q t θ) : w = canon q t (projX w) ∧ θ = truthOf q t (projX w) := by
  rw [← wvec_eta w] at hw
  obtain ⟨hv, hd, hs, hl⟩ := mem_wSet_iff.mp hw
  have hq : ∀ i, projU w i = (dterm q i).eval (envOf (projX w) t) / dmod q i ∧
      projS w i = (dterm q i).eval (envOf (projX w) t) % dmod q i := fun i => by
    have hm := dmod_pos q i
    have hb : 0 ≤ projS w i ∧ projS w i < dmod q i := by
      have := hs i
      split_ifs at this <;> omega
    have := (Int.ediv_emod_unique (a := (dterm q i).eval (envOf (projX w) t))
      (q := projU w i) (r := projS w i) hm).mpr ⟨by linarith [hd i], hb.1, hb.2⟩
    exact ⟨this.1.symm, this.2.symm⟩
  refine ⟨?_, Prod.ext (funext fun j => ?_) (funext fun i => ?_)⟩
  · conv_lhs => rw [← wvec_eta w]
    rw [hv]
    exact congrArg₂ _ (funext fun i => (hq i).1) (funext fun i => (hq i).2)
  · simp only [truthOf]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact hl j
  · simp only [truthOf]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    have := hs i
    have hm := dmod_pos q i
    rw [(hq i).2] at this
    split_ifs at this with h
    · simp only [h, true_iff]
      exact Int.dvd_of_emod_eq_zero this
    · simp only [h, Bool.false_eq_true, false_iff]
      intro hd'
      rw [Int.emod_eq_zero_of_dvd hd'] at this
      omega

theorem region_eq_image (q : QF) (t : Fin p → ℤ) (θ : Truth q) :
    region q t θ = projX '' wSet n q t θ := by
  ext x
  constructor
  · intro hx
    refine ⟨canon q t x, ?_, by simp [canon]⟩
    rw [← show truthOf q t x = θ from hx]
    exact canon_mem q t x
  · rintro ⟨w, hw, rfl⟩
    exact (eq_canon_of_mem hw).2.symm

/-- **The common output map `projX` is injective on the union of all pieces.** -/
theorem injOn_projX (q : QF) (t : Fin p → ℤ) :
    Set.InjOn projX (⋃ θ : Truth q, wSet n q t θ) := by
  intro w hw w' hw' h
  obtain ⟨θ, hw⟩ := Set.mem_iUnion.mp hw
  obtain ⟨θ', hw'⟩ := Set.mem_iUnion.mp hw'
  rw [(eq_canon_of_mem hw).1, (eq_canon_of_mem hw').1, h]

theorem wSet_disjoint (q : QF) (t : Fin p → ℤ) {θ θ' : Truth q} (h : θ ≠ θ') :
    Disjoint (wSet n q t θ) (wSet n q t θ') :=
  Set.disjoint_left.mpr fun _ hw hw' =>
    h ((eq_canon_of_mem hw).2.trans (eq_canon_of_mem hw').2.symm)

/-- **The solution set as the projection of a disjoint union of fixed linear systems**, one for
each accepted truth vector. -/
theorem qfSet_eq_projX_image (q : QF) (t : Fin p → ℤ) :
    qfSet n q t = projX '' ⋃ (θ : Truth q) (_ : accept q θ = true), wSet n q t θ := by
  rw [qfSet_eq_iUnion_region]
  simp only [Set.image_iUnion, region_eq_image]

/-- The constant of `inputLen_wInput_le`. -/
def wConst (q : QF) : ℕ :=
  inputLen (fun i => termCst (dterm q i)) + ∑ θ : Truth q, inputLen (wh q θ)

/-- **Parameter transformation**: the input of every piece is `t` followed by fixed constants, of
length at most `wConst q · L(t)`. -/
theorem inputLen_wInput_le (q : QF) (t : Fin p → ℤ) (θ : Truth q) :
    inputLen (Fin.append (wb q t) (wh q θ)) ≤ wConst q * inputLen t := by
  have h1 := inputLen_append (wb q t) (wh q θ)
  have h2 : inputLen (wb q t) + 1 = inputLen t + inputLen fun i => termCst (dterm q i) :=
    inputLen_append t fun i => termCst (dterm q i)
  have hθ : inputLen (wh q θ) ≤ ∑ θ : Truth q, inputLen (wh q θ) :=
    Finset.single_le_sum (f := fun θ : Truth q => inputLen (wh q θ)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ θ)
  unfold wConst
  have ht := one_le_inputLen t
  have hc := one_le_inputLen fun i => termCst (dterm q i)
  set a := inputLen t
  set c := inputLen fun i => termCst (dterm q i)
  set e := inputLen (wh q θ)
  set S := ∑ θ : Truth q, inputLen (wh q θ)
  have h5 : (c + e) * a ≤ (c + S) * a := Nat.mul_le_mul_right _ (by omega)
  have h6 : a + c + e ≤ (c + e) * a + 1 := by
    obtain ⟨a', ha⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [ha, Nat.mul_succ]
    have : a' ≤ (c + e) * a' := Nat.le_mul_of_pos_left _ (by omega)
    omega
  omega

/-! ## The sampler

Every accepted piece is a set of the theorem on fixed linear constraints with the matrices
`wA n p q`, `wH n p q τ` and the input `(wb q t, wh q θ)`. Its branch procedures are those of
`Signed.ingredients`. All pieces live in the same space `ℕ^nz` of branch variables, and the output
`presOut z = projX (conv z)` is the same for all of them and injective on the union
(`injOn_presOut`). The ready boxes of all accepted pieces are concatenated into one list, drawn by
one padded proposal (`Signed.mergedExec`); no piece is chosen with equal probability. -/

section Sampler

open LinearFiber.Signed LinearFiber.Bounded LinearFiber.TrialCost.Family
open MeasureTheory
open scoped ENNReal

variable (n p : ℕ) (q : QF)

/-- Number of inequality rows of a piece. -/
abbrev nrow (q : QF) : ℕ := nle q + (ndvd q + ndvd q)

/-- Number of branch variables of a piece. -/
abbrev nz (n p : ℕ) (q : QF) : ℕ := nv n p q + nv n p q + nv n p q + nrow q

/-- The branch procedures of the piece `θ`. -/
noncomputable def pieceIngr (θ : Truth q) : Ingredients (wA n p q) (wH n p q θ.1) :=
  ingredients _ _

/-- The accepted truth vectors, each once: fixed data. -/
noncomputable def acceptList : List (Truth q) :=
  (Finset.univ.filter fun θ : Truth q => accept q θ = true).toList

variable {q} in
theorem mem_acceptList {θ : Truth q} : θ ∈ acceptList q ↔ accept q θ = true := by
  simp [acceptList]

theorem nodup_acceptList : (acceptList q).Nodup := Finset.nodup_toList _

/-- Some accepted piece has an infinite branch. -/
noncomputable def presInf (t : Fin p → ℤ) : Bool :=
  decide (∃ θ : Truth q, accept q θ = true ∧
    (pieceIngr n p q θ).anyInfinite (wb q t) (wh q θ) = true)

/-- The ready boxes of all accepted pieces. -/
noncomputable def presReady (t : Fin p → ℤ) : List (Ready (nz n p q)) :=
  (acceptList q).flatMap fun θ => (pieceIngr n p q θ).readyList (wb q t) (wh q θ)

/-- Deterministic time: the branch programs of every accepted piece. -/
noncomputable def presTime (t : Fin p → ℤ) : ℕ :=
  ∑ θ : Truth q,
    if accept q θ = true then (pieceIngr n p q θ).decideTime (wb q t) (wh q θ) else 0

/-- The common output map. -/
def presOut (z : Fin (nz n p q) → ℕ) : Fin n → ℤ := projX (conv z)

/-- **The algorithm for a quantifier-free formula.** -/
noncomputable def qfExec (t : Fin p → ℤ) : Execution (Fin n → ℤ) :=
  mergedExec (presOut n p q) (presInf n p q t) (presTime n p q t) (presReady n p q t)

/-- **The algorithm for a fixed Presburger formula**: eliminate the quantifiers (fixed syntax),
then run `qfExec`. -/
noncomputable def presExec (n p : ℕ) (φ : Formula) :
    (Fin p → ℤ) → Execution (Fin n → ℤ) :=
  qfExec n p φ.qe

/-- The branch points of the piece `θ`. -/
abbrev pieceU (t : Fin p → ℤ) (θ : Truth q) : Set (Fin (nz n p q) → ℕ) :=
  ⋃ σ, branchFiber (wA n p q) (wH n p q θ.1) (wb q t) (wh q θ) σ

/-- The branch points of all accepted pieces. -/
def presU (t : Fin p → ℤ) : Set (Fin (nz n p q) → ℕ) :=
  ⋃ θ ∈ acceptList q, pieceU n p q t θ

variable {n p q}

theorem conv_mem_wSet {t : Fin p → ℤ} {θ : Truth q} {z : Fin (nz n p q) → ℕ}
    (hz : z ∈ pieceU n p q t θ) : conv z ∈ wSet n q t θ := by
  rw [wSet, ← image_conv_iUnion]
  exact ⟨z, hz, rfl⟩

theorem pieceU_disjoint {t : Fin p → ℤ} {θ θ' : Truth q} (h : θ ≠ θ') :
    Disjoint (pieceU n p q t θ) (pieceU n p q t θ') :=
  Set.disjoint_left.mpr fun _ hz hz' =>
    Set.disjoint_left.mp (wSet_disjoint q t h) (conv_mem_wSet hz) (conv_mem_wSet hz')

theorem image_presOut (t : Fin p → ℤ) : presOut n p q '' presU n p q t = qfSet n q t := by
  have hf : presOut n p q = projX ∘ conv := rfl
  rw [qfSet_eq_projX_image, presU, hf, Set.image_comp, Set.image_iUnion₂]
  congr 1
  ext w
  simp only [Set.mem_iUnion, mem_acceptList, exists_prop]
  refine exists_congr fun θ => and_congr_right fun _ => ?_
  rw [wSet, ← image_conv_iUnion]

theorem injOn_presOut (t : Fin p → ℤ) : Set.InjOn (presOut n p q) (presU n p q t) := by
  intro z hz z' hz' h
  rw [presU, Set.mem_iUnion₂] at hz hz'
  obtain ⟨θ, -, hz⟩ := hz
  obtain ⟨θ', -, hz'⟩ := hz'
  have hw := conv_mem_wSet hz
  have hw' := conv_mem_wSet hz'
  have hc : conv z = conv z' :=
    injOn_projX q t (Set.mem_iUnion.mpr ⟨θ, hw⟩) (Set.mem_iUnion.mpr ⟨θ', hw'⟩) h
  have hθ : θ = θ' := by
    by_contra hne
    exact Set.disjoint_left.mp (wSet_disjoint q t hne) hw (hc ▸ hw')
  subst hθ
  exact injOn_conv hz hz' hc

theorem anyInfinite_false {t : Fin p → ℤ} (hinf : presInf n p q t = false) {θ : Truth q}
    (hθ : accept q θ = true) : (pieceIngr n p q θ).anyInfinite (wb q t) (wh q θ) = false := by
  simp only [presInf, decide_eq_false_iff_not, not_exists, not_and] at hinf
  simpa using hinf θ hθ

theorem presReady_map_box (t : Fin p → ℤ) :
    (presReady n p q t).map Ready.box = (acceptList q).flatMap
      fun θ => ((pieceIngr n p q θ).readyList (wb q t) (wh q θ)).map Ready.box := by
  simp [presReady, List.map_flatMap]

/-- Without an infinite piece the concatenated boxes represent the branch points of all accepted
pieces, each box with a valid tuple. -/
theorem presReady_represents {t : Fin p → ℤ} (hinf : presInf n p q t = false) :
    Box.Represents ((presReady n p q t).map Ready.box) (presU n p q t) ∧
      Box.Retained ((presReady n p q t).map Ready.box) := by
  rw [presReady_map_box]
  exact ⟨represents_flatMap (nodup_acceptList q)
      (fun θ hθ => (Ingredients.readyList_represents
        (anyInfinite_false hinf (mem_acceptList.mp hθ))).1)
      (fun _ _ _ _ h => pieceU_disjoint h),
    retained_flatMap fun θ hθ => (Ingredients.readyList_represents
      (anyInfinite_false hinf (mem_acceptList.mp hθ))).2⟩

theorem qfSet_infinite {t : Fin p → ℤ} (hinf : presInf n p q t = true) :
    (qfSet n q t).Infinite := by
  simp only [presInf, decide_eq_true_eq] at hinf
  obtain ⟨θ, hθ, hi⟩ := hinf
  have h1 : (wSet n q t θ).Infinite := Ingredients.infinite_of_anyInfinite hi
  have hsub : wSet n q t θ ⊆ ⋃ θ : Truth q, wSet n q t θ :=
    Set.subset_iUnion (fun θ => wSet n q t θ) θ
  rw [qfSet_eq_projX_image]
  refine ((Set.infinite_image_iff ((injOn_projX q t).mono hsub)).2 h1).mono
    (Set.image_mono ?_)
  exact Set.subset_iUnion₂ (s := fun θ (_ : accept q θ = true) => wSet n q t θ) θ hθ

theorem presInf_false {t : Fin p → ℤ} (hf : (qfSet n q t).Finite) :
    presInf n p q t = false := by
  cases hi : presInf n p q t
  · rfl
  · exact absurd hf (qfSet_infinite hi)

theorem presU_nonempty {t : Fin p → ℤ} (hne : (qfSet n q t).Nonempty) :
    (presU n p q t).Nonempty := by
  rw [← image_presOut] at hne
  exact hne.of_image

/-- Correct deterministic classification. -/
theorem qfExec_classify (t : Fin p → ℤ) :
    ClassifiesAs (qfSet n q t) (qfExec n p q t).decision := by
  rw [← image_presOut]
  exact mergedExec_classify (injOn_presOut t)
    (fun hi => by rw [image_presOut]; exact qfSet_infinite hi) presReady_represents

/-- Exactly uniform output on a finite nonempty set. -/
theorem qfExec_uniform (t : Fin p → ℤ) (hf : (qfSet n q t).Finite)
    (hne : (qfSet n q t).Nonempty) :
    UniformOutput fairBits (qfExec n p q t).sample (qfSet n q t) := by
  have hinf := presInf_false hf
  have hU := presU_nonempty (p := p) hne
  unfold qfExec
  rw [hinf, ← image_presOut]
  exact mergedExec_uniform (injOn_presOut t) (presReady_represents hinf).1 hU

/-- Almost sure termination on a finite nonempty set. -/
theorem qfExec_halts (t : Fin p → ℤ) (hf : (qfSet n q t).Finite)
    (hne : (qfSet n q t).Nonempty) :
    fairBits {ω | (qfExec n p q t).sample ω = none} = 0 := by
  have hinf := presInf_false hf
  unfold qfExec
  rw [hinf]
  exact mergedExec_halts (presReady_represents hinf).1 (presU_nonempty hne)

/-! ### Deterministic time -/

variable (n p q) in
/-- Constant factor of the deterministic phase. -/
noncomputable def presDecideConst : ℕ :=
  ∑ θ : Truth q, (pieceIngr n p q θ).decideConst * wConst q

/-- The deterministic phase takes `O_φ(L)` time. -/
theorem presTime_le (t : Fin p → ℤ) :
    presTime n p q t ≤ presDecideConst n p q * inputLen t := by
  unfold presTime presDecideConst
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun θ _ => ?_
  split_ifs
  · calc (pieceIngr n p q θ).decideTime (wb q t) (wh q θ)
        ≤ (pieceIngr n p q θ).decideConst * inputLen (Fin.append (wb q t) (wh q θ)) :=
          Ingredients.decideTime_le _ _
      _ ≤ (pieceIngr n p q θ).decideConst * (wConst q * inputLen t) :=
          Nat.mul_le_mul_left _ (inputLen_wInput_le q t θ)
      _ = (pieceIngr n p q θ).decideConst * wConst q * inputLen t := by ring
  · exact Nat.zero_le _

/-- The deterministic phase is the sum, over the accepted pieces, of the run times of the branch
programs of `Signed.branch_runs`; no time is charged for forming the piece inputs, which are `t`
followed by fixed constants. -/
theorem presTime_eq (t : Fin p → ℤ) :
    presTime n p q t = ∑ θ : Truth q, if accept q θ = true then
      ∑ σ, (pieceIngr n p q θ).branchTime (wb q t) (wh q θ) σ else 0 := by
  simp [presTime, Ingredients.decideTime, pieceIngr, ingredients]

/-! ### Expected sampling time -/

variable (n p q) in
/-- Common lower bound on the valid fractions of all boxes. -/
noncomputable def presDensity : ℝ :=
  Finset.univ.inf' ⟨(fun _ => false, fun _ => false), Finset.mem_univ _⟩
    fun θ : Truth q => Ingredients.minDensityAll (wA n p q) (wH n p q θ.1)

theorem presDensity_pos : 0 < presDensity n p q :=
  (Finset.lt_inf'_iff _).2 fun _ _ => Ingredients.minDensityAll_pos

variable (n p q) in
/-- Bound on the number of boxes of one piece. -/
noncomputable def presBoxCount : ℕ :=
  ∑ θ : Truth q, 2 ^ nv n p q * Ingredients.boxCountAll (wA n p q) (wH n p q θ.1)

variable (n p q) in
/-- Bound on the number of boxes of all pieces. -/
noncomputable def presListLen : ℕ := (acceptList q).length * presBoxCount n p q

variable (n p q) in
/-- Bound on the code weights. -/
noncomputable def presWeight : ℕ := ∑ θ : Truth q, (pieceIngr n p q θ).weightAll

variable (n p q) in
/-- Bound on the tape length factors. -/
noncomputable def presLen : ℕ := ∑ θ : Truth q, (pieceIngr n p q θ).lenAll

theorem presReady_densityBound (t : Fin p → ℤ) :
    Box.DensityBound ((presReady n p q t).map Ready.box) (presDensity n p q) := by
  rw [presReady_map_box]
  refine densityBound_flatMap fun θ _ B hB => ?_
  have h := Ingredients.readyList_densityBound (I := pieceIngr n p q θ) (b := wb q t)
    (h := wh q θ) B hB
  have hle : presDensity n p q ≤ Ingredients.minDensityAll (wA n p q) (wH n p q θ.1) :=
    Finset.inf'_le _ (Finset.mem_univ θ)
  exact (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans h

theorem presReady_maxDim_le (t : Fin p → ℤ) :
    Box.maxDim ((presReady n p q t).map Ready.box) ≤ nz n p q := by
  refine maxDim_le fun B hB => ?_
  rw [presReady_map_box] at hB
  obtain ⟨θ, -, hB⟩ := List.mem_flatMap.1 hB
  exact (Box.dim_le_maxDim hB).trans Ingredients.readyList_maxDim_le

theorem presReady_length_le (t : Fin p → ℤ) :
    (presReady n p q t).length ≤ presListLen n p q := by
  refine length_flatMap_le fun θ _ => Ingredients.length_readyList_le.trans ?_
  exact Finset.single_le_sum
    (f := fun θ : Truth q => 2 ^ nv n p q * Ingredients.boxCountAll (wA n p q) (wH n p q θ.1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ θ)

theorem presLen_pos : 1 ≤ presLen n p q := by
  let θ₀ : Truth q := (fun _ => false, fun _ => false)
  have h1 : 1 ≤ (pieceIngr n p q θ₀).lenAll :=
    ((pieceIngr n p q θ₀).bounded fun _ => false).lenConst_pos.trans_le
      (Ingredients.le_sum_univ (fun σ => ((pieceIngr n p q θ₀).bounded σ).lenConst) _)
  exact h1.trans (Ingredients.le_sum_univ (fun θ => (pieceIngr n p q θ).lenAll) θ₀)

variable (n p q) in
/-- Bound on the tape lengths on input `t`. -/
noncomputable def presTape (t : Fin p → ℤ) : ℕ :=
  presLen n p q * (1 + 3 * nv n p q) * (wConst q * inputLen t)

theorem presReady_cost_le (t : Fin p → ℤ) (ω : Cost.Stream) :
    (sampler (presReady n p q t)).cost ω ≤
      uniformTrialConst (presWeight n p q) (presListLen n p q) * presTape n p q t := by
  have hw1 : 1 ≤ wConst q := by
    unfold wConst
    have := one_le_inputLen fun i => termCst (dterm q i)
    omega
  have hn : 1 ≤ presTape n p q t := by
    unfold presTape
    have := one_le_inputLen t
    have := presLen_pos (n := n) (p := p) (q := q)
    have h3 : 1 ≤ presLen n p q * (1 + 3 * nv n p q) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h4 : 1 ≤ wConst q * inputLen t := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  refine sampler_cost_le_uniform (presReady_length_le t) (fun r hr => ?_) hn (fun r hr => ?_) ω
  · obtain ⟨θ, -, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨σ, -, hr⟩ := Ingredients.mem_readyList hr
    exact ((weight_le_poolMaxWeight (((pieceIngr n p q θ).bounded σ).codes_mem _ r hr)).trans
      (Ingredients.le_sum_univ (fun σ => poolMaxWeight ((pieceIngr n p q θ).bounded σ).codePool)
        σ)).trans (Ingredients.le_sum_univ (fun θ => (pieceIngr n p q θ).weightAll) θ)
  · obtain ⟨θ, -, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨σ, -, hr⟩ := Ingredients.mem_readyList hr
    calc r.cs.length
        ≤ ((pieceIngr n p q θ).bounded σ).lenConst * inputLen (signRhs (wb q t) (wh q θ) σ) :=
          ((pieceIngr n p q θ).bounded σ).tape_len_le _ r hr
      _ ≤ presLen n p q * ((1 + 3 * nv n p q) * (wConst q * inputLen t)) :=
          Nat.mul_le_mul
            ((Ingredients.le_sum_univ
                (fun σ => ((pieceIngr n p q θ).bounded σ).lenConst) σ).trans
              (Ingredients.le_sum_univ (fun θ => (pieceIngr n p q θ).lenAll) θ))
            ((inputLen_signRhs_le _ _ σ).trans
              (Nat.mul_le_mul_left _ (inputLen_wInput_le q t θ)))
      _ = presTape n p q t := by unfold presTape; ring

variable (n p q) in
/-- Constant factor of the expected sampling time. -/
noncomputable def presSampleConst : ℕ :=
  ⌈((2 : ℝ) ^ (nz n p q + 1) * presListLen n p q) / presDensity n p q⌉₊ *
    (uniformTrialConst (presWeight n p q) (presListLen n p q) *
      (presLen n p q * (1 + 3 * nv n p q) * wConst q))

/-- Expected sampling time `O_φ(L)` on a finite nonempty set. -/
theorem qfExec_sample_le (t : Fin p → ℤ) (hf : (qfSet n q t).Finite)
    (hne : (qfSet n q t).Nonempty) :
    ∫⁻ ω, (qfExec n p q t).sampleCost ω ∂fairBits ≤
      ((presSampleConst n p q * inputLen t : ℕ) : ℝ≥0∞) := by
  have hinf := presInf_false hf
  unfold qfExec
  rw [hinf]
  simp_rw [mergedExec_sampleCost]
  have := boundedExecution_sampleCost_le (presReady_represents hinf).1 (presU_nonempty hne)
    presDensity_pos (presReady_densityBound t) (presReady_maxDim_le t) (presReady_length_le t)
    (presReady_cost_le t) (presTime n p q t)
  refine this.trans (le_of_eq ?_)
  unfold presSampleConst presTape
  push_cast
  ring

/-- **Theorem (fixed quantifier-free formula).** -/
theorem qfStatement : SamplerSpec (qfSet n q) inputLen (qfExec n p q) where
  classify := qfExec_classify
  decide_linear := ⟨presDecideConst n p q, fun t => by
    simp only [qfExec, mergedExec_decideCost]
    exact presTime_le t⟩
  uniform := qfExec_uniform
  halts := qfExec_halts
  sample_linear := ⟨presSampleConst n p q, qfExec_sample_le⟩

/-- **Theorem (fixed Presburger formula)** (`results:pres`). For a fixed formula `φ(x; t)` and
every parameter `t`, `presExec n p φ` classifies `F_t = solSet n φ t` as empty, finite nonempty
or infinite in deterministic `O_φ(L)` time; on a finite nonempty `F_t` it returns an exactly
uniform member (each output once, whatever the number of witnesses of the quantifiers),
terminates almost surely and has expected sampling time `O_φ(L)`. -/
theorem presStatement (φ : Formula) : SamplerSpec (solSet n φ) inputLen (presExec n p φ) := by
  have h : solSet n φ = qfSet (p := p) n φ.qe := funext fun t => solSet_eq_qfSet φ t
  rw [h]
  exact qfStatement

/-- The answer of `presExec` is the correct class of `F_t`. -/
theorem presExec_decision (φ : Formula) (t : Fin p → ℤ) :
    (presExec n p φ t).decision = classOf (solSet n φ t) :=
  ((presStatement φ).classify t).eq_classOf

/-- Empty and infinite answers read no random bits and cost nothing after the deterministic
phase. -/
theorem qfExec_random_of_not_finite {t : Fin p → ℤ}
    (h : ¬ ((qfSet n q t).Finite ∧ (qfSet n q t).Nonempty)) (ω : ℕ → Bool) :
    (qfExec n p q t).sample ω = none ∧ (qfExec n p q t).sampleCost ω = 0 ∧
      (qfExec n p q t).bitsRead ω = 0 := by
  unfold qfExec
  cases hi : presInf n p q t
  · have hrep := presReady_represents hi
    have hf : (qfSet n q t).Finite := by
      rw [← image_presOut]
      exact hrep.1.finite.image _
    have hE : presU n p q t = ∅ := by
      by_contra hne
      exact h ⟨hf, by rw [← image_presOut]; exact (Set.nonempty_iff_ne_empty.2 hne).image _⟩
    have hnil : presReady n p q t = [] := by
      have := (hrep.1.eq_empty_iff hrep.2).1 hE
      simpa using this
    rw [hnil]
    exact mergedExec_false_nil _ _ _
  · exact mergedExec_true_random _ _ _ _

/-- On an empty or infinite `F_t`, `presExec` reads no random bits and spends nothing after the
deterministic phase. -/
theorem presExec_random_of_not_finite (φ : Formula) {t : Fin p → ℤ}
    (h : ¬ ((solSet n φ t).Finite ∧ (solSet n φ t).Nonempty)) (ω : ℕ → Bool) :
    (presExec n p φ t).sample ω = none ∧ (presExec n p φ t).sampleCost ω = 0 ∧
      (presExec n p φ t).bitsRead ω = 0 := by
  rw [solSet_eq_qfSet] at h
  exact qfExec_random_of_not_finite h ω

/-- Expected total time, classification included, is `O_φ(L)` for every parameter. -/
theorem totalTime_qfExec_le (t : Fin p → ℤ) :
    ∫⁻ ω, totalTime (qfExec n p q t) ω ∂fairBits ≤
      (((presDecideConst n p q + presSampleConst n p q) * inputLen t : ℕ) : ℝ≥0∞) := by
  have hd : (qfExec n p q t).decideCost ≤ presDecideConst n p q * inputLen t := by
    simp only [qfExec, mergedExec_decideCost]
    exact presTime_le t
  by_cases hfin : (qfSet n q t).Finite ∧ (qfSet n q t).Nonempty
  · refine (lintegral_totalTime_le _ (qfExec_sample_le t hfin.1 hfin.2)).trans ?_
    rw [Nat.add_mul, Nat.cast_add]
    exact add_le_add_left (by exact_mod_cast hd) _
  · have h0 : ∀ ω, totalTime (qfExec n p q t) ω = ((qfExec n p q t).decideCost : ℝ≥0∞) :=
      fun ω => by simp [totalTime, (qfExec_random_of_not_finite hfin ω).2.1]
    simp_rw [h0]
    rw [lintegral_const, measure_univ, mul_one]
    exact_mod_cast hd.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

/-- Expected total time of `presExec`, classification included, is `O_φ(L)`. -/
theorem totalTime_presExec_linear (φ : Formula) :
    ∃ C : ℕ, ∀ t : Fin p → ℤ,
      ∫⁻ ω, totalTime (presExec n p φ t) ω ∂fairBits ≤
        ((C * inputLen t : ℕ) : ℝ≥0∞) :=
  ⟨_, totalTime_qfExec_le (q := φ.qe)⟩

end Sampler

/-! ## Boundary examples -/

section Examples

/-- `0 ≤ x ≤ t ∧ ∃ y, 0 ≤ y ≤ x`. Inside the quantifier `y, x, t` have indices `0, 1, 2`.
-/
def witnessInput : Formula :=
  .conj (.atom (.conj (.le (.mul (-1) (.var 0))) (.le (.add (.var 0) (.mul (-1) (.var 1))))))
    (.ex (.atom (.conj (.le (.mul (-1) (.var 0))) (.le (.add (.var 0) (.mul (-1) (.var 1)))))))

/-- The witness `y` is eliminated: every `x` with `0 ≤ x ≤ t` is one output, so there are
`t + 1` of them and not `∑ (x + 1)` pairs. -/
theorem solSet_witnessInput (t : ℤ) :
    solSet 1 witnessInput ![t] = {x | 0 ≤ x 0 ∧ x 0 ≤ t} := by
  ext x
  have e0 : envOf x ![t] 0 = x 0 := rfl
  have e1 : envOf x ![t] 1 = t := rfl
  have b0 : ∀ y, Elimination.bind y (envOf x ![t]) 0 = y := fun _ => rfl
  have b1 : ∀ y, Elimination.bind y (envOf x ![t]) 1 = x 0 := fun _ => rfl
  simp only [solSet, witnessInput, Formula.Holds, QF.Holds, Term.eval, Set.mem_ofPred_eq, e0, e1,
    b0, b1]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, by linarith⟩, x 0, by linarith, by linarith⟩

/-- The concrete algorithm answers `finite` at `t = 3`: four outputs, not the ten pairs `(x, y)`. -/
example : (presExec 1 1 witnessInput ![3]).decision = .finite := by
  rw [presExec_decision]
  refine (ClassifiesAs.eq_classOf (c := .finite) ⟨?_, ⟨![0], ?_⟩⟩).symm
  · rw [solSet_witnessInput]
    refine ((Set.finite_Icc (0 : ℤ) 3).image fun a => ![a]).subset fun x hx => ⟨x 0, hx, ?_⟩
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  · rw [solSet_witnessInput]
    decide

theorem solSet_witness_neg : solSet 1 witnessInput ![(-1 : ℤ)] = ∅ := by
  rw [solSet_witnessInput]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
  omega

/-- At `t = -1` it answers `empty` and reads no random bits. -/
example : (presExec 1 1 witnessInput ![-1]).decision = .empty := by
  rw [presExec_decision]
  exact (ClassifiesAs.eq_classOf (c := .empty) solSet_witness_neg).symm

example (ω : ℕ → Bool) : (presExec 1 1 witnessInput ![-1]).bitsRead ω = 0 :=
  (presExec_random_of_not_finite (n := 1) (p := 1) witnessInput (t := ![-1])
    (fun h => h.2.ne_empty solSet_witness_neg) ω).2.2

/-- `0 ≤ x` alone: the algorithm answers `infinite` for every `t`. -/
def posAtom : Formula := .atom (.le (.mul (-1) (.var 0)))

example (t : Fin 1 → ℤ) : (presExec 1 1 posAtom t).decision = .infinite := by
  rw [presExec_decision]
  refine (ClassifiesAs.eq_classOf (c := .infinite) ?_).symm
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ![(k : ℤ)]) ?_ fun k => ?_
  · intro a b h
    simpa using congrFun h 0
  · show -1 * envOf ![(k : ℤ)] t 0 ≤ 0
    have : envOf ![(k : ℤ)] t 0 = k := rfl
    rw [this]
    omega

/-- `0 ≤ x ≤ t ∧ ((∃ u, x = 2u) ∨ (∃ v, x = 3v))`: the clauses overlap at multiples of
six. -/
def overlapInput : Formula :=
  let eq (a : ℤ) : QF :=
    .conj (.le (.add (.mul a (.var 0)) (.mul (-1) (.var 1))))
      (.le (.add (.var 1) (.mul (-a) (.var 0))))
  .conj (.atom (.conj (.le (.mul (-1) (.var 0))) (.le (.add (.var 0) (.mul (-1) (.var 1))))))
    (.neg (.conj (.neg (.ex (.atom (eq 2)))) (.neg (.ex (.atom (eq 3))))))

/-- After elimination the common modulus of the residues is `lcm(2, 3) = 6`. -/
example : modulus overlapInput.qe = 6 := by decide

/-- At `t = 10` each point is listed once: `0, 2, 3, 4, 6, 8, 9, 10`. -/
example : (List.range 13).filter (fun i : ℕ =>
    overlapInput.qe.check (envOf ![(i : ℤ)] ![10])) = [0, 2, 3, 4, 6, 8, 9, 10] := by decide

/-- No outputs (`n = 0`): `∃ y, 2y = t` is a pure congruence on `t`, the set is `{()}` or
`∅`. -/
def evenParam : Formula :=
  .ex (.atom (.conj (.le (.add (.mul 2 (.var 0)) (.mul (-1) (.var 1))))
    (.le (.add (.var 1) (.mul (-2) (.var 0))))))

example : evenParam.qe.check (envOf (n := 0) ![] ![4]) = true := by decide
example : evenParam.qe.check (envOf (n := 0) ![] ![7]) = false := by decide

/-- The atom `x - t ≤ 0` (`n = p = 1`, modulus `1`). True: `z ≤ t`. False: `-z ≤ -t - 1`. -/
def leAtom : QF := .le (.add (.var 0) (.mul (-1) (.var 1)))

example : zMat (n := 1) leAtom ![true] ⟨0, by decide⟩ 0 = 1 := by decide
example : zMat (n := 1) leAtom ![false] ⟨0, by decide⟩ 0 = -1 := by decide
example : zRhs leAtom ![(5 : ℤ)] ((fun _ => ⟨0, by decide⟩, ![true]) : Piece 1 leAtom)
    ⟨0, by decide⟩ = 5 := by decide
example : zRhs leAtom ![(5 : ℤ)] ((fun _ => ⟨0, by decide⟩, ![false]) : Piece 1 leAtom)
    ⟨0, by decide⟩ = -6 := by decide

/-- `3 ∣ x ∧ x ≤ t`: modulus `3`, only the residue `0` is good; `x = 3z`. -/
def dvdAtom : QF := .conj (.dvd 3 (by decide) (.var 0)) leAtom

example : modulus dvdAtom = 3 := by decide
example :
    good dvdAtom ![(5 : ℤ)] ((fun _ => ⟨0, by decide⟩, ![true]) : Piece 1 dvdAtom) = true := by
  decide
example :
    good dvdAtom ![(5 : ℤ)] ((fun _ => ⟨1, by decide⟩, ![true]) : Piece 1 dvdAtom) = false := by
  decide
example : zMat (n := 1) dvdAtom ![true] ⟨0, by decide⟩ 0 = 3 := by decide
example : lift 3 (fun _ : Fin 1 => (2 : Fin 3)) ![-1] = ![-1] := by decide

/-- Truth vectors of `3 ∣ x ∧ x ≤ t`: only (true, true) is accepted, whatever `t`. The point
`x = 5` at `t = 7` has `5 = 3 · 1 + 2`, so its vector is `(x, v, u, s) = (5, 7, 1, 2)` and its
truth vector is (`5 ≤ 7` true, `3 ∣ 5` false). -/
example : accept dvdAtom (![true], ![true]) = true := by decide
example : accept dvdAtom (![true], ![false]) = false := by decide
example : accept dvdAtom (![false], ![true]) = false := by decide
example : canon (n := 1) dvdAtom ![(7 : ℤ)] ![5] = wvec ![5] ![7] ![1] ![2] := by
  funext k
  fin_cases k <;> decide
example : truthOf dvdAtom ![(7 : ℤ)] ![(5 : ℤ)] = (![true], ![false]) :=
  Prod.ext (funext (by decide)) (funext (by decide))


end Examples

end LinearFiber.Presburger
