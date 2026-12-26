module

public import LinearFiber.Order

/-!
# Admissible residues

After clearing denominators the recovered point is `x = (g' + G' y) / D` with an integer offset
`g'`, an integer matrix `G'` and a denominator `D > 0`. Split the integer free coordinates as
`y = r + D z` with `0 ≤ r < D` (`reduce`, `quot`, `eq_reduce_add_quot`). Then
`g' + G' y = (g' + G' r) + D G' z`, so the recovered point is integral exactly when the residue
vector `r` is admissible:

  `𝓡 = {r ∈ {0, …, D-1}^d : g' + G' r ≡ 0 (mod D)}`.

* `residues D g' G'` is `𝓡`, a computable `Finset` obtained by inspecting the `D ^ d` residue
  vectors (`card_residues_le`). It depends only on `g' mod D` and `G' mod D` (`residues_congr`);
  in particular it is a fixed table indexed by the key `reduce D g' ∈ {0, …, D-1}^m`
  (`residues_reduce`). A modulus of one gives just the zero vector (`residues_one`).
* `admissible_iff_mem`, `exists_int_iff_mem`: for integral `y`, the numerators are divisible by `D`,
  equivalently the rational point `(g' + G' y) / D` is integral, exactly when `y mod D ∈ 𝓡`.
  Admissibility only depends on the residue class (`admissible_add_smul`), and the integer
  quotient splits as `(g' + G' (r + D z)) / D = (g' + G' r) / D + G' z` (`ediv_numer_add_smul`).
* For an `AffineBox`, `boxResidues P` is `𝓡`; the test of the box is the residue condition plus
  nonnegativity (`test_iff`), and a box without admissible residue has no valid tuple
  (`validTuples_eq_empty`). `scale` multiplies numerators and denominator by a positive constant
  without changing the box (`toBox_scale`), so finitely many boxes can share one denominator.
* For a recovery over `ℚ` of an integer system `G x = g`, `recResidues P g` is `𝓡` for the
  denominators of `Recovery.den`. An integer solution with free coordinates `y` exists exactly when
  `y mod D ∈ 𝓡` (`exists_solution_iff`), the system has an integer solution exactly when `𝓡` is
  nonempty (`recResidues_nonempty_iff`), and every point of the fiber reduces into `𝓡`
  (`reduce_mem_of_mem_fiber`).

The decision procedure is the finite filter defining `residues`; its bit cost is not treated here.
-/

@[expose] public section

open Matrix

namespace LinearFiber

namespace Residue

/-! ## Residues of integer vectors -/

section Reduce

variable {n : ℕ}

/-- The residues `y mod D ∈ {0, …, D-1}` of an integer vector, as naturals. -/
def reduce (D : ℕ) (y : Fin n → ℤ) : Fin n → ℕ := fun j => (y j % (D : ℤ)).toNat

/-- The quotients `⌊y / D⌋` of an integer vector. -/
def quot (D : ℕ) (y : Fin n → ℤ) : Fin n → ℤ := fun j => y j / (D : ℤ)

variable {D : ℕ}

theorem cast_reduce (hD : 0 < D) (y : Fin n → ℤ) (j : Fin n) :
    ((reduce D y j : ℕ) : ℤ) = y j % (D : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hD.ne'))

theorem reduce_lt (hD : 0 < D) (y : Fin n → ℤ) (j : Fin n) : reduce D y j < D := by
  have h := cast_reduce hD y j
  have := Int.emod_lt_of_pos (y j) (by exact_mod_cast hD : (0 : ℤ) < D)
  omega

/-- `y = r + D z` with `r = reduce D y` and `z = quot D y`. -/
theorem eq_reduce_add_quot (hD : 0 < D) (y : Fin n → ℤ) :
    y = (fun j => (reduce D y j : ℤ)) + (D : ℤ) • quot D y := by
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cast_reduce hD, quot]
  exact (Int.emod_add_mul_ediv _ _).symm

/-- On natural vectors `reduce` is the coordinatewise `% D`. -/
theorem reduce_natCast (y : Fin n → ℕ) : reduce D (fun j => (y j : ℤ)) = fun j => y j % D := by
  funext j
  simp only [reduce]
  rw [← Int.natCast_mod, Int.toNat_natCast]

theorem reduce_of_lt {r : Fin n → ℕ} (hr : ∀ j, r j < D) :
    reduce D (fun j => (r j : ℤ)) = r := by
  rw [reduce_natCast]
  funext j
  exact Nat.mod_eq_of_lt (hr j)

theorem reduce_add_smul (y z : Fin n → ℤ) : reduce D (y + (D : ℤ) • z) = reduce D y := by
  funext j
  simp only [reduce, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.add_mul_emod_self_left]

/-- Uniqueness of the decomposition `y = r + D z`. -/
theorem reduce_eq_of_eq_add_smul {y z : Fin n → ℤ} {r : Fin n → ℕ}
    (hr : ∀ j, r j < D) (h : y = (fun j => (r j : ℤ)) + (D : ℤ) • z) : reduce D y = r := by
  rw [h, reduce_add_smul, reduce_of_lt hr]

/-- Two integer vectors have the same reduction iff they are congruent modulo `D`. -/
theorem reduce_eq_reduce_iff (hD : 0 < D) {y y' : Fin n → ℤ} :
    reduce D y = reduce D y' ↔ ∀ j, y j ≡ y' j [ZMOD D] := by
  constructor
  · intro h j
    have := congrArg (fun r : Fin n → ℕ => (r j : ℤ)) h
    simp only [cast_reduce hD] at this
    exact this
  · intro h
    funext j
    simp only [reduce]
    rw [show y j % (D : ℤ) = y' j % (D : ℤ) from h j]

end Reduce

/-! ## Admissible residues of an affine numerator -/

section Admissible

variable {m d : ℕ} (D : ℕ) (off : Fin m → ℤ) (lin : Matrix (Fin m) (Fin d) ℤ)

/-- Every numerator `g' + G' y` is divisible by `D`. -/
def Admissible (y : Fin d → ℤ) : Prop := ∀ i, (D : ℤ) ∣ off i + (lin *ᵥ y) i

instance (y : Fin d → ℤ) : Decidable (Admissible D off lin y) := by
  unfold Admissible; infer_instance

/-- The admissible residue vectors `𝓡 = {r ∈ {0, …, D-1}^d : g' + G' r ≡ 0 (mod D)}`. -/
def residues : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range D).filter
    fun r => Admissible D off lin fun j => (r j : ℤ)

variable {D off lin}

theorem mem_residues {r : Fin d → ℕ} :
    r ∈ residues D off lin ↔ (∀ j, r j < D) ∧ Admissible D off lin fun j => (r j : ℤ) := by
  simp [residues]

theorem lt_of_mem_residues {r : Fin d → ℕ} (h : r ∈ residues D off lin) (j : Fin d) : r j < D :=
  (mem_residues.1 h).1 j

/-- At most `D ^ d` residue vectors are inspected. -/
theorem card_residues_le : (residues D off lin).card ≤ D ^ d := by
  refine (Finset.card_filter_le _ _).trans ?_
  simp

theorem admissible_iff_zmod {y : Fin d → ℤ} :
    Admissible D off lin y ↔ ∀ i, ((off i + (lin *ᵥ y) i : ℤ) : ZMod D) = 0 := by
  simp only [Admissible, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Admissibility depends only on the residue class of `y`. -/
theorem admissible_add_smul {y : Fin d → ℤ} (z : Fin d → ℤ) :
    Admissible D off lin (y + (D : ℤ) • z) ↔ Admissible D off lin y := by
  refine forall_congr' fun i => ?_
  rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← add_assoc]
  exact dvd_add_left (dvd_mul_right _ _)

/-- **Lemma res.** An integral `y` gives numerators divisible by `D` exactly when its residue
vector is admissible. -/
theorem admissible_iff_mem (hD : 0 < D) {y : Fin d → ℤ} :
    Admissible D off lin y ↔ reduce D y ∈ residues D off lin := by
  rw [mem_residues]
  conv_lhs => rw [eq_reduce_add_quot hD y, admissible_add_smul]
  exact ⟨fun h => ⟨reduce_lt hD y, h⟩, fun h => h.2⟩

theorem admissible_natCast_iff_mem (hD : 0 < D) {y : Fin d → ℕ} :
    Admissible D off lin (fun j => (y j : ℤ)) ↔ (fun j => y j % D) ∈ residues D off lin := by
  rw [admissible_iff_mem hD, reduce_natCast]

/-- The integer quotient splits along `y = r + D z`, for every `r`. -/
theorem ediv_numer_add_smul (hD : 0 < D) (r z : Fin d → ℤ) (i : Fin m) :
    (off i + (lin *ᵥ (r + (D : ℤ) • z)) i) / D = (off i + (lin *ᵥ r) i) / D + (lin *ᵥ z) i := by
  rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← add_assoc]
  exact Int.add_mul_ediv_left _ _ (by exact_mod_cast hD.ne')

/-- The rational point splits as `(g' + G' r) / D + G' z`. -/
theorem div_numer_add_smul (hD : 0 < D) (r z : Fin d → ℤ) (i : Fin m) :
    ((off i + (lin *ᵥ (r + (D : ℤ) • z)) i : ℤ) : ℚ) / D =
      ((off i + (lin *ᵥ r) i : ℤ) : ℚ) / D + ((lin *ᵥ z) i : ℤ) := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- An integer `n` divided by `D > 0` is an integer exactly when `D ∣ n`. -/
theorem exists_int_div_iff (hD : 0 < D) (n : ℤ) : (∃ c : ℤ, (n : ℚ) / D = c) ↔ (D : ℤ) ∣ n := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have : (n : ℚ) = D * c := by rw [← hc]; field_simp
    exact_mod_cast this
  · rintro ⟨c, rfl⟩
    exact ⟨c, by push_cast; field_simp⟩

/-- **Lemma res**, rational form: the point `(g' + G' y) / D` is integral exactly when
`y mod D ∈ 𝓡`. -/
theorem exists_int_iff_mem (hD : 0 < D) {y : Fin d → ℤ} :
    (∃ x : Fin m → ℤ, ∀ i, ((off i + (lin *ᵥ y) i : ℤ) : ℚ) / D = x i) ↔
      reduce D y ∈ residues D off lin := by
  rw [← admissible_iff_mem hD]
  constructor
  · rintro ⟨x, hx⟩ i
    exact (exists_int_div_iff hD _).1 ⟨x i, hx i⟩
  · intro h
    choose x hx using fun i => (exists_int_div_iff hD _).2 (h i)
    exact ⟨x, hx⟩

/-- Changing `g'` and `G'` modulo `D` does not change `𝓡`. -/
theorem residues_congr {off' : Fin m → ℤ} {lin' : Matrix (Fin m) (Fin d) ℤ}
    (hoff : ∀ i, off i ≡ off' i [ZMOD D]) (hlin : ∀ i j, lin i j ≡ lin' i j [ZMOD D]) :
    residues D off lin = residues D off' lin' := by
  have h : ∀ y, Admissible D off lin y ↔ Admissible D off' lin' y := by
    intro y
    simp only [admissible_iff_zmod, mulVec, dotProduct, Int.cast_add, Int.cast_sum, Int.cast_mul,
      (ZMod.intCast_eq_intCast_iff _ _ _).2 (hoff _),
      (ZMod.intCast_eq_intCast_iff _ _ _).2 (hlin _ _)]
  ext r
  simp only [mem_residues, h]

/-- `𝓡` is a fixed table indexed by the key `g' mod D ∈ {0, …, D-1}^m`. -/
theorem residues_reduce (hD : 0 < D) :
    residues D (fun i => (reduce D off i : ℤ)) lin = residues D off lin := by
  refine residues_congr (fun i => ?_) fun _ _ => Int.ModEq.refl _
  rw [cast_reduce hD]
  exact Int.emod_emod_of_dvd _ (dvd_refl _)

/-- A modulus of one gives just the all-zero residue vector. -/
theorem residues_one : residues 1 off lin = {0} := by
  ext r
  simp only [mem_residues, Finset.mem_singleton, Nat.lt_one_iff, Admissible, Nat.cast_one,
    one_dvd, implies_true, and_true]
  exact ⟨fun h => funext h, fun h j => congrFun h j⟩

/-- No free coordinates: `𝓡` is the empty tuple if `D ∣ g'`, and empty otherwise. -/
theorem residues_dim_zero (lin : Matrix (Fin m) (Fin 0) ℤ) :
    residues D off lin = if ∀ i, (D : ℤ) ∣ off i then Finset.univ else ∅ := by
  ext r
  have : lin *ᵥ (fun j => (r j : ℤ)) = 0 := by funext i; simp [mulVec, dotProduct]
  by_cases h : ∀ i, (D : ℤ) ∣ off i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    simp only [Finset.mem_univ, iff_true, mem_residues, Admissible, this,
      Pi.zero_apply, add_zero]
    exact ⟨fun j => j.elim0, h⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp only [Finset.notMem_empty, iff_false, mem_residues, Admissible, this,
      Pi.zero_apply, add_zero]
    exact fun h' => h h'.2

end Admissible

/-! ## Affine boxes -/

section Box

variable {m : ℕ} (P : AffineBox m)

/-- The admissible residues of an affine box. -/
def boxResidues : Finset (Fin P.dim → ℕ) := residues P.den P.offset P.linear

variable {P}

/-- The test of the box: admissible residue and nonnegative numerators. -/
theorem test_iff {y : Fin P.dim → ℕ} :
    P.test y = true ↔ (fun j => y j % P.den) ∈ boxResidues P ∧ ∀ i, 0 ≤ P.numer y i := by
  rw [boxResidues, ← admissible_natCast_iff_mem P.den_pos]
  simp only [AffineBox.test, decide_eq_true_eq, Admissible, forall_and]
  rfl

/-- **Lemma res** for a box: the recovered point is integral exactly when `y mod D ∈ 𝓡`. -/
theorem exists_int_recover_iff {y : Fin P.dim → ℕ} :
    (∃ x : Fin m → ℤ, ∀ i, P.recover y i = x i) ↔ (fun j => y j % P.den) ∈ boxResidues P := by
  rw [boxResidues, ← reduce_natCast, ← exists_int_iff_mem P.den_pos]
  rfl

theorem mem_validTuples_iff {y : Fin P.dim → ℕ} :
    y ∈ P.toBox.validTuples ↔
      (∀ j, y j < P.width j) ∧ (fun j => y j % P.den) ∈ boxResidues P ∧
        ∀ i, 0 ≤ P.numer y i := by
  exact Box.mem_validTuples.trans (and_congr Box.mem_tuples test_iff)

/-- A box without admissible residue has no valid tuple and can be discarded. -/
theorem validTuples_eq_empty (h : boxResidues P = ∅) : P.toBox.validTuples = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
  have := (mem_validTuples_iff.1 hy).2.1
  rw [h] at this
  exact Finset.notMem_empty _ this

theorem image_eq_empty (h : boxResidues P = ∅) : P.toBox.image = ∅ := by
  rw [Box.image, validTuples_eq_empty h, Finset.coe_empty, Set.image_empty]

/-- Multiply numerators and denominator by `c > 0`. -/
def scale (P : AffineBox m) (c : ℕ) (hc : 0 < c) : AffineBox m where
  dim := P.dim
  width := P.width
  width_pos := P.width_pos
  den := c * P.den
  den_pos := Nat.mul_pos hc P.den_pos
  offset := (c : ℤ) • P.offset
  linear := (c : ℤ) • P.linear

variable {c : ℕ} {hc : 0 < c}

theorem numer_scale (y : Fin P.dim → ℕ) : (scale P c hc).numer y = (c : ℤ) • P.numer y := by
  funext i
  simp [AffineBox.numer, scale, mulVec, dotProduct, Finset.mul_sum, mul_add, mul_assoc]
  rfl

theorem recover_scale (y : Fin P.dim → ℕ) : (scale P c hc).recover y = P.recover y := by
  funext i
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  simp only [AffineBox.recover, numer_scale, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast]
  change (c : ℚ) * _ / ((c * P.den : ℕ) : ℚ) = _
  rw [Nat.cast_mul, mul_div_mul_left _ _ hc']

theorem test_scale (y : Fin P.dim → ℕ) : (scale P c hc).test y = P.test y := by
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  simp only [AffineBox.test, numer_scale, Pi.smul_apply, smul_eq_mul]
  change decide (∀ i, ((c * P.den : ℕ) : ℤ) ∣ _ ∧ _) = _
  simp only [Nat.cast_mul, mul_dvd_mul_iff_left hc'.ne', mul_nonneg_iff_of_pos_left hc']

theorem out_scale (y : Fin P.dim → ℕ) : (scale P c hc).out y = P.out y := by
  funext i
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  simp only [AffineBox.out, numer_scale, Pi.smul_apply, smul_eq_mul]
  change ((c : ℤ) * _ / ((c * P.den : ℕ) : ℤ)).toNat = _
  rw [Nat.cast_mul, Int.mul_ediv_mul_of_pos _ _ hc']

/-- Scaling does not change the underlying box. -/
theorem toBox_scale : (scale P c hc).toBox = P.toBox := by
  have ht : (scale P c hc).test = P.test := funext fun y => test_scale (P := P) y
  have ho : (scale P c hc).out = P.out := funext fun y => out_scale (P := P) y
  simp only [AffineBox.toBox, ht, ho]
  rfl

end Box

/-! ## Recoveries of integer systems -/

section Recovery

open LinearFiber.Order

variable {k m d : ℕ} {G : Matrix (Fin k) (Fin m) ℤ} {sel : Fin d → Fin m}
  (P : Recovery (G.map (Int.cast : ℤ → ℚ)) sel)

/-- The admissible residues of a recovery at the right-hand side `g`, for the cleared
denominators `D U g + D C y`. -/
def recResidues (g : Fin k → ℤ) : Finset (Fin d → ℕ) :=
  residues P.den (P.baseNum *ᵥ g) P.coefNum

variable {P}

theorem boxResidues_affineBox {g : Fin k → ℤ} {w : Fin d → ℕ} {hw : ∀ t, 0 < w t} :
    boxResidues (P.affineBox g w hw) = recResidues P g := rfl

/-- The cleared numerators are `D (U g + C y)`. -/
theorem cast_numer (g : Fin k → ℤ) (y : Fin d → ℤ) (i : Fin m) :
    (((P.baseNum *ᵥ g) i + (P.coefNum *ᵥ y) i : ℤ) : ℚ) =
      P.den * P.point (fun j => (g j : ℚ)) (fun t => (y t : ℚ)) i := by
  have h1 := congrFun (cast_mulVec P.baseNum g) i
  have h2 := congrFun (cast_mulVec P.coefNum y) i
  rw [Int.cast_add, h1, h2, Recovery.map_baseNum, Recovery.map_coefNum, smul_mulVec, smul_mulVec]
  simp only [Recovery.point, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]

/-- **Lemma res** for a recovery: `U g + C y` is integral exactly when `y mod D ∈ 𝓡`. -/
theorem exists_int_point_iff (g : Fin k → ℤ) (y : Fin d → ℤ) :
    (∃ x : Fin m → ℤ, ∀ i, P.point (fun j => (g j : ℚ)) (fun t => (y t : ℚ)) i = x i) ↔
      reduce P.den y ∈ recResidues P g := by
  have hD : (P.den : ℚ) ≠ 0 := by exact_mod_cast P.den_pos.ne'
  have h : ∀ i, P.point (fun j => (g j : ℚ)) (fun t => (y t : ℚ)) i =
      (((P.baseNum *ᵥ g) i + (P.coefNum *ᵥ y) i : ℤ) : ℚ) / P.den := by
    intro i
    rw [cast_numer]
    field_simp
  simp only [h]
  exact exists_int_iff_mem P.den_pos

/-- An integer solution of `G x = g` with free coordinates `y` exists exactly when
`y mod D ∈ 𝓡` (for a right-hand side consistent over `ℚ`). -/
theorem exists_solution_iff {g : Fin k → ℤ}
    (hg : ∃ x : Fin m → ℚ, G.map (Int.cast : ℤ → ℚ) *ᵥ x = fun j => (g j : ℚ))
    (y : Fin d → ℤ) :
    (∃ x : Fin m → ℤ, G *ᵥ x = g ∧ x ∘ sel = y) ↔ reduce P.den y ∈ recResidues P g := by
  rw [← exists_int_point_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, fun i => ?_⟩
    have hxq : G.map (Int.cast : ℤ → ℚ) *ᵥ (fun i => (x i : ℚ)) = fun j => (g j : ℚ) := by
      rw [← cast_mulVec, hx]
    have := congrFun (P.eq_point fun i => (x i : ℚ)) i
    rw [hxq] at this
    exact this.symm
  · rintro ⟨x, hx⟩
    have hx' : (fun i => (x i : ℚ)) = P.point (fun j => (g j : ℚ)) (fun t => (y t : ℚ)) :=
      funext fun i => (hx i).symm
    refine ⟨x, ?_, ?_⟩
    · funext j
      have h1 := congrFun (cast_mulVec G x) j
      rw [hx', P.mulVec_point hg] at h1
      have h1' : ((G *ᵥ x) j : ℚ) = g j := h1
      exact_mod_cast h1'
    · funext t
      have h2 := congrFun (P.point_comp hg fun t => (y t : ℚ)) t
      rw [← hx'] at h2
      have h2' : (x (sel t) : ℚ) = y t := h2
      exact_mod_cast h2'

/-- The system `G x = g` has an integer solution exactly when `𝓡` is nonempty. -/
theorem recResidues_nonempty_iff {g : Fin k → ℤ}
    (hg : ∃ x : Fin m → ℚ, G.map (Int.cast : ℤ → ℚ) *ᵥ x = fun j => (g j : ℚ)) :
    (recResidues P g).Nonempty ↔ ∃ x : Fin m → ℤ, G *ᵥ x = g := by
  constructor
  · rintro ⟨r, hr⟩
    have : reduce P.den (fun t => (r t : ℤ)) ∈ recResidues P g := by
      rwa [reduce_of_lt (lt_of_mem_residues hr)]
    obtain ⟨x, hx, -⟩ := (exists_solution_iff hg _).2 this
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, (exists_solution_iff hg (x ∘ sel)).1 ⟨x, hx, rfl⟩⟩

/-- Every point of the fiber reduces to an admissible residue (necessity in Lemma fraction). -/
theorem reduce_mem_of_mem_fiber {g : Fin k → ℤ} {x : Fin m → ℕ} (hx : x ∈ fiber G g) :
    (fun t => x (sel t) % P.den) ∈ recResidues P g := by
  have hx' : G *ᵥ (fun i => (x i : ℤ)) = g := hx
  have hg : ∃ x : Fin m → ℚ, G.map (Int.cast : ℤ → ℚ) *ᵥ x = fun j => (g j : ℚ) :=
    ⟨fun i => (x i : ℚ), by rw [← hx']; exact (cast_mulVec G _).symm.trans (by simp)⟩
  have := (exists_solution_iff (P := P) hg fun t => (x (sel t) : ℤ)).1 ⟨_, hx', rfl⟩
  rwa [reduce_natCast] at this

theorem fiber_eq_empty {g : Fin k → ℤ} (h : recResidues P g = ∅) : fiber G g = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have := reduce_mem_of_mem_fiber (P := P) hx
  rw [h] at this
  exact Finset.notMem_empty _ this

end Recovery

/-! ## Boundary examples -/

section Examples

/-- A modulus of one: only the zero residue, whatever the numerators. -/
example : residues 1 ![5, -7] !![2, 3; -1, 4] = {0} := residues_one

/-- No free coordinates: the empty tuple is admissible iff `D` divides the offsets. -/
example : residues 3 ![3, -6] (0 : Matrix (Fin 2) (Fin 0) ℤ) = Finset.univ := by decide
example : residues 3 ![3, 1] (0 : Matrix (Fin 2) (Fin 0) ℤ) = ∅ := by decide

/-- No coordinates at all: the empty tuple is always admissible. -/
example : residues 4 ![] (0 : Matrix (Fin 0) (Fin 0) ℤ) = Finset.univ := by decide

/-- `2 x₁ + 3 x₂ = 17` with `y = x₂`, `x₁ = (17 - 3 y) / 2` (the box `ex17` of the core
module): exactly the odd `y` are admissible. -/
example : boxResidues ex17 = {![1]} := by decide
example : (fun _ : Fin ex17.dim => 7 % ex17.den) ∈ boxResidues ex17 := by decide
example : ex17.test ![7] = false := by decide  -- admissible, but `x₁ < 0`

/-- The fiber `2 x₁ = 3 x₂`, `x₁ + x₂ + x₃ = N` of the appendix with `y = x₂`:
`x = (3 y, 2 y, 2 N - 5 y) / 2`. Only even `y` are admissible, for every `N`. -/
example (N : ℤ) : residues 2 ![0, 0, 2 * N] !![3; 2; -5] = {![0]} := by
  have h : residues 2 ![0, 0, 2 * N] !![3; 2; -5] = residues 2 ![0, 0, 0] !![3; 2; -5] :=
    residues_congr (fun i => by fin_cases i <;> simp [Int.ModEq]) fun _ _ => Int.ModEq.refl _
  rw [h]
  decide

/-- Two free coordinates modulo `3`: `x = (1 + y₁ + 2 y₂) / 3`, admissible iff
`y₁ + 2 y₂ ≡ 2 (mod 3)`, three of the nine residues. -/
example : residues 3 ![1] !![1, 2] = {![0, 1], ![1, 2], ![2, 0]} := by decide
example : (residues 3 ![1] !![1, 2]).card = 3 := by decide

/-- A congruence without solutions: `x = (1 + 2 y) / 2` has no admissible residue, so the box
is discarded. -/
example : residues 2 ![1] !![2] = ∅ := by decide

end Examples

end Residue

end LinearFiber
