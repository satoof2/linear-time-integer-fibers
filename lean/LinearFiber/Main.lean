module

public import LinearFiber.Bounded
public import LinearFiber.Witness
public import LinearFiber.Cone

/-!
# The theorem on a fixed integer matrix

Composition of the classification for an arbitrary right-hand side `b` of a fixed matrix `A`.

* The cone `{v ≥ 0 : A v = 0}` is tested once, before any input is read (`Cone.fiberTrivial A`).
* **Trivial cone.** Every relaxation `relax A b` is bounded (`Cone.isBounded_relax`), so the
  bounded standard-form procedure (`Bounded.PreparedFamily A`) classifies and samples.
* **Nontrivial cone.** Feasibility is tested on the bounded auxiliary system
  `A x = b, x + s = B` (`auxMat`, `auxRhs`) with any `B ≥ B(b) = c_A (1 + ‖b‖₁)` from the
  witness bound (`Witness.witnessBound`). Its relaxation is bounded for every `b`
  (`isBounded_relax_auxMat`) and its fiber is nonempty exactly when `fiber A b` is
  (`auxFiber_nonempty_iff`). An empty answer is final; otherwise the fiber is infinite, the
  points `x + t • Cone.fiberDirection A` being distinct (`Cone.fiber_infinite_iff`).
* The right-hand side of the auxiliary system has length `O_A(L)` (`inputLen_auxRhs_le`).

The deterministic phase is one fixed bit program per matrix (`mainExec_runs`): on a trivial cone
the program `Bounded.stdProg A` of the bounded standard form, whose output tape `Bounded.stdOut A b`
is the tape read by every trial, on a nontrivial cone `auxProg A`, which
writes `B = pow2Bound A b` with a fixed affine pass and runs the preparation program of
`auxMat A`. `mainExec A` is the resulting algorithm and `fiberStatement_mainExec` proves the full
statement `FiberStatement A (mainExec A)` for every right-hand side.

On a nontrivial cone the input is read in the layout `inputTape A b` of the auxiliary system:
`b`, the length marker `2^L` on the slack tracks, and `padConst A * L` cells. The fixed-width
stages cannot add a number of cells depending on `L`, so the padding and the marker are part of the
fixed input encoding (length `O_A(L)`). On a trivial cone the input is `Bounded.prepInput A b`.
-/

@[expose] public section

open Matrix Set MeasureTheory
open scoped ENNReal

namespace LinearFiber.Main

variable {k m : ℕ}

/-! ## The auxiliary bounded system -/

/-- The matrix `[[A, 0], [1, 1]]` of the system `A x = b, x + s = B`. The columns of `x` come
first, those of the slacks `s` second. -/
def auxMat (A : Matrix (Fin k) (Fin m) ℤ) : Matrix (Fin (k + m)) (Fin (m + m)) ℤ :=
  Matrix.of (Fin.append (fun r => Fin.append (A r) 0)
    (fun r => Fin.append ((1 : Matrix (Fin m) (Fin m) ℤ) r) ((1 : Matrix (Fin m) (Fin m) ℤ) r)))

/-- The right-hand side `(b, B, …, B)` of the auxiliary system. -/
def auxRhs (b : Fin k → ℤ) (B : ℕ) : Fin (k + m) → ℤ := Fin.append b fun _ => (B : ℤ)

theorem append_eq_append_iff {α : Type*} {a a' : Fin k → α} {c c' : Fin m → α} :
    Fin.append a c = Fin.append a' c' ↔ a = a' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨funext fun i => by simpa using congrFun h (Fin.castAdd m i),
      funext fun i => by simpa using congrFun h (Fin.natAdd k i)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `auxMat A` acting on `(x, s)` over any commutative ring. -/
theorem auxMat_map_mulVec {R : Type*} [CommRing R] (A : Matrix (Fin k) (Fin m) ℤ)
    (v : Fin (m + m) → R) :
    (auxMat A).map (Int.cast : ℤ → R) *ᵥ v =
      Fin.append (A.map (Int.cast : ℤ → R) *ᵥ fun j => v (Fin.castAdd m j))
        (fun j => v (Fin.castAdd m j) + v (Fin.natAdd m j)) := by
  funext i
  refine Fin.addCases (fun r => ?_) (fun r => ?_) i
  · simp only [mulVec, dotProduct, Fin.sum_univ_add, auxMat, Matrix.map_apply, Matrix.of_apply,
      Fin.append_left, Fin.append_right, Pi.zero_apply, Int.cast_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
  · simp only [mulVec, dotProduct, Fin.sum_univ_add, auxMat, Matrix.map_apply, Matrix.of_apply,
      Fin.append_left, Fin.append_right, Matrix.one_apply, Int.cast_ite, Int.cast_one,
      Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem auxMat_mulVec (A : Matrix (Fin k) (Fin m) ℤ) (v : Fin (m + m) → ℤ) :
    auxMat A *ᵥ v =
      Fin.append (A *ᵥ fun j => v (Fin.castAdd m j))
        (fun j => v (Fin.castAdd m j) + v (Fin.natAdd m j)) := by
  funext i
  refine Fin.addCases (fun r => ?_) (fun r => ?_) i
  · simp only [mulVec, dotProduct, Fin.sum_univ_add, auxMat, Matrix.of_apply,
      Fin.append_left, Fin.append_right, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  · simp only [mulVec, dotProduct, Fin.sum_univ_add, auxMat, Matrix.of_apply,
      Fin.append_left, Fin.append_right, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A point of the auxiliary fiber is a point `x` of `fiber A b` together with slacks
`s = B - x`. -/
theorem mem_auxFiber {A : Matrix (Fin k) (Fin m) ℤ} {b : Fin k → ℤ} {B : ℕ}
    {y : Fin (m + m) → ℕ} :
    y ∈ fiber (auxMat A) (auxRhs b B) ↔
      (fun j => y (Fin.castAdd m j)) ∈ fiber A b ∧
        ∀ j, y (Fin.castAdd m j) + y (Fin.natAdd m j) = B := by
  rw [mem_fiber, auxMat_mulVec, auxRhs, append_eq_append_iff, mem_fiber]
  refine and_congr Iff.rfl ⟨fun h j => ?_, fun h => funext fun j => ?_⟩
  · have hj : (y (Fin.castAdd m j) : ℤ) + y (Fin.natAdd m j) = B := congrFun h j
    omega
  · show (y (Fin.castAdd m j) : ℤ) + y (Fin.natAdd m j) = B
    exact_mod_cast h j

/-- The auxiliary fiber is nonempty exactly when `fiber A b` meets the box `[0, B]^m`. -/
theorem auxFiber_nonempty_iff_exists_le {A : Matrix (Fin k) (Fin m) ℤ} {b : Fin k → ℤ}
    {B : ℕ} :
    (fiber (auxMat A) (auxRhs b B)).Nonempty ↔ ∃ z ∈ fiber A b, ∀ i, z i ≤ B := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨hz, hs⟩ := mem_auxFiber.1 hy
    exact ⟨_, hz, fun i => by have := hs i; omega⟩
  · rintro ⟨z, hz, hle⟩
    refine ⟨Fin.append z fun j => B - z j, mem_auxFiber.2 ⟨by simpa using hz, fun j => ?_⟩⟩
    simp only [Fin.append_left, Fin.append_right]
    have := hle j
    omega

/-- With `B ≥ B(b)`, the auxiliary fiber is nonempty exactly when `fiber A b` is. -/
theorem auxFiber_nonempty_iff {A : Matrix (Fin k) (Fin m) ℤ} {b : Fin k → ℤ} {B : ℕ}
    (hB : Witness.witnessBound A b ≤ B) :
    (fiber (auxMat A) (auxRhs b B)).Nonempty ↔ (fiber A b).Nonempty := by
  rw [auxFiber_nonempty_iff_exists_le]
  constructor
  · rintro ⟨z, hz, _⟩
    exact ⟨z, hz⟩
  · intro hne
    obtain ⟨z, hz, hle⟩ := Witness.fiber_nonempty_iff.1 hne
    exact ⟨z, hz, fun i => (hle i).trans hB⟩

/-- The relaxation of the auxiliary system is bounded for every right-hand side: each coordinate
lies in `[0, B]`. -/
theorem isBounded_relax_auxMat (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) (B : ℕ) :
    Bornology.IsBounded (relax (auxMat A) (auxRhs b B)) := by
  refine isBounded_iff_forall_norm_le.2 ⟨B, fun x hx => ?_⟩
  obtain ⟨heq, hnn⟩ := mem_relax.1 hx
  rw [auxMat_map_mulVec] at heq
  have hs : ∀ j, x (Fin.castAdd m j) + x (Fin.natAdd m j) = B := fun j => by
    have h := congrFun heq (Fin.natAdd k j)
    simp only [Fin.append_right, auxRhs, Int.cast_natCast] at h
    exact h
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg B)).2 fun j => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hnn j)]
  induction j using Fin.addCases with
  | left c => have := hs c; have := hnn (Fin.natAdd m c); linarith
  | right c => have := hs c; have := hnn (Fin.castAdd m c); linarith

/-! ## Length of the auxiliary right-hand side -/

theorem intLen_natCast (B : ℕ) : intLen (B : ℤ) = 1 + B.size := by
  simp [intLen]

theorem inputLen_auxRhs (b : Fin k → ℤ) (B : ℕ) :
    inputLen (auxRhs (m := m) b B) + 1 = inputLen b + (1 + m * intLen (B : ℤ)) := by
  rw [auxRhs, inputLen_append]
  simp [inputLen, Finset.sum_const]

/-- If `B` has length `O(L)`, so has the auxiliary right-hand side. -/
theorem inputLen_auxRhs_le {b : Fin k → ℤ} {B c : ℕ}
    (hB : intLen (B : ℤ) ≤ c * inputLen b) :
    inputLen (auxRhs (m := m) b B) ≤ (1 + m * c) * inputLen b := by
  have h := inputLen_auxRhs (m := m) b B
  have hm : m * intLen (B : ℤ) ≤ m * (c * inputLen b) := Nat.mul_le_mul_left m hB
  have : (1 + m * c) * inputLen b = inputLen b + m * (c * inputLen b) := by ring
  omega

/-- The witness bound `B(b) = c_A (1 + ‖b‖₁)` has `O_A(L)` bits. -/
theorem intLen_witnessBound_le (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) :
    intLen (Witness.witnessBound A b : ℤ) ≤
      (2 + (Witness.witnessConst A).size) * inputLen b := by
  rw [intLen_natCast]
  have hs : (Witness.witnessBound A b).size ≤ (Witness.witnessConst A).size + inputLen b :=
    Nat.size_le.2 (Witness.witnessBound_lt_two_pow A b)
  have h1 := one_le_inputLen b
  nlinarith

/-! ## The bound `2^(size c_A + L) - 1` -/

/-- The bound `2^(size c_A + L) - 1 ≥ B(b)`. It has exactly `size c_A + L` bits, so the auxiliary
right-hand side has a length affine in `L` (`inputLen_auxRhs_pow2Bound`). -/
def pow2Bound (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) : ℕ :=
  2 ^ ((Witness.witnessConst A).size + inputLen b) - 1

theorem witnessBound_le_pow2Bound (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) :
    Witness.witnessBound A b ≤ pow2Bound A b := by
  have := Witness.witnessBound_lt_two_pow A b
  unfold pow2Bound
  omega

theorem size_two_pow_sub_one {s : ℕ} (hs : 1 ≤ s) : (2 ^ s - 1).size = s := by
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  refine le_antisymm (Nat.size_le.2 (by omega)) ?_
  have h2 : 2 ^ (s - 1) ≤ 2 ^ s - 1 := by
    have : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
    have : 1 ≤ 2 ^ (s - 1) := Nat.one_le_two_pow
    omega
  have := Nat.lt_size.2 h2
  omega

theorem intLen_pow2Bound (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) :
    intLen (pow2Bound A b : ℤ) = 1 + (Witness.witnessConst A).size + inputLen b := by
  rw [intLen_natCast, pow2Bound, size_two_pow_sub_one (by have := one_le_inputLen b; omega)]
  omega

/-- With `B = pow2Bound A b` the auxiliary right-hand side has length
`L + m (1 + size c_A + L)`. -/
theorem inputLen_auxRhs_pow2Bound (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) :
    inputLen (auxRhs (m := m) b (pow2Bound A b)) =
      inputLen b + m * (1 + (Witness.witnessConst A).size + inputLen b) := by
  have h := inputLen_auxRhs (m := m) b (pow2Bound A b)
  rw [intLen_pow2Bound] at h
  omega

/-! ## The bit program on a nontrivial cone

The input `b` is given in the track layout of the auxiliary system (`inputTape`): `b` on the first
`k` right-hand-side tracks, the length marker `2^L` on the `m` slack tracks, and
`padConst A * L` cells. A fixed affine pass per slack track replaces `2^L` by
`2^(size c_A) * 2^L - 1 = pow2Bound A b` (`slackStages`), and the preparation stage of the bounded
standard form for `auxMat A` follows (`auxStage`). Its register bit is the emptiness test of
`fiber A b` (`auxStage_bit`). -/

section Program

open Cost Arithmetic Prepare

variable (A : Matrix (Fin k) (Fin m) ℤ)

/-- The track of the `r`-th right-hand side in the layout of the auxiliary system. -/
noncomputable def rhsTrack (r : Fin (k + m)) : Fin (W (auxMat A)) :=
  trackIdx (Track.rhs r : Track (k + m) (m + m) (Branches.kernelDim (auxMat A))
    (Partition.maxBoxCount (auxMat A)))

theorem rhsTrack_ne_zero (r : Fin (k + m)) : rhsTrack A r ≠ 0 :=
  trackIdx_ne_zero (by simp)

theorem rhsTrack_injective : Function.Injective (rhsTrack A) := fun a b h => by
  have := trackIdx_injective h
  simpa using this

/-- The track of the right-hand side `B` of the slack equation `x_j + s_j = B`. -/
noncomputable def slackTrack (j : Fin m) : Fin (W (auxMat A)) := rhsTrack A (Fin.natAdd k j)

theorem slackTrack_injective : Function.Injective (slackTrack A) := fun a b h => by
  have := congrArg Fin.val (rhsTrack_injective A h)
  simp only [Fin.coe_natAdd] at this
  exact Fin.ext (by omega)

theorem rhsTrack_castAdd_ne_slackTrack (i : Fin k) (j : Fin m) :
    rhsTrack A (Fin.castAdd m i) ≠ slackTrack A j := fun h => by
  have := congrArg Fin.val (rhsTrack_injective A h)
  simp only [Fin.coe_castAdd, Fin.coe_natAdd] at this
  omega

theorem slackTrack_ne_zero (j : Fin m) : slackTrack A j ≠ 0 := rhsTrack_ne_zero A _

/-- Coefficients `2^(size c_A)` on the slack track `j`, zero elsewhere. -/
noncomputable def slackCoef (j : Fin m) : Fin (W (auxMat A)) → ℤ := fun t =>
  if t = slackTrack A j then 2 ^ (Witness.witnessConst A).size else 0

theorem sum_slackCoef (j : Fin m) (cs : List (Cell (W (auxMat A)))) :
    ∑ t, slackCoef A j t * num t cs =
      2 ^ (Witness.witnessConst A).size * num (slackTrack A j) cs := by
  simp [slackCoef, ite_mul, Finset.sum_ite_eq']

/-- Slack track `j` receives `2^(size c_A) * (its value) - 1`. -/
noncomputable def slackStage (j : Fin m) : Stage (W (auxMat A)) :=
  affineStage (slackCoef A j) (-1) (slackTrack A j) (slackTrack_ne_zero A j)

/-- All slack tracks, in order. -/
noncomputable def slackStages : Stage (W (auxMat A)) :=
  seqList ((List.finRange m).map (slackStage A))

/-- The whole deterministic stage on a nontrivial cone. -/
noncomputable def auxStage : Stage (W (auxMat A)) :=
  (slackStages A).seq (prepareStage (auxMat A))

/-- The fixed bit program on a nontrivial cone: scan the input, then run `auxStage A`. -/
noncomputable def auxProg : Prog :=
  .seq (.scan (.step .right)) (auxStage A).prog

/-- The fixed padding factor of the input layout. -/
noncomputable def padConst : ℕ :=
  3 + (Witness.witnessConst A).size + m * (2 + (Witness.witnessConst A).size) +
    headroom (auxMat A)

/-- Number of cells of the input layout. -/
noncomputable def padLen (b : Fin k → ℤ) : ℕ := padConst A * inputLen b

/-- The input `b` in the layout of the auxiliary system: `b` on the first `k` right-hand-side
tracks, the length marker `2^L` on the slack tracks, `padConst A * L` cells, zero elsewhere. -/
noncomputable def inputTape (b : Fin k → ℤ) : List (Cell (W (auxMat A))) :=
  initTape (k + m) (m + m) (Branches.kernelDim (auxMat A)) (Partition.maxBoxCount (auxMat A))
    (padLen A b) (auxRhs b (2 ^ inputLen b))

/-- The initial machine configuration on input `b`. -/
noncomputable def mainInput (b : Fin k → ℤ) : Tape := ⟨[], physR (inputTape A b), false⟩

/-- The exact bit time of `auxProg A` on input `b`. -/
noncomputable def auxTime (b : Fin k → ℤ) : ℕ :=
  2 * (W (auxMat A) * padLen A b) + 1 + (auxStage A).time (inputTape A b)

theorem slackList_spec (l : List (Fin m)) (hl : l.Nodup) {cs : List (Cell (W (auxMat A)))}
    (hm : Marked cs)
    (hR : ∀ j ∈ l, InRange cs.length
      (2 ^ (Witness.witnessConst A).size * num (slackTrack A j) cs - 1)) :
    ((seqList (l.map (slackStage A))).out cs).length = cs.length ∧
      (∀ t, (∀ j ∈ l, t ≠ slackTrack A j) →
        track t ((seqList (l.map (slackStage A))).out cs) = track t cs) ∧
      ∀ j ∈ l, num (slackTrack A j) ((seqList (l.map (slackStage A))).out cs) =
        2 ^ (Witness.witnessConst A).size * num (slackTrack A j) cs - 1 := by
  induction l generalizing cs with
  | nil => exact ⟨rfl, fun _ _ => rfl, by simp⟩
  | cons j l ih =>
    simp only [List.map_cons, seqList_cons_out]
    obtain ⟨hjl, hl'⟩ := List.nodup_cons.1 hl
    set cs₁ := (slackStage A j).out cs with hcs₁
    have hlen₁ : cs₁.length = cs.length := affineStage_length _ _ _ cs
    have htr₁ : ∀ t, t ≠ slackTrack A j → track t cs₁ = track t cs :=
      fun t ht => affineStage_track _ _ _ cs ht
    have hnum₁ : num (slackTrack A j) cs₁ =
        2 ^ (Witness.witnessConst A).size * num (slackTrack A j) cs - 1 := by
      have hRj := hR j List.mem_cons_self
      unfold InRange at hRj
      have h := affineStage_num (slackCoef A j) (-1) (slackTrack_ne_zero A j) cs
        (ne_nil_of_marked hm) (by rw [sum_slackCoef]; constructor <;> linarith [hRj.1, hRj.2])
      rw [sum_slackCoef] at h
      rw [hcs₁, slackStage, h]
      ring
    have hne : ∀ j' ∈ l, slackTrack A j' ≠ slackTrack A j := fun j' hj' h =>
      hjl (slackTrack_injective A h ▸ hj')
    have heq : ∀ j' ∈ l, num (slackTrack A j') cs₁ = num (slackTrack A j') cs :=
      fun j' hj' => by
      simp only [num, htr₁ _ (hne j' hj')]
    obtain ⟨ih1, ih2, ih3⟩ := ih hl' ((slackStage A j).marked cs hm) fun j' hj' => by
      rw [hlen₁, heq j' hj']
      exact hR j' (List.mem_cons_of_mem _ hj')
    refine ⟨ih1.trans hlen₁,
      fun t ht => (ih2 t fun j' hj' => ht j' (List.mem_cons_of_mem _ hj')).trans
        (htr₁ t (ht j List.mem_cons_self)), fun j' hj' => ?_⟩
    rcases List.mem_cons.1 hj' with rfl | hj'
    · have : track (slackTrack A j') ((seqList (l.map (slackStage A))).out cs₁) =
          track (slackTrack A j') cs₁ :=
        ih2 _ fun j'' hj'' h => hjl (slackTrack_injective A h ▸ hj'')
      rw [num, this, ← num, hnum₁]
    · rw [ih3 j' hj', heq j' hj']

theorem length_inputTape (b : Fin k → ℤ) : (inputTape A b).length = padLen A b :=
  length_initTape _ _ _ _ _ _

theorem marked_inputTape (b : Fin k → ℤ) : Marked (inputTape A b) := by
  have h1 := one_le_inputLen b
  have h2 : 1 ≤ padConst A := by unfold padConst; omega
  exact marked_initTape _ _ _ _ (Nat.mul_pos h2 h1) _

theorem padLen_ge (b : Fin k → ℤ) :
    (3 + (Witness.witnessConst A).size) * inputLen b ≤ padLen A b := by
  unfold padLen padConst
  exact Nat.mul_le_mul_right _ (by omega)

theorem padLen_sub_one_ge (b : Fin k → ℤ) :
    (Witness.witnessConst A).size + inputLen b + 1 ≤ padLen A b - 1 := by
  have hp := padLen_ge A b
  have hL := one_le_inputLen b
  have h1 : (Witness.witnessConst A).size ≤ (Witness.witnessConst A).size * inputLen b :=
    Nat.le_mul_of_pos_right _ hL
  have h2 : (3 + (Witness.witnessConst A).size) * inputLen b =
      3 * inputLen b + (Witness.witnessConst A).size * inputLen b := by ring
  omega

theorem num_inputTape (b : Fin k → ℤ) (r : Fin (k + m)) :
    num (rhsTrack A r) (inputTape A b) = auxRhs b (2 ^ inputLen b) r := by
  have hL := one_le_inputLen b
  have hp := padLen_ge A b
  have hn : 0 < padLen A b := by nlinarith
  refine num_initTape_rhs _ _ _ _ hn _ r (inRange_of_natAbs_lt ?_)
  have hle : inputLen b + 1 ≤ padLen A b - 1 := by have := padLen_sub_one_ge A b; omega
  refine Fin.addCases (fun i => ?_) (fun j => ?_) r
  · simp only [auxRhs, Fin.append_left]
    exact (natAbs_lt_two_pow_inputLen b i).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  · simp only [auxRhs, Fin.append_right]
    rw [Int.natAbs_natCast]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- After the slack pass the tape is a valid input of the preparation stage for the auxiliary
system with right-hand side `(b, pow2Bound A b, …)`. -/
theorem validTape_slackStages (b : Fin k → ℤ) :
    ValidTape (auxMat A) (auxRhs b (pow2Bound A b)) ((slackStages A).out (inputTape A b)) := by
  have hL := one_le_inputLen b
  have hp := padLen_ge A b
  have hm₀ := marked_inputTape A b
  have hlen₀ := length_inputTape A b
  set sc := (Witness.witnessConst A).size with hsc
  have hslack : ∀ j : Fin m, num (slackTrack A j) (inputTape A b) =
      ((2 ^ inputLen b : ℕ) : ℤ) := fun j => by
    rw [slackTrack, num_inputTape]; simp [auxRhs]
  have hval : (2 : ℤ) ^ sc * ((2 ^ inputLen b : ℕ) : ℤ) - 1 = (pow2Bound A b : ℤ) := by
    have h1 : 1 ≤ 2 ^ (sc + inputLen b) := Nat.one_le_two_pow
    rw [pow2Bound, ← hsc, Nat.cast_sub h1]
    push_cast
    ring
  obtain ⟨hl1, hl2, hl3⟩ := slackList_spec A (List.finRange m) (List.nodup_finRange m) hm₀
    fun j _ => by
      rw [hslack j, hval, hlen₀]
      refine inRange_of_natAbs_lt ?_
      rw [Int.natAbs_natCast, pow2Bound, ← hsc]
      have : sc + inputLen b ≤ padLen A b - 1 := by have := padLen_sub_one_ge A b; omega
      have h1 : 1 ≤ 2 ^ (sc + inputLen b) := Nat.one_le_two_pow
      exact lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by norm_num) this)
  refine ⟨(slackStages A).marked _ hm₀, ?_, fun r => ?_⟩
  · change inputLen (auxRhs (m := m) b (pow2Bound A b)) + headroom (auxMat A) ≤
      ((seqList ((List.finRange m).map (slackStage A))).out (inputTape A b)).length
    rw [hl1, hlen₀, inputLen_auxRhs_pow2Bound, ← hsc]
    unfold padLen padConst
    rw [← hsc]
    have h1 : m * (1 + sc) ≤ m * (1 + sc) * inputLen b := Nat.le_mul_of_pos_right _ hL
    have h2 : headroom (auxMat A) ≤ headroom (auxMat A) * inputLen b :=
      Nat.le_mul_of_pos_right _ hL
    have h3 : (3 + sc + m * (2 + sc) + headroom (auxMat A)) * inputLen b =
        3 * inputLen b + sc * inputLen b + m * (1 + sc) * inputLen b + m * inputLen b +
          headroom (auxMat A) * inputLen b := by ring
    have h4 : m * (1 + sc + inputLen b) = m * (1 + sc) + m * inputLen b := by ring
    omega
  · change num (rhsTrack A r) ((seqList ((List.finRange m).map (slackStage A))).out
      (inputTape A b)) = auxRhs b (pow2Bound A b) r
    refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · rw [num, hl2 _ fun j _ => rhsTrack_castAdd_ne_slackTrack A i j, ← num, num_inputTape]
      simp [auxRhs]
    · have := hl3 j (List.mem_finRange j)
      rw [slackTrack] at this
      rw [this, ← slackTrack, hslack j, hval]
      simp [auxRhs]

/-- **The register bit of `auxStage A` is the emptiness test of `fiber A b`.** -/
theorem auxStage_bit (b : Fin k → ℤ) :
    (auxStage A).bit (inputTape A b) = true ↔ (fiber A b).Nonempty := by
  have hv := validTape_slackStages A b
  obtain ⟨_, hbit⟩ := prepareStage_spec (auxMat A) hv
  change (prepareStage (auxMat A)).bit ((slackStages A).out (inputTape A b)) = true ↔ _
  rw [hbit, decide_eq_true_iff, ← (auxBounded_iff A b), Ne,
    ← Partition.partitionBoxes_eq_nil_iff
    (isBounded_relax_auxMat A b _)]
  exact Set.nonempty_iff_ne_empty.symm
where
  auxBounded_iff (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) :
      (fiber (auxMat A) (auxRhs b (pow2Bound A b))).Nonempty ↔ (fiber A b).Nonempty :=
    auxFiber_nonempty_iff (witnessBound_le_pow2Bound A b)

/-- **The program on a nontrivial cone.** From the input layout, `auxProg A` runs
deterministically (no random bits) in exactly `auxTime A b` bit steps and leaves
its register bit `(auxStage A).bit (inputTape A b)`, which is `true` exactly when `fiber A b` is
nonempty (`auxStage_bit`). -/
theorem auxProg_runs (b : Fin k → ℤ) (ω : Stream) :
    Runs (auxProg A) (mainInput A b) ω
      ⟨rest ((auxStage A).out (inputTape A b)) [], [], (auxStage A).bit (inputTape A b)⟩ 0
      (auxTime A b) := by
  have hr₀ := runs_toRest (inputTape A b) [] false ω
  rw [length_inputTape] at hr₀
  have hr₁ := (auxStage A).runs (marked_inputTape A b) [] false (shiftBits 0 ω)
  exact Runs.seq hr₀ hr₁

/-- `auxTime A b = O_A(L)`. -/
theorem auxTime_le : ∃ C : ℕ, ∀ b : Fin k → ℤ, auxTime A b ≤ C * inputLen b := by
  obtain ⟨C_p, hC_p⟩ := linTime_prepareStage (auxMat A)
  let Cj : Fin m → ℕ := fun j =>
    36 * affBound (slackCoef A j) (-1) + 11 * W (auxMat A) + 24
  let Cs : ℕ := ∑ j, Cj j
  have hS : LinTime (slackStages A) ((List.map (slackStage A) (List.finRange m)).length * Cs + 3) :=
    linTime_seqList _ Cs fun S hS => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
      exact (linTime_affine _ _ _ _).mono
        (Finset.single_le_sum (f := Cj) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  simp only [List.length_map, List.length_finRange] at hS
  refine ⟨(2 * W (auxMat A) + 1 + (m * Cs + 3) + C_p) * padConst A, fun b => ?_⟩
  have hm₀ := marked_inputTape A b
  have hlen₀ := length_inputTape A b
  obtain ⟨hl₁, ht₁⟩ := hS _ hm₀
  obtain ⟨-, ht₂⟩ := hC_p _ ((slackStages A).marked _ hm₀)
  have hn : 1 ≤ padLen A b := by
    have := padLen_ge A b; have := one_le_inputLen b; nlinarith
  rw [hl₁, hlen₀] at ht₂
  rw [hlen₀] at ht₁
  have ht : (auxStage A).time (inputTape A b) ≤ (m * Cs + 3) * padLen A b + C_p * padLen A b :=
    Nat.add_le_add ht₁ ht₂
  unfold auxTime
  rw [Nat.mul_assoc, show padConst A * inputLen b = padLen A b from rfl]
  nlinarith

end Program

/-! ## The algorithm and the theorem -/

variable {A : Matrix (Fin k) (Fin m) ℤ}

variable (A) in
/-- The algorithm on a nontrivial cone: run `auxProg A` and answer `infinite` if the register is
set, `empty` otherwise. No random bits are read. -/
noncomputable def coneExec (b : Fin k → ℤ) : Execution (Fin m → ℕ) where
  decision := if (auxStage A).bit (inputTape A b) then .infinite else .empty
  decideCost := auxTime A b
  sample := fun _ => none
  sampleCost := fun _ => 0
  bitsRead := fun _ => 0

variable (A) in
/-- **The algorithm for the fixed matrix `A`.** The branch depends only on `A`: on a trivial cone
the bounded standard-form procedure (`Bounded.standardFamily A`, input `Bounded.prepInput A b`),
on a nontrivial cone `coneExec A` (input `mainInput A b`). -/
noncomputable def mainExec (b : Fin k → ℤ) : Execution (Fin m → ℕ) :=
  if Cone.fiberTrivial A then (Bounded.standardFamily A).exec b else coneExec A b

theorem decide_coneExec_decision (b : Fin k → ℤ) :
    decide ((coneExec A b).decision = .infinite) = (auxStage A).bit (inputTape A b) := by
  unfold coneExec
  cases h : (auxStage A).bit (inputTape A b) <;> simp

/-- Correct classification on a nontrivial cone. -/
theorem coneExec_classify (hc : Cone.fiberTrivial A = false) (b : Fin k → ℤ) :
    ClassifiesAs (fiber A b) (coneExec A b).decision := by
  have h := auxStage_bit A b
  unfold coneExec
  cases hbit : (auxStage A).bit (inputTape A b)
  · rw [hbit] at h
    exact Set.not_nonempty_iff_eq_empty.1 fun hne => absurd (h.2 hne) (by simp)
  · exact (Cone.fiber_infinite_iff (h.1 hbit)).2 hc

theorem mainExec_of_trivial (hc : Cone.fiberTrivial A = true) (b : Fin k → ℤ) :
    mainExec A b = (Bounded.standardFamily A).exec b := by
  simp [mainExec, hc]

theorem mainExec_of_nontrivial (hc : Cone.fiberTrivial A = false) (b : Fin k → ℤ) :
    mainExec A b = coneExec A b := by
  simp [mainExec, hc]

/-- Correct deterministic classification of every fiber `fiber A b`. -/
theorem mainExec_classify (b : Fin k → ℤ) :
    ClassifiesAs (fiber A b) (mainExec A b).decision := by
  cases hc : Cone.fiberTrivial A
  · rw [mainExec_of_nontrivial hc]
    exact coneExec_classify hc b
  · rw [mainExec_of_trivial hc]
    exact (Bounded.standardFamily A).classify (Cone.isBounded_relax hc)

/-- The deterministic phase of `mainExec A` is the run of one fixed bit program, determined by `A`,
whose register bit encodes the decision. -/
theorem mainExec_runs (b : Fin k → ℤ) (ω : Cost.Stream) :
    (Cone.fiberTrivial A = true →
      Cost.Runs (Bounded.stdProg A) (Bounded.prepInput A b) ω
        ⟨Arithmetic.rest (Bounded.stdOut A b) [], [],
          decide ((mainExec A b).decision ≠ .empty)⟩
        0 (mainExec A b).decideCost) ∧
    (Cone.fiberTrivial A = false →
      Cost.Runs (auxProg A) (mainInput A b) ω
        ⟨Arithmetic.rest ((auxStage A).out (inputTape A b)) [], [],
          decide ((mainExec A b).decision = .infinite)⟩ 0 (mainExec A b).decideCost) := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨_, _, _, h⟩ := Bounded.bounded_standard_form A
    rw [mainExec_of_trivial hc]
    exact (h b (Cone.isBounded_relax hc)).1 ω
  · rw [mainExec_of_nontrivial hc]
    rw [decide_coneExec_decision]
    exact auxProg_runs A b ω

theorem mainExec_decideCost_le :
    ∃ C : ℕ, ∀ b, (mainExec A b).decideCost ≤ C * inputLen b := by
  cases hc : Cone.fiberTrivial A
  · obtain ⟨C, hC⟩ := auxTime_le A
    exact ⟨C, fun b => by rw [mainExec_of_nontrivial hc]; exact hC b⟩
  · exact ⟨(Bounded.standardFamily A).prepConst, fun b => by
      rw [mainExec_of_trivial hc]
      simp only [Bounded.PreparedFamily.exec, Bounded.boundedExecution_decideCost]
      exact (Bounded.standardFamily A).prepTime_le b⟩

variable (A) in
/-- **Theorem (fixed integer matrix)** (`results:main`). For every right-hand side `b`,
`mainExec A` classifies `fiber A b` as empty, finite nonempty or infinite in deterministic
`O_A(L)` bit time (the run of a fixed bit program, `mainExec_runs`); on a finite nonempty fiber it
returns an exactly uniform member, terminates almost surely and has expected sampling time
`O_A(L)`. -/
theorem fiberStatement_mainExec : FiberStatement A (mainExec A) := by
  unfold FiberStatement
  cases hc : Cone.fiberTrivial A
  · exact
      { classify := mainExec_classify
        decide_linear := mainExec_decideCost_le
        uniform := fun b hf hne => absurd hf ((Cone.fiber_infinite_iff hne).2 hc)
        halts := fun b hf hne => absurd hf ((Cone.fiber_infinite_iff hne).2 hc)
        sample_linear := ⟨0, fun b hf hne => absurd hf ((Cone.fiber_infinite_iff hne).2 hc)⟩ }
  · obtain ⟨C, hC⟩ := (Bounded.standardFamily A).sample_linear
    exact
      { classify := mainExec_classify
        decide_linear := mainExec_decideCost_le
        uniform := fun b _ hne => by
          rw [mainExec_of_trivial hc]
          exact (Bounded.standardFamily A).uniform (Cone.isBounded_relax hc) hne
        halts := fun b _ hne => by
          rw [mainExec_of_trivial hc]
          exact (Bounded.standardFamily A).halts (Cone.isBounded_relax hc) hne
        sample_linear := ⟨C, fun b _ hne => by
          rw [mainExec_of_trivial hc]
          exact hC b (Cone.isBounded_relax hc) hne⟩ }

variable (A) in
/-- Expected total time, classification included, is `O_A(L)` for every right-hand side (empty,
finite or infinite fiber). -/
theorem totalTime_mainExec_linear :
    ∃ C : ℕ, ∀ b : Fin k → ℤ,
      ∫⁻ ω, Bounded.totalTime (mainExec A b) ω ∂fairBits ≤
        ((C * inputLen b : ℕ) : ℝ≥0∞) := by
  cases hc : Cone.fiberTrivial A
  · obtain ⟨C, hC⟩ := auxTime_le A
    refine ⟨C, fun b => ?_⟩
    rw [mainExec_of_nontrivial hc]
    have h : ∀ ω, Bounded.totalTime (coneExec A b) ω = (auxTime A b : ℝ≥0∞) :=
      fun ω => by simp [Bounded.totalTime, coneExec]
    simp_rw [h]
    rw [lintegral_const, measure_univ, mul_one]
    exact_mod_cast hC b
  · obtain ⟨C, hC⟩ := (Bounded.standardFamily A).totalTime_linear
    exact ⟨C, fun b => by
      rw [mainExec_of_trivial hc]
      exact hC b (Cone.isBounded_relax hc)⟩

/-- On an infinite answer the fixed nonzero integer direction generates distinct points from any
point of the fiber. -/
theorem mainExec_infinite_direction {b : Fin k → ℤ} (h : (mainExec A b).decision = .infinite) :
    Cone.fiberDirection A ≠ 0 ∧
      ∀ x ∈ fiber A b, ∀ t : ℕ, x + t • Cone.fiberDirection A ∈ fiber A b := by
  have hinf : (fiber A b).Infinite := by
    have := mainExec_classify (A := A) b
    rw [h] at this
    exact this
  have hc := (Cone.fiber_infinite_iff hinf.nonempty).1 hinf
  exact ⟨Cone.fiberDirection_ne_zero_iff.2 hc, fun x hx t => Cone.add_smul_mem_fiber hx t⟩

/-- Empty and infinite answers read no random bits and cost nothing after the deterministic
phase. -/
theorem mainExec_random_of_ne_finite {b : Fin k → ℤ} (h : (mainExec A b).decision ≠ .finite) :
    ∀ ω, (mainExec A b).sample ω = none ∧ (mainExec A b).sampleCost ω = 0 ∧
      (mainExec A b).bitsRead ω = 0 := by
  intro ω
  cases hc : Cone.fiberTrivial A
  · rw [mainExec_of_nontrivial hc]
    exact ⟨rfl, rfl, rfl⟩
  · rw [mainExec_of_trivial hc] at h ⊢
    have hnil : (Bounded.standardFamily A).branches b = [] := by
      by_contra hne
      exact h ((Bounded.boundedExecution_decision_eq_finite_iff _ _).2 hne)
    simp [Bounded.PreparedFamily.exec, hnil]

/-! ## Boundary examples -/

section Examples

/-- The auxiliary matrix of `x₁ - x₂ = b`. -/
example : auxMat !![(1 : ℤ), -1] = !![1, -1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1] := by decide

/-- No rows and one column: the auxiliary system is the single equation `x + s = B`. -/
example : auxMat (0 : Matrix (Fin 0) (Fin 1) ℤ) = !![1, 1] := by decide

/-- Witness bound and auxiliary right-hand side of `x₁ - x₂ = 0`: `B(0) = 57`, three entries. -/
example : Witness.witnessBound !![(1 : ℤ), -1] ![0] = 57 := by decide
example : auxRhs (m := 2) ![(0 : ℤ)] 57 = ![0, 57, 57] := by decide
example : inputLen (auxRhs (m := 2) ![(0 : ℤ)] 57) = 16 := by decide

/-- `pow2Bound` for `x₁ - x₂ = 0`: `size 57 = 6`, `L = 2`, so `B = 2⁸ - 1`. -/
example : pow2Bound !![(1 : ℤ), -1] ![0] = 255 := by decide

/-- `x₁ - x₂ = 0` (nontrivial cone, nonempty): the auxiliary fiber contains `(0, 0, 57, 57)`,
and the algorithm answers `infinite`. -/
example : ![0, 0, 57, 57] ∈ fiber (auxMat !![(1 : ℤ), -1]) (auxRhs ![0] 57) := by
  rw [mem_fiber]; decide

example : (mainExec !![(1 : ℤ), -1] ![0]).decision = .infinite := by
  have hc : Cone.fiberTrivial !![(1 : ℤ), -1] = false := by decide +kernel
  have hinf : (fiber !![(1 : ℤ), -1] ![0]).Infinite :=
    (Cone.fiber_infinite_iff ⟨0, by simp [mem_fiber]⟩).2 hc
  exact (mainExec_classify (A := !![(1 : ℤ), -1]) ![0]).unique hinf

/-- `2 x₁ - 2 x₂ = 1` (nontrivial cone, empty by parity): the auxiliary fiber is empty for every
`B`, and the algorithm answers `empty` without reading random bits. -/
theorem fiber_two_neg_two_one : fiber !![(2 : ℤ), -2] ![1] = ∅ := by
  ext x
  simp only [mem_fiber, Set.mem_empty_iff_false, iff_false]
  intro h
  have h0 := congrFun h 0
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h0
  omega

example (B : ℕ) : fiber (auxMat !![(2 : ℤ), -2]) (auxRhs ![1] B) = ∅ := by
  rw [← not_nonempty_iff_eq_empty, auxFiber_nonempty_iff_exists_le, fiber_two_neg_two_one]
  simp

example :
    (mainExec !![(2 : ℤ), -2] ![1]).decision = .empty ∧
      ∀ ω, (mainExec !![(2 : ℤ), -2] ![1]).bitsRead ω = 0 := by
  have hd : (mainExec !![(2 : ℤ), -2] ![1]).decision = .empty :=
    (mainExec_classify (A := !![(2 : ℤ), -2]) ![1]).unique (c' := .empty) fiber_two_neg_two_one
  exact ⟨hd, fun ω =>
    (mainExec_random_of_ne_finite (A := !![(2 : ℤ), -2]) (by rw [hd]; decide) ω).2.2⟩

/-- `x₁ + x₂ = -1` (trivial cone, empty relaxation): the bounded branch is used and answers
`empty`. -/
example :
    mainExec !![(1 : ℤ), 1] ![-1] = (Bounded.standardFamily !![(1 : ℤ), 1]).exec ![-1] ∧
      (mainExec !![(1 : ℤ), 1] ![-1]).decision = .empty := by
  have hc : Cone.fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
  refine ⟨mainExec_of_trivial hc _,
    (mainExec_classify (A := !![(1 : ℤ), 1]) ![-1]).unique (c' := .empty) ?_⟩
  ext x
  simp only [mem_fiber, Set.mem_empty_iff_false, iff_false]
  intro h
  have h0 := congrFun h 0
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h0
  omega

/-- `x₁ + x₂ = 2` (trivial cone): three points, the algorithm answers `finite`. -/
example : (mainExec !![(1 : ℤ), 1] ![2]).decision = .finite := by
  have hc : Cone.fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
  exact (mainExec_classify (A := !![(1 : ℤ), 1]) ![2]).unique (c' := .finite)
    ⟨Cone.fiber_finite hc, ⟨![1, 1], by rw [mem_fiber]; decide⟩⟩

/-- No columns: the cone is trivial; `b = 0` gives the single empty vector, `b = 1` nothing. -/
example :
    (mainExec (0 : Matrix (Fin 1) (Fin 0) ℤ) ![0]).decision = .finite ∧
      (mainExec (0 : Matrix (Fin 1) (Fin 0) ℤ) ![1]).decision = .empty := by
  have hc : Cone.fiberTrivial (0 : Matrix (Fin 1) (Fin 0) ℤ) = true := rfl
  refine ⟨(mainExec_classify (A := (0 : Matrix (Fin 1) (Fin 0) ℤ)) ![0]).unique (c' := .finite)
    ⟨Cone.fiber_finite hc, ⟨![], by rw [mem_fiber]; decide⟩⟩,
    (mainExec_classify (A := (0 : Matrix (Fin 1) (Fin 0) ℤ)) ![1]).unique (c' := .empty) ?_⟩
  ext x
  simp only [mem_fiber, Set.mem_empty_iff_false, iff_false]
  intro h
  have h0 := congrFun h 0
  simp [mulVec] at h0

/-- No rows and one column: the fiber is all of `ℕ`, the algorithm answers `infinite`. -/
example :
    (mainExec (0 : Matrix (Fin 0) (Fin 1) ℤ) ![]).decision = .infinite := by
  have hc : Cone.fiberTrivial (0 : Matrix (Fin 0) (Fin 1) ℤ) = false := by decide +kernel
  exact (mainExec_classify (A := (0 : Matrix (Fin 0) (Fin 1) ℤ)) ![]).unique (c' := .infinite)
    ((Cone.fiber_infinite_iff ⟨0, by simp [mem_fiber]⟩).2 hc)

end Examples

end LinearFiber.Main
