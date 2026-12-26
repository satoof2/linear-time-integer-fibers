module

public import LinearFiber.Main

/-!
# Signed variables and inequalities

Reduction of `ineqSet A H b h = {x ∈ ℤ^m : A x = b, H x ≤ h}` to finitely many nonnegative
standard forms with fixed matrices, without multiplicities.

* **Disjoint sign branches.** A sign pattern `σ : Fin m → Bool` selects the region where
  `x i < 0 ↔ σ i`. These regions partition `ℤ^m`.
* **Unique slacks.** On the branch `σ` the variables are `z = (x⁺, x⁻, t, s) ∈ ℕ^(3m + l)` with
  `x = x⁺ - x⁻`, `s = h - H x` and the rows of `signMat A H σ`:
  `A (x⁺ - x⁻) = b`, `H (x⁺ - x⁻) + s = h`, `x⁺ i = 0` if `σ i`, `x⁻ i = 0` otherwise, and
  `x⁻ i - t i = [σ i]`. Every entry of `z` is determined by `x` (`encode`), so
  `z ↦ conv z = x⁺ - x⁻` is a bijection from `fiber (signMat A H σ) (signRhs b h σ)` onto the
  points of `ineqSet A H b h` with sign pattern `σ` (`mem_signFiber_iff`). The decomposition
  `x = u - v` with free `u, v ≥ 0` is avoided: it would count each point infinitely often.
* The branch fibers are pairwise disjoint subsets of the common space `ℕ^(3m + l)` and `conv` is
  injective on their union (`injOn_conv`), whose image is `ineqSet A H b h`
  (`image_conv_iUnion`).
* The right-hand side `signRhs b h σ = (b, h, 0, [σ])` is a copy of the input followed by a fixed
  vector, of length at most `(1 + 3m) L` (`inputLen_signRhs_le`).
* **Classification of the union.** `combineClass` answers `infinite` if a branch is infinite,
  `empty` if all are empty and `finite` otherwise (`classifiesAs_iUnion`); the answer is carried to
  `ineqSet` through the injective map `conv` (`classifiesAs_ineqSet`).
* **One list of boxes.** The box lists of the branches are concatenated (`represents_flatMap`,
  `represents_branches`) into a single list representing the union, so that one padded proposal
  draws from all finite branches at once; no branch is chosen with equal probability. The outputs
  are relabelled by `conv` (`represents_mapOn`, `decode_map`, `mapTrial`), which changes neither the
  bits read nor the cost; `mergedExec` is the resulting execution.
* **The algorithm** (`Ingredients.run`). The cone test of every branch matrix is fixed data
  (`trivialBranch`). On a trivial cone the branch relaxation is bounded and the bounded
  standard-form procedure (`Bounded.PreparedFamily`) gives its boxes; on a nontrivial cone a
  nonempty branch is infinite and only an emptiness test (`Ingredients.coneNonempty`) is used.
  Infinite branches give `infinite`; empty branches contribute no box; the boxes of the finite
  branches form one list. `Ingredients.ineqStatement_run` proves `IneqStatement A H I.run` for
  every `I : Ingredients A H`: correct classification, deterministic `O_{A,H}(L)` time, exactly
  uniform output, almost sure termination and expected `O_{A,H}(L)` sampling time
  (`Ingredients.totalTime_run_le` includes classification).
* **The concrete algorithm** (`signedExec A H = (ingredients A H).run`): the bounded procedure of
  each branch is `Bounded.standardFamily (signMat A H σ)`, the emptiness test on a nontrivial cone
  is the register bit of `Main.auxProg (signMat A H σ)` (`Main.auxStage_bit`), with time
  `Main.auxTime`. `ineqStatement_signedExec : IneqStatement A H (signedExec A H)` holds without
  hypotheses, and `branch_runs` shows that every branch time is the exact time of a run of a fixed
  bit program on the branch input tape (`Bounded.stdProg` on a trivial cone, whose output tape
  `Bounded.stdOut` is the tape read by the trials of that branch).
* **Input convention.** As in the theorem on a fixed matrix, the input is given in the layouts of
  the fixed programs: for every sign pattern `σ`, the tape `Bounded.prepInput` (trivial cone) or
  `Main.mainInput` (nontrivial cone) of `signRhs b h σ`. Each is a fixed injective encoding of
  `(b, h)` with `O_{A,H}(L)` cells, and there are `2^m` of them, so forming them is not charged
  (`rhsTime = 0`).
-/

@[expose] public section

open Matrix Set MeasureTheory
open scoped ENNReal

namespace LinearFiber.Signed

variable {k l m : ℕ}

/-! ## Layout of the variables -/

/-- The vector `(p, n, t, s)` with blocks of sizes `m, m, m, l`. -/
def blocks {α : Type*} (p n t : Fin m → α) (s : Fin l → α) : Fin (m + m + m + l) → α :=
  Fin.append (Fin.append (Fin.append p n) t) s

/-- Index of `x⁺ i`. -/
def pIdx (i : Fin m) : Fin (m + m + m + l) := Fin.castAdd l (Fin.castAdd m (Fin.castAdd m i))
/-- Index of `x⁻ i`. -/
def nIdx (i : Fin m) : Fin (m + m + m + l) := Fin.castAdd l (Fin.castAdd m (Fin.natAdd m i))
/-- Index of `t i`. -/
def tIdx (i : Fin m) : Fin (m + m + m + l) := Fin.castAdd l (Fin.natAdd (m + m) i)
/-- Index of `s r`. -/
def sIdx (r : Fin l) : Fin (m + m + m + l) := Fin.natAdd (m + m + m) r

section Blocks

variable {α : Type*} (p n t : Fin m → α) (s : Fin l → α)

@[simp] theorem blocks_pIdx (i : Fin m) : blocks p n t s (pIdx i) = p i := by
  simp only [blocks, pIdx, Fin.append_left]
@[simp] theorem blocks_nIdx (i : Fin m) : blocks p n t s (nIdx i) = n i := by
  simp only [blocks, nIdx, Fin.append_left, Fin.append_right]
@[simp] theorem blocks_tIdx (i : Fin m) : blocks p n t s (tIdx i) = t i := by
  simp only [blocks, tIdx, Fin.append_left, Fin.append_right]
@[simp] theorem blocks_sIdx (r : Fin l) : blocks p n t s (sIdx r) = s r := by
  simp only [blocks, sIdx, Fin.append_right]

end Blocks

/-- Every vector is the vector of its blocks. -/
theorem blocks_eta {α : Type*} (z : Fin (m + m + m + l) → α) :
    blocks (fun i => z (pIdx i)) (fun i => z (nIdx i)) (fun i => z (tIdx i))
      (fun r => z (sIdx r)) = z := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun r => ?_) j
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [blocks, pIdx, Fin.append_left]
      · simp only [blocks, nIdx, Fin.append_left, Fin.append_right]
    · simp only [blocks, tIdx, Fin.append_left, Fin.append_right]
  · simp only [blocks, sIdx, Fin.append_right]

theorem blocks_map {α β : Type*} (f : α → β) (p n t : Fin m → α) (s : Fin l → α) :
    (fun j => f (blocks p n t s j)) = blocks (f ∘ p) (f ∘ n) (f ∘ t) (f ∘ s) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun r => ?_) j
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
        simp only [blocks, Fin.append_left, Fin.append_right, Function.comp]
    · simp only [blocks, Fin.append_left, Fin.append_right, Function.comp]
  · simp only [blocks, Fin.append_right, Function.comp]

theorem dotProduct_blocks {R : Type*} [CommSemiring R] (a b c : Fin m → R) (d : Fin l → R)
    (p n t : Fin m → R) (s : Fin l → R) :
    blocks a b c d ⬝ᵥ blocks p n t s = a ⬝ᵥ p + b ⬝ᵥ n + c ⬝ᵥ t + d ⬝ᵥ s := by
  simp only [dotProduct, blocks, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem append_eq_iff {α : Type*} {a a' : Fin k → α} {c c' : Fin m → α} :
    Fin.append a c = Fin.append a' c' ↔ a = a' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨funext fun i => by simpa using congrFun h (Fin.castAdd m i),
      funext fun i => by simpa using congrFun h (Fin.natAdd k i)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ## The branch systems -/

/-- The row `(e_i, 0, 0, 0)` or `(0, e_i, 0, 0)` forcing `x⁺ i = 0` when `σ i` and `x⁻ i = 0`
otherwise. -/
def signRow (σ : Fin m → Bool) (i : Fin m) : Fin (m + m + m + l) → ℤ :=
  if σ i then blocks (Pi.single i 1) 0 0 0 else blocks 0 (Pi.single i 1) 0 0

/-- The matrix of the branch `σ`. Rows: `A` (`k`), `H` with slacks (`l`), sign rows (`m`), link
rows `x⁻ i - t i` (`m`). Columns: `x⁺`, `x⁻`, `t`, `s`. -/
def signMat (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ) (σ : Fin m → Bool) :
    Matrix (Fin (k + l + m + m)) (Fin (m + m + m + l)) ℤ :=
  Matrix.of (Fin.append (Fin.append (Fin.append
    (fun r => blocks (A r) (-A r) 0 0)
    (fun r => blocks (H r) (-H r) 0 (Pi.single r 1)))
    (signRow σ))
    (fun i => blocks 0 (Pi.single i 1) (-Pi.single i 1) 0))

/-- The indicator vector `[σ i]`. -/
def signInd (σ : Fin m → Bool) : Fin m → ℤ := fun i => if σ i then 1 else 0

/-- The right-hand side `(b, h, 0, [σ])` of the branch `σ`. -/
def signRhs (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) : Fin (k + l + m + m) → ℤ :=
  Fin.append (Fin.append (Fin.append b h) 0) (signInd σ)

/-- The signed vector `x⁺ - x⁻` read from the variables of a branch. -/
def conv (z : Fin (m + m + m + l) → ℕ) : Fin m → ℤ := fun i => (z (pIdx i) : ℤ) - z (nIdx i)

/-- The sign pattern of `x`: `true` on the negative coordinates. -/
def signOf (x : Fin m → ℤ) : Fin m → Bool := fun i => decide (x i < 0)

/-- The variables of `x` on its branch: `x⁺`, `x⁻`, `t = x⁻ - 1` on negative coordinates (else
`0`) and the slacks `h - H x`. -/
def encode (H : Matrix (Fin l) (Fin m) ℤ) (h : Fin l → ℤ) (x : Fin m → ℤ) :
    Fin (m + m + m + l) → ℕ :=
  blocks (fun i => (x i).toNat) (fun i => (-x i).toNat) (fun i => (-x i - 1).toNat)
    (fun r => (h r - (H *ᵥ x) r).toNat)

theorem signMat_mulVec (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)
    (σ : Fin m → Bool) (p n t : Fin m → ℤ) (s : Fin l → ℤ) :
    signMat A H σ *ᵥ blocks p n t s =
      Fin.append (Fin.append (Fin.append (A *ᵥ (p - n)) (H *ᵥ (p - n) + s))
        (fun i => if σ i then p i else n i)) (fun i => n i - t i) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · refine Fin.addCases (fun r => ?_) (fun r => ?_) j
      · simp only [mulVec, signMat, Matrix.of_apply, Fin.append_left, dotProduct_blocks,
          zero_dotProduct, add_zero, neg_dotProduct, dotProduct_sub]
        ring
      · simp only [mulVec, signMat, Matrix.of_apply, Fin.append_left, Fin.append_right,
          dotProduct_blocks, zero_dotProduct, add_zero, Pi.add_apply, dotProduct_sub,
          neg_dotProduct, single_one_dotProduct]
        ring
    · simp only [mulVec, signMat, Matrix.of_apply, Fin.append_left, Fin.append_right, signRow]
      split_ifs <;> simp [dotProduct_blocks]
  · simp only [mulVec, signMat, Matrix.of_apply, Fin.append_right, dotProduct_blocks,
      zero_dotProduct, add_zero, zero_add, single_one_dotProduct, neg_dotProduct,
      sub_eq_add_neg]

/-- The integer vector of the variables `z`, split into blocks. -/
theorem cast_eq_blocks (z : Fin (m + m + m + l) → ℕ) :
    (fun j => (z j : ℤ)) = blocks (fun i => (z (pIdx i) : ℤ)) (fun i => (z (nIdx i) : ℤ))
      (fun i => (z (tIdx i) : ℤ)) (fun r => (z (sIdx r) : ℤ)) := by
  conv_lhs => rw [← blocks_eta z]
  rw [blocks_map]
  rfl

/-- Membership in a branch fiber, row by row. -/
theorem mem_signFiber {A : Matrix (Fin k) (Fin m) ℤ} {H : Matrix (Fin l) (Fin m) ℤ}
    {b : Fin k → ℤ} {h : Fin l → ℤ} {σ : Fin m → Bool} {z : Fin (m + m + m + l) → ℕ} :
    z ∈ fiber (signMat A H σ) (signRhs b h σ) ↔
      A *ᵥ conv z = b ∧ (∀ r, (H *ᵥ conv z) r + z (sIdx r) = h r) ∧
      (∀ i, σ i = true → z (pIdx i) = 0) ∧ (∀ i, σ i = false → z (nIdx i) = 0) ∧
      (∀ i, (z (nIdx i) : ℤ) - z (tIdx i) = signInd σ i) := by
  rw [mem_fiber, cast_eq_blocks, signMat_mulVec, signRhs]
  have hc : ((fun i => (z (pIdx i) : ℤ)) - fun i => (z (nIdx i) : ℤ)) = conv z := rfl
  rw [hc]
  rw [append_eq_iff, append_eq_iff, append_eq_iff]
  simp only [funext_iff, Pi.add_apply, Pi.zero_apply]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, fun i hi => ?_, fun i hi => ?_, h4⟩
    · simpa [hi] using h3 i
    · simpa [hi] using h3 i
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨h1, h2⟩, fun i => ?_⟩, h5⟩
    cases hi : σ i
    · simp [h4 i hi]
    · simp [h3 i hi]

variable {A : Matrix (Fin k) (Fin m) ℤ} {H : Matrix (Fin l) (Fin m) ℤ} {b : Fin k → ℤ}
  {h : Fin l → ℤ}

/-- The fiber of the branch `σ`. -/
abbrev branchFiber (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ) (b : Fin k → ℤ)
    (h : Fin l → ℤ) (σ : Fin m → Bool) : Set (Fin (m + m + m + l) → ℕ) :=
  fiber (signMat A H σ) (signRhs b h σ)

theorem signOf_conv_of_mem {σ : Fin m → Bool} {z : Fin (m + m + m + l) → ℕ}
    (hz : z ∈ branchFiber A H b h σ) : signOf (conv z) = σ := by
  obtain ⟨-, -, h3, h4, h5⟩ := mem_signFiber.1 hz
  funext i
  cases hi : σ i
  · have := h4 i hi
    simp [signOf, conv, this]
  · have hp := h3 i hi
    have hn := h5 i
    simp only [signInd, hi, ite_true] at hn
    simp only [signOf, conv, hp, decide_eq_true_eq]
    omega

theorem conv_mem_ineqSet_of_mem {σ : Fin m → Bool} {z : Fin (m + m + m + l) → ℕ}
    (hz : z ∈ branchFiber A H b h σ) : conv z ∈ ineqSet A H b h := by
  obtain ⟨h1, h2, -, -, -⟩ := mem_signFiber.1 hz
  refine ⟨h1, fun r => ?_⟩
  have := h2 r
  omega

/-- The variables of a branch point are determined by its signed vector: the slack is unique. -/
theorem encode_conv_of_mem {σ : Fin m → Bool} {z : Fin (m + m + m + l) → ℕ}
    (hz : z ∈ branchFiber A H b h σ) : encode H h (conv z) = z := by
  obtain ⟨-, h2, h3, h4, h5⟩ := mem_signFiber.1 hz
  conv_rhs => rw [← blocks_eta z]
  unfold encode
  congr 1
  · funext i
    have := h5 i
    cases hi : σ i
    · simp [conv, h4 i hi]
    · have hp := h3 i hi
      simp only [signInd, hi, ite_true] at this
      simp [conv, hp]
  · funext i
    cases hi : σ i
    · simp [conv, h4 i hi]
    · simp [conv, h3 i hi]
  · funext i
    have := h5 i
    cases hi : σ i
    · have hn := h4 i hi
      simp only [signInd, hi, hn] at this
      simp [conv, hn]
      omega
    · have hp := h3 i hi
      simp only [signInd, hi, ite_true] at this
      simp [conv, hp]
      omega
  · funext r
    have := h2 r
    omega

theorem conv_encode (x : Fin m → ℤ) : conv (encode H h x) = x := by
  funext i
  simp only [conv, encode, blocks_pIdx, blocks_nIdx]
  omega

theorem encode_mem {x : Fin m → ℤ} (hx : x ∈ ineqSet A H b h) :
    encode H h x ∈ branchFiber A H b h (signOf x) := by
  refine mem_signFiber.2 ⟨?_, fun r => ?_, fun i hi => ?_, fun i hi => ?_, fun i => ?_⟩
  · rw [conv_encode]; exact hx.1
  · rw [conv_encode]
    have := hx.2 r
    simp only [encode, blocks_sIdx]
    omega
  · simp only [signOf, decide_eq_true_eq] at hi
    simp only [encode, blocks_pIdx]
    omega
  · simp only [signOf, decide_eq_false_iff_not, not_lt] at hi
    simp only [encode, blocks_nIdx]
    omega
  · simp only [encode, blocks_nIdx, blocks_tIdx, signInd, signOf, decide_eq_true_eq]
    split_ifs <;> omega

/-- **Branch membership.** `z` is a point of the branch `σ` exactly when its signed vector lies in
`ineqSet A H b h`, has sign pattern `σ`, and `z` is the encoding of that vector. -/
theorem mem_branchFiber_iff {σ : Fin m → Bool} {z : Fin (m + m + m + l) → ℕ} :
    z ∈ branchFiber A H b h σ ↔
      conv z ∈ ineqSet A H b h ∧ signOf (conv z) = σ ∧ encode H h (conv z) = z := by
  refine ⟨fun hz => ⟨conv_mem_ineqSet_of_mem hz, signOf_conv_of_mem hz, encode_conv_of_mem hz⟩,
    ?_⟩
  rintro ⟨hx, hs, he⟩
  rw [← he, ← hs]
  exact encode_mem hx

/-- The branch `σ` corresponds to the points of `ineqSet` with sign pattern `σ`. -/
theorem image_conv_branchFiber (σ : Fin m → Bool) :
    conv '' branchFiber A H b h σ = {x | x ∈ ineqSet A H b h ∧ signOf x = σ} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨conv_mem_ineqSet_of_mem hz, signOf_conv_of_mem hz⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨encode H h x, encode_mem hx, conv_encode x⟩

/-- Different branches are disjoint. -/
theorem disjoint_branchFiber {σ τ : Fin m → Bool} (hστ : σ ≠ τ) :
    Disjoint (branchFiber A H b h σ) (branchFiber A H b h τ) :=
  Set.disjoint_left.2 fun _z hσ hτ =>
    hστ ((signOf_conv_of_mem hσ).symm.trans (signOf_conv_of_mem hτ))

/-- `conv` is injective on the union of the branches. -/
theorem injOn_conv : Set.InjOn conv (⋃ σ, branchFiber A H b h σ) := by
  intro z hz z' hz' he
  obtain ⟨σ, hσ⟩ := Set.mem_iUnion.1 hz
  obtain ⟨τ, hτ⟩ := Set.mem_iUnion.1 hz'
  rw [← encode_conv_of_mem hσ, ← encode_conv_of_mem hτ, he]

/-- The union of the branches is mapped onto `ineqSet A H b h`. -/
theorem image_conv_iUnion : conv '' (⋃ σ, branchFiber A H b h σ) = ineqSet A H b h := by
  rw [Set.image_iUnion]
  ext x
  simp only [image_conv_branchFiber, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨_, hx, rfl⟩⟩

/-! ## Length of the branch right-hand sides -/

theorem inputLen_zero (n : ℕ) : inputLen (0 : Fin n → ℤ) = 1 + n := by
  simp [inputLen, intLen]

theorem inputLen_signInd_le (σ : Fin m → Bool) : inputLen (signInd σ) ≤ 1 + 2 * m := by
  unfold inputLen
  have : ∀ i, intLen (signInd σ i) ≤ 2 := fun i => by
    unfold signInd intLen
    split_ifs <;> simp
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => this i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-- The right-hand side of a branch is the input followed by `2m` fixed entries. -/
theorem inputLen_signRhs_le' (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) :
    inputLen (signRhs b h σ) ≤ inputLen (Fin.append b h) + 3 * m := by
  have h1 := inputLen_append (Fin.append (Fin.append b h) (0 : Fin m → ℤ)) (signInd σ)
  have h2 := inputLen_append (Fin.append b h) (0 : Fin m → ℤ)
  have h3 := inputLen_signInd_le σ
  rw [inputLen_zero] at h2
  unfold signRhs
  omega

theorem inputLen_signRhs_le (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) :
    inputLen (signRhs b h σ) ≤ (1 + 3 * m) * inputLen (Fin.append b h) := by
  have := inputLen_signRhs_le' b h σ
  have := one_le_inputLen (Fin.append b h)
  nlinarith

/-! ## Classification of a finite union -/

/-- Classification of a finite union from the classes of its parts. -/
def combineClass {ι : Type*} [Fintype ι] (c : ι → FiberClass) : FiberClass :=
  if ∃ i, c i = .infinite then .infinite else if ∀ i, c i = .empty then .empty else .finite

theorem classifiesAs_iUnion {ι α : Type*} [Fintype ι] {S : ι → Set α} {c : ι → FiberClass}
    (hc : ∀ i, ClassifiesAs (S i) (c i)) : ClassifiesAs (⋃ i, S i) (combineClass c) := by
  unfold combineClass
  split_ifs with h1 h2
  · obtain ⟨i, hi⟩ := h1
    have := hc i
    rw [hi] at this
    exact fun hf => this (hf.subset (Set.subset_iUnion S i))
  · show (⋃ i, S i) = ∅
    simp only [Set.iUnion_eq_empty]
    intro i
    have := hc i
    rw [h2 i] at this
    exact this
  · push Not at h1 h2
    obtain ⟨j, hj⟩ := h2
    have hfin : ∀ i, (S i).Finite := fun i => by
      have := hc i
      cases hci : c i with
      | empty => rw [hci] at this; rw [show S i = ∅ from this]; exact Set.finite_empty
      | finite => rw [hci] at this; exact this.1
      | infinite => exact absurd hci (h1 i)
    refine ⟨Set.finite_iUnion hfin, ?_⟩
    have := hc j
    cases hcj : c j with
    | empty => exact absurd hcj hj
    | finite =>
      rw [hcj] at this
      exact this.2.mono (Set.subset_iUnion S j)
    | infinite => exact absurd hcj (h1 j)

/-- Classification is preserved by maps injective on the set. -/
theorem ClassifiesAs.image {α β : Type*} {S : Set α} {c : FiberClass} (h : ClassifiesAs S c)
    {f : α → β} (hf : Set.InjOn f S) : ClassifiesAs (f '' S) c := by
  cases c with
  | empty => show f '' S = ∅; rw [show S = ∅ from h, Set.image_empty]
  | finite => exact ⟨h.1.image f, h.2.image f⟩
  | infinite => exact (Set.infinite_image_iff hf).2 h

/-- **Classification of `ineqSet`** from correct classifications of the branches. -/
theorem classifiesAs_ineqSet {c : (Fin m → Bool) → FiberClass}
    (hc : ∀ σ, ClassifiesAs (branchFiber A H b h σ) (c σ)) :
    ClassifiesAs (ineqSet A H b h) (combineClass c) := by
  rw [← image_conv_iUnion]
  exact ClassifiesAs.image (classifiesAs_iUnion hc) injOn_conv

/-! ## One list of boxes for all branches -/

section Merge

variable {ι α β : Type*}

/-- All sign patterns, each once. -/
noncomputable def allSigns (m : ℕ) : List (Fin m → Bool) := (Finset.univ : Finset _).toList

theorem mem_allSigns (σ : Fin m → Bool) : σ ∈ allSigns m := by simp [allSigns]

theorem nodup_allSigns (m : ℕ) : (allSigns m).Nodup := Finset.nodup_toList _

theorem length_allSigns (m : ℕ) : (allSigns m).length = 2 ^ m := by
  simp [allSigns]

/-- Concatenation of the box lists of pairwise disjoint sets represents their union. -/
theorem represents_flatMap {L : List ι} (hL : L.Nodup) {bs : ι → List (Box α)}
    {S : ι → Set α} (h : ∀ i ∈ L, Box.Represents (bs i) (S i))
    (hd : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (S i) (S j)) :
    Box.Represents (L.flatMap bs) (⋃ i ∈ L, S i) := by
  induction L with
  | nil => simpa using Box.represents_nil.2 rfl
  | cons i L ih =>
    rw [List.nodup_cons] at hL
    have hU : (⋃ j ∈ i :: L, S j) = S i ∪ ⋃ j ∈ L, S j := by ext; simp
    rw [List.flatMap_cons, hU]
    refine (h i (by simp)).append
      (ih hL.2 (fun j hj => h j (by simp [hj]))
        fun a ha c hc => hd a (by simp [ha]) c (by simp [hc]))
      (Set.disjoint_iUnion₂_right.2 fun j hj => hd i (by simp) j (by simp [hj]) ?_)
    rintro rfl
    exact hL.1 hj

theorem retained_flatMap {L : List ι} {bs : ι → List (Box α)}
    (h : ∀ i ∈ L, Box.Retained (bs i)) : Box.Retained (L.flatMap bs) := by
  intro B hB
  obtain ⟨i, hi, hB⟩ := List.mem_flatMap.1 hB
  exact h i hi B hB

theorem densityBound_flatMap {L : List ι} {bs : ι → List (Box α)} {η : ℝ}
    (h : ∀ i ∈ L, Box.DensityBound (bs i) η) : Box.DensityBound (L.flatMap bs) η := by
  intro B hB
  obtain ⟨i, hi, hB⟩ := List.mem_flatMap.1 hB
  exact h i hi B hB

theorem maxDim_le {bs : List (Box α)} {d : ℕ} (h : ∀ B ∈ bs, B.dim ≤ d) :
    Box.maxDim bs ≤ d := by
  induction bs with
  | nil => simp [Box.maxDim]
  | cons B bs ih =>
    simp only [Box.maxDim, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h B (by simp)) (ih fun B' hB' => h B' (by simp [hB']))

theorem length_flatMap_le {L : List ι} {bs : ι → List α} {s : ℕ}
    (h : ∀ i ∈ L, (bs i).length ≤ s) : (L.flatMap bs).length ≤ L.length * s := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := h i (by simp)
    have := ih fun j hj => h j (by simp [hj])
    nlinarith

/-- Composing the outputs with a map injective on the represented set keeps a representation. -/
theorem represents_mapOn {bs : List (Box α)} {S : Set α} (h : Box.Represents bs S)
    {f : α → β} (hf : Set.InjOn f S) : Box.Represents (bs.map fun B => B.map f) (f '' S) := by
  have hsub : ∀ B ∈ bs, B.image ⊆ S := fun B hB => by
    rw [h.cover]; exact Box.image_subset_biUnion hB
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨B, hB, rfl⟩
    refine hf.comp (h.injOn B hB) fun y hy => hsub B hB ⟨y, hy, rfl⟩
  · refine List.pairwise_map.2 (h.pairwise.imp_of_mem fun hB hB' hd => ?_)
    simpa [Box.image_map] using hd.image hf (hsub _ hB) (hsub _ hB')
  · rw [h.cover, Set.image_iUnion₂]
    ext x
    simp [Box.image_map]

theorem boxLen_map (B : Box α) (f : α → β) : Padding.boxLen (B.map f) = Padding.boxLen B := rfl

theorem wordLen_map (bs : List (Box α)) (f : α → β) :
    Padding.wordLen (bs.map fun B => B.map f) = Padding.wordLen bs := by
  simp only [Padding.wordLen, Padding.headerLen, Padding.payloadLen, List.length_map,
    List.map_map]
  rfl

/-- Decoding does not look at the outputs: composing them with `f` composes the result. -/
theorem decode_map (bs : List (Box α)) (f : α → β) (u : List Bool) :
    Padding.decode (bs.map fun B => B.map f) u = (Padding.decode bs u).map f := by
  have hh : Padding.headerLen (bs.map fun B => B.map f) = Padding.headerLen bs := by
    simp [Padding.headerLen]
  have hp : Padding.payloadLen (bs.map fun B => B.map f) = Padding.payloadLen bs := by
    simp only [Padding.payloadLen, List.map_map]
    rfl
  unfold Padding.decode
  rw [hh, hp, List.getElem?_map]
  cases bs[Padding.ofBits (List.take (Padding.headerLen bs) u)]? with
  | none => rfl
  | some B =>
    simp only [Option.map_some]
    unfold Padding.decodeBox
    rw [boxLen_map]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl

/-! ## Relabelled trials -/

/-- The trial `T` with its results composed with `f`; it reads the same bits at the same cost. -/
def mapTrial (T : Trial α) (f : α → β) : Trial β where
  result ω := (T.result ω).map f
  used := T.used
  cost := T.cost
  determined ω ω' h := by
    obtain ⟨h1, h2, h3⟩ := T.determined ω ω' h
    exact ⟨by rw [h1], h2, h3⟩

theorem mapTrial_start (T : Trial α) (f : α → β) (ω : ℕ → Bool) (j : ℕ) :
    (mapTrial T f).start ω j = T.start ω j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Trial.start, ih]; rfl

theorem mapTrial_attempt (T : Trial α) (f : α → β) (ω : ℕ → Bool) (j : ℕ) :
    (mapTrial T f).attempt ω j = T.attempt ω j := by
  simp only [Trial.attempt, mapTrial_start]

theorem mapTrial_fails (T : Trial α) (f : α → β) (ω : ℕ → Bool) (j : ℕ) :
    (mapTrial T f).Fails ω j ↔ T.Fails ω j := by
  simp only [Trial.Fails, mapTrial_attempt]
  simp [mapTrial]

open Classical in
theorem mapTrial_output (T : Trial α) (f : α → β) (ω : ℕ → Bool) :
    (mapTrial T f).output ω = (T.output ω).map f := by
  have he : ∀ j, ¬(mapTrial T f).Fails ω j ↔ ¬T.Fails ω j := fun j => by rw [mapTrial_fails]
  unfold Trial.output
  by_cases h : ∃ j, ¬T.Fails ω j
  · have h' : ∃ j, ¬(mapTrial T f).Fails ω j := h.imp fun j => (he j).2
    simp only [h, h', ↓reduceDIte, mapTrial_attempt, Nat.find_congr' (he _)]
    rfl
  · have h' : ¬∃ j, ¬(mapTrial T f).Fails ω j := fun ⟨j, hj⟩ => h ⟨j, (he j).1 hj⟩
    simp only [h, h', ↓reduceDIte]
    rfl

theorem mapTrial_prefix_fails (T : Trial α) (f : α → β) (ω : ℕ → Bool) (j : ℕ) :
    (∀ i < j, (mapTrial T f).Fails ω i) ↔ ∀ i < j, T.Fails ω i := by
  simp only [mapTrial_fails]

theorem mapTrial_totalCost (T : Trial α) (f : α → β) :
    (mapTrial T f).totalCost = T.totalCost := by
  funext ω
  refine tsum_congr fun j => ?_
  split_ifs with h1 h2 h2
  · rw [mapTrial_attempt]; rfl
  · exact absurd ((mapTrial_prefix_fails T f ω j).1 h1) h2
  · exact absurd ((mapTrial_prefix_fails T f ω j).2 h2) h1
  · rfl

theorem mapTrial_totalUsed (T : Trial α) (f : α → β) :
    (mapTrial T f).totalUsed = T.totalUsed := by
  funext ω
  refine tsum_congr fun j => ?_
  split_ifs with h1 h2 h2
  · rw [mapTrial_attempt]; rfl
  · exact absurd ((mapTrial_prefix_fails T f ω j).1 h1) h2
  · exact absurd ((mapTrial_prefix_fails T f ω j).2 h2) h1
  · rfl

end Merge

/-! ## The merged execution -/

section Exec

open LinearFiber.TrialCost.Family LinearFiber.Bounded

variable {N : ℕ} {α : Type*}

/-- The execution that answers `infinite` when `inf` holds, and otherwise behaves as
`boundedExecution cost rs` (one padded proposal over the whole list `rs`, restarted until success)
with its outputs relabelled by `f`. The relabelling changes neither the bits read nor the cost. -/
noncomputable def mergedExec (f : (Fin N → ℕ) → α) (inf : Bool) (cost : ℕ)
    (rs : List (Ready N)) : Execution α :=
  if inf then
    { decision := .infinite
      decideCost := cost
      sample := fun _ => none
      sampleCost := fun _ => 0
      bitsRead := fun _ => 0 }
  else if rs.isEmpty then
    { decision := .empty
      decideCost := cost
      sample := fun _ => none
      sampleCost := fun _ => 0
      bitsRead := fun _ => 0 }
  else
    Execution.ofTrial .finite cost (mapTrial (sampler rs) f)

variable (f : (Fin N → ℕ) → α) (cost : ℕ) (rs : List (Ready N))

@[simp] theorem mergedExec_decideCost (inf : Bool) :
    (mergedExec f inf cost rs).decideCost = cost := by
  unfold mergedExec
  split_ifs <;> rfl

theorem mergedExec_true : (mergedExec f true cost rs).decision = .infinite := rfl

theorem mergedExec_true_random (ω : ℕ → Bool) :
    (mergedExec f true cost rs).sample ω = none ∧ (mergedExec f true cost rs).sampleCost ω = 0 ∧
      (mergedExec f true cost rs).bitsRead ω = 0 := ⟨rfl, rfl, rfl⟩

theorem mergedExec_false_decision :
    (mergedExec f false cost rs).decision = (boundedExecution cost rs).decision := by
  cases rs <;> rfl

theorem mergedExec_false_of_ne_nil (hne : rs ≠ []) :
    mergedExec f false cost rs = Execution.ofTrial .finite cost (mapTrial (sampler rs) f) := by
  cases rs with
  | nil => exact absurd rfl hne
  | cons r rs => rfl

theorem mergedExec_false_nil (ω : ℕ → Bool) :
    (mergedExec f false cost []).sample ω = none ∧ (mergedExec f false cost []).sampleCost ω = 0 ∧
      (mergedExec f false cost []).bitsRead ω = 0 := ⟨rfl, rfl, rfl⟩

variable {f cost rs}

/-- Correct classification: `inf` must mean an infinite set; otherwise `rs` must represent the set
before relabelling, with a valid tuple in every box. -/
theorem mergedExec_classify {U : Set (Fin N → ℕ)} (hf : Set.InjOn f U) {inf : Bool}
    (hinf : inf = true → (f '' U).Infinite)
    (hrep : inf = false → Box.Represents (rs.map Ready.box) U ∧ Box.Retained (rs.map Ready.box)) :
    ClassifiesAs (f '' U) (mergedExec f inf cost rs).decision := by
  cases inf with
  | true => exact hinf rfl
  | false =>
    rw [mergedExec_false_decision]
    obtain ⟨h1, h2⟩ := hrep rfl
    exact ClassifiesAs.image (boundedExecution_classify h1 h2 cost) hf

theorem ne_nil_of_represents {U : Set (Fin N → ℕ)}
    (hrep : Box.Represents (rs.map Ready.box) U) (hne : U.Nonempty) : rs ≠ [] := by
  rintro rfl
  exact hne.ne_empty (Box.represents_nil.1 (by simpa using hrep))

/-- Exactly uniform output on the relabelled set. -/
theorem mergedExec_uniform {U : Set (Fin N → ℕ)} (hf : Set.InjOn f U)
    (hrep : Box.Represents (rs.map Ready.box) U) (hne : U.Nonempty) :
    UniformOutput fairBits (mergedExec f false cost rs).sample (f '' U) := by
  rw [mergedExec_false_of_ne_nil f cost rs (ne_nil_of_represents hrep hne)]
  refine Uniform.ofTrial_uniform_of_decode .finite cost (represents_mapOn hrep hf) fun ω => ?_
  rw [wordLen_map, decode_map]
  show Option.map f ((sampler rs).result ω) = _
  rw [(sampler_spec rs ω).2]

/-- Almost sure termination. -/
theorem mergedExec_halts {U : Set (Fin N → ℕ)} (hrep : Box.Represents (rs.map Ready.box) U)
    (hne : U.Nonempty) : fairBits {ω | (mergedExec f false cost rs).sample ω = none} = 0 := by
  have hrs := ne_nil_of_represents hrep hne
  have h := boundedExecution_halts hrep hne cost
  rw [boundedExecution_of_ne_nil cost hrs] at h
  rw [mergedExec_false_of_ne_nil f cost rs hrs]
  simpa [Execution.ofTrial, mapTrial_output] using h

/-- The random phase costs exactly as much as the unrelabelled one. -/
theorem mergedExec_sampleCost (ω : ℕ → Bool) :
    (mergedExec f false cost rs).sampleCost ω = (boundedExecution cost rs).sampleCost ω := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [mergedExec, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
      boundedExecution_cons, Execution.ofTrial, mapTrial_totalCost]

theorem mergedExec_bitsRead (ω : ℕ → Bool) :
    (mergedExec f false cost rs).bitsRead ω = (boundedExecution cost rs).bitsRead ω := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [mergedExec, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
      boundedExecution_cons, Execution.ofTrial, mapTrial_totalUsed]

end Exec

/-! ## The branch union -/

/-- Box lists of all branches, concatenated in the order of `allSigns`, represent the union of the
branch fibers, provided each list represents its branch. -/
theorem represents_branches {bs : (Fin m → Bool) → List (Box (Fin (m + m + m + l) → ℕ))}
    (hbs : ∀ σ, Box.Represents (bs σ) (branchFiber A H b h σ)) :
    Box.Represents ((allSigns m).flatMap bs) (⋃ σ, branchFiber A H b h σ) := by
  have hU : (⋃ σ ∈ allSigns m, branchFiber A H b h σ) = ⋃ σ, branchFiber A H b h σ := by
    ext; simp [mem_allSigns]
  rw [← hU]
  exact represents_flatMap (nodup_allSigns m) (fun σ _ => hbs σ)
    fun σ _ τ _ hστ => disjoint_branchFiber hστ

/-! ## The algorithm over the branch procedures -/

section Algorithm

open LinearFiber.TrialCost.Family LinearFiber.Bounded

/-- Procedures for the branches of the fixed system `(A, H)`.
* `bounded σ`: the bounded standard-form procedure for the branch matrix `signMat A H σ`, run when
  the cone of that matrix is trivial (then every branch relaxation is bounded).
* `coneNonempty σ r`: a deterministic emptiness test for branches whose cone is not trivial; a
  nonempty fiber is then infinite. It is supplied by the theorem on a fixed matrix.
* `rhsTime`: the time to form the `2^m` branch right-hand sides from the input. -/
structure Ingredients (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ) where
  bounded : ∀ σ : Fin m → Bool, PreparedFamily (signMat A H σ)
  coneNonempty : (Fin m → Bool) → (Fin (k + l + m + m) → ℤ) → Bool
  coneNonempty_iff : ∀ σ, Cone.fiberTrivial (signMat A H σ) = false →
    ∀ r, coneNonempty σ r = true ↔ (fiber (signMat A H σ) r).Nonempty
  coneTime : (Fin m → Bool) → (Fin (k + l + m + m) → ℤ) → ℕ
  coneConst : ℕ
  coneTime_le : ∀ σ r, coneTime σ r ≤ coneConst * inputLen r
  rhsTime : (Fin k → ℤ) → (Fin l → ℤ) → ℕ
  rhsConst : ℕ
  rhsTime_le : ∀ b h, rhsTime b h ≤ rhsConst * inputLen (Fin.append b h)

variable (I : Ingredients A H)

/-- The cone of the branch `σ` is trivial; fixed data. -/
def trivialBranch (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)
    (σ : Fin m → Bool) : Bool :=
  Cone.fiberTrivial (signMat A H σ)

namespace Ingredients

/-- The prepared boxes of the branch `σ`: those of the bounded procedure on a trivial cone, none
otherwise. -/
noncomputable def branchReady (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) :
    List (Ready (m + m + m + l)) :=
  if trivialBranch A H σ then (I.bounded σ).branches (signRhs b h σ) else []

/-- Some branch with a nontrivial cone is nonempty, hence infinite. -/
def anyInfinite (b : Fin k → ℤ) (h : Fin l → ℤ) : Bool :=
  decide (∃ σ, trivialBranch A H σ = false ∧ I.coneNonempty σ (signRhs b h σ) = true)

/-- Deterministic time spent on the branch `σ`. -/
noncomputable def branchTime (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) : ℕ :=
  if trivialBranch A H σ then (I.bounded σ).prepTime (signRhs b h σ)
  else I.coneTime σ (signRhs b h σ)

/-- Deterministic time: forming the branch right-hand sides and running every branch. -/
noncomputable def decideTime (b : Fin k → ℤ) (h : Fin l → ℤ) : ℕ :=
  I.rhsTime b h + ∑ σ, I.branchTime b h σ

/-- The single list of prepared boxes of all branches. -/
noncomputable def readyList (b : Fin k → ℤ) (h : Fin l → ℤ) : List (Ready (m + m + m + l)) :=
  (allSigns m).flatMap (I.branchReady b h)

/-- **The algorithm for `ineqSet A H b h`.** Classify every branch; answer `infinite` if a branch
is infinite; otherwise draw one padded proposal over the boxes of all finite branches, restarted
until success, and return `x⁺ - x⁻`. -/
noncomputable def run (p : (Fin k → ℤ) × (Fin l → ℤ)) : Execution (Fin m → ℤ) :=
  mergedExec conv (I.anyInfinite p.1 p.2) (I.decideTime p.1 p.2) (I.readyList p.1 p.2)

variable {I}

theorem fiber_eq_empty_of_not_anyInfinite {σ : Fin m → Bool}
    (hinf : I.anyInfinite b h = false) (hσ : trivialBranch A H σ = false) :
    branchFiber A H b h σ = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← I.coneNonempty_iff σ hσ]
  intro hne
  simp only [anyInfinite, decide_eq_false_iff_not, not_exists, not_and] at hinf
  exact hinf σ hσ hne

theorem branchReady_represents {σ : Fin m → Bool} (hinf : I.anyInfinite b h = false) :
    Box.Represents ((I.branchReady b h σ).map Ready.box) (branchFiber A H b h σ) ∧
      Box.Retained ((I.branchReady b h σ).map Ready.box) := by
  unfold branchReady
  cases hσ : trivialBranch A H σ
  · simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil]
    exact ⟨Box.represents_nil.2 (fiber_eq_empty_of_not_anyInfinite hinf hσ),
      fun B hB => by simp at hB⟩
  · simp only [↓reduceIte]
    rw [(I.bounded σ).boxes_eq]
    have hb := Cone.isBounded_relax (b := signRhs b h σ) hσ
    exact ⟨Partition.partitionBoxes_represents hb, Partition.partitionBoxes_retained hb⟩

theorem readyList_map_box :
    (I.readyList b h).map Ready.box =
      (allSigns m).flatMap fun σ => (I.branchReady b h σ).map Ready.box := by
  simp [readyList, List.map_flatMap]

theorem readyList_represents (hinf : I.anyInfinite b h = false) :
    Box.Represents ((I.readyList b h).map Ready.box) (⋃ σ, branchFiber A H b h σ) ∧
      Box.Retained ((I.readyList b h).map Ready.box) := by
  rw [readyList_map_box]
  exact ⟨represents_branches fun σ => (branchReady_represents hinf).1,
    retained_flatMap fun σ _ => (branchReady_represents hinf).2⟩

theorem infinite_of_anyInfinite (hinf : I.anyInfinite b h = true) :
    (ineqSet A H b h).Infinite := by
  simp only [anyInfinite, decide_eq_true_eq] at hinf
  obtain ⟨σ, hσ, hne⟩ := hinf
  have hne' := (I.coneNonempty_iff σ hσ _).1 hne
  have hσinf : (branchFiber A H b h σ).Infinite := (Cone.fiber_infinite_iff hne').2 hσ
  rw [← image_conv_iUnion]
  exact (Set.infinite_image_iff injOn_conv).2
    (hσinf.mono (Set.subset_iUnion (fun τ => branchFiber A H b h τ) σ))

/-- Correct deterministic classification of `ineqSet A H b h` for every input. -/
theorem run_classify (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    ClassifiesAs (ineqSet A H p.1 p.2) (I.run p).decision := by
  rw [← image_conv_iUnion]
  exact mergedExec_classify injOn_conv
    (fun hi => (image_conv_iUnion (A := A) (H := H)).symm ▸ infinite_of_anyInfinite hi)
    readyList_represents

theorem not_anyInfinite_of_finite (hf : (ineqSet A H b h).Finite) : I.anyInfinite b h = false := by
  cases hi : I.anyInfinite b h
  · rfl
  · exact absurd hf (infinite_of_anyInfinite hi)

theorem iUnion_nonempty_of_nonempty (hne : (ineqSet A H b h).Nonempty) :
    (⋃ σ, branchFiber A H b h σ).Nonempty := by
  rw [← image_conv_iUnion] at hne
  exact hne.of_image

/-- Exactly uniform output on every finite nonempty `ineqSet A H b h`. -/
theorem run_uniform (p : (Fin k → ℤ) × (Fin l → ℤ)) (hf : (ineqSet A H p.1 p.2).Finite)
    (hne : (ineqSet A H p.1 p.2).Nonempty) :
    UniformOutput fairBits (I.run p).sample (ineqSet A H p.1 p.2) := by
  have hinf := not_anyInfinite_of_finite (I := I) hf
  unfold run
  rw [hinf, ← image_conv_iUnion]
  exact mergedExec_uniform injOn_conv (readyList_represents hinf).1
    (iUnion_nonempty_of_nonempty hne)

/-- Almost sure termination on every finite nonempty `ineqSet A H b h`. -/
theorem run_halts (p : (Fin k → ℤ) × (Fin l → ℤ)) (hf : (ineqSet A H p.1 p.2).Finite)
    (hne : (ineqSet A H p.1 p.2).Nonempty) :
    fairBits {ω | (I.run p).sample ω = none} = 0 := by
  have hinf := not_anyInfinite_of_finite (I := I) hf
  unfold run
  rw [hinf]
  exact mergedExec_halts (readyList_represents hinf).1 (iUnion_nonempty_of_nonempty hne)


/-! ### Deterministic time -/

/-- Constant factor of the deterministic phase. -/
noncomputable def decideConst (I : Ingredients A H) : ℕ :=
  I.rhsConst + (∑ σ, ((I.bounded σ).prepConst + I.coneConst)) * (1 + 3 * m)

theorem branchTime_le (σ : Fin m → Bool) :
    I.branchTime b h σ ≤ ((I.bounded σ).prepConst + I.coneConst) *
      ((1 + 3 * m) * inputLen (Fin.append b h)) := by
  have hl := inputLen_signRhs_le b h σ
  unfold branchTime
  split_ifs
  · calc (I.bounded σ).prepTime (signRhs b h σ)
        ≤ (I.bounded σ).prepConst * inputLen (signRhs b h σ) := (I.bounded σ).prepTime_le _
      _ ≤ ((I.bounded σ).prepConst + I.coneConst) * ((1 + 3 * m) * inputLen (Fin.append b h)) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) hl
  · calc I.coneTime σ (signRhs b h σ) ≤ I.coneConst * inputLen (signRhs b h σ) := I.coneTime_le _ _
      _ ≤ ((I.bounded σ).prepConst + I.coneConst) * ((1 + 3 * m) * inputLen (Fin.append b h)) :=
        Nat.mul_le_mul (Nat.le_add_left _ _) hl

/-- The deterministic phase (all `2^m` branches) takes `O_{A,H}(L)` time. -/
theorem decideTime_le (b : Fin k → ℤ) (h : Fin l → ℤ) :
    I.decideTime b h ≤ I.decideConst * inputLen (Fin.append b h) := by
  have h1 := I.rhsTime_le b h
  have h2 : ∑ σ, I.branchTime b h σ ≤
      ∑ σ, ((I.bounded σ).prepConst + I.coneConst) * ((1 + 3 * m) * inputLen (Fin.append b h)) :=
    Finset.sum_le_sum fun σ _ => branchTime_le σ
  rw [← Finset.sum_mul] at h2
  unfold decideTime decideConst
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-! ### Expected sampling time -/

/-- Common lower bound on the valid fractions of the boxes of all branches. -/
noncomputable def minDensityAll (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ) : ℝ :=
  Finset.univ.inf' ⟨fun _ => false, Finset.mem_univ _⟩
    fun σ : Fin m → Bool => Partition.minDensity (signMat A H σ)

theorem minDensityAll_pos : 0 < minDensityAll A H :=
  (Finset.lt_inf'_iff _).2 fun _ _ => Partition.minDensity_pos _

theorem minDensityAll_le (σ : Fin m → Bool) :
    minDensityAll A H ≤ Partition.minDensity (signMat A H σ) :=
  Finset.inf'_le _ (Finset.mem_univ σ)

/-- Bound on the number of boxes of one branch. -/
noncomputable def boxCountAll (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ) : ℕ :=
  ∑ σ : Fin m → Bool, Partition.maxBoxCount (signMat A H σ)

/-- Bound on the code weights. -/
noncomputable def weightAll (I : Ingredients A H) : ℕ := ∑ σ, poolMaxWeight (I.bounded σ).codePool

/-- Bound on the tape length factors. -/
noncomputable def lenAll (I : Ingredients A H) : ℕ := ∑ σ, (I.bounded σ).lenConst

theorem le_sum_univ {ι : Type*} [Fintype ι] (f : ι → ℕ) (i : ι) : f i ≤ ∑ j, f j :=
  Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)

theorem mem_readyList {r : Ready (m + m + m + l)} (hr : r ∈ I.readyList b h) :
    ∃ σ, trivialBranch A H σ = true ∧ r ∈ (I.bounded σ).branches (signRhs b h σ) := by
  obtain ⟨σ, -, hr⟩ := List.mem_flatMap.1 hr
  unfold branchReady at hr
  split_ifs at hr with hσ
  · exact ⟨σ, hσ, hr⟩
  · simp at hr

theorem length_readyList_le : (I.readyList b h).length ≤ 2 ^ m * boxCountAll A H := by
  rw [← length_allSigns m]
  refine length_flatMap_le fun σ _ => ?_
  unfold branchReady
  split_ifs
  · exact ((I.bounded σ).branches_length_le _).trans
      (le_sum_univ (fun τ => Partition.maxBoxCount (signMat A H τ)) σ)
  · simp

theorem readyList_densityBound :
    Box.DensityBound ((I.readyList b h).map Ready.box) (minDensityAll A H) := by
  rw [readyList_map_box]
  refine densityBound_flatMap fun σ _ => ?_
  unfold branchReady
  split_ifs with hσ
  · rw [(I.bounded σ).boxes_eq]
    intro B hB
    have := Partition.partitionBoxes_densityBound
      (Cone.isBounded_relax (b := signRhs b h σ) hσ) B hB
    exact (mul_le_mul_of_nonneg_right (minDensityAll_le σ) (Nat.cast_nonneg _)).trans this
  · intro B hB; simp at hB

theorem readyList_maxDim_le : Box.maxDim ((I.readyList b h).map Ready.box) ≤ m + m + m + l := by
  refine maxDim_le fun B hB => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hB
  obtain ⟨σ, -, hr⟩ := mem_readyList hr
  have hB' : r.box ∈ Partition.partitionBoxes (signMat A H σ) (signRhs b h σ) := by
    rw [← (I.bounded σ).boxes_eq]; exact List.mem_map_of_mem hr
  exact (Box.dim_le_maxDim hB').trans
    ((Partition.partitionBoxes_maxDim_le _ _).trans (Partition.kernelDim_le _))

/-- Constant factor of one trial. -/
noncomputable def trialConst (I : Ingredients A H) : ℕ :=
  uniformTrialConst I.weightAll (2 ^ m * boxCountAll A H) * (I.lenAll * (1 + 3 * m))

theorem readyList_cost_le (ω : Cost.Stream) :
    (sampler (I.readyList b h)).cost ω ≤ I.trialConst * inputLen (Fin.append b h) := by
  have hn : 1 ≤ I.lenAll * (1 + 3 * m) * inputLen (Fin.append b h) := by
    have h1 : 1 ≤ I.lenAll := by
      have := (I.bounded fun _ => false).lenConst_pos
      exact this.trans_le (le_sum_univ (fun σ => (I.bounded σ).lenConst) _)
    have h2 := one_le_inputLen (Fin.append b h)
    have : 1 ≤ I.lenAll * (1 + 3 * m) := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  have hc := sampler_cost_le_uniform length_readyList_le
    (fun r hr => by
      obtain ⟨σ, -, hr⟩ := mem_readyList hr
      exact (weight_le_poolMaxWeight ((I.bounded σ).codes_mem _ r hr)).trans
        (le_sum_univ (fun σ => poolMaxWeight (I.bounded σ).codePool) σ))
    hn
    (fun r hr => by
      obtain ⟨σ, -, hr⟩ := mem_readyList hr
      calc r.cs.length ≤ (I.bounded σ).lenConst * inputLen (signRhs b h σ) :=
            (I.bounded σ).tape_len_le _ r hr
        _ ≤ I.lenAll * ((1 + 3 * m) * inputLen (Fin.append b h)) :=
            Nat.mul_le_mul (le_sum_univ (fun σ => (I.bounded σ).lenConst) σ)
              (inputLen_signRhs_le b h σ)
        _ = I.lenAll * (1 + 3 * m) * inputLen (Fin.append b h) := by ring)
    ω
  calc (sampler (I.readyList b h)).cost ω
      ≤ uniformTrialConst I.weightAll (2 ^ m * boxCountAll A H) *
          (I.lenAll * (1 + 3 * m) * inputLen (Fin.append b h)) := hc
    _ = I.trialConst * inputLen (Fin.append b h) := by unfold trialConst; ring

/-- Constant factor of the expected sampling time. -/
noncomputable def sampleConst (I : Ingredients A H) : ℕ :=
  ⌈((2 : ℝ) ^ (m + m + m + l + 1) * (2 ^ m * boxCountAll A H : ℕ)) / minDensityAll A H⌉₊ *
    I.trialConst

/-- Expected sampling time `O_{A,H}(L)` on every finite nonempty `ineqSet A H b h`. -/
theorem run_sample_le (p : (Fin k → ℤ) × (Fin l → ℤ)) (hf : (ineqSet A H p.1 p.2).Finite)
    (hne : (ineqSet A H p.1 p.2).Nonempty) :
    ∫⁻ ω, (I.run p).sampleCost ω ∂fairBits ≤
      ((I.sampleConst * inputLen (Fin.append p.1 p.2) : ℕ) : ℝ≥0∞) := by
  have hinf := not_anyInfinite_of_finite (I := I) hf
  unfold run
  rw [hinf]
  simp_rw [mergedExec_sampleCost]
  have := boundedExecution_sampleCost_le (readyList_represents hinf).1
    (iUnion_nonempty_of_nonempty hne) minDensityAll_pos readyList_densityBound
    readyList_maxDim_le length_readyList_le readyList_cost_le (I.decideTime p.1 p.2)
  refine this.trans (le_of_eq ?_)
  unfold sampleConst
  push_cast
  ring

/-- **Theorem (fixed linear constraints), relative to branch procedures.** For every input `(b, h)`
the algorithm `I.run` classifies `ineqSet A H b h` in deterministic `O_{A,H}(L)` time, and on a
finite nonempty set returns an exactly uniform point, halts almost surely and has expected
sampling time `O_{A,H}(L)`. -/
theorem ineqStatement_run (I : Ingredients A H) : IneqStatement A H I.run where
  classify := run_classify
  decide_linear := ⟨I.decideConst, fun p => by
    simp only [run, mergedExec_decideCost]
    exact decideTime_le p.1 p.2⟩
  uniform := run_uniform
  halts := run_halts
  sample_linear := ⟨I.sampleConst, run_sample_le⟩

/-- Empty and infinite answers read no random bits and cost nothing after the deterministic
phase. -/
theorem run_random_of_ne_finite {p : (Fin k → ℤ) × (Fin l → ℤ)}
    (hd : (I.run p).decision ≠ .finite) (ω : ℕ → Bool) :
    (I.run p).sample ω = none ∧ (I.run p).sampleCost ω = 0 ∧ (I.run p).bitsRead ω = 0 := by
  unfold run at hd ⊢
  cases hi : I.anyInfinite p.1 p.2
  · rw [hi] at hd
    have hnil : I.readyList p.1 p.2 = [] := by
      by_contra hne
      rw [mergedExec_false_decision] at hd
      exact hd ((boundedExecution_decision_eq_finite_iff _ _).2 hne)
    rw [hnil]
    exact mergedExec_false_nil _ _ _
  · exact mergedExec_true_random _ _ _ _

/-- Expected total time, classification included, is `O_{A,H}(L)` for every input. -/
theorem totalTime_run_le (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    ∫⁻ ω, totalTime (I.run p) ω ∂fairBits ≤
      (((I.decideConst + I.sampleConst) * inputLen (Fin.append p.1 p.2) : ℕ) : ℝ≥0∞) := by
  have hd : (I.run p).decideCost ≤ I.decideConst * inputLen (Fin.append p.1 p.2) := by
    simp only [run, mergedExec_decideCost]
    exact decideTime_le p.1 p.2
  by_cases hfin : (I.run p).decision = .finite
  · have hc := run_classify (I := I) p
    rw [hfin] at hc
    refine (lintegral_totalTime_le _ (run_sample_le p hc.1 hc.2)).trans ?_
    rw [Nat.add_mul, Nat.cast_add]
    exact add_le_add_left (by exact_mod_cast hd) _
  · have h0 : ∀ ω, totalTime (I.run p) ω = ((I.run p).decideCost : ℝ≥0∞) := fun ω => by
      simp [totalTime, (run_random_of_ne_finite hfin ω).2.1]
    simp_rw [h0]
    rw [lintegral_const, measure_univ, mul_one]
    exact_mod_cast hd.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

end Ingredients

end Algorithm


/-! ## The concrete algorithm -/

section Concrete

open LinearFiber.Bounded

variable (A H)

/-- Constant of the cone tests of all branches. -/
noncomputable def coneConstAll : ℕ :=
  ∑ σ : Fin m → Bool, Classical.choose (Main.auxTime_le (signMat A H σ))

/-- The branch procedures given by the bounded standard form and by the theorem on a fixed matrix:
on a trivial cone the program `Bounded.stdProg (signMat A H σ)` on
`Bounded.prepInput (signMat A H σ) (signRhs b h σ)`; on a nontrivial cone the program
`Main.auxProg (signMat A H σ)` on `Main.mainInput (signMat A H σ) (signRhs b h σ)`, whose
register bit is the emptiness test. The branch input tapes are the input (the convention of the
theorem on a fixed matrix: a fixed injective layout of `(b, h)` of length `O_{A,H}(L)` for each of
the `2^m` fixed programs), so no time is charged for forming them. -/
noncomputable def ingredients : Ingredients A H where
  bounded σ := standardFamily (signMat A H σ)
  coneNonempty σ r := (Main.auxStage (signMat A H σ)).bit (Main.inputTape (signMat A H σ) r)
  coneNonempty_iff _ _ r := Main.auxStage_bit _ r
  coneTime σ r := Main.auxTime (signMat A H σ) r
  coneConst := coneConstAll A H
  coneTime_le σ r :=
    (Classical.choose_spec (Main.auxTime_le (signMat A H σ)) r).trans
      (Nat.mul_le_mul_right _
        (Ingredients.le_sum_univ (fun τ => Classical.choose (Main.auxTime_le (signMat A H τ))) σ))
  rhsTime _ _ := 0
  rhsConst := 0
  rhsTime_le _ _ := (Nat.zero_mul _).symm.le

/-- **The algorithm for `{x ∈ ℤ^m : A x = b, H x ≤ h}`.** -/
noncomputable def signedExec (p : (Fin k → ℤ) × (Fin l → ℤ)) : Execution (Fin m → ℤ) :=
  (ingredients A H).run p

/-- **Theorem (fixed linear constraints)** (`results:ineq`). For fixed `A, H` and every input
`(b, h)`, `signedExec A H` classifies `ineqSet A H b h` as empty, finite nonempty or infinite in
deterministic `O_{A,H}(L)` bit time; on a finite nonempty set it returns an exactly uniform
member, terminates almost surely and has expected sampling time `O_{A,H}(L)`. -/
theorem ineqStatement_signedExec : IneqStatement A H (signedExec A H) :=
  (ingredients A H).ineqStatement_run

/-- Expected total time, classification included, is `O_{A,H}(L)` for every input. -/
theorem totalTime_signedExec_linear :
    ∃ C : ℕ, ∀ p : (Fin k → ℤ) × (Fin l → ℤ),
      ∫⁻ ω, totalTime (signedExec A H p) ω ∂fairBits ≤
        ((C * inputLen (Fin.append p.1 p.2) : ℕ) : ℝ≥0∞) :=
  ⟨_, (ingredients A H).totalTime_run_le⟩

variable {A H}

/-- The deterministic phase is the sum of the run times of the branch programs. -/
theorem signedExec_decideCost (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    (signedExec A H p).decideCost = ∑ σ, (ingredients A H).branchTime p.1 p.2 σ := by
  simp [signedExec, Ingredients.run, Ingredients.decideTime, ingredients]

open Classical in
/-- Each branch time is the exact time of a run of a fixed bit program (05), depending only on
`A`, `H` and `σ`, on the branch input tape; no random bits are read. On a trivial cone the
register bit says whether the branch is nonempty (the trials read its output tape `stdOut`); on a
nontrivial cone it says whether the branch is nonempty, hence infinite. -/
theorem branch_runs (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) (ω : Cost.Stream) :
    (trivialBranch A H σ = true →
      Cost.Runs (stdProg (signMat A H σ)) (prepInput (signMat A H σ) (signRhs b h σ))
        ω ⟨Arithmetic.rest (stdOut (signMat A H σ) (signRhs b h σ)) [], [],
          decide ((branchFiber A H b h σ).Nonempty)⟩
        0 ((ingredients A H).branchTime b h σ)) ∧
    (trivialBranch A H σ = false →
      Cost.Runs (Main.auxProg (signMat A H σ)) (Main.mainInput (signMat A H σ) (signRhs b h σ)) ω
        ⟨Arithmetic.rest ((Main.auxStage (signMat A H σ)).out
            (Main.inputTape (signMat A H σ) (signRhs b h σ))) [], [],
          decide ((branchFiber A H b h σ).Nonempty)⟩
        0 ((ingredients A H).branchTime b h σ)) := by
  refine ⟨fun hσ => ?_, fun hσ => ?_⟩
  · obtain ⟨_, _, _, hst⟩ := bounded_standard_form (signMat A H σ)
    have hb := Cone.isBounded_relax (b := signRhs b h σ) hσ
    have hr := (hst (signRhs b h σ) hb).1 ω
    have hdec := (hst (signRhs b h σ) hb).2.2.2.2.1
    have hbit : decide (((standardFamily (signMat A H σ)).exec (signRhs b h σ)).decision ≠ .empty)
        = decide ((branchFiber A H b h σ).Nonempty) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, Set.nonempty_iff_ne_empty]
      exact not_congr hdec
    have ht : ((standardFamily (signMat A H σ)).exec (signRhs b h σ)).decideCost =
        (ingredients A H).branchTime b h σ := by
      simp [Ingredients.branchTime, hσ, ingredients, PreparedFamily.exec]
    rw [hbit, ht] at hr
    exact hr
  · have hr := Main.auxProg_runs (signMat A H σ) (signRhs b h σ) ω
    have hbit : (Main.auxStage (signMat A H σ)).bit
        (Main.inputTape (signMat A H σ) (signRhs b h σ)) =
          decide ((branchFiber A H b h σ).Nonempty) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact Main.auxStage_bit _ _
    have ht : Main.auxTime (signMat A H σ) (signRhs b h σ) =
        (ingredients A H).branchTime b h σ := by
      simp [Ingredients.branchTime, hσ, ingredients]
    rw [hbit, ht] at hr
    exact hr

end Concrete

/-! ## Boundary examples -/

section Examples

/-- One variable, the single inequality `x ≤ h`: the branch matrices. Columns `x⁺, x⁻, t, s`;
rows `x⁺ - x⁻ + s = h`, the sign row, `x⁻ - t = [σ]`. -/
example : signMat (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] ![false] =
    !![1, -1, 0, 1; 0, 1, 0, 0; 0, 1, -1, 0] := by decide
example : signMat (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] ![true] =
    !![1, -1, 0, 1; 1, 0, 0, 0; 0, 1, -1, 0] := by decide
example : signRhs (m := 1) (0 : Fin 0 → ℤ) ![5] ![true] = ![5, 0, 1] := by decide

/-- `x = 0` lies only on the nonnegative branch, with the unique variables `(0, 0, 0, h)`. With
`x = u - v` and free `u, v ≥ 0` it would have one representation `(t, t)` for every `t`. -/
example : encode !![(1 : ℤ)] ![5] ![0] = ![0, 0, 0, 5] := by decide
example : signOf ![(0 : ℤ)] = ![false] := by decide

/-- `x = -3` lies on the negative branch: `x⁻ = 3`, `t = 2`, slack `5 - (-3) = 8`. -/
example : encode !![(1 : ℤ)] ![5] ![-3] = ![0, 3, 2, 8] := by decide
example : signOf ![(-3 : ℤ)] = ![true] := by decide
example :
    ![0, 3, 2, 8] ∈ branchFiber (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] 0 ![5] ![true] := by
  rw [mem_fiber]; decide

/-- `x = -1` gives `t = 0`; the encoding of `-1` on the nonnegative branch would need `x⁻ = 0`. -/
example : encode !![(1 : ℤ)] ![5] ![-1] = ![0, 1, 0, 6] := by decide
example :
    ![0, 1, 0, 6] ∉ branchFiber (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] 0 ![5] ![false] := by
  rw [mem_fiber]; decide

/-- The tuple `(0, 0, 0, 5)` is not a point of the negative branch: `x⁻ - t = 1` fails. -/
example :
    ![0, 0, 0, 5] ∉ branchFiber (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] 0 ![5] ![true] := by
  rw [mem_fiber]; decide

/-- Combining classes: one infinite branch makes the union infinite; empty branches are ignored. -/
example : combineClass ![FiberClass.empty, .finite, .infinite] = .infinite := by decide
example : combineClass ![FiberClass.empty, .finite, .empty] = .finite := by decide
example : combineClass ![FiberClass.empty, .empty] = .empty := by decide
/-- No branch at all is impossible (`2^m ≥ 1`), but the empty family is classified as empty. -/
example : combineClass (Fin.elim0 : Fin 0 → FiberClass) = .empty := by decide

/-- No variables: one branch, the empty pattern. -/
example : allSigns 0 = [Fin.elim0] := by
  have h := length_allSigns 0
  match hl : allSigns 0, h with
  | [σ], _ => congr 1; funext i; exact i.elim0

/-- `x ≤ 5` alone: the nonnegative branch (`0 ≤ x ≤ 5`) has a trivial cone, the negative branch
(`x ≤ -1`) does not, and it is nonempty, so the set is infinite. -/
example : trivialBranch (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] ![false] = true := by
  decide +kernel
example : trivialBranch (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] ![true] = false := by
  decide +kernel

/-- `-2 ≤ x ≤ 3`: both branches have a trivial cone, so both are handled by the bounded procedure
and their boxes are merged into one list. -/
example : ∀ σ, trivialBranch (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] σ = true := by
  decide +kernel

/-- `x ≤ 5` (one variable, no equation): `signedExec` answers `infinite` and reads no random
bits. -/
example : (signedExec (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] (0, ![5])).decision =
    .infinite := by
  have hne : (ineqSet (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] 0 ![5]).Nonempty :=
    ⟨![0], by simp [ineqSet]⟩
  have hinf := (Cone.ineqSet_infinite_iff hne).2 (by decide +kernel)
  exact ((ingredients _ _).run_classify _).unique (c' := .infinite) hinf

/-- `-2 ≤ x ≤ 3`: `finite`, six points, each returned with probability `1/6`. -/
theorem ineqSet_interval :
    ineqSet (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] 0 ![3, 2] =
      (fun t : ℤ => ![t]) '' Set.Icc (-2) 3 := by
  ext x
  simp only [ineqSet, Set.mem_ofPred_eq, Fin.forall_fin_two, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨x 0, ⟨?_, ?_⟩, funext fun i => ?_⟩
    · simp [mulVec, dotProduct] at h2; omega
    · simpa [mulVec, dotProduct] using h1
    · fin_cases i; rfl
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    refine ⟨Subsingleton.elim _ _, ?_, ?_⟩ <;> simp [mulVec, dotProduct] <;> omega

example : (signedExec (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] (0, ![3, 2])).decision =
    .finite := by
  have hf := Cone.ineqSet_finite (b := 0) (h := ![3, 2]) (by decide +kernel :
    Cone.coneTrivial (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] = true)
  have hne : (ineqSet (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] 0 ![3, 2]).Nonempty := by
    rw [ineqSet_interval]; exact ⟨![0], 0, by norm_num, rfl⟩
  exact ((ingredients _ _).run_classify _).unique (c' := .finite) ⟨hf, hne⟩

example : (ineqSet (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] 0 ![3, 2]).ncard = 6 := by
  rw [ineqSet_interval, Set.ncard_image_of_injective _ fun a b h => by simpa using congrFun h 0]
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_Icc]
  rfl

/-- `3 ≤ x ≤ 2`: `empty`, no random bits. -/
theorem ineqSet_reversed :
    ineqSet (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] 0 ![2, -3] = ∅ := by
  ext x
  simp only [ineqSet, Set.mem_ofPred_eq, Fin.forall_fin_two, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, h1, h2⟩
  simp [mulVec, dotProduct] at h1 h2
  omega

example : (signedExec (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] (0, ![2, -3])).decision =
    .empty := by
  exact ((ingredients _ _).run_classify _).unique (c' := .empty) ineqSet_reversed

example (ω : ℕ → Bool) :
    (signedExec (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] (0, ![2, -3])).bitsRead ω = 0 := by
  refine ((ingredients _ _).run_random_of_ne_finite ?_ ω).2.2
  rw [(Ingredients.run_classify (I := ingredients _ _) (0, ![2, -3])).unique (c' := .empty)
    ineqSet_reversed]
  decide

/-- No variables, one inequality `0 ≤ h`: the single empty vector when `h ≥ 0`, nothing when
`h < 0`. -/
example : (signedExec (0 : Matrix (Fin 0) (Fin 0) ℤ) (0 : Matrix (Fin 1) (Fin 0) ℤ)
    (0, ![0])).decision = .finite := by
  have hS : ineqSet (0 : Matrix (Fin 0) (Fin 0) ℤ) (0 : Matrix (Fin 1) (Fin 0) ℤ) 0 ![0] =
      Set.univ := by
    ext x; simp [ineqSet]
  exact ((ingredients _ _).run_classify _).unique (c' := .finite)
    ⟨hS ▸ Set.finite_univ, hS ▸ Set.univ_nonempty⟩

example : (signedExec (0 : Matrix (Fin 0) (Fin 0) ℤ) (0 : Matrix (Fin 1) (Fin 0) ℤ)
    (0, ![-1])).decision = .empty := by
  have hS : ineqSet (0 : Matrix (Fin 0) (Fin 0) ℤ) (0 : Matrix (Fin 1) (Fin 0) ℤ) 0 ![-1] = ∅ := by
    ext x; simp [ineqSet]
  exact ((ingredients _ _).run_classify _).unique (c' := .empty) hS

/-- Two variables: four disjoint branches. -/
example : (allSigns 2).length = 4 := length_allSigns 2

/-- The branch right-hand side for `b = (7)`, `h = (-2, 3)`, two variables. -/
example : signRhs ![(7 : ℤ)] ![-2, 3] ![true, false] = ![7, -2, 3, 0, 0, 1, 0] := by decide
example : inputLen (signRhs ![(7 : ℤ)] ![-2, 3] ![true, false]) = 16 := by decide
example : inputLen (Fin.append ![(7 : ℤ)] ![-2, 3]) = 11 := by decide

end Examples

end LinearFiber.Signed
