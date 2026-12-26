module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Common types and statements

Shared vocabulary of the library.

* `fiber A b` is the integer fiber `{x ∈ ℕ^m : A x = b}`, `relax A b` its real relaxation and
  `ineqSet A H b h` the set `{x ∈ ℤ^m : A x = b, H x ≤ h}`.
* `FiberClass` and `ClassifiesAs` give the three-way classification (empty, finite nonempty,
  infinite).
* `inputLen b` is the bit length `L` of a right-hand side in signed binary, with delimiters.
* `Box` is an integer box whose number of coordinates depends on the box, with a validity test and
  an output map; `Box.Represents` says that a list of boxes partitions a set through the valid
  tuples. The empty list and a box without coordinates (one empty tuple) are different objects:
  the first represents `∅`, the second a single point.
* `AffineBox` is a box whose output is `(g + G y) / D`, valid when this is integral and
  nonnegative.
* `fairBits` is the law of a stream of independent fair bits, `Trial` a procedure that reads a
  finite prefix of a stream, and `Trial.output`, `Trial.totalCost`, `Trial.totalUsed` describe
  restarting it on the unread bits until it succeeds.
* `Execution` is the observable behaviour of an algorithm on one input and `SamplerSpec` the
  guarantees of the main theorems: correct deterministic classification in linear time, exactly
  uniform output, almost sure termination, linear expected time. `FairBitSpec` is the bound
  `log₂ |F| + O(1)` on the expected number of fair bits.

The cost fields of `Trial` and `Execution` are not tied to any program here. A final theorem must
take them from the execution semantics of one fixed program (bit-operation cost model); a bare
`∃ run, SamplerSpec F len run` says nothing about algorithms.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace LinearFiber

/-! ## Integer fibers and their relaxations -/

section Fibers

variable {k l m : ℕ}

/-- The integer fiber `F_A(b) = {x ∈ ℕ^m : A x = b}`. -/
def fiber (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) : Set (Fin m → ℕ) :=
  {x | A *ᵥ (fun j => (x j : ℤ)) = b}

theorem mem_fiber {A : Matrix (Fin k) (Fin m) ℤ} {b : Fin k → ℤ} {x : Fin m → ℕ} :
    x ∈ fiber A b ↔ A *ᵥ (fun j => (x j : ℤ)) = b := Iff.rfl

/-- The real relaxation `P_A(b) = {x ∈ ℝ^m : A x = b, x ≥ 0}`. -/
def relax (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) : Set (Fin m → ℝ) :=
  {x | A.map (Int.cast : ℤ → ℝ) *ᵥ x = (fun i => (b i : ℝ)) ∧ ∀ j, 0 ≤ x j}

theorem mem_relax {A : Matrix (Fin k) (Fin m) ℤ} {b : Fin k → ℤ} {x : Fin m → ℝ} :
    x ∈ relax A b ↔ A.map (Int.cast : ℤ → ℝ) *ᵥ x = (fun i => (b i : ℝ)) ∧ ∀ j, 0 ≤ x j :=
  Iff.rfl

/-- Points of the fiber are points of the relaxation. -/
theorem cast_mem_relax {A : Matrix (Fin k) (Fin m) ℤ} {b : Fin k → ℤ} {x : Fin m → ℕ}
    (hx : x ∈ fiber A b) : (fun j => (x j : ℝ)) ∈ relax A b := by
  refine ⟨?_, fun j => Nat.cast_nonneg _⟩
  funext i
  have h := congrArg (fun v : Fin k → ℤ => ((v i : ℤ) : ℝ)) hx
  simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h
  simpa [mulVec, dotProduct] using h

/-- The set `{x ∈ ℤ^m : A x = b, H x ≤ h}` of the theorem on fixed linear constraints. -/
def ineqSet (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ) (b : Fin k → ℤ)
    (h : Fin l → ℤ) : Set (Fin m → ℤ) :=
  {x | A *ᵥ x = b ∧ ∀ i, (H *ᵥ x) i ≤ h i}

/-- The fiber is the case `H = -1`, `h = 0` of `ineqSet`. -/
theorem image_fiber_eq_ineqSet (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) :
    (fun (x : Fin m → ℕ) j => (x j : ℤ)) '' fiber A b = ineqSet A (-1 : Matrix (Fin m) (Fin m) ℤ) b 0 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨hy, fun i => ?_⟩
    simp [neg_mulVec]
  · rintro ⟨hx, hle⟩
    have hnn : ∀ j, 0 ≤ x j := fun j => by simpa [neg_mulVec] using hle j
    refine ⟨fun j => (x j).toNat, ?_, ?_⟩
    · have : (fun j => ((x j).toNat : ℤ)) = x := funext fun j => Int.toNat_of_nonneg (hnn j)
      show A *ᵥ (fun j => ((x j).toNat : ℤ)) = b
      rw [this]
      exact hx
    · funext j
      exact Int.toNat_of_nonneg (hnn j)

end Fibers

/-! ## Three-way classification -/

/-- Possible answers of the classification. -/
inductive FiberClass
  | empty
  | finite
  | infinite
  deriving DecidableEq, Repr

/-- `c` is the correct classification of `S`: `empty` means `S = ∅`, `finite` means finite and
nonempty, `infinite` means infinite. -/
def ClassifiesAs {α : Type*} (S : Set α) : FiberClass → Prop
  | .empty => S = ∅
  | .finite => S.Finite ∧ S.Nonempty
  | .infinite => S.Infinite

open Classical in
/-- The correct classification of a set. -/
noncomputable def classOf {α : Type*} (S : Set α) : FiberClass :=
  if S = ∅ then .empty else if S.Finite then .finite else .infinite

theorem classifiesAs_classOf {α : Type*} (S : Set α) : ClassifiesAs S (classOf S) := by
  unfold classOf
  split_ifs with h₁ h₂
  · exact h₁
  · exact ⟨h₂, Set.nonempty_iff_ne_empty.2 h₁⟩
  · exact h₂

theorem ClassifiesAs.eq_classOf {α : Type*} {S : Set α} {c : FiberClass}
    (h : ClassifiesAs S c) : c = classOf S := by
  unfold classOf
  cases c with
  | empty => simp [show S = ∅ from h]
  | finite =>
    obtain ⟨hf, hne⟩ := h
    simp [hne.ne_empty, hf]
  | infinite =>
    have hne : S ≠ ∅ := by
      rintro rfl
      exact (h : (∅ : Set α).Infinite) Set.finite_empty
    have hi : S.Infinite := h
    simpa [hne] using hi

/-- Exactly one answer is correct. -/
theorem classifiesAs_iff {α : Type*} {S : Set α} {c : FiberClass} :
    ClassifiesAs S c ↔ c = classOf S :=
  ⟨ClassifiesAs.eq_classOf, fun h => h ▸ classifiesAs_classOf S⟩

theorem ClassifiesAs.unique {α : Type*} {S : Set α} {c c' : FiberClass}
    (h : ClassifiesAs S c) (h' : ClassifiesAs S c') : c = c' :=
  h.eq_classOf.trans h'.eq_classOf.symm

/-! ## Input length -/

/-- Length of an integer in signed binary without leading zeroes, with its delimiter:
`1 + ⌈log₂ (1 + |z|)⌉`. The magnitude uses `Nat.size`, which is `0` at `0`. -/
def intLen (z : ℤ) : ℕ := 1 + z.natAbs.size

/-- The input length `L = 1 + ∑ᵢ (1 + ⌈log₂ (1 + |bᵢ|)⌉)` of a tuple of integers. A pair of tuples
is encoded as `Fin.append`, see `inputLen_append`. -/
def inputLen {n : ℕ} (b : Fin n → ℤ) : ℕ := 1 + ∑ i, intLen (b i)

theorem one_le_inputLen {n : ℕ} (b : Fin n → ℤ) : 1 ≤ inputLen b := Nat.le_add_right _ _

theorem intLen_le_inputLen {n : ℕ} (b : Fin n → ℤ) (i : Fin n) : intLen (b i) ≤ inputLen b :=
  (Finset.single_le_sum (fun j _ => Nat.zero_le (intLen (b j))) (Finset.mem_univ i)).trans
    (Nat.le_add_left _ _)

/-- `intLen z - 1` is exactly `⌈log₂ (1 + |z|)⌉`. -/
theorem natAbs_lt_two_pow_intLen (z : ℤ) : z.natAbs < 2 ^ (intLen z - 1) := by
  simpa [intLen] using Nat.lt_size_self z.natAbs

theorem two_pow_le_natAbs {z : ℤ} (hz : z ≠ 0) : 2 ^ (intLen z - 2) ≤ z.natAbs := by
  have hs : 0 < z.natAbs.size := Nat.pos_of_ne_zero (by simpa [Nat.size_eq_zero] using hz)
  exact Nat.lt_size.1 (by simp only [intLen]; omega)

theorem natAbs_lt_two_pow_inputLen {n : ℕ} (b : Fin n → ℤ) (i : Fin n) :
    (b i).natAbs < 2 ^ inputLen b :=
  (natAbs_lt_two_pow_intLen (b i)).trans_le
    (Nat.pow_le_pow_right (by norm_num) ((Nat.sub_le _ _).trans (intLen_le_inputLen b i)))

theorem inputLen_append {n n' : ℕ} (b : Fin n → ℤ) (c : Fin n' → ℤ) :
    inputLen (Fin.append b c) + 1 = inputLen b + inputLen c := by
  simp only [inputLen, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  omega

/-! ## Boxes -/

/-- An integer box `∏ⱼ {0, …, wⱼ - 1}` with its own number `dim` of coordinates, a validity test
and an output map. A box with `dim = 0` has exactly one tuple, the empty one. Tuples outside the
box are never valid, whatever `test` says. -/
structure Box (α : Type*) where
  /-- Number of coordinates. -/
  dim : ℕ
  /-- Side lengths, all positive. -/
  width : Fin dim → ℕ
  width_pos : ∀ j, 0 < width j
  /-- Validity test on tuples of the box. -/
  test : (Fin dim → ℕ) → Bool
  /-- Output map, meaningful on valid tuples. -/
  out : (Fin dim → ℕ) → α

namespace Box

variable {α β : Type*} (B : Box α)

/-- The tuples of the box. -/
def tuples : Finset (Fin B.dim → ℕ) := Fintype.piFinset fun j => Finset.range (B.width j)

/-- A tuple is valid if it lies in the box and passes the test. -/
def IsValid (y : Fin B.dim → ℕ) : Prop := y ∈ B.tuples ∧ B.test y = true

/-- The valid tuples. -/
def validTuples : Finset (Fin B.dim → ℕ) := B.tuples.filter fun y => B.test y = true

/-- Number `W` of tuples of the box. -/
def size : ℕ := ∏ j, B.width j

/-- Number `f` of valid tuples. -/
def validCount : ℕ := B.validTuples.card

/-- The outputs of the valid tuples. -/
def image : Set α := B.out '' ↑B.validTuples

variable {B}

theorem mem_tuples {y : Fin B.dim → ℕ} : y ∈ B.tuples ↔ ∀ j, y j < B.width j := by
  simp [tuples, Fintype.mem_piFinset]

theorem mem_validTuples {y : Fin B.dim → ℕ} : y ∈ B.validTuples ↔ B.IsValid y := by
  simp [validTuples, IsValid]

theorem mem_image {x : α} : x ∈ B.image ↔ ∃ y, B.IsValid y ∧ B.out y = x := by
  simp [image, mem_validTuples]

variable (B)

theorem card_tuples : B.tuples.card = B.size := by
  simp [tuples, size, Fintype.card_piFinset]

theorem size_pos : 0 < B.size := Finset.prod_pos fun j _ => B.width_pos j

theorem validCount_le_size : B.validCount ≤ B.size :=
  B.card_tuples ▸ Finset.card_filter_le _ _

theorem image_finite : B.image.Finite := (B.validTuples.finite_toSet).image _

/-- A box without coordinates has exactly one tuple. -/
theorem size_eq_one_of_dim_eq_zero (h : B.dim = 0) : B.size = 1 := by
  have : IsEmpty (Fin B.dim) := by rw [h]; infer_instance
  simp [size]

theorem ncard_image (h : Set.InjOn B.out ↑B.validTuples) : B.image.ncard = B.validCount := by
  rw [image, h.ncard_image, Set.ncard_coe_finset, validCount]

/-- The same box with its outputs composed with `f`. -/
def map (f : α → β) : Box β := { B with out := f ∘ B.out }

@[simp] theorem validCount_map (f : α → β) : (B.map f).validCount = B.validCount := rfl

@[simp] theorem size_map (f : α → β) : (B.map f).size = B.size := rfl

theorem image_map (f : α → β) : (B.map f).image = f '' B.image :=
  Set.image_comp f B.out _

/-- The box without coordinates whose only tuple is valid and outputs `x`. -/
def point (x : α) : Box α where
  dim := 0
  width := Fin.elim0
  width_pos j := j.elim0
  test _ := true
  out _ := x

@[simp] theorem size_point (x : α) : (point x).size = 1 := rfl

theorem validCount_point (x : α) : (point x).validCount = 1 := by
  rfl

theorem image_point (x : α) : (point x).image = {x} := by
  ext z
  simp only [mem_image, IsValid, point, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h =>
    ⟨Fin.elim0, ⟨(mem_tuples (B := point x)).2 fun j : Fin 0 => j.elim0, trivial⟩, h.symm⟩⟩

end Box

/-! ## Lists of boxes -/

namespace Box

variable {α β : Type*}

/-- The list `bs` partitions `S` through valid tuples: each output map is injective on the valid
tuples of its box, the images of different entries are disjoint, and together they cover `S`.
Boxes without valid tuples are allowed. -/
structure Represents (bs : List (Box α)) (S : Set α) : Prop where
  injOn : ∀ B ∈ bs, Set.InjOn B.out ↑B.validTuples
  pairwise : bs.Pairwise fun B B' => Disjoint B.image B'.image
  cover : S = ⋃ B ∈ bs, B.image

/-- Every box of the list has a valid tuple. -/
def Retained (bs : List (Box α)) : Prop := ∀ B ∈ bs, 0 < B.validCount

/-- In every box the valid fraction is at least `η`: `η W ≤ f`. -/
def DensityBound (bs : List (Box α)) (η : ℝ) : Prop :=
  ∀ B ∈ bs, η * B.size ≤ B.validCount

/-- Every box has at most `C₀ |S|` tuples. -/
def SizeBound (bs : List (Box α)) (C₀ : ℝ) (S : Set α) : Prop :=
  ∀ B ∈ bs, (B.size : ℝ) ≤ C₀ * S.ncard

/-- The largest number of coordinates of a box of the list, `0` for the empty list. -/
def maxDim (bs : List (Box α)) : ℕ := (bs.map Box.dim).foldr max 0

theorem dim_le_maxDim {bs : List (Box α)} {B : Box α} (hB : B ∈ bs) : B.dim ≤ maxDim bs := by
  induction bs with
  | nil => simp at hB
  | cons B' bs ih =>
    simp only [maxDim, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hB with rfl | hB
    · exact le_max_left _ _
    · exact (ih hB).trans (le_max_right _ _)

theorem image_subset_biUnion {bs : List (Box α)} {B : Box α} (hB : B ∈ bs) :
    B.image ⊆ ⋃ B' ∈ bs, B'.image :=
  Set.subset_iUnion₂ (s := fun B' (_ : B' ∈ bs) => B'.image) B hB

theorem represents_nil {S : Set α} : Represents [] S ↔ S = ∅ :=
  ⟨fun h => by simpa using h.cover, fun h => ⟨by simp, List.Pairwise.nil, by simpa using h⟩⟩

theorem represents_point (x : α) : Represents [point x] {x} :=
  ⟨by simp [point, Set.InjOn], List.pairwise_singleton _ _, by simp [image_point]⟩

theorem Represents.append {bs bs' : List (Box α)} {S S' : Set α} (h : Represents bs S)
    (h' : Represents bs' S') (hd : Disjoint S S') : Represents (bs ++ bs') (S ∪ S') := by
  refine ⟨fun B hB => ?_, ?_, ?_⟩
  · rcases List.mem_append.1 hB with hB | hB
    exacts [h.injOn B hB, h'.injOn B hB]
  · refine List.pairwise_append.2 ⟨h.pairwise, h'.pairwise, fun B hB B' hB' => ?_⟩
    rw [h.cover, h'.cover] at hd
    exact (hd.mono_left (image_subset_biUnion hB)).mono_right (image_subset_biUnion hB')
  · rw [h.cover, h'.cover]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, List.mem_append, exists_prop]
    constructor
    · rintro (⟨B, hB, hx⟩ | ⟨B, hB, hx⟩)
      exacts [⟨B, Or.inl hB, hx⟩, ⟨B, Or.inr hB, hx⟩]
    · rintro ⟨B, hB | hB, hx⟩
      exacts [Or.inl ⟨B, hB, hx⟩, Or.inr ⟨B, hB, hx⟩]

theorem Represents.map {bs : List (Box α)} {S : Set α} (h : Represents bs S) {f : α → β}
    (hf : Function.Injective f) : Represents (bs.map fun B => B.map f) (f '' S) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨B, hB, rfl⟩
    exact hf.injOn.comp (h.injOn B hB) (Set.mapsTo_univ _ _)
  · refine List.pairwise_map.2 (h.pairwise.imp fun hd => ?_)
    simpa [image_map] using hd.image hf.injOn (Set.subset_univ _) (Set.subset_univ _)
  · rw [h.cover, Set.image_iUnion₂]
    ext x
    simp [image_map]

theorem Represents.finite {bs : List (Box α)} {S : Set α} (h : Represents bs S) : S.Finite := by
  rw [h.cover]
  exact Set.Finite.biUnion bs.finite_toSet fun B _ => B.image_finite

/-- `|S|` is the total number of valid tuples. -/
theorem Represents.ncard_eq {bs : List (Box α)} {S : Set α} (h : Represents bs S) :
    S.ncard = (bs.map Box.validCount).sum := by
  obtain ⟨hinj, hpair, rfl⟩ := h
  induction bs with
  | nil => simp
  | cons B bs ih =>
    rw [List.pairwise_cons] at hpair
    have hU : (⋃ B' ∈ B :: bs, B'.image) = B.image ∪ ⋃ B' ∈ bs, B'.image := by
      ext x; simp
    have hd : Disjoint B.image (⋃ B' ∈ bs, B'.image) :=
      Set.disjoint_iUnion₂_right.2 fun B' hB' => hpair.1 B' hB'
    rw [hU, Set.ncard_union_eq hd B.image_finite
      (Set.Finite.biUnion bs.finite_toSet fun B _ => B.image_finite),
      B.ncard_image (hinj B (by simp)), ih (fun B' hB' => hinj B' (by simp [hB'])) hpair.2]
    simp

/-- For a list of boxes with valid tuples, the list is empty exactly when the set is. -/
theorem Represents.eq_empty_iff {bs : List (Box α)} {S : Set α} (h : Represents bs S)
    (hr : Retained bs) : S = ∅ ↔ bs = [] := by
  constructor
  · intro hS
    cases bs with
    | nil => rfl
    | cons B bs =>
      have := h.ncard_eq
      rw [hS, Set.ncard_empty, List.map_cons, List.sum_cons] at this
      have := hr B (by simp)
      omega
  · rintro rfl
    exact represents_nil.1 h

/-- The density bound `η W ≤ f` gives `W ≤ η⁻¹ |S|`. -/
theorem DensityBound.sizeBound {bs : List (Box α)} {S : Set α} {η : ℝ} (hη : 0 < η)
    (hd : DensityBound bs η) (h : Represents bs S) : SizeBound bs η⁻¹ S := by
  intro B hB
  have hf : (B.validCount : ℝ) ≤ S.ncard := by
    rw [← B.ncard_image (h.injOn B hB)]
    have hsub : B.image ⊆ S := by rw [h.cover]; exact image_subset_biUnion hB
    exact_mod_cast Set.ncard_le_ncard hsub h.finite
  rw [le_inv_mul_iff₀ hη]
  exact (hd B hB).trans hf

end Box

/-! ## Affine boxes -/

/-- A box with output `x = (g + G y) / D` in `ℕ^m`, where `g` (`offset`) depends on the input and
`G` (`linear`) and `D` (`den`) come from a finite list fixed by the matrix. A tuple is valid when
it lies in the box and every numerator is divisible by `D` and nonnegative. Coordinates fixed by
branching are rows of `G` that vanish. -/
structure AffineBox (m : ℕ) where
  dim : ℕ
  width : Fin dim → ℕ
  width_pos : ∀ j, 0 < width j
  den : ℕ
  den_pos : 0 < den
  offset : Fin m → ℤ
  linear : Matrix (Fin m) (Fin dim) ℤ

namespace AffineBox

variable {m : ℕ} (P : AffineBox m)

/-- The numerators `g + G y`. -/
def numer (y : Fin P.dim → ℕ) : Fin m → ℤ := P.offset + P.linear *ᵥ fun j => (y j : ℤ)

/-- The rational point `(g + G y) / D`. -/
def recover (y : Fin P.dim → ℕ) : Fin m → ℚ := fun i => (P.numer y i : ℚ) / P.den

/-- Integrality and nonnegativity of the recovered point. -/
def test (y : Fin P.dim → ℕ) : Bool :=
  decide (∀ i, (P.den : ℤ) ∣ P.numer y i ∧ 0 ≤ P.numer y i)

/-- The recovered point, as a vector of naturals. -/
def out (y : Fin P.dim → ℕ) : Fin m → ℕ := fun i => (P.numer y i / P.den).toNat

/-- The underlying box. -/
def toBox : Box (Fin m → ℕ) where
  dim := P.dim
  width := P.width
  width_pos := P.width_pos
  test := P.test
  out := P.out

/-- On tuples passing the test, `out` is the recovered rational point. -/
theorem out_eq_recover {y : Fin P.dim → ℕ} (hy : P.test y = true) (i : Fin m) :
    ((P.out y i : ℕ) : ℚ) = P.recover y i := by
  have h := of_decide_eq_true hy i
  obtain ⟨c, hc⟩ := h.1
  have hD : (P.den : ℤ) ≠ 0 := by exact_mod_cast P.den_pos.ne'
  have hd : (0 : ℤ) < P.den := by exact_mod_cast P.den_pos
  have hc0 : 0 ≤ c := by
    have := h.2
    rw [hc] at this
    by_contra hneg
    have := mul_neg_of_pos_of_neg hd (lt_of_not_ge hneg)
    omega
  have hq : (P.den : ℚ) ≠ 0 := by exact_mod_cast P.den_pos.ne'
  simp only [out, recover]
  rw [hc, Int.mul_ediv_cancel_left _ hD]
  have hcast : ((c.toNat : ℕ) : ℚ) = (c : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hc0]
  rw [hcast, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hq]

end AffineBox

/-! ## Fair bits and trials -/

/-- One fair bit. The same definition as `EntropyFiber.fair`. -/
noncomputable def fairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

instance : IsProbabilityMeasure fairCoin :=
  ⟨by simp [fairCoin, ENNReal.inv_two_add_inv_two]⟩

theorem fairCoin_singleton (c : Bool) : fairCoin {c} = 2⁻¹ := by
  cases c <;> simp [fairCoin]

/-- A stream of independent fair bits. The same definition as `EntropyFiber.bits`. -/
noncomputable def fairBits : Measure (ℕ → Bool) := Measure.infinitePi fun _ => fairCoin

instance : IsProbabilityMeasure fairBits := by unfold fairBits; infer_instance

/-- The stream after its first `n` bits. -/
def shiftBits (n : ℕ) (ω : ℕ → Bool) : ℕ → Bool := fun i => ω (n + i)

/-- The word of the first `n` bits. -/
def takeBits (ω : ℕ → Bool) (n : ℕ) : List Bool := List.ofFn fun i : Fin n => ω i

/-- One trial: it reads the first `used ω` bits of the stream `ω` and returns `some x` on success
and `none` on failure, with a cost in bit operations. Result, length read and cost are determined
by the bits read. Restarts happen on the unread part of the stream. -/
structure Trial (α : Type*) where
  result : (ℕ → Bool) → Option α
  used : (ℕ → Bool) → ℕ
  cost : (ℕ → Bool) → ℕ
  determined : ∀ ω ω', (∀ i < used ω, ω i = ω' i) →
    result ω' = result ω ∧ used ω' = used ω ∧ cost ω' = cost ω

namespace Trial

variable {α : Type*} (T : Trial α)

/-- Position in the stream where attempt `j` starts. -/
def start (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 => start ω j + T.used (shiftBits (start ω j) ω)

/-- The stream seen by attempt `j`. -/
def attempt (ω : ℕ → Bool) (j : ℕ) : ℕ → Bool := shiftBits (T.start ω j) ω

/-- Attempt `j` fails. -/
def Fails (ω : ℕ → Bool) (j : ℕ) : Prop := T.result (T.attempt ω j) = none

open Classical in
/-- Output of restarting until success: the result of the first successful attempt, `none` if
every attempt fails. -/
noncomputable def output (ω : ℕ → Bool) : Option α :=
  if h : ∃ j, ¬T.Fails ω j then T.result (T.attempt ω (Nat.find h)) else none

open Classical in
/-- Number of attempts, `⊤` if every attempt fails. -/
noncomputable def trials (ω : ℕ → Bool) : ℕ∞ :=
  if h : ∃ j, ¬T.Fails ω j then ((Nat.find h + 1 : ℕ) : ℕ∞) else ⊤

open Classical in
/-- Total cost of all attempts up to and including the first success. -/
noncomputable def totalCost (ω : ℕ → Bool) : ℝ≥0∞ :=
  ∑' j, if ∀ i < j, T.Fails ω i then (T.cost (T.attempt ω j) : ℝ≥0∞) else 0

open Classical in
/-- Total number of bits read by all attempts up to and including the first success. -/
noncomputable def totalUsed (ω : ℕ → Bool) : ℝ≥0∞ :=
  ∑' j, if ∀ i < j, T.Fails ω i then (T.used (T.attempt ω j) : ℝ≥0∞) else 0

@[simp] theorem start_zero (ω : ℕ → Bool) : T.start ω 0 = 0 := rfl

@[simp] theorem attempt_zero (ω : ℕ → Bool) : T.attempt ω 0 = ω := by
  funext i
  simp [attempt, shiftBits]

theorem takeBits_congr {ω ω' : ℕ → Bool} {q : ℕ} (h : ∀ i < q, ω i = ω' i) :
    takeBits ω q = takeBits ω' q := by
  simp only [takeBits]
  congr 1
  funext i
  exact h i i.2

/-- The trial that reads exactly `q` bits and decodes the word. -/
def ofWord (q : ℕ) (decode : List Bool → Option α) (cost : List Bool → ℕ) : Trial α where
  result ω := decode (takeBits ω q)
  used _ := q
  cost ω := cost (takeBits ω q)
  determined ω ω' h := by
    rw [takeBits_congr fun i hi => (h i hi).symm]
    exact ⟨rfl, rfl, rfl⟩

end Trial

/-! ## Statements -/

open Classical in
/-- The output law of `out` under `μ` is uniform on `S`: every point of `S` has probability
`1 / |S|` and every other point probability `0`. Meant for finite nonempty `S`. -/
def UniformOutput {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (out : Ω → Option α)
    (S : Set α) : Prop :=
  ∀ x, μ (out ⁻¹' {some x}) = if x ∈ S then ((S.ncard : ℝ≥0∞))⁻¹ else 0

/-- A uniform output on a finite nonempty set is almost surely defined, provided the events
`out = some x` are measurable. -/
theorem UniformOutput.measure_none {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {out : Ω → Option α} {S : Set α} (h : UniformOutput μ out S)
    (hS : S.Finite) (hne : S.Nonempty) (hm : ∀ x, MeasurableSet (out ⁻¹' {some x})) :
    μ (out ⁻¹' {none}) = 0 := by
  classical
  set s := hS.toFinset
  have hcard : (s.card : ℝ≥0∞) = S.ncard := by rw [Set.ncard_eq_toFinset_card S hS]
  have hpos : (s.card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (hS.toFinset_nonempty.2 hne))
  have hU : μ (⋃ x ∈ s, out ⁻¹' {some x}) = 1 := by
    rw [measure_biUnion_finset (fun x _ y _ hxy => ?_) (fun x _ => hm x)]
    · have hsum : ∑ x ∈ s, μ (out ⁻¹' {some x}) = ∑ _x ∈ s, ((S.ncard : ℝ≥0∞))⁻¹ :=
        Finset.sum_congr rfl fun x hx => by simp [h x, (hS.mem_toFinset).1 hx]
      rw [hsum]
      rw [Finset.sum_const, nsmul_eq_mul, ← hcard, ENNReal.mul_inv_cancel hpos (by simp)]
    · exact Set.disjoint_left.2 fun ω h₁ h₂ => hxy (Option.some_injective _
        ((Set.mem_preimage.1 h₁).symm.trans (Set.mem_preimage.1 h₂)))
  have hsub : out ⁻¹' {none} ⊆ (⋃ x ∈ s, out ⁻¹' {some x})ᶜ := by
    intro ω hω hmem
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff] at hω hmem
    obtain ⟨x, _, hx⟩ := hmem
    rw [hω] at hx
    simp at hx
  refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
  rw [measure_compl (Finset.measurableSet_biUnion _ fun x _ => hm x) (measure_ne_top _ _), hU,
    measure_univ, tsub_self]

/-- Observable behaviour of an algorithm on one input. `decision` and `decideCost` belong to the
deterministic phase, which reads no random bits. `sample`, `sampleCost` and `bitsRead` describe the
random phase on the stream `ω`; `sample ω = none` means that it does not stop. These fields must
come from the execution semantics of a fixed program. -/
structure Execution (α : Type*) where
  decision : FiberClass
  decideCost : ℕ
  sample : (ℕ → Bool) → Option α
  sampleCost : (ℕ → Bool) → ℝ≥0∞
  bitsRead : (ℕ → Bool) → ℝ≥0∞

/-- The behaviour of a deterministic phase followed by restarts of a trial. -/
noncomputable def Execution.ofTrial {α : Type*} (decision : FiberClass) (decideCost : ℕ)
    (T : Trial α) : Execution α where
  decision := decision
  decideCost := decideCost
  sample := T.output
  sampleCost := T.totalCost
  bitsRead := T.totalUsed

/-- Guarantees of the main theorems for a family of sets `F i` indexed by inputs of length
`len i`: the deterministic phase classifies `F i` correctly in `O(len i)` bit operations, and on a
finite nonempty `F i` the random phase stops almost surely, returns an exactly uniform member and
has expected cost `O(len i)`. The constants do not depend on the input. -/
structure SamplerSpec {ι α : Type*} (F : ι → Set α) (len : ι → ℕ) (run : ι → Execution α) :
    Prop where
  classify : ∀ i, ClassifiesAs (F i) (run i).decision
  decide_linear : ∃ C : ℕ, ∀ i, (run i).decideCost ≤ C * len i
  uniform : ∀ i, (F i).Finite → (F i).Nonempty → UniformOutput fairBits (run i).sample (F i)
  halts : ∀ i, (F i).Finite → (F i).Nonempty → fairBits {ω | (run i).sample ω = none} = 0
  sample_linear : ∃ C : ℕ, ∀ i, (F i).Finite → (F i).Nonempty →
    ∫⁻ ω, (run i).sampleCost ω ∂fairBits ≤ (C * len i : ℕ)

/-- The fair-bit refinement: on a finite nonempty `F i` the expected number of fair bits is at
most `log₂ |F i| + C` for a constant `C` independent of the input. -/
def FairBitSpec {ι α : Type*} (F : ι → Set α) (run : ι → Execution α) : Prop :=
  ∃ C : ℝ, ∀ i, (F i).Finite → (F i).Nonempty →
    ∫⁻ ω, (run i).bitsRead ω ∂fairBits ≤ ENNReal.ofReal (Real.logb 2 (F i).ncard + C)

/-- The statement of the theorem on a fixed integer matrix, for the behaviour `run` of an
algorithm on each right-hand side. -/
def FiberStatement {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)
    (run : (Fin k → ℤ) → Execution (Fin m → ℕ)) : Prop :=
  SamplerSpec (fiber A) inputLen run

/-- The statement of the theorem on fixed linear constraints. The input `(b, h)` is encoded as
`Fin.append b h`. -/
def IneqStatement {k l m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)
    (run : (Fin k → ℤ) × (Fin l → ℤ) → Execution (Fin m → ℤ)) : Prop :=
  SamplerSpec (fun p => ineqSet A H p.1 p.2) (fun p => inputLen (Fin.append p.1 p.2)) run

/-! ## Boundary examples -/

section Examples

/-- No coordinates: the fiber is the single empty vector when `b = 0`. -/
example (A : Matrix (Fin 2) (Fin 0) ℤ) : fiber A 0 = Set.univ := by
  ext x; simp [mem_fiber]

example (A : Matrix (Fin 2) (Fin 0) ℤ) : ClassifiesAs (fiber A ![1, 0]) .empty := by
  ext x
  simp only [mem_fiber, Set.mem_empty_iff_false, iff_false]
  intro h
  have := congrFun h 0
  simp [mulVec, dotProduct] at this

example (A : Matrix (Fin 2) (Fin 0) ℤ) : ClassifiesAs (fiber A 0) .finite := by
  refine ⟨Set.toFinite _, ⟨Fin.elim0, ?_⟩⟩
  simp [mem_fiber]

/-- No equations and one coordinate: the fiber is all of `ℕ`. -/
example (A : Matrix (Fin 0) (Fin 1) ℤ) (b : Fin 0 → ℤ) : ClassifiesAs (fiber A b) .infinite := by
  have : fiber A b = Set.univ := by ext x; simp [mem_fiber, funext_iff]
  rw [ClassifiesAs, this]
  exact Set.infinite_univ_iff.2 inferInstance

example : inputLen ![] = 1 := rfl
example : inputLen ![0] = 2 := rfl
example : inputLen ![1] = 3 := by decide
example : inputLen ![-5, 4] = 9 := by decide

/-- Empty list versus one box without coordinates. -/
example : Box.Represents ([] : List (Box ℕ)) ∅ := Box.represents_nil.2 rfl
example : Box.Represents [Box.point 3] ({3} : Set ℕ) := Box.represents_point 3
example (S : Set ℕ) (h : Box.Represents [Box.point 3] S) : S.ncard = 1 := by
  rw [h.ncard_eq]; simp [Box.validCount_point]

/-- `2 x₁ + 3 x₂ = 17` with `y = x₂ < 6`, `x₁ = (17 - 3 y) / 2`. -/
def ex17 : AffineBox 2 where
  dim := 1
  width := ![6]
  width_pos j := by fin_cases j; decide
  den := 2
  den_pos := by decide
  offset := ![17, 0]
  linear := !![-3; 2]

example : ex17.test ![1] = true := by decide
example : ex17.test ![0] = false := by decide
example : ex17.test ![7] = false := by decide
example : ex17.out ![5] = ![1, 5] := by decide
example : ex17.toBox.validCount = 3 := by decide

/-- A trial of length zero reads nothing. -/
example (ω : ℕ → Bool) : (Trial.ofWord 0 (fun _ => some ()) fun _ => 0).used ω = 0 := rfl

end Examples

end LinearFiber
