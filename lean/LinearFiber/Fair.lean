module

public import LinearFiber.Uniform
public import LinearFiber.Boundary
public import LinearFiber.Normalize
public import LinearFiber.TrialCost
import Mathlib.Tactic

/-!
# Fair-bit refinement

The trial reads the header, the padding bit by bit, and then the coordinate fields in rounds:
round `t` reads bit `t` (most significant first) of every field with more than `t` bits.
After each round the rows of the box are compared with the extrema over all completions, and the
trial rejects or accepts as soon as the verdict is known. On acceptance the remaining bits are read
and the word is decoded. This file proves:

* the slots of the fields in round order, the number `∑ⱼ min r kⱼ` of bits read after `r` rounds,
  and the bijection between bit words and tuples of fields (`slot`, `readLen_eq`, `fieldsOf`,
  `card_filter_fieldsOf`);
* a box whose fields are single bits in round order (`RowBox.split`), which represents the same
  set as the original box with the same word length, so the full-word law of the padded code
  applies verbatim (`represents_split`, `wordLen_split`);
* the trial (`fairTrial`): its result is the decoding of the full word (`fairTrial_result`), it
  reads all `q` bits exactly on success (`used_of_success`), and the expected number of bits read
  on failure is bounded by a constant depending only on the number of boxes, the dimension and the
  rows (`lintegral_usedFail_le`); its `cost` field counts comparisons of the rows with the extrema,
  whose expectation is bounded by a constant (`lintegral_cost_le`);
* after restarts, `E[bits] = q + E[bits on failure] / p` (`lintegral_totalUsed_eq`), uniformity,
  almost sure stopping and the bound `log₂ |S| + O(1)` (`fair_refinement`);
* the rows of the normalized code of a list of affine boxes (`normBox`, `normCode`), a version
  uniform over families (`fair_normalized_family`), and its instance for the retained boxes of the
  bounded standard form (`fair_bounded`).

The `cost` field of `fairTrial` is the number of comparisons. The trial that reads the remaining
bits field by field after acceptance (`machResult`) has the same law, bits and comparisons
(`mach_refinement`, `lintegral_totalCost_of_mach`). For one normalized box this trial is realized by
a bit-operation program on the tracks of a prepared tape (`Tape.boxR`): preparation of the masks,
rounds of one draw per unfinished field (`Tape.drawRound`) with the tests of the rows against the
extrema as affine forms of the tracks (`Tape.moreR`), a loop that stops at the deciding round
(`Tape.loopR`), and on acceptance the remaining bits and the outputs. `Tape.boxR_spec` gives its
verdict, the exact number of bits read, the outputs on acceptance, and the time bound
`(prep + (r + 1) · round + last) · n` on a tape of `n` cells, `r` the deciding round. A sign
extension of `D + 2` cells gives the room the tests need (`Tape.room_of_fits`); on a prepared box
(`Tape.FairBox`) the program of each residue key implements the normalized box (`FairBox.prog_spec`).
The family trial (`Tape.machT`) reads the header and the padding bit by bit and runs the program of
the chosen branch; it has the result and the bits of `machResult` (`Tape.machT_spec`) and cost at
most `(q + 2 + A)(comparisons + 1)`, so uniformity, stopping, `log₂ |S| + O(1)` bits and the expected
total time hold for one trial (`Tape.machT_refinement`). The header and the padding are counted one
step per bit read; every attempt starts from the same prepared tape.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace LinearFiber.Fair

open Padding Prefix Boundary

/-! ## Slots of the fields in round order -/

section Slots

variable {d : ℕ} (k : Fin d → ℕ)

/-- The slots `(t, j)` with `t < k j`, ordered by round `t` and then by field `j`. -/
def slotSet : Finset (Lex (ℕ × Fin d)) :=
  (Finset.univ : Finset (Σ j, Fin (k j))).image fun p => toLex ((p.2 : ℕ), p.1)

theorem mem_slotSet {x : Lex (ℕ × Fin d)} : x ∈ slotSet k ↔ (ofLex x).1 < k (ofLex x).2 := by
  constructor
  · intro hx
    obtain ⟨⟨j, t⟩, _, rfl⟩ := Finset.mem_image.1 hx
    simp
  · intro hx
    exact Finset.mem_image.2 ⟨⟨(ofLex x).2, ⟨(ofLex x).1, hx⟩⟩, Finset.mem_univ _, rfl⟩

theorem card_slotSet : (slotSet k).card = ∑ j, k j := by
  rw [slotSet, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_sigma]
  · simp
  · rintro ⟨j, t⟩ ⟨j', t'⟩ h
    simp only [toLex_inj, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have : t = t' := Fin.ext h1
    subst this; rfl

/-- Position `c` of the field region holds bit `bit c` of field `field c`. -/
def slotIso : Fin (∑ j, k j) ≃o slotSet k := (slotSet k).orderIsoOfFin (card_slotSet k)

/-- The field of a position. -/
def field (c : Fin (∑ j, k j)) : Fin d := (ofLex (slotIso k c).1).2

/-- The bit index (round) of a position. -/
def bit (c : Fin (∑ j, k j)) : ℕ := (ofLex (slotIso k c).1).1

theorem bit_lt (c : Fin (∑ j, k j)) : bit k c < k (field k c) :=
  (mem_slotSet k).1 (slotIso k c).2

/-- The position of bit `t` of field `j`. -/
def slot (j : Fin d) (t : Fin (k j)) : Fin (∑ j, k j) :=
  (slotIso k).symm ⟨toLex ((t : ℕ), j), (mem_slotSet k).2 t.isLt⟩

@[simp] theorem field_slot (j : Fin d) (t : Fin (k j)) : field k (slot k j t) = j := by
  simp [field, slot]

@[simp] theorem bit_slot (j : Fin d) (t : Fin (k j)) : bit k (slot k j t) = t := by
  simp [bit, slot]

theorem slot_field_bit (c : Fin (∑ j, k j)) :
    slot k (field k c) ⟨bit k c, bit_lt k c⟩ = c := by
  apply (slotIso k).injective
  simp only [slot, OrderIso.apply_symm_apply]
  apply Subtype.ext
  rfl

/-- Slots are ordered by round first. -/
theorem bit_le_of_le {c c' : Fin (∑ j, k j)} (h : c ≤ c') : bit k c ≤ bit k c' := by
  have h' : (slotIso k c).1 ≤ (slotIso k c').1 := (slotIso k).monotone h
  rcases (Prod.Lex.le_iff).1 h' with h'' | h''
  · exact h''.le
  · exact h''.1.le

/-- Number of bits read in the field region after `r` rounds. -/
def readLen (r : ℕ) : ℕ := (Finset.univ.filter fun c : Fin (∑ j, k j) => bit k c < r).card

theorem slot_lt_readLen {j : Fin d} {t : Fin (k j)} {r : ℕ} (ht : (t : ℕ) < r) :
    (slot k j t : ℕ) < readLen k r := by
  have hsub : Finset.Iic (slot k j t) ⊆ Finset.univ.filter fun c => bit k c < r := by
    intro c hc
    simp only [Finset.mem_Iic] at hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (bit_le_of_le k hc).trans_lt (by simpa using ht)
  have := Finset.card_le_card hsub
  rw [Fin.card_Iic] at this
  exact this

theorem readLen_le_sum (r : ℕ) : readLen k r ≤ ∑ j, k j :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- Each round reads at most one bit of each field. -/
theorem readLen_le_mul (r : ℕ) : readLen k r ≤ d * r := by
  classical
  have hmap : (Finset.univ.filter fun c : Fin (∑ j, k j) => bit k c < r).card ≤
      ((Finset.univ : Finset (Fin d)) ×ˢ Finset.range r).card := by
    refine Finset.card_le_card_of_injOn (fun c => (field k c, bit k c)) ?_ ?_
    · intro c hc
      have hc' : bit k c < r := by simpa using hc
      exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hc'⟩
    · intro c _ c' _ h
      simp only [Prod.mk.injEq] at h
      rw [← slot_field_bit k c, ← slot_field_bit k c']
      obtain ⟨h1, h2⟩ := h
      have : (⟨bit k c, bit_lt k c⟩ : Fin (k (field k c))) =
          Fin.cast (by rw [h1]) ⟨bit k c', bit_lt k c'⟩ := Fin.ext (by simp [h2])
      rw [this]
      clear this
      revert h1
      generalize field k c = j
      intro h1; subst h1; rfl
  rw [readLen]
  simpa [Finset.card_product] using hmap

/-- After `r` rounds, field `j` has contributed `min r (k j)` bits. -/
theorem readLen_eq (r : ℕ) : readLen k r = ∑ j, min r (k j) := by
  classical
  have h1 : readLen k r = (Finset.univ.filter fun p : (Σ j, Fin (k j)) => (p.2 : ℕ) < r).card := by
    refine Finset.card_bij (fun c _ => ⟨field k c, ⟨bit k c, bit_lt k c⟩⟩) ?_ ?_ ?_
    · intro c hc
      simpa using hc
    · intro c _ c' _ h
      have := congrArg (fun p : (Σ j, Fin (k j)) => slot k p.1 p.2) h
      simpa only [slot_field_bit] using this
    · rintro ⟨j, t⟩ ht
      refine ⟨slot k j t, by simpa using ht, ?_⟩
      exact Sigma.ext (field_slot k j t)
        ((Fin.heq_ext_iff (congrArg k (field_slot k j t))).2 (by simp))
  rw [h1]
  have h2 : (Finset.univ.filter fun p : (Σ j, Fin (k j)) => (p.2 : ℕ) < r) =
      Finset.univ.sigma fun j => Finset.univ.filter fun t : Fin (k j) => (t : ℕ) < r := by
    ext ⟨j, t⟩; simp
  rw [h2, Finset.card_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.card_filter_val_lt, min_comm]

theorem readLen_mono {r r' : ℕ} (h : r ≤ r') : readLen k r ≤ readLen k r' :=
  Finset.card_le_card fun c hc => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    omega

end Slots

/-! ## Fields of a word read in round order -/

section Fields

variable {d : ℕ} (k : Fin d → ℕ)

theorem ofBits_eq_bitsVal (l : List Bool) : ofBits l = bitsVal l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have := bitsVal_append [b] l
    simp only [List.singleton_append] at this
    rw [this, ofBits, ih]
    cases b <;> rfl

/-- The bits of field `j` in a word of the field region, most significant first. -/
def fieldBits (u : Fin (∑ j, k j) → Bool) (j : Fin d) : List Bool :=
  List.ofFn fun t : Fin (k j) => u (slot k j t)

/-- The fields of a word of the field region read in round order. -/
def fieldsOf (u : Fin (∑ j, k j) → Bool) : Fin d → ℕ := fun j => ofBits (fieldBits k u j)

theorem fieldsOf_mem_words (u : Fin (∑ j, k j) → Bool) : fieldsOf k u ∈ words k :=
  mem_words.2 fun j => by
    have := ofBits_lt (fieldBits k u j)
    show ofBits (fieldBits k u j) < _
    simpa [fieldBits] using this

/-- After round `r` the prefixes of the fields only depend on the first `readLen k r` positions. -/
theorem pre_fieldsOf_congr {u u' : Fin (∑ j, k j) → Bool} {r : ℕ}
    (h : ∀ c : Fin (∑ j, k j), (c : ℕ) < readLen k r → u c = u' c) :
    pre k (fieldsOf k u) r = pre k (fieldsOf k u') r := by
  funext j
  have hlen : ∀ v, (fieldBits k v j).length = k j := fun v => by simp [fieldBits]
  simp only [pre, fieldsOf, ofBits_eq_bitsVal]
  rw [← hlen u, ← bitsVal_take, hlen u, ← hlen u', ← bitsVal_take]
  congr 1
  apply List.ext_getElem (by simp [fieldBits])
  intro i hi _
  simp only [List.getElem_take, fieldBits, List.getElem_ofFn]
  simp only [List.length_take, hlen] at hi
  exact h _ (slot_lt_readLen k (by simp; omega))

theorem fieldsOf_injective : Function.Injective (fieldsOf k) := by
  intro u u' h
  have hb : ∀ j, fieldBits k u j = fieldBits k u' j := by
    intro j
    have hj := congrArg (toBits (k j)) (congrFun h j)
    have hl : ∀ v, (fieldBits k v j).length = k j := fun v => by simp [fieldBits]
    simp only [fieldsOf] at hj
    rwa [← hl u, toBits_ofBits, hl u, ← hl u', toBits_ofBits] at hj
  funext c
  rw [← slot_field_bit k c]
  have := congrArg (fun l => l[bit k c]?) (hb (field k c))
  simpa [fieldBits, bit_lt] using this

theorem image_fieldsOf :
    (Finset.univ : Finset (Fin (∑ j, k j) → Bool)).image (fieldsOf k) = words k := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro W hW
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hW
    exact fieldsOf_mem_words k u
  · rw [Finset.card_image_of_injective _ (fieldsOf_injective k), card_words]
    simp

theorem card_filter_fieldsOf (P : (Fin d → ℕ) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun u : Fin (∑ j, k j) → Bool => P (fieldsOf k u)).card =
      ((words k).filter P).card := by
  classical
  rw [← image_fieldsOf k, Finset.filter_image,
    Finset.card_image_of_injective _ (fieldsOf_injective k)]

/-- Sums over words of the field region are sums over the box of fields. -/
theorem sum_fieldsOf {M : Type*} [AddCommMonoid M] (f : (Fin d → ℕ) → M) :
    ∑ u : Fin (∑ j, k j) → Bool, f (fieldsOf k u) = ∑ W ∈ words k, f W := by
  classical
  rw [← image_fieldsOf k, Finset.sum_image fun u _ u' _ h => fieldsOf_injective k h]

theorem exists_fieldsOf {W : Fin d → ℕ} (hW : W ∈ words k) : ∃ u, fieldsOf k u = W := by
  classical
  rw [← image_fieldsOf k] at hW
  obtain ⟨u, _, h⟩ := Finset.mem_image.1 hW
  exact ⟨u, h⟩

end Fields


/-! ## Streams: measurability and expectations of finitely many bits -/

section Streams

/-- A function of the first `N` bits is measurable. -/
theorem measurable_of_prefix {β : Type*} [MeasurableSpace β] {f : (ℕ → Bool) → β} (N : ℕ)
    (g : (Fin N → Bool) → β) (h : ∀ ω, f ω = g fun i => ω i) : Measurable f := by
  have hm : Measurable fun ω : ℕ → Bool => fun i : Fin N => ω i :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have : f = g ∘ fun ω : ℕ → Bool => fun i : Fin N => ω i := funext h
  rw [this]
  exact (measurable_of_countable g).comp hm

/-- A function that only depends on the first `N` bits is measurable. -/
theorem measurable_of_congr {β : Type*} [MeasurableSpace β] {f : (ℕ → Bool) → β} (N : ℕ)
    (hf : ∀ ω ω', (∀ i < N, ω i = ω' i) → f ω = f ω') : Measurable f :=
  measurable_of_prefix N (fun w => f fun i => if h : i < N then w ⟨i, h⟩ else false)
    fun ω => hf _ _ fun i hi => by simp [hi]

/-- The expectation of a function of the first `N` bits is its average over the words. -/
theorem lintegral_prefix (N : ℕ) (g : (Fin N → Bool) → ℝ≥0∞) :
    ∫⁻ ω, g (fun i => ω i) ∂fairBits = (∑ w, g w) * 2⁻¹ ^ N := by
  classical
  have hf : (fun ω : ℕ → Bool => g fun i => ω i) = fun ω =>
      ∑ w, {ω : ℕ → Bool | ∀ i : Fin N, ω i = w i}.indicator (fun _ => g w) ω := by
    funext ω
    rw [Finset.sum_eq_single (fun i : Fin N => ω i)]
    · simp
    · intro w _ hw
      have : ¬ ∀ i : Fin N, ω i = w i := fun h => hw (funext fun i => (h i).symm)
      simp [this]
    · simp
  rw [hf, lintegral_finsetSum _ fun w _ =>
    measurable_const.indicator (Bits.measurableSet_cylFin w), Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [lintegral_indicator_const (Bits.measurableSet_cylFin w), Bits.fairBits_cylFin]

/-- An event of the first `o` bits is independent of a function of the bits after them. -/
theorem setLIntegral_shiftBits {o : ℕ} {A : Set (ℕ → Bool)}
    (hA : ∀ ω ω', (∀ i < o, ω i = ω' i) → ω ∈ A → ω' ∈ A) {g : (ℕ → Bool) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω in A, g (shiftBits o ω) ∂fairBits = fairBits A * ∫⁻ ω, g ω ∂fairBits := by
  let T : Trial Unit := Trial.ofWord o (fun _ => none) fun _ => 0
  have h := T.setLIntegral_rest (A := A) (fun ω ω' h hω => hA ω ω' h hω) hg
  exact h

/-- Shifting a fair stream gives a fair stream. -/
theorem fairBits_preimage_shiftBits (o : ℕ) {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    fairBits (shiftBits o ⁻¹' B) = fairBits B := by
  have h := Bits.fairBits_inter_shiftBits_total (τ := fun _ => o) (A := Set.univ)
    (fun _ _ _ => rfl) (fun _ _ _ _ => trivial) hB
  simp only [Set.mem_univ, true_and, measure_univ, one_mul] at h
  exact h

theorem measurableSet_prefix (N : ℕ) (P : (Fin N → Bool) → Prop) :
    MeasurableSet {ω : ℕ → Bool | P fun i => ω i} := by
  classical
  have := measurable_of_prefix (β := Bool) N (fun w => decide (P w)) (fun ω => rfl)
    (measurableSet_singleton true)
  convert this using 1
  ext ω; simp

theorem measurableSet_zeros (o t : ℕ) :
    MeasurableSet {ω : ℕ → Bool | ∀ i < t, ω (o + i) = false} := by
  classical
  have := measurable_of_congr (β := Bool) (f := fun ω => decide (∀ i < t, ω (o + i) = false))
    (o + t) (fun ω ω' h => by
      simp only [decide_eq_decide]
      exact forall₂_congr fun i hi => by rw [h _ (by omega)])
    (measurableSet_singleton true)
  convert this using 1
  ext ω; simp

/-- The probability that `t` given bits after position `o` are all zero is `2⁻¹ ^ t`. -/
theorem fairBits_zeros (o t : ℕ) :
    fairBits {ω | ∀ i < t, ω (o + i) = false} = 2⁻¹ ^ t := by
  have hset : {ω : ℕ → Bool | ∀ i < t, ω (o + i) = false} =
      shiftBits o ⁻¹' {ω | ∀ i : Fin t, ω i = (fun _ => false) i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, shiftBits]
    exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩
  rw [hset, fairBits_preimage_shiftBits o (Bits.measurableSet_cylFin _), Bits.fairBits_cylFin]

end Streams

/-! ## Boxes tested by fixed rows, and their bit-split form -/

section RowBoxes

variable {α : Type*}

/-- The field lengths `fieldLen wⱼ` of a box. -/
def lens (B : Box α) : Fin B.dim → ℕ := fun j => fieldLen (B.width j)

theorem boxLen_eq_sum (B : Box α) : boxLen B = ∑ j, lens B j := rfl

/-- A box whose validity, on padded fields, is a list of rows `a · W ≤ b`. The rows are meant to
come from a finite list fixed by the structure; the thresholds depend on the input. The range
tests `Wⱼ < wⱼ` must be among the rows. -/
structure RowBox (α : Type*) where
  box : Box α
  n : ℕ
  rows : Fin n → Fin box.dim → ℤ
  thr : Fin n → ℤ
  valid_iff : ∀ W, InRange (lens box) W → (box.IsValid W ↔ Passes rows thr W)

namespace RowBox

variable (R : RowBox α)

/-- The bits of a tuple of zeroes and ones. -/
def bitsOf (y : Fin (∑ j, lens R.box j) → ℕ) : Fin (∑ j, lens R.box j) → Bool :=
  fun c => decide (y c = 1)

/-- The same box with one coordinate of width `2` per bit, in round order. -/
def split : Box α where
  dim := ∑ j, lens R.box j
  width _ := 2
  width_pos _ := two_pos
  test y := decide (Passes R.rows R.thr (fieldsOf (lens R.box) (R.bitsOf y)))
  out y := R.box.out (fieldsOf (lens R.box) (R.bitsOf y))

theorem split_dim : R.split.dim = ∑ j, lens R.box j := rfl

theorem split_isValid {y : Fin R.split.dim → ℕ} :
    R.split.IsValid y ↔ (∀ c, y c < 2) ∧ R.box.IsValid (fieldsOf (lens R.box) (R.bitsOf y)) := by
  rw [R.valid_iff _ (mem_words.1 (fieldsOf_mem_words _ _))]
  unfold Box.IsValid
  rw [Box.mem_tuples]
  simp only [split, decide_eq_true_eq]

theorem bitsOf_toNat (u : Fin (∑ j, lens R.box j) → Bool) :
    R.bitsOf (fun c => (u c).toNat) = u := by
  funext c; simp only [bitsOf]
  rcases Bool.eq_false_or_eq_true (u c) with h | h <;> simp [h]

theorem image_split : R.split.image = R.box.image := by
  ext x
  rw [Box.mem_image, Box.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ((R.split_isValid).1 hy).2, rfl⟩
  · rintro ⟨W, hW, rfl⟩
    have hWr : W ∈ words (lens R.box) := mem_words.2 fun j =>
      (Box.mem_tuples.1 hW.1 j).trans_le (le_two_pow_fieldLen _)
    obtain ⟨u, rfl⟩ := exists_fieldsOf _ hWr
    have hb := R.bitsOf_toNat u
    refine ⟨fun c => (u c).toNat, (R.split_isValid (y := fun c => (u c).toNat)).2
      ⟨fun c => ?_, ?_⟩, ?_⟩
    · cases u c <;> decide
    · exact Eq.mpr (congrArg (fun u => R.box.IsValid (fieldsOf (lens R.box) u)) hb) hW
    · change R.box.out (fieldsOf (lens R.box) (R.bitsOf fun c => (u c).toNat)) = _
      rw [hb]

theorem injOn_split (h : Set.InjOn R.box.out ↑R.box.validTuples) :
    Set.InjOn R.split.out ↑R.split.validTuples := by
  intro y hy y' hy' e
  simp only [Finset.mem_coe, Box.mem_validTuples] at hy hy'
  rw [R.split_isValid] at hy hy'
  have hW := h (Box.mem_validTuples.2 hy.2) (Box.mem_validTuples.2 hy'.2) e
  have hu := fieldsOf_injective _ hW
  funext c
  have h1 := hy.1 c
  have h2 := hy'.1 c
  have := congrFun hu c
  simp only [bitsOf, decide_eq_decide] at this
  omega

theorem fieldLen_two : fieldLen 2 = 1 := rfl

theorem fieldLens_split : fieldLens R.split = List.replicate (boxLen R.box) 1 := by
  simp only [fieldLens, split, fieldLen_two, List.ofFn_const]
  rfl

theorem boxLen_split : boxLen R.split = boxLen R.box := by
  show ∑ _c : Fin (∑ j, lens R.box j), fieldLen 2 = _
  simp only [fieldLen_two, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]
  rfl

end RowBox

theorem split_replicate_one : ∀ (n : ℕ) (v : List Bool), v.length = n →
    split (List.replicate n 1) v = v.map fun b => [b]
  | 0, v, h => by simp at h; simp [h, split]
  | n + 1, b :: v, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [List.replicate_succ, split, split_replicate_one n v h]

theorem decodeTuple_split (R : RowBox α) {v : List Bool} (hv : v.length = boxLen R.box)
    (c : Fin R.split.dim) : decodeTuple R.split v c = (v[c]'(hv ▸ c.2)).toNat := by
  simp only [decodeTuple]
  rw [RowBox.fieldLens_split, split_replicate_one _ v hv]
  have : (c : ℕ) < v.length := hv ▸ c.2
  simp [List.getD_eq_getElem?_getD, this, ofBits]

variable (rs : List (RowBox α))

theorem represents_split {S : Set α} (h : Box.Represents (rs.map RowBox.box) S) :
    Box.Represents (rs.map RowBox.split) S := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hB
    exact R.injOn_split (h.injOn _ (List.mem_map_of_mem hR))
  · rw [List.pairwise_map]
    have := List.pairwise_map.1 h.pairwise
    refine this.imp fun hd => ?_
    rwa [RowBox.image_split, RowBox.image_split]
  · rw [h.cover]
    ext x
    simp [RowBox.image_split]

/-- Header length `h₀`. -/
def hdrLen : ℕ := headerLen (rs.map RowBox.box)

/-- Payload length `e`. -/
def payLen : ℕ := payloadLen (rs.map RowBox.box)

/-- Word length `q = h₀ + e`. -/
def len : ℕ := wordLen (rs.map RowBox.box)

/-- The padding of a box. -/
def padLen (R : RowBox α) : ℕ := payLen rs - boxLen R.box

theorem headerLen_split : headerLen (rs.map RowBox.split) = hdrLen rs := by
  simp [headerLen, hdrLen]

theorem payloadLen_split : payloadLen (rs.map RowBox.split) = payLen rs := by
  simp only [payloadLen, payLen, List.map_map]
  congr 2
  funext R
  exact R.boxLen_split

theorem wordLen_split : wordLen (rs.map RowBox.split) = len rs := by
  rw [wordLen, headerLen_split, payloadLen_split]; rfl

theorem len_eq : len rs = hdrLen rs + payLen rs := rfl

theorem boxLen_le_payLen {R : RowBox α} (hR : R ∈ rs) : boxLen R.box ≤ payLen rs :=
  boxLen_le_payloadLen (List.mem_map_of_mem hR)

theorem padLen_add {R : RowBox α} (hR : R ∈ rs) : padLen rs R + boxLen R.box = payLen rs := by
  have := boxLen_le_payLen rs hR
  unfold padLen; omega

/-- The header read from a stream. -/
def hdr (ω : ℕ → Bool) : ℕ := ofBits (takeBits ω (hdrLen rs))

/-- The field region of box `R` in a stream. -/
def fieldWord (R : RowBox α) (ω : ℕ → Bool) : Fin (∑ j, lens R.box j) → Bool :=
  fun c => ω (hdrLen rs + padLen rs R + c)

/-- The fields of box `R` read in round order from a stream. -/
def fields (R : RowBox α) (ω : ℕ → Bool) : Fin R.box.dim → ℕ :=
  fieldsOf (lens R.box) (fieldWord rs R ω)

theorem take_takeBits (ω : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    (takeBits ω n).take m = takeBits ω m := by
  apply List.ext_getElem (by simp [takeBits]; omega)
  intro i hi _
  simp [takeBits]

theorem drop_takeBits (ω : ℕ → Bool) (m n : ℕ) :
    (takeBits ω n).drop m = List.ofFn fun i : Fin (n - m) => ω (m + i) := by
  apply List.ext_getElem (by simp [takeBits])
  intro i hi _
  simp [takeBits]

/-- The decoding of the full word, in terms of the stream. -/
theorem decode_split (ω : ℕ → Bool) :
    decode (rs.map RowBox.split) (takeBits ω (len rs)) =
      match rs[hdr rs ω]? with
      | none => none
      | some R =>
        if (∀ t < padLen rs R, ω (hdrLen rs + t) = false) ∧
            Passes R.rows R.thr (fields rs R ω) then some (R.box.out (fields rs R ω))
        else none := by
  have hq : len rs = hdrLen rs + payLen rs := rfl
  unfold decode
  rw [headerLen_split, take_takeBits ω (by omega), payloadLen_split, List.getElem?_map]
  change (match Option.map RowBox.split rs[hdr rs ω]? with
    | some B => decodeBox B (payLen rs) ((takeBits ω (len rs)).drop (hdrLen rs))
    | none => none) = _
  cases hR : rs[hdr rs ω]? with
  | none => rfl
  | some R =>
    have hmem : R ∈ rs := List.mem_of_getElem? hR
    have hadd := padLen_add rs hmem
    simp only [Option.map_some]
    rw [drop_takeBits, decodeBox, RowBox.boxLen_split]
    have he : len rs - hdrLen rs = payLen rs := by omega
    set v := List.ofFn fun i : Fin (len rs - hdrLen rs) => ω (hdrLen rs + i) with hv
    have hvl : v.length = payLen rs := by simp [v, he]
    have hP : payLen rs - boxLen R.box = padLen rs R := rfl
    rw [hP]
    have hpad : v.take (padLen rs R) = List.replicate (padLen rs R) false ↔
        ∀ t < padLen rs R, ω (hdrLen rs + t) = false := by
      constructor
      · intro h t ht
        have := congrArg (fun l => l[t]?) h
        simp only [v, List.getElem?_take, ht, ite_true, List.getElem?_replicate] at this
        simpa [ht, he, show t < payLen rs by omega] using this
      · intro h
        apply List.ext_getElem (by simp [v, he]; omega)
        intro i hi _
        simp only [List.length_take] at hi
        simp [v, h i (by omega)]
    have hdl : (v.drop (padLen rs R)).length = boxLen R.box := by simp [hvl]; omega
    have htup : decodeTuple R.split (v.drop (padLen rs R)) =
        fun c : Fin R.split.dim => (fieldWord rs R ω c).toNat := by
      funext c
      refine (decodeTuple_split R hdl c).trans ?_
      simp [v, fieldWord, Nat.add_assoc]
    have hbits : R.bitsOf (fun c => (fieldWord rs R ω c).toNat) = fieldWord rs R ω :=
      R.bitsOf_toNat _
    have hall : ∀ c : Fin (∑ j, lens R.box j), (fieldWord rs R ω c).toNat < 2 := by
      intro c; cases fieldWord rs R ω c <;> decide
    simp only [hpad, htup]
    simp only [RowBox.split, hbits, decide_eq_true_eq, hall, implies_true, true_and]
    rfl

end RowBoxes

/-! ## The refined trial -/

section Trial

variable {α : Type*} (rs : List (RowBox α))

/-- The first `1` of the padding of box `R`, if any. -/
def padOne (R : RowBox α) (ω : ℕ → Bool) : Option ℕ :=
  (List.range (padLen rs R)).find? fun t => ω (hdrLen rs + t)

theorem padOne_eq_none {R : RowBox α} {ω : ℕ → Bool} :
    padOne rs R ω = none ↔ ∀ t < padLen rs R, ω (hdrLen rs + t) = false := by
  simp [padOne]

theorem padOne_eq_some {R : RowBox α} {ω : ℕ → Bool} {t : ℕ} :
    padOne rs R ω = some t ↔ ω (hdrLen rs + t) = true ∧ t < padLen rs R ∧
      ∀ t' < t, ω (hdrLen rs + t') = false := by
  simp [padOne]

/-- The round at which the comparison of box `R` is decided. -/
def dRound (R : RowBox α) (ω : ℕ → Bool) : ℕ :=
  decisionRound R.rows R.thr (lens R.box) (fields rs R ω)

/-- The verdict of the refinement for box `R`. -/
def verdict (R : RowBox α) (ω : ℕ → Bool) : Verdict :=
  outcome R.rows R.thr (lens R.box) (fields rs R ω)

/-- Number of bits read by one trial. -/
def usedOf (ω : ℕ → Bool) : ℕ :=
  match rs[hdr rs ω]? with
  | none => hdrLen rs
  | some R =>
    match padOne rs R ω with
    | some t => hdrLen rs + t + 1
    | none =>
      if verdict rs R ω = .accept then len rs
      else hdrLen rs + padLen rs R + readLen (lens R.box) (dRound rs R ω)

/-- Number of comparisons of the rows with the extrema made by one trial. -/
def cmpOf (ω : ℕ → Bool) : ℕ :=
  match rs[hdr rs ω]? with
  | none => 0
  | some R =>
    match padOne rs R ω with
    | some _ => 0
    | none => dRound rs R ω + 1

/-! ### Dependence on a prefix -/

theorem hdr_congr {ω ω' : ℕ → Bool} (h : ∀ i < hdrLen rs, ω i = ω' i) : hdr rs ω' = hdr rs ω := by
  unfold hdr; rw [Trial.takeBits_congr h]

theorem padOne_congr {R : RowBox α} {ω ω' : ℕ → Bool}
    (h : ∀ i < hdrLen rs + padLen rs R, ω i = ω' i) : padOne rs R ω' = padOne rs R ω := by
  unfold padOne
  apply List.find?_congr
  intro t ht
  simp only [List.mem_range] at ht
  rw [h _ (by omega)]

theorem padOne_congr_some {R : RowBox α} {ω ω' : ℕ → Bool} {t : ℕ} (ht : padOne rs R ω = some t)
    (h : ∀ i < hdrLen rs + t + 1, ω i = ω' i) : padOne rs R ω' = some t := by
  rw [padOne_eq_some] at ht ⊢
  obtain ⟨h1, h2, h3⟩ := ht
  refine ⟨by rw [← h _ (by omega)]; exact h1, h2, fun t' ht' => ?_⟩
  rw [← h _ (by omega)]; exact h3 t' ht'

theorem pre_fields_congr {R : RowBox α} {ω ω' : ℕ → Bool} {r : ℕ}
    (h : ∀ i < hdrLen rs + padLen rs R + readLen (lens R.box) r, ω i = ω' i) :
    pre (lens R.box) (fields rs R ω') r = pre (lens R.box) (fields rs R ω) r := by
  unfold fields
  refine (pre_fieldsOf_congr _ fun c hc => ?_).symm
  exact h _ (by omega)

/-- The deciding round and the verdict only depend on the prefixes up to that round. -/
theorem decisionRound_congr {d n : ℕ} {A : Fin n → Fin d → ℤ} {b : Fin n → ℤ} {k W W' : Fin d → ℕ}
    (h : ∀ r ≤ decisionRound A b k W, pre k W' r = pre k W r) :
    decisionRound A b k W' = decisionRound A b k W ∧ outcome A b k W' = outcome A b k W := by
  have hround : ∀ r ≤ decisionRound A b k W,
      Prefix.round A b k W' r = Prefix.round A b k W r := by
    intro r hr; simp only [Prefix.round, h r hr]
  have hdr : decisionRound A b k W' = decisionRound A b k W := by
    apply le_antisymm
    · apply Nat.find_min'
      rw [hround _ le_rfl]
      exact outcome_ne_more A b k W
    · by_contra hlt
      push Not at hlt
      exact outcome_ne_more A b k W' ((hround _ hlt.le).trans (round_eq_more_of_lt hlt))
  refine ⟨hdr, ?_⟩
  unfold outcome
  rw [hdr, hround _ le_rfl]

theorem dRound_congr {R : RowBox α} {ω ω' : ℕ → Bool}
    (h : ∀ i < hdrLen rs + padLen rs R + readLen (lens R.box) (dRound rs R ω), ω i = ω' i) :
    dRound rs R ω' = dRound rs R ω ∧ verdict rs R ω' = verdict rs R ω :=
  decisionRound_congr fun _ hr => pre_fields_congr rs fun i hi =>
    h i (hi.trans_le (Nat.add_le_add_left (readLen_mono _ hr) _))

theorem readLen_le_boxLen (R : RowBox α) (r : ℕ) : readLen (lens R.box) r ≤ boxLen R.box :=
  readLen_le_sum _ r

theorem passes_iff_verdict (R : RowBox α) (ω : ℕ → Bool) :
    Passes R.rows R.thr (fields rs R ω) ↔ verdict rs R ω = .accept :=
  passes_iff_outcome_eq_accept _ _ _ _

/-- The result of the trial: the decoding of the full word. -/
theorem result_eq (ω : ℕ → Bool) :
    decode (rs.map RowBox.split) (takeBits ω (len rs)) =
      match rs[hdr rs ω]? with
      | none => none
      | some R =>
        match padOne rs R ω with
        | some _ => none
        | none => if verdict rs R ω = .accept then some (R.box.out (fields rs R ω)) else none := by
  rw [decode_split]
  cases hR : rs[hdr rs ω]? with
  | none => rfl
  | some R =>
    simp only
    cases hp : padOne rs R ω with
    | none =>
      rw [padOne_eq_none] at hp
      simp only [passes_iff_verdict, and_iff_right hp]
    | some t =>
      obtain ⟨h1, h2, -⟩ := (padOne_eq_some rs).1 hp
      have : ¬ ∀ t < padLen rs R, ω (hdrLen rs + t) = false := fun h => by
        rw [h t h2] at h1; exact Bool.false_ne_true h1
      simp only [this, false_and, ite_false]

theorem determined_all (ω ω' : ℕ → Bool) (h : ∀ i < usedOf rs ω, ω i = ω' i) :
    decode (rs.map RowBox.split) (takeBits ω' (len rs)) =
        decode (rs.map RowBox.split) (takeBits ω (len rs)) ∧
      usedOf rs ω' = usedOf rs ω ∧ cmpOf rs ω' = cmpOf rs ω := by
  rw [result_eq, result_eq]
  unfold usedOf at h
  unfold usedOf cmpOf
  cases hR : rs[hdr rs ω]? with
  | none =>
    rw [hR] at h
    rw [hdr_congr rs h, hR]
    exact ⟨rfl, rfl, rfl⟩
  | some R =>
    rw [hR] at h
    simp only at h ⊢
    have hmem : R ∈ rs := List.mem_of_getElem? hR
    have hadd := padLen_add rs hmem
    have hrl := readLen_le_boxLen R (dRound rs R ω)
    cases hp : padOne rs R ω with
    | some t =>
      rw [hp] at h
      simp only at h
      have ht := ((padOne_eq_some rs).1 hp).2.1
      rw [hdr_congr rs fun i hi => h i (by omega), hR]
      simp only
      rw [padOne_congr_some rs hp h]
      exact ⟨rfl, rfl, rfl⟩
    | none =>
      rw [hp] at h
      simp only at h
      have hfin : ∀ i < hdrLen rs + padLen rs R + readLen (lens R.box) (dRound rs R ω),
          ω i = ω' i := by
        intro i hi
        apply h
        split_ifs
        · rw [len_eq]; omega
        · exact hi
      rw [hdr_congr rs fun i hi => hfin i (by omega), hR]
      simp only
      rw [padOne_congr rs fun i hi => hfin i (by omega), hp]
      simp only
      obtain ⟨hd, hv⟩ := dRound_congr rs hfin
      rw [hd, hv]
      refine ⟨?_, rfl, rfl⟩
      split_ifs with hacc
      · -- accepted: all `q` bits agree
        have hall : ∀ i < len rs, ω i = ω' i := by
          intro i hi; apply h; rw [ite_eq_left_iff.mpr (fun h' => absurd hacc h')]; exact hi
        have hf : fields rs R ω' = fields rs R ω := by
          unfold fields fieldsOf fieldBits fieldWord
          funext j
          congr 1
          apply List.ofFn_inj.2
          funext t
          have hbl : boxLen R.box = ∑ j, lens R.box j := rfl
          exact (hall _ (by rw [len_eq]; have := (slot (lens R.box) j t).2; omega)).symm
        rw [hf]
      · rfl

/-- **The refined trial.** Header, padding bit by bit, then the fields in rounds until the
verdict is known; on acceptance the rest of the word is read and decoded. -/
def fairTrial : Trial α where
  result ω := decode (rs.map RowBox.split) (takeBits ω (len rs))
  used := usedOf rs
  cost := cmpOf rs
  determined := determined_all rs

theorem fairTrial_result (ω : ℕ → Bool) :
    (fairTrial rs).result ω =
      decode (rs.map RowBox.split) (takeBits ω (wordLen (rs.map RowBox.split))) := by
  rw [wordLen_split]; rfl

/-- On success all `q` bits are read. -/
theorem used_of_success {ω : ℕ → Bool} (h : (fairTrial rs).result ω ≠ none) :
    (fairTrial rs).used ω = len rs := by
  change decode _ _ ≠ none at h
  change usedOf rs ω = len rs
  rw [result_eq] at h
  unfold usedOf
  cases hR : rs[hdr rs ω]? with
  | none => rw [hR] at h; exact absurd rfl h
  | some R =>
    rw [hR] at h
    simp only at h ⊢
    cases hp : padOne rs R ω with
    | some t => rw [hp] at h; exact absurd rfl h
    | none =>
      rw [hp] at h
      simp only at h ⊢
      split_ifs at h ⊢ with hacc
      · rfl
      · exact absurd rfl h

theorem used_le_len (ω : ℕ → Bool) : (fairTrial rs).used ω ≤ len rs := by
  change usedOf rs ω ≤ len rs
  unfold usedOf
  rw [len_eq]
  cases hR : rs[hdr rs ω]? with
  | none => simp
  | some R =>
    simp only
    have hadd := padLen_add rs (List.mem_of_getElem? hR)
    have hrl := readLen_le_boxLen R (dRound rs R ω)
    cases hp : padOne rs R ω with
    | some t =>
      have := ((padOne_eq_some rs).1 hp).2.1
      simp only; omega
    | none =>
      simp only; split_ifs
      · exact le_rfl
      · omega

end Trial

/-! ## Bits read on failure -/

section Failure

variable {α : Type*} (rs : List (RowBox α))

/-- The header and padding that lead to the fields of box number `i`. -/
def lead (i : Fin rs.length) : List Bool :=
  toBits (hdrLen rs) i ++ List.replicate (padLen rs rs[i]) false

theorem length_lead (i : Fin rs.length) : (lead rs i).length = hdrLen rs + padLen rs rs[i] := by
  simp [lead]

/-- A pointwise bound on the bits read by a failed trial: the header, the inspected padding
(at most the number of initial zero runs), and the bits read in the rounds. -/
def failBound (ω : ℕ → Bool) : ℕ :=
  hdrLen rs + ((Finset.range (payLen rs)).filter fun t => ∀ i < t, ω (hdrLen rs + i) = false).card +
    ∑ i : Fin rs.length, if takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i then
      readLen (lens rs[i].box) (dRound rs rs[i] ω) else 0

theorem hdr_lt (i : ℕ) (hi : i < rs.length) : i < 2 ^ hdrLen rs := by
  have := le_two_pow_fieldLen rs.length
  simp only [hdrLen, headerLen, List.length_map]
  omega

theorem usedFail_le (ω : ℕ → Bool) :
    (if (fairTrial rs).result ω = none then (fairTrial rs).used ω else 0) ≤ failBound rs ω := by
  change (if decode _ _ = none then usedOf rs ω else 0) ≤ _
  rw [result_eq]
  unfold usedOf failBound
  cases hR : rs[hdr rs ω]? with
  | none => simp only; split_ifs <;> omega
  | some R =>
    simp only
    have hi : hdr rs ω < rs.length := (List.getElem?_eq_some_iff.1 hR).1
    have hRi : rs[hdr rs ω] = R := (List.getElem?_eq_some_iff.1 hR).2
    have hadd := padLen_add rs (List.mem_of_getElem? hR)
    cases hp : padOne rs R ω with
    | some t =>
      obtain ⟨_, ht, hz⟩ := (padOne_eq_some rs).1 hp
      simp only [ite_true]
      have : t + 1 ≤ ((Finset.range (payLen rs)).filter
          fun t => ∀ i < t, ω (hdrLen rs + i) = false).card := by
        have hsub : Finset.range (t + 1) ⊆ (Finset.range (payLen rs)).filter
            fun t => ∀ i < t, ω (hdrLen rs + i) = false := by
          intro t' ht'
          simp only [Finset.mem_range] at ht'
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, fun i hi => hz i (by omega)⟩
        simpa using Finset.card_le_card hsub
      omega
    | none =>
      have hz := (padOne_eq_none rs).1 hp
      subst hRi
      simp only
      split_ifs with hacc hnone
      · simp at hnone
      · exact Nat.zero_le _
      · have hP : padLen rs rs[hdr rs ω] ≤ ((Finset.range (payLen rs)).filter
            fun t => ∀ i < t, ω (hdrLen rs + i) = false).card := by
          have hsub : Finset.range (padLen rs rs[hdr rs ω]) ⊆ (Finset.range (payLen rs)).filter
              fun t => ∀ i < t, ω (hdrLen rs + i) = false := by
            intro t' ht'
            simp only [Finset.mem_range] at ht'
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, fun i hi => hz i (by omega)⟩
          simpa using Finset.card_le_card hsub
        have hlead : takeBits ω (hdrLen rs + padLen rs rs[hdr rs ω]) =
            lead rs ⟨hdr rs ω, hi⟩ := by
          simp only [lead, Fin.getElem_fin]
          apply List.ext_getElem (by simp)
          intro j hj _
          simp only [takeBits, List.length_ofFn] at hj
          simp only [takeBits, List.getElem_ofFn]
          by_cases hjh : j < hdrLen rs
          · rw [List.getElem_append_left (by simpa using hjh)]
            have h1 := toBits_ofBits (takeBits ω (hdrLen rs))
            simp only [Bits.takeBits_length] at h1
            have h2 : toBits (hdrLen rs) (hdr rs ω) = takeBits ω (hdrLen rs) := h1
            simp only [h2, takeBits, List.getElem_ofFn]
          · rw [List.getElem_append_right (by simpa using hjh)]
            simp only [List.getElem_replicate, length_toBits]
            have := hz (j - hdrLen rs) (by omega)
            rwa [show hdrLen rs + (j - hdrLen rs) = j by omega] at this
        have hterm : readLen (lens rs[hdr rs ω].box) (dRound rs rs[hdr rs ω] ω) ≤
            ∑ i : Fin rs.length, if takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i then
              readLen (lens rs[i].box) (dRound rs rs[i] ω) else 0 := by
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ ⟨hdr rs ω, hi⟩))
          simp only [Fin.getElem_fin] at hlead ⊢
          simp only [hlead, ite_true, le_refl]
        omega
      · exact Nat.zero_le _

end Failure

/-! ## Expectations -/

section Expectations

variable {α : Type*} (rs : List (RowBox α))

/-- The expected number of bits read in the rounds of a box, on a fresh stream: at most `d`
bits per round and at most `2 C₂` rounds in expectation. -/
theorem lintegral_readLen_le (R : RowBox α) :
    ∫⁻ ω, (readLen (lens R.box) (decisionRound R.rows R.thr (lens R.box)
        (fieldsOf (lens R.box) fun c => ω c)) : ℝ≥0∞) ∂fairBits ≤
      R.box.dim * ENNReal.ofReal (2 * roundConst R.rows) := by
  set k := lens R.box
  rw [lintegral_prefix (∑ j, k j) fun u =>
      (readLen k (decisionRound R.rows R.thr k (fieldsOf k u)) : ℝ≥0∞),
    sum_fieldsOf k fun W => (readLen k (decisionRound R.rows R.thr k W) : ℝ≥0∞)]
  have h := lintegral_decisionRound_le R.rows R.thr k
  rw [lintegral_fields k fun W => (decisionRound R.rows R.thr k W : ℝ≥0∞)] at h
  calc (∑ W ∈ words k, (readLen k (decisionRound R.rows R.thr k W) : ℝ≥0∞)) * 2⁻¹ ^ ∑ j, k j
      ≤ (∑ W ∈ words k, (R.box.dim : ℝ≥0∞) * decisionRound R.rows R.thr k W) *
          2⁻¹ ^ ∑ j, k j := by
        gcongr with W
        exact_mod_cast readLen_le_mul k (decisionRound R.rows R.thr k W)
    _ = R.box.dim * ((∑ W ∈ words k, (decisionRound R.rows R.thr k W : ℝ≥0∞)) *
          2⁻¹ ^ ∑ j, k j) := by rw [← Finset.mul_sum, mul_assoc]
    _ ≤ _ := by gcongr

/-- The stream-side expression of the round bits of box `R`. -/
theorem readLen_dRound_eq (R : RowBox α) (ω : ℕ → Bool) :
    readLen (lens R.box) (dRound rs R ω) =
      (fun ω' : ℕ → Bool => readLen (lens R.box) (decisionRound R.rows R.thr (lens R.box)
        (fieldsOf (lens R.box) fun c => ω' c))) (shiftBits (hdrLen rs + padLen rs R) ω) := rfl

theorem measurable_readLen (R : RowBox α) :
    Measurable fun ω : ℕ → Bool => (readLen (lens R.box) (decisionRound R.rows R.thr (lens R.box)
        (fieldsOf (lens R.box) fun c => ω c)) : ℝ≥0∞) :=
  measurable_of_prefix (∑ j, lens R.box j) (fun u => (readLen (lens R.box)
    (decisionRound R.rows R.thr (lens R.box) (fieldsOf (lens R.box) u)) : ℝ≥0∞)) fun _ => rfl

theorem measurableSet_lead (i : Fin rs.length) :
    MeasurableSet {ω : ℕ → Bool | takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i} := by
  have := measurableSet_prefix (hdrLen rs + padLen rs rs[i])
    fun w => List.ofFn w = lead rs i
  simpa [takeBits] using this

theorem fairBits_lead (i : Fin rs.length) :
    fairBits {ω : ℕ → Bool | takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i} =
      2⁻¹ ^ (hdrLen rs + padLen rs rs[i]) := by
  have h := Bits.fairBits_takeBits_eq (lead rs i)
  rwa [length_lead] at h

theorem lead_term_eq (i : Fin rs.length) :
    (fun ω => if takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i then
        (readLen (lens rs[i].box) (dRound rs rs[i] ω) : ℝ≥0∞) else 0) =
      {ω : ℕ → Bool | takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i}.indicator
        fun ω => (fun ω' : ℕ → Bool => (readLen (lens rs[i].box)
        (decisionRound rs[i].rows rs[i].thr (lens rs[i].box)
          (fieldsOf (lens rs[i].box) fun c => ω' c)) : ℝ≥0∞))
        (shiftBits (hdrLen rs + padLen rs rs[i]) ω) := by
  funext ω
  simp only [Set.indicator, Set.mem_ofPred_eq]
  rfl

theorem measurable_lead_term (i : Fin rs.length) :
    Measurable fun ω => if takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i then
        (readLen (lens rs[i].box) (dRound rs rs[i] ω) : ℝ≥0∞) else 0 := by
  rw [lead_term_eq]
  exact ((measurable_readLen rs[i]).comp (Reuse.measurable_shift _)).indicator
    (measurableSet_lead rs i)

theorem lintegral_lead_readLen (i : Fin rs.length) :
    ∫⁻ ω, (if takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i then
        (readLen (lens rs[i].box) (dRound rs rs[i] ω) : ℝ≥0∞) else 0) ∂fairBits ≤
      2⁻¹ ^ hdrLen rs * (rs[i].box.dim * ENNReal.ofReal (2 * roundConst rs[i].rows)) := by
  set A := {ω : ℕ → Bool | takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i}
  have hfun : (fun ω => if takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i then
        (readLen (lens rs[i].box) (dRound rs rs[i] ω) : ℝ≥0∞) else 0) =
      A.indicator fun ω => (fun ω' : ℕ → Bool => (readLen (lens rs[i].box)
        (decisionRound rs[i].rows rs[i].thr (lens rs[i].box)
          (fieldsOf (lens rs[i].box) fun c => ω' c)) : ℝ≥0∞))
        (shiftBits (hdrLen rs + padLen rs rs[i]) ω) := by
    funext ω
    simp only [Set.indicator, A, Set.mem_ofPred_eq]
    rfl
  rw [hfun, lintegral_indicator (measurableSet_lead rs i)]
  rw [setLIntegral_shiftBits (o := hdrLen rs + padLen rs rs[i]) ?_ (measurable_readLen rs[i])]
  · rw [fairBits_lead, pow_add]
    calc 2⁻¹ ^ hdrLen rs * 2⁻¹ ^ padLen rs rs[i] * ∫⁻ ω, _ ∂fairBits
        ≤ 2⁻¹ ^ hdrLen rs * 1 * (rs[i].box.dim * ENNReal.ofReal (2 * roundConst rs[i].rows)) := by
          gcongr
          · exact pow_le_one₀ (by simp) (by simp)
          · exact lintegral_readLen_le rs[i]
      _ = _ := by rw [mul_one]
  · intro ω ω' h hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← hω]
    exact (Trial.takeBits_congr h).symm

/-- **Bits read on failure.** If every box has dimension at most `d₀` and rows with
`C₂ ≤ C`, the expected number of bits read by a failed trial is at most `h₀ + 2 + 2 d₀ C`,
whatever the field lengths and thresholds. -/
theorem lintegral_usedFail_le {d₀ : ℕ} {C : ℝ} (hd : ∀ R ∈ rs, R.box.dim ≤ d₀)
    (hC : ∀ R ∈ rs, roundConst R.rows ≤ C) :
    ∫⁻ ω, (if (fairTrial rs).result ω = none then ((fairTrial rs).used ω : ℝ≥0∞) else 0)
        ∂fairBits ≤ hdrLen rs + 2 + d₀ * ENNReal.ofReal (2 * C) := by
  have hpt : ∀ ω, (if (fairTrial rs).result ω = none then ((fairTrial rs).used ω : ℝ≥0∞) else 0)
      ≤ (hdrLen rs : ℝ≥0∞) +
        ∑ t ∈ Finset.range (payLen rs),
          {ω : ℕ → Bool | ∀ i < t, ω (hdrLen rs + i) = false}.indicator 1 ω +
        ∑ i : Fin rs.length, (if takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i then
          (readLen (lens rs[i].box) (dRound rs rs[i] ω) : ℝ≥0∞) else 0) := by
    intro ω
    have h := usedFail_le rs ω
    have h' : ((if (fairTrial rs).result ω = none then (fairTrial rs).used ω else 0 : ℕ) :
        ℝ≥0∞) ≤ (failBound rs ω : ℝ≥0∞) := by exact_mod_cast h
    refine le_trans (le_of_eq ?_) (h'.trans (le_of_eq ?_))
    · split_ifs <;> simp
    · unfold failBound
      push_cast
      congr 2
      · rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
        split_ifs <;> simp
  have hm1 : Measurable fun ω : ℕ → Bool => ∑ t ∈ Finset.range (payLen rs),
      {ω : ℕ → Bool | ∀ i < t, ω (hdrLen rs + i) = false}.indicator (1 : (ℕ → Bool) → ℝ≥0∞) ω :=
    Finset.measurable_sum _ fun t _ => measurable_one.indicator (measurableSet_zeros _ t)
  refine (lintegral_mono hpt).trans ?_
  have hm0 : Measurable fun ω : ℕ → Bool => (hdrLen rs : ℝ≥0∞) + ∑ t ∈ Finset.range (payLen rs),
      {ω : ℕ → Bool | ∀ i < t, ω (hdrLen rs + i) = false}.indicator (1 : (ℕ → Bool) → ℝ≥0∞) ω :=
    measurable_const.add hm1
  rw [lintegral_add_left hm0, lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one,
    lintegral_finsetSum _ fun t _ => measurable_one.indicator (measurableSet_zeros _ t)]
  have hpad : ∑ t ∈ Finset.range (payLen rs), ∫⁻ ω, {ω : ℕ → Bool | ∀ i < t,
      ω (hdrLen rs + i) = false}.indicator (1 : (ℕ → Bool) → ℝ≥0∞) ω ∂fairBits ≤ 2 := by
    simp_rw [lintegral_indicator_one (measurableSet_zeros _ _), fairBits_zeros]
    exact (sum_le_tsum (Finset.range _)).trans (by rw [ENNReal.tsum_geometric]; norm_num)
  rw [lintegral_finsetSum _ fun i _ => measurable_lead_term rs i]
  have hs : (rs.length : ℝ≥0∞) * 2⁻¹ ^ hdrLen rs ≤ 1 := by
    rw [Bits.two_inv_pow, ← div_eq_mul_inv]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    have : hdrLen rs = fieldLen rs.length := by simp [hdrLen, headerLen]
    rw [this]
    exact_mod_cast le_two_pow_fieldLen rs.length
  have hrow : ∑ i : Fin rs.length, ∫⁻ ω, (if takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i
      then (readLen (lens rs[i].box) (dRound rs rs[i] ω) : ℝ≥0∞) else 0) ∂fairBits ≤
      d₀ * ENNReal.ofReal (2 * C) := by
    calc _ ≤ ∑ _i : Fin rs.length, 2⁻¹ ^ hdrLen rs * (d₀ * ENNReal.ofReal (2 * C)) := by
          refine Finset.sum_le_sum fun i _ => (lintegral_lead_readLen rs i).trans ?_
          have hmem : rs[i] ∈ rs := List.getElem_mem _
          gcongr
          · exact_mod_cast hd _ hmem
          · exact hC _ hmem
      _ = (rs.length : ℝ≥0∞) * 2⁻¹ ^ hdrLen rs * (d₀ * ENNReal.ofReal (2 * C)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      _ ≤ 1 * (d₀ * ENNReal.ofReal (2 * C)) := by gcongr
      _ = _ := one_mul _
  calc (hdrLen rs : ℝ≥0∞) + _ + _ ≤ hdrLen rs + 2 + d₀ * ENNReal.ofReal (2 * C) := by
        gcongr

end Expectations

/-! ## Comparisons, success and restarts -/

section Restarts

variable {α : Type*} (rs : List (RowBox α))

/-- A quantity determined by the first `q` bits of the stream. -/
theorem fairTrial_congr {ω ω' : ℕ → Bool} (h : ∀ i < len rs, ω i = ω' i) :
    (fairTrial rs).result ω' = (fairTrial rs).result ω ∧
      (fairTrial rs).used ω' = (fairTrial rs).used ω ∧
      (fairTrial rs).cost ω' = (fairTrial rs).cost ω :=
  (fairTrial rs).determined ω ω' fun i hi => h i (hi.trans_le (used_le_len rs ω))

theorem takeBits_eq_lead {ω : ℕ → Bool} {R : RowBox α} (hR : rs[hdr rs ω]? = some R)
    (hp : padOne rs R ω = none) :
    takeBits ω (hdrLen rs + padLen rs R) =
      lead rs ⟨hdr rs ω, (List.getElem?_eq_some_iff.1 hR).1⟩ := by
  have hz := (padOne_eq_none rs).1 hp
  obtain ⟨hi, hRi⟩ := List.getElem?_eq_some_iff.1 hR
  subst hRi
  simp only [lead, Fin.getElem_fin]
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [takeBits, List.length_ofFn] at hj
  simp only [takeBits, List.getElem_ofFn]
  by_cases hjh : j < hdrLen rs
  · rw [List.getElem_append_left (by simpa using hjh)]
    have h1 := toBits_ofBits (takeBits ω (hdrLen rs))
    simp only [Bits.takeBits_length] at h1
    have h2 : toBits (hdrLen rs) (hdr rs ω) = takeBits ω (hdrLen rs) := h1
    simp only [h2, takeBits, List.getElem_ofFn]
  · rw [List.getElem_append_right (by simpa using hjh)]
    simp only [List.getElem_replicate, length_toBits]
    have := hz (j - hdrLen rs) (by omega)
    rwa [show hdrLen rs + (j - hdrLen rs) = j by omega] at this

theorem cmp_le (ω : ℕ → Bool) :
    (fairTrial rs).cost ω ≤ ∑ i : Fin rs.length,
      if takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i then dRound rs rs[i] ω + 1 else 0 := by
  change cmpOf rs ω ≤ _
  unfold cmpOf
  cases hR : rs[hdr rs ω]? with
  | none => exact Nat.zero_le _
  | some R =>
    simp only
    cases hp : padOne rs R ω with
    | some t => exact Nat.zero_le _
    | none =>
      simp only
      have hl := takeBits_eq_lead rs hR hp
      obtain ⟨hi, hRi⟩ := List.getElem?_eq_some_iff.1 hR
      subst hRi
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ ⟨hdr rs ω, hi⟩))
      simp only [Fin.getElem_fin] at hl ⊢
      simp [hl]

/-- The expectation of a function of the fields of box `i`, on the event that the header and
padding lead to them. -/
theorem lintegral_lead (i : Fin rs.length) (f : (Fin rs[i].box.dim → ℕ) → ℝ≥0∞) :
    ∫⁻ ω, (if takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i then
        f (fields rs rs[i] ω) else 0) ∂fairBits =
      2⁻¹ ^ (hdrLen rs + padLen rs rs[i]) *
        ∫⁻ ω, f (fieldsOfBits (lens rs[i].box) ω) ∂fairBits := by
  set k := lens rs[i].box
  have hfun : (fun ω => if takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i then
        f (fields rs rs[i] ω) else 0) =
      {ω : ℕ → Bool | takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i}.indicator
        fun ω => (fun ω' : ℕ → Bool => f (fieldsOf k fun c => ω' c))
          (shiftBits (hdrLen rs + padLen rs rs[i]) ω) := by
    funext ω
    simp only [Set.indicator, Set.mem_ofPred_eq]
    rfl
  have hm : Measurable fun ω' : ℕ → Bool => f (fieldsOf k fun c => ω' c) :=
    measurable_of_prefix (∑ j, k j) (fun u => f (fieldsOf k u)) fun _ => rfl
  rw [hfun, lintegral_indicator (measurableSet_lead rs i),
    setLIntegral_shiftBits ?_ hm, fairBits_lead]
  · congr 1
    rw [lintegral_prefix (∑ j, k j) fun u => f (fieldsOf k u), sum_fieldsOf k f,
      lintegral_fields]
  · intro ω ω' h hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← hω]
    exact (Trial.takeBits_congr h).symm

/-- **Expected comparisons of one trial.** At most `2 C + 1`, whatever the field lengths and
thresholds. -/
theorem lintegral_cost_le {C : ℝ} (hC : ∀ R ∈ rs, roundConst R.rows ≤ C) :
    ∫⁻ ω, ((fairTrial rs).cost ω : ℝ≥0∞) ∂fairBits ≤ ENNReal.ofReal (2 * C) + 1 := by
  have hpt : ∀ ω, ((fairTrial rs).cost ω : ℝ≥0∞) ≤ ∑ i : Fin rs.length,
      (if takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i then
        ((decisionRound rs[i].rows rs[i].thr (lens rs[i].box) (fields rs rs[i] ω) : ℝ≥0∞) + 1)
        else 0) := by
    intro ω
    have := cmp_le rs ω
    have h' : ((fairTrial rs).cost ω : ℝ≥0∞) ≤ ((∑ i : Fin rs.length,
        if takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i then dRound rs rs[i] ω + 1
        else 0 : ℕ) : ℝ≥0∞) := by exact_mod_cast this
    refine h'.trans (le_of_eq ?_)
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [dRound]
  have hmeas : ∀ i : Fin rs.length, Measurable fun ω =>
      (if takeBits ω (hdrLen rs + padLen rs rs[i]) = lead rs i then
        ((decisionRound rs[i].rows rs[i].thr (lens rs[i].box) (fields rs rs[i] ω) : ℝ≥0∞) + 1)
        else 0) := by
    intro i
    refine measurable_of_congr (len rs) fun ω ω' h => ?_
    have hmem : rs[i] ∈ rs := List.getElem_mem _
    have hle := padLen_add rs hmem
    have hbl : boxLen rs[i].box = ∑ j, lens rs[i].box j := rfl
    have h1 : takeBits ω (hdrLen rs + padLen rs rs[i]) = takeBits ω' (hdrLen rs + padLen rs rs[i]) :=
      Trial.takeBits_congr fun j hj => h j (by rw [len_eq]; omega)
    have h2 : fields rs rs[i] ω = fields rs rs[i] ω' := by
      unfold fields fieldWord
      congr 1
      funext c
      exact h _ (by rw [len_eq]; have := c.2; omega)
    rw [h1, h2]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ fun i _ => hmeas i]
  have hs : (rs.length : ℝ≥0∞) * 2⁻¹ ^ hdrLen rs ≤ 1 := by
    rw [Bits.two_inv_pow, ← div_eq_mul_inv]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    have : hdrLen rs = fieldLen rs.length := by simp [hdrLen, headerLen]
    rw [this]
    exact_mod_cast le_two_pow_fieldLen rs.length
  calc _ ≤ ∑ _i : Fin rs.length, 2⁻¹ ^ hdrLen rs * (ENNReal.ofReal (2 * C) + 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [lintegral_lead rs i fun W =>
          (decisionRound rs[i].rows rs[i].thr (lens rs[i].box) W : ℝ≥0∞) + 1,
          lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          pow_add]
        have hmem : rs[i] ∈ rs := List.getElem_mem _
        calc 2⁻¹ ^ hdrLen rs * 2⁻¹ ^ padLen rs rs[i] * (∫⁻ ω, _ ∂fairBits + 1)
            ≤ 2⁻¹ ^ hdrLen rs * 1 * (ENNReal.ofReal (2 * roundConst rs[i].rows) + 1) := by
              gcongr
              · exact pow_le_one₀ (by simp) (by simp)
              · exact lintegral_decisionRound_le _ _ _
          _ ≤ 2⁻¹ ^ hdrLen rs * (ENNReal.ofReal (2 * C) + 1) := by
              rw [mul_one]
              gcongr
              exact hC _ hmem
    _ = (rs.length : ℝ≥0∞) * 2⁻¹ ^ hdrLen rs * (ENNReal.ofReal (2 * C) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ ≤ 1 * (ENNReal.ofReal (2 * C) + 1) := by gcongr
    _ = _ := one_mul _

theorem measurable_usedFail :
    Measurable fun ω => (if (fairTrial rs).result ω = none then ((fairTrial rs).used ω : ℝ≥0∞)
      else 0) :=
  measurable_of_congr (len rs) fun ω ω' h => by
    obtain ⟨h1, h2, -⟩ := fairTrial_congr rs h
    rw [h1, h2]

theorem measurableSet_success : MeasurableSet {ω | (fairTrial rs).result ω ≠ none} := by
  classical
  have := measurable_of_congr (β := Bool) (f := fun ω => decide ((fairTrial rs).result ω ≠ none))
    (len rs) (fun ω ω' h => by rw [(fairTrial_congr rs h).1])
    (measurableSet_singleton true)
  convert this using 1
  ext ω; simp

/-- `E[bits of one trial] = q p + E[bits on failure]`. -/
theorem lintegral_used_eq :
    ∫⁻ ω, ((fairTrial rs).used ω : ℝ≥0∞) ∂fairBits =
      len rs * (fairTrial rs).succProb +
        ∫⁻ ω, (if (fairTrial rs).result ω = none then ((fairTrial rs).used ω : ℝ≥0∞) else 0)
          ∂fairBits := by
  have hpt : (fun ω => ((fairTrial rs).used ω : ℝ≥0∞)) = fun ω =>
      {ω | (fairTrial rs).result ω ≠ none}.indicator (fun _ => (len rs : ℝ≥0∞)) ω +
        (if (fairTrial rs).result ω = none then ((fairTrial rs).used ω : ℝ≥0∞) else 0) := by
    funext ω
    by_cases h : (fairTrial rs).result ω = none
    · simp [h]
    · simp [h, used_of_success rs h]
  rw [hpt, lintegral_add_right _ (measurable_usedFail rs),
    lintegral_indicator_const (measurableSet_success rs)]
  rfl

/-- **Fair bits after restarts.** `E[bits] = q + E[bits on failure] / p` when `p ≠ 0`. -/
theorem lintegral_totalUsed_eq (hp : (fairTrial rs).succProb ≠ 0) :
    ∫⁻ ω, (fairTrial rs).totalUsed ω ∂fairBits =
      len rs + (∫⁻ ω, (if (fairTrial rs).result ω = none then ((fairTrial rs).used ω : ℝ≥0∞)
        else 0) ∂fairBits) / (fairTrial rs).succProb := by
  rw [Trial.lintegral_totalUsed, lintegral_used_eq, ENNReal.add_div,
    ENNReal.mul_div_cancel_right hp (Trial.succProb_ne_top _)]

end Restarts

/-! ## The refinement on a represented set -/

section Summary

variable {α : Type*} (rs : List (RowBox α)) {S : Set α}

theorem fairTrial_succProb (h : Box.Represents (rs.map RowBox.box) S) :
    (fairTrial rs).succProb = (S.ncard : ℝ≥0∞) * 2⁻¹ ^ len rs := by
  rw [Uniform.succProb_eq (represents_split rs h) (fairTrial_result rs), wordLen_split]

theorem fairTrial_uniform (h : Box.Represents (rs.map RowBox.box) S) :
    UniformOutput fairBits (fairTrial rs).output S :=
  Uniform.uniformOutput_of_decode (represents_split rs h) (fairTrial_result rs)

theorem fairTrial_halts (h : Box.Represents (rs.map RowBox.box) S) (hS : S.Nonempty) :
    fairBits {ω | (fairTrial rs).output ω = none} = 0 :=
  Uniform.halts_of_decode (represents_split rs h) hS (fairTrial_result rs)

theorem clog_le_logb_add_one {n : ℕ} (hn : 1 ≤ n) : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have hlt := Nat.pow_pred_clog_lt_self 2 h
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h
    have : ((Nat.clog 2 n - 1 : ℕ) : ℝ) ≤ Real.logb 2 n := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < n)),
        Real.rpow_natCast]
      have : (Nat.clog 2 n).pred = Nat.clog 2 n - 1 := rfl
      rw [this] at hlt
      exact_mod_cast hlt.le
    push_cast [Nat.cast_sub (by omega : 1 ≤ Nat.clog 2 n)] at this
    linarith
  · have : n = 1 := by omega
    subst this
    simp

/-- **Fair-bit refinement on a represented set.** Let `S` be finite and nonempty, represented by
boxes tested by rows, with at most `d₀` coordinates and rows of constant `C₂ ≤ C`. If the word
length satisfies `q ≤ c + ⌈log₂ |S|⌉` and the success probability `p ≥ 2^{-c}`, then restarting
the refined trial

* returns an exactly uniform point of `S` and stops almost surely;
* reads in expectation at most `log₂ |S| + c + 1 + (h₀ + 2 + 2 d₀ C) 2^c` fair bits;
* makes in expectation at most `(2 C + 1) 2^c` comparisons of rows with the extrema;
* and one trial reads in expectation at most `h₀ + 2 + 2 d₀ C` bits when it fails.

All bounds are uniform in the field lengths and thresholds. -/
theorem fair_refinement (h : Box.Represents (rs.map RowBox.box) S) (hS : S.Nonempty)
    {c d₀ : ℕ} {C : ℝ} (hC0 : 0 ≤ C) (hq : len rs ≤ c + Nat.clog 2 S.ncard)
    (hp : (2⁻¹ : ℝ≥0∞) ^ c ≤ (fairTrial rs).succProb)
    (hd : ∀ R ∈ rs, R.box.dim ≤ d₀) (hC : ∀ R ∈ rs, roundConst R.rows ≤ C) :
    UniformOutput fairBits (fairTrial rs).output S ∧
      fairBits {ω | (fairTrial rs).output ω = none} = 0 ∧
      ∫⁻ ω, (if (fairTrial rs).result ω = none then ((fairTrial rs).used ω : ℝ≥0∞) else 0)
        ∂fairBits ≤ ENNReal.ofReal (hdrLen rs + 2 + 2 * d₀ * C) ∧
      ∫⁻ ω, (fairTrial rs).totalUsed ω ∂fairBits ≤
        ENNReal.ofReal (Real.logb 2 S.ncard + (c + 1 + (hdrLen rs + 2 + 2 * d₀ * C) * 2 ^ c)) ∧
      ∫⁻ ω, (fairTrial rs).totalCost ω ∂fairBits ≤ ENNReal.ofReal ((2 * C + 1) * 2 ^ c) := by
  have hp0 : (fairTrial rs).succProb ≠ 0 := fun h0 =>
    pow_ne_zero c (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) (le_zero_iff.1 (h0 ▸ hp))
  have hfail := lintegral_usedFail_le rs hd hC
  have hK : (hdrLen rs : ℝ≥0∞) + 2 + d₀ * ENNReal.ofReal (2 * C) =
      ENNReal.ofReal (hdrLen rs + 2 + 2 * d₀ * C) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
      show (2 : ℝ) * d₀ * C = d₀ * (2 * C) by ring, ENNReal.ofReal_mul (Nat.cast_nonneg d₀),
      ENNReal.ofReal_natCast]
  rw [hK] at hfail
  have hinv : ∀ x : ℝ≥0∞, x / (2⁻¹ : ℝ≥0∞) ^ c = x * ENNReal.ofReal (2 ^ c) := by
    intro x
    rw [div_eq_mul_inv, ENNReal.inv_pow, inv_inv, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  have hcard : 1 ≤ S.ncard := (Set.ncard_pos (Box.Represents.finite h)).2 hS
  refine ⟨fairTrial_uniform rs h, fairTrial_halts rs h hS, hfail, ?_, ?_⟩
  · rw [lintegral_totalUsed_eq rs hp0]
    calc (len rs : ℝ≥0∞) + _ / (fairTrial rs).succProb
        ≤ ENNReal.ofReal (Real.logb 2 S.ncard + (c + 1)) +
          ENNReal.ofReal (hdrLen rs + 2 + 2 * d₀ * C) / (2⁻¹ : ℝ≥0∞) ^ c := by
          gcongr
          rw [← ENNReal.ofReal_natCast]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (len rs : ℝ) ≤ c + Nat.clog 2 S.ncard := by exact_mod_cast hq
          have h2 := clog_le_logb_add_one hcard
          linarith
      _ = _ := by
          have hlog : 0 ≤ Real.logb 2 S.ncard :=
            Real.logb_nonneg (by norm_num) (by exact_mod_cast hcard)
          rw [hinv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          congr 1; ring
  · rw [Trial.lintegral_totalCost]
    calc _ ≤ (ENNReal.ofReal (2 * C) + 1) / (2⁻¹ : ℝ≥0∞) ^ c :=
          ENNReal.div_le_div (lintegral_cost_le rs hC) hp
      _ = _ := by
          rw [hinv, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]

/-- **Time from comparisons.** If a realization of the trial costs at most `a` per comparison
plus `a` (for example `a = K L` for linear work per round and for the final decoding), then its
total expected cost after restarts is at most `a (2 C + 2) 2^c`. Independence of the cost and the
outcome of a trial is not needed. -/
theorem lintegral_restartSum_le_of_cost {c : ℕ} {C : ℝ} (hC : ∀ R ∈ rs, roundConst R.rows ≤ C)
    (hp : (2⁻¹ : ℝ≥0∞) ^ c ≤ (fairTrial rs).succProb) {a : ℝ≥0∞}
    {cost : (ℕ → Bool) → ℝ≥0∞} (hm : Measurable cost)
    (hle : ∀ ω, cost ω ≤ a * ((fairTrial rs).cost ω + 1)) :
    ∫⁻ ω, (fairTrial rs).restartSum cost ω ∂fairBits ≤
      a * (ENNReal.ofReal (2 * C) + 2) * ENNReal.ofReal (2 ^ c) := by
  have hE : ∫⁻ ω, cost ω ∂fairBits ≤ a * (ENNReal.ofReal (2 * C) + 2) := by
    have hmc : Measurable fun ω => ((fairTrial rs).cost ω : ℝ≥0∞) :=
      measurable_of_congr (len rs) fun ω ω' h => by rw [(fairTrial_congr rs h).2.2]
    calc ∫⁻ ω, cost ω ∂fairBits ≤ ∫⁻ ω, a * ((fairTrial rs).cost ω + 1) ∂fairBits :=
          lintegral_mono hle
      _ = a * (∫⁻ ω, ((fairTrial rs).cost ω : ℝ≥0∞) ∂fairBits + 1) := by
          have hm1 : Measurable fun ω => ((fairTrial rs).cost ω : ℝ≥0∞) + 1 :=
            hmc.add measurable_const
          rw [lintegral_const_mul a hm1, lintegral_add_right _ measurable_const, lintegral_const,
            measure_univ, mul_one]
      _ ≤ a * (ENNReal.ofReal (2 * C) + 1 + 1) := by gcongr; exact lintegral_cost_le rs hC
      _ = a * (ENNReal.ofReal (2 * C) + 2) := by rw [add_assoc, one_add_one_eq_two]
  refine ((fairTrial rs).lintegral_restartSum_le hm hE hp).trans (le_of_eq ?_)
  rw [div_eq_mul_inv, ENNReal.inv_pow, inv_inv, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]

end Summary

/-! ## Normalized codes -/

section Normalized

open Normalize

variable {m : ℕ}

/-- The rows of a normalized rectangle: the side bounds `zⱼ ≤ sideⱼ - 1` and the `m` rows
`-(D G) z ≤ g + G r` of the integrality and sign tests. Only the thresholds depend on the input. -/
def normRows (P : AffineBox m) : Fin (P.dim + m) → Fin P.dim → ℤ :=
  Fin.append (fun j => Pi.single j 1) fun i => row P i

/-- The thresholds of a normalized rectangle. -/
def normThr (P : AffineBox m) (r : Key P) : Fin (P.dim + m) → ℤ :=
  Fin.append (fun j => (side P r j : ℤ) - 1) fun i => P.numer r.val i

theorem rect_valid_iff (P : AffineBox m) (r : Key P) (W : Fin P.dim → ℕ) :
    (rect P r).IsValid W ↔ Passes (normRows P) (normThr P r) W := by
  refine (Normalize.rows P r W).trans ?_
  unfold Passes
  rw [Fin.forall_fin_add]
  simp only [normRows, normThr, Fin.append_left, Fin.append_right, dot]
  refine and_congr (forall_congr' fun j => ?_) (forall_congr' fun i => Iff.rfl)
  have : ∑ x, (Pi.single j (1 : ℤ) : Fin P.dim → ℤ) x * (W x : ℤ) = W j := by
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [this]

/-- A normalized rectangle with its rows. -/
def normBox (P : AffineBox m) (r : Key P) : RowBox (Fin m → ℕ) where
  box := rect P r
  n := P.dim + m
  rows := normRows P
  thr := normThr P r
  valid_iff W _ := rect_valid_iff P r W

/-- The row-tested boxes of the normalized code of a list of affine boxes. -/
noncomputable def normCode (ps : List (AffineBox m)) : List (RowBox (Fin m → ℕ)) :=
  ps.flatMap fun P => (keys P).attach.toList.map (normBox P)

theorem map_box_normCode (ps : List (AffineBox m)) :
    (normCode ps).map RowBox.box = boxes ps := by
  unfold normCode boxes
  rw [List.map_flatMap]
  congr 1
  funext P
  rw [List.map_map]
  rfl

theorem mem_normCode {ps : List (AffineBox m)} {R : RowBox (Fin m → ℕ)} (hR : R ∈ normCode ps) :
    ∃ P ∈ ps, ∃ r : Key P, R = normBox P r := by
  simp only [normCode, List.mem_flatMap, List.mem_map] at hR
  obtain ⟨P, hP, r, _, rfl⟩ := hR
  exact ⟨P, hP, r, rfl⟩

/-- A bound on the absolute values of the coefficients of the rows, fixed by `G` and `D`. -/
def coefBound (P : AffineBox m) : ℕ := 1 + ∑ i, ∑ j, (P.linear i j).natAbs * P.den

theorem maxAbs_normRows_le (P : AffineBox m) : maxAbs (entries (normRows P)) ≤ coefBound P := by
  unfold maxAbs
  refine Finset.sup_le fun ⟨a, j⟩ _ => ?_
  simp only [entries]
  refine Fin.addCases (fun j' => ?_) (fun i => ?_) a
  · simp only [normRows, Fin.append_left, Pi.single_apply]
    split_ifs <;> simp [coefBound]
  · simp only [normRows, Fin.append_right, row, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
    have h1 : (P.linear i j).natAbs * P.den ≤ ∑ j', (P.linear i j').natAbs * P.den :=
      Finset.single_le_sum (f := fun j' => (P.linear i j').natAbs * P.den)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ∑ j', (P.linear i j').natAbs * P.den ≤
        ∑ i', ∑ j', (P.linear i' j').natAbs * P.den :=
      Finset.single_le_sum (f := fun i' => ∑ j', (P.linear i' j').natAbs * P.den)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold coefBound
    omega

/-- The constant `C₂` of the rows of a normalized rectangle. -/
theorem roundConst_normRows_le (P : AffineBox m) :
    roundConst (normRows P) ≤ (P.dim + m) * (2 * P.dim + coefBound P) := by
  unfold roundConst ratio
  have h1 : (maxAbs (entries (normRows P)) : ℝ) / minAbs (entries (normRows P)) ≤
      maxAbs (entries (normRows P)) :=
    div_le_self (Nat.cast_nonneg _) (by exact_mod_cast minAbs_pos _)
  have h2 : (maxAbs (entries (normRows P)) : ℝ) ≤ coefBound P := by
    exact_mod_cast maxAbs_normRows_le P
  push_cast
  gcongr
  linarith

theorem fieldLen_le_self (n : ℕ) : fieldLen n ≤ n := by
  unfold fieldLen
  rcases n with _ | n
  · simp
  · exact (Nat.size_le.2 (Nat.lt_two_pow_self)).trans (by omega)

theorem maxDim_le {α : Type*} {bs : List (Box α)} {d₀ : ℕ} (h : ∀ B ∈ bs, B.dim ≤ d₀) :
    Box.maxDim bs ≤ d₀ := by
  induction bs with
  | nil => exact Nat.zero_le _
  | cons B bs ih =>
    simp only [Box.maxDim, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h B (by simp)) (ih fun B' hB' => h B' (by simp [hB']))

theorem len_normCode (ps : List (AffineBox m)) : len (normCode ps) = wordLen (boxes ps) := by
  unfold len; rw [map_box_normCode]

theorem hdrLen_normCode (ps : List (AffineBox m)) :
    hdrLen (normCode ps) = fieldLen (boxes ps).length := by
  unfold hdrLen headerLen; rw [map_box_normCode]

/-- **Fair-bit refinement for normalized codes, uniformly over a family.** Let `F i` be
represented by the affine boxes `ps i` with the size bound `C₀`, at most `s` boxes, `Dᵈ ≤ K`,
dimension at most `d₀` and coefficient bound at most `M` (all fixed by the structure). Then
restarting the refined trial on the normalized code returns exactly uniform points, stops almost
surely, uses at most `log₂ |F i| + O(1)` fair bits in expectation (`FairBitSpec`), makes `O(1)`
comparisons in expectation, and reads `O(1)` bits in expectation on a failed trial. The constants
depend only on `s, K, d₀, M, m, C₀`. -/
theorem fair_normalized_family {ι : Type*} (F : ι → Set (Fin m → ℕ)) (ps : ι → List (AffineBox m))
    {s K d₀ M : ℕ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hrep : ∀ i, Box.Represents ((ps i).map AffineBox.toBox) (F i))
    (hsize : ∀ i, Box.SizeBound ((ps i).map AffineBox.toBox) C₀ (F i))
    (hlen : ∀ i, (ps i).length ≤ s) (hden : ∀ i, ∀ P ∈ ps i, P.den ^ P.dim ≤ K)
    (hdim : ∀ i, ∀ P ∈ ps i, P.dim ≤ d₀) (hcoef : ∀ i, ∀ P ∈ ps i, coefBound P ≤ M)
    (dec : ι → FiberClass) (dc : ι → ℕ) :
    FairBitSpec F (fun i => Execution.ofTrial (dec i) (dc i) (fairTrial (normCode (ps i)))) ∧
      (∃ C : ℝ, ∀ i, (F i).Nonempty →
        ∫⁻ ω, (Execution.ofTrial (dec i) (dc i) (fairTrial (normCode (ps i)))).sampleCost ω
          ∂fairBits ≤ ENNReal.ofReal C) ∧
      (∃ C : ℝ, ∀ i, (F i).Nonempty →
        ∫⁻ ω, (if (fairTrial (normCode (ps i))).result ω = none then
          ((fairTrial (normCode (ps i))).used ω : ℝ≥0∞) else 0) ∂fairBits ≤ ENNReal.ofReal C) ∧
      (∀ i, (F i).Nonempty →
        UniformOutput fairBits (Execution.ofTrial (dec i) (dc i)
          (fairTrial (normCode (ps i)))).sample (F i) ∧
        fairBits {ω | (Execution.ofTrial (dec i) (dc i)
          (fairTrial (normCode (ps i)))).sample ω = none} = 0) := by
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ (d₀ + 1) * (s * K : ℕ) * C₀)
    (by norm_num : (1 : ℝ) < 2)
  set C : ℝ := (d₀ + m) * (2 * d₀ + M)
  have hC0 : 0 ≤ C := by positivity
  have key : ∀ i, (F i).Nonempty →
      UniformOutput fairBits (fairTrial (normCode (ps i))).output (F i) ∧
      fairBits {ω | (fairTrial (normCode (ps i))).output ω = none} = 0 ∧
      ∫⁻ ω, (if (fairTrial (normCode (ps i))).result ω = none then
          ((fairTrial (normCode (ps i))).used ω : ℝ≥0∞) else 0) ∂fairBits ≤
        ENNReal.ofReal ((s * K : ℕ) + 2 + 2 * d₀ * C) ∧
      ∫⁻ ω, (fairTrial (normCode (ps i))).totalUsed ω ∂fairBits ≤
        ENNReal.ofReal (Real.logb 2 (F i).ncard +
          (c + 1 + ((s * K : ℕ) + 2 + 2 * d₀ * C) * 2 ^ c)) ∧
      ∫⁻ ω, (fairTrial (normCode (ps i))).totalCost ω ∂fairBits ≤
        ENNReal.ofReal ((2 * C + 1) * 2 ^ c) := by
    intro i hne
    set rs := normCode (ps i)
    have hrep' : Box.Represents (rs.map RowBox.box) (F i) := by
      rw [map_box_normCode]; exact represents (hrep i)
    have hmd : Box.maxDim (boxes (ps i)) ≤ d₀ :=
      dimension.trans (maxDim_le fun B hB => by
        obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hB
        exact hdim i P hP)
    have hbl : (boxes (ps i)).length ≤ s * K :=
      (count (hden i)).trans (Nat.mul_le_mul_right _ (hlen i))
    have he : (2 : ℝ) ^ (Box.maxDim (boxes (ps i)) + 1) * (boxes (ps i)).length * C₀ ≤ 2 ^ c := by
      refine le_trans ?_ hc.le
      gcongr
      norm_num
    obtain ⟨hq, hpr⟩ := rate (hrep i) hne (hsize i) he
    have hq' : len rs ≤ c + Nat.clog 2 (F i).ncard := by rw [len_normCode]; exact hq
    have hp : (2⁻¹ : ℝ≥0∞) ^ c ≤ (fairTrial rs).succProb := by
      rw [fairTrial_succProb rs hrep', Boundary.natCast_mul_two_inv_pow, len_normCode,
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_pow (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hpr
    have hd : ∀ R ∈ rs, R.box.dim ≤ d₀ := by
      intro R hR
      obtain ⟨P, hP, r, rfl⟩ := mem_normCode hR
      exact hdim i P hP
    have hCr : ∀ R ∈ rs, roundConst R.rows ≤ C := by
      intro R hR
      obtain ⟨P, hP, r, rfl⟩ := mem_normCode hR
      refine (roundConst_normRows_le P).trans ?_
      have h1 : (P.dim : ℝ) ≤ d₀ := by exact_mod_cast hdim i P hP
      have h2 : (coefBound P : ℝ) ≤ M := by exact_mod_cast hcoef i P hP
      show _ ≤ ((d₀ : ℝ) + m) * (2 * d₀ + M)
      gcongr
    obtain ⟨h1, h2, h3, h4, h5⟩ := fair_refinement rs hrep' hne hC0 hq' hp hd hCr
    have hh : (hdrLen rs : ℝ) ≤ (s * K : ℕ) := by
      rw [hdrLen_normCode]
      exact_mod_cast (fieldLen_le_self _).trans hbl
    refine ⟨h1, h2, h3.trans (ENNReal.ofReal_le_ofReal (by linarith)), h4.trans
      (ENNReal.ofReal_le_ofReal ?_), h5⟩
    have : (0 : ℝ) ≤ 2 ^ c := by positivity
    nlinarith
  refine ⟨⟨c + 1 + ((s * K : ℕ) + 2 + 2 * d₀ * C) * 2 ^ c, fun i _ hne => (key i hne).2.2.2.1⟩,
    ⟨(2 * C + 1) * 2 ^ c, fun i hne => (key i hne).2.2.2.2⟩,
    ⟨(s * K : ℕ) + 2 + 2 * d₀ * C, fun i hne => (key i hne).2.2.1⟩,
    fun i hne => ⟨(key i hne).1, (key i hne).2.1⟩⟩

end Normalized

/-! ## Bounded standard form -/

section Bounded

open Partition Branches _root_.LinearFiber.Order

variable {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)

/-- A bound, fixed by `E`, on the coefficient bound of the normalized rows of every retained box. -/
noncomputable def partitionCoefBound : ℕ :=
  1 + m * uniformDen E ^ 2 * ⌈uniformCoefBound E⌉₊

theorem leafAffineBox_den_le (h : Fin k → ℤ) (n : Node m) :
    (leafAffineBox E h n).den ≤ uniformDen E :=
  recovery_den_le_uniformDen E n.fixed (perm_order _) (mem_order _)

theorem leafAffineBox_coefBound_le (h : Fin k → ℤ) (n : Node m) :
    coefBound (leafAffineBox E h n) ≤ partitionCoefBound E := by
  set P := leafRecovery E h n
  have hden : (leafAffineBox E h n).den = P.den := rfl
  have hlin : (leafAffineBox E h n).linear = P.coefNum := rfl
  have hD := leafAffineBox_den_le E h n
  rw [hden] at hD
  have hrow : ∀ i, (∑ t, ((P.coefNum i t).natAbs : ℚ)) ≤ P.den * uniformCoefBound E := by
    intro i
    have hc := sum_abs_coef_le_uniformCoefBound E n.fixed (perm_order _) P i
    have : ∀ t, ((P.coefNum i t).natAbs : ℚ) = P.den * |P.coef i t| := by
      intro t
      have h1 := congrFun (congrFun P.map_coefNum i) t
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h1
      rw [Nat.cast_natAbs, Int.cast_abs, h1, abs_mul, Nat.abs_cast]
    simp_rw [this, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  unfold coefBound partitionCoefBound
  rw [hden, hlin]
  have hq : ((∑ i, ∑ t, (P.coefNum i t).natAbs * P.den : ℕ) : ℚ) ≤
      (m * uniformDen E ^ 2 * ⌈uniformCoefBound E⌉₊ : ℕ) := by
    push_cast
    calc ∑ i, ∑ t, ((P.coefNum i t).natAbs : ℚ) * P.den
        = ∑ i, (∑ t, ((P.coefNum i t).natAbs : ℚ)) * P.den := by
          simp_rw [Finset.sum_mul]
      _ ≤ ∑ _i : Fin m, (P.den * uniformCoefBound E) * P.den :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (Nat.cast_nonneg _)
      _ = m * (P.den : ℚ) ^ 2 * uniformCoefBound E := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ m * (uniformDen E : ℚ) ^ 2 * ⌈uniformCoefBound E⌉₊ := by
          have hD' : (P.den : ℚ) ≤ uniformDen E := by exact_mod_cast hD
          gcongr
          all_goals first
            | exact Nat.le_ceil (uniformCoefBound E)
            | exact (uniformCoefBound_pos E).le
  have : (∑ i, ∑ t, (P.coefNum i t).natAbs * P.den) ≤ m * uniformDen E ^ 2 *
      ⌈uniformCoefBound E⌉₊ := by exact_mod_cast hq
  exact Nat.add_le_add_left this 1

theorem mem_partitionAffineBoxes {h : Fin k → ℤ} {P : AffineBox m}
    (hP : P ∈ partitionAffineBoxes E h) : ∃ n, P = leafAffineBox E h n := by
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hP
  exact ⟨n, rfl⟩

/-- **Fair-bit refinement for the bounded standard form.** For a fixed matrix `E`, on every
right-hand side with a bounded relaxation, restarting the refined trial on the normalized code
of the retained boxes returns exactly uniform points of a nonempty fiber, stops almost surely,
and uses at most `log₂ |F| + O_E(1)` fair bits and `O_E(1)` comparisons in expectation; a failed
trial reads `O_E(1)` bits in expectation. The deterministic phase (`dec`, `dc`) is a parameter. -/
theorem fair_bounded (dec : {h : Fin k → ℤ // Bornology.IsBounded (relax E h)} → FiberClass)
    (dc : {h : Fin k → ℤ // Bornology.IsBounded (relax E h)} → ℕ) :
    FairBitSpec (fun h => fiber E h.1)
        (fun h => Execution.ofTrial (dec h) (dc h) (fairTrial (normCode (partitionAffineBoxes E h.1)))) ∧
      (∃ C : ℝ, ∀ h : {h : Fin k → ℤ // Bornology.IsBounded (relax E h)}, (fiber E h.1).Nonempty →
        ∫⁻ ω, (Execution.ofTrial (dec h) (dc h)
          (fairTrial (normCode (partitionAffineBoxes E h.1)))).sampleCost ω ∂fairBits ≤
          ENNReal.ofReal C) ∧
      (∃ C : ℝ, ∀ h : {h : Fin k → ℤ // Bornology.IsBounded (relax E h)}, (fiber E h.1).Nonempty →
        ∫⁻ ω, (if (fairTrial (normCode (partitionAffineBoxes E h.1))).result ω = none then
          ((fairTrial (normCode (partitionAffineBoxes E h.1))).used ω : ℝ≥0∞) else 0) ∂fairBits ≤
          ENNReal.ofReal C) ∧
      (∀ h : {h : Fin k → ℤ // Bornology.IsBounded (relax E h)}, (fiber E h.1).Nonempty →
        UniformOutput fairBits (Execution.ofTrial (dec h) (dc h)
          (fairTrial (normCode (partitionAffineBoxes E h.1)))).sample (fiber E h.1) ∧
        fairBits {ω | (Execution.ofTrial (dec h) (dc h)
          (fairTrial (normCode (partitionAffineBoxes E h.1)))).sample ω = none} = 0) := by
  refine fair_normalized_family (fun h => fiber E h.1) (fun h => partitionAffineBoxes E h.1)
    (s := maxBoxCount E) (K := uniformDen E ^ kernelDim E) (d₀ := kernelDim E)
    (M := partitionCoefBound E) (C₀ := (minDensity E)⁻¹) (inv_nonneg.2 (minDensity_pos E).le)
    (fun h => by have := partitionBoxes_represents (E := E) h.2; unfold partitionBoxes at this; exact this)
    (fun h => by have := partitionBoxes_sizeBound (E := E) h.2; unfold partitionBoxes at this; exact this)
    (fun h => ?_) ?_ ?_ ?_ dec dc
  · exact partitionAffineBoxes_length_le E h.1
  · intro h P hP
    obtain ⟨n, rfl⟩ := mem_partitionAffineBoxes E hP
    exact (Nat.pow_le_pow_left (leafAffineBox_den_le E h.1 n) _).trans
      (Nat.pow_le_pow_right (uniformDen_pos E) (leafBox_dim_le E h.1 n))
  · intro h P hP
    obtain ⟨n, rfl⟩ := mem_partitionAffineBoxes E hP
    exact leafBox_dim_le E h.1 n
  · intro h P hP
    obtain ⟨n, rfl⟩ := mem_partitionAffineBoxes E hP
    exact leafAffineBox_coefBound_le E h.1 n

end Bounded

/-! ## Boundary examples -/

section Examples

-- Round order: fields of lengths 2 and 1 contribute 2 bits in round 0, 1 bit in round 1.
example : readLen ![2, 1] 0 = 0 := by rw [readLen_eq]; decide
example : readLen ![2, 1] 1 = 2 := by rw [readLen_eq]; decide
example : readLen ![2, 1] 2 = 3 := by rw [readLen_eq]; decide
-- A field of length zero is never read; after the longest field all bits are read.
example : readLen ![0, 3] 2 = 2 := by rw [readLen_eq]; decide
example : readLen ![0, 3] 5 = ∑ j, (![0, 3] : Fin 2 → ℕ) j := by rw [readLen_eq]; decide

/-- The empty family: no header, no bits read, and no success. -/
example (ω : ℕ → Bool) : (fairTrial ([] : List (RowBox ℕ))).used ω = 0 := rfl
example (ω : ℕ → Bool) : (fairTrial ([] : List (RowBox ℕ))).result ω = none := rfl
example : (fairTrial ([] : List (RowBox ℕ))).succProb = 0 := by
  rw [fairTrial_succProb [] (S := ∅) (Box.represents_nil.2 rfl)]; simp

/-- A box without coordinates and without rows. -/
def pointRow (x : ℕ) : RowBox ℕ where
  box := Box.point x
  n := 0
  rows := Fin.elim0
  thr := Fin.elim0
  valid_iff W _ := by
    simp only [Passes, IsEmpty.forall_iff, iff_true]
    exact ⟨Box.mem_tuples.2 fun j => j.elim0, rfl⟩

/-- A point: `q = 0`, the trial reads no bit and succeeds. -/
example : len [pointRow 7] = 0 := rfl
example (ω : ℕ → Bool) : (fairTrial [pointRow 7]).result ω = some 7 := by
  rw [fairTrial_result]; rfl
theorem pointRow_result (ω : ℕ → Bool) : (fairTrial [pointRow 7]).result ω = some 7 := by
  rw [fairTrial_result]; rfl

example (ω : ℕ → Bool) : (fairTrial [pointRow 7]).used ω = 0 :=
  used_of_success _ (by rw [pointRow_result]; simp)

/-- For a point the expected number of fair bits after restarts is `0`. -/
example : ∫⁻ ω, (fairTrial [pointRow 7]).totalUsed ω ∂fairBits = 0 := by
  have hrep : Box.Represents ([pointRow 7].map RowBox.box) {7} := Box.represents_point 7
  have hp : (fairTrial [pointRow 7]).succProb ≠ 0 := by
    rw [fairTrial_succProb _ hrep]; simp
  rw [lintegral_totalUsed_eq _ hp]
  simp [pointRow_result]
  rfl

/-- One field of width `4` (two bits) with the test `x ≤ 1`. -/
abbrev smallBox : Box ℕ where
  dim := 1
  width := ![4]
  width_pos j := by fin_cases j; decide
  test y := decide (y 0 ≤ 1)
  out y := y 0

def smallRow : RowBox ℕ where
  box := smallBox
  n := 1
  rows := ![![1]]
  thr := ![1]
  valid_iff W hW := by
    have h4 : W 0 < 4 := hW 0
    have hP : Passes ![![1]] ![1] W ↔ W 0 ≤ 1 := by
      simp only [Passes, dot, Fin.forall_fin_one, Fin.sum_univ_one, Matrix.cons_val_zero,
        one_mul]
      exact_mod_cast Iff.rfl
    rw [hP]
    constructor
    · rintro ⟨-, h⟩; simpa [smallBox] using h
    · intro h
      exact ⟨Box.mem_tuples.2 fun j => by fin_cases j; simpa [smallBox] using h4,
        by simpa [smallBox] using h⟩

theorem smallRow_lens : lens smallRow.box = ![2] := by
  funext j; fin_cases j; rfl

/-- Early rejection: if the first bit is `1`, the prefix interval `[2, 3]` exceeds `1` after one
round, and the trial fails after reading a single bit (of the two of a full word). -/
example (ω : ℕ → Bool) (h0 : ω 0 = true) :
    (fairTrial [smallRow]).result ω = none ∧ (fairTrial [smallRow]).used ω = 1 := by
  have hh : hdr [smallRow] ω = 0 := rfl
  have hpad : padOne [smallRow] smallRow ω = none := rfl
  -- the round-1 prefix of the field is the first stream bit
  have hpre : pre (lens smallRow.box) (fields [smallRow] smallRow ω) 1 = ![1] := by
    have hc : ∀ c : Fin (∑ j, lens smallRow.box j), (c : ℕ) < readLen (lens smallRow.box) 1 →
        fieldWord [smallRow] smallRow ω c = (fun _ => true) c := by
      intro c hc
      have h1 : ∑ j, min 1 (lens smallRow.box j) = 1 := by rw [smallRow_lens]; decide
      rw [readLen_eq, h1] at hc
      have : (c : ℕ) = 0 := by omega
      simp only [fieldWord]
      rw [this]
      exact h0
    unfold fields
    rw [pre_fieldsOf_congr _ hc]
    rw [smallRow_lens]
    funext j; fin_cases j
    simp only [pre, fieldsOf, fieldBits, List.ofFn_const]
    rfl
  set W := fields [smallRow] smallRow ω
  have hpre0 : pre (lens smallRow.box) W 0 = ![0] := by
    show pre (lens smallRow.box) (fieldsOf (lens smallRow.box) (fieldWord [smallRow] smallRow ω)) 0
      = ![0]
    rw [pre_zero (mem_words.1 (fieldsOf_mem_words _ _))]
    funext j; fin_cases j; rfl
  have hr0 : Prefix.round smallRow.rows smallRow.thr (lens smallRow.box) W 0 = .more := by
    unfold Prefix.round; rw [hpre0, smallRow_lens]; decide
  have hr1 : Prefix.round smallRow.rows smallRow.thr (lens smallRow.box) W 1 = .reject := by
    unfold Prefix.round; rw [hpre, smallRow_lens]; decide
  have hd : dRound [smallRow] smallRow ω = 1 := by
    unfold dRound decisionRound
    rw [Nat.find_eq_iff]
    refine ⟨by rw [hr1]; decide, fun n hn => ?_⟩
    have : n = 0 := by omega
    subst this
    rw [hr0]; simp
  have hv : verdict [smallRow] smallRow ω = .reject := by
    unfold verdict outcome
    rw [show decisionRound smallRow.rows smallRow.thr (lens smallRow.box) W = 1 from hd, hr1]
  constructor
  · show decode ([smallRow].map RowBox.split) (takeBits ω (len [smallRow])) = none
    rw [result_eq, hh]
    simp only [List.getElem?_cons_zero]
    rw [hpad, hv]
    rfl
  · show usedOf [smallRow] ω = 1
    unfold usedOf
    rw [hh]
    simp only [List.getElem?_cons_zero]
    rw [hpad, hv, hd, readLen_eq, smallRow_lens]
    rfl


/-- Early acceptance: if the first bit is `0`, every completion in `[0, 1]` passes after one
round; the remaining bit is then read and the trial succeeds with all `q = 2` bits. -/
example (ω : ℕ → Bool) (h0 : ω 0 = false) :
    (fairTrial [smallRow]).result ω ≠ none ∧ (fairTrial [smallRow]).used ω = 2 := by
  have hh : hdr [smallRow] ω = 0 := rfl
  have hpad : padOne [smallRow] smallRow ω = none := rfl
  have hpre : pre (lens smallRow.box) (fields [smallRow] smallRow ω) 1 = ![0] := by
    have hc : ∀ c : Fin (∑ j, lens smallRow.box j), (c : ℕ) < readLen (lens smallRow.box) 1 →
        fieldWord [smallRow] smallRow ω c = (fun _ => false) c := by
      intro c hc
      have h1 : ∑ j, min 1 (lens smallRow.box j) = 1 := by rw [smallRow_lens]; decide
      rw [readLen_eq, h1] at hc
      have : (c : ℕ) = 0 := by omega
      simp only [fieldWord]
      rw [this]
      exact h0
    unfold fields
    rw [pre_fieldsOf_congr _ hc]
    rw [smallRow_lens]
    funext j; fin_cases j
    simp only [pre, fieldsOf, fieldBits, List.ofFn_const]
    rfl
  set W := fields [smallRow] smallRow ω
  have hpre0 : pre (lens smallRow.box) W 0 = ![0] := by
    show pre (lens smallRow.box) (fieldsOf (lens smallRow.box) (fieldWord [smallRow] smallRow ω)) 0
      = ![0]
    rw [pre_zero (mem_words.1 (fieldsOf_mem_words _ _))]
    funext j; fin_cases j; rfl
  have hr0 : Prefix.round smallRow.rows smallRow.thr (lens smallRow.box) W 0 = .more := by
    unfold Prefix.round; rw [hpre0, smallRow_lens]; decide
  have hr1 : Prefix.round smallRow.rows smallRow.thr (lens smallRow.box) W 1 = .accept := by
    unfold Prefix.round; rw [hpre, smallRow_lens]; decide
  have hd : dRound [smallRow] smallRow ω = 1 := by
    unfold dRound decisionRound
    rw [Nat.find_eq_iff]
    refine ⟨by rw [hr1]; decide, fun n hn => ?_⟩
    have : n = 0 := by omega
    subst this
    rw [hr0]; simp
  have hv : verdict [smallRow] smallRow ω = .accept := by
    unfold verdict outcome
    rw [show decisionRound smallRow.rows smallRow.thr (lens smallRow.box) W = 1 from hd, hr1]
  have hres : (fairTrial [smallRow]).result ω ≠ none := by
    show decode ([smallRow].map RowBox.split) (takeBits ω (len [smallRow])) ≠ none
    rw [result_eq, hh]
    simp only [List.getElem?_cons_zero]
    rw [hpad, hv]
    simp
  exact ⟨hres, used_of_success _ hres⟩

end Examples

/-! ## Reading the remaining bits field by field -/

section MachineOrder

variable {d : ℕ} (k : Fin d → ℕ)

theorem slotIso_val (c : Fin (∑ j, k j)) :
    ((slotIso k c) : Lex (ℕ × Fin d)) = toLex (bit k c, field k c) := rfl

theorem lt_iff_bit_field {c c' : Fin (∑ j, k j)} :
    c < c' ↔ bit k c < bit k c' ∨ (bit k c = bit k c' ∧ field k c < field k c') := by
  rw [← (slotIso k).lt_iff_lt, ← Subtype.coe_lt_coe, slotIso_val, slotIso_val,
    Prod.Lex.toLex_lt_toLex]

theorem eq_of_field_bit {c c' : Fin (∑ j, k j)} (h1 : field k c = field k c')
    (h2 : bit k c = bit k c') : c = c' :=
  (slotIso k).injective (Subtype.ext (by rw [slotIso_val, slotIso_val, h1, h2]))

/-- Positions read in the first `r` rounds form an initial segment. -/
theorem lt_readLen_iff {c : Fin (∑ j, k j)} {r : ℕ} : (c : ℕ) < readLen k r ↔ bit k c < r := by
  constructor
  · intro hc
    by_contra hb
    push Not at hb
    have hsub : (Finset.univ.filter fun c' : Fin (∑ j, k j) => bit k c' < r) ⊆ Finset.Iio c := by
      intro c' hc'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      simp only [Finset.mem_Iio]
      by_contra hlt
      push Not at hlt
      have := bit_le_of_le k hlt
      omega
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    exact absurd (lt_of_lt_of_le hc this) (lt_irrefl _)
  · intro hb
    have := slot_lt_readLen k (j := field k c) (t := ⟨bit k c, bit_lt k c⟩) (r := r) hb
    rwa [slot_field_bit] at this

/-- **Index of a slot in round order**: the bits of the earlier rounds, then the bits of round
`t` of the earlier fields that are long enough. -/
theorem slot_val (j : Fin d) (t : Fin (k j)) :
    (slot k j t : ℕ) = readLen k t +
      (Finset.univ.filter fun j' : Fin d => j' < j ∧ (t : ℕ) < k j').card := by
  classical
  have h1 : (slot k j t : ℕ) =
      (Finset.univ.filter fun c : Fin (∑ j, k j) => c < slot k j t).card := by
    rw [← Fin.card_Iio (slot k j t)]
    congr 1
    ext c; simp
  have h2 : (Finset.univ.filter fun c : Fin (∑ j, k j) => c < slot k j t) =
      (Finset.univ.filter fun c : Fin (∑ j, k j) => bit k c < t) ∪
        (Finset.univ.filter fun c : Fin (∑ j, k j) => bit k c = t ∧ field k c < j) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      lt_iff_bit_field k, bit_slot, field_slot]
  have hdisj : Disjoint (Finset.univ.filter fun c : Fin (∑ j, k j) => bit k c < t)
      (Finset.univ.filter fun c : Fin (∑ j, k j) => bit k c = t ∧ field k c < j) := by
    rw [Finset.disjoint_filter]
    intro c _ h h'
    omega
  rw [h1, h2, Finset.card_union_of_disjoint hdisj]
  congr 1
  refine Finset.card_bij (fun c _ => field k c) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨hc.2, hc.1 ▸ bit_lt k c⟩
  · intro c hc c' hc' h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
    exact eq_of_field_bit k h (hc.1.trans hc'.1.symm)
  · intro j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    exact ⟨slot k j' ⟨t, hj'.2⟩, by simp [hj'.1], by simp⟩

/-- Position of bit `t` of field `j` when the rounds stop after round `r` and the remaining bits
are read field by field, most significant first. -/
def mIdx (r : ℕ) (j : Fin d) (t : Fin (k j)) : ℕ :=
  if (t : ℕ) < r then slot k j t
  else readLen k r + (∑ j' ∈ Finset.univ.filter (· < j), (k j' - r)) + ((t : ℕ) - r)

/-- The bits of field `j` in the machine order. -/
def fieldBitsM (r : ℕ) (v : ℕ → Bool) (j : Fin d) : List Bool :=
  List.ofFn fun t : Fin (k j) => v (mIdx k r j t)

/-- The fields read in the machine order. -/
def fieldsM (r : ℕ) (v : ℕ → Bool) : Fin d → ℕ := fun j => ofBits (fieldBitsM k r v j)

theorem readLen_add_sum (r : ℕ) : readLen k r + ∑ j, (k j - r) = ∑ j, k j := by
  rw [readLen_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  omega

theorem sum_lt_add_le (r : ℕ) {j j' : Fin d} (h : j < j') :
    (∑ i ∈ Finset.univ.filter (· < j), (k i - r)) + (k j - r) ≤
      ∑ i ∈ Finset.univ.filter (· < j'), (k i - r) := by
  classical
  have hj : j ∉ Finset.univ.filter (· < j) := by simp
  rw [add_comm, ← Finset.sum_insert (f := fun i => k i - r) hj]
  refine Finset.sum_le_sum_of_subset fun i hi => ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rcases hi with rfl | hi
  · exact h
  · exact hi.trans h

theorem sum_filter_add_le (r : ℕ) (j : Fin d) :
    (∑ i ∈ Finset.univ.filter (· < j), (k i - r)) + (k j - r) ≤ ∑ i, (k i - r) := by
  classical
  have hj : j ∉ Finset.univ.filter (· < j) := by simp
  rw [add_comm, ← Finset.sum_insert (f := fun i => k i - r) hj]
  exact Finset.sum_le_sum_of_subset fun i _ => Finset.mem_univ i

theorem mIdx_lt (r : ℕ) (j : Fin d) (t : Fin (k j)) : mIdx k r j t < ∑ j, k j := by
  unfold mIdx
  split_ifs with ht
  · exact (slot k j t).2
  · have := sum_filter_add_le k r j
    have := readLen_add_sum k r
    have := t.2
    omega

theorem mIdx_of_lt {r : ℕ} {j : Fin d} {t : Fin (k j)} (ht : (t : ℕ) < r) :
    mIdx k r j t = slot k j t := by simp [mIdx, ht]

/-- The machine position of the slot at round-order position `c`. -/
def gIdx (r : ℕ) (c : Fin (∑ j, k j)) : ℕ := mIdx k r (field k c) ⟨bit k c, bit_lt k c⟩

theorem mIdx_congr (r : ℕ) {j j' : Fin d} (t : Fin (k j)) (t' : Fin (k j')) (hj : j = j')
    (ht : (t : ℕ) = t') : mIdx k r j t = mIdx k r j' t' := by
  subst hj
  rw [Fin.ext ht]

theorem gIdx_slot (r : ℕ) (j : Fin d) (t : Fin (k j)) : gIdx k r (slot k j t) = mIdx k r j t :=
  mIdx_congr k r _ _ (field_slot k j t) (bit_slot k j t)

theorem gIdx_lt (r : ℕ) (c : Fin (∑ j, k j)) : gIdx k r c < ∑ j, k j := mIdx_lt k r _ _

theorem gIdx_of_lt {r : ℕ} {c : Fin (∑ j, k j)} (hc : (c : ℕ) < readLen k r) :
    gIdx k r c = c := by
  unfold gIdx
  rw [mIdx_of_lt k ((lt_readLen_iff k).1 hc), slot_field_bit]

theorem gIdx_injective (r : ℕ) : Function.Injective (gIdx k r) := by
  intro c c' h
  unfold gIdx mIdx at h
  simp only at h
  have hl : ∀ {c : Fin (∑ j, k j)}, bit k c < r → (slot k (field k c) ⟨bit k c, bit_lt k c⟩ : ℕ)
      < readLen k r := fun hb => slot_lt_readLen k hb
  have hc1 := bit_lt k c
  have hc2 := bit_lt k c'
  split_ifs at h with h1 h2 h2
  · rw [slot_field_bit, slot_field_bit] at h
    exact Fin.ext h
  · have := hl h1; omega
  · have := hl h2; omega
  · push Not at h1 h2
    rcases lt_trichotomy (field k c) (field k c') with hj | hj | hj
    · have := sum_lt_add_le k r hj; omega
    · rw [hj] at h
      exact eq_of_field_bit k hj (by omega)
    · have := sum_lt_add_le k r hj; omega

/-- The machine positions as a permutation of the field region. -/
def gFin (r : ℕ) (c : Fin (∑ j, k j)) : Fin (∑ j, k j) := ⟨gIdx k r c, gIdx_lt k r c⟩

theorem gFin_bijective (r : ℕ) : Function.Bijective (gFin k r) :=
  Finite.injective_iff_bijective.1 fun _ _ h =>
    gIdx_injective k r (congrArg Fin.val h :)

theorem fieldsOf_gIdx (r : ℕ) (v : ℕ → Bool) :
    fieldsOf k (fun c => v (gIdx k r c)) = fieldsM k r v := by
  funext j
  simp only [fieldsOf, fieldsM, fieldBits, fieldBitsM, gIdx_slot]

end MachineOrder

section MachTrial

variable {α : Type*} (rs : List (RowBox α))

/-- The result when, after the decision round, the remaining bits are read field by field. -/
def machResult (ω : ℕ → Bool) : Option α :=
  match rs[hdr rs ω]? with
  | none => none
  | some R =>
    match padOne rs R ω with
    | some _ => none
    | none =>
      if verdict rs R ω = .accept then
        some (R.box.out (fieldsM (lens R.box) (dRound rs R ω)
          (fun c => ω (hdrLen rs + padLen rs R + c))))
      else none

theorem machResult_eq_none_iff (ω : ℕ → Bool) :
    machResult rs ω = none ↔ (fairTrial rs).result ω = none := by
  change _ ↔ decode _ _ = none
  rw [result_eq]
  unfold machResult
  cases rs[hdr rs ω]? with
  | none => simp
  | some R =>
    simp only
    cases padOne rs R ω with
    | some _ => simp
    | none =>
      simp only
      split_ifs <;> simp

theorem hdrLen_le_len : hdrLen rs ≤ len rs := by rw [len_eq]; omega

/-- The result only depends on the first `len rs` bits. -/
theorem machResult_congr {ω ω' : ℕ → Bool} (h : ∀ i < len rs, ω i = ω' i) :
    machResult rs ω' = machResult rs ω := by
  unfold machResult
  rw [hdr_congr rs fun i hi => h i (by have := hdrLen_le_len rs; omega)]
  cases hR : rs[hdr rs ω]? with
  | none => rfl
  | some R =>
    have hadd := padLen_add rs (List.mem_of_getElem? hR)
    have hb : ∀ i < hdrLen rs + padLen rs R + boxLen R.box, ω i = ω' i := fun i hi =>
      h i (by rw [len_eq]; omega)
    simp only
    rw [padOne_congr rs fun i hi => hb i (by omega)]
    cases padOne rs R ω with
    | some _ => rfl
    | none =>
      simp only
      obtain ⟨hd, hv⟩ := dRound_congr rs (R := R) fun i hi =>
        hb i (by have := readLen_le_boxLen R (dRound rs R ω); omega)
      rw [hd, hv]
      have hf : fieldsM (lens R.box) (dRound rs R ω) (fun c => ω' (hdrLen rs + padLen rs R + c)) =
          fieldsM (lens R.box) (dRound rs R ω) (fun c => ω (hdrLen rs + padLen rs R + c)) := by
        funext j
        simp only [fieldsM, fieldBitsM]
        congr 1
        apply List.ofFn_inj.2
        funext t
        have := mIdx_lt (lens R.box) (dRound rs R ω) j t
        exact (hb _ (by rw [boxLen_eq_sum]; omega)).symm
      rw [hf]

theorem machResult_determined (ω ω' : ℕ → Bool) (h : ∀ i < usedOf rs ω, ω i = ω' i) :
    machResult rs ω' = machResult rs ω := by
  by_cases hM : machResult rs ω = none
  · have hF : (fairTrial rs).result ω = none := (machResult_eq_none_iff rs ω).1 hM
    have hF' : (fairTrial rs).result ω' = none := by
      rw [((fairTrial rs).determined ω ω' h).1, hF]
    rw [hM, (machResult_eq_none_iff rs ω').2 hF']
  · have hF : (fairTrial rs).result ω ≠ none := fun h' => hM ((machResult_eq_none_iff rs ω).2 h')
    have hu : usedOf rs ω = len rs := used_of_success rs hF
    exact machResult_congr rs fun i hi => h i (hu ▸ hi)

/-- The trial reading the remaining bits field by field, with the comparison count as cost. -/
def machTrial : Trial α where
  result := machResult rs
  used := usedOf rs
  cost := cmpOf rs
  determined ω ω' h :=
    ⟨machResult_determined rs ω ω' h, (determined_all rs ω ω' h).2.1,
      (determined_all rs ω ω' h).2.2⟩

/-! ### Rearranging the field region from field order to round order -/

/-- Move the bits read field by field to their round-order positions. -/
def rearr (ω : ℕ → Bool) : ℕ → Bool := fun i =>
  match rs[hdr rs ω]? with
  | none => ω i
  | some R =>
    match padOne rs R ω with
    | some _ => ω i
    | none =>
      if h : hdrLen rs + padLen rs R ≤ i ∧ i - (hdrLen rs + padLen rs R) < ∑ j, lens R.box j then
        ω (hdrLen rs + padLen rs R +
          gIdx (lens R.box) (dRound rs R ω) ⟨i - (hdrLen rs + padLen rs R), h.2⟩)
      else ω i

theorem rearr_of_none {ω : ℕ → Bool} (hR : rs[hdr rs ω]? = none) : rearr rs ω = ω := by
  funext i; unfold rearr; rw [hR]

theorem rearr_of_some {ω : ℕ → Bool} {R : RowBox α} (hR : rs[hdr rs ω]? = some R) {t : ℕ}
    (hp : padOne rs R ω = some t) : rearr rs ω = ω := by
  funext i; unfold rearr; rw [hR]; simp only; rw [hp]

theorem rearr_low {ω : ℕ → Bool} {R : RowBox α} (hR : rs[hdr rs ω]? = some R)
    (hp : padOne rs R ω = none) {i : ℕ}
    (hi : i < hdrLen rs + padLen rs R + readLen (lens R.box) (dRound rs R ω)) :
    rearr rs ω i = ω i := by
  unfold rearr; rw [hR]; simp only; rw [hp]; simp only
  split_ifs with h
  · congr 1
    rw [gIdx_of_lt (lens R.box) (c := ⟨_, h.2⟩) (by simp only; omega)]
    simp only; omega
  · rfl

theorem rearr_field {ω : ℕ → Bool} {R : RowBox α} (hR : rs[hdr rs ω]? = some R)
    (hp : padOne rs R ω = none) (c : Fin (∑ j, lens R.box j)) :
    rearr rs ω (hdrLen rs + padLen rs R + c) =
      ω (hdrLen rs + padLen rs R + gIdx (lens R.box) (dRound rs R ω) c) := by
  unfold rearr; rw [hR]; simp only; rw [hp]; simp only
  split_ifs with h
  · congr 3
    exact Fin.ext (by simp)
  · exact absurd ⟨by omega, by simp⟩ h

/-- The header, padding and round of the rearranged stream are those of the stream. -/
theorem rearr_hdr (ω : ℕ → Bool) : ∀ i < hdrLen rs, rearr rs ω i = ω i := by
  intro i hi
  cases hR : rs[hdr rs ω]? with
  | none => rw [rearr_of_none rs hR]
  | some R =>
    cases hp : padOne rs R ω with
    | some t => rw [rearr_of_some rs hR hp]
    | none => exact rearr_low rs hR hp (by omega)

theorem rearr_pad {ω : ℕ → Bool} {R : RowBox α} (hR : rs[hdr rs ω]? = some R) :
    ∀ i < hdrLen rs + padLen rs R, rearr rs ω i = ω i := by
  intro i hi
  cases hp : padOne rs R ω with
  | some t => rw [rearr_of_some rs hR hp]
  | none => exact rearr_low rs hR hp (by omega)

/-- **The rearranged stream decodes in round order to the result read field by field.** -/
theorem decode_rearr (ω : ℕ → Bool) :
    decode (rs.map RowBox.split) (takeBits (rearr rs ω) (len rs)) = machResult rs ω := by
  rw [result_eq]
  have hh : hdr rs (rearr rs ω) = hdr rs ω := hdr_congr rs fun i hi => (rearr_hdr rs ω i hi).symm
  unfold machResult
  rw [hh]
  cases hR : rs[hdr rs ω]? with
  | none => rfl
  | some R =>
    simp only
    rw [padOne_congr rs fun i hi => (rearr_pad rs hR i hi).symm]
    cases hp : padOne rs R ω with
    | some t => rfl
    | none =>
      simp only
      obtain ⟨hd, hv⟩ := dRound_congr rs (R := R) (ω := ω) (ω' := rearr rs ω)
        fun i hi => (rearr_low rs hR hp hi).symm
      rw [hv, ← hd]
      have hf : fields rs R (rearr rs ω) =
          fieldsM (lens R.box) (dRound rs R (rearr rs ω))
            (fun c => ω (hdrLen rs + padLen rs R + c)) := by
        unfold fields
        rw [hd, ← fieldsOf_gIdx]
        congr 1
        funext c
        exact rearr_field rs hR hp c
      rw [hf]

/-! ### Counting words -/

/-- A word of length `N` as a stream, padded with zeros. -/
def extW {N : ℕ} (w : Fin N → Bool) : ℕ → Bool := fun i => if h : i < N then w ⟨i, h⟩ else false

theorem takeBits_extW {N : ℕ} (w : Fin N → Bool) : takeBits (extW w) N = List.ofFn w := by
  apply List.ext_getElem (by simp [takeBits])
  intro i hi _
  simp [takeBits, extW]

theorem getD_ofFn {N : ℕ} (w : Fin N → Bool) :
    (fun i => (List.ofFn w).getD i false) = extW w := by
  funext i
  simp only [extW, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs with h <;> simp

theorem getD_takeBits (ω : ℕ → Bool) {N i : ℕ} (hi : i < N) : (takeBits ω N).getD i false = ω i := by
  simp [takeBits, List.getD_eq_getElem?_getD, hi]

/-- The rearrangement on words of length `len rs`. -/
def tau (w : Fin (len rs) → Bool) : Fin (len rs) → Bool := fun i => rearr rs (extW w) i

theorem mach_eq_tau (w : Fin (len rs) → Bool) :
    machResult rs (extW w) = decode (rs.map RowBox.split) (List.ofFn (tau rs w)) := by
  rw [← decode_rearr, ← takeBits_extW]
  congr 1
  apply Trial.takeBits_congr
  intro i hi
  simp [extW, tau, hi]

theorem tau_injective : Function.Injective (tau rs) := by
  intro w w' e
  set ω := extW w
  set ω' := extW w'
  have hag : ∀ i < len rs, rearr rs ω i = rearr rs ω' i := fun i hi => by
    have := congrFun e ⟨i, hi⟩
    simpa [tau] using this
  have hhl := hdrLen_le_len rs
  have hh : hdr rs ω' = hdr rs ω := by
    have h1 := hdr_congr rs fun i hi => (rearr_hdr rs ω i hi).symm
    have h2 := hdr_congr rs fun i hi => (rearr_hdr rs ω' i hi).symm
    have h3 : hdr rs (rearr rs ω') = hdr rs (rearr rs ω) :=
      hdr_congr rs fun i hi => hag i (by omega)
    rw [← h2, h3, h1]
  have hall : ∀ i < len rs, ω i = ω' i := by
    cases hR : rs[hdr rs ω]? with
    | none =>
      have hR' : rs[hdr rs ω']? = none := by rw [hh, hR]
      intro i hi
      have := hag i hi
      rwa [rearr_of_none rs hR, rearr_of_none rs hR'] at this
    | some R =>
      have hR' : rs[hdr rs ω']? = some R := by rw [hh, hR]
      have hadd := padLen_add rs (List.mem_of_getElem? hR)
      have hlen : len rs = hdrLen rs + padLen rs R + ∑ j, lens R.box j := by
        rw [len_eq, ← hadd, boxLen_eq_sum]; omega
      have hp : padOne rs R ω' = padOne rs R ω := by
        have h1 := padOne_congr rs fun i hi => (rearr_pad rs hR i hi).symm
        have h2 := padOne_congr rs fun i hi => (rearr_pad rs hR' i hi).symm
        have h3 : padOne rs R (rearr rs ω') = padOne rs R (rearr rs ω) :=
          padOne_congr rs fun i hi => hag i (by omega)
        rw [← h2, h3, h1]
      cases hpo : padOne rs R ω with
      | some t =>
        have hpo' : padOne rs R ω' = some t := by rw [hp, hpo]
        intro i hi
        have := hag i hi
        rwa [rearr_of_some rs hR hpo, rearr_of_some rs hR' hpo'] at this
      | none =>
        have hpo' : padOne rs R ω' = none := by rw [hp, hpo]
        have hrl := fun ω => readLen_le_boxLen R (dRound rs R ω)
        have hdr1 := (dRound_congr rs (R := R) (ω := ω) (ω' := rearr rs ω)
          fun i hi => (rearr_low rs hR hpo hi).symm).1
        have hdr2 := (dRound_congr rs (R := R) (ω := ω') (ω' := rearr rs ω')
          fun i hi => (rearr_low rs hR' hpo' hi).symm).1
        have hdr3 := (dRound_congr rs (R := R) (ω := rearr rs ω) (ω' := rearr rs ω')
          fun i hi => hag i (by have := hrl (rearr rs ω); rw [boxLen_eq_sum] at this; omega)).1
        have hd : dRound rs R ω' = dRound rs R ω := by rw [← hdr2, hdr3, hdr1]
        intro i hi
        by_cases hib : i < hdrLen rs + padLen rs R
        · have := hag i hi
          rwa [rearr_low rs hR hpo (by omega), rearr_low rs hR' hpo' (by omega)] at this
        · obtain ⟨c₀, hc₀⟩ := (gFin_bijective (lens R.box) (dRound rs R ω)).2
            ⟨i - (hdrLen rs + padLen rs R), by omega⟩
          have hc : gIdx (lens R.box) (dRound rs R ω) c₀ = i - (hdrLen rs + padLen rs R) :=
            congrArg Fin.val hc₀
          have := hag (hdrLen rs + padLen rs R + c₀) (by omega)
          rw [rearr_field rs hR hpo, rearr_field rs hR' hpo', hd, hc] at this
          rwa [show hdrLen rs + padLen rs R + (i - (hdrLen rs + padLen rs R)) = i by omega] at this
  funext i
  have := hall i i.2
  simpa [ω, ω', extW] using this

theorem tau_bijective : Function.Bijective (tau rs) :=
  Finite.injective_iff_bijective.1 (tau_injective rs)

open Classical in
theorem card_mach_eq_some (x : α) :
    (Finset.univ.filter fun w : Fin (len rs) → Bool => machResult rs (extW w) = some x).card =
      (Finset.univ.filter fun w : Fin (len rs) → Bool =>
        decode (rs.map RowBox.split) (List.ofFn w) = some x).card := by
  refine Finset.card_bij (fun w _ => tau rs w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rwa [← mach_eq_tau]
  · intro w _ w' _ h
    exact tau_injective rs h
  · intro w' hw'
    obtain ⟨w, rfl⟩ := (tau_bijective rs).2 w'
    refine ⟨w, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
    rwa [mach_eq_tau]

/-- **Same law.** Reading the remaining bits field by field does not change the law of the
result. -/
theorem fairBits_machResult_eq_some (x : α) :
    fairBits {ω | machResult rs ω = some x} = fairBits {ω | (fairTrial rs).result ω = some x} := by
  classical
  have h1 : {ω | machResult rs ω = some x} =
      {ω | (fun l => machResult rs (fun i => l.getD i false) = some x) (takeBits ω (len rs))} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [machResult_congr rs (ω := ω) fun i hi => (getD_takeBits ω hi).symm]
  rw [h1, Bits.fairBits_takeBits_mem (len rs)
    (fun l => machResult rs (fun i => l.getD i false) = some x)]
  change _ = fairBits {ω | (fun l => decode (rs.map RowBox.split) l = some x) (takeBits ω (len rs))}
  rw [Bits.fairBits_takeBits_mem (len rs) (fun l => decode (rs.map RowBox.split) l = some x)]
  congr 2
  simp only [getD_ofFn]
  convert card_mach_eq_some rs x

end MachTrial

/-! ### Transfer to any trial with the same bits and the field-wise result -/

section MachTransfer

variable {α : Type*} (rs : List (RowBox α)) {S : Set α} {T : Trial α}

theorem start_eq_of_mach (hu : ∀ ω, T.used ω = usedOf rs ω) (ω : ℕ → Bool) (j : ℕ) :
    T.start ω j = (fairTrial rs).start ω j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Trial.start, ih, hu]; rfl

theorem attempt_eq_of_mach (hu : ∀ ω, T.used ω = usedOf rs ω) (ω : ℕ → Bool) (j : ℕ) :
    T.attempt ω j = (fairTrial rs).attempt ω j := by
  simp only [Trial.attempt, start_eq_of_mach rs hu]

theorem result_eq_none_of_mach (hr : ∀ ω, T.result ω = machResult rs ω) (ω : ℕ → Bool) :
    T.result ω = none ↔ (fairTrial rs).result ω = none := by
  rw [hr, machResult_eq_none_iff]

theorem fails_iff_of_mach (hu : ∀ ω, T.used ω = usedOf rs ω)
    (hr : ∀ ω, T.result ω = machResult rs ω) (ω : ℕ → Bool) (j : ℕ) :
    T.Fails ω j ↔ (fairTrial rs).Fails ω j := by
  simp only [Trial.Fails, attempt_eq_of_mach rs hu, result_eq_none_of_mach rs hr]

/-- Restarts of such a trial happen at the same places as those of the refined trial. -/
theorem restartSum_eq_of_mach (hu : ∀ ω, T.used ω = usedOf rs ω)
    (hr : ∀ ω, T.result ω = machResult rs ω) (c : (ℕ → Bool) → ℝ≥0∞) :
    T.restartSum c = (fairTrial rs).restartSum c := by
  funext ω
  refine tsum_congr fun j => ?_
  have hf : (∀ i < j, T.Fails ω i) ↔ ∀ i < j, (fairTrial rs).Fails ω i :=
    forall₂_congr fun i _ => fails_iff_of_mach rs hu hr ω i
  simp only [Trial.restartTerm, attempt_eq_of_mach rs hu]
  classical
  exact if_congr hf rfl rfl

theorem totalUsed_eq_of_mach (hu : ∀ ω, T.used ω = usedOf rs ω)
    (hr : ∀ ω, T.result ω = machResult rs ω) : T.totalUsed = (fairTrial rs).totalUsed := by
  rw [Trial.totalUsed_eq, Trial.totalUsed_eq, restartSum_eq_of_mach rs hu hr]
  congr 1
  funext ω
  rw [hu]; rfl

theorem totalCost_eq_of_mach (hu : ∀ ω, T.used ω = usedOf rs ω)
    (hr : ∀ ω, T.result ω = machResult rs ω) :
    T.totalCost = (fairTrial rs).restartSum fun ω => (T.cost ω : ℝ≥0∞) := by
  rw [Trial.totalCost_eq, restartSum_eq_of_mach rs hu hr]

theorem succProb_eq_of_mach (hr : ∀ ω, T.result ω = machResult rs ω) :
    T.succProb = (fairTrial rs).succProb := by
  unfold Trial.succProb
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, ne_eq, result_eq_none_of_mach rs hr]

theorem fairBits_result_eq_some_of_mach (hr : ∀ ω, T.result ω = machResult rs ω) (x : α) :
    fairBits {ω | T.result ω = some x} = fairBits {ω | (fairTrial rs).result ω = some x} := by
  simp only [hr]
  exact fairBits_machResult_eq_some rs x

open Classical in
theorem fairBits_fairTrial_eq_some (h : Box.Represents (rs.map RowBox.box) S) (x : α) :
    fairBits {ω | (fairTrial rs).result ω = some x} = if x ∈ S then 2⁻¹ ^ len rs else 0 := by
  rw [Uniform.fairBits_result_eq_some (represents_split rs h) (fairTrial_result rs) x,
    wordLen_split]

theorem uniform_of_mach (hr : ∀ ω, T.result ω = machResult rs ω)
    (h : Box.Represents (rs.map RowBox.box) S) : UniformOutput fairBits T.output S := by
  classical
  refine T.uniformOutput_output (c := 2⁻¹ ^ len rs) (fun x => ?_) ?_
    (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by norm_num)))
  · rw [fairBits_result_eq_some_of_mach rs hr, fairBits_fairTrial_eq_some rs h]
  · rw [succProb_eq_of_mach rs hr, fairTrial_succProb rs h]

theorem halts_of_mach (hr : ∀ ω, T.result ω = machResult rs ω)
    (h : Box.Represents (rs.map RowBox.box) S) (hS : S.Nonempty) :
    fairBits {ω | T.output ω = none} = 0 := by
  refine T.fairBits_output_none ?_
  rw [succProb_eq_of_mach rs hr]
  exact (Trial.fairBits_output_none_iff _).1 (fairTrial_halts rs h hS)

/-- Any realization whose cost is at most `a` per comparison plus `a` has total expected cost
`a (2 C + 2) 2^c` after restarts. -/
theorem lintegral_totalCost_of_mach (hu : ∀ ω, T.used ω = usedOf rs ω)
    (hr : ∀ ω, T.result ω = machResult rs ω) {c : ℕ} {C : ℝ}
    (hC : ∀ R ∈ rs, roundConst R.rows ≤ C) (hp : (2⁻¹ : ℝ≥0∞) ^ c ≤ (fairTrial rs).succProb)
    {a : ℝ≥0∞} (hle : ∀ ω, (T.cost ω : ℝ≥0∞) ≤ a * ((cmpOf rs ω : ℝ≥0∞) + 1)) :
    ∫⁻ ω, T.totalCost ω ∂fairBits ≤ a * (ENNReal.ofReal (2 * C) + 2) * ENNReal.ofReal (2 ^ c) := by
  rw [totalCost_eq_of_mach rs hu hr]
  exact lintegral_restartSum_le_of_cost rs hC hp (T.determined_cost.comp _).measurable hle

/-- **The refinement for the field-wise trial.** Same guarantees as `fair_refinement`: uniform
output, almost sure stopping, `O(1)` expected bits on failure and `log₂ |S| + O(1)` expected bits
in total. -/
theorem mach_refinement (hu : ∀ ω, T.used ω = usedOf rs ω)
    (hr : ∀ ω, T.result ω = machResult rs ω) (h : Box.Represents (rs.map RowBox.box) S)
    (hS : S.Nonempty) {c d₀ : ℕ} {C : ℝ} (hC0 : 0 ≤ C) (hq : len rs ≤ c + Nat.clog 2 S.ncard)
    (hp : (2⁻¹ : ℝ≥0∞) ^ c ≤ (fairTrial rs).succProb)
    (hd : ∀ R ∈ rs, R.box.dim ≤ d₀) (hC : ∀ R ∈ rs, roundConst R.rows ≤ C) :
    UniformOutput fairBits T.output S ∧
      fairBits {ω | T.output ω = none} = 0 ∧
      ∫⁻ ω, (if T.result ω = none then (T.used ω : ℝ≥0∞) else 0) ∂fairBits ≤
        ENNReal.ofReal (hdrLen rs + 2 + 2 * d₀ * C) ∧
      ∫⁻ ω, T.totalUsed ω ∂fairBits ≤
        ENNReal.ofReal (Real.logb 2 S.ncard + (c + 1 + (hdrLen rs + 2 + 2 * d₀ * C) * 2 ^ c)) := by
  obtain ⟨-, -, hfail, hbits, -⟩ := fair_refinement rs h hS hC0 hq hp hd hC
  refine ⟨uniform_of_mach rs hr h, halts_of_mach rs hr h hS, ?_, ?_⟩
  · have e : (fun ω => if T.result ω = none then (T.used ω : ℝ≥0∞) else 0) =
        fun ω => if (fairTrial rs).result ω = none then ((fairTrial rs).used ω : ℝ≥0∞) else 0 := by
      funext ω
      simp only [result_eq_none_of_mach rs hr, hu]
      rfl
    rw [e]; exact hfail
  · rw [totalUsed_eq_of_mach rs hu hr]; exact hbits

theorem machTrial_used (ω : ℕ → Bool) : (machTrial rs).used ω = usedOf rs ω := rfl

theorem machTrial_result (ω : ℕ → Bool) : (machTrial rs).result ω = machResult rs ω := rfl

end MachTransfer

end LinearFiber.Fair

/-! # A bit-operation program for Procedure 4 -/

namespace LinearFiber.Fair.Tape

open LinearFiber.Cost LinearFiber.Arithmetic LinearFiber.TrialCost

variable {w : ℕ} [NeZero w]

/-! ## Loops of stages that draw bits -/

/-- `Done R n cs ω`: starting from `cs`, the stage `R` repeated while it returns `true` stops
within `n` runs. -/
def Done (R : RStage w) : ℕ → List (Cell w) → Cost.Stream → Prop
  | 0, _, _ => False
  | n + 1, cs, ω => R.bit cs ω = true → Done R n (R.out cs ω) (shiftBits (R.used cs ω) ω)

/-- The tape, the bits read and the time of the loop, with fuel `n`. -/
def loopRun (R : RStage w) : ℕ → List (Cell w) → Cost.Stream → List (Cell w) × ℕ × ℕ
  | 0, cs, _ => (cs, 0, 0)
  | n + 1, cs, ω =>
    if R.bit cs ω then
      let p := loopRun R n (R.out cs ω) (shiftBits (R.used cs ω) ω)
      (p.1, R.used cs ω + p.2.1, R.time cs ω + 4 + p.2.2)
    else (R.out cs ω, R.used cs ω, R.time cs ω + 4)

theorem loopRun_reach (R : RStage w) (n : ℕ) (cs : List (Cell w)) (E : List Bool) (ω : Cost.Stream)
    (h : Marked cs) (hd : Done R n cs ω) :
    Marked (loopRun R n cs ω).1 ∧
    RReach (.scan (.seq (.step .pop) (.seq R.prog (.branch (.step (.push true)) .skip))))
      (rest cs E) [true] ω (· = ⟨rest (loopRun R n cs ω).1 E, [], false⟩)
      (loopRun R n cs ω).2.1 (loopRun R n cs ω).2.2 := by
  induction n generalizing cs ω with
  | zero => exact absurd hd id
  | succ n ih =>
    have body : ∀ (b : Bool), Runs (.seq (.step .pop) (.seq R.prog
        (.branch (.step (.push true)) .skip))) ⟨rest cs E, [true], b⟩ ω
        ⟨rest (R.out cs ω) E, if R.bit cs ω then [true] else [], R.bit cs ω⟩
        (0 + (R.used cs ω + 0)) (1 + (R.time cs ω + (if R.bit cs ω then 2 else 1))) := by
      intro b
      have r := R.runs h E b ω
      have r' : Runs R.prog (Op.pop.apply ⟨rest cs E, [true], b⟩) (shiftBits 0 ω)
          ⟨rest (R.out cs ω) E, [], R.bit cs ω⟩ (R.used cs ω) (R.time cs ω) := by
        rw [shiftBits_zero_eq]; exact r
      refine .seq .step (.seq r' ?_)
      cases hb : R.bit cs ω
      · exact .branch (by simpa [hb] using (Runs.skip : Runs .skip _ _ _ 0 0))
      · refine .branch ?_
        simp only [↓reduceIte]
        exact Runs.step
    cases hb : R.bit cs ω
    · refine ⟨by simp [loopRun, hb]; exact R.marked cs ω h, fun b => ?_⟩
      refine ⟨_, rfl, ?_⟩
      have hd0 : Runs (.scan (.seq (.step .pop) (.seq R.prog (.branch (.step (.push true)) .skip))))
          ⟨rest (R.out cs ω) E, if R.bit cs ω then [true] else [], R.bit cs ω⟩
          (shiftBits (0 + (R.used cs ω + 0)) ω)
          ⟨rest (R.out cs ω) E, if R.bit cs ω then [true] else [], R.bit cs ω⟩ 0 1 :=
        Runs.done (by simp [hb])
      have := Runs.more (p := .seq (.step .pop) (.seq R.prog (.branch (.step (.push true)) .skip)))
        (s := ⟨rest cs E, [true], b⟩) (ω := ω) (by simp) (body b) hd0
      simp only [hb, loopRun] at this ⊢
      exact runs_congr this (by simp) (by simp; omega)
    · have hd' : Done R n (R.out cs ω) (shiftBits (R.used cs ω) ω) := hd hb
      obtain ⟨hm, hr⟩ := ih (R.out cs ω) (shiftBits (R.used cs ω) ω) (R.marked cs ω h) hd'
      refine ⟨by simpa [loopRun, hb] using hm, fun b => ?_⟩
      obtain ⟨t, ht, r⟩ := hr true
      refine ⟨t, by simpa [loopRun, hb] using ht, ?_⟩
      have := Runs.more (p := .seq (.step .pop) (.seq R.prog (.branch (.step (.push true)) .skip)))
        (s := ⟨rest cs E, [true], b⟩) (ω := ω) (by simp) (body b) (by simpa [hb] using r)
      simp only [hb, loopRun] at this ⊢
      exact runs_congr this (by simp) (by simp; omega)

/-- Run `R` while it returns `true`, with fuel `fuel cs` sufficient on marked tapes. -/
def loop (R : RStage w) (fuel : List (Cell w) → ℕ)
    (hfuel : ∀ cs ω, Marked cs → Done R (fuel cs) cs ω) : RStage w where
  prog := .seq (.step (.push true))
    (.scan (.seq (.step .pop) (.seq R.prog (.branch (.step (.push true)) .skip))))
  out cs ω := (loopRun R (fuel cs) cs ω).1
  bit _ _ := false
  used cs ω := (loopRun R (fuel cs) cs ω).2.1
  time cs ω := 1 + (loopRun R (fuel cs) cs ω).2.2
  marked cs ω h := (loopRun_reach R _ cs [] ω h (hfuel cs ω h)).1
  reach cs E ω h := by
    intro b
    obtain ⟨t, ht, r⟩ := (loopRun_reach R _ cs E ω h (hfuel cs ω h)).2 b
    refine ⟨t, ht, ?_⟩
    have r' : Runs (.scan (.seq (.step .pop) (.seq R.prog (.branch (.step (.push true)) .skip))))
        ((Op.push true).apply ⟨rest cs E, [], b⟩) (shiftBits 0 ω) t
        (loopRun R (fuel cs) cs ω).2.1 (loopRun R (fuel cs) cs ω).2.2 := by
      rw [shiftBits_zero_eq]; exact r
    have := Runs.seq (Runs.step (op := .push true) (s := ⟨rest cs E, [], b⟩) (ω := ω)) r'
    exact runs_congr this (by simp) (by omega)


/-! ## Drawing the top unread bit of a field -/

section top

variable (m t : Fin w)

/-- Over cells given last first: the first cell with the bit on track `m` set receives the next bit
of the stream on track `t` and has its bit on track `m` cleared; nothing else changes. -/
def dtop : List (Cell w) → Cost.Stream → List (Cell w)
  | [], _ => []
  | c :: rs, ω =>
    if c m then Function.update (Function.update c t (ω 0)) m false :: rs else c :: dtop rs ω

/-- Machine steps of `dtop` from the last cell, the return to the end excluded. -/
def topSteps : List (Cell w) → ℕ
  | [] => 0
  | [_] => 1
  | c :: d :: rs => if c m then 1 else topSteps (d :: rs) + 2

/-- One if some cell has the bit on track `m` set. -/
def anyM (cs : List (Cell w)) : ℕ := if (track m cs).any id then 1 else 0

omit [NeZero w] in
@[simp] theorem length_dtop (rs : List (Cell w)) (ω : Cost.Stream) :
    (dtop m t rs ω).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons c rs ih => unfold dtop; split <;> simp [ih]

/-- Right to left, draw a bit for the first masked cell, clear its mask and return to the end. -/
def topM : DMachine w where
  Q := Bool
  code := Code.bool
  draws q c := !q && c m
  δ q c x :=
    if q then (true, c, .right)
    else if c m then (true, Function.update (Function.update c t x) m false, .right)
    else if c 0 then (true, c, .right)
    else (false, c, .left)
  δ_dec _ _ _ := ⟨rfl, rfl⟩
  draws_dec _ _ := rfl

theorem topM_return (L R : List (Cell w)) (ω : Cost.Stream) :
    (topM m t).Halts true L R ω true (R.reverse ++ L) R.length 0 := by
  induction R generalizing L with
  | nil => exact .halt
  | cons c R ih =>
    have := DMachine.Halts.right (M := topM m t) (q := true) (c := c) (c' := c) (q₁ := true)
      (L := L) (ω := ω) (by simp [topM]) (by simpa [topM] using ih (c :: L))
    have h₂ := this.congr (n' := (c :: R).length) (by simp) (k' := 0) (by simp [topM])
    simpa using h₂

theorem topM_pass (L : List (Cell w)) (c : Cell w) (R : List (Cell w)) (ω : Cost.Stream)
    (hm : ∀ x ∈ (c :: L).getLast?, x 0 = true) (hu : ∀ x ∈ (c :: L).dropLast, x 0 = false) :
    (topM m t).Halts false L (c :: R) ω true (R.reverse ++ dtop m t (c :: L) ω)
      (topSteps m (c :: L) + R.length) (anyM m (c :: L)) := by
  induction L generalizing c R ω with
  | nil =>
    have hc : c 0 = true := hm c (by simp)
    cases hcm : c m
    · have := DMachine.Halts.right (M := topM m t) (q := false) (c := c) (c' := c) (q₁ := true)
        (L := []) (ω := ω) (by simp [topM, hc, hcm]) (by
          simpa [topM, hcm] using topM_return m t [c] R ω)
      have h₂ := this.congr (n' := topSteps m [c] + R.length) (by simp [topSteps]; omega)
        (k' := anyM m [c]) (by simp [topM, hcm, anyM, track])
      simpa [dtop, hcm] using h₂
    · have := DMachine.Halts.right (M := topM m t) (q := false) (c := c)
        (c' := Function.update (Function.update c t (ω 0)) m false) (q₁ := true)
        (L := []) (ω := ω) (by simp [topM, hcm]) (by
          simpa [topM, hcm] using topM_return m t
            [Function.update (Function.update c t (ω 0)) m false] R (shiftBits 1 ω))
      have h₂ := this.congr (n' := topSteps m [c] + R.length) (by simp [topSteps]; omega)
        (k' := anyM m [c]) (by simp [topM, hcm, anyM, track])
      simpa [dtop, hcm] using h₂
  | cons d L ih =>
    have hc : c 0 = false := hu c (by simp)
    cases hcm : c m
    · have h₁ := ih d (c :: R) ω (by simpa using hm) (fun x hx => hu x (by simp_all))
      have := DMachine.Halts.left (M := topM m t) (q := false) (c := c) (c' := c) (q₁ := false)
        (L := L) (d := d) (ω := ω) (by simp [topM, hc, hcm]) (by simpa [topM, hcm] using h₁)
      have h₂ := this.congr (n' := topSteps m (c :: d :: L) + R.length)
        (by simp [topSteps, hcm]; omega)
        (k' := anyM m (c :: d :: L)) (by simp [topM, hcm, anyM, track])
      simpa [dtop, hcm] using h₂
    · have := DMachine.Halts.right (M := topM m t) (q := false) (c := c)
        (c' := Function.update (Function.update c t (ω 0)) m false) (q₁ := true)
        (L := d :: L) (ω := ω) (by simp [topM, hcm]) (by
          simpa [topM, hcm] using topM_return m t
            (Function.update (Function.update c t (ω 0)) m false :: d :: L) R (shiftBits 1 ω))
      have h₂ := this.congr (n' := topSteps m (c :: d :: L) + R.length)
        (by simp [topSteps, hcm]; omega)
        (k' := anyM m (c :: d :: L)) (by simp [topM, hcm, anyM, track])
      simpa [dtop, hcm] using h₂

theorem topM_halts {cs xs : List (Cell w)} {z : Cell w} (hcs : Marked cs) (e : cs = xs ++ [z])
    (ω : Cost.Stream) :
    (topM m t).Halts false xs.reverse [z] ω true (dtop m t cs.reverse ω) (topSteps m cs.reverse)
      (anyM m cs) := by
  obtain ⟨c₀, u, rfl, hm, hu⟩ := hcs
  have hr : z :: xs.reverse = u.reverse ++ [c₀] := by
    have : (xs ++ [z]).reverse = (c₀ :: u).reverse := by rw [e]
    simpa using this
  have := topM_pass m t xs.reverse z [] ω (by rw [hr]; simpa using hm)
    (by rw [hr]; simpa using hu)
  rw [hr] at this
  have hc : anyM m (u.reverse ++ [c₀]) = anyM m (c₀ :: u) := by
    simp [anyM, track, List.any_append, List.any_reverse, Bool.or_comm]
  rw [hc] at this
  simpa [List.reverse_cons] using this

omit [NeZero w] in
theorem topSteps_le (rs : List (Cell w)) : topSteps m rs ≤ 2 * rs.length := by
  induction rs with
  | nil => simp [topSteps]
  | cons c rs ih =>
    cases rs with
    | nil => simp [topSteps]
    | cons d rs => simp only [topSteps, List.length_cons] at ih ⊢; split <;> omega

omit [NeZero w] in
theorem track_dtop_ne (rs : List (Cell w)) (ω : Cost.Stream) {j : Fin w} (hj : j ≠ t)
    (hjm : j ≠ m) : track j (dtop m t rs ω) = track j rs := by
  induction rs with
  | nil => rfl
  | cons c rs ih =>
    unfold dtop
    split <;> simp [ih, Function.update_of_ne hj, Function.update_of_ne hjm]

/-- Draw the top unread bit of the field on track `t`, unread cells being marked on track `m`. -/
def topStage (ht : t ≠ 0) (hm : m ≠ 0) : RStage w where
  prog := (topM m t).prog false fun _ => false
  out cs ω := (dtop m t cs.reverse ω).reverse
  bit _ _ := false
  used cs _ := anyM m cs
  time cs _ := (topM m t).progTime (topSteps m cs.reverse) (anyM m cs)
  marked cs ω h := marked_of_map h (by
    rw [List.map_reverse]
    have := track_dtop_ne m t cs.reverse ω (Ne.symm ht) (Ne.symm hm)
    simp only [track] at this
    rw [this, List.map_reverse, List.reverse_reverse])
  reach cs E ω h := by
    obtain ⟨c₀, u, e, -⟩ := id h
    obtain ⟨xs, z, e'⟩ := exists_append_singleton (l := cs) (by simp [e])
    have := (topM m t).rreach_prog (Nat.pos_of_neZero w) E (post := fun _ => false)
      (fun _ => rfl) (topM_halts m t h e' ω)
    rw [← e'] at this
    exact this.mono (fun t ht => by simpa [rest] using ht) rfl rfl

variable {m t}

omit [NeZero w] in
theorem dtop_append_unmasked {A : List (Cell w)} (hA : ∀ c ∈ A, c m = false) (B : List (Cell w))
    (ω : Cost.Stream) : dtop m t (A ++ B) ω = A ++ dtop m t B ω := by
  induction A with
  | nil => rfl
  | cons c A ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hA
    simp [dtop, hA.1, ih hA.2]

omit [NeZero w] in
theorem anyM_eq_zero {cs : List (Cell w)} (h : ∀ c ∈ cs, c m = false) : anyM m cs = 0 := by
  have : (track m cs).any id = false := by
    rw [List.any_eq_false]
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    simp [h c hc]
  simp [anyM, this]

/-- On a mask of `a` set cells followed by clear cells: with `a = 0` nothing changes and nothing is
drawn; otherwise cell `a - 1` receives the next stream bit on track `t` and leaves the mask. -/
theorem topStage_mask (ht : t ≠ 0) (hm : m ≠ 0) (htm : t ≠ m) {cs : List (Cell w)} {a : ℕ} (ha : a ≤ cs.length)
    (hmask : track m cs = List.replicate a true ++ List.replicate (cs.length - a) false)
    (ω : Cost.Stream) :
    ((topStage m t ht hm).out cs ω).length = cs.length ∧
    (∀ j, j ≠ t → j ≠ m → track j ((topStage m t ht hm).out cs ω) = track j cs) ∧
    track m ((topStage m t ht hm).out cs ω) =
      List.replicate (a - 1) true ++ List.replicate (cs.length - (a - 1)) false ∧
    track t ((topStage m t ht hm).out cs ω) =
      (if a = 0 then track t cs else (track t cs).set (a - 1) (ω 0)) ∧
    (topStage m t ht hm).used cs ω = (if a = 0 then 0 else 1) := by
  have hP : ∀ c ∈ cs.take a, c m = true := by
    intro c hc
    have : c m ∈ track m (cs.take a) := List.mem_map_of_mem hc
    rw [track, List.map_take, ← track, hmask, List.take_left' (by simp)] at this
    exact (List.eq_of_mem_replicate this)
  have hQ : ∀ c ∈ cs.drop a, c m = false := by
    intro c hc
    have : c m ∈ track m (cs.drop a) := List.mem_map_of_mem hc
    rw [track, List.map_drop, ← track, hmask, List.drop_left' (by simp)] at this
    exact (List.eq_of_mem_replicate this)
  have hlen : (cs.take a).length = a := by simp [ha]
  have e : cs.reverse = (cs.drop a).reverse ++ (cs.take a).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  have hout : (topStage m t ht hm).out cs ω =
      (dtop m t (cs.take a).reverse ω).reverse ++ cs.drop a := by
    show (dtop m t cs.reverse ω).reverse = _
    rw [e, dtop_append_unmasked (by simpa using hQ), List.reverse_append, List.reverse_reverse]
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · have hd : (topStage m t ht hm).out cs ω = cs := by rw [hout]; simp [dtop]
    refine ⟨by rw [hd], fun j _ _ => by rw [hd], ?_, ?_, ?_⟩
    · rw [hd, hmask]
    · rw [hd]; simp
    · show anyM m cs = _
      simpa using anyM_eq_zero (by simpa using hQ)
  · obtain ⟨p, rfl⟩ : ∃ p, a = p + 1 := ⟨a - 1, by omega⟩
    have htk : cs.take (p + 1) = cs.take p ++ [cs[p]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    have hcm : (cs[p]'(by omega)) m = true :=
      hP _ (by rw [htk]; exact List.mem_append_right _ (List.mem_singleton_self _))
    set c := cs[p]'(by omega)
    set c' := Function.update (Function.update c t (ω 0)) m false
    have hout' : (topStage m t ht hm).out cs ω = cs.take p ++ c' :: cs.drop (p + 1) := by
      rw [hout, htk]; simp [dtop, hcm, c']
    have hset : (topStage m t ht hm).out cs ω = cs.set p c' := by
      rw [hout', List.set_eq_take_append_cons_drop, ite_eq_left_iff.2 (fun h => absurd (by omega) h)]
    have htrack : ∀ j, track j ((topStage m t ht hm).out cs ω) = (track j cs).set p (c' j) := by
      intro j; rw [hset]; simp [track, List.map_set]
    refine ⟨by rw [hset, List.length_set], fun j hj hjm => ?_, ?_, ?_, ?_⟩
    · rw [htrack]
      have : c' j = c j := by simp [c', Function.update_of_ne hjm, Function.update_of_ne hj]
      have hc : (track j cs)[p]'(by simp; omega) = c j := by simp [track, c]
      rw [this, ← hc, List.set_getElem_self]
    · rw [htrack, hmask]
      have : c' m = false := by simp [c']
      rw [this, List.replicate_succ', List.append_assoc, List.set_append_right _ _ (by simp),
        List.length_replicate, Nat.sub_self, List.singleton_append, List.set_cons_zero,
        Nat.add_sub_cancel, ← List.replicate_succ]
      congr 2
      omega
    · rw [htrack]
      have : c' t = ω 0 := by simp [c', Function.update_of_ne htm]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [this]
    · show anyM m cs = _
      simp only [Nat.add_one_ne_zero, ↓reduceIte, anyM]
      have : (track m cs).any id = true := by
        rw [hmask]; simp
      simp [this]

end top

/-! ## Sign extension by a fixed number of cells -/

section extend

/-- The last cell with its mark cleared. -/
def topCopy (cs : List (Cell w)) : Cell w :=
  Function.update (cs.getLast?.getD fun _ => false) 0 false

/-- The tape followed by `c` copies of its last cell, unmarked. -/
def extOut (c : ℕ) (cs : List (Cell w)) : List (Cell w) := cs ++ List.replicate c (topCopy cs)

/-- The reversed encoding of a cell with its mark cleared. -/
def clear0 (l : List Bool) : List Bool := l.dropLast ++ [false]

theorem clear0_enc (z : Cell w) :
    clear0 z.enc.reverse = (Cell.enc (Function.update z 0 false : Cell w)).reverse := by
  obtain ⟨v, hv⟩ : ∃ v, w = v + 1 := ⟨w - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_neZero w)).symm⟩
  subst hv
  simp only [clear0, Cell.enc, List.ofFn_succ, List.reverse_cons]
  rw [List.dropLast_concat]
  have : ∀ i : Fin v, Function.update z 0 false i.succ = z i.succ := fun i =>
    Function.update_of_ne (Fin.succ_ne_zero i) _ _
  simp

/-- Copy the last cell `c` times, mark cleared. -/
def extendBy (c : ℕ) : Stage w where
  prog := decodeL w fun l => .seq (pushL ((List.replicate c (clear0 l)).flatten ++ l)) (setBit false)
  out := extOut c
  bit _ := false
  time _ := 4 * w + (2 * (c * w + w) + 3)
  marked cs h := by
    obtain ⟨c₀, u, rfl, hm, hu⟩ := h
    refine ⟨c₀, u ++ List.replicate c (topCopy (c₀ :: u)), by simp [extOut], hm, fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact hu x hx
    · rw [List.eq_of_mem_replicate hx]; simp [topCopy]
  reach cs E h := by
    obtain ⟨c₀, u, e, -⟩ := id h
    obtain ⟨xs, z, rfl⟩ := exists_append_singleton (l := cs) (by simp [e])
    have hz : topCopy (xs ++ [z]) = Function.update z 0 false := by simp [topCopy]
    have hl : (z.enc.reverse).length = w := by simp
    have h₂ := (reach_pushL ((List.replicate c (clear0 z.enc.reverse)).flatten ++ z.enc.reverse)
      (physL xs.reverse ++ E) []).seq (reach_setBit false _ [])
    have := reach_decodeL' (f := fun l => .seq (pushL ((List.replicate c (clear0 l)).flatten ++ l))
      (setBit false)) (L := physL xs.reverse ++ E) (R := []) hl h₂
    have hr : rest (xs ++ [z]) E = z.enc.reverse ++ (physL xs.reverse ++ E) := by
      simp [rest, physL]
    rw [hr]
    refine this.mono (fun t ht => ?_) ?_
    · rw [ht]
      simp only [extOut, hz, rest, List.reverse_append, List.reverse_replicate, List.reverse_cons,
        List.reverse_nil, List.nil_append, physL_append, physL_cons, List.append_assoc]
      congr 1
      rw [clear0_enc]
      simp [physL, List.flatMap, List.map_replicate]
    · have hc0 : (clear0 z.enc.reverse).length = w := by
        have := Nat.pos_of_neZero w
        simp [clear0]; omega
      simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
        smul_eq_mul, hl, hc0]

theorem length_extOut (c : ℕ) (cs : List (Cell w)) : (extOut c cs).length = cs.length + c := by
  simp [extOut]

theorem track_extOut (c : ℕ) {cs : List (Cell w)} (hcs : cs ≠ []) {j : Fin w} (hj : j ≠ 0) :
    track j (extOut c cs) =
      track j cs ++ List.replicate c ((track j cs).getLast?.getD false) := by
  obtain ⟨xs, z, rfl⟩ := exists_append_singleton hcs
  simp [extOut, track, topCopy, Function.update_of_ne hj, List.map_replicate]

omit [NeZero w] in
theorem sval_append_replicate_succ (l : List Bool) (b : Bool) (c : ℕ) :
    sval (l ++ List.replicate (c + 1) b) = sval (l ++ [b]) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have e1 : l ++ List.replicate (c + 1 + 1) b = l ++ List.replicate c b ++ [b] ++ [b] := by
      simp [List.replicate_succ']
    have e2 : l ++ List.replicate (c + 1) b = l ++ List.replicate c b ++ [b] := by
      simp [List.replicate_succ']
    rw [e1, sval_sign_extend, ← e2, ih]

omit [NeZero w] in
theorem sval_append_replicate_last {l : List Bool} (hl : l ≠ []) (c : ℕ) :
    sval (l ++ List.replicate c (l.getLast?.getD false)) = sval l := by
  obtain ⟨l', b, rfl⟩ := exists_append_singleton hl
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]
  rcases c with _ | c
  · simp
  · rw [List.append_assoc, List.singleton_append, ← List.replicate_succ,
      sval_append_replicate_succ]

theorem num_extOut (c : ℕ) {cs : List (Cell w)} (hcs : cs ≠ []) {j : Fin w} (hj : j ≠ 0) :
    num j (extOut c cs) = num j cs := by
  rw [num, track_extOut c hcs hj, sval_append_replicate_last (by simpa [track] using hcs), num]

end extend

/-! ## Tests -/

section tests

/-- A stage that only sets the register. -/
def constR (v : Bool) : RStage w := RStage.ofStage (constStage v)

/-- `true` if some stage of the list returns `true`, stopping at the first. -/
def orR : List (RStage w) → RStage w
  | [] => constR false
  | S :: l => RStage.cond S (constR true) (orR l)

/-- `true` if every stage of the list returns `false`, stopping at the first `true`. -/
def norR : List (RStage w) → RStage w
  | [] => constR true
  | S :: l => RStage.cond S (constR false) (norR l)

/-- `Agree u cs cs'`: same length and same tracks except possibly track `u`. -/
def Agree (u : Fin w) (cs cs' : List (Cell w)) : Prop :=
  cs'.length = cs.length ∧ ∀ j, j ≠ u → track j cs' = track j cs

omit [NeZero w] in
theorem Agree.refl (u : Fin w) (cs : List (Cell w)) : Agree u cs cs := ⟨rfl, fun _ _ => rfl⟩

omit [NeZero w] in
theorem Agree.trans {u : Fin w} {a b c : List (Cell w)} (h₁ : Agree u a b) (h₂ : Agree u b c) :
    Agree u a c := ⟨h₂.1.trans h₁.1, fun j hj => (h₂.2 j hj).trans (h₁.2 j hj)⟩

/-- A list of deterministic stages that only write track `u`, each returning on every tape that
agrees with `cs` the bit it returns on `cs`. -/
def Local (u : Fin w) (cs : List (Cell w)) (ω : Cost.Stream) (l : List (RStage w)) : Prop :=
  ∀ S ∈ l, ∀ cs', Agree u cs cs' →
    Agree u cs' (S.out cs' ω) ∧ S.used cs' ω = 0 ∧ S.bit cs' ω = S.bit cs ω

theorem constR_spec (v : Bool) (cs : List (Cell w)) (ω : Cost.Stream) :
    (constR v).out cs ω = cs ∧ (constR v).used cs ω = 0 ∧ (constR v).bit cs ω = v :=
  ⟨rfl, rfl, rfl⟩

theorem orR_spec {u : Fin w} {cs : List (Cell w)} {ω : Cost.Stream} :
    ∀ (l : List (RStage w)), Local u cs ω l → ∀ cs', Agree u cs cs' →
      Agree u cs' ((orR l).out cs' ω) ∧ (orR l).used cs' ω = 0 ∧
        (orR l).bit cs' ω = decide (∃ S ∈ l, S.bit cs ω = true)
  | [], _, cs', _ => ⟨Agree.refl _ _, rfl, by simp [orR, constR, RStage.ofStage, constStage]⟩
  | S :: l, hl, cs', h => by
    obtain ⟨h₁, h₂, h₃⟩ := hl S (by simp) cs' h
    have hl' : Local u cs ω l := fun S' hS' => hl S' (by simp [hS'])
    simp only [orR, RStage.cond, h₂, shiftBits_zero_eq, List.mem_cons, exists_eq_or_imp]
    rw [← h₃]
    cases hb : S.bit cs' ω
    · obtain ⟨g₁, g₂, g₃⟩ := orR_spec l hl' (S.out cs' ω) (h.trans h₁)
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨h₁.trans g₁, by simp [g₂], by rw [g₃]; simp⟩
    · simp only [↓reduceIte, constR, RStage.ofStage, constStage]
      exact ⟨h₁, trivial, by simp⟩

theorem norR_spec {u : Fin w} {cs : List (Cell w)} {ω : Cost.Stream} :
    ∀ (l : List (RStage w)), Local u cs ω l → ∀ cs', Agree u cs cs' →
      Agree u cs' ((norR l).out cs' ω) ∧ (norR l).used cs' ω = 0 ∧
        (norR l).bit cs' ω = decide (∀ S ∈ l, S.bit cs ω = false)
  | [], _, cs', _ => ⟨Agree.refl _ _, rfl, by simp [norR, constR, RStage.ofStage, constStage]⟩
  | S :: l, hl, cs', h => by
    obtain ⟨h₁, h₂, h₃⟩ := hl S (by simp) cs' h
    have hl' : Local u cs ω l := fun S' hS' => hl S' (by simp [hS'])
    simp only [norR, RStage.cond, h₂, shiftBits_zero_eq, List.mem_cons, forall_eq_or_imp]
    rw [← h₃]
    cases hb : S.bit cs' ω
    · obtain ⟨g₁, g₂, g₃⟩ := norR_spec l hl' (S.out cs' ω) (h.trans h₁)
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨h₁.trans g₁, by simp [g₂], by rw [g₃]; simp⟩
    · simp only [↓reduceIte, constR, RStage.ofStage, constStage]
      exact ⟨h₁, trivial, by simp⟩

end tests

/-! ## The program for one normalized box

The prepared tape of a box (tracks `wid j`, `off i`) and a residue key `κ`. The `dec j` track gets
`(wⱼ - 1 - κⱼ) / D`, the last value of the side; the `mask j` track holds the unread cells of field
`j` (initially its bit length); the `field j` track holds the bits read, the unread ones being
zero. The value on `field j` is then the smallest completion of the prefix and the sum of `field j`
and `mask j` the largest, so the extrema of every row are fixed affine forms of the tracks. -/

section pair

/-- The coefficient vector of one track. -/
def unit (t : Fin w) : Fin w → ℤ := Pi.single t 1

variable {d m : ℕ} (Λ : Layout w d m) (F : Shape d m) (κ : Fin d → ℕ)

/-- Prepare field `j`: last side value, mask of the unread cells, cleared field. -/
def prepK (j : Fin d) : Stage w :=
  (affineStage (Pi.single (Λ.idx (.wid j)) 1) (-1 - κ j) (Λ.idx .tmp) (Λ.ne_zero _)).seq
  ((divideStage F.den (Λ.idx .tmp) (Λ.idx (.dec j)) (Λ.ne_zero _)).seq
  ((lenStage (Λ.idx (.dec j)) (Λ.idx (.mask j)) (Λ.ne_zero _)).seq
   (affineStage 0 0 (Λ.idx (.field j)) (Λ.ne_zero _))))

/-- Prepare every field. -/
def prepAll : Stage w := seqList ((List.finRange d).map (prepK Λ F κ))

/-- The rows of the normalized box: the unit rows of the sides, then `-(D G)`. -/
def rowA (ρ : Fin (d + m)) : Fin d → ℤ :=
  Fin.append (fun j => Pi.single j 1) (fun i j => -(F.linear i j * F.den)) ρ

/-- Track coefficients of the threshold of a row. -/
def thrCoef (ρ : Fin (d + m)) : Fin w → ℤ :=
  Fin.append (fun j => unit (Λ.idx (.dec j))) (fun i => unit (Λ.idx (.off i))) ρ

/-- Constant of the threshold of a row. -/
def thrConst (ρ : Fin (d + m)) : ℤ :=
  Fin.append (fun _ => 0) (fun i => ∑ j, F.linear i j * κ j) ρ

/-- `thr - rowMin` as an affine form of the tracks. -/
def minCoef (ρ : Fin (d + m)) : Fin w → ℤ := fun x =>
  thrCoef Λ ρ x - ∑ j, rowA F ρ j * unit (Λ.idx (.field j)) x -
    ∑ j, (if 0 < rowA F ρ j then 0 else rowA F ρ j) * unit (Λ.idx (.mask j)) x

/-- `thr - rowMax` as an affine form of the tracks. -/
def maxCoef (ρ : Fin (d + m)) : Fin w → ℤ := fun x =>
  thrCoef Λ ρ x - ∑ j, rowA F ρ j * unit (Λ.idx (.field j)) x -
    ∑ j, (if 0 < rowA F ρ j then rowA F ρ j else 0) * unit (Λ.idx (.mask j)) x

/-- Row `ρ` rejects every completion: `thr < rowMin`. -/
def rejR (ρ : Fin (d + m)) : RStage w :=
  RStage.ofStage (negStage (minCoef Λ F ρ) (thrConst F κ ρ) (Λ.idx .tmp) (Λ.ne_zero _))

/-- Row `ρ` fails some completion: `thr < rowMax`. -/
def failR (ρ : Fin (d + m)) : RStage w :=
  RStage.ofStage (negStage (maxCoef Λ F ρ) (thrConst F κ ρ) (Λ.idx .tmp) (Λ.ne_zero _))

/-- Some row rejects. -/
def rejectR : RStage w := orR ((List.finRange (d + m)).map (rejR Λ F κ))

/-- Every row passes every completion. -/
def acceptR : RStage w := norR ((List.finRange (d + m)).map (failR Λ F κ))

/-- Neither verdict yet. -/
def moreR : RStage w :=
  RStage.cond (rejectR Λ F κ) (constR false) (RStage.cond (acceptR Λ F κ) (constR false) (constR true))

/-- Some field has an unread cell. -/
def unreadR : RStage w :=
  orR ((List.finRange d).map fun j =>
    RStage.cond (RStage.ofStage (zeroStage (Λ.idx (.mask j)))) (constR false) (constR true))

/-- One round: draw the top unread bit of every field with an unread bit, in order. -/
def drawRound : RStage w :=
  rseqList ((List.finRange d).map fun j =>
    topStage (Λ.idx (.mask j)) (Λ.idx (.field j)) (Λ.ne_zero _) (Λ.ne_zero _))

/-- A round followed by the test whether to go on. -/
def roundR : RStage w :=
  (drawRound Λ).seq (RStage.cond (moreR Λ F κ) (unreadR Λ) (constR false))

/-- The number of unread cells. -/
def unread (cs : List (Cell w)) : ℕ := ∑ j, mcount (Λ.idx (.mask j)) cs

/-- The remaining bits of every field, field by field, most significant first. -/
def restR : RStage w :=
  rseqList ((List.finRange d).map fun j =>
    drawStage (Λ.idx (.mask j)) (Λ.idx (.field j)) (Λ.ne_zero _))

/-- Numerator of output `i`: `gᵢ + ∑ⱼ Gᵢⱼ (κⱼ + D zⱼ)`. -/
def outCoef (i : Fin m) : Fin w → ℤ := fun x =>
  unit (Λ.idx (.off i)) x +
    ∑ j, F.linear i j * F.den * unit (Λ.idx (.field j)) x

/-- Write output `i`. -/
def outK (i : Fin m) : Stage w :=
  (affineStage (outCoef Λ F i) (∑ j, F.linear i j * κ j) (Λ.idx (.num i)) (Λ.ne_zero _)).seq
    (divideStage F.den (Λ.idx (.num i)) (Λ.idx (.out i)) (Λ.ne_zero _))

/-- Write every output. -/
def outAll : Stage w := seqList ((List.finRange m).map (outK Λ F κ))

end pair

/-! ### Termination of the round loop on every marked tape -/

section unread

omit [NeZero w] in
theorem mcount_dtop (m t : Fin w) (rs : List (Cell w)) (ω : Cost.Stream) :
    mcount m (dtop m t rs ω) + anyM m rs = mcount m rs := by
  induction rs with
  | nil => simp [dtop, anyM, track]
  | cons c rs ih =>
    cases hc : c m
    · simp only [dtop, hc, Bool.false_eq_true, ↓reduceIte, mcount_cons]
      have : anyM m (c :: rs) = anyM m rs := by simp [anyM, track, hc]
      omega
    · simp only [dtop, hc, ↓reduceIte, mcount_cons, Function.update_self]
      have : anyM m (c :: rs) = 1 := by simp [anyM, track, hc]
      simp [this]; omega

omit [NeZero w] in
theorem mcount_dtop_ne (m t : Fin w) {j : Fin w} (hjt : j ≠ t) (hjm : j ≠ m)
    (rs : List (Cell w)) (ω : Cost.Stream) : mcount j (dtop m t rs ω) = mcount j rs := by
  simp only [mcount, track_dtop_ne m t rs ω hjt hjm]

omit [NeZero w] in
theorem anyM_reverse (m : Fin w) (cs : List (Cell w)) : anyM m cs.reverse = anyM m cs := by
  simp [anyM, track, List.any_reverse]

omit [NeZero w] in
theorem anyM_pos {m : Fin w} {cs : List (Cell w)} (h : 0 < mcount m cs) : anyM m cs = 1 := by
  unfold anyM mcount at *
  rw [List.count_pos_iff] at h
  have : (track m cs).any id = true := List.any_eq_true.2 ⟨true, h, rfl⟩
  simp [this]

theorem topStage_mcount (m t : Fin w) (ht : t ≠ 0) (hm : m ≠ 0)
    (cs : List (Cell w)) (ω : Cost.Stream) :
    mcount m ((topStage m t ht hm).out cs ω) + anyM m cs = mcount m cs ∧
    ∀ j, j ≠ t → j ≠ m → track j ((topStage m t ht hm).out cs ω) = track j cs := by
  refine ⟨?_, fun j hjt hjm => ?_⟩
  · show mcount m (dtop m t cs.reverse ω).reverse + anyM m cs = mcount m cs
    rw [mcount_reverse, ← anyM_reverse, mcount_dtop m t, mcount_reverse]
  · show track j (dtop m t cs.reverse ω).reverse = track j cs
    rw [track_reverse, track_dtop_ne m t _ ω hjt hjm, track_reverse, List.reverse_reverse]

variable {d m : ℕ} (Λ : Layout w d m)

/-- The rounds of a list of fields: each field with an unread cell loses one, the others keep their
masks, and the tracks of other slots are unchanged. -/
theorem rseq_top_mcount (L : List (Fin d)) (hL : L.Nodup) (cs : List (Cell w)) (ω : Cost.Stream) :
    let S := rseqList (L.map fun j =>
      topStage (Λ.idx (.mask j)) (Λ.idx (.field j)) (Λ.ne_zero _) (Λ.ne_zero _))
    (∀ j, mcount (Λ.idx (.mask j)) (S.out cs ω) +
        (if j ∈ L then anyM (Λ.idx (.mask j)) cs else 0) = mcount (Λ.idx (.mask j)) cs) ∧
    ∀ s : Slot d m, (∀ j ∈ L, s ≠ .mask j ∧ s ≠ .field j) →
      track (Λ.idx s) (S.out cs ω) = track (Λ.idx s) cs := by
  induction L generalizing cs ω with
  | nil => exact ⟨fun j => by simp [rseqList, RStage.ofStage, constStage], fun _ _ => rfl⟩
  | cons j₀ L ih =>
    intro S
    simp only [List.nodup_cons] at hL
    set T := topStage (Λ.idx (.mask j₀)) (Λ.idx (.field j₀)) (Λ.ne_zero _) (Λ.ne_zero _)
    have hT := topStage_mcount (Λ.idx (.mask j₀)) (Λ.idx (.field j₀)) (Λ.ne_zero _) (Λ.ne_zero _)
      cs ω
    obtain ⟨i₁, i₂⟩ := ih hL.2 (T.out cs ω) (shiftBits (T.used cs ω) ω)
    have hS : S.out cs ω = (rseqList (L.map fun j =>
        topStage (Λ.idx (.mask j)) (Λ.idx (.field j)) (Λ.ne_zero _) (Λ.ne_zero _))).out
        (T.out cs ω) (shiftBits (T.used cs ω) ω) := rfl
    refine ⟨fun j => ?_, fun s hs => ?_⟩
    · rw [hS]
      have e := i₁ j
      by_cases hj : j = j₀
      · subst hj
        have hnot : j ∉ L := hL.1
        simp only [hnot, ↓reduceIte, add_zero, List.mem_cons, true_or] at e ⊢
        rw [e]; exact hT.1
      · have hm : mcount (Λ.idx (.mask j)) (T.out cs ω) = mcount (Λ.idx (.mask j)) cs := by
          simp only [mcount]
          rw [hT.2 _ (Λ.ne (by simp)) (Λ.ne (by simp [hj]))]
        have ha : anyM (Λ.idx (.mask j)) (T.out cs ω) = anyM (Λ.idx (.mask j)) cs := by
          simp only [anyM]
          rw [hT.2 _ (Λ.ne (by simp)) (Λ.ne (by simp [hj]))]
        simp only [List.mem_cons, hj, false_or] at e ⊢
        rw [← hm]
        split_ifs at e ⊢ with h
        · rw [← ha]; exact e
        · exact e
    · rw [hS, i₂ s (fun j hj => hs j (by simp [hj]))]
      obtain ⟨h₁, h₂⟩ := hs j₀ (by simp)
      exact hT.2 _ (Λ.ne h₂) (Λ.ne h₁)

end unread

section writes

/-- `S` writes at most track `u`. -/
def Writes (u : Fin w) (S : RStage w) : Prop := ∀ cs ω, Agree u cs (S.out cs ω)

variable {u : Fin w}

theorem Writes.cond {A Y N : RStage w} (hA : Writes u A) (hY : Writes u Y) (hN : Writes u N) :
    Writes u (RStage.cond A Y N) := by
  intro cs ω
  simp only [RStage.cond]
  split
  · exact (hA cs ω).trans (hY _ _)
  · exact (hA cs ω).trans (hN _ _)

theorem Writes.seq {A B : RStage w} (hA : Writes u A) (hB : Writes u B) :
    Writes u (A.seq B) := fun cs ω => (hA cs ω).trans (hB _ _)

theorem writes_constR (v : Bool) : Writes u (constR v : RStage w) := fun cs _ => Agree.refl _ cs

theorem writes_orR : ∀ l : List (RStage w), (∀ S ∈ l, Writes u S) → Writes u (orR l)
  | [], _ => writes_constR false
  | S :: l, h => (h S (by simp)).cond (writes_constR true)
      (writes_orR l fun S' hS' => h S' (by simp [hS']))

theorem writes_norR : ∀ l : List (RStage w), (∀ S ∈ l, Writes u S) → Writes u (norR l)
  | [], _ => writes_constR true
  | S :: l, h => (h S (by simp)).cond (writes_constR false)
      (writes_norR l fun S' hS' => h S' (by simp [hS']))

theorem negStage_out (coef : Fin w → ℤ) (e : ℤ) (hu : u ≠ 0) (cs : List (Cell w)) :
    (negStage coef e u hu).out cs = (affineStage coef e u hu).out cs := signStage_out _ _

theorem writes_negStage (coef : Fin w → ℤ) (e : ℤ) (hu : u ≠ 0) :
    Writes u (RStage.ofStage (negStage coef e u hu)) := fun cs _ => by
  show Agree u cs ((negStage coef e u hu).out cs)
  rw [negStage_out]
  exact ⟨affineStage_length coef e hu cs, fun j hj => affineStage_track coef e hu cs hj⟩

/-- `S` leaves the tape unchanged. -/
def Keeps (S : RStage w) : Prop := ∀ cs ω, S.out cs ω = cs

theorem Keeps.cond {A Y N : RStage w} (hA : Keeps A) (hY : Keeps Y) (hN : Keeps N) :
    Keeps (RStage.cond A Y N) := by
  intro cs ω
  simp only [RStage.cond]
  split <;> simp [hA cs ω, hY _ _, hN _ _]

theorem keeps_constR (v : Bool) : Keeps (constR v : RStage w) := fun _ _ => rfl

theorem keeps_orR : ∀ l : List (RStage w), (∀ S ∈ l, Keeps S) → Keeps (orR l)
  | [], _ => keeps_constR false
  | S :: l, h => (h S (by simp)).cond (keeps_constR true)
      (keeps_orR l fun S' hS' => h S' (by simp [hS']))

theorem keeps_zeroStage (t : Fin w) : Keeps (RStage.ofStage (zeroStage t)) := fun cs _ =>
  zeroStage_out t cs

theorem Keeps.writes {S : RStage w} (h : Keeps S) : Writes u S := fun cs ω => by
  rw [h cs ω]; exact Agree.refl _ cs

variable {d m : ℕ} (Λ : Layout w d m) (F : Shape d m) (κ : Fin d → ℕ)

theorem writes_moreR : Writes (Λ.idx .tmp) (moreR Λ F κ) := by
  unfold moreR rejectR acceptR
  refine Writes.cond (writes_orR _ ?_) (writes_constR _)
    (Writes.cond (writes_norR _ ?_) (writes_constR _) (writes_constR _))
  · intro S hS
    obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 hS
    exact writes_negStage _ _ _
  · intro S hS
    obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 hS
    exact writes_negStage _ _ _

theorem keeps_unreadR : Keeps (unreadR Λ) := by
  unfold unreadR
  refine keeps_orR _ fun S hS => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
  exact (keeps_zeroStage _).cond (keeps_constR _) (keeps_constR _)

end writes

section loopR

theorem Done.mono {R : RStage w} : ∀ {n n' : ℕ} {cs : List (Cell w)} {ω : Cost.Stream},
    Done R n cs ω → n ≤ n' → Done R n' cs ω
  | 0, _, _, _, h, _ => absurd h id
  | n + 1, n' + 1, cs, ω, h, hn => fun hb => Done.mono (h hb) (by omega)
  | _ + 1, 0, _, _, _, hn => absurd hn (by omega)

omit [NeZero w] in
theorem num_eq_zero_iff_mcount {t : Fin w} {cs : List (Cell w)} :
    num t cs = 0 ↔ mcount t cs = 0 := by
  rw [num, sval_eq_zero_iff, mcount, List.count_eq_zero]
  constructor
  · intro h ht; exact absurd (h true ht) (by simp)
  · intro h b hb; cases b
    · rfl
    · exact absurd hb h

variable {d m : ℕ} (Λ : Layout w d m) (F : Shape d m) (κ : Fin d → ℕ)

theorem unreadR_spec (cs : List (Cell w)) (ω : Cost.Stream) :
    (unreadR Λ).bit cs ω = decide (∃ j, num (Λ.idx (.mask j)) cs ≠ 0) ∧
      (unreadR Λ).used cs ω = 0 := by
  have hl : Local (Λ.idx .tmp) cs ω ((List.finRange d).map fun j =>
      RStage.cond (RStage.ofStage (zeroStage (Λ.idx (.mask j)))) (constR false) (constR true)) := by
    intro S hS cs' hcs'
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
    have hk := ((keeps_zeroStage (Λ.idx (.mask j))).cond (keeps_constR false)
      (keeps_constR true)) cs' ω
    refine ⟨by rw [hk]; exact Agree.refl _ _, ?_, ?_⟩
    · show (RStage.cond _ _ _).used cs' ω = 0
      simp only [RStage.cond]
      split <;> rfl
    · simp only [RStage.cond, RStage.ofStage, constR, constStage, zeroStage_bit, zeroStage_out]
      rw [num_congr (hcs'.2 _ (Λ.ne (by simp)))]
  obtain ⟨-, h₂, h₃⟩ := orR_spec _ hl cs (Agree.refl _ cs)
  refine ⟨?_, h₂⟩
  unfold unreadR
  rw [h₃]
  simp only [List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and, RStage.cond,
    RStage.ofStage, constR, constStage, zeroStage_bit, zeroStage_out, decide_eq_decide]
  constructor
  · rintro ⟨j, hj⟩; refine ⟨j, fun h0 => ?_⟩; simp [h0] at hj
  · rintro ⟨j, hj⟩; exact ⟨j, by simp [hj]⟩

theorem roundR_unread (cs : List (Cell w)) (ω : Cost.Stream)
    (h : (roundR Λ F κ).bit cs ω = true) :
    unread Λ ((roundR Λ F κ).out cs ω) < unread Λ cs := by
  set c₁ := (drawRound Λ).out cs ω
  set ω₁ := shiftBits ((drawRound Λ).used cs ω) ω
  have hb : (RStage.cond (moreR Λ F κ) (unreadR Λ) (constR false)).bit c₁ ω₁ = true := h
  have hout : (roundR Λ F κ).out cs ω =
      (RStage.cond (moreR Λ F κ) (unreadR Λ) (constR false)).out c₁ ω₁ := rfl
  simp only [RStage.cond] at hb hout
  split_ifs at hb hout with hm
  · rw [keeps_unreadR] at hout
    rw [(unreadR_spec Λ _ _).1] at hb
    obtain ⟨j₀, hj₀⟩ := of_decide_eq_true hb
    have hag := writes_moreR Λ F κ c₁ ω₁
    have hmc : ∀ j, mcount (Λ.idx (.mask j)) ((roundR Λ F κ).out cs ω) =
        mcount (Λ.idx (.mask j)) c₁ := by
      intro j; rw [hout]; simp only [mcount]; rw [hag.2 _ (Λ.ne (by simp))]
    have hr : ∀ j, mcount (Λ.idx (.mask j)) c₁ + anyM (Λ.idx (.mask j)) cs =
        mcount (Λ.idx (.mask j)) cs := by
      intro j
      have := (rseq_top_mcount Λ (List.finRange d) (List.nodup_finRange d) cs ω).1 j
      simp only [List.mem_finRange, ↓reduceIte] at this
      exact this
    unfold unread
    simp only [hmc]
    apply Finset.sum_lt_sum
    · intro j _; have := hr j; omega
    · refine ⟨j₀, Finset.mem_univ _, ?_⟩
      have h0 : mcount (Λ.idx (.mask j₀)) c₁ ≠ 0 := by
        intro h0
        apply hj₀
        rw [num_congr (hag.2 _ (Λ.ne (by simp)))]
        exact num_eq_zero_iff_mcount.2 h0
      have e := hr j₀
      have : anyM (Λ.idx (.mask j₀)) cs = 1 := anyM_pos (by omega)
      omega
  · exact absurd hb (by simp [constR, RStage.ofStage, constStage])

theorem roundR_done (cs : List (Cell w)) (ω : Cost.Stream) :
    Done (roundR Λ F κ) (unread Λ cs + 1) cs ω := by
  induction h : unread Λ cs using Nat.strong_induction_on generalizing cs ω with
  | _ n ih =>
    intro hb
    have hlt := roundR_unread Λ F κ cs ω hb
    rw [h] at hlt
    exact (ih _ hlt _ _ rfl).mono (by omega)

/-- The round loop. -/
def loopR : RStage w :=
  loop (roundR Λ F κ) (fun cs => unread Λ cs + 1) (fun cs ω _ => roundR_done Λ F κ cs ω)

end loopR

/-! ### One round on the tracks -/

section roundSpec

omit [NeZero w] in
theorem set_replicate_false_append {a : ℕ} (ha : 0 < a) (X : List Bool) (b : Bool) :
    (List.replicate a false ++ X).set (a - 1) b = List.replicate (a - 1) false ++ b :: X := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt ha
  simp only [zero_add, Nat.add_sub_cancel, List.replicate_succ', List.append_assoc,
    List.singleton_append]
  rw [List.set_append_right _ _ (by simp)]
  simp

variable {d m : ℕ} (Λ : Layout w d m)

/-- The fields of `L` before `j` with an unread cell. -/
def cntBefore (a : Fin d → ℕ) : List (Fin d) → Fin d → ℕ
  | [], _ => 0
  | j₀ :: L, j => if j₀ = j then 0 else (if 0 < a j₀ then 1 else 0) + cntBefore a L j

/-- The draw of field `j` in a round. -/
def topS (j : Fin d) : RStage w :=
  topStage (Λ.idx (.mask j)) (Λ.idx (.field j)) (Λ.ne_zero _) (Λ.ne_zero _)

theorem rseq_top_spec (a : Fin d → ℕ) (X : Fin d → List Bool) :
    ∀ (L : List (Fin d)), L.Nodup → ∀ (cs : List (Cell w)) (ω : Cost.Stream),
    (∀ j, a j ≤ cs.length) →
    (∀ j ∈ L, track (Λ.idx (.mask j)) cs =
      List.replicate (a j) true ++ List.replicate (cs.length - a j) false) →
    (∀ j ∈ L, track (Λ.idx (.field j)) cs = List.replicate (a j) false ++ X j) →
    ((rseqList (L.map (topS Λ))).out cs ω).length = cs.length ∧
    (∀ s : Slot d m, (∀ j ∈ L, s ≠ .mask j ∧ s ≠ .field j) →
      track (Λ.idx s) ((rseqList (L.map (topS Λ))).out cs ω) = track (Λ.idx s) cs) ∧
    (∀ j ∈ L, track (Λ.idx (.mask j)) ((rseqList (L.map (topS Λ))).out cs ω) =
      List.replicate (a j - 1) true ++ List.replicate (cs.length - (a j - 1)) false) ∧
    (∀ j ∈ L, track (Λ.idx (.field j)) ((rseqList (L.map (topS Λ))).out cs ω) =
      if a j = 0 then X j else List.replicate (a j - 1) false ++ (ω (cntBefore a L j) :: X j)) ∧
    (rseqList (L.map (topS Λ))).used cs ω = (L.filter fun j => 0 < a j).length
  | [], _, cs, ω, _, _, _ => by
    refine ⟨rfl, fun _ _ => rfl, by simp, by simp, rfl⟩
  | j₀ :: L, hL, cs, ω, ha, hm, hf => by
    simp only [List.nodup_cons] at hL
    have hm₀ := hm j₀ (by simp)
    obtain ⟨t₁, t₂, t₃, t₄, t₅⟩ := topStage_mask (Λ.ne_zero (.field j₀)) (Λ.ne_zero (.mask j₀))
      (Λ.ne (by simp)) (ha j₀) hm₀ ω
    set T := topStage (Λ.idx (.mask j₀)) (Λ.idx (.field j₀)) (Λ.ne_zero _) (Λ.ne_zero _) with hT
    set c₁ := T.out cs ω
    set ω₁ := shiftBits (T.used cs ω) ω
    have hkeep : ∀ j ∈ L, track (Λ.idx (.mask j)) c₁ = track (Λ.idx (.mask j)) cs ∧
        track (Λ.idx (.field j)) c₁ = track (Λ.idx (.field j)) cs := by
      intro j hj
      have hne : j ≠ j₀ := fun h => hL.1 (h ▸ hj)
      exact ⟨t₂ _ (Λ.ne (by simp)) (Λ.ne (by simp [hne])),
        t₂ _ (Λ.ne (by simp [hne])) (Λ.ne (by simp))⟩
    obtain ⟨i₁, i₂, i₃, i₄, i₅⟩ := rseq_top_spec a X L hL.2 c₁ ω₁ (fun j => t₁ ▸ ha j)
      (fun j hj => by rw [(hkeep j hj).1, hm j (by simp [hj]), t₁])
      (fun j hj => by rw [(hkeep j hj).2, hf j (by simp [hj])])
    have hout : (rseqList ((j₀ :: L).map (topS Λ))).out cs ω =
        (rseqList (L.map (topS Λ))).out c₁ ω₁ := rfl
    have hused : (rseqList ((j₀ :: L).map (topS Λ))).used cs ω =
        T.used cs ω + (rseqList (L.map (topS Λ))).used c₁ ω₁ := rfl
    have hu₀ : T.used cs ω = if 0 < a j₀ then 1 else 0 := by
      rw [t₅]; split_ifs <;> omega
    refine ⟨by rw [hout, i₁, t₁], fun s hs => ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
    · rw [hout, i₂ s (fun j hj => hs j (by simp [hj]))]
      obtain ⟨h₁, h₂⟩ := hs j₀ (by simp)
      exact t₂ _ (Λ.ne h₂) (Λ.ne h₁)
    · rw [hout]
      rcases List.mem_cons.1 hj with rfl | hj
      · rw [i₂ _ (fun j' hj' => ⟨by simp; rintro rfl; exact hL.1 hj', by simp⟩), t₃]
      · rw [i₃ j hj, t₁]
    · rw [hout]
      rcases List.mem_cons.1 hj with rfl | hj
      · rw [i₂ _ (fun j' hj' => ⟨by simp, by simp; rintro rfl; exact hL.1 hj'⟩), t₄,
          hf j (by simp)]
        simp only [cntBefore, ↓reduceIte]
        split_ifs with h0
        · simp [h0]
        · exact set_replicate_false_append (Nat.pos_of_ne_zero h0) _ _
      · have hne : j₀ ≠ j := fun h => hL.1 (h ▸ hj)
        rw [i₄ j hj]
        simp only [cntBefore, hne, ↓reduceIte, ω₁, shiftBits, hu₀]
    · rw [hused, i₅, hu₀, List.filter_cons]
      by_cases h0 : 0 < a j₀ <;> simp [h0, Nat.add_comm]

end roundSpec

/-! ### The round invariant -/

section roundInv

open Padding Prefix

variable {d m : ℕ} (Λ : Layout w d m)

theorem cntBefore_eq (a : Fin d → ℕ) {j : Fin d} :
    ∀ L : List (Fin d), L.Pairwise (· < ·) → j ∈ L →
      cntBefore a L j = (L.filter fun j' => decide (j' < j ∧ 0 < a j')).length
  | [], _, h => absurd h (by simp)
  | j₀ :: L, hL, hj => by
    simp only [List.pairwise_cons] at hL
    simp only [cntBefore, List.filter_cons]
    by_cases h : j₀ = j
    · subst h
      have : L.filter (fun j' => decide (j' < j₀ ∧ 0 < a j')) = [] :=
        List.filter_eq_nil_iff.2 fun x hx => by
          have := hL.1 x hx; simp; intro h; exact absurd h (not_lt.2 this.le)
      simp only [Bool.decide_and] at this
      simp [this]
    · have hj' : j ∈ L := by simpa [Ne.symm h] using hj
      have hlt : j₀ < j := hL.1 j hj'
      rw [cntBefore_eq a L hL.2 hj']
      by_cases h0 : 0 < a j₀ <;> simp [h, hlt, h0, Nat.add_comm]

theorem card_filter_univ_eq (p : Fin d → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ((List.finRange d).filter fun j => decide (p j)).length := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange d).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  simp

theorem cntBefore_finRange (a : Fin d → ℕ) (j : Fin d) :
    cntBefore a (List.finRange d) j =
      (Finset.univ.filter fun j' : Fin d => j' < j ∧ 0 < a j').card := by
  rw [cntBefore_eq a _ (List.pairwise_lt_finRange d) (List.mem_finRange j), card_filter_univ_eq]

variable (k : Fin d → ℕ) (v : ℕ → Bool)

/-- The bits of field `j` in round order, most significant first. -/
def roundBits (j : Fin d) : List Bool := List.ofFn fun s : Fin (k j) => v (slot k j s)

/-- The mask and field tracks after `t` rounds. -/
def FieldsAt (t : ℕ) (cs : List (Cell w)) : Prop :=
  (∀ j, track (Λ.idx (.mask j)) cs =
    List.replicate (k j - t) true ++ List.replicate (cs.length - (k j - t)) false) ∧
  ∀ j, track (Λ.idx (.field j)) cs = List.replicate (k j - t) false ++
    ((roundBits k v j).take t).reverse ++ List.replicate (cs.length - k j) false

theorem drawRound_spec {t : ℕ} {cs : List (Cell w)} (hk : ∀ j, k j < cs.length)
    (h : FieldsAt Λ k v t cs) :
    let ω := shiftBits (readLen k t) v
    ((drawRound Λ).out cs ω).length = cs.length ∧
    (∀ s : Slot d m, (∀ j, s ≠ .mask j ∧ s ≠ .field j) →
      track (Λ.idx s) ((drawRound Λ).out cs ω) = track (Λ.idx s) cs) ∧
    FieldsAt Λ k v (t + 1) ((drawRound Λ).out cs ω) ∧
    readLen k t + (drawRound Λ).used cs ω = readLen k (t + 1) := by
  intro ω
  have hd : drawRound Λ = rseqList ((List.finRange d).map (topS Λ)) := rfl
  obtain ⟨i₁, i₂, i₃, i₄, i₅⟩ := rseq_top_spec Λ (fun j => k j - t)
    (fun j => ((roundBits k v j).take t).reverse ++ List.replicate (cs.length - k j) false)
    (List.finRange d) (List.nodup_finRange d) cs ω (fun j => by have := hk j; omega)
    (fun j _ => h.1 j) (fun j _ => by rw [h.2 j, List.append_assoc])
  rw [hd]
  refine ⟨i₁, fun s hs => i₂ s fun j _ => hs j, ⟨fun j => ?_, fun j => ?_⟩, ?_⟩
  · rw [i₃ j (List.mem_finRange j), i₁]
    congr 2
  · rw [i₄ j (List.mem_finRange j), i₁]
    have hlen : (roundBits k v j).length = k j := by simp [roundBits]
    split_ifs with h0
    · have : k j - (t + 1) = 0 := by omega
      rw [this, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      simp
    · have ht : t < k j := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
      simp only [Option.toList_some, List.reverse_append, List.reverse_singleton,
        List.append_assoc, List.cons_append]
      have e1 : k j - t - 1 = k j - (t + 1) := by omega
      rw [e1]
      congr 2
      simp only [roundBits, List.getElem_ofFn, ω, shiftBits]
      rw [cntBefore_finRange, slot_val k j ⟨t, ht⟩]
      simp only [Nat.sub_pos_iff_lt]
  · rw [i₅, readLen_eq, readLen_eq, ← card_filter_univ_eq (fun j => 0 < k j - t),
      Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h0 <;> omega

omit [NeZero w] in
theorem bitsVal_replicate_false (a : ℕ) : bitsVal (List.replicate a false) = 0 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [List.replicate_succ', bitsVal_append, ih]; rfl

omit [NeZero w] in
theorem uval_replicate_true (a : ℕ) : uval (List.replicate a true) = 2 ^ a - 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [List.replicate_succ, uval_cons, ih]
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    simp only [Bool.toNat_true, pow_succ]; omega

/-- The prefix values of the fields read in round order. -/
def wordOf : Fin d → ℕ := fieldsOf k fun c => v c

theorem roundBits_length (j : Fin d) : (roundBits k v j).length = k j := by simp [roundBits]

theorem ofBits_take_roundBits (t : ℕ) (j : Fin d) :
    ofBits ((roundBits k v j).take t) = pre k (wordOf k v) t j := by
  rw [ofBits_eq_bitsVal, bitsVal_take, roundBits_length, pre, wordOf, fieldsOf, ofBits_eq_bitsVal]
  rfl

theorem num_field_of {t : ℕ} {cs : List (Cell w)} (hk : ∀ j, k j < cs.length)
    (h : FieldsAt Λ k v t cs) (j : Fin d) :
    num (Λ.idx (.field j)) cs = pre k (wordOf k v) t j * 2 ^ (k j - t) := by
  rw [num, h.2 j]
  have e : List.replicate (k j - t) false ++ ((roundBits k v j).take t).reverse =
      ((roundBits k v j).take t ++ List.replicate (k j - t) false).reverse := by simp
  rw [e, sval_field _ (by have := hk j; omega), ofBits_eq_bitsVal, bitsVal_append,
    bitsVal_replicate_false, ← ofBits_eq_bitsVal, ofBits_take_roundBits]
  simp

theorem num_mask_of {t : ℕ} {cs : List (Cell w)} (hk : ∀ j, k j < cs.length)
    (h : FieldsAt Λ k v t cs) (j : Fin d) :
    num (Λ.idx (.mask j)) cs = 2 ^ (k j - t) - 1 := by
  rw [num, h.1 j]
  obtain ⟨r, hr⟩ : ∃ r, cs.length - (k j - t) = r + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
    (by have := hk j; omega)).symm⟩
  rw [hr, sval, uval_append_replicate_false, uval_replicate_true]
  simp only [List.replicate_succ', ← List.append_assoc, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, Option.getD_some, Bool.toNat_false, Nat.cast_zero]
  have : 1 ≤ 2 ^ (k j - t) := Nat.one_le_two_pow
  push_cast [this]; ring

end roundInv

/-! ### The tests on the tracks -/

section testSpec

open Padding Prefix

omit [NeZero w] in
theorem sum_unit_mul (t : Fin w) (g : Fin w → ℤ) : ∑ x, unit t x * g x = g t := by
  rw [Finset.sum_eq_single t (fun b _ hb => by simp [unit, hb]) (by simp)]
  simp [unit]

omit [NeZero w] in
theorem sum_sum_unit_mul {ι : Type*} [Fintype ι] (f : ι → ℤ) (s : ι → Fin w) (g : Fin w → ℤ) :
    ∑ x, (∑ j, f j * unit (s j) x) * g x = ∑ j, f j * g (s j) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, sum_unit_mul]

variable {d m : ℕ} (Λ : Layout w d m) (F : Shape d m) (κ : Fin d → ℕ)

/-- The thresholds read from the tape. -/
def thrOf (cs : List (Cell w)) (ρ : Fin (d + m)) : ℤ :=
  thrConst F κ ρ + ∑ x, thrCoef Λ ρ x * num x cs

theorem affVal_minCoef (cs : List (Cell w)) (ρ : Fin (d + m)) :
    affVal (minCoef Λ F ρ) (thrConst F κ ρ) cs = thrOf Λ F κ cs ρ -
      ∑ j, rowA F ρ j * num (Λ.idx (.field j)) cs -
      ∑ j, (if 0 < rowA F ρ j then 0 else rowA F ρ j) * num (Λ.idx (.mask j)) cs := by
  unfold affVal minCoef thrOf
  simp only [sub_mul, Finset.sum_sub_distrib, sum_sum_unit_mul]
  ring

theorem affVal_maxCoef (cs : List (Cell w)) (ρ : Fin (d + m)) :
    affVal (maxCoef Λ F ρ) (thrConst F κ ρ) cs = thrOf Λ F κ cs ρ -
      ∑ j, rowA F ρ j * num (Λ.idx (.field j)) cs -
      ∑ j, (if 0 < rowA F ρ j then rowA F ρ j else 0) * num (Λ.idx (.mask j)) cs := by
  unfold affVal maxCoef thrOf
  simp only [sub_mul, Finset.sum_sub_distrib, sum_sum_unit_mul]
  ring

variable (k : Fin d → ℕ) (v : ℕ → Bool)

theorem hi_lt_two_pow (t : ℕ) (j : Fin d) :
    hi (pre k (wordOf k v) t) (Prefix.rest k t) j < 2 ^ k j := by
  have hW : wordOf k v j < 2 ^ k j := by
    have := fieldsOf_mem_words k (fun c => v c)
    exact Boundary.mem_words.1 this j
  unfold hi pre Prefix.rest
  have hp : 0 < 2 ^ (k j - t) := by positivity
  have h1 : wordOf k v j / 2 ^ (k j - t) < 2 ^ (k j - (k j - t)) := by
    rw [Nat.div_lt_iff_lt_mul hp, ← pow_add, Nat.sub_add_cancel (Nat.sub_le _ _)]; exact hW
  have h2 : (wordOf k v j / 2 ^ (k j - t) + 1) * 2 ^ (k j - t) ≤ 2 ^ k j := by
    calc _ ≤ 2 ^ (k j - (k j - t)) * 2 ^ (k j - t) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ k j := by rw [← pow_add, Nat.sub_add_cancel (Nat.sub_le _ _)]
  omega

theorem rowMin_of {t : ℕ} {cs : List (Cell w)} (hk : ∀ j, k j < cs.length)
    (h : FieldsAt Λ k v t cs) (ρ : Fin (d + m)) :
    affVal (minCoef Λ F ρ) (thrConst F κ ρ) cs =
      thrOf Λ F κ cs ρ - rowMin (rowA F ρ) (pre k (wordOf k v) t) (Prefix.rest k t) := by
  rw [affVal_minCoef, sub_sub, rowMin, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [num_field_of Λ k v hk h, num_mask_of Λ k v hk h]
  have : 1 ≤ 2 ^ (k j - t) := Nat.one_le_two_pow
  have h2 : 1 ≤ (pre k (wordOf k v) t j + 1) * 2 ^ (k j - t) :=
    le_trans this (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  unfold hi lo Prefix.rest
  split_ifs <;> push_cast [h2, this] <;> ring

theorem rowMax_of {t : ℕ} {cs : List (Cell w)} (hk : ∀ j, k j < cs.length)
    (h : FieldsAt Λ k v t cs) (ρ : Fin (d + m)) :
    affVal (maxCoef Λ F ρ) (thrConst F κ ρ) cs =
      thrOf Λ F κ cs ρ - rowMax (rowA F ρ) (pre k (wordOf k v) t) (Prefix.rest k t) := by
  rw [affVal_maxCoef, sub_sub, rowMax, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [num_field_of Λ k v hk h, num_mask_of Λ k v hk h]
  have : 1 ≤ 2 ^ (k j - t) := Nat.one_le_two_pow
  have h2 : 1 ≤ (pre k (wordOf k v) t j + 1) * 2 ^ (k j - t) :=
    le_trans this (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  unfold hi lo Prefix.rest
  split_ifs <;> push_cast [h2, this] <;> ring

omit [NeZero w] in
theorem affVal_agree {coef : Fin w → ℤ} {e : ℤ} {u : Fin w} (hu : coef u = 0)
    {cs cs' : List (Cell w)} (h : Agree u cs cs') : affVal coef e cs' = affVal coef e cs := by
  unfold affVal
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = u
  · subst hx; simp [hu]
  · rw [num_congr (h.2 x hx)]

theorem minCoef_tmp (ρ : Fin (d + m)) : minCoef Λ F ρ (Λ.idx .tmp) = 0 := by
  have hu : ∀ s : Slot d m, s ≠ .tmp → unit (Λ.idx s) (Λ.idx .tmp) = 0 := fun s hs => by
    simp [unit, Λ.inj.ne (Ne.symm hs)]
  have ht : thrCoef Λ ρ (Λ.idx .tmp) = 0 := by
    unfold thrCoef
    refine Fin.addCases (fun j => ?_) (fun i => ?_) ρ
    · simp only [Fin.append_left]; exact hu _ (by simp)
    · simp only [Fin.append_right]; exact hu _ (by simp)
  simp [minCoef, ht, hu _ (show Slot.field _ ≠ Slot.tmp by simp),
    hu _ (show Slot.mask _ ≠ Slot.tmp by simp)]

theorem maxCoef_tmp (ρ : Fin (d + m)) : maxCoef Λ F ρ (Λ.idx .tmp) = 0 := by
  have hu : ∀ s : Slot d m, s ≠ .tmp → unit (Λ.idx s) (Λ.idx .tmp) = 0 := fun s hs => by
    simp [unit, Λ.inj.ne (Ne.symm hs)]
  have ht : thrCoef Λ ρ (Λ.idx .tmp) = 0 := by
    unfold thrCoef
    refine Fin.addCases (fun j => ?_) (fun i => ?_) ρ
    · simp only [Fin.append_left]; exact hu _ (by simp)
    · simp only [Fin.append_right]; exact hu _ (by simp)
  simp [maxCoef, ht, hu _ (show Slot.field _ ≠ Slot.tmp by simp),
    hu _ (show Slot.mask _ ≠ Slot.tmp by simp)]

theorem negStage_bit_agree (coef : Fin w → ℤ) (e : ℤ) {u : Fin w} (hu : u ≠ 0)
    (hc : coef u = 0) {cs cs' : List (Cell w)} (h : Agree u cs cs') (hcs : cs ≠ [])
    (hR : InRange cs.length (affVal coef e cs)) :
    (negStage coef e u hu).bit cs' = decide (affVal coef e cs < 0) := by
  have hcs' : cs' ≠ [] := fun h' => hcs (List.length_eq_zero_iff.1 (by rw [← h.1, h']; rfl))
  rw [negStage_bit coef e hu hcs' (by rw [h.1, affVal_agree hc h]; exact hR), affVal_agree hc h]

/-- Room for the tests: the thresholds and the extrema of the rows fit. -/
def Room (k : Fin d → ℕ) (cs : List (Cell w)) : Prop :=
  ∀ ρ, |thrOf Λ F κ cs ρ| + ∑ j, |rowA F ρ j| * 2 ^ k j < 2 ^ (cs.length - 1)

theorem abs_rowMin_le (a : Fin d → ℤ) (u l : Fin d → ℕ) (k : Fin d → ℕ)
    (hk : ∀ j, hi u l j < 2 ^ k j) : |rowMin a u l| ≤ ∑ j, |a j| * 2 ^ k j := by
  unfold rowMin
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 := lo_le_hi u l j
  have h2 := hk j
  have hlo : ((lo u l j : ℕ) : ℤ) ≤ 2 ^ k j := by exact_mod_cast (h1.trans h2.le)
  have hhi : ((hi u l j : ℕ) : ℤ) ≤ 2 ^ k j := by exact_mod_cast h2.le
  split_ifs
  · rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left hlo (abs_nonneg _)
  · rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left hhi (abs_nonneg _)

theorem abs_rowMax_le (a : Fin d → ℤ) (u l : Fin d → ℕ) (k : Fin d → ℕ)
    (hk : ∀ j, hi u l j < 2 ^ k j) : |rowMax a u l| ≤ ∑ j, |a j| * 2 ^ k j := by
  unfold rowMax
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 := lo_le_hi u l j
  have h2 := hk j
  have hlo : ((lo u l j : ℕ) : ℤ) ≤ 2 ^ k j := by exact_mod_cast (h1.trans h2.le)
  have hhi : ((hi u l j : ℕ) : ℤ) ≤ 2 ^ k j := by exact_mod_cast h2.le
  split_ifs
  · rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left hhi (abs_nonneg _)
  · rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left hlo (abs_nonneg _)

theorem inRange_sub {n : ℕ} {x y B : ℤ} (hy : |y| ≤ B) (h : |x| + B < 2 ^ (n - 1)) :
    InRange n (x - y) := by
  have := abs_sub x y
  constructor <;> [skip; skip] <;>
    · have h1 := abs_le.1 (show |x - y| ≤ |x| + B by linarith)
      linarith [h1.1, h1.2]

variable (k : Fin d → ℕ) (v : ℕ → Bool)

/-- The tests after `t` rounds give the verdict of the step on the prefixes. -/
theorem moreR_spec {t : ℕ} {cs : List (Cell w)} (hcs : cs ≠ []) (hk : ∀ j, k j < cs.length)
    (h : FieldsAt Λ k v t cs) (hR : Room Λ F κ k cs) (ω : Cost.Stream) :
    Agree (Λ.idx .tmp) cs ((moreR Λ F κ).out cs ω) ∧ (moreR Λ F κ).used cs ω = 0 ∧
    (rejectR Λ F κ).bit cs ω = decide (step (rowA F) (thrOf Λ F κ cs) (pre k (wordOf k v) t)
      (Prefix.rest k t) = .reject) ∧
    (moreR Λ F κ).bit cs ω = decide (step (rowA F) (thrOf Λ F κ cs) (pre k (wordOf k v) t)
      (Prefix.rest k t) = .more) := by
  have hhi := hi_lt_two_pow k v t
  have hmin : ∀ ρ, InRange cs.length (affVal (minCoef Λ F ρ) (thrConst F κ ρ) cs) := fun ρ => by
    rw [rowMin_of Λ F κ k v hk h]
    exact inRange_sub (abs_rowMin_le _ _ _ k hhi) (hR ρ)
  have hmax : ∀ ρ, InRange cs.length (affVal (maxCoef Λ F ρ) (thrConst F κ ρ) cs) := fun ρ => by
    rw [rowMax_of Λ F κ k v hk h]
    exact inRange_sub (abs_rowMax_le _ _ _ k hhi) (hR ρ)
  have lrej : Local (Λ.idx .tmp) cs ω ((List.finRange (d + m)).map (rejR Λ F κ)) := by
    intro S hS cs' hc
    obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 hS
    refine ⟨writes_negStage _ _ _ cs' ω, rfl, ?_⟩
    show (negStage _ _ _ _).bit cs' = (negStage _ _ _ _).bit cs
    rw [negStage_bit_agree _ _ _ (minCoef_tmp Λ F ρ) hc hcs (hmin ρ),
      negStage_bit_agree _ _ _ (minCoef_tmp Λ F ρ) (Agree.refl _ cs) hcs (hmin ρ)]
  have lacc : Local (Λ.idx .tmp) cs ω ((List.finRange (d + m)).map (failR Λ F κ)) := by
    intro S hS cs' hc
    obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 hS
    refine ⟨writes_negStage _ _ _ cs' ω, rfl, ?_⟩
    show (negStage _ _ _ _).bit cs' = (negStage _ _ _ _).bit cs
    rw [negStage_bit_agree _ _ _ (maxCoef_tmp Λ F ρ) hc hcs (hmax ρ),
      negStage_bit_agree _ _ _ (maxCoef_tmp Λ F ρ) (Agree.refl _ cs) hcs (hmax ρ)]
  have hrb : ∀ ρ, (rejR Λ F κ ρ).bit cs ω =
      decide (thrOf Λ F κ cs ρ < rowMin (rowA F ρ) (pre k (wordOf k v) t) (Prefix.rest k t)) :=
    fun ρ => by
      show (negStage _ _ _ _).bit cs = _
      rw [negStage_bit _ _ _ hcs (hmin ρ), rowMin_of Λ F κ k v hk h]
      simp
  have hab : ∀ ρ, (failR Λ F κ ρ).bit cs ω =
      decide (thrOf Λ F κ cs ρ < rowMax (rowA F ρ) (pre k (wordOf k v) t) (Prefix.rest k t)) :=
    fun ρ => by
      show (negStage _ _ _ _).bit cs = _
      rw [negStage_bit _ _ _ hcs (hmax ρ), rowMax_of Λ F κ k v hk h]
      simp
  obtain ⟨r₁, r₂, r₃⟩ := orR_spec _ lrej cs (Agree.refl _ cs)
  have hrej : (rejectR Λ F κ).bit cs ω = decide (∃ ρ, thrOf Λ F κ cs ρ <
      rowMin (rowA F ρ) (pre k (wordOf k v) t) (Prefix.rest k t)) := by
    unfold rejectR; rw [r₃]; simp [hrb]
  have ha₁ : Agree (Λ.idx .tmp) cs ((rejectR Λ F κ).out cs ω) := r₁
  obtain ⟨a₁, a₂, a₃⟩ := norR_spec _ lacc _ ha₁
  have hacc : (acceptR Λ F κ).bit ((rejectR Λ F κ).out cs ω) ω = decide (∀ ρ, rowMax (rowA F ρ)
      (pre k (wordOf k v) t) (Prefix.rest k t) ≤ thrOf Λ F κ cs ρ) := by
    unfold acceptR; rw [a₃]; simp [hab]
  have hu₁ : (rejectR Λ F κ).used cs ω = 0 := r₂
  have hu₂ : (acceptR Λ F κ).used ((rejectR Λ F κ).out cs ω) ω = 0 := a₂
  have ho₂ : Agree (Λ.idx .tmp) ((rejectR Λ F κ).out cs ω)
      ((acceptR Λ F κ).out ((rejectR Λ F κ).out cs ω) ω) := a₁
  have eo : (moreR Λ F κ).out cs ω = if (rejectR Λ F κ).bit cs ω then (rejectR Λ F κ).out cs ω
      else (acceptR Λ F κ).out ((rejectR Λ F κ).out cs ω) ω := by
    simp only [moreR, RStage.cond, hu₁, shiftBits_zero_eq, constR, RStage.ofStage,
      constStage]
    split_ifs <;> rfl
  have eu : (moreR Λ F κ).used cs ω = 0 := by
    simp only [moreR, RStage.cond, hu₁, hu₂, shiftBits_zero_eq, constR, RStage.ofStage]
    split_ifs <;> rfl
  have eb : (moreR Λ F κ).bit cs ω = (!(rejectR Λ F κ).bit cs ω &&
      !(acceptR Λ F κ).bit ((rejectR Λ F κ).out cs ω) ω) := by
    simp only [moreR, RStage.cond, hu₁, shiftBits_zero_eq, constR, RStage.ofStage,
      constStage]
    split_ifs <;> simp_all
  refine ⟨?_, eu, ?_, ?_⟩
  · rw [eo]; split_ifs
    · exact ha₁
    · exact ha₁.trans ho₂
  · rw [hrej, step]; split_ifs <;> simp_all
  · rw [eb, hrej, hacc, step]
    split_ifs <;> simp_all

end testSpec


/-! ### The loop against an invariant -/

section loopSpec

/-- A loop whose body moves an invariant from `t` to `t + 1`, reading the stream from position
`pos t`, and returns `true` exactly while `t + 1 < r`, stops in the state `r`. -/
theorem loopRun_spec (R : RStage w) (P : ℕ → List (Cell w) → Prop) (pos : ℕ → ℕ) (v : ℕ → Bool)
    (r T : ℕ)
    (hstep : ∀ t cs, t < r → P t cs →
      P (t + 1) (R.out cs (shiftBits (pos t) v)) ∧
      pos t + R.used cs (shiftBits (pos t) v) = pos (t + 1) ∧
      R.bit cs (shiftBits (pos t) v) = decide (t + 1 < r) ∧
      R.time cs (shiftBits (pos t) v) ≤ T) :
    ∀ n t cs, Done R n cs (shiftBits (pos t) v) → P t cs → t < r →
      P r (loopRun R n cs (shiftBits (pos t) v)).1 ∧
      pos t + (loopRun R n cs (shiftBits (pos t) v)).2.1 = pos r ∧
      (loopRun R n cs (shiftBits (pos t) v)).2.2 ≤ (r - t) * (T + 4)
  | 0, _, _, hd, _, _ => absurd hd id
  | n + 1, t, cs, hd, hP, ht => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hstep t cs ht hP
    simp only [loopRun, h₃]
    by_cases hr : t + 1 < r
    · simp only [hr, decide_true, ↓reduceIte]
      have e : shiftBits (R.used cs (shiftBits (pos t) v)) (shiftBits (pos t) v) =
          shiftBits (pos (t + 1)) v := by rw [Trial.shiftBits_shiftBits, h₂]
      have hd' : Done R n (R.out cs (shiftBits (pos t) v)) (shiftBits (pos (t + 1)) v) := by
        rw [← e]; exact hd (by rw [h₃]; simp [hr])
      obtain ⟨g₁, g₂, g₃⟩ := loopRun_spec R P pos v r T hstep n (t + 1) _ hd' h₁ hr
      rw [e]
      refine ⟨g₁, by omega, ?_⟩
      have : r - t = (r - (t + 1)) + 1 := by omega
      rw [this]; nlinarith
    · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte]
      have : t + 1 = r := by omega
      subst this
      refine ⟨h₁, h₂, ?_⟩
      simp only [Nat.add_sub_cancel_left, one_mul]; omega

end loopSpec

/-! ### One round of the program -/

section roundStep

open Padding Prefix

variable {d m : ℕ} (Λ : Layout w d m) (F : Shape d m) (κ : Fin d → ℕ)

theorem thrOf_eq (cs : List (Cell w)) (ρ : Fin (d + m)) :
    thrOf Λ F κ cs ρ = thrConst F κ ρ +
      Fin.append (fun j => num (Λ.idx (.dec j)) cs) (fun i => num (Λ.idx (.off i)) cs) ρ := by
  unfold thrOf thrCoef
  congr 1
  refine Fin.addCases (fun j => ?_) (fun i => ?_) ρ
  · simp only [Fin.append_left, sum_unit_mul]
  · simp only [Fin.append_right, sum_unit_mul]

theorem thrOf_congr {cs cs' : List (Cell w)} (hd : ∀ j, track (Λ.idx (.dec j)) cs' =
    track (Λ.idx (.dec j)) cs) (ho : ∀ i, track (Λ.idx (.off i)) cs' = track (Λ.idx (.off i)) cs) :
    thrOf Λ F κ cs' = thrOf Λ F κ cs := by
  funext ρ
  rw [thrOf_eq, thrOf_eq]
  simp only [num_congr (hd _), num_congr (ho _)]

variable (k : Fin d → ℕ) (v : ℕ → Bool)

/-- The state after `t` rounds, relative to the prepared tape `cs₀`. -/
def PairInv (cs₀ : List (Cell w)) (t : ℕ) (cs : List (Cell w)) : Prop :=
  cs.length = cs₀.length ∧ FieldsAt Λ k v t cs ∧
  ∀ s : Slot d m, (∀ j, s ≠ .mask j ∧ s ≠ .field j) → s ≠ .tmp →
    track (Λ.idx s) cs = track (Λ.idx s) cs₀

theorem PairInv.thrOf {cs₀ cs : List (Cell w)} {t : ℕ} (h : PairInv Λ k v cs₀ t cs) :
    thrOf Λ F κ cs = thrOf Λ F κ cs₀ :=
  thrOf_congr Λ F κ (fun j => h.2.2 _ (fun _ => by simp) (by simp))
    (fun i => h.2.2 _ (fun _ => by simp) (by simp))

theorem PairInv.room {cs₀ cs : List (Cell w)} {t : ℕ} (h : PairInv Λ k v cs₀ t cs)
    (hR : Room Λ F κ k cs₀) : Room Λ F κ k cs := by
  intro ρ; rw [h.thrOf, h.1]; exact hR ρ

theorem FieldsAt.agree {t : ℕ} {cs cs' : List (Cell w)} (h : FieldsAt Λ k v t cs)
    (ha : Agree (Λ.idx .tmp) cs cs') : FieldsAt Λ k v t cs' := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rw [ha.2 _ (Λ.ne (by simp)), ha.1]; exact h.1 j
  · rw [ha.2 _ (Λ.ne (by simp)), ha.1]; exact h.2 j

theorem PairInv.agree {cs₀ cs cs' : List (Cell w)} {t : ℕ} (h : PairInv Λ k v cs₀ t cs)
    (ha : Agree (Λ.idx .tmp) cs cs') : PairInv Λ k v cs₀ t cs' :=
  ⟨ha.1.trans h.1, h.2.1.agree Λ k v ha, fun s hs ht => (ha.2 _ (Λ.ne ht)).trans (h.2.2 s hs ht)⟩

/-- The deciding round of the box on the prepared tape. -/
def rnd (cs₀ : List (Cell w)) : ℕ := decisionRound (rowA F) (thrOf Λ F κ cs₀) k (wordOf k v)

theorem roundR_step {cs₀ : List (Cell w)} (hcs : cs₀ ≠ []) (hk : ∀ j, k j < cs₀.length)
    (hR : Room Λ F κ k cs₀) {t : ℕ} {cs : List (Cell w)} (ht : t < rnd Λ F κ k v cs₀)
    (hP : PairInv Λ k v cs₀ t cs) :
    PairInv Λ k v cs₀ (t + 1) ((roundR Λ F κ).out cs (shiftBits (readLen k t) v)) ∧
    readLen k t + (roundR Λ F κ).used cs (shiftBits (readLen k t) v) = readLen k (t + 1) ∧
    (roundR Λ F κ).bit cs (shiftBits (readLen k t) v) = decide (t + 1 < rnd Λ F κ k v cs₀) := by
  set ω := shiftBits (readLen k t) v
  have hk' : ∀ j, k j < cs.length := fun j => hP.1 ▸ hk j
  obtain ⟨d₁, d₂, d₃, d₄⟩ := drawRound_spec Λ k v hk' hP.2.1
  set c₁ := (drawRound Λ).out cs ω
  set ω₁ := shiftBits ((drawRound Λ).used cs ω) ω
  have hP₁ : PairInv Λ k v cs₀ (t + 1) c₁ :=
    ⟨d₁.trans hP.1, d₃, fun s hs ht => (d₂ s hs).trans (hP.2.2 s hs ht)⟩
  have hc₁ : c₁ ≠ [] := fun h => hcs (List.length_eq_zero_iff.1 (by rw [← hP₁.1, h]; rfl))
  have hk₁ : ∀ j, k j < c₁.length := fun j => hP₁.1 ▸ hk j
  obtain ⟨m₁, m₂, -, m₄⟩ := moreR_spec Λ F κ k v hc₁ hk₁ hP₁.2.1 (hP₁.room Λ F κ k v hR) ω₁
  rw [hP₁.thrOf Λ F κ k v] at m₄
  have hmore : (moreR Λ F κ).bit c₁ ω₁ = decide (t + 1 < rnd Λ F κ k v cs₀) := by
    rw [m₄]
    congr 1
    apply propext
    constructor
    · intro he
      by_contra hn
      have : t + 1 = rnd Λ F κ k v cs₀ := by omega
      exact outcome_ne_more (rowA F) (thrOf Λ F κ cs₀) k (wordOf k v) (by
        unfold outcome; rw [← rnd, ← this]; exact he)
    · intro hlt
      exact round_eq_more_of_lt hlt
  have hc₂ := hP₁.agree Λ k v m₁
  set c₂ := (moreR Λ F κ).out c₁ ω₁
  have hunread : (unreadR Λ).bit c₂ (shiftBits ((moreR Λ F κ).used c₁ ω₁) ω₁) = true ∨
      (moreR Λ F κ).bit c₁ ω₁ = false := by
    rcases Bool.eq_false_or_eq_true ((moreR Λ F κ).bit c₁ ω₁) with hb | hb
    · left
      rw [(unreadR_spec Λ _ _).1]
      rw [hmore] at hb
      have hlt := of_decide_eq_true hb
      have hml : t + 1 < maxLen k := lt_of_lt_of_le hlt (decisionRound_le_maxLen _ _ _ _)
      obtain ⟨j, hj⟩ : ∃ j, t + 1 < k j := by
        by_contra hn
        push Not at hn
        exact absurd hml (not_lt.2 (Finset.sup_le fun j _ => hn j))
      refine decide_eq_true ⟨j, ?_⟩
      rw [num_mask_of Λ k v (fun j => hc₂.1 ▸ hk j) hc₂.2.1]
      have : (2 : ℤ) ≤ 2 ^ (k j - (t + 1)) := by
        calc (2 : ℤ) = 2 ^ 1 := rfl
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
      omega
    · right; exact hb
  have hout : (roundR Λ F κ).out cs ω = c₂ := by
    show (RStage.cond (moreR Λ F κ) (unreadR Λ) (constR false)).out c₁ ω₁ = c₂
    have hku := keeps_unreadR Λ c₂ (shiftBits ((moreR Λ F κ).used c₁ ω₁) ω₁)
    simp only [RStage.cond, constR, RStage.ofStage, constStage]
    split_ifs
    · exact hku
    · rfl
  have hused : (roundR Λ F κ).used cs ω = (drawRound Λ).used cs ω := by
    show (drawRound Λ).used cs ω + (RStage.cond (moreR Λ F κ) (unreadR Λ) (constR false)).used
      c₁ ω₁ = _
    simp only [RStage.cond, m₂, (unreadR_spec Λ _ _).2, constR, RStage.ofStage]
    split_ifs <;> rfl
  have hbit : (roundR Λ F κ).bit cs ω = (moreR Λ F κ).bit c₁ ω₁ := by
    show (RStage.cond (moreR Λ F κ) (unreadR Λ) (constR false)).bit c₁ ω₁ = _
    simp only [RStage.cond, constR, RStage.ofStage, constStage]
    rcases hunread with hu | hu
    · split_ifs with hb
      · rw [hb]; exact hu
      · simp_all
    · simp [hu]
  refine ⟨by rw [hout]; exact hc₂, by rw [hused]; exact d₄, by rw [hbit, hmore]⟩

end roundStep

/-! ### The preparation -/

section prepSpec

variable {d m : ℕ} (Λ : Layout w d m) (F : Shape d m) (κ : Fin d → ℕ)

/-- The last value `(wⱼ - 1 - κⱼ) / D` of the side of field `j`. -/
def lastOf (wj : ℕ) (j : Fin d) : ℕ := (wj - 1 - κ j) / F.den

theorem prepK_spec (j : Fin d) {cs : List (Cell w)} (hne : cs ≠ []) {wj : ℕ}
    (hw : num (Λ.idx (.wid j)) cs = wj) (hκ : κ j < wj) (hR : (wj : ℤ) < 2 ^ (cs.length - 1)) :
    ((prepK Λ F κ j).out cs).length = cs.length ∧
      (∀ i, i ≠ Λ.idx .tmp → i ≠ Λ.idx (.dec j) → i ≠ Λ.idx (.mask j) →
        i ≠ Λ.idx (.field j) → track i ((prepK Λ F κ j).out cs) = track i cs) ∧
      num (Λ.idx (.dec j)) ((prepK Λ F κ j).out cs) = lastOf F κ wj j ∧
      track (Λ.idx (.mask j)) ((prepK Λ F κ j).out cs) =
        List.replicate (lastOf F κ wj j).size true ++
          List.replicate (cs.length - (lastOf F κ wj j).size) false ∧
      track (Λ.idx (.field j)) ((prepK Λ F κ j).out cs) = List.replicate cs.length false := by
  set c₁ := (affineStage (Pi.single (Λ.idx (.wid j)) 1) (-1 - κ j) (Λ.idx .tmp)
    (Λ.ne_zero _)).out cs with hc₁
  set c₂ := (divideStage F.den (Λ.idx .tmp) (Λ.idx (.dec j)) (Λ.ne_zero _)).out c₁ with hc₂
  set c₃ := (lenStage (Λ.idx (.dec j)) (Λ.idx (.mask j)) (Λ.ne_zero _)).out c₂ with hc₃
  have l₁ : c₁.length = cs.length := affineStage_length _ _ _ _
  have l₂ : c₂.length = cs.length := (divideStage_length _ _ _ _).trans l₁
  have l₃ : c₃.length = cs.length := (lenStage_length _ _ _).trans l₂
  have ne₁ : c₁ ≠ [] := ne_nil_of_length_eq l₁ hne
  have ne₃ : c₃ ≠ [] := ne_nil_of_length_eq l₃ hne
  have htd : Λ.idx .tmp ≠ Λ.idx (.dec j) := Λ.ne (by simp)
  have hwt : Λ.idx (.wid j) ≠ Λ.idx .tmp := Λ.ne (by simp)
  have hdm : Λ.idx (.dec j) ≠ Λ.idx (.mask j) := Λ.ne (by simp)
  have hdf : Λ.idx (.dec j) ≠ Λ.idx (.field j) := Λ.ne (by simp)
  have hmf : Λ.idx (.mask j) ≠ Λ.idx (.field j) := Λ.ne (by simp)
  have t₁ : num (Λ.idx .tmp) c₁ = (wj : ℤ) - 1 - κ j := by
    have := affineStage_num (Pi.single (Λ.idx (.wid j)) 1) (-1 - κ j) (Λ.ne_zero .tmp) cs hne
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hw] at this
    rw [this (by constructor <;> omega)]; ring
  have d₂ : num (Λ.idx (.dec j)) c₂ = lastOf F κ wj j := by
    rw [(divideStage_num F.den_pos _ _ ne₁).1, t₁, lastOf]
    have : ((wj - 1 - κ j : ℕ) : ℤ) = (wj : ℤ) - 1 - κ j := by omega
    rw [← this]; norm_cast
  have hout : (prepK Λ F κ j).out cs =
      (affineStage 0 0 (Λ.idx (.field j)) (Λ.ne_zero _)).out c₃ := rfl
  have keep₄ : ∀ i, i ≠ Λ.idx (.field j) →
      track i ((affineStage 0 0 (Λ.idx (.field j)) (Λ.ne_zero _)).out c₃) = track i c₃ :=
    fun i hi => affineStage_track _ _ _ _ hi
  have keep₃ : ∀ i, i ≠ Λ.idx (.mask j) → track i c₃ = track i c₂ := fun i hi => by
    rw [hc₃, lenStage_track, ite_eq_right_iff.2 (fun h => absurd h hi)]
  refine ⟨?_, fun i h₁ h₂ h₃ h₄ => ?_, ?_, ?_, ?_⟩
  · rw [hout, affineStage_length, l₃]
  · rw [hout, keep₄ i h₄, keep₃ i h₃, hc₂, divideStage_track F.den_pos _ _ ne₁ h₂, hc₁,
      affineStage_track _ _ _ _ h₁]
  · rw [hout, num_congr (keep₄ _ hdf), num_congr (keep₃ _ hdm), d₂]
  · rw [hout, keep₄ _ hmf, hc₃, lenStage_mask _ _ (by rw [d₂]; positivity), d₂, l₂]
    simp
  · have f₄ : num (Λ.idx (.field j)) ((affineStage 0 0 (Λ.idx (.field j)) (Λ.ne_zero _)).out c₃)
        = 0 := by
      have := affineStage_num 0 0 (Λ.ne_zero (.field j)) c₃ ne₃ (by simp)
      simpa using this
    rw [hout, eq_replicate_of_num_zero f₄, affineStage_length, l₃]

/-- The slots written by the preparation of field `j`. -/
def KWrites (j : Fin d) (i : Fin w) : Prop :=
  i = Λ.idx .tmp ∨ i = Λ.idx (.dec j) ∨ i = Λ.idx (.mask j) ∨ i = Λ.idx (.field j)

theorem prepList_spec (W : Fin d → ℕ) (L : List (Fin d)) (hL : L.Nodup) {cs : List (Cell w)}
    (hcs : Marked cs) (hw : ∀ j ∈ L, num (Λ.idx (.wid j)) cs = W j) (hκ : ∀ j, κ j < W j)
    (hR : ∀ j, (W j : ℤ) < 2 ^ (cs.length - 1)) :
    ((seqList (L.map (prepK Λ F κ))).out cs).length = cs.length ∧
      (∀ i, (∀ j ∈ L, ¬ KWrites Λ j i) →
        track i ((seqList (L.map (prepK Λ F κ))).out cs) = track i cs) ∧
      ∀ j ∈ L, num (Λ.idx (.dec j)) ((seqList (L.map (prepK Λ F κ))).out cs) =
          lastOf F κ (W j) j ∧
        track (Λ.idx (.mask j)) ((seqList (L.map (prepK Λ F κ))).out cs) =
          List.replicate (lastOf F κ (W j) j).size true ++
            List.replicate (cs.length - (lastOf F κ (W j) j).size) false ∧
        track (Λ.idx (.field j)) ((seqList (L.map (prepK Λ F κ))).out cs) =
          List.replicate cs.length false := by
  induction L generalizing cs with
  | nil => simp [seqList, constStage]
  | cons j L ih =>
    obtain ⟨hjL, hL'⟩ := List.nodup_cons.1 hL
    have hne : cs ≠ [] := by obtain ⟨_, _, rfl, -⟩ := hcs; simp
    obtain ⟨l₁, t₁, d₁, m₁, f₁⟩ := prepK_spec Λ F κ j hne (hw j (by simp)) (hκ j) (hR j)
    set cs₁ := (prepK Λ F κ j).out cs
    have hm₁ : Marked cs₁ := (prepK Λ F κ j).marked cs hcs
    have hw₁ : ∀ j' ∈ L, num (Λ.idx (.wid j')) cs₁ = W j' := by
      intro j' hj'
      rw [num_congr (t₁ _ (Λ.ne (by simp)) (Λ.ne (by simp)) (Λ.ne (by simp)) (Λ.ne (by simp))),
        hw j' (by simp [hj'])]
    obtain ⟨l₂, t₂, v₂⟩ := ih hL' hm₁ hw₁ (by rw [l₁]; exact hR)
    have hout : (seqList ((j :: L).map (prepK Λ F κ))).out cs =
        (seqList (L.map (prepK Λ F κ))).out cs₁ := rfl
    have nw : ∀ s : Slot d m, s = .dec j ∨ s = .mask j ∨ s = .field j →
        ∀ j' ∈ L, ¬ KWrites Λ j' (Λ.idx s) := by
      intro s hs j' hj' hi'
      have hne : j ≠ j' := fun h => hjL (h ▸ hj')
      rcases hs with rfl | rfl | rfl <;> rcases hi' with h | h | h | h <;>
        exact absurd (Λ.inj h) (by simp [hne])
    refine ⟨by rw [hout, l₂, l₁], fun i hi => ?_, fun j' hj' => ?_⟩
    · rw [hout, t₂ i (fun j' hj' => hi j' (by simp [hj']))]
      exact t₁ i (fun h => hi j (by simp) (Or.inl h)) (fun h => hi j (by simp) (Or.inr (Or.inl h)))
        (fun h => hi j (by simp) (Or.inr (Or.inr (Or.inl h))))
        (fun h => hi j (by simp) (Or.inr (Or.inr (Or.inr h))))
    · rcases List.mem_cons.1 hj' with rfl | hj'
      · rw [hout, num_congr (t₂ _ (nw _ (Or.inl rfl))), t₂ _ (nw _ (Or.inr (Or.inl rfl))),
          t₂ _ (nw _ (Or.inr (Or.inr rfl))), d₁, m₁, f₁]
        exact ⟨rfl, rfl, rfl⟩
      · rw [hout, l₁] at *
        exact v₂ j' hj'

end prepSpec

/-! ### The remaining bits -/

section restSpec

open Padding Prefix

variable {d m : ℕ} (Λ : Layout w d m)

/-- The total of `a` over the fields of `L` before `j`. -/
def sumBefore (a : Fin d → ℕ) : List (Fin d) → Fin d → ℕ
  | [], _ => 0
  | j₀ :: L, j => if j₀ = j then 0 else a j₀ + sumBefore a L j

theorem sumBefore_eq (a : Fin d → ℕ) {j : Fin d} :
    ∀ L : List (Fin d), L.Pairwise (· < ·) → j ∈ L →
      sumBefore a L j = ((L.filter fun j' => decide (j' < j)).map a).sum
  | [], _, h => absurd h (by simp)
  | j₀ :: L, hL, hj => by
    simp only [List.pairwise_cons] at hL
    simp only [sumBefore, List.filter_cons]
    by_cases h : j₀ = j
    · subst h
      have : L.filter (fun j' => decide (j' < j₀)) = [] :=
        List.filter_eq_nil_iff.2 fun x hx => by
          have := hL.1 x hx; simp; exact this.le
      simp [this]
    · have hj' : j ∈ L := by simpa [Ne.symm h] using hj
      have hlt : j₀ < j := hL.1 j hj'
      rw [sumBefore_eq a L hL.2 hj']
      simp [h, hlt]

theorem sumBefore_finRange (a : Fin d → ℕ) (j : Fin d) :
    sumBefore a (List.finRange d) j = ∑ j' ∈ Finset.univ.filter (· < j), a j' := by
  rw [sumBefore_eq a _ (List.pairwise_lt_finRange d) (List.mem_finRange j), Finset.sum_filter,
    ← List.sum_toFinset _ ((List.nodup_finRange d).filter _)]
  rw [List.toFinset_filter, List.toFinset_finRange, Finset.sum_filter]
  simp

/-- The draw of the remaining bits of field `j`. -/
def drawS (j : Fin d) : RStage w := drawStage (Λ.idx (.mask j)) (Λ.idx (.field j)) (Λ.ne_zero _)

theorem rseq_draw_spec (a : Fin d → ℕ) :
    ∀ (L : List (Fin d)), L.Nodup → ∀ (cs : List (Cell w)) (ω : Cost.Stream),
    (∀ j, a j ≤ cs.length) →
    (∀ j ∈ L, track (Λ.idx (.mask j)) cs =
      List.replicate (a j) true ++ List.replicate (cs.length - a j) false) →
    ((rseqList (L.map (drawS Λ))).out cs ω).length = cs.length ∧
    (∀ s : Slot d m, (∀ j ∈ L, s ≠ .field j) →
      track (Λ.idx s) ((rseqList (L.map (drawS Λ))).out cs ω) = track (Λ.idx s) cs) ∧
    (∀ j ∈ L, track (Λ.idx (.field j)) ((rseqList (L.map (drawS Λ))).out cs ω) =
      (takeBits (shiftBits (sumBefore a L j) ω) (a j)).reverse ++
        (track (Λ.idx (.field j)) cs).drop (a j)) ∧
    (rseqList (L.map (drawS Λ))).used cs ω = (L.map a).sum
  | [], _, cs, ω, _, _ => ⟨rfl, fun _ _ => rfl, by simp, rfl⟩
  | j₀ :: L, hL, cs, ω, ha, hm => by
    simp only [List.nodup_cons] at hL
    have hm₀ := hm j₀ (by simp)
    obtain ⟨t₁, t₂⟩ := drawStage_mask (Λ.idx (.mask j₀)) (Λ.ne_zero (.field j₀)) (ha j₀) hm₀ ω
    set T := drawStage (Λ.idx (.mask j₀)) (Λ.idx (.field j₀)) (Λ.ne_zero _) with hT
    set c₁ := T.out cs ω
    set ω₁ := shiftBits (T.used cs ω) ω
    have l₁ : c₁.length = cs.length := drawStage_length _ _ _ _
    have keep : ∀ s : Slot d m, s ≠ .field j₀ → track (Λ.idx s) c₁ = track (Λ.idx s) cs :=
      fun s hs => drawStage_track_ne _ _ _ _ (Λ.ne hs)
    obtain ⟨i₁, i₂, i₃, i₄⟩ := rseq_draw_spec a L hL.2 c₁ ω₁ (fun j => l₁ ▸ ha j)
      (fun j hj => by rw [keep _ (by simp), hm j (by simp [hj]), l₁])
    have hout : (rseqList ((j₀ :: L).map (drawS Λ))).out cs ω =
        (rseqList (L.map (drawS Λ))).out c₁ ω₁ := rfl
    have hused : (rseqList ((j₀ :: L).map (drawS Λ))).used cs ω =
        T.used cs ω + (rseqList (L.map (drawS Λ))).used c₁ ω₁ := rfl
    refine ⟨by rw [hout, i₁, l₁], fun s hs => ?_, fun j hj => ?_, ?_⟩
    · rw [hout, i₂ s (fun j hj => hs j (by simp [hj]))]
      exact keep s (hs j₀ (by simp))
    · rw [hout]
      rcases List.mem_cons.1 hj with rfl | hj
      · rw [i₂ _ (fun j' hj' => by simp; rintro rfl; exact hL.1 hj'), t₁]
        simp [sumBefore, shiftBits_zero_eq]
      · have hne : j₀ ≠ j := fun h => hL.1 (h ▸ hj)
        rw [i₃ j hj, keep _ (by simp [Ne.symm hne])]
        simp only [sumBefore, hne, ↓reduceIte, ω₁, t₂, Trial.shiftBits_shiftBits]
    · rw [hused, i₄, t₂]; simp

end restSpec

/-! ### The outputs -/

section outSpec

variable {d m : ℕ} (Λ : Layout w d m) (F : Shape d m) (κ : Fin d → ℕ)

/-- The numerator of output `i` read from the tape. -/
def outVal (cs : List (Cell w)) (i : Fin m) : ℤ :=
  (∑ j, F.linear i j * κ j) + num (Λ.idx (.off i)) cs +
    ∑ j, F.linear i j * F.den * num (Λ.idx (.field j)) cs

theorem affVal_outCoef (cs : List (Cell w)) (i : Fin m) :
    affVal (outCoef Λ F i) (∑ j, F.linear i j * κ j) cs = outVal Λ F κ cs i := by
  unfold affVal outCoef outVal
  simp only [add_mul, Finset.sum_add_distrib, sum_unit_mul, sum_sum_unit_mul]
  ring

theorem outK_spec (i : Fin m) {cs : List (Cell w)} (hne : cs ≠ [])
    (hR : InRange cs.length (outVal Λ F κ cs i)) :
    ((outK Λ F κ i).out cs).length = cs.length ∧
      (∀ x, x ≠ Λ.idx (.num i) → x ≠ Λ.idx (.out i) → track x ((outK Λ F κ i).out cs) = track x cs) ∧
      num (Λ.idx (.out i)) ((outK Λ F κ i).out cs) = outVal Λ F κ cs i / F.den := by
  set c₁ := (affineStage (outCoef Λ F i) (∑ j, F.linear i j * κ j) (Λ.idx (.num i))
    (Λ.ne_zero _)).out cs with hc₁
  have l₁ : c₁.length = cs.length := affineStage_length _ _ _ _
  have ne₁ : c₁ ≠ [] := ne_nil_of_length_eq l₁ hne
  have n₁ : num (Λ.idx (.num i)) c₁ = outVal Λ F κ cs i := by
    have e := affVal_outCoef Λ F κ cs i
    unfold affVal at e
    rw [← e]
    exact affineStage_num _ _ _ cs hne (by rw [e]; exact hR)
  have hout : (outK Λ F κ i).out cs =
      (divideStage F.den (Λ.idx (.num i)) (Λ.idx (.out i)) (Λ.ne_zero _)).out c₁ := rfl
  refine ⟨by rw [hout, divideStage_length, l₁], fun x h₁ h₂ => ?_, ?_⟩
  · rw [hout, divideStage_track F.den_pos _ _ ne₁ h₂, hc₁, affineStage_track _ _ _ _ h₁]
  · rw [hout, (divideStage_num F.den_pos _ _ ne₁).1, n₁]

theorem outVal_congr {cs cs' : List (Cell w)} (h : ∀ s : Slot d m, (∀ i, s ≠ .num i ∧ s ≠ .out i) →
    track (Λ.idx s) cs' = track (Λ.idx s) cs) : outVal Λ F κ cs' = outVal Λ F κ cs := by
  funext i
  unfold outVal
  rw [num_congr (h (.off i) (fun _ => by simp))]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [num_congr (h (.field j) (fun _ => by simp))]

theorem outList_spec (L : List (Fin m)) (hL : L.Nodup) {cs : List (Cell w)} (hne : cs ≠ [])
    (hR : ∀ i, InRange cs.length (outVal Λ F κ cs i)) :
    ((seqList (L.map (outK Λ F κ))).out cs).length = cs.length ∧
      (∀ s : Slot d m, (∀ i ∈ L, s ≠ .num i ∧ s ≠ .out i) →
        track (Λ.idx s) ((seqList (L.map (outK Λ F κ))).out cs) = track (Λ.idx s) cs) ∧
      ∀ i ∈ L, num (Λ.idx (.out i)) ((seqList (L.map (outK Λ F κ))).out cs) =
        outVal Λ F κ cs i / F.den := by
  induction L generalizing cs with
  | nil => exact ⟨rfl, fun _ _ => rfl, by simp⟩
  | cons i L ih =>
    obtain ⟨hiL, hL'⟩ := List.nodup_cons.1 hL
    obtain ⟨l₁, t₁, o₁⟩ := outK_spec Λ F κ i hne (hR i)
    set cs₁ := (outK Λ F κ i).out cs
    have ne₁ : cs₁ ≠ [] := ne_nil_of_length_eq l₁ hne
    have hv : outVal Λ F κ cs₁ = outVal Λ F κ cs :=
      outVal_congr Λ F κ fun s hs => t₁ _ (Λ.ne (hs i).1) (Λ.ne (hs i).2)
    obtain ⟨l₂, t₂, v₂⟩ := ih hL' ne₁ (by rw [l₁, hv]; exact hR)
    have hout : (seqList ((i :: L).map (outK Λ F κ))).out cs =
        (seqList (L.map (outK Λ F κ))).out cs₁ := rfl
    refine ⟨by rw [hout, l₂, l₁], fun s hs => ?_, fun i' hi' => ?_⟩
    · rw [hout, t₂ s (fun i' hi' => hs i' (by simp [hi']))]
      exact t₁ _ (Λ.ne (hs i (by simp)).1) (Λ.ne (hs i (by simp)).2)
    · rcases List.mem_cons.1 hi' with rfl | hi'
      · rw [hout, num_congr (t₂ _ (fun i'' hi'' => ⟨by simp, by
          simp; rintro rfl; exact hiL hi''⟩)), o₁]
      · rw [hout, v₂ i' hi', hv]

end outSpec

/-! ### Time of the stages -/

section timeSpec

theorem rlinTime_top (m t : Fin w) (ht : t ≠ 0) (hm : m ≠ 0) :
    RLinTime (topStage m t ht hm) (11 * w + 26) := fun cs ω h => by
  refine ⟨?_, ?_⟩
  · have hn := one_le_of_marked h
    have hk : anyM m cs ≤ 1 := by unfold anyM; split <;> omega
    have hs := topSteps_le m cs.reverse
    rw [List.length_reverse] at hs
    show (topM m t).progTime (topSteps m cs.reverse) (anyM m cs) ≤ _
    simp only [DMachine.progTime, DMachine.cost, topM, Code.bool]
    obtain ⟨n, hn'⟩ := Nat.exists_eq_add_of_le hn
    rw [hn'] at hs ⊢
    nlinarith
  · show (dtop m t cs.reverse ω).reverse.length = _
    simp

theorem linTime_zero (t : Fin w) : LinTime (zeroStage t) (11 * w + 42) := fun cs h =>
  ⟨zeroStage_time_le t (by obtain ⟨_, _, rfl, -⟩ := h; simp), by rw [zeroStage_out]⟩

theorem rlinTime_constR (v : Bool) : RLinTime (constR v : RStage w) 3 :=
  RLinTime.ofStage (linTime_const v)

theorem rlinTime_orR (K : ℕ) : ∀ l : List (RStage w), (∀ S ∈ l, RLinTime S K) →
    RLinTime (orR l) ((K + 7) * l.length + 3)
  | [], _ => by simpa [orR] using rlinTime_constR false
  | S :: l, h => by
    have := RLinTime.cond (h S (by simp)) (rlinTime_constR true)
      (rlinTime_orR K l fun S' hS' => h S' (by simp [hS']))
    refine this.mono ?_
    simp only [List.length_cons]; nlinarith

theorem rlinTime_norR (K : ℕ) : ∀ l : List (RStage w), (∀ S ∈ l, RLinTime S K) →
    RLinTime (norR l) ((K + 7) * l.length + 3)
  | [], _ => by simpa [norR] using rlinTime_constR true
  | S :: l, h => by
    have := RLinTime.cond (h S (by simp)) (rlinTime_constR false)
      (rlinTime_norR K l fun S' hS' => h S' (by simp [hS']))
    refine this.mono ?_
    simp only [List.length_cons]; nlinarith

variable {d m : ℕ} (Λ : Layout w d m) (F : Shape d m) (κ : Fin d → ℕ)

/-- A bound on the time per cell of the tests. -/
def testK : ℕ :=
  2 * ((Finset.univ.sup fun ρ : Fin (d + m) =>
      max (36 * affBound (minCoef Λ F ρ) (thrConst F κ ρ) + 22 * w + 66)
        (36 * affBound (maxCoef Λ F ρ) (thrConst F κ ρ) + 22 * w + 66)) + 7) * (d + m) + 17

theorem rlinTime_moreR : RLinTime (moreR Λ F κ) (testK Λ F κ) := by
  set M := Finset.univ.sup fun ρ : Fin (d + m) =>
    max (36 * affBound (minCoef Λ F ρ) (thrConst F κ ρ) + 22 * w + 66)
      (36 * affBound (maxCoef Λ F ρ) (thrConst F κ ρ) + 22 * w + 66)
  have hle : ∀ ρ, max (36 * affBound (minCoef Λ F ρ) (thrConst F κ ρ) + 22 * w + 66)
      (36 * affBound (maxCoef Λ F ρ) (thrConst F κ ρ) + 22 * w + 66) ≤ M := fun ρ =>
    Finset.le_sup (f := fun ρ : Fin (d + m) =>
      max (36 * affBound (minCoef Λ F ρ) (thrConst F κ ρ) + 22 * w + 66)
        (36 * affBound (maxCoef Λ F ρ) (thrConst F κ ρ) + 22 * w + 66)) (Finset.mem_univ ρ)
  have h₁ : RLinTime (rejectR Λ F κ) ((M + 7) * (d + m) + 3) := by
    have := rlinTime_orR M ((List.finRange (d + m)).map (rejR Λ F κ)) (fun S hS => by
      obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 hS
      exact RLinTime.ofStage ((linTime_neg _ _ _).mono ((le_max_left _ _).trans (hle ρ))))
    unfold rejectR; simpa using this
  have h₂ : RLinTime (acceptR Λ F κ) ((M + 7) * (d + m) + 3) := by
    have := rlinTime_norR M ((List.finRange (d + m)).map (failR Λ F κ)) (fun S hS => by
      obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 hS
      exact RLinTime.ofStage ((linTime_neg _ _ _).mono ((le_max_right _ _).trans (hle ρ))))
    unfold acceptR; simpa using this
  have := RLinTime.cond h₁ (rlinTime_constR false)
    (RLinTime.cond h₂ (rlinTime_constR false) (rlinTime_constR true))
  refine this.mono (le_of_eq ?_)
  unfold testK; ring

theorem rlinTime_unreadR : RLinTime (unreadR Λ) ((11 * w + 42 + 7 + 7) * d + 3) := by
  have := rlinTime_orR (11 * w + 42 + 7) ((List.finRange d).map fun j =>
      RStage.cond (RStage.ofStage (zeroStage (Λ.idx (.mask j)))) (constR false) (constR true))
    (fun S hS => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
      exact (RLinTime.cond (RLinTime.ofStage (linTime_zero _)) (rlinTime_constR false)
        (rlinTime_constR true)).mono (by omega))
  unfold unreadR; simpa using this

theorem rlinTime_drawRound : RLinTime (drawRound Λ) ((11 * w + 26) * d + 3) := by
  have := rlinTime_rseqList ((List.finRange d).map (topS Λ)) (fun _ => 11 * w + 26)
    (fun S hS => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
      exact rlinTime_top _ _ _ _)
  have hd : drawRound Λ = rseqList ((List.finRange d).map (topS Λ)) := rfl
  rw [hd]; refine this.mono (le_of_eq ?_)
  have : ∀ (L : List (Fin d)), ((L.map (topS Λ)).map fun _ => 11 * w + 26).sum =
      (11 * w + 26) * L.length := by
    intro L; induction L with
    | nil => simp
    | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
  rw [this, List.length_finRange]

/-- A bound on the time per cell of one round. -/
def roundK : ℕ := (11 * w + 26) * d + 3 + (testK Λ F κ + ((11 * w + 42 + 7 + 7) * d + 3) + 3 + 1)

theorem rlinTime_roundR : RLinTime (roundR Λ F κ) (roundK Λ F κ) :=
  (rlinTime_drawRound Λ).seq (RLinTime.cond (rlinTime_moreR Λ F κ) (rlinTime_unreadR Λ)
    (rlinTime_constR false))

end timeSpec

/-! ### The rounds phase -/

section phaseB

open Padding Prefix

variable {d m : ℕ} (Λ : Layout w d m) (F : Shape d m) (κ : Fin d → ℕ)

/-- The rounds: the test before any bit, then the round loop while undecided. -/
def phaseB : RStage w := RStage.cond (moreR Λ F κ) (loopR Λ F κ) (constR false)

theorem readLen_zero (k : Fin d → ℕ) : readLen k 0 = 0 := by
  rw [readLen_eq]; simp

variable (k : Fin d → ℕ) (v : ℕ → Bool)

theorem round_more_iff {cs₀ : List (Cell w)} {t : ℕ} (ht : t ≤ rnd Λ F κ k v cs₀) :
    step (rowA F) (thrOf Λ F κ cs₀) (pre k (wordOf k v) t) (Prefix.rest k t) = .more ↔
      t < rnd Λ F κ k v cs₀ := by
  constructor
  · intro he
    by_contra hn
    have : t = rnd Λ F κ k v cs₀ := by omega
    exact outcome_ne_more (rowA F) (thrOf Λ F κ cs₀) k (wordOf k v) (by
      unfold outcome; rw [← rnd, ← this]; exact he)
  · intro hlt
    exact round_eq_more_of_lt hlt

theorem phaseB_spec {cs₀ : List (Cell w)} (hm : Marked cs₀) (hk : ∀ j, k j < cs₀.length)
    (hR : Room Λ F κ k cs₀) (h0 : FieldsAt Λ k v 0 cs₀) :
    PairInv Λ k v cs₀ (rnd Λ F κ k v cs₀) ((phaseB Λ F κ).out cs₀ v) ∧
    Marked ((phaseB Λ F κ).out cs₀ v) ∧
    (phaseB Λ F κ).used cs₀ v = readLen k (rnd Λ F κ k v cs₀) ∧
    (phaseB Λ F κ).time cs₀ v ≤
      (rnd Λ F κ k v cs₀ + 1) * ((testK Λ F κ + roundK Λ F κ + 9) * cs₀.length) := by
  set r := rnd Λ F κ k v cs₀
  set n := cs₀.length
  have hne : cs₀ ≠ [] := by obtain ⟨_, _, rfl, -⟩ := hm; simp
  have hn := one_le_of_marked hm
  have hP0 : PairInv Λ k v cs₀ 0 cs₀ := ⟨rfl, h0, fun _ _ _ => rfl⟩
  obtain ⟨m₁, m₂, -, m₄⟩ := moreR_spec Λ F κ k v hne hk h0 hR v
  have hb : (moreR Λ F κ).bit cs₀ v = decide (0 < r) := by
    rw [m₄]; congr 1; exact propext (round_more_iff Λ F κ k v (Nat.zero_le _))
  set c₁ := (moreR Λ F κ).out cs₀ v
  have hP1 : PairInv Λ k v cs₀ 0 c₁ := hP0.agree Λ k v m₁
  have hm₁ : Marked c₁ := (moreR Λ F κ).marked cs₀ v hm
  have ht₁ := (rlinTime_moreR Λ F κ cs₀ v hm).1
  have e0 : shiftBits ((moreR Λ F κ).used cs₀ v) v = shiftBits (readLen k 0) v := by
    rw [m₂, readLen_zero]
  have hout : (phaseB Λ F κ).out cs₀ v = if 0 < r then (loopR Λ F κ).out c₁
      (shiftBits (readLen k 0) v) else c₁ := by
    simp only [phaseB, RStage.cond, hb, e0, constR, RStage.ofStage, constStage, decide_eq_true_eq]
    rfl
  have hused : (phaseB Λ F κ).used cs₀ v = if 0 < r then (loopR Λ F κ).used c₁
      (shiftBits (readLen k 0) v) else 0 := by
    have e1 : shiftBits 0 v = shiftBits (readLen k 0) v := by rw [readLen_zero]
    simp only [phaseB, RStage.cond, hb, m₂, constR, RStage.ofStage, decide_eq_true_eq]
    split_ifs <;> simp only [zero_add, e1]; rfl
  have htime : (phaseB Λ F κ).time cs₀ v = (moreR Λ F κ).time cs₀ v + ((if 0 < r then
      (loopR Λ F κ).time c₁ (shiftBits (readLen k 0) v) else 3) + 1) := by
    simp only [phaseB, RStage.cond, hb, e0, constR, RStage.ofStage, constStage, decide_eq_true_eq]
    rfl
  by_cases hr : 0 < r
  · simp only [hr, ↓reduceIte] at hout hused htime
    have hstep : ∀ t cs, t < r → (PairInv Λ k v cs₀ t cs ∧ Marked cs) →
        (PairInv Λ k v cs₀ (t + 1) ((roundR Λ F κ).out cs (shiftBits (readLen k t) v)) ∧
          Marked ((roundR Λ F κ).out cs (shiftBits (readLen k t) v))) ∧
        readLen k t + (roundR Λ F κ).used cs (shiftBits (readLen k t) v) = readLen k (t + 1) ∧
        (roundR Λ F κ).bit cs (shiftBits (readLen k t) v) = decide (t + 1 < r) ∧
        (roundR Λ F κ).time cs (shiftBits (readLen k t) v) ≤ roundK Λ F κ * n := by
      intro t cs ht ⟨hP, hmc⟩
      obtain ⟨s₁, s₂, s₃⟩ := roundR_step Λ F κ k v hne hk hR ht hP
      refine ⟨⟨s₁, (roundR Λ F κ).marked _ _ hmc⟩, s₂, s₃, ?_⟩
      have := (rlinTime_roundR Λ F κ cs (shiftBits (readLen k t) v) hmc).1
      rwa [hP.1] at this
    obtain ⟨g₁, g₂, g₃⟩ := loopRun_spec (roundR Λ F κ) (fun t cs => PairInv Λ k v cs₀ t cs ∧
      Marked cs) (readLen k) v r (roundK Λ F κ * n) hstep (unread Λ c₁ + 1) 0 c₁
      (roundR_done Λ F κ _ _) ⟨hP1, hm₁⟩ hr
    have hl : (loopR Λ F κ).out c₁ (shiftBits (readLen k 0) v) =
        (loopRun (roundR Λ F κ) (unread Λ c₁ + 1) c₁ (shiftBits (readLen k 0) v)).1 := rfl
    have hlu : (loopR Λ F κ).used c₁ (shiftBits (readLen k 0) v) =
        (loopRun (roundR Λ F κ) (unread Λ c₁ + 1) c₁ (shiftBits (readLen k 0) v)).2.1 := rfl
    have hlt : (loopR Λ F κ).time c₁ (shiftBits (readLen k 0) v) =
        1 + (loopRun (roundR Λ F κ) (unread Λ c₁ + 1) c₁ (shiftBits (readLen k 0) v)).2.2 := rfl
    refine ⟨by rw [hout, hl]; exact g₁.1, by rw [hout, hl]; exact g₁.2, ?_, ?_⟩
    · rw [hused, hlu]; have h0 := readLen_zero k; omega
    · rw [htime, hlt]
      have : (r - 0) * (roundK Λ F κ * n + 4) ≤ r * ((roundK Λ F κ + 4) * n) := by
        rw [Nat.sub_zero]; exact Nat.mul_le_mul_left _ (by nlinarith)
      nlinarith
  · have hr0 : r = 0 := by omega
    simp only [hr, ↓reduceIte] at hout hused htime
    refine ⟨by rw [hout, hr0]; exact hP1, by rw [hout]; exact hm₁, by rw [hused, hr0,
      readLen_zero], ?_⟩
    rw [htime, hr0]; nlinarith

end phaseB

/-! ### The decision, the remaining bits and the outputs -/

section phaseC

open Padding Prefix

variable {d m : ℕ} (Λ : Layout w d m) (F : Shape d m) (κ : Fin d → ℕ)

/-- Reject, or read the remaining bits, write the outputs and accept. -/
def phaseC : RStage w :=
  RStage.cond (rejectR Λ F κ) (constR false)
    ((restR Λ).seq ((RStage.ofStage (outAll Λ F κ)).seq (constR true)))

variable (k : Fin d → ℕ) (v : ℕ → Bool)

theorem fieldBitsM_eq (r : ℕ) (j : Fin d) :
    (roundBits k v j).take r ++
      takeBits (shiftBits (readLen k r + ∑ j' ∈ Finset.univ.filter (· < j), (k j' - r)) v)
        (k j - r) = fieldBitsM k r v j := by
  have hl : (roundBits k v j).length = k j := roundBits_length k v j
  apply List.ext_getElem (by simp [hl, fieldBitsM]; omega)
  intro t h₁ h₂
  simp only [fieldBitsM, List.getElem_ofFn]
  by_cases ht : t < r
  · have htk : t < k j := by simpa [fieldBitsM] using h₂
    rw [List.getElem_append_left (by simp [hl]; omega)]
    simp only [List.getElem_take, roundBits, List.getElem_ofFn]
    rw [mIdx_of_lt k (t := ⟨t, htk⟩) ht]
  · have hmin : ((roundBits k v j).take r).length = r := by
      simp [hl]; have : t < k j := by simpa [fieldBitsM] using h₂
      omega
    rw [List.getElem_append_right (by omega)]
    simp only [takeBits, List.getElem_ofFn, shiftBits, mIdx, ht, ↓reduceIte, hmin]

/-- `S` reads no bit. -/
def NoDraw (S : RStage w) : Prop := ∀ cs ω, S.used cs ω = 0

theorem NoDraw.cond {A Y N : RStage w} (hA : NoDraw A) (hY : NoDraw Y) (hN : NoDraw N) :
    NoDraw (RStage.cond A Y N) := fun cs ω => by
  simp only [RStage.cond, hA cs ω]; split <;> simp [hY _ _, hN _ _]

theorem noDraw_constR (b : Bool) : NoDraw (constR b : RStage w) := fun _ _ => rfl

theorem noDraw_orR : ∀ l : List (RStage w), (∀ S ∈ l, NoDraw S) → NoDraw (orR l)
  | [], _ => noDraw_constR false
  | S :: l, h => (h S (by simp)).cond (noDraw_constR true)
      (noDraw_orR l fun S' hS' => h S' (by simp [hS']))

theorem rejectR_writes : Writes (Λ.idx .tmp) (rejectR Λ F κ) := by
  unfold rejectR
  refine writes_orR _ fun S hS => ?_
  obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 hS
  exact writes_negStage _ _ _

theorem rejectR_noDraw : NoDraw (rejectR Λ F κ) := by
  unfold rejectR
  refine noDraw_orR _ fun S hS => ?_
  obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 hS
  exact fun _ _ => rfl

theorem rlinTime_rejectR : RLinTime (rejectR Λ F κ) (testK Λ F κ) := by
  set M := Finset.univ.sup fun ρ : Fin (d + m) =>
    max (36 * affBound (minCoef Λ F ρ) (thrConst F κ ρ) + 22 * w + 66)
      (36 * affBound (maxCoef Λ F ρ) (thrConst F κ ρ) + 22 * w + 66)
  have hle : ∀ ρ, max (36 * affBound (minCoef Λ F ρ) (thrConst F κ ρ) + 22 * w + 66)
      (36 * affBound (maxCoef Λ F ρ) (thrConst F κ ρ) + 22 * w + 66) ≤ M := fun ρ =>
    Finset.le_sup (f := fun ρ : Fin (d + m) =>
      max (36 * affBound (minCoef Λ F ρ) (thrConst F κ ρ) + 22 * w + 66)
        (36 * affBound (maxCoef Λ F ρ) (thrConst F κ ρ) + 22 * w + 66)) (Finset.mem_univ ρ)
  have := rlinTime_orR M ((List.finRange (d + m)).map (rejR Λ F κ)) (fun S hS => by
    obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 hS
    exact RLinTime.ofStage ((linTime_neg _ _ _).mono ((le_max_left _ _).trans (hle ρ))))
  unfold rejectR
  refine this.mono ?_
  unfold testK
  simp only [List.length_map, List.length_finRange]
  nlinarith

/-- A bound on the time per cell of one output. -/
def outKK (i : Fin m) : ℕ :=
  36 * affBound (outCoef Λ F i) (∑ j, F.linear i j * κ j) + 11 * w + 24 + (36 * F.den + 11 * w + 42)

/-- A bound on the time per cell of the last phase. -/
def phaseCK : ℕ :=
  testK Λ F κ + 3 + ((11 * w + 26) * d + 3 + ((Finset.univ.sup (outKK Λ F κ)) * m + 3 + 3)) + 1

theorem rlinTime_phaseC : RLinTime (phaseC Λ F κ) (phaseCK Λ F κ) := by
  have hr : RLinTime (restR Λ) ((11 * w + 26) * d + 3) := by
    have := rlinTime_rseqList ((List.finRange d).map (drawS Λ)) (fun _ => 11 * w + 26)
      (fun S hS => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
        exact rlinTime_draw _ _)
    have hd : restR Λ = rseqList ((List.finRange d).map (drawS Λ)) := rfl
    rw [hd]; refine this.mono (le_of_eq ?_)
    have : ∀ (L : List (Fin d)), ((L.map (drawS Λ)).map fun _ => 11 * w + 26).sum =
        (11 * w + 26) * L.length := by
      intro L; induction L with
      | nil => simp
      | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
    rw [this, List.length_finRange]
  have ho : LinTime (outAll Λ F κ) ((Finset.univ.sup (outKK Λ F κ)) * m + 3) := by
    have := linTime_seqList ((List.finRange m).map (outK Λ F κ))
      (fun _ => Finset.univ.sup (outKK Λ F κ)) (fun S hS => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hS
        exact ((linTime_affine _ _ _).seq (linTime_divide _ _ _)).mono
          (Finset.le_sup (f := outKK Λ F κ) (Finset.mem_univ i)))
    refine this.mono (le_of_eq ?_)
    have : ∀ (L : List (Fin m)), ((L.map (outK Λ F κ)).map
        fun _ => Finset.univ.sup (outKK Λ F κ)).sum = Finset.univ.sup (outKK Λ F κ) * L.length := by
      intro L; induction L with
      | nil => simp
      | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
    rw [this, List.length_finRange]
  exact RLinTime.cond (rlinTime_rejectR Λ F κ) (rlinTime_constR false)
    (hr.seq ((RLinTime.ofStage ho).seq (rlinTime_constR true)))

/-- Room for the outputs: the numerators fit for every value of the fields. -/
def OutRoom (k : Fin d → ℕ) (cs : List (Cell w)) : Prop :=
  ∀ i, |(∑ j, F.linear i j * κ j) + num (Λ.idx (.off i)) cs| +
    ∑ j, |F.linear i j * F.den| * 2 ^ k j < 2 ^ (cs.length - 1)

theorem phaseC_spec {cs₀ cs : List (Cell w)} (hm : Marked cs) (hk : ∀ j, k j < cs₀.length)
    (hR : Room Λ F κ k cs₀) (hO : OutRoom Λ F κ k cs₀)
    (hP : PairInv Λ k v cs₀ (rnd Λ F κ k v cs₀) cs) :
    let r := rnd Λ F κ k v cs₀
    let acc := outcome (rowA F) (thrOf Λ F κ cs₀) k (wordOf k v) = .accept
    let ω := shiftBits (readLen k r) v
    (phaseC Λ F κ).bit cs ω = decide acc ∧
    (phaseC Λ F κ).used cs ω = (if acc then ∑ j, (k j - r) else 0) ∧
    (acc → ∀ i, num (Λ.idx (.out i)) ((phaseC Λ F κ).out cs ω) =
      ((∑ j, F.linear i j * κ j) + num (Λ.idx (.off i)) cs₀ +
        ∑ j, F.linear i j * F.den * (fieldsM k r v j : ℤ)) / F.den) := by
  intro r acc ω
  have hne : cs ≠ [] := by obtain ⟨_, _, rfl, -⟩ := hm; simp
  have hk' : ∀ j, k j < cs.length := fun j => hP.1 ▸ hk j
  obtain ⟨-, -, m₃, -⟩ := moreR_spec Λ F κ k v hne hk' hP.2.1 (hP.room Λ F κ k v hR) ω
  rw [hP.thrOf Λ F κ k v] at m₃
  have hst : step (rowA F) (thrOf Λ F κ cs₀) (pre k (wordOf k v) r) (Prefix.rest k r) =
      outcome (rowA F) (thrOf Λ F κ cs₀) k (wordOf k v) := rfl
  rw [hst] at m₃
  have hacc : (rejectR Λ F κ).bit cs ω = !decide acc := by
    rw [m₃]
    show _ = !decide (outcome (rowA F) (thrOf Λ F κ cs₀) k (wordOf k v) = .accept)
    have := outcome_ne_more (rowA F) (thrOf Λ F κ cs₀) k (wordOf k v)
    revert this
    cases outcome (rowA F) (thrOf Λ F κ cs₀) k (wordOf k v) <;> simp
  have hu₁ := rejectR_noDraw Λ F κ cs ω
  set c₁ := (rejectR Λ F κ).out cs ω
  have hP₁ : PairInv Λ k v cs₀ r c₁ := hP.agree Λ k v (rejectR_writes Λ F κ cs ω)
  have hm₁ : Marked c₁ := (rejectR Λ F κ).marked cs ω hm
  have e0 : shiftBits ((rejectR Λ F κ).used cs ω) ω = ω := by rw [hu₁, shiftBits_zero_eq]
  by_cases ha : acc
  · have hb : (rejectR Λ F κ).bit cs ω = false := by rw [hacc]; simp [ha]
    -- the remaining bits
    have hk₁ : ∀ j, k j - r ≤ c₁.length := fun j => by have := hk j; rw [hP₁.1]; omega
    obtain ⟨r₁, r₂, r₃, r₄⟩ := rseq_draw_spec Λ (fun j => k j - r) (List.finRange d)
      (List.nodup_finRange d) c₁ ω hk₁ (fun j _ => hP₁.2.1.1 j)
    have hd : restR Λ = rseqList ((List.finRange d).map (drawS Λ)) := rfl
    set c₂ := (restR Λ).out c₁ ω
    have hc₂ : c₂ = (rseqList ((List.finRange d).map (drawS Λ))).out c₁ ω := rfl
    have l₂ : c₂.length = cs₀.length := by rw [hc₂, r₁, hP₁.1]
    have ne₂ : c₂ ≠ [] := fun h => hne (List.length_eq_zero_iff.1 (by
      rw [hP.1, ← l₂, h]; rfl))
    have hfield : ∀ j, num (Λ.idx (.field j)) c₂ = fieldsM k r v j := by
      intro j
      rw [num, hc₂, r₃ j (List.mem_finRange j), hP₁.2.1.2 j]
      have e1 : (List.replicate (k j - r) false ++ ((roundBits k v j).take r).reverse ++
          List.replicate (c₁.length - k j) false).drop (k j - r) =
          ((roundBits k v j).take r).reverse ++ List.replicate (c₁.length - k j) false := by
        rw [List.append_assoc, List.drop_left' (by simp)]
      have e2 : shiftBits (sumBefore (fun j => k j - r) (List.finRange d) j) ω =
          shiftBits (readLen k r + ∑ j' ∈ Finset.univ.filter (· < j), (k j' - r)) v := by
        rw [sumBefore_finRange]; funext i; simp [ω, shiftBits, Nat.add_assoc]
      rw [e1, e2, ← List.append_assoc, ← List.reverse_append,
        sval_field _ (by rw [hP₁.1]; have := hk j; omega), fieldBitsM_eq]
      rfl
    have hoff : ∀ i, num (Λ.idx (.off i)) c₂ = num (Λ.idx (.off i)) cs₀ := fun i => by
      rw [hc₂, num_congr (r₂ _ (fun _ _ => by simp)),
        num_congr (hP₁.2.2 _ (fun _ => by simp) (by simp))]
    have hlt : ∀ j, (fieldsM k r v j : ℤ) < 2 ^ k j := fun j => by
      have := ofBits_lt (fieldBitsM k r v j)
      have hl : (fieldBitsM k r v j).length = k j := by simp [fieldBitsM]
      rw [hl] at this; exact_mod_cast this
    have hval : ∀ i, outVal Λ F κ c₂ i = (∑ j, F.linear i j * κ j) + num (Λ.idx (.off i)) cs₀ +
        ∑ j, F.linear i j * F.den * (fieldsM k r v j : ℤ) := fun i => by
      unfold outVal; rw [hoff]; simp only [hfield]
    have hrange : ∀ i, Arithmetic.InRange c₂.length (outVal Λ F κ c₂ i) := fun i => by
      rw [hval, l₂]
      have hs : |∑ j, F.linear i j * F.den * (fieldsM k r v j : ℤ)| ≤
          ∑ j, |F.linear i j * F.den| * 2 ^ k j := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (fieldsM k r v j : ℤ) from Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hlt j).le (abs_nonneg _)
      have := hO i
      have h1 := abs_add_le ((∑ j, F.linear i j * κ j) + num (Λ.idx (.off i)) cs₀)
        (∑ j, F.linear i j * F.den * (fieldsM k r v j : ℤ))
      constructor
      · have := abs_le.1 (show |(∑ j, F.linear i j * κ j) + num (Λ.idx (.off i)) cs₀ +
            ∑ j, F.linear i j * F.den * (fieldsM k r v j : ℤ)| ≤ 2 ^ (cs₀.length - 1) by linarith)
        linarith [this.1]
      · have := le_abs_self ((∑ j, F.linear i j * κ j) + num (Λ.idx (.off i)) cs₀ +
            ∑ j, F.linear i j * F.den * (fieldsM k r v j : ℤ))
        linarith
    obtain ⟨-, -, o₃⟩ := outList_spec Λ F κ (List.finRange m) (List.nodup_finRange m) ne₂ hrange
    have hout : (phaseC Λ F κ).out cs ω = (outAll Λ F κ).out c₂ := by
      simp only [phaseC, RStage.cond, hb, e0, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hused : (phaseC Λ F κ).used cs ω = (restR Λ).used c₁ ω := by
      simp only [phaseC, RStage.cond, hb, hu₁, Bool.false_eq_true, ↓reduceIte]
      simp only [RStage.seq, RStage.ofStage, constR, zero_add, add_zero, shiftBits_zero_eq]
      rfl
    have hbit : (phaseC Λ F κ).bit cs ω = true := by
      simp only [phaseC, RStage.cond, hb, e0, Bool.false_eq_true, ↓reduceIte]
      rfl
    refine ⟨by rw [hbit]; simp [ha], ?_, fun _ i => ?_⟩
    · rw [hused, ite_eq_left_iff.2 (fun h => absurd ha h), hd, r₄, Fin.sum_univ_def]
    · rw [hout]
      have := o₃ i (List.mem_finRange i)
      have ho : (outAll Λ F κ).out c₂ = (seqList ((List.finRange m).map (outK Λ F κ))).out c₂ :=
        rfl
      rw [ho, this, hval]
  · have hb : (rejectR Λ F κ).bit cs ω = true := by rw [hacc]; simp [ha]
    refine ⟨?_, ?_, fun h => absurd h ha⟩
    · simp only [phaseC, RStage.cond, hb, ↓reduceIte, constR, RStage.ofStage, constStage]
      simp [ha]
    · simp only [phaseC, RStage.cond, hb, ↓reduceIte, constR, RStage.ofStage, hu₁]
      simp [ha]

end phaseC

/-! ### The program for one box -/

section boxProg

open Padding Prefix

variable {d m : ℕ} (Λ : Layout w d m) (F : Shape d m) (κ : Fin d → ℕ)

/-- Procedure 4 for one normalized box on its prepared tape: preparation, rounds, decision. -/
def boxR : RStage w := (RStage.ofStage (prepAll Λ F κ)).seq ((phaseB Λ F κ).seq (phaseC Λ F κ))

/-- A bound on the time per cell of the preparation of one field. -/
def prepKK (j : Fin d) : ℕ :=
  36 * affBound (Pi.single (Λ.idx (.wid j)) 1) (-1 - κ j) + 11 * w + 24 +
    (36 * F.den + 11 * w + 42 + (11 * w + 42 + (36 * affBound (0 : Fin w → ℤ) 0 + 11 * w + 24)))

/-- A bound on the time per cell of the preparation. -/
def prepAllK : ℕ := Finset.univ.sup (prepKK Λ F κ) * d + 3

theorem linTime_prepAll : LinTime (prepAll Λ F κ) (prepAllK Λ F κ) := by
  have := linTime_seqList ((List.finRange d).map (prepK Λ F κ))
    (fun _ => Finset.univ.sup (prepKK Λ F κ)) (fun S hS => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
      exact ((linTime_affine _ _ _).seq ((linTime_divide _ _ _).seq
        ((linTime_len _ _).seq (linTime_affine _ _ _)))).mono
        (Finset.le_sup (f := prepKK Λ F κ) (Finset.mem_univ j)))
  refine this.mono (le_of_eq ?_)
  have : ∀ (L : List (Fin d)), ((L.map (prepK Λ F κ)).map
      fun _ => Finset.univ.sup (prepKK Λ F κ)).sum = Finset.univ.sup (prepKK Λ F κ) * L.length := by
    intro L; induction L with
    | nil => simp
    | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
  rw [this, List.length_finRange]; rfl

/-- The thresholds of the box computed from the widths and the offsets on the input tape. -/
def thrIn (W : Fin d → ℕ) (cs : List (Cell w)) (ρ : Fin (d + m)) : ℤ :=
  thrConst F κ ρ + Fin.append (fun j => (lastOf F κ (W j) j : ℤ))
    (fun i => num (Λ.idx (.off i)) cs) ρ

/-- The field lengths of the box. -/
def lensOf (W : Fin d → ℕ) (j : Fin d) : ℕ := (lastOf F κ (W j) j).size

theorem boxR_spec {cs : List (Cell w)} (hm : Marked cs) (W : Fin d → ℕ)
    (hw : ∀ j, num (Λ.idx (.wid j)) cs = W j) (hκ : ∀ j, κ j < W j)
    (hWR : ∀ j, (W j : ℤ) < 2 ^ (cs.length - 1))
    (hRoom : ∀ ρ, |thrIn Λ F κ W cs ρ| + ∑ j, |rowA F ρ j| * 2 ^ lensOf F κ W j <
      2 ^ (cs.length - 1))
    (hO : OutRoom Λ F κ (lensOf F κ W) cs) (v : ℕ → Bool) :
    let k := lensOf F κ W
    let r := decisionRound (rowA F) (thrIn Λ F κ W cs) k (wordOf k v)
    let acc := outcome (rowA F) (thrIn Λ F κ W cs) k (wordOf k v) = .accept
    (boxR Λ F κ).bit cs v = decide acc ∧
    (boxR Λ F κ).used cs v = readLen k r + (if acc then ∑ j, (k j - r) else 0) ∧
    (acc → ∀ i, num (Λ.idx (.out i)) ((boxR Λ F κ).out cs v) =
      ((∑ j, F.linear i j * κ j) + num (Λ.idx (.off i)) cs +
        ∑ j, F.linear i j * F.den * (fieldsM k r v j : ℤ)) / F.den) ∧
    (boxR Λ F κ).time cs v ≤
      prepAllK Λ F κ * cs.length + (r + 1) * ((testK Λ F κ + roundK Λ F κ + 9) * cs.length) +
        phaseCK Λ F κ * cs.length := by
  intro k r acc
  have hne : cs ≠ [] := by obtain ⟨_, _, rfl, -⟩ := hm; simp
  obtain ⟨l₀, t₀, v₀⟩ := prepList_spec Λ F κ W (List.finRange d) (List.nodup_finRange d) hm
    (fun j _ => hw j) hκ hWR
  have hpa : prepAll Λ F κ = seqList ((List.finRange d).map (prepK Λ F κ)) := rfl
  rw [← hpa] at l₀ t₀ v₀
  set cs₀ := (prepAll Λ F κ).out cs
  have hm₀ : Marked cs₀ := (prepAll Λ F κ).marked cs hm
  have hk : ∀ j, k j < cs₀.length := fun j => by
    rw [l₀]
    have h1 : lastOf F κ (W j) j < 2 ^ (cs.length - 1) := by
      have : lastOf F κ (W j) j ≤ W j := (Nat.div_le_self _ _).trans (by omega)
      have h2 := hWR j
      have : ((lastOf F κ (W j) j : ℕ) : ℤ) < 2 ^ (cs.length - 1) := by
        exact lt_of_le_of_lt (by exact_mod_cast this) h2
      exact_mod_cast this
    have := Nat.size_le.2 h1
    have : 1 ≤ cs.length := one_le_of_marked hm
    show (lastOf F κ (W j) j).size < _
    omega
  have hoff : ∀ i, track (Λ.idx (.off i)) cs₀ = track (Λ.idx (.off i)) cs := fun i =>
    t₀ _ (fun j _ h => by rcases h with h | h | h | h <;> exact absurd (Λ.inj h) (by simp))
  have hthr : thrOf Λ F κ cs₀ = thrIn Λ F κ W cs := by
    funext ρ
    rw [thrOf_eq, thrIn]
    congr 1
    refine Fin.addCases (fun j => ?_) (fun i => ?_) ρ
    · simp only [Fin.append_left]; exact (v₀ j (List.mem_finRange j)).1
    · simp only [Fin.append_right]; rw [num_congr (hoff i)]
  have h0 : FieldsAt Λ k (v := v) 0 cs₀ := by
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rw [(v₀ j (List.mem_finRange j)).2.1, l₀]; rfl
    · rw [(v₀ j (List.mem_finRange j)).2.2, l₀]
      simp only [Nat.sub_zero, List.take_zero, List.reverse_nil, List.append_nil]
      rw [← List.replicate_add]; congr 1
      have := hk j; rw [l₀] at this; show cs.length = k j + (cs.length - k j); omega
  have hR : Room Λ F κ k cs₀ := fun ρ => by rw [hthr, l₀]; exact hRoom ρ
  have hO₀ : OutRoom Λ F κ k cs₀ := fun i => by rw [num_congr (hoff i), l₀]; exact hO i
  have hrnd : rnd Λ F κ k v cs₀ = r := by unfold rnd; rw [hthr]
  obtain ⟨b₁, b₂, b₃, b₄⟩ := phaseB_spec Λ F κ k v hm₀ hk hR h0
  rw [hrnd] at b₁ b₃ b₄
  set c₁ := (phaseB Λ F κ).out cs₀ v
  have hP : PairInv Λ k v cs₀ (rnd Λ F κ k v cs₀) c₁ := by rw [hrnd]; exact b₁
  obtain ⟨p₁, p₂, p₃⟩ := phaseC_spec Λ F κ k v b₂ hk hR hO₀ hP
  simp only [hrnd, hthr] at p₁ p₂ p₃
  have e1 : shiftBits ((phaseB Λ F κ).used cs₀ v) v = shiftBits (readLen k r) v := by rw [b₃]
  have hsv : shiftBits 0 v = v := shiftBits_zero_eq v
  have hb : (boxR Λ F κ).bit cs v = (phaseC Λ F κ).bit c₁ (shiftBits (readLen k r) v) := by
    have : (boxR Λ F κ).bit cs v = ((phaseB Λ F κ).seq (phaseC Λ F κ)).bit cs₀ (shiftBits 0 v) :=
      rfl
    rw [this, hsv]
    show (phaseC Λ F κ).bit c₁ (shiftBits ((phaseB Λ F κ).used cs₀ v) v) = _
    rw [e1]
  have hu : (boxR Λ F κ).used cs v = (phaseB Λ F κ).used cs₀ v +
      (phaseC Λ F κ).used c₁ (shiftBits (readLen k r) v) := by
    have : (boxR Λ F κ).used cs v =
        0 + ((phaseB Λ F κ).seq (phaseC Λ F κ)).used cs₀ (shiftBits 0 v) := rfl
    rw [this, hsv, zero_add]
    show (phaseB Λ F κ).used cs₀ v + (phaseC Λ F κ).used c₁
      (shiftBits ((phaseB Λ F κ).used cs₀ v) v) = _
    rw [e1]
  have ho : (boxR Λ F κ).out cs v = (phaseC Λ F κ).out c₁ (shiftBits (readLen k r) v) := by
    have : (boxR Λ F κ).out cs v = ((phaseB Λ F κ).seq (phaseC Λ F κ)).out cs₀ (shiftBits 0 v) :=
      rfl
    rw [this, hsv]
    show (phaseC Λ F κ).out c₁ (shiftBits ((phaseB Λ F κ).used cs₀ v) v) = _
    rw [e1]
  have ht : (boxR Λ F κ).time cs v = (prepAll Λ F κ).time cs + ((phaseB Λ F κ).time cs₀ v +
      (phaseC Λ F κ).time c₁ (shiftBits (readLen k r) v)) := by
    have : (boxR Λ F κ).time cs v = (prepAll Λ F κ).time cs +
        ((phaseB Λ F κ).seq (phaseC Λ F κ)).time cs₀ (shiftBits 0 v) := rfl
    rw [this, hsv]
    show _ + ((phaseB Λ F κ).time cs₀ v + (phaseC Λ F κ).time c₁
      (shiftBits ((phaseB Λ F κ).used cs₀ v) v)) = _
    rw [e1]
  refine ⟨by rw [hb, p₁], by rw [hu, b₃, p₂], fun ha i => ?_, ?_⟩
  · rw [ho, p₃ ha i, num_congr (hoff i)]
  · rw [ht]
    have tp := (linTime_prepAll Λ F κ cs hm).1
    have tc := (rlinTime_phaseC Λ F κ c₁ (shiftBits (readLen k r) v) b₂).1
    rw [b₁.1, l₀] at tc
    rw [l₀] at b₄
    omega

end boxProg

/-! ### Room from a sign extension -/

section room

theorem two_pow_size_le (x : ℕ) : 2 ^ x.size ≤ 2 * x + 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · obtain ⟨s, hs⟩ : ∃ s, x.size = s + 1 :=
      ⟨x.size - 1, (Nat.succ_pred_eq_of_pos (Nat.size_pos.2 hx)).symm⟩
    have : 2 ^ s ≤ x := Nat.lt_size.1 (by omega)
    rw [hs, pow_succ]; omega

variable {d m : ℕ} (Λ : Layout w d m) (F : Shape d m) (κ : Fin d → ℕ)

theorem two_pow_lensOf_le (W : Fin d → ℕ) (hκ : ∀ j, κ j < W j) (j : Fin d) :
    (2 : ℤ) ^ lensOf F κ W j ≤ 2 * W j := by
  have h1 := two_pow_size_le (lastOf F κ (W j) j)
  have h2 : lastOf F κ (W j) j ≤ W j - 1 := (Nat.div_le_self _ _).trans (by omega)
  have := hκ j
  have : 2 ^ lensOf F κ W j ≤ 2 * W j := by unfold lensOf; omega
  exact_mod_cast this

/-- The number of extension cells: `2 ^ (D + 2) ≥ 2 D + 1`. -/
def extCells : ℕ := F.den + 2

theorem two_den_add_one_le : (2 * F.den + 1 : ℤ) ≤ 2 ^ extCells F := by
  unfold extCells
  have : 2 * F.den + 1 ≤ 2 ^ (F.den + 2) := by
    have := Nat.lt_two_pow_self (n := F.den)
    rw [pow_add]; omega
  exact_mod_cast this

/-- The rows of the normalized box against the bound of the fit. -/
theorem room_of_fits {cs : List (Cell w)} (hne : cs ≠ []) (W : Fin d → ℕ) (g : Fin m → ℤ)
    (hw : ∀ j, num (Λ.idx (.wid j)) cs = W j) (ho : ∀ i, num (Λ.idx (.off i)) cs = g i)
    (hκ : ∀ j, κ j < W j)
    (hW : ∀ j, (W j : ℤ) < 2 ^ (cs.length - 1))
    (hg : ∀ i, |g i| + ∑ j, |F.linear i j| * (2 * W j) < 2 ^ (cs.length - 1)) :
    let cs' := extOut (extCells F) cs
    (∀ j, num (Λ.idx (.wid j)) cs' = W j) ∧ (∀ j, (W j : ℤ) < 2 ^ (cs'.length - 1)) ∧
    (∀ ρ, |thrIn Λ F κ W cs' ρ| + ∑ j, |rowA F ρ j| * 2 ^ lensOf F κ W j <
      2 ^ (cs'.length - 1)) ∧
    OutRoom Λ F κ (lensOf F κ W) cs' := by
  intro cs'
  have hn : 1 ≤ cs.length := List.length_pos_iff.2 hne
  have hw' : ∀ j, num (Λ.idx (.wid j)) cs' = W j := fun j => by
    rw [num_extOut _ hne (Λ.ne_zero _), hw]
  have ho' : ∀ i, num (Λ.idx (.off i)) cs' = g i := fun i => by
    rw [num_extOut _ hne (Λ.ne_zero _), ho]
  have hlen : cs'.length - 1 = (cs.length - 1) + extCells F := by
    show (extOut (extCells F) cs).length - 1 = _
    rw [length_extOut]; omega
  have hP : (2 : ℤ) ^ (cs'.length - 1) = 2 ^ (cs.length - 1) * 2 ^ extCells F := by
    rw [hlen, pow_add]
  have hD := two_den_add_one_le F
  have h2 := two_pow_lensOf_le F κ W hκ
  have hpos : (0 : ℤ) < 2 ^ (cs.length - 1) := by positivity
  have h4 : (4 : ℤ) ≤ 2 ^ extCells F := by
    have : (2 : ℤ) ^ 2 ≤ 2 ^ extCells F := pow_le_pow_right₀ (by norm_num) (by unfold extCells; omega)
    simpa using this
  -- the bound for a row of `G`
  have hG : ∀ i, |(∑ j, F.linear i j * κ j) + g i| + ∑ j, |F.linear i j * F.den| *
      2 ^ lensOf F κ W j < 2 ^ (cs.length - 1) * 2 ^ extCells F := by
    intro i
    have e1 : |(∑ j, F.linear i j * κ j) + g i| ≤ |g i| + ∑ j, |F.linear i j| * W j := by
      refine (abs_add_le _ _).trans ?_
      rw [add_comm]
      refine add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => ?_)) _
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hκ j).le) (abs_nonneg _)
    have e2 : ∑ j, |F.linear i j * F.den| * 2 ^ lensOf F κ W j ≤
        F.den * ∑ j, |F.linear i j| * (2 * W j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, Nat.abs_cast]
      have := h2 j
      have : (0 : ℤ) ≤ |F.linear i j| * F.den := by positivity
      nlinarith
    have e3 : (0 : ℤ) ≤ ∑ j, |F.linear i j| * W j := by positivity
    have e4 : ∑ j, |F.linear i j| * (2 * W j) = 2 * ∑ j, |F.linear i j| * W j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have hgi := hg i
    rw [e4] at hgi e2
    have hab : (0 : ℤ) ≤ |g i| := abs_nonneg _
    have hDn : (0 : ℤ) ≤ F.den := by positivity
    nlinarith
  refine ⟨hw', fun j => ?_, fun ρ => ?_, fun i => ?_⟩
  · rw [hP]; nlinarith [hW j]
  · rw [hP]
    refine Fin.addCases (fun j => ?_) (fun i => ?_) ρ
    · have et : thrIn Λ F κ W cs' (Fin.castAdd m j) = lastOf F κ (W j) j := by
        simp [thrIn, thrConst]
      have er : ∑ j', |rowA F (Fin.castAdd m j) j'| * (2 : ℤ) ^ lensOf F κ W j' =
          2 ^ lensOf F κ W j := by
        simp only [rowA, Fin.append_left]
        rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
        simp
      rw [et, er, Nat.abs_cast]
      have h3 : (lastOf F κ (W j) j : ℤ) ≤ W j := by
        have : lastOf F κ (W j) j ≤ W j := (Nat.div_le_self _ _).trans (by omega)
        exact_mod_cast this
      nlinarith [hW j, h2 j]
    · have et : thrIn Λ F κ W cs' (Fin.natAdd d i) = (∑ j, F.linear i j * κ j) + g i := by
        simp [thrIn, thrConst, ho']
      have er : ∑ j, |rowA F (Fin.natAdd d i) j| * (2 : ℤ) ^ lensOf F κ W j =
          ∑ j, |F.linear i j * F.den| * 2 ^ lensOf F κ W j := by
        simp [rowA, abs_neg]
      rw [et, er]; exact hG i
  · rw [ho', hP]; exact hG i

end room

/-! ### One branch of a family: the normalized boxes of a prepared box -/

/-- A prepared box: a marked tape with the widths and offsets of an affine box on the tracks of a
fixed layout, fitting the tape as in the plain trial. -/
structure FairBox (m : ℕ) where
  w : ℕ
  [nz : NeZero w]
  d : ℕ
  Λ : Layout w d m
  F : Shape d m
  B : BoxData d m
  cs : List (Cell w)
  enc : Encodes Λ B cs
  fit : Fits F B cs.length

attribute [instance] FairBox.nz

namespace FairBox

open Padding Prefix Boundary

variable {m : ℕ} (X : FairBox m)

/-- The affine box carried by the tape. -/
def affine : AffineBox m where
  dim := X.d
  width := X.B.width
  width_pos := X.B.width_pos
  den := X.F.den
  den_pos := X.F.den_pos
  offset := X.B.offset
  linear := X.F.linear

/-- The program of the normalized box with residue key `κ`: a sign extension, then `boxR`. -/
def prog (κ : Normalize.Key X.affine) : RStage X.w :=
  (RStage.ofStage (extendBy (extCells X.F))).seq (boxR X.Λ X.F κ.val)

/-- The tape after the extension. -/
def ext : List (Cell X.w) := extOut (extCells X.F) X.cs

theorem lensOf_eq (κ : Normalize.Key X.affine) :
    lensOf X.F κ.val X.B.width = lens (normBox X.affine κ).box := by
  funext j
  simp only [lensOf, lens, normBox, Normalize.rect, Normalize.side, Padding.fieldLen, lastOf,
    Nat.add_sub_cancel]
  rfl

theorem rowA_eq (κ : Normalize.Key X.affine) : rowA X.F = (normBox X.affine κ).rows := by
  funext ρ
  rfl

theorem thrIn_eq (κ : Normalize.Key X.affine) :
    thrIn X.Λ X.F κ.val X.B.width X.ext = (normBox X.affine κ).thr := by
  have hne : X.cs ≠ [] := by obtain ⟨_, _, h, -⟩ := X.enc.marked; simp [h]
  funext ρ
  simp only [normBox, normThr]
  refine Fin.addCases (fun j => ?_) (fun i => ?_) ρ
  · simp only [thrIn, thrConst, Fin.append_left, zero_add, lastOf, Normalize.side]
    have : (X.B.width j - 1 - (κ.val j)) / X.F.den + 1 - 1 =
        (X.B.width j - 1 - (κ.val j)) / X.F.den := Nat.add_sub_cancel _ _
    erw [Fin.append_left]
    push_cast; ring_nf; rfl
  · simp only [thrIn, thrConst, Fin.append_right]
    rw [ext, num_extOut _ hne (X.Λ.ne_zero _), X.enc.offset i]
    simp [AffineBox.numer, affine, Matrix.mulVec, dotProduct, add_comm]
    rfl

theorem out_eq (κ : Normalize.Key X.affine) (z : Fin X.d → ℕ) (i : Fin m) :
    (((∑ j, X.F.linear i j * (κ.val j : ℤ)) + X.B.offset i +
      ∑ j, X.F.linear i j * X.F.den * (z j : ℤ)) / X.F.den).toNat =
      (normBox X.affine κ).box.out z i := by
  show _ = ((X.affine.numer (Normalize.lift X.affine κ z) i) / X.affine.den).toNat
  congr 2
  simp only [affine, AffineBox.numer, Normalize.lift, Pi.add_apply, Matrix.mulVec, dotProduct]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib]
  have e : ∀ x : Fin X.d, X.F.linear i x * ((X.F.den : ℤ) * (z x : ℤ)) =
      X.F.linear i x * X.F.den * z x := fun x => by ring
  simp only [e]
  rw [add_comm (∑ x, X.F.linear i x * ((κ.val x : ℕ) : ℤ)) (X.B.offset i), add_assoc]
  rfl

theorem key_lt (κ : Normalize.Key X.affine) (j : Fin X.d) : κ.val j < X.B.width j :=
  (Finset.mem_filter.1 κ.property).2 j

/-- A bound on the time per cell of the program of key `κ`. -/
def K (κ : Normalize.Key X.affine) : ℕ :=
  prepAllK X.Λ X.F κ.val + (testK X.Λ X.F κ.val + roundK X.Λ X.F κ.val + 9) +
    phaseCK X.Λ X.F κ.val + (4 * X.w + (2 * (extCells X.F * X.w + X.w) + 3))

theorem prog_spec (κ : Normalize.Key X.affine) (v : ℕ → Bool) :
    let R := normBox X.affine κ
    let k := lens R.box
    let r := decisionRound R.rows R.thr k (wordOf k v)
    let acc := outcome R.rows R.thr k (wordOf k v) = .accept
    (X.prog κ).bit X.cs v = decide acc ∧
    (X.prog κ).used X.cs v = readLen k r + (if acc then ∑ j, (k j - r) else 0) ∧
    (acc → (fun i => (num (X.Λ.idx (.out i)) ((X.prog κ).out X.cs v)).toNat) =
      R.box.out (fieldsM k r v)) ∧
    (X.prog κ).time X.cs v ≤ X.K κ * (X.cs.length + extCells X.F) * (r + 1) := by
  intro R k r acc
  have hm := X.enc.marked
  have hne : X.cs ≠ [] := by obtain ⟨_, _, h, -⟩ := hm; simp [h]
  obtain ⟨e₁, e₂, e₃, e₄⟩ := room_of_fits X.Λ X.F κ.val hne X.B.width X.B.offset X.enc.width
    X.enc.offset (X.key_lt κ) X.fit.1 X.fit.2
  have hme : Marked X.ext := (extendBy (extCells X.F)).marked X.cs hm
  obtain ⟨b₁, b₂, b₃, b₄⟩ := boxR_spec X.Λ X.F κ.val hme X.B.width e₁ (X.key_lt κ) e₂ e₃ e₄ v
  rw [X.lensOf_eq κ, X.thrIn_eq κ] at b₁ b₂ b₃ b₄
  have hsv : shiftBits 0 v = v := shiftBits_zero_eq v
  have hb : (X.prog κ).bit X.cs v = (boxR X.Λ X.F κ.val).bit X.ext v := by
    have : (X.prog κ).bit X.cs v = (boxR X.Λ X.F κ.val).bit X.ext (shiftBits 0 v) := rfl
    rw [this, hsv]
  have hu : (X.prog κ).used X.cs v = (boxR X.Λ X.F κ.val).used X.ext v := by
    have : (X.prog κ).used X.cs v = 0 + (boxR X.Λ X.F κ.val).used X.ext (shiftBits 0 v) := rfl
    rw [this, hsv, zero_add]
  have ho : (X.prog κ).out X.cs v = (boxR X.Λ X.F κ.val).out X.ext v := by
    have : (X.prog κ).out X.cs v = (boxR X.Λ X.F κ.val).out X.ext (shiftBits 0 v) := rfl
    rw [this, hsv]
  have ht : (X.prog κ).time X.cs v = (extendBy (extCells X.F)).time X.cs +
      (boxR X.Λ X.F κ.val).time X.ext v := by
    have : (X.prog κ).time X.cs v = (extendBy (extCells X.F)).time X.cs +
        (boxR X.Λ X.F κ.val).time X.ext (shiftBits 0 v) := rfl
    rw [this, hsv]
  have hrow := X.rowA_eq κ
  rw [hrow] at b₁ b₂ b₃ b₄
  refine ⟨by rw [hb]; exact b₁, by rw [hu]; exact b₂, fun ha => ?_, ?_⟩
  · funext i
    rw [ho, b₃ ha i, ext, num_extOut _ hne (X.Λ.ne_zero _), X.enc.offset i]
    exact X.out_eq κ _ i
  · rw [ht]
    have hl : X.ext.length = X.cs.length + extCells X.F := length_extOut _ _
    rw [hl] at b₄
    have b₄' : (boxR X.Λ X.F κ.val).time X.ext v ≤
        prepAllK X.Λ X.F κ.val * (X.cs.length + extCells X.F) +
          (r + 1) * ((testK X.Λ X.F κ.val + roundK X.Λ X.F κ.val + 9) *
            (X.cs.length + extCells X.F)) +
          phaseCK X.Λ X.F κ.val * (X.cs.length + extCells X.F) := b₄
    have hn : 1 ≤ X.cs.length + extCells X.F := by
      have := List.length_pos_iff.2 hne; omega
    show (4 * X.w + (2 * (extCells X.F * X.w + X.w) + 3)) + _ ≤ _
    unfold K
    set n' := X.cs.length + extCells X.F
    set P := prepAllK X.Λ X.F κ.val
    set T := testK X.Λ X.F κ.val + roundK X.Λ X.F κ.val + 9
    set C := phaseCK X.Λ X.F κ.val
    set E := 4 * X.w + (2 * (extCells X.F * X.w + X.w) + 3)
    have h1 : 1 ≤ n' * (r + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : (P + T + C + E) * n' * (r + 1) =
        P * (n' * (r + 1)) + (r + 1) * (T * n') + C * (n' * (r + 1)) + E * (n' * (r + 1)) := by
      ring
    rw [this]
    have a1 : P * n' ≤ P * (n' * (r + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
    have a2 : C * n' ≤ C * (n' * (r + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
    have a3 : E ≤ E * (n' * (r + 1)) := Nat.le_mul_of_pos_right _ (by omega)
    omega

end FairBox

/-! ### The family trial -/

section family

open Padding Prefix Boundary

/-- A stage that draws bits only depends on the bits it reads. -/
theorem rstage_determined (S : RStage w) {cs : List (Cell w)} (hcs : Marked cs) {v v' : ℕ → Bool}
    (e : ∀ i < S.used cs v, v i = v' i) :
    S.out cs v' = S.out cs v ∧ S.bit cs v' = S.bit cs v ∧ S.used cs v' = S.used cs v ∧
      S.time cs v' = S.time cs v := by
  have r := S.runs hcs [] false v
  have r' := S.runs hcs [] false v'
  obtain ⟨ht, hu, hc⟩ := (r.replay e).unique r'
  simp only [Cost.Tape.mk.injEq] at ht
  have ho := rest_inj (Nat.pos_of_neZero w) ht.1
  exact ⟨ho, ht.2.2, hu, hc⟩

variable {m : ℕ}

/-- A branch of a family: a prepared box with a residue key. -/
abbrev Pair (m : ℕ) := Σ X : FairBox m, Normalize.Key X.affine

/-- The row-tested normalized box of a branch. -/
def Pair.row (p : Pair m) : RowBox (Fin m → ℕ) := normBox p.1.affine p.2

variable (ps : List (Pair m))

/-- The row-tested boxes of the branches. -/
def rowsOf : List (RowBox (Fin m → ℕ)) := ps.map Pair.row

theorem rowsOf_getElem? (i : ℕ) : (rowsOf ps)[i]? = (ps[i]?).map Pair.row := by
  simp [rowsOf]

/-- The stream of the branch program: after the header and the padding. -/
def bstream (p : Pair m) (ω : ℕ → Bool) : ℕ → Bool :=
  shiftBits (hdrLen (rowsOf ps) + padLen (rowsOf ps) p.row) ω

/-- The family trial: read the header, stop on an unused index; read the padding bit by bit, stop
at the first `1`; run the program of the chosen branch. -/
def machT : Trial (Fin m → ℕ) where
  result ω :=
    match ps[hdr (rowsOf ps) ω]? with
    | none => none
    | some p =>
      match padOne (rowsOf ps) p.row ω with
      | some _ => none
      | none =>
        if (p.1.prog p.2).bit p.1.cs (bstream ps p ω) then
          some fun i => (num (p.1.Λ.idx (.out i))
            ((p.1.prog p.2).out p.1.cs (bstream ps p ω))).toNat
        else none
  used ω :=
    match ps[hdr (rowsOf ps) ω]? with
    | none => hdrLen (rowsOf ps)
    | some p =>
      match padOne (rowsOf ps) p.row ω with
      | some t => hdrLen (rowsOf ps) + t + 1
      | none => hdrLen (rowsOf ps) + padLen (rowsOf ps) p.row +
          (p.1.prog p.2).used p.1.cs (bstream ps p ω)
  cost ω := hdrLen (rowsOf ps) + 1 +
    match ps[hdr (rowsOf ps) ω]? with
    | none => 0
    | some p =>
      match padOne (rowsOf ps) p.row ω with
      | some t => t + 1
      | none => padLen (rowsOf ps) p.row + (p.1.prog p.2).time p.1.cs (bstream ps p ω)
  determined ω ω' h := by
    have hh : hdr (rowsOf ps) ω' = hdr (rowsOf ps) ω := hdr_congr _ fun i hi => h i (by
      split <;> [omega; (split <;> omega)])
    simp only [hh]
    cases hp : ps[hdr (rowsOf ps) ω]? with
    | none => simp
    | some p =>
      simp only [hp] at h
      cases ht : padOne (rowsOf ps) p.row ω with
      | some t =>
        simp only [ht] at h
        dsimp only
        rw [padOne_congr_some _ ht h, ht]
        simp
      | none =>
        simp only [ht] at h
        dsimp only
        rw [padOne_congr _ fun i hi => h i (by omega), ht]
        have hb : ∀ i < (p.1.prog p.2).used p.1.cs (bstream ps p ω),
            bstream ps p ω i = bstream ps p ω' i := fun i hi => h _ (by omega)
        obtain ⟨d₁, d₂, d₃, d₄⟩ := rstage_determined (p.1.prog p.2) p.1.enc.marked hb
        simp [d₁, d₂, d₃, d₄]

theorem mem_of_getElem? {i : ℕ} {p : Pair m} (hp : ps[i]? = some p) : p.row ∈ rowsOf ps :=
  List.mem_map.2 ⟨p, List.mem_of_getElem? hp, rfl⟩

theorem rowsOf_hdr {ω : ℕ → Bool} {p : Pair m} (hp : ps[hdr (rowsOf ps) ω]? = some p) :
    (rowsOf ps)[hdr (rowsOf ps) ω]? = some p.row := by
  rw [rowsOf_getElem?, hp]; rfl

theorem machT_spec (ω : ℕ → Bool) :
    (machT ps).used ω = usedOf (rowsOf ps) ω ∧ (machT ps).result ω = machResult (rowsOf ps) ω := by
  cases hp : ps[hdr (rowsOf ps) ω]? with
  | none =>
    have hr : (rowsOf ps)[hdr (rowsOf ps) ω]? = none := by rw [rowsOf_getElem?, hp]; rfl
    simp only [machT, usedOf, machResult, hp, hr]
    simp
  | some p =>
    have hr := rowsOf_hdr ps hp
    have hmem := mem_of_getElem? ps hp
    cases ht : padOne (rowsOf ps) p.row ω with
    | some t =>
      simp only [machT, usedOf, machResult, hp, hr, ht]
      simp
    | none =>
      obtain ⟨g₁, g₂, g₃, -⟩ := p.1.prog_spec p.2 (bstream ps p ω)
      have hv : verdict (rowsOf ps) p.row ω = outcome p.row.rows p.row.thr (lens p.row.box)
          (wordOf (lens p.row.box) (bstream ps p ω)) := rfl
      have hd : dRound (rowsOf ps) p.row ω = decisionRound p.row.rows p.row.thr (lens p.row.box)
          (wordOf (lens p.row.box) (bstream ps p ω)) := rfl
      simp only [machT, usedOf, machResult, hp, hr, ht]
      rw [hv, hd]
      by_cases ha : outcome p.row.rows p.row.thr (lens p.row.box)
          (wordOf (lens p.row.box) (bstream ps p ω)) = .accept
      · have e1 : (p.1.prog p.2).bit p.1.cs (bstream ps p ω) = true := by
          rw [g₁]; exact decide_eq_true ha
        simp only [Pair.row] at ha g₂ g₃ ⊢
        refine ⟨?_, ?_⟩
        · rw [g₂]
          simp only [ha, ↓reduceIte]
          have h1 := padLen_add (rowsOf ps) hmem
          have h2 := readLen_add_sum (lens (normBox p.1.affine p.2).box)
            (decisionRound (normBox p.1.affine p.2).rows (normBox p.1.affine p.2).thr
              (lens (normBox p.1.affine p.2).box)
              (wordOf (lens (normBox p.1.affine p.2).box) (bstream ps p ω)))
          simp only [Pair.row] at h1
          rw [len_eq, ← h1, boxLen_eq_sum, ← h2]
          ring
        · simp only [e1, ha, ↓reduceIte, g₃ ha]
          rfl
      · have e1 : (p.1.prog p.2).bit p.1.cs (bstream ps p ω) = false := by
          rw [g₁]; exact decide_eq_false ha
        simp only [Pair.row] at ha g₂ ⊢
        refine ⟨?_, ?_⟩
        · rw [g₂]; simp only [ha, ↓reduceIte, add_zero]
        · simp [e1, ha]

theorem machT_cost {A : ℕ} (hA : ∀ p ∈ ps, p.1.K p.2 * (p.1.cs.length + extCells p.1.F) ≤ A)
    (ω : ℕ → Bool) :
    (machT ps).cost ω ≤ (len (rowsOf ps) + 2 + A) * (cmpOf (rowsOf ps) ω + 1) := by
  have hL : hdrLen (rowsOf ps) ≤ len (rowsOf ps) := by rw [len_eq]; omega
  cases hp : ps[hdr (rowsOf ps) ω]? with
  | none =>
    have hr : (rowsOf ps)[hdr (rowsOf ps) ω]? = none := by rw [rowsOf_getElem?, hp]; rfl
    simp only [machT, cmpOf, hp, hr]
    nlinarith
  | some p =>
    have hr := rowsOf_hdr ps hp
    have hmem := mem_of_getElem? ps hp
    have hpad : padLen (rowsOf ps) p.row + hdrLen (rowsOf ps) ≤ len (rowsOf ps) := by
      have := padLen_add (rowsOf ps) hmem; rw [len_eq]; omega
    cases ht : padOne (rowsOf ps) p.row ω with
    | some t =>
      have := ((padOne_eq_some (rowsOf ps)).1 ht).2.1
      simp only [machT, cmpOf, hp, hr, ht]
      nlinarith
    | none =>
      obtain ⟨-, -, -, g₄⟩ := p.1.prog_spec p.2 (bstream ps p ω)
      have hd : dRound (rowsOf ps) p.row ω = decisionRound p.row.rows p.row.thr (lens p.row.box)
          (wordOf (lens p.row.box) (bstream ps p ω)) := rfl
      simp only [machT, cmpOf, hp, hr, ht]
      rw [hd]
      simp only [Pair.row] at g₄ ⊢
      set r := decisionRound (normBox p.1.affine p.2).rows (normBox p.1.affine p.2).thr
        (lens (normBox p.1.affine p.2).box)
        (wordOf (lens (normBox p.1.affine p.2).box) (bstream ps p ω))
      have hK := hA p (List.mem_of_getElem? hp)
      have : p.1.K p.2 * (p.1.cs.length + extCells p.1.F) * (r + 1) ≤ A * (r + 1) :=
        Nat.mul_le_mul_right _ hK
      simp only [Pair.row] at hpad
      nlinarith

/-- **Procedure 4 as a program.** For a family of prepared boxes, the trial that reads the header
and the padding bit by bit and runs the program `FairBox.prog` of the chosen branch is uniform on
the represented set, stops almost surely, reads `log₂ |S| + O(1)` bits in expectation, and its
expected total time (header, padding and program steps over all attempts) is at most
`(q + 2 + A) (2 C + 2) 2 ^ c`, with `A` a bound on `K · n` over the branches. -/
theorem machT_refinement {S : Set (Fin m → ℕ)} (h : Box.Represents ((rowsOf ps).map RowBox.box) S)
    (hS : S.Nonempty) {c d₀ : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hq : len (rowsOf ps) ≤ c + Nat.clog 2 S.ncard)
    (hp : (2⁻¹ : ℝ≥0∞) ^ c ≤ (fairTrial (rowsOf ps)).succProb)
    (hd : ∀ R ∈ rowsOf ps, R.box.dim ≤ d₀) (hC : ∀ R ∈ rowsOf ps, roundConst R.rows ≤ C)
    {A : ℕ} (hA : ∀ p ∈ ps, p.1.K p.2 * (p.1.cs.length + extCells p.1.F) ≤ A) :
    UniformOutput fairBits (machT ps).output S ∧
      fairBits {ω | (machT ps).output ω = none} = 0 ∧
      ∫⁻ ω, (machT ps).totalUsed ω ∂fairBits ≤
        ENNReal.ofReal (Real.logb 2 S.ncard +
          (c + 1 + (hdrLen (rowsOf ps) + 2 + 2 * d₀ * C) * 2 ^ c)) ∧
      ∫⁻ ω, (machT ps).totalCost ω ∂fairBits ≤
        ((len (rowsOf ps) + 2 + A : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (2 * C) + 2) *
          ENNReal.ofReal (2 ^ c) := by
  have hu : ∀ ω, (machT ps).used ω = usedOf (rowsOf ps) ω := fun ω => (machT_spec ps ω).1
  have hr : ∀ ω, (machT ps).result ω = machResult (rowsOf ps) ω := fun ω => (machT_spec ps ω).2
  obtain ⟨m₁, m₂, -, m₄⟩ := mach_refinement (rowsOf ps) hu hr h hS hC0 hq hp hd hC
  refine ⟨m₁, m₂, m₄, ?_⟩
  refine lintegral_totalCost_of_mach (rowsOf ps) hu hr hC hp fun ω => ?_
  have := machT_cost ps hA ω
  exact_mod_cast this

end family

end LinearFiber.Fair.Tape
