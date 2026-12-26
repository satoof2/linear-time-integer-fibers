module

public import LinearFiber.Padding
public import LinearFiber.Restart

/-!
# Alternative cumulative-width layout and finite truncations

Implements the two variants of the sampling chapter:

* **Alternative cumulative-width layout** (Proposition `compact`): place disjoint intervals of
  lengths `2 ^ eᵢ` consecutively in `[0, W)` where `W = ∑ᵢ 2 ^ eᵢ`, read `q' = ⌈log₂ W⌉` fair
  bits as a rank `r`, discard `r ≥ W`, locate the unique box `i` and local offset `d < 2 ^ eᵢ`,
  and decode `d` as an `eᵢ`-bit tuple of box `i`.
  - Uniqueness of rank decoding (`locate_eq_some_iff`, `existsUnique_rank`, `validRankEquiv`) and
    of length-`q'` words (`existsUnique_word`, `validWordEquiv`, `card_decode_eq_some`,
    `card_decode_isSome`).
  - Under `Box.Represents bs S` and `Box.DensityBound bs η` with `η > 0`, the total expanded
    length satisfies `W ≤ 2 ^ d₀ · η⁻¹ · |S|` (`totalExpanded_le_of_densityBound`), hence
    `2 ^ q' ≤ 2 ^ (d₀ + 1) · η⁻¹ · |S|` (`two_pow_rankLen_le_of_densityBound`), and one trial
    succeeds with probability `p = |S| / 2 ^ q' ≥ η / 2 ^ (d₀ + 1)` (`compact_succProb_real`,
    `compact_succProb`), removing the explicit box-count factor `s`.
  - Restarting `compactTrial` on fresh bits stops almost surely (`compactTrial_halts`) and
    outputs the exact uniform distribution on `S` (`compactTrial_uniform`).

* **Reliability of finite truncations**: capping independent restarts of any `Trial α` at `J₀`
  attempts (`truncOutput T J₀`).
  - Failure probability `(1 - p) ^ J₀` (`fairBits_truncOutput_none`), exponential upper bound
    `exp (-p₀ · J₀)` (`truncOutput_fail_le_exp`), and cap `J₀ ≥ ⌈p₀⁻¹ log(1 / ε)⌉` ensuring
    failure probability `≤ ε` (`truncOutput_fail_le_eps`).
  - Conditional on success within `J₀ > 0` attempts, the output distribution is identical to the
    uncapped output distribution (`cond_truncOutput_mem`, `cond_truncOutput_eq`) and remains
    exactly uniform (`uniformOutput_cond_truncOutput`).
  - Replacing failure at the cap with a fixed fallback point `x₀` yields a distribution at total
    variation distance at most `(1 - p) ^ J₀ ≤ ε` from the uncapped output law
    (`fallbackOutput_tv_le`, `fallbackOutput_tv_le_eps`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace LinearFiber.Compact

open Box

/-! ## Cumulative widths and rank layout -/

section Layout

variable {α : Type*}

/-- Expanded size `2 ^ eᵢ` of a box `B`, where `eᵢ = Padding.boxLen B`. -/
def expandedSize (B : Box α) : ℕ := 2 ^ Padding.boxLen B

/-- Total expanded length `W = ∑ᵢ 2 ^ eᵢ` of a list of boxes. -/
def totalExpanded (bs : List (Box α)) : ℕ := (bs.map expandedSize).sum

/-- Number of bits `q' = ⌈log₂ W⌉` read per trial in the cumulative layout. -/
def rankLen (bs : List (Box α)) : ℕ := Padding.fieldLen (totalExpanded bs)

/-- Left endpoint `Lᵢ = ∑_{j < i} 2 ^ eⱼ` of box `i` in the cumulative layout. -/
def offset (bs : List (Box α)) (i : ℕ) : ℕ := totalExpanded (bs.take i)

@[simp] theorem expandedSize_pos (B : Box α) : 0 < expandedSize B :=
  Nat.two_pow_pos _

theorem expandedSize_le (B : Box α) : expandedSize B ≤ 2 ^ B.dim * B.size :=
  Padding.two_pow_boxLen_le B

@[simp] theorem totalExpanded_nil : totalExpanded ([] : List (Box α)) = 0 := rfl

@[simp] theorem totalExpanded_cons (B : Box α) (bs : List (Box α)) :
    totalExpanded (B :: bs) = expandedSize B + totalExpanded bs := rfl

theorem totalExpanded_pos {bs : List (Box α)} (hs : bs ≠ []) : 0 < totalExpanded bs := by
  cases bs with
  | nil => exact absurd rfl hs
  | cons B bs =>
    rw [totalExpanded_cons]
    exact Nat.add_pos_left (expandedSize_pos B) _

theorem totalExpanded_eq_zero_iff {bs : List (Box α)} : totalExpanded bs = 0 ↔ bs = [] :=
  ⟨fun h => by_contra fun hs => (totalExpanded_pos hs).ne' h, fun h => h ▸ rfl⟩

theorem totalExpanded_le_two_pow_rankLen (bs : List (Box α)) :
    totalExpanded bs ≤ 2 ^ rankLen bs :=
  Padding.le_two_pow_fieldLen _

theorem two_pow_rankLen_lt {bs : List (Box α)} (hs : bs ≠ []) :
    2 ^ rankLen bs < 2 * totalExpanded bs :=
  Padding.two_pow_fieldLen_lt (totalExpanded_pos hs)

@[simp] theorem offset_zero (bs : List (Box α)) : offset bs 0 = 0 := rfl

@[simp] theorem offset_cons_succ (B : Box α) (bs : List (Box α)) (i : ℕ) :
    offset (B :: bs) (i + 1) = expandedSize B + offset bs i := rfl

theorem offset_succ {bs : List (Box α)} {i : ℕ} {B : Box α} (hB : bs[i]? = some B) :
    offset bs (i + 1) = offset bs i + expandedSize B := by
  induction bs generalizing i with
  | nil => simp at hB
  | cons B' bs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hB
      subst hB
      simp [offset]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hB
      simp only [offset_cons_succ, ih hB]
      omega

theorem offset_add_expandedSize_le_totalExpanded {bs : List (Box α)} {i : ℕ} {B : Box α}
    (hB : bs[i]? = some B) : offset bs i + expandedSize B ≤ totalExpanded bs := by
  induction bs generalizing i with
  | nil => simp at hB
  | cons B' bs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hB
      subst hB
      simp [offset]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hB
      have := ih hB
      simp only [offset_cons_succ, totalExpanded_cons]
      omega

/-! ## Locating a rank and decoding/encoding -/

/-- Locate the box index and local offset for rank `r` in the cumulative layout of `bs`,
returning `none` when `r ≥ totalExpanded bs`. -/
def locate : List (Box α) → ℕ → Option (ℕ × ℕ)
  | [], _ => none
  | B :: bs, r =>
    if r < expandedSize B then some (0, r)
    else (locate bs (r - expandedSize B)).map fun p => (p.1 + 1, p.2)

/-- `locate bs r = some (i, d)` iff `r` lies in the interval of box `i` at local offset `d`. -/
theorem locate_eq_some_iff {bs : List (Box α)} {r i d : ℕ} :
    locate bs r = some (i, d) ↔
      ∃ B, bs[i]? = some B ∧ d < expandedSize B ∧ r = offset bs i + d := by
  induction bs generalizing r i with
  | nil => simp [locate]
  | cons B bs ih =>
    simp only [locate]
    split_ifs with hlt
    · constructor
      · intro h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ h)
        exact ⟨B, rfl, hlt, by simp⟩
      · rintro ⟨B', hB', hd, hr⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hB'
          subst hB'
          simp only [offset_zero, zero_add] at hr
          simp [hr]
        | succ i =>
          simp only [offset_cons_succ] at hr
          omega
    · constructor
      · intro h
        rw [Option.map_eq_some_iff] at h
        obtain ⟨⟨k, d'⟩, hk, hpair⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        obtain ⟨B', hB', hd, hr⟩ := ih.1 hk
        exact ⟨B', by simpa using hB', hd, by simp only [offset_cons_succ]; omega⟩
      · rintro ⟨B', hB', hd, hr⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hB'
          subst hB'
          simp only [offset_zero, zero_add] at hr
          omega
        | succ i =>
          simp only [List.getElem?_cons_succ] at hB'
          simp only [offset_cons_succ] at hr
          rw [Option.map_eq_some_iff]
          exact ⟨(i, d), ih.2 ⟨B', hB', hd, by omega⟩, rfl⟩

/-- `locate bs r = none` iff `r ≥ totalExpanded bs`. -/
theorem locate_eq_none_iff {bs : List (Box α)} {r : ℕ} :
    locate bs r = none ↔ totalExpanded bs ≤ r := by
  induction bs generalizing r with
  | nil => simp [locate]
  | cons B bs ih =>
    simp only [locate, totalExpanded_cons]
    split_ifs with hlt
    · constructor
      · intro h; simp at h
      · intro h; omega
    · rw [Option.map_eq_none_iff, ih]
      omega

theorem locate_offset_add {bs : List (Box α)} {i d : ℕ} {B : Box α} (hB : bs[i]? = some B)
    (hd : d < expandedSize B) : locate bs (offset bs i + d) = some (i, d) :=
  locate_eq_some_iff.2 ⟨B, hB, hd, rfl⟩

/-- Uniqueness of box index and local offset for any rank. -/
theorem rank_decompose_unique {bs : List (Box α)} {i i' d d' : ℕ} {B B' : Box α}
    (hB : bs[i]? = some B) (hB' : bs[i']? = some B')
    (hd : d < expandedSize B) (hd' : d' < expandedSize B')
    (heq : offset bs i + d = offset bs i' + d') : i = i' ∧ d = d' := by
  have h₁ := locate_offset_add hB hd
  have h₂ := locate_offset_add hB' hd'
  rw [heq] at h₁
  exact Prod.mk.inj (Option.some_injective _ (h₁.symm.trans h₂))

/-- Decode a rank `r` in the cumulative-width layout: discard `r ≥ W`, otherwise subtract the
left endpoint of the selected box and decode the resulting `eᵢ`-bit local offset. -/
def decodeRank (bs : List (Box α)) (r : ℕ) : Option α :=
  match locate bs r with
  | none => none
  | some (i, d) =>
    match bs[i]? with
    | none => none
    | some B =>
      let y := Padding.decodeTuple B (Padding.toBits (Padding.boxLen B) d)
      if (∀ j, y j < B.width j) ∧ B.test y = true then some (B.out y) else none

/-- Encode a tuple `y` of box `i` as its rank `Lᵢ + ofBits (encodeTuple B y)`. -/
def encodeRank (bs : List (Box α)) (i : ℕ) (B : Box α) (y : Fin B.dim → ℕ) : ℕ :=
  offset bs i + Padding.ofBits (Padding.encodeTuple B y)

/-- Decode a bit-word by interpreting it as a binary rank. -/
def decode (bs : List (Box α)) (u : List Bool) : Option α :=
  decodeRank bs (Padding.ofBits u)

/-- Encode a tuple `y` of box `i` as a bit-word of length `rankLen bs`. -/
def encode (bs : List (Box α)) (i : ℕ) (B : Box α) (y : Fin B.dim → ℕ) : List Bool :=
  Padding.toBits (rankLen bs) (encodeRank bs i B y)

theorem ofBits_encodeTuple_lt (B : Box α) (y : Fin B.dim → ℕ) :
    Padding.ofBits (Padding.encodeTuple B y) < expandedSize B := by
  rw [expandedSize, ← Padding.length_encodeTuple B y]
  exact Padding.ofBits_lt _

theorem encodeRank_lt_totalExpanded {bs : List (Box α)} {i : ℕ} {B : Box α}
    (hB : bs[i]? = some B) (y : Fin B.dim → ℕ) :
    encodeRank bs i B y < totalExpanded bs :=
  Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (ofBits_encodeTuple_lt B y) _)
    (offset_add_expandedSize_le_totalExpanded hB)

theorem encodeRank_lt_two_pow_rankLen {bs : List (Box α)} {i : ℕ} {B : Box α}
    (hB : bs[i]? = some B) (y : Fin B.dim → ℕ) :
    encodeRank bs i B y < 2 ^ rankLen bs :=
  (encodeRank_lt_totalExpanded hB y).trans_le (totalExpanded_le_two_pow_rankLen bs)

theorem length_encode (bs : List (Box α)) (i : ℕ) (B : Box α) (y : Fin B.dim → ℕ) :
    (encode bs i B y).length = rankLen bs :=
  Padding.length_toBits _ _

/-- Ranks `r ≥ W` are discarded. -/
theorem decodeRank_eq_none_of_ge {bs : List (Box α)} {r : ℕ} (hr : totalExpanded bs ≤ r) :
    decodeRank bs r = none := by
  rw [decodeRank, locate_eq_none_iff.2 hr]

theorem decodeRank_encodeRank {bs : List (Box α)} {i : ℕ} {B : Box α} (hB : bs[i]? = some B)
    {y : Fin B.dim → ℕ} (hy : ∀ j, y j < B.width j) :
    decodeRank bs (encodeRank bs i B y) = if B.test y = true then some (B.out y) else none := by
  have hloc : locate bs (encodeRank bs i B y) =
      some (i, Padding.ofBits (Padding.encodeTuple B y)) :=
    locate_offset_add hB (ofBits_encodeTuple_lt B y)
  have hbits : Padding.toBits (Padding.boxLen B) (Padding.ofBits (Padding.encodeTuple B y)) =
      Padding.encodeTuple B y := by
    rw [← Padding.length_encodeTuple B y]
    exact Padding.toBits_ofBits _
  simp only [decodeRank, hloc, hB, hbits, Padding.decodeTuple_encodeTuple hy, hy, implies_true,
    true_and]

theorem decode_encode {bs : List (Box α)} {i : ℕ} {B : Box α} (hB : bs[i]? = some B)
    {y : Fin B.dim → ℕ} (hy : ∀ j, y j < B.width j) :
    decode bs (encode bs i B y) = if B.test y = true then some (B.out y) else none := by
  rw [decode, encode, Padding.ofBits_toBits_of_lt (encodeRank_lt_two_pow_rankLen hB y)]
  exact decodeRank_encodeRank hB hy

/-- Every rank that decodes is the rank of a unique box and valid tuple. -/
theorem eq_encodeRank_of_decodeRank_eq_some {bs : List (Box α)} {r : ℕ} {x : α}
    (h : decodeRank bs r = some x) :
    ∃ i B y, bs[i]? = some B ∧ B.IsValid y ∧ B.out y = x ∧ r = encodeRank bs i B y := by
  unfold decodeRank at h
  cases hloc : locate bs r with
  | none => simp [hloc] at h
  | some p =>
    rcases p with ⟨i, d⟩
    obtain ⟨B, hB, hd, hr⟩ := locate_eq_some_iff.1 hloc
    simp only [hloc, hB] at h
    split_ifs at h with hc
    obtain ⟨hw, ht⟩ := hc
    set y := Padding.decodeTuple B (Padding.toBits (Padding.boxLen B) d)
    have henc : Padding.encodeTuple B y = Padding.toBits (Padding.boxLen B) d :=
      Padding.encodeTuple_decodeTuple (Padding.length_toBits _ _)
    have hof : Padding.ofBits (Padding.encodeTuple B y) = d := by
      rw [henc]
      exact Padding.ofBits_toBits_of_lt hd
    exact ⟨i, B, y, hB, ⟨mem_tuples.2 hw, ht⟩, Option.some_injective _ h, by
      rw [encodeRank, hof, hr]⟩

/-- Every word of length `q'` that decodes is the word of its tuple. -/
theorem eq_encode_of_decode_eq_some {bs : List (Box α)} {u : List Bool} {x : α}
    (hu : u.length = rankLen bs) (h : decode bs u = some x) :
    ∃ i B y, bs[i]? = some B ∧ B.IsValid y ∧ B.out y = x ∧ u = encode bs i B y := by
  obtain ⟨i, B, y, hB, hy, hx, hr⟩ := eq_encodeRank_of_decodeRank_eq_some h
  refine ⟨i, B, y, hB, hy, hx, ?_⟩
  rw [encode, ← hr, ← hu, Padding.toBits_ofBits]

/-! ## Uniqueness of rank and word decoding -/

section Uniqueness

variable {bs : List (Box α)} {S : Set α}

/-- A decoded rank produces a point of the represented set `S`. -/
theorem decodeRank_mem (h : Represents bs S) {r : ℕ} {x : α} (hr : decodeRank bs r = some x) :
    x ∈ S := by
  obtain ⟨i, B, y, hB, hy, hx, -⟩ := eq_encodeRank_of_decodeRank_eq_some hr
  rw [h.cover]
  exact image_subset_biUnion (List.mem_of_getElem? hB) (mem_image.2 ⟨y, hy, hx⟩)

/-- A decoded word produces a point of the represented set `S`. -/
theorem decode_mem (h : Represents bs S) {u : List Bool} {x : α} (hu : decode bs u = some x) :
    x ∈ S :=
  decodeRank_mem h hu

/-- Every point of `S` has a valid rank `< totalExpanded bs`. -/
theorem exists_rank (h : Represents bs S) {x : α} (hx : x ∈ S) :
    ∃ r, r < totalExpanded bs ∧ decodeRank bs r = some x := by
  rw [h.cover] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨B, hB, hx⟩ := hx
  obtain ⟨y, ⟨hy, ht⟩, rfl⟩ := mem_image.1 hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hB
  exact ⟨encodeRank bs i B y, encodeRank_lt_totalExpanded hi y, by
    simp [decodeRank_encodeRank hi (mem_tuples.1 hy), ht]⟩

/-- Two ranks yielding the same point of `S` are equal. -/
theorem rank_unique (h : Represents bs S) {r r' : ℕ} {x : α}
    (hr : decodeRank bs r = some x) (hr' : decodeRank bs r' = some x) : r = r' := by
  obtain ⟨i, B, y, hB, hy, hx, rfl⟩ := eq_encodeRank_of_decodeRank_eq_some hr
  obtain ⟨i', B', y', hB', hy', hx', rfl⟩ := eq_encodeRank_of_decodeRank_eq_some hr'
  have hi : i = i' := by
    by_contra hne
    have hmem : x ∈ B.image := mem_image.2 ⟨y, hy, hx⟩
    have hmem' : x ∈ B'.image := mem_image.2 ⟨y', hy', hx'⟩
    obtain ⟨hil, rfl⟩ := List.getElem?_eq_some_iff.1 hB
    obtain ⟨hil', rfl⟩ := List.getElem?_eq_some_iff.1 hB'
    have hp := List.pairwise_iff_getElem.1 h.pairwise
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact Set.disjoint_left.1 (hp i i' hil hil' hlt) hmem hmem'
    · exact Set.disjoint_left.1 (hp i' i hil' hil hlt) hmem' hmem
  subst hi
  obtain rfl : B = B' := Option.some_injective _ (hB.symm.trans hB')
  obtain rfl : y = y' := h.injOn B (List.mem_of_getElem? hB) (mem_validTuples.2 hy)
    (mem_validTuples.2 hy') (hx.trans hx'.symm)
  rfl

/-- **Uniqueness of rank decoding**: every point of `S` has a unique valid rank. -/
theorem existsUnique_rank (h : Represents bs S) {x : α} (hx : x ∈ S) :
    ∃! r, decodeRank bs r = some x := by
  obtain ⟨r, _, hr⟩ := exists_rank h hx
  exact ⟨r, hr, fun r' hr' => rank_unique h hr' hr⟩

/-- Valid ranks are in bijection with `S`. -/
noncomputable def validRankEquiv (h : Represents bs S) :
    {r : ℕ // (decodeRank bs r).isSome} ≃ S :=
  Equiv.ofBijective
    (fun r => ⟨(decodeRank bs r.1).get r.2, decodeRank_mem h (Option.some_get r.2).symm⟩)
    ⟨fun r r' hr => by
      have hr : (decodeRank bs r.1).get r.2 = (decodeRank bs r'.1).get r'.2 :=
        congrArg Subtype.val hr
      exact Subtype.ext (rank_unique h (Option.some_get r.2).symm
        (hr ▸ (Option.some_get r'.2).symm)),
    fun x => by
      obtain ⟨r, _, hr⟩ := exists_rank h x.2
      exact ⟨⟨r, by simp [hr]⟩, Subtype.ext (by simp [hr])⟩⟩

/-- Every point of `S` has a valid word of length `q' = rankLen bs`. -/
theorem exists_word (h : Represents bs S) {x : α} (hx : x ∈ S) :
    ∃ u, u.length = rankLen bs ∧ decode bs u = some x := by
  obtain ⟨r, hr, hdec⟩ := exists_rank h hx
  have hlt : r < 2 ^ rankLen bs := hr.trans_le (totalExpanded_le_two_pow_rankLen bs)
  exact ⟨Padding.toBits (rankLen bs) r, Padding.length_toBits _ _, by
    rw [decode, Padding.ofBits_toBits_of_lt hlt, hdec]⟩

/-- Two words of length `q'` yielding the same point of `S` are equal. -/
theorem word_unique (h : Represents bs S) {u u' : List Bool} {x : α}
    (hu : u.length = rankLen bs) (hu' : u'.length = rankLen bs)
    (hd : decode bs u = some x) (hd' : decode bs u' = some x) : u = u' := by
  have hr : Padding.ofBits u = Padding.ofBits u' := rank_unique h hd hd'
  rw [← Padding.toBits_ofBits u, ← Padding.toBits_ofBits u', hu, hu', hr]

/-- Every point of `S` has a unique valid word of length `q'`. -/
theorem existsUnique_word (h : Represents bs S) {x : α} (hx : x ∈ S) :
    ∃! u, u.length = rankLen bs ∧ decode bs u = some x := by
  obtain ⟨u, hu, hd⟩ := exists_word h hx
  exact ⟨u, ⟨hu, hd⟩, fun u' ⟨hu', hd'⟩ => word_unique h hu' hu hd' hd⟩

private theorem ofFn_eq_iff {q : ℕ} {u : List Bool} (hu : u.length = q) :
    ∃ w : Fin q → Bool, List.ofFn w = u :=
  ⟨fun i => u[i.1]'(by omega), List.ext_getElem (by simp [hu]) fun j _ _ => by simp⟩

/-- Valid words of length `q'` are in bijection with `S`. -/
noncomputable def validWordEquiv (h : Represents bs S) :
    {w : Fin (rankLen bs) → Bool // (decode bs (List.ofFn w)).isSome} ≃ S :=
  Equiv.ofBijective
    (fun w => ⟨(decode bs (List.ofFn w.1)).get w.2,
      decode_mem h (Option.some_get w.2).symm⟩)
    ⟨fun w w' hw => by
      have hw : (decode bs (List.ofFn w.1)).get w.2 = (decode bs (List.ofFn w'.1)).get w'.2 :=
        congrArg Subtype.val hw
      exact Subtype.ext (List.ofFn_injective (word_unique h (by simp) (by simp)
        (Option.some_get w.2).symm (hw ▸ (Option.some_get w'.2).symm))),
    fun x => by
      obtain ⟨u, hu, hd⟩ := exists_word h x.2
      obtain ⟨w, rfl⟩ := ofFn_eq_iff hu
      exact ⟨⟨w, by simp [hd]⟩, Subtype.ext (by simp [hd])⟩⟩

/-- Each point of `S` has exactly one word of length `q'`. -/
theorem card_decode_eq_some [DecidableEq α] (h : Represents bs S) {x : α} (hx : x ∈ S) :
    (Finset.univ.filter fun w : Fin (rankLen bs) → Bool =>
      decode bs (List.ofFn w) = some x).card = 1 := by
  obtain ⟨u, hu, hd⟩ := exists_word h hx
  obtain ⟨w, rfl⟩ := ofFn_eq_iff hu
  refine Finset.card_eq_one.2 ⟨w, Finset.ext fun w' => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hd' => List.ofFn_injective (word_unique h (by simp) (by simp) hd' hd),
    fun hw => hw ▸ hd⟩

/-- A point outside `S` has no word of length `q'`. -/
theorem card_decode_eq_some_of_notMem [DecidableEq α] (h : Represents bs S) {x : α} (hx : x ∉ S) :
    (Finset.univ.filter fun w : Fin (rankLen bs) → Bool =>
      decode bs (List.ofFn w) = some x).card = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ _ hd => hx (decode_mem h hd))

/-- Exactly `|S|` words of length `q'` are valid. -/
theorem card_decode_isSome (h : Represents bs S) :
    (Finset.univ.filter fun w : Fin (rankLen bs) → Bool =>
      (decode bs (List.ofFn w)).isSome).card = S.ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (validWordEquiv h).symm, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

theorem ncard_le_two_pow_rankLen (h : Represents bs S) : S.ncard ≤ 2 ^ rankLen bs := by
  rw [← card_decode_isSome h]
  refine (Finset.card_filter_le _ _).trans ?_
  simp

end Uniqueness

/-! ## Proposition `compact`: expanded length and acceptance probability -/

section CompactBound

variable {bs : List (Box α)} {S : Set α}

private theorem sum_map_le_sum_map {β : Type*} {l : List β} {f g : β → ℕ}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem sum_map_mul_left {β : Type*} (l : List β) (c : ℕ) (f : β → ℕ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- `W = ∑ᵢ 2 ^ eᵢ ≤ 2 ^ d₀ · ∑ᵢ Wᵢ`. -/
theorem totalExpanded_le_sum_size (bs : List (Box α)) :
    totalExpanded bs ≤ 2 ^ maxDim bs * (bs.map Box.size).sum := by
  rw [totalExpanded, ← sum_map_mul_left]
  refine sum_map_le_sum_map fun B hB => ?_
  exact (expandedSize_le B).trans
    (Nat.mul_le_mul_right B.size (Nat.pow_le_pow_right (by decide) (dim_le_maxDim hB)))

private theorem mul_sum_size_le_sum_validCount {bs : List (Box α)} {η : ℝ}
    (hd : DensityBound bs η) :
    η * ((bs.map Box.size).sum : ℝ) ≤ ((bs.map Box.validCount).sum : ℝ) := by
  induction bs with
  | nil => simp
  | cons B bs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    exact add_le_add (hd B List.mem_cons_self)
      (ih fun B' hB' => hd B' (List.mem_cons_of_mem _ hB'))

/-- Under `DensityBound bs η` (`η > 0`), `W ≤ 2 ^ d₀ · η⁻¹ · |S|`. -/
theorem totalExpanded_le_of_densityBound (h : Represents bs S) {η : ℝ} (hη : 0 < η)
    (hd : DensityBound bs η) :
    (totalExpanded bs : ℝ) ≤ (2 : ℝ) ^ maxDim bs * η⁻¹ * S.ncard := by
  have hsum : ((bs.map Box.size).sum : ℝ) ≤ η⁻¹ * S.ncard := by
    rw [le_inv_mul_iff₀ hη, h.ncard_eq]
    exact mul_sum_size_le_sum_validCount hd
  calc (totalExpanded bs : ℝ)
      ≤ ((2 ^ maxDim bs * (bs.map Box.size).sum : ℕ) : ℝ) := by
        exact_mod_cast totalExpanded_le_sum_size bs
    _ = (2 : ℝ) ^ maxDim bs * ((bs.map Box.size).sum : ℝ) := by push_cast; ring
    _ ≤ (2 : ℝ) ^ maxDim bs * (η⁻¹ * S.ncard) := by gcongr
    _ = (2 : ℝ) ^ maxDim bs * η⁻¹ * S.ncard := by ring

/-- Length bound for the cumulative layout: `|S| ≤ 2 ^ q' ≤ 2 ^ (d₀ + 1) · η⁻¹ · |S|`. -/
theorem two_pow_rankLen_le_of_densityBound (h : Represents bs S) (hs : bs ≠ []) {η : ℝ}
    (hη : 0 < η) (hd : DensityBound bs η) :
    (S.ncard : ℝ) ≤ (2 : ℝ) ^ rankLen bs ∧
      (2 : ℝ) ^ rankLen bs ≤ (2 : ℝ) ^ (maxDim bs + 1) * η⁻¹ * S.ncard := by
  refine ⟨by exact_mod_cast ncard_le_two_pow_rankLen h, ?_⟩
  have hlt : (2 : ℝ) ^ rankLen bs < 2 * (totalExpanded bs : ℝ) := by
    exact_mod_cast two_pow_rankLen_lt hs
  have hW := totalExpanded_le_of_densityBound h hη hd
  calc (2 : ℝ) ^ rankLen bs ≤ 2 * (totalExpanded bs : ℝ) := hlt.le
    _ ≤ 2 * ((2 : ℝ) ^ maxDim bs * η⁻¹ * S.ncard) := by gcongr
    _ = (2 : ℝ) ^ (maxDim bs + 1) * η⁻¹ * S.ncard := by rw [pow_succ]; ring

/-- The fixed-length trial reading `q' = rankLen bs` bits and decoding with `Compact.decode bs`. -/
def compactTrial (bs : List (Box α)) (cost : List Bool → ℕ) : Trial α :=
  Trial.ofWord (rankLen bs) (decode bs) cost

open Classical in
/-- Each point of `S` is produced by one rank word with probability `2⁻¹ ^ q'`, and points
outside `S` have probability `0`. -/
theorem fairBits_decode_eq_some (h : Represents bs S) (x : α) :
    fairBits {ω | decode bs (takeBits ω (rankLen bs)) = some x} =
      if x ∈ S then (2⁻¹ : ℝ≥0∞) ^ rankLen bs else 0 := by
  classical
  rw [Bits.fairBits_takeBits_mem (rankLen bs) (fun u => decode bs u = some x)]
  split_ifs with hx
  · rw [card_decode_eq_some h hx, Nat.cast_one, one_mul]
  · rw [card_decode_eq_some_of_notMem h hx, Nat.cast_zero, zero_mul]

/-- One rank word succeeds with probability `|S| * 2⁻¹ ^ q'`. -/
theorem fairBits_decode_ne_none (h : Represents bs S) :
    fairBits {ω | decode bs (takeBits ω (rankLen bs)) ≠ none} =
      (S.ncard : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ rankLen bs := by
  have heq : {ω | decode bs (takeBits ω (rankLen bs)) ≠ none} =
      {ω | (decode bs (takeBits ω (rankLen bs))).isSome = true} := by
    ext ω
    simp [Option.isSome_iff_ne_none]
  rw [heq, Bits.fairBits_takeBits_mem (rankLen bs) (fun u => (decode bs u).isSome = true)]
  simp [card_decode_isSome h]

open Classical in
theorem fairBits_compactTrial_result (h : Represents bs S) (cost : List Bool → ℕ) (x : α) :
    fairBits {ω | (compactTrial bs cost).result ω = some x} =
      if x ∈ S then (2⁻¹ : ℝ≥0∞) ^ rankLen bs else 0 :=
  fairBits_decode_eq_some h x

theorem succProb_compactTrial (h : Represents bs S) (cost : List Bool → ℕ) :
    (compactTrial bs cost).succProb = (S.ncard : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ rankLen bs :=
  fairBits_decode_ne_none h

theorem succProb_compactTrial_toReal (h : Represents bs S) (cost : List Bool → ℕ) :
    (compactTrial bs cost).succProb.toReal = (S.ncard : ℝ) / (2 : ℝ) ^ rankLen bs := by
  rw [succProb_compactTrial h cost, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    Bits.two_inv_pow_toReal, zpow_neg, zpow_natCast, div_eq_mul_inv]

theorem succProb_compactTrial_ne_zero (h : Represents bs S) (hS : S.Nonempty)
    (cost : List Bool → ℕ) : (compactTrial bs cost).succProb ≠ 0 := by
  rw [succProb_compactTrial h cost]
  have hcard : S.ncard ≠ 0 := ((Set.ncard_pos h.finite).2 hS).ne'
  exact mul_ne_zero (Nat.cast_ne_zero.2 hcard)
    (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))

/-- **Proposition `compact` (real form)**: under `DensityBound bs η` with `η > 0` and `S`
nonempty, the cumulative-width layout succeeds with probability at least `η / 2 ^ (d₀ + 1)`. -/
theorem compact_succProb_real (h : Represents bs S) (hS : S.Nonempty) {η : ℝ} (hη : 0 < η)
    (hd : DensityBound bs η) (cost : List Bool → ℕ) :
    η / (2 : ℝ) ^ (maxDim bs + 1) ≤ (compactTrial bs cost).succProb.toReal := by
  have hs : bs ≠ [] := fun h0 => hS.ne_empty (represents_nil.1 (h0 ▸ h))
  have hbound := (two_pow_rankLen_le_of_densityBound h hs hη hd).2
  have hq : (0 : ℝ) < (2 : ℝ) ^ rankLen bs := by positivity
  have hd0 : (0 : ℝ) < (2 : ℝ) ^ (maxDim bs + 1) := by positivity
  rw [succProb_compactTrial_toReal h cost, div_le_div_iff₀ hd0 hq]
  have hmul : η * (2 : ℝ) ^ rankLen bs ≤ η * ((2 : ℝ) ^ (maxDim bs + 1) * η⁻¹ * S.ncard) :=
    mul_le_mul_of_nonneg_left hbound hη.le
  have hcancel : η * ((2 : ℝ) ^ (maxDim bs + 1) * η⁻¹ * S.ncard) =
      S.ncard * (2 : ℝ) ^ (maxDim bs + 1) := by
    field_simp [hη.ne']
  linarith

/-- **Proposition `compact` (`ℝ≥0∞` form)**:
`ENNReal.ofReal (η / 2 ^ (d₀ + 1)) ≤ (compactTrial bs cost).succProb`. -/
theorem compact_succProb (h : Represents bs S) (hS : S.Nonempty) {η : ℝ} (hη : 0 < η)
    (hd : DensityBound bs η) (cost : List Bool → ℕ) :
    ENNReal.ofReal (η / (2 : ℝ) ^ (maxDim bs + 1)) ≤ (compactTrial bs cost).succProb := by
  rw [← ENNReal.ofReal_toReal (compactTrial bs cost).succProb_ne_top]
  exact ENNReal.ofReal_le_ofReal (compact_succProb_real h hS hη hd cost)

/-- Restarting `compactTrial` on fresh fair bits yields the exact uniform law on `S`. -/
theorem compactTrial_uniform (h : Represents bs S) (cost : List Bool → ℕ) :
    UniformOutput fairBits (compactTrial bs cost).output S := by
  refine (compactTrial bs cost).uniformOutput_output (fairBits_compactTrial_result h cost)
    (succProb_compactTrial h cost) ?_ ?_
  · exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  · exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by norm_num))

/-- Restarting `compactTrial` stops almost surely when `S` is nonempty. -/
theorem compactTrial_halts (h : Represents bs S) (hS : S.Nonempty) (cost : List Bool → ℕ) :
    fairBits {ω | (compactTrial bs cost).output ω = none} = 0 :=
  (compactTrial bs cost).fairBits_output_none (succProb_compactTrial_ne_zero h hS cost)

/-- Expected number of attempts of `compactTrial` is at most `2 ^ (d₀ + 1) / η`. -/
theorem compactTrial_lintegral_trials_le (h : Represents bs S) (hS : S.Nonempty) {η : ℝ}
    (hη : 0 < η) (hd : DensityBound bs η) (cost : List Bool → ℕ) :
    ∫⁻ ω, ((compactTrial bs cost).trials ω : ℝ≥0∞) ∂fairBits ≤
      ENNReal.ofReal ((2 : ℝ) ^ (maxDim bs + 1) / η) := by
  rw [(compactTrial bs cost).lintegral_trials]
  have hpos : 0 < η / (2 : ℝ) ^ (maxDim bs + 1) := by positivity
  have hinv : (ENNReal.ofReal (η / (2 : ℝ) ^ (maxDim bs + 1)))⁻¹ =
      ENNReal.ofReal ((2 : ℝ) ^ (maxDim bs + 1) / η) := by
    rw [← ENNReal.ofReal_inv_of_pos hpos, inv_div]
  rw [← hinv]
  exact ENNReal.inv_le_inv.2 (compact_succProb h hS hη hd cost)

end CompactBound

end Layout

/-! ## Reliability of finite truncations -/

section Truncation

variable {α : Type*} (T : Trial α)

open Classical in
/-- Output of restarting `T` for at most `J₀` attempts: the output of the first successful attempt
if one occurs within `J₀` attempts, and `none` otherwise. -/
noncomputable def truncOutput (J₀ : ℕ) (ω : ℕ → Bool) : Option α :=
  if T.trials ω ≤ J₀ then T.output ω else none

/-- Cap `J₀ = ⌈p₀⁻¹ log(1 / ε)⌉` guaranteeing failure probability at most `ε` for success
probability at least `p₀`. -/
noncomputable def truncCap (p₀ ε : ℝ) : ℕ := Nat.ceil (p₀⁻¹ * Real.log (1 / ε))

@[simp] theorem truncOutput_zero (ω : ℕ → Bool) : truncOutput T 0 ω = none := by
  unfold truncOutput
  split_ifs with h
  · exfalso
    have hlt : (0 : ℕ∞) < T.trials ω := (T.lt_trials_iff ω 0).2 (by simp)
    exact not_lt_of_ge h hlt
  · rfl

theorem truncOutput_eq_none_iff (J₀ : ℕ) (ω : ℕ → Bool) :
    truncOutput T J₀ ω = none ↔ ∀ i < J₀, T.Fails ω i := by
  rw [← T.lt_trials_iff ω J₀]
  unfold truncOutput
  split_ifs with h
  · constructor
    · intro ho
      have htop : T.trials ω = ⊤ := (T.trials_eq_top_iff ω).2 ((T.output_eq_none_iff ω).1 ho)
      rw [htop] at h
      exact absurd h (not_le_of_gt (ENat.natCast_lt_top J₀))
    · intro hlt
      exact absurd h (not_le_of_gt hlt)
  · exact iff_of_true rfl (lt_of_not_ge h)

theorem truncOutput_ne_none_iff (J₀ : ℕ) (ω : ℕ → Bool) :
    truncOutput T J₀ ω ≠ none ↔ T.trials ω ≤ J₀ := by
  rw [Ne, truncOutput_eq_none_iff, ← T.lt_trials_iff, not_lt]

theorem truncOutput_eq_some_iff (J₀ : ℕ) (ω : ℕ → Bool) (x : α) :
    truncOutput T J₀ ω = some x ↔ T.trials ω ≤ J₀ ∧ T.output ω = some x := by
  unfold truncOutput
  split_ifs with h
  · simp [h]
  · simp [h]

theorem measurableSet_truncOutput_none (J₀ : ℕ) :
    MeasurableSet {ω | truncOutput T J₀ ω = none} := by
  simp_rw [truncOutput_eq_none_iff]
  exact T.measurableSet_forall_fails J₀

theorem measurableSet_truncOutput_ne_none (J₀ : ℕ) :
    MeasurableSet {ω | truncOutput T J₀ ω ≠ none} :=
  (measurableSet_truncOutput_none T J₀).compl

/-- Failure probability of capping at `J₀` attempts is `(1 - p) ^ J₀`. -/
theorem fairBits_truncOutput_none (J₀ : ℕ) :
    fairBits {ω | truncOutput T J₀ ω = none} = (1 - T.succProb) ^ J₀ := by
  simp_rw [truncOutput_eq_none_iff]
  exact T.fairBits_forall_fails J₀

/-- Success probability within `J₀` attempts is `1 - (1 - p) ^ J₀`. -/
theorem fairBits_truncOutput_ne_none (J₀ : ℕ) :
    fairBits {ω | truncOutput T J₀ ω ≠ none} = 1 - (1 - T.succProb) ^ J₀ := by
  have h : {ω | truncOutput T J₀ ω ≠ none} = {ω | truncOutput T J₀ ω = none}ᶜ := by
    ext ω; simp
  rw [h, prob_compl_eq_one_sub (measurableSet_truncOutput_none T J₀), fairBits_truncOutput_none]

theorem fairBits_truncOutput_none_toReal (J₀ : ℕ) :
    (fairBits {ω | truncOutput T J₀ ω = none}).toReal = (1 - T.succProb.toReal) ^ J₀ := by
  rw [fairBits_truncOutput_none, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le T.succProb_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

/-- Exponential failure bound: if `p₀ ≤ p`, the failure probability of `J₀` attempts is at most
`exp (-p₀ · J₀)`. -/
theorem truncOutput_fail_le_exp {p₀ : ℝ} (hp : p₀ ≤ T.succProb.toReal) (J₀ : ℕ) :
    (fairBits {ω | truncOutput T J₀ ω = none}).toReal ≤ Real.exp (-p₀ * J₀) := by
  have hp1 : T.succProb.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top T.succProb_le_one
  have hnn : 0 ≤ 1 - T.succProb.toReal := by linarith
  have hstep : 1 - T.succProb.toReal ≤ Real.exp (-p₀) :=
    (show 1 - T.succProb.toReal ≤ -p₀ + 1 by linarith).trans (Real.add_one_le_exp (-p₀))
  rw [fairBits_truncOutput_none_toReal]
  calc (1 - T.succProb.toReal) ^ J₀ ≤ (Real.exp (-p₀)) ^ J₀ :=
        pow_le_pow_left₀ hnn hstep J₀
    _ = Real.exp (J₀ * (-p₀)) := (Real.exp_nat_mul (-p₀) J₀).symm
    _ = Real.exp (-p₀ * J₀) := by ring_nf

/-- For any positive lower bound `p₀ ≤ p` and `ε > 0`, `J₀ ≥ ⌈p₀⁻¹ log(1 / ε)⌉` attempts have
failure probability at most `ε`. -/
theorem truncOutput_fail_le_eps {p₀ ε : ℝ} (hp₀ : 0 < p₀) (hp : p₀ ≤ T.succProb.toReal)
    (hε : 0 < ε) {J₀ : ℕ} (hJ : truncCap p₀ ε ≤ J₀) :
    (fairBits {ω | truncOutput T J₀ ω = none}).toReal ≤ ε := by
  have hceil : p₀⁻¹ * Real.log (1 / ε) ≤ J₀ :=
    (Nat.le_ceil _).trans (by exact_mod_cast hJ)
  have hlog : Real.log (1 / ε) ≤ p₀ * J₀ := by
    have := mul_le_mul_of_nonneg_left hceil hp₀.le
    rwa [← mul_assoc, mul_inv_cancel₀ hp₀.ne', one_mul] at this
  have hexp : Real.exp (-p₀ * J₀) ≤ ε := by
    rw [one_div, Real.log_inv] at hlog
    calc Real.exp (-p₀ * J₀) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.2 (by linarith)
      _ = ε := Real.exp_log hε
  exact (truncOutput_fail_le_exp T hp J₀).trans hexp

/-- `ℝ≥0∞` form of the finite-truncation failure bound. -/
theorem fairBits_truncOutput_none_le_eps {p₀ ε : ℝ} (hp₀ : 0 < p₀) (hp : p₀ ≤ T.succProb.toReal)
    (hε : 0 < ε) {J₀ : ℕ} (hJ : truncCap p₀ ε ≤ J₀) :
    fairBits {ω | truncOutput T J₀ ω = none} ≤ ENNReal.ofReal ε := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top fairBits _)]
  exact ENNReal.ofReal_le_ofReal (truncOutput_fail_le_eps T hp₀ hp hε hJ)

/-! ### Conditional distribution given success within the cap -/

private theorem mul_geom_sum_ennreal {p : ℝ≥0∞} (hp : p ≤ 1) (n : ℕ) :
    p * ∑ j ∈ Finset.range n, (1 - p) ^ j = 1 - (1 - p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : (1 - p) ^ n ≤ 1 := pow_le_one' tsub_le_self n
    have hne : (1 - p) ^ (n + 1) ≠ ⊤ :=
      ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
    refine ENNReal.eq_sub_of_add_eq hne ?_
    have hsplit : p * (1 - p) ^ n + (1 - p) ^ (n + 1) = (1 - p) ^ n := by
      rw [pow_succ', ← add_mul, add_tsub_cancel_of_le hp, one_mul]
    rw [add_assoc, hsplit, tsub_add_cancel_of_le hpow]

private theorem one_sub_pow_ne_zero {p : ℝ≥0∞} (hp0 : p ≠ 0) {n : ℕ} (hn : 0 < n) :
    1 - (1 - p) ^ n ≠ 0 := by
  intro h
  have h1 : 1 ≤ (1 - p) ^ n := tsub_eq_zero_iff_le.1 h
  have hlt : 1 - p < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp0
  have hpow : (1 - p) ^ n < 1 := by
    cases n with
    | zero => omega
    | succ k =>
      calc (1 - p) ^ (k + 1) = (1 - p) * (1 - p) ^ k := pow_succ' _ _
        _ ≤ (1 - p) * 1 := by gcongr; exact pow_le_one' tsub_le_self k
        _ = 1 - p := mul_one _
        _ < 1 := hlt
  exact not_lt_of_ge h1 hpow

/-- Probability of succeeding within `J₀` attempts and outputting a member of `E`. -/
theorem fairBits_truncOutput_mem (J₀ : ℕ) (E : Set α) :
    fairBits {ω | ∃ x ∈ E, truncOutput T J₀ ω = some x} =
      (∑ j ∈ Finset.range J₀, (1 - T.succProb) ^ j) *
        fairBits {ω | ∃ x ∈ E, T.result ω = some x} := by
  have hset : {ω | ∃ x ∈ E, truncOutput T J₀ ω = some x} =
      ⋃ j ∈ Finset.range J₀,
        {ω | T.trials ω = (j + 1 : ℕ) ∧ ∃ x ∈ E, T.output ω = some x} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨x, hx, ho⟩
      obtain ⟨hle, hout⟩ := (truncOutput_eq_some_iff T J₀ ω x).1 ho
      have hne : T.trials ω ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top J₀) hle
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
      have hk0 : 0 < k := by
        have hpos : (0 : ℕ∞) < T.trials ω := (T.lt_trials_iff ω 0).2 (by simp)
        rw [← hk] at hpos
        exact Nat.cast_lt.1 hpos
      refine ⟨k - 1, ?_, ?_, x, hx, hout⟩
      · rw [← hk] at hle
        have := Nat.cast_le.1 hle
        omega
      · rw [← hk, Nat.sub_add_cancel hk0]
    · rintro ⟨j, hj, ht, x, hx, hout⟩
      refine ⟨x, hx, (truncOutput_eq_some_iff T J₀ ω x).2 ⟨?_, hout⟩⟩
      rw [ht]
      exact Nat.cast_le.2 (by omega)
  rw [hset, measure_biUnion_finset]
  · simp_rw [T.fairBits_trials_output, Finset.sum_mul]
  · intro j _ j' _ hne
    refine Set.disjoint_left.2 fun ω h₁ h₂ => hne ?_
    have : ((j + 1 : ℕ) : ℕ∞) = ((j' + 1 : ℕ) : ℕ∞) := h₁.1.symm.trans h₂.1
    exact Nat.succ_injective (ENat.natCast_inj.1 this)
  · exact fun j _ => T.measurableSet_trials_output_mem j E

/-- Factoring the truncated event law into success within `J₀` and the uncapped output law. -/
theorem fairBits_truncOutput_mem_eq_mul_output (hp : T.succProb ≠ 0) (J₀ : ℕ) (E : Set α) :
    fairBits {ω | ∃ x ∈ E, truncOutput T J₀ ω = some x} =
      (1 - (1 - T.succProb) ^ J₀) * fairBits {ω | ∃ x ∈ E, T.output ω = some x} := by
  rw [fairBits_truncOutput_mem, T.fairBits_output_mem, ENNReal.div_eq_inv_mul,
    ← mul_geom_sum_ennreal T.succProb_le_one J₀, mul_comm T.succProb _,
    mul_assoc, ← mul_assoc T.succProb, ENNReal.mul_inv_cancel hp T.succProb_ne_top, one_mul]

/-- **Conditional output law given success within the cap**: identical to the uncapped output law.
-/
theorem cond_truncOutput_mem (hp : T.succProb ≠ 0) {J₀ : ℕ} (hJ : 0 < J₀) (E : Set α) :
    ProbabilityTheory.cond fairBits {ω | truncOutput T J₀ ω ≠ none}
        {ω | ∃ x ∈ E, truncOutput T J₀ ω = some x} =
      fairBits {ω | ∃ x ∈ E, T.output ω = some x} := by
  have hsub : {ω | ∃ x ∈ E, truncOutput T J₀ ω = some x} ⊆ {ω | truncOutput T J₀ ω ≠ none} := by
    rintro ω ⟨x, _, hx⟩
    simp [hx]
  have hne : fairBits {ω | truncOutput T J₀ ω ≠ none} ≠ 0 := by
    rw [fairBits_truncOutput_ne_none]
    exact one_sub_pow_ne_zero hp hJ
  rw [ProbabilityTheory.cond_apply (measurableSet_truncOutput_ne_none T J₀),
    Set.inter_eq_right.2 hsub, fairBits_truncOutput_ne_none,
    fairBits_truncOutput_mem_eq_mul_output T hp J₀ E, ← mul_assoc,
    ENNReal.inv_mul_cancel (by rwa [← fairBits_truncOutput_ne_none])
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self), one_mul]

theorem cond_truncOutput_eq (hp : T.succProb ≠ 0) {J₀ : ℕ} (hJ : 0 < J₀) (x : α) :
    ProbabilityTheory.cond fairBits {ω | truncOutput T J₀ ω ≠ none}
        {ω | truncOutput T J₀ ω = some x} =
      fairBits {ω | T.output ω = some x} := by
  simpa using cond_truncOutput_mem T hp hJ {x}

/-- **Exact uniformity conditional on success within the cap**: if `T.output` is uniform on `S`,
then `truncOutput T J₀` conditioned on succeeding within `J₀ > 0` attempts is also uniform on `S`.
-/
theorem uniformOutput_cond_truncOutput (hp : T.succProb ≠ 0) {J₀ : ℕ} (hJ : 0 < J₀) {S : Set α}
    (hu : UniformOutput fairBits T.output S) :
    UniformOutput (ProbabilityTheory.cond fairBits {ω | truncOutput T J₀ ω ≠ none})
      (truncOutput T J₀) S := by
  intro x
  change ProbabilityTheory.cond fairBits {ω | truncOutput T J₀ ω ≠ none}
    {ω | truncOutput T J₀ ω = some x} = _
  rw [cond_truncOutput_eq T hp hJ x]
  exact hu x

/-! ### Fallback output on failure at the cap -/

/-- Replace failure at the cap `J₀` with a fixed fallback point `x₀`. -/
noncomputable def fallbackOutput (J₀ : ℕ) (x₀ : α) (ω : ℕ → Bool) : α :=
  (truncOutput T J₀ ω).getD x₀

theorem measurableSet_truncOutput_mem (J₀ : ℕ) (E : Set α) :
    MeasurableSet {ω | ∃ x ∈ E, truncOutput T J₀ ω = some x} := by
  have hset : {ω | ∃ x ∈ E, truncOutput T J₀ ω = some x} =
      ⋃ j ∈ Finset.range J₀,
        {ω | T.trials ω = (j + 1 : ℕ) ∧ ∃ x ∈ E, T.output ω = some x} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨x, hx, ho⟩
      obtain ⟨hle, hout⟩ := (truncOutput_eq_some_iff T J₀ ω x).1 ho
      have hne : T.trials ω ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top J₀) hle
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
      have hk0 : 0 < k := by
        have hpos : (0 : ℕ∞) < T.trials ω := (T.lt_trials_iff ω 0).2 (by simp)
        rw [← hk] at hpos
        exact Nat.cast_lt.1 hpos
      refine ⟨k - 1, ?_, ?_, x, hx, hout⟩
      · rw [← hk] at hle
        have := Nat.cast_le.1 hle
        omega
      · rw [← hk, Nat.sub_add_cancel hk0]
    · rintro ⟨j, hj, ht, x, hx, hout⟩
      refine ⟨x, hx, (truncOutput_eq_some_iff T J₀ ω x).2 ⟨?_, hout⟩⟩
      rw [ht]
      exact Nat.cast_le.2 (by omega)
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun j _ => T.measurableSet_trials_output_mem j E

/-- Replacing failure at the cap with `x₀` yields a distribution at total variation distance at
most `(1 - p) ^ J₀` from the uncapped output law. -/
theorem fallbackOutput_tv_le (hp : T.succProb ≠ 0) (J₀ : ℕ) (x₀ : α) (E : Set α) :
    |(fairBits (fallbackOutput T J₀ x₀ ⁻¹' E)).toReal -
        (fairBits {ω | ∃ x ∈ E, T.output ω = some x}).toReal| ≤
      (fairBits {ω | truncOutput T J₀ ω = none}).toReal := by
  classical
  set A := {ω | ∃ x ∈ E, truncOutput T J₀ ω = some x}
  set N := {ω | truncOutput T J₀ ω = none}
  set O := {ω | ∃ x ∈ E, T.output ω = some x}
  have hdisj : Disjoint A N := Set.disjoint_left.2 fun ω ⟨x, _, hx⟩ hn => by
    rw [show truncOutput T J₀ ω = none from hn] at hx
    simp at hx
  have hpre : fallbackOutput T J₀ x₀ ⁻¹' E = if x₀ ∈ E then A ∪ N else A := by
    ext ω
    unfold fallbackOutput
    cases h : truncOutput T J₀ ω with
    | none =>
      split_ifs with hx0 <;> simp [A, N, h, hx0]
    | some x =>
      split_ifs with hx0 <;> simp [A, N, h]
  have hA : (fairBits A).toReal = (1 - (fairBits N).toReal) * (fairBits O).toReal := by
    rw [fairBits_truncOutput_mem_eq_mul_output T hp J₀ E, ENNReal.toReal_mul,
      ← fairBits_truncOutput_none T J₀,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hN1 : (fairBits N).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (s := N))
  have hO1 : (fairBits O).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (s := O))
  have hN0 : 0 ≤ (fairBits N).toReal := ENNReal.toReal_nonneg
  have hO0 : 0 ≤ (fairBits O).toReal := ENNReal.toReal_nonneg
  rw [hpre]
  split_ifs with hx0
  · rw [measure_union hdisj (measurableSet_truncOutput_none T J₀),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hA]
    have hdiff : (1 - (fairBits N).toReal) * (fairBits O).toReal + (fairBits N).toReal -
        (fairBits O).toReal = (fairBits N).toReal * (1 - (fairBits O).toReal) := by ring
    rw [hdiff, abs_of_nonneg (mul_nonneg hN0 (by linarith))]
    nlinarith
  · rw [hA]
    have hdiff : (1 - (fairBits N).toReal) * (fairBits O).toReal - (fairBits O).toReal =
        -((fairBits N).toReal * (fairBits O).toReal) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg hN0 hO0)]
    nlinarith

/-- With `J₀ ≥ ⌈p₀⁻¹ log(1 / ε)⌉`, the fallback output is at total variation distance at most `ε`
from the uncapped output law. -/
theorem fallbackOutput_tv_le_eps {p₀ ε : ℝ} (hp₀ : 0 < p₀) (hp : p₀ ≤ T.succProb.toReal)
    (hε : 0 < ε) {J₀ : ℕ} (hJ : truncCap p₀ ε ≤ J₀) (x₀ : α) (E : Set α) :
    |(fairBits (fallbackOutput T J₀ x₀ ⁻¹' E)).toReal -
        (fairBits {ω | ∃ x ∈ E, T.output ω = some x}).toReal| ≤ ε := by
  have hpne : T.succProb ≠ 0 := by
    intro h0
    rw [h0, ENNReal.toReal_zero] at hp
    linarith
  exact (fallbackOutput_tv_le T hpne J₀ x₀ E).trans (truncOutput_fail_le_eps T hp₀ hp hε hJ)

end Truncation

/-! ## Combining cumulative layout and finite truncation -/

section Combined

variable {α : Type*} {bs : List (Box α)} {S : Set α}

/-- Truncated cumulative-width sampler: `J₀ ≥ ⌈(2 ^ (d₀ + 1) / η) log(1 / ε)⌉` attempts fail with
probability at most `ε`, and conditioned on success within `J₀ > 0` attempts the output is exact
uniform on `S`. -/
theorem compactTrial_trunc (h : Represents bs S) (hS : S.Nonempty) {η ε : ℝ} (hη : 0 < η)
    (hε : 0 < ε) (hd : DensityBound bs η) (cost : List Bool → ℕ) {J₀ : ℕ}
    (hJ : truncCap (η / (2 : ℝ) ^ (maxDim bs + 1)) ε ≤ J₀) :
    (fairBits {ω | truncOutput (compactTrial bs cost) J₀ ω = none}).toReal ≤ ε ∧
      (0 < J₀ →
        UniformOutput
          (ProbabilityTheory.cond fairBits {ω | truncOutput (compactTrial bs cost) J₀ ω ≠ none})
          (truncOutput (compactTrial bs cost) J₀) S) := by
  have hp0 : 0 < η / (2 : ℝ) ^ (maxDim bs + 1) := by positivity
  have hp := compact_succProb_real h hS hη hd cost
  refine ⟨truncOutput_fail_le_eps _ hp0 hp hε hJ, fun hJ0 => ?_⟩
  exact uniformOutput_cond_truncOutput _ (succProb_compactTrial_ne_zero h hS cost) hJ0
    (compactTrial_uniform h cost)

end Combined

/-! ## Boundary examples -/

section Examples

/-- The three branches of `x₁ + x₂ + 2 x₃ = 5, x₃ + x₄ = 2`: widths 6, 4, 2, expanded sizes
8, 4, 2, total `W = 14`, so `q' = 4` (compared with `q = 5` in the header layout). -/
example :
    totalExpanded Padding.exBranches = 14 ∧
    rankLen Padding.exBranches = 4 ∧
    offset Padding.exBranches 0 = 0 ∧
    offset Padding.exBranches 1 = 8 ∧
    offset Padding.exBranches 2 = 12 := by decide

/-- Rank 11 lies in box 1 at offset 3 (`x₃ = 1, x₁ = 3`); rank 6 is outside box 0 (width 6);
ranks 14 and 15 are ≥ `W = 14` and discarded. -/
example :
    locate Padding.exBranches 11 = some (1, 3) ∧
    decodeRank Padding.exBranches 11 = some [3, 0, 1, 1] ∧
    decodeRank Padding.exBranches 6 = none ∧
    decodeRank Padding.exBranches 14 = none ∧
    decodeRank Padding.exBranches 15 = none := by decide

/-- Twelve of the sixteen 4-bit rank words are valid (success probability `12/16 = 3/4`). -/
example :
    (Finset.univ.filter fun w : Fin 4 → Bool =>
      (decode Padding.exBranches (List.ofFn w)).isSome).card = 12 := by decide

/-- A single point: `W = 1`, `q' = 0`, rank 0 decodes to the point, rank 1 is discarded. -/
example :
    totalExpanded [Box.point 7] = 1 ∧
    rankLen [Box.point 7] = 0 ∧
    decodeRank [Box.point 7] 0 = some 7 ∧
    decodeRank [Box.point 7] 1 = none ∧
    decode [Box.point 7] [] = some 7 := by decide

/-- Empty list: `W = 0`, `q' = 0`, every rank is discarded. -/
example :
    totalExpanded ([] : List (Box ℕ)) = 0 ∧
    rankLen ([] : List (Box ℕ)) = 0 ∧
    decodeRank ([] : List (Box ℕ)) 0 = none := by decide

/-- Truncation at `J₀ = 0` always fails (probability 1). -/
example (T : Trial ℕ) : fairBits {ω | truncOutput T 0 ω = none} = 1 := by
  rw [fairBits_truncOutput_none, pow_zero]

/-- A trial that always succeeds (`p = 1`): truncation at `J₀ = 1` has failure probability 0. -/
example :
    fairBits {ω | truncOutput (Trial.ofWord 0 (fun _ => some ()) fun _ => 0) 1 ω = none} = 0 := by
  rw [fairBits_truncOutput_none]
  have hp : (Trial.ofWord 0 (fun _ => some ()) fun _ => 0).succProb = 1 := by
    simp [Trial.succProb, Trial.ofWord]
  simp [hp]

end Examples

end LinearFiber.Compact
