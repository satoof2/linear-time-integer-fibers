module

public import LinearFiber.Core

/-!
# Words of one length for a list of boxes

The common-length encoding of a list `bs` of boxes (Procedure 3 and the padding lemma of the
sampling chapter). Nothing is assumed about the boxes beyond `Box.Represents`; the list may mix
boxes of different dimensions, boxes without coordinates and boxes without valid tuples.

* A side of width `w` gets a field of `fieldLen w = ⌈log₂ w⌉` bits (`fieldLen_eq_clog`), with
  `w ≤ 2 ^ fieldLen w < 2 w`; a side of width one has the empty field.
* Box `B` uses `boxLen B = ∑ⱼ fieldLen wⱼ` bits, the list uses `headerLen bs = ⌈log₂ s⌉` header
  bits and `payloadLen bs = maxᵢ boxLen Bᵢ` payload bits, a word has `wordLen bs = h₀ + e` bits.
* `decode bs u` reads the header in binary (most significant bit first), rejects an unused header,
  rejects unless the first `e - eᵢ` payload bits are zero, splits the rest into the fields of the
  box, rejects a field outside its side or a tuple failing the test, and otherwise returns the
  output. `encode` writes the word of a tuple.
* `validWordEquiv`: the words of length `q` that decode are in bijection with the represented set
  `S`; every point of `S` has exactly one word (`existsUnique_word`, `card_decode_eq_some`) and
  there are exactly `|S|` valid words (`card_decode_isSome`).
* `pad`: `|S| ≤ 2 ^ q ≤ 2 ^ (d₀ + 1) s C₀ |S|` under `SizeBound bs C₀ S`, from the bound
  `2 ^ q ≤ 2 ^ (d₀ + 1) s maxᵢ Wᵢ` in terms of the largest box (`two_pow_wordLen_le`).
-/

@[expose] public section

namespace LinearFiber.Padding

open Box

variable {α : Type*}

/-! ## Binary fields -/

/-- Value of a bit list, most significant bit first. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat * 2 ^ l.length + ofBits l

/-- The `k` low bits of `n`, most significant first. -/
def toBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, n => n.testBit k :: toBits k n

@[simp] theorem ofBits_nil : ofBits [] = 0 := rfl

@[simp] theorem length_toBits (k n : ℕ) : (toBits k n).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [toBits, ih]

theorem ofBits_lt (l : List Bool) : ofBits l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [ofBits, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem ofBits_toBits (k n : ℕ) : ofBits (toBits k n) = n % 2 ^ k := by
  induction k with
  | zero => simp [toBits, Nat.mod_one]
  | succ k ih =>
    rw [toBits, ofBits, ih, length_toBits, Nat.mod_pow_succ, Nat.toNat_testBit]
    ring

theorem ofBits_toBits_of_lt {k n : ℕ} (h : n < 2 ^ k) : ofBits (toBits k n) = n := by
  rw [ofBits_toBits, Nat.mod_eq_of_lt h]

/-- `toBits k` only sees `n % 2 ^ k`. -/
theorem toBits_mod (k n : ℕ) : toBits k (n % 2 ^ k) = toBits k n := by
  suffices ∀ j ≤ k, toBits j (n % 2 ^ k) = toBits j n from this k le_rfl
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [toBits, toBits, ih (by omega), Nat.testBit_mod_two_pow]
    simp [show j < k by omega]

theorem toBits_ofBits (l : List Bool) : toBits l.length (ofBits l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hl := ofBits_lt l
    rw [List.length_cons, toBits, ofBits, mul_comm, Nat.testBit_two_pow_mul_add _ hl,
      ← toBits_mod]
    have hm : (2 ^ l.length * b.toNat + ofBits l) % 2 ^ l.length = ofBits l := by
      simp [Nat.mod_eq_of_lt hl]
    rw [hm, ih]
    cases b <;> simp

theorem toBits_injOn {k n n' : ℕ} (hn : n < 2 ^ k) (hn' : n' < 2 ^ k)
    (h : toBits k n = toBits k n') : n = n' := by
  rw [← ofBits_toBits_of_lt hn, ← ofBits_toBits_of_lt hn', h]

/-! ## Field lengths -/

/-- Number `⌈log₂ w⌉` of bits of a field for a side of width `w`; `0` for `w = 1`. -/
def fieldLen (w : ℕ) : ℕ := (w - 1).size

theorem le_two_pow_fieldLen (w : ℕ) : w ≤ 2 ^ fieldLen w := by
  have := Nat.lt_size_self (w - 1)
  rw [fieldLen]
  omega

theorem two_pow_fieldLen_lt {w : ℕ} (hw : 0 < w) : 2 ^ fieldLen w < 2 * w := by
  rw [fieldLen]
  rcases (w - 1).size.eq_zero_or_pos with h | h
  · rw [h]; omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
    have := Nat.lt_size.1 (show k < (w - 1).size by omega)
    rw [hk, zero_add, pow_succ]
    omega

theorem fieldLen_le_iff {w k : ℕ} : fieldLen w ≤ k ↔ w ≤ 2 ^ k := by
  rw [fieldLen, Nat.size_le]
  have := Nat.one_le_two_pow (n := k)
  omega

/-- `fieldLen w = ⌈log₂ w⌉`. -/
theorem fieldLen_eq_clog (w : ℕ) : fieldLen w = Nat.clog 2 w :=
  le_antisymm_iff.2 ⟨fieldLen_le_iff.2 (Nat.le_pow_clog (by decide) w),
    Nat.clog_le_of_le_pow (le_two_pow_fieldLen w)⟩

@[simp] theorem fieldLen_one : fieldLen 1 = 0 := rfl

/-! ## Lengths of a box and of a list -/

/-- Field lengths of the coordinates of a box. -/
def fieldLens (B : Box α) : List ℕ := List.ofFn fun j => fieldLen (B.width j)

/-- Number `eᵢ` of bits of the fields of a box; `0` without coordinates. -/
def boxLen (B : Box α) : ℕ := ∑ j, fieldLen (B.width j)

/-- Number `h₀ = ⌈log₂ s⌉` of header bits. -/
def headerLen (bs : List (Box α)) : ℕ := fieldLen bs.length

/-- Number `e = maxᵢ eᵢ` of payload bits, `0` for the empty list. -/
def payloadLen (bs : List (Box α)) : ℕ := (bs.map boxLen).foldr max 0

/-- Common length `q = h₀ + e` of the words. -/
def wordLen (bs : List (Box α)) : ℕ := headerLen bs + payloadLen bs

/-- The largest number `maxᵢ Wᵢ` of tuples of a box, `0` for the empty list. -/
def maxSize (bs : List (Box α)) : ℕ := (bs.map Box.size).foldr max 0

theorem sum_fieldLens (B : Box α) : (fieldLens B).sum = boxLen B := by
  simp [fieldLens, boxLen, List.sum_ofFn]

theorem length_fieldLens (B : Box α) : (fieldLens B).length = B.dim := by
  simp [fieldLens]

private theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem foldr_max_mem {l : List ℕ} (h : l ≠ []) : l.foldr max 0 ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases eq_or_ne l [] with rfl | hl
    · simp
    · rcases max_choice b (l.foldr max 0) with h' | h' <;> rw [h']
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hl)

theorem boxLen_le_payloadLen {bs : List (Box α)} {B : Box α} (hB : B ∈ bs) :
    boxLen B ≤ payloadLen bs :=
  le_foldr_max (List.mem_map_of_mem hB)

theorem exists_payloadLen_eq {bs : List (Box α)} (hs : bs ≠ []) :
    ∃ B ∈ bs, boxLen B = payloadLen bs :=
  List.mem_map.1 (foldr_max_mem (by simpa using hs))

theorem size_le_maxSize {bs : List (Box α)} {B : Box α} (hB : B ∈ bs) : B.size ≤ maxSize bs :=
  le_foldr_max (List.mem_map_of_mem hB)

theorem exists_maxSize_eq {bs : List (Box α)} (hs : bs ≠ []) :
    ∃ B ∈ bs, B.size = maxSize bs :=
  List.mem_map.1 (foldr_max_mem (by simpa using hs))

/-! ## Splitting into fields -/

/-- Cut a word into consecutive pieces of the given lengths. -/
def split : List ℕ → List Bool → List (List Bool)
  | [], _ => []
  | k :: ks, u => u.take k :: split ks (u.drop k)

theorem length_split (ks : List ℕ) (u : List Bool) : (split ks u).length = ks.length := by
  induction ks generalizing u with
  | nil => rfl
  | cons k ks ih => simp [split, ih]

theorem split_flatten : ∀ cs : List (List Bool), split (cs.map List.length) cs.flatten = cs
  | [] => rfl
  | c :: cs => by simp [split, split_flatten cs]

theorem flatten_split : ∀ (ks : List ℕ) (u : List Bool), u.length = ks.sum →
    (split ks u).flatten = u
  | [], u, h => by simp at h; simp [split, h]
  | k :: ks, u, h => by
    simp only [split, List.flatten_cons]
    rw [flatten_split ks _ (by simp at h ⊢; omega), List.take_append_drop]

theorem length_getElem_split : ∀ (ks : List ℕ) (u : List Bool), u.length = ks.sum →
    ∀ (j : ℕ) (hj : j < (split ks u).length), (split ks u)[j].length = ks[j]'(by
      simpa [length_split] using hj)
  | [], _, _, _, hj => by simp [split] at hj
  | k :: ks, u, h, 0, _ => by simp [split] at h ⊢; omega
  | k :: ks, u, h, j + 1, hj => by
    simp only [split, List.getElem_cons_succ, List.sum_cons] at h hj ⊢
    exact length_getElem_split ks _ (by simp; omega) j _

/-! ## Encoding and decoding -/

/-- The fields of a tuple, written one after the other. -/
def encodeTuple (B : Box α) (y : Fin B.dim → ℕ) : List Bool :=
  (List.ofFn fun j => toBits (fieldLen (B.width j)) (y j)).flatten

/-- The tuple whose fields are the consecutive pieces of `v`. -/
def decodeTuple (B : Box α) (v : List Bool) : Fin B.dim → ℕ :=
  fun j => ofBits ((split (fieldLens B) v).getD j [])

/-- Payload of `e` bits for a tuple of `B`: `e - eᵢ` zeroes, then the fields. -/
def encodeBox (B : Box α) (e : ℕ) (y : Fin B.dim → ℕ) : List Bool :=
  List.replicate (e - boxLen B) false ++ encodeTuple B y

/-- Decode a payload of `e` bits within the box `B`: the padding must be zero, every field must
lie in its side and the tuple must pass the test. -/
def decodeBox (B : Box α) (e : ℕ) (v : List Bool) : Option α :=
  if v.take (e - boxLen B) = List.replicate (e - boxLen B) false ∧
      (∀ j, decodeTuple B (v.drop (e - boxLen B)) j < B.width j) ∧
      B.test (decodeTuple B (v.drop (e - boxLen B))) = true then
    some (B.out (decodeTuple B (v.drop (e - boxLen B))))
  else none

/-- The word of tuple `y` of the box with index `i`: header, padding, fields. -/
def encode (bs : List (Box α)) (i : ℕ) (B : Box α) (y : Fin B.dim → ℕ) : List Bool :=
  toBits (headerLen bs) i ++ encodeBox B (payloadLen bs) y

/-- Decode a word: an unused header or a failed check gives `none`. -/
def decode (bs : List (Box α)) (u : List Bool) : Option α :=
  match bs[ofBits (u.take (headerLen bs))]? with
  | some B => decodeBox B (payloadLen bs) (u.drop (headerLen bs))
  | none => none

theorem decodeTuple_apply (B : Box α) (v : List Bool) (j : Fin B.dim) :
    decodeTuple B v j = ofBits ((split (fieldLens B) v).getD j []) := rfl

theorem length_encodeTuple (B : Box α) (y : Fin B.dim → ℕ) :
    (encodeTuple B y).length = boxLen B := by
  simp [encodeTuple, List.length_flatten, List.sum_ofFn, boxLen, Function.comp_def]

theorem decodeTuple_encodeTuple {B : Box α} {y : Fin B.dim → ℕ} (hy : ∀ j, y j < B.width j) :
    decodeTuple B (encodeTuple B y) = y := by
  have hmap : (List.ofFn fun j => toBits (fieldLen (B.width j)) (y j)).map List.length =
      fieldLens B := by
    simp [fieldLens, List.map_ofFn, Function.comp_def]
  funext j
  rw [decodeTuple, encodeTuple, ← hmap, split_flatten, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn]
  simp only [j.is_lt, ↓reduceDIte, Option.getD_some]
  exact ofBits_toBits_of_lt ((hy j).trans_le (le_two_pow_fieldLen _))

theorem encodeTuple_decodeTuple {B : Box α} {v : List Bool} (hv : v.length = boxLen B) :
    encodeTuple B (decodeTuple B v) = v := by
  have hv' : v.length = (fieldLens B).sum := by rw [sum_fieldLens, hv]
  conv_rhs => rw [← flatten_split _ _ hv']
  rw [encodeTuple]
  congr 1
  refine List.ext_getElem (by simp [length_split, length_fieldLens]) fun j h₁ h₂ => ?_
  have hlen := length_getElem_split _ _ hv' j h₂
  rw [List.getElem_ofFn, decodeTuple_apply, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h₂, Option.getD_some]
  conv_rhs => rw [← toBits_ofBits (split (fieldLens B) v)[j]]
  congr 1
  rw [hlen]
  simp [fieldLens]

theorem length_encodeBox {B : Box α} {e : ℕ} (he : boxLen B ≤ e) (y : Fin B.dim → ℕ) :
    (encodeBox B e y).length = e := by
  simp [encodeBox, length_encodeTuple]
  omega

theorem decodeBox_encodeBox {B : Box α} (e : ℕ) {y : Fin B.dim → ℕ}
    (hy : ∀ j, y j < B.width j) :
    decodeBox B e (encodeBox B e y) = if B.test y = true then some (B.out y) else none := by
  have h₁ : (encodeBox B e y).take (e - boxLen B) = List.replicate (e - boxLen B) false := by
    simp [encodeBox, List.take_left']
  have h₂ : (encodeBox B e y).drop (e - boxLen B) = encodeTuple B y := by
    simp [encodeBox, List.drop_left']
  simp only [decodeBox, h₁, h₂, decodeTuple_encodeTuple hy, true_and, hy, implies_true]

theorem length_encode {bs : List (Box α)} {B : Box α} (hB : B ∈ bs) (i : ℕ)
    (y : Fin B.dim → ℕ) : (encode bs i B y).length = wordLen bs := by
  simp [encode, length_encodeBox (boxLen_le_payloadLen hB), wordLen]

theorem decode_encode {bs : List (Box α)} {i : ℕ} {B : Box α} (hB : bs[i]? = some B)
    {y : Fin B.dim → ℕ} (hy : ∀ j, y j < B.width j) :
    decode bs (encode bs i B y) = if B.test y = true then some (B.out y) else none := by
  have hi : i < 2 ^ headerLen bs :=
    (List.getElem?_eq_some_iff.1 hB).1.trans_le (le_two_pow_fieldLen _)
  have h₁ : (encode bs i B y).take (headerLen bs) = toBits (headerLen bs) i := by
    simp [encode, List.take_left']
  have h₂ : (encode bs i B y).drop (headerLen bs) = encodeBox B (payloadLen bs) y := by
    simp [encode, List.drop_left']
  rw [decode, h₁, h₂, ofBits_toBits_of_lt hi, hB]
  exact decodeBox_encodeBox _ hy

/-- An unused header decodes to `none`, whatever the payload. -/
theorem decode_eq_none_of_header {bs : List (Box α)} {u : List Bool}
    (h : bs.length ≤ ofBits (u.take (headerLen bs))) : decode bs u = none := by
  rw [decode, List.getElem?_eq_none h]

/-- A decoded word lies in some box: a valid tuple whose output is the result. -/
theorem exists_of_decode_eq_some {bs : List (Box α)} {u : List Bool} {x : α}
    (h : decode bs u = some x) :
    ∃ i B y, bs[i]? = some B ∧ B.IsValid y ∧ B.out y = x ∧
      y = decodeTuple B ((u.drop (headerLen bs)).drop (payloadLen bs - boxLen B)) ∧
      i = ofBits (u.take (headerLen bs)) ∧
      (u.drop (headerLen bs)).take (payloadLen bs - boxLen B) =
        List.replicate (payloadLen bs - boxLen B) false := by
  rw [decode] at h
  split at h
  next B hB =>
    rw [decodeBox] at h
    split_ifs at h with hc
    obtain ⟨hpad, hw, ht⟩ := hc
    exact ⟨_, B, _, hB, ⟨mem_tuples.2 hw, ht⟩, Option.some_injective _ h, rfl, rfl, hpad⟩
  next => exact absurd h (by simp)

/-- Every word of length `q` that decodes is the word of its tuple. -/
theorem eq_encode_of_decode_eq_some {bs : List (Box α)} {u : List Bool} {x : α}
    (hu : u.length = wordLen bs) (h : decode bs u = some x) :
    ∃ i B y, bs[i]? = some B ∧ B.IsValid y ∧ B.out y = x ∧ u = encode bs i B y := by
  obtain ⟨i, B, y, hB, hy, hx, rfl, rfl, hpad⟩ := exists_of_decode_eq_some h
  refine ⟨_, B, _, hB, hy, hx, ?_⟩
  have hle := boxLen_le_payloadLen (List.mem_of_getElem? hB)
  set v := u.drop (headerLen bs)
  have hv : v.length = payloadLen bs := by simp [v, hu, wordLen]
  have hw : (v.drop (payloadLen bs - boxLen B)).length = boxLen B := by simp [hv]; omega
  rw [encode, encodeBox, ← hpad, encodeTuple_decodeTuple hw, List.take_append_drop]
  have ht : (u.take (headerLen bs)).length = headerLen bs := by simp [hu, wordLen]
  conv_lhs => rw [← List.take_append_drop (headerLen bs) u]
  congr 1
  conv_lhs => rw [← toBits_ofBits (u.take (headerLen bs)), ht]

/-- The header of a word determines the index of its box. -/
theorem index_eq_of_encode_eq {bs : List (Box α)} {i i' : ℕ} {B B' : Box α} (hB : bs[i]? = some B)
    (hB' : bs[i']? = some B') {y : Fin B.dim → ℕ} {y' : Fin B'.dim → ℕ}
    (h : encode bs i B y = encode bs i' B' y') : i = i' := by
  have hi : i < 2 ^ headerLen bs :=
    (List.getElem?_eq_some_iff.1 hB).1.trans_le (le_two_pow_fieldLen _)
  have hi' : i' < 2 ^ headerLen bs :=
    (List.getElem?_eq_some_iff.1 hB').1.trans_le (le_two_pow_fieldLen _)
  have := congrArg (fun u => ofBits (u.take (headerLen bs))) h
  simpa [encode, List.take_left', ofBits_toBits_of_lt hi, ofBits_toBits_of_lt hi'] using this

/-! ## Valid words and outputs -/

variable {bs : List (Box α)} {S : Set α}

/-- A decoded word gives a point of the represented set. -/
theorem decode_mem (h : Represents bs S) {u : List Bool} {x : α} (hu : decode bs u = some x) :
    x ∈ S := by
  obtain ⟨i, B, y, hB, hy, hx, -⟩ := exists_of_decode_eq_some hu
  rw [h.cover]
  exact image_subset_biUnion (List.mem_of_getElem? hB) (mem_image.2 ⟨y, hy, hx⟩)

/-- Every point of the represented set has a word of length `q`. -/
theorem exists_word (h : Represents bs S) {x : α} (hx : x ∈ S) :
    ∃ u, u.length = wordLen bs ∧ decode bs u = some x := by
  rw [h.cover] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨B, hB, hx⟩ := hx
  obtain ⟨y, ⟨hy, ht⟩, rfl⟩ := mem_image.1 hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hB
  exact ⟨encode bs i B y, length_encode hB i y, by
    simp [decode_encode hi (mem_tuples.1 hy), ht]⟩

/-- Two words of length `q` with the same output are equal. -/
theorem word_unique (h : Represents bs S) {u u' : List Bool} {x : α}
    (hu : u.length = wordLen bs) (hu' : u'.length = wordLen bs) (hd : decode bs u = some x)
    (hd' : decode bs u' = some x) : u = u' := by
  obtain ⟨i, B, y, hB, hy, hx, rfl⟩ := eq_encode_of_decode_eq_some hu hd
  obtain ⟨i', B', y', hB', hy', hx', rfl⟩ := eq_encode_of_decode_eq_some hu' hd'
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

/-- Exactly one word of length `q` yields each point of the represented set. -/
theorem existsUnique_word (h : Represents bs S) {x : α} (hx : x ∈ S) :
    ∃! u, u.length = wordLen bs ∧ decode bs u = some x := by
  obtain ⟨u, hu, hd⟩ := exists_word h hx
  exact ⟨u, ⟨hu, hd⟩, fun u' ⟨hu', hd'⟩ => word_unique h hu' hu hd' hd⟩

/-! ### Words as functions on `Fin q` -/

/-- A word of length `q` is `List.ofFn w` for some `w : Fin q → Bool`. -/
private theorem ofFn_eq_iff {q : ℕ} {u : List Bool} (hu : u.length = q) :
    ∃ w : Fin q → Bool, List.ofFn w = u :=
  ⟨fun i => u[i.1]'(by omega), List.ext_getElem (by simp [hu]) fun j _ _ => by simp⟩

/-- Valid words of length `q` correspond to the points of the represented set. -/
noncomputable def validWordEquiv (h : Represents bs S) :
    {w : Fin (wordLen bs) → Bool // (decode bs (List.ofFn w)).isSome} ≃ S :=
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

theorem validWordEquiv_apply (h : Represents bs S)
    (w : {w : Fin (wordLen bs) → Bool // (decode bs (List.ofFn w)).isSome}) :
    decode bs (List.ofFn w.1) = some (validWordEquiv h w : α) :=
  (Option.some_get w.2).symm

/-- Each point of the represented set has exactly one word of length `q`. -/
theorem card_decode_eq_some [DecidableEq α] (h : Represents bs S) {x : α} (hx : x ∈ S) :
    (Finset.univ.filter fun w : Fin (wordLen bs) → Bool =>
      decode bs (List.ofFn w) = some x).card = 1 := by
  obtain ⟨u, hu, hd⟩ := exists_word h hx
  obtain ⟨w, rfl⟩ := ofFn_eq_iff hu
  refine Finset.card_eq_one.2 ⟨w, Finset.ext fun w' => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hd' => List.ofFn_injective (word_unique h (by simp) (by simp) hd' hd),
    fun hw => hw ▸ hd⟩

/-- A point outside the represented set has no word. -/
theorem card_decode_eq_some_of_notMem [DecidableEq α] (h : Represents bs S) {x : α} (hx : x ∉ S) :
    (Finset.univ.filter fun w : Fin (wordLen bs) → Bool =>
      decode bs (List.ofFn w) = some x).card = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ _ hd => hx (decode_mem h hd))

/-- Exactly `|S|` words of length `q` are valid. -/
theorem card_decode_isSome (h : Represents bs S) :
    (Finset.univ.filter fun w : Fin (wordLen bs) → Bool =>
      (decode bs (List.ofFn w)).isSome).card = S.ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (validWordEquiv h).symm, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-! ## The length of the words -/

theorem ncard_le_two_pow_wordLen (h : Represents bs S) : S.ncard ≤ 2 ^ wordLen bs := by
  rw [← card_decode_isSome h]
  refine (Finset.card_filter_le _ _).trans ?_
  simp

theorem two_pow_headerLen_lt (hs : bs ≠ []) : 2 ^ headerLen bs < 2 * bs.length :=
  two_pow_fieldLen_lt (List.length_pos_iff.2 hs)

/-- `2 ^ eᵢ ≤ 2 ^ dᵢ Wᵢ`: each side at most doubles. -/
theorem two_pow_boxLen_le (B : Box α) : 2 ^ boxLen B ≤ 2 ^ B.dim * B.size := by
  rw [boxLen, ← Finset.prod_pow_eq_pow_sum, Box.size]
  calc ∏ j, 2 ^ fieldLen (B.width j) ≤ ∏ j, 2 * B.width j :=
        Finset.prod_le_prod fun j _ =>
          (two_pow_fieldLen_lt (B.width_pos j)).le
    _ = 2 ^ B.dim * ∏ j, B.width j := by simp [Finset.prod_mul_distrib]

/-- The bound in terms of the largest box: `2 ^ q ≤ 2 ^ (d₀ + 1) s maxᵢ Wᵢ`. -/
theorem two_pow_wordLen_le (hs : bs ≠ []) :
    2 ^ wordLen bs ≤ 2 ^ (maxDim bs + 1) * bs.length * maxSize bs := by
  obtain ⟨B, hB, he⟩ := exists_payloadLen_eq hs
  have h₁ := two_pow_headerLen_lt hs
  have h₂ : 2 ^ payloadLen bs ≤ 2 ^ maxDim bs * maxSize bs := by
    rw [← he]
    exact (two_pow_boxLen_le B).trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (dim_le_maxDim hB)) (size_le_maxSize hB))
  calc 2 ^ wordLen bs = 2 ^ headerLen bs * 2 ^ payloadLen bs := by rw [wordLen, pow_add]
    _ ≤ (2 * bs.length) * (2 ^ maxDim bs * maxSize bs) := Nat.mul_le_mul h₁.le h₂
    _ = 2 ^ (maxDim bs + 1) * bs.length * maxSize bs := by ring

theorem wordLen_le_log (hs : bs ≠ []) :
    wordLen bs ≤ Nat.log 2 (2 ^ (maxDim bs + 1) * bs.length * maxSize bs) :=
  Nat.le_log_of_pow_le (by decide) (two_pow_wordLen_le hs)

/-- The padding lemma: `|S| ≤ 2 ^ q ≤ 2 ^ (d₀ + 1) s C₀ |S|`. -/
theorem pad (h : Represents bs S) (hs : bs ≠ []) {C₀ : ℝ} (hC : SizeBound bs C₀ S) :
    (S.ncard : ℝ) ≤ 2 ^ wordLen bs ∧
      (2 : ℝ) ^ wordLen bs ≤ 2 ^ (maxDim bs + 1) * bs.length * C₀ * S.ncard := by
  refine ⟨by exact_mod_cast ncard_le_two_pow_wordLen h, ?_⟩
  obtain ⟨B, hB, hW⟩ := exists_maxSize_eq hs
  have hW' : (maxSize bs : ℝ) ≤ C₀ * S.ncard := hW ▸ hC B hB
  calc (2 : ℝ) ^ wordLen bs ≤ ((2 ^ (maxDim bs + 1) * bs.length * maxSize bs : ℕ) : ℝ) := by
        exact_mod_cast two_pow_wordLen_le hs
    _ = 2 ^ (maxDim bs + 1) * bs.length * (maxSize bs : ℝ) := by push_cast; ring
    _ ≤ 2 ^ (maxDim bs + 1) * bs.length * (C₀ * S.ncard) := by gcongr
    _ = 2 ^ (maxDim bs + 1) * bs.length * C₀ * S.ncard := by ring

/-- The same for a nonempty set, the hypothesis of the paper. -/
theorem pad_of_nonempty (h : Represents bs S) (hS : S.Nonempty) {C₀ : ℝ}
    (hC : SizeBound bs C₀ S) :
    (S.ncard : ℝ) ≤ 2 ^ wordLen bs ∧
      (2 : ℝ) ^ wordLen bs ≤ 2 ^ (maxDim bs + 1) * bs.length * C₀ * S.ncard :=
  pad h (fun hs => hS.ne_empty (represents_nil.1 (hs ▸ h))) hC

/-! ## Boundary examples -/

section Examples

example : (fieldLen 1, fieldLen 2, fieldLen 3, fieldLen 4, fieldLen 5) = (0, 1, 2, 2, 3) := by
  decide
example : toBits 3 5 = [true, false, true] ∧ ofBits [false, true, true] = 3 := by decide
example : toBits 0 5 = [] := rfl

/-- The three branches `x₃ = t` of `x₁ + x₂ + 2 x₃ = 5, x₃ + x₄ = 2`, with `x₁ < 6 - 2 t`. -/
def exBranch (t : Fin 3) : Box (List ℕ) where
  dim := 1
  width := ![6 - 2 * t.val]
  width_pos j := by fin_cases j; simp; omega
  test _ := true
  out y := [y 0, 5 - 2 * t.val - y 0, t.val, 2 - t.val]

def exBranches : List (Box (List ℕ)) := [exBranch 0, exBranch 1, exBranch 2]

/-- Two header bits, three payload bits. -/
example : headerLen exBranches = 2 ∧ payloadLen exBranches = 3 ∧ wordLen exBranches = 5 := by
  decide
/-- `01 011` selects `x₃ = 1`, passes the padding bit and sets `x₁ = 3`. -/
example : decode exBranches [false, true, false, true, true] = some [3, 0, 1, 1] := by decide
/-- `01 111` fails at the padding bit, `00 110` selects six, outside the first interval, and the
header `11` is unused. -/
example : decode exBranches [false, true, true, true, true] = none := by decide
example : decode exBranches [false, false, true, true, false] = none := by decide
example : decode exBranches [true, true, false, false, false] = none := by decide
/-- Twelve of the thirty-two words are valid. -/
example : (Finset.univ.filter fun w : Fin 5 → Bool =>
    (decode exBranches (List.ofFn w)).isSome).card = 12 := by decide

/-- A single point: words of length zero, and the empty word is valid. -/
example : wordLen [Box.point 7] = 0 ∧ decode [Box.point 7] [] = some 7 := by decide
example (S : Set ℕ) (h : Represents [Box.point 7] S) :
    (S.ncard : ℝ) ≤ 2 ^ wordLen [Box.point 7] ∧
      (2 : ℝ) ^ wordLen [Box.point 7] ≤
        2 ^ (maxDim [Box.point 7] + 1) * [Box.point 7].length * 1 * S.ncard := by
  have hS : S = {7} := h.cover.trans (by simp [image_point])
  refine pad h (by simp) fun B hB => ?_
  simp only [List.mem_singleton] at hB
  subst hB hS
  simp

/-- A box with a side of width one (an empty field) next to a box without coordinates. -/
def exFlat : Box (List ℕ) where
  dim := 2
  width := ![1, 3]
  width_pos j := by fin_cases j <;> decide
  test _ := true
  out y := [y 0, y 1]

example : boxLen exFlat = 2 ∧ wordLen [exFlat, Box.point [9]] = 3 := by decide
example : decode [exFlat, Box.point [9]] [false, true, false] = some [0, 2] := by decide
example : decode [exFlat, Box.point [9]] [false, true, true] = none := by decide
example : decode [exFlat, Box.point [9]] [true, false, false] = some [9] := by decide
example : decode [exFlat, Box.point [9]] [true, false, true] = none := by decide

/-- The empty list: words of length zero, none valid, so `2 ^ q ≤ C |S|` fails and the bound
needs a nonempty list. -/
example : wordLen ([] : List (Box ℕ)) = 0 ∧ decode ([] : List (Box ℕ)) [] = none := by decide

end Examples

end LinearFiber.Padding
