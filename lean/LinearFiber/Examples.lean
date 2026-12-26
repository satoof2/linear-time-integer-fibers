module

public import LinearFiber.Tree
public import LinearFiber.Uniform
public import LinearFiber.Boundary
public import LinearFiber.Main

/-!
# Worked examples

Regression checks of the worked examples and of the applications. Each count below is proved: the
fiber is identified with the valid tuples of explicit boxes (`represents_affine`) and the tuples
are enumerated in the kernel (`decide +kernel`). Timings and frequencies observed in sampling runs
are measurements and are not stated here.

* **A query with a congruence**: `2 x + 3 y + 5 z = 1025`, `z + w = 2`. All solutions
  (`mem_congFiber_iff_exists`), the three leaves `z = 0, 1, 2` with `171, 171, 169` valid tuples
  (`congBoxes_validCount`, 511 solutions in all), the basic code with two header bits and nine
  bits for `y` (`wordLen_congBoxes`), the word `10 100000001` for `(122, 257, 2, 0)` and its
  failing neighbours (`decode_congBoxes`), success probability `511 / 2048` and mean
  `2048 / 511` trials (`congBoxes_sampler`). After recoding `y = 2 u + r` every tuple is valid,
  the code has ten bits and success probability `511 / 1024` (`recodedBoxes_validCount`,
  `decode_recodedBoxes`, `recodedBoxes_sampler`); the prefixes of the third leaf are decided as in
  the paper (`recoded_prefix`).
* **The three-by-three table** with row sums `(8, 1, 1)` and column sums `(6, 2, 2)`: with the first
  row and column as tree, nine of the sixteen bit patterns are valid, exactly those whose lower
  row sums are at most one (`treeBox_enumeration`); the nine tables (`tabFiber_eq`); acceptance
  exactly `9 / 16` for the tree of the paper (`treeBox_sampler`) and for every maximum-weight
  spanning tree of the corollary (`maxWeightTree_sampler`); `84` candidates for the upper left
  block (`blockBox_enumeration`).
* **Applications**: exact counts and acceptance ratios of the moment table (`moment_counts`), the
  thin example `(10, 1, 3)` and the parity example `(10, 20, 41)` (`moment_thin`,
  `moment_parity`), the `q + 1` count vectors of the replicated design and acceptance `5 / 8` at
  `q = 4` (`ncard_designFiber`, `design_acceptance`), the acceptance `184 / 1734` of the box for
  parts `2, 3, 5` at `b = 100` (`part_counts`), and the round counts and the `304` bits of the
  prefix test on `u + v ≤ 7` (`prefix_square`).
* **The theorem on a fixed matrix** at these matrices: the algorithm `Main.mainExec` answers
  `finite` on the query with a congruence, the table, the design and parts `2, 3, 5` at
  `b = 100`, and `empty` without random bits at the thin moment example and at the unattainable
  total `1` (`main_cong`, `main_table`, `main_design`, `main_partition`, `main_moment`).
-/

@[expose] public section

open Matrix Set MeasureTheory
open scoped ENNReal

namespace LinearFiber.Examples

/-! ## Checking a list of boxes -/

section Represents

variable {α : Type*}

/-- An affine box with explicit data represents `S` if `coord` reads the tuple off the recovered
point: solutions `x` of `D x = g + G y` with `y` in the box lie in `S` and have `coord x = y`, and
every point of `S` arises in this way. -/
theorem represents_affine {m d : ℕ} {w : Fin d → ℕ} (hw : ∀ j, 0 < w j) {D : ℕ} (hD : 0 < D)
    (g : Fin m → ℤ) (G : Matrix (Fin m) (Fin d) ℤ) {S : Set (Fin m → ℕ)}
    (coord : (Fin m → ℕ) → Fin d → ℕ)
    (h₁ : ∀ (y : Fin d → ℕ) (x : Fin m → ℕ), (∀ j, y j < w j) →
      (∀ i, (D : ℤ) * x i = (g + G *ᵥ fun j => (y j : ℤ)) i) → x ∈ S ∧ coord x = y)
    (h₂ : ∀ x ∈ S, (∀ j, coord x j < w j) ∧
      ∀ i, (D : ℤ) * x i = (g + G *ᵥ fun j => (coord x j : ℤ)) i) :
    Box.Represents [(AffineBox.mk d w hw D hD g G).toBox] S := by
  set P := AffineBox.mk d w hw D hD g G
  have hD' : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  have hD₀ : (0 : ℤ) < D := by exact_mod_cast hD
  have hvalid : ∀ y : Fin d → ℕ, P.toBox.IsValid y ↔
      (∀ j, y j < w j) ∧ ∀ i, (D : ℤ) ∣ P.numer y i ∧ 0 ≤ P.numer y i := fun y =>
    and_congr Box.mem_tuples decide_eq_true_iff
  have hout : ∀ y : Fin d → ℕ, P.toBox.IsValid y → ∀ i, (D : ℤ) * P.out y i = P.numer y i := by
    intro y hy i
    obtain ⟨hd, h0⟩ := ((hvalid y).1 hy).2 i
    change (D : ℤ) * ((P.numer y i / D).toNat : ℤ) = _
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg h0 hD₀.le), Int.mul_ediv_cancel' hd]
  have key : ∀ y : Fin d → ℕ, P.toBox.IsValid y → P.out y ∈ S ∧ coord (P.out y) = y :=
    fun y hy => h₁ y _ ((hvalid y).1 hy).1 (hout y hy)
  refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
  · intro B hB
    obtain rfl := List.mem_singleton.1 hB
    intro y hy y' hy' h
    exact (key y (Box.mem_validTuples.1 hy)).2.symm.trans
      ((congrArg coord h).trans (key y' (Box.mem_validTuples.1 hy')).2)
  · ext x
    simp only [List.mem_singleton, iUnion_iUnion_eq_left, Box.mem_image]
    constructor
    · intro hx
      obtain ⟨hlt, heq⟩ := h₂ x hx
      have hv : P.toBox.IsValid (coord x) := (hvalid _).2 ⟨hlt, fun i =>
        ⟨⟨x i, (heq i).symm⟩, (mul_nonneg hD₀.le (Int.natCast_nonneg _)).trans_eq (heq i)⟩⟩
      refine ⟨coord x, hv, funext fun i => ?_⟩
      have h := (hout _ hv i).trans (heq i).symm
      exact_mod_cast mul_left_cancel₀ hD' h
    · rintro ⟨y, hy, rfl⟩
      exact (key y hy).1

/-- A set represented by one box has as many points as the box has valid tuples. -/
theorem ncard_eq_validCount {B : Box α} {S : Set α} (h : Box.Represents [B] S) :
    S.ncard = B.validCount := by simpa using h.ncard_eq

/-- The success probability of a full-word trial as a fraction of the `2 ^ q` words. -/
theorem succProb_padTrial {bs : List (Box α)} {S : Set α} (h : Box.Represents bs S)
    (cost : List Bool → ℕ) {n q : ℕ} (hn : S.ncard = n) (hq : Padding.wordLen bs = q) :
    (Uniform.padTrial bs cost).succProb = (n : ℝ≥0∞) / 2 ^ q := by
  rw [Uniform.succProb_eq h (Uniform.padTrial_result bs cost), hn, hq, ← ENNReal.inv_pow,
    div_eq_mul_inv]

/-- The expected number of trials of the restarted sampler. -/
theorem lintegral_trials_padTrial {bs : List (Box α)} {S : Set α} (h : Box.Represents bs S)
    (cost : List Bool → ℕ) {n q : ℕ} (hn : S.ncard = n) (hq : Padding.wordLen bs = q) :
    ∫⁻ ω, ((Uniform.padTrial bs cost).trials ω : ℝ≥0∞) ∂fairBits = 2 ^ q / (n : ℝ≥0∞) := by
  rw [Trial.lintegral_trials, succProb_padTrial h cost hn hq, ENNReal.inv_div]
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)

/-- If the number of tuples is a power of two, no word is lost to rounding the sides. -/
theorem boxLen_of_size {B : Box α} {q : ℕ} (h : B.size = 2 ^ q) : Padding.boxLen B = q := by
  have hw : ∀ j, ∃ a, B.width j = 2 ^ a := fun j => by
    have hd : B.width j ∣ B.size := Finset.dvd_prod_of_mem B.width (Finset.mem_univ j)
    rw [h] at hd
    obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    exact ⟨a, ha⟩
  choose a ha using hw
  have hs : (2 : ℕ) ^ ∑ j, a j = 2 ^ q := by
    rw [← h, Box.size, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun j _ => (ha j).symm
  rw [← Nat.pow_right_injective le_rfl hs, Padding.boxLen]
  exact Finset.sum_congr rfl fun j _ => by
    rw [ha, Padding.fieldLen_eq_clog, Nat.clog_pow _ _ (by decide)]

end Represents

/-! ## A query with a congruence -/

section Congruence

/-- `2 x + 3 y + 5 z = 1025`, `z + w = 2` in the coordinates `x, y, z, w`. -/
def congMat : Matrix (Fin 2) (Fin 4) ℤ := !![2, 3, 5, 0; 0, 0, 1, 1]

/-- The right-hand side `(1025, 2)`. -/
def congRhs : Fin 2 → ℤ := ![1025, 2]

theorem mem_congFiber {x : Fin 4 → ℕ} :
    x ∈ fiber congMat congRhs ↔ 2 * x 0 + 3 * x 1 + 5 * x 2 = 1025 ∧ x 2 + x 3 = 2 := by
  rw [mem_fiber, funext_iff]
  simp [congMat, congRhs, mulVec, dotProduct, Fin.sum_univ_four]
  omega

/-- **All solutions**: `z = i ∈ {0, 1, 2}`, `y ≤ ⌊bᵢ / 3⌋` of the parity of `bᵢ = 1025 - 5 i`, and
`x = (bᵢ - 3 y) / 2`, `w = 2 - i`. -/
theorem mem_congFiber_iff_exists {x : Fin 4 → ℕ} :
    x ∈ fiber congMat congRhs ↔ ∃ i ≤ 2, ∃ y ≤ (1025 - 5 * i) / 3,
      y % 2 = (1025 - 5 * i) % 2 ∧ x = ![(1025 - 5 * i - 3 * y) / 2, y, i, 2 - i] := by
  rw [mem_congFiber]
  constructor
  · intro h
    refine ⟨x 2, by omega, x 1, by omega, by omega, funext fun j => ?_⟩
    fin_cases j <;> simp <;> omega
  · rintro ⟨i, hi, y, hy, hp, rfl⟩
    simp
    omega

/-- The leaf `z = i`: free coordinate `y ≤ ⌊bᵢ / 3⌋`, denominator two. -/
def congLeaf (i : ℕ) : AffineBox 4 where
  dim := 1
  width := ![(1025 - 5 * i) / 3 + 1]
  width_pos := by simp
  den := 2
  den_pos := by decide
  offset := ![1025 - 5 * i, 0, 2 * i, 2 * (2 - i)]
  linear := !![-3; 2; 0; 0]

/-- A leaf `z = i` recoded by `y = 2 u + r`, `x = c - 3 u`, `u ≤ n`; integrality is automatic. -/
def recodedLeaf (c r i n : ℕ) : AffineBox 4 where
  dim := 1
  width := ![n + 1]
  width_pos := by simp
  den := 1
  den_pos := by decide
  offset := ![c, r, i, 2 - i]
  linear := !![-3; 2; 0; 0]

/-- The recoded leaves: `r` is the parity of `bᵢ = 1025 - 5 i`, `c = (bᵢ - 3 r) / 2` and
`n = ⌊(⌊bᵢ / 3⌋ - r) / 2⌋`. -/
def recBox : ℕ → Box (Fin 4 → ℕ)
  | 0 => (recodedLeaf 511 1 0 170).toBox
  | 1 => (recodedLeaf 510 0 1 170).toBox
  | _ => (recodedLeaf 506 1 2 168).toBox

/-- The three leaves in the order of the header. -/
def congBoxes : List (Box (Fin 4 → ℕ)) := [0, 1, 2].map fun i => (congLeaf i).toBox

/-- The three recoded leaves. -/
def recodedBoxes : List (Box (Fin 4 → ℕ)) := [0, 1, 2].map recBox

theorem congLeaf_represents (i : ℕ) :
    Box.Represents [(congLeaf i).toBox] {x | x ∈ fiber congMat congRhs ∧ x 2 = i} := by
  refine represents_affine _ _ _ _ (fun x => ![x 1]) (fun y x hy hx => ?_) (fun x hx => ?_)
  · have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    have hy := hy 0
    simp [dotProduct] at h0 h1 h2 h3 hy
    refine ⟨⟨mem_congFiber.2 (by omega), by omega⟩, funext fun j => ?_⟩
    obtain rfl := Subsingleton.elim j 0
    simp; omega
  · have h := mem_congFiber.1 hx.1
    have h2 : x 2 = i := hx.2
    refine ⟨fun j => ?_, fun j => ?_⟩
    · obtain rfl := Subsingleton.elim j 0
      simp; omega
    · fin_cases j <;> simp [dotProduct] <;> omega

theorem recodedLeaf_represents {c r i n : ℕ} (hr : r ≤ 1)
    (hc : 2 * c + 3 * r + 5 * i = 1025) (hn : 6 * n + 3 * r + 5 * i ≤ 1025)
    (hn' : 1025 < 6 * n + 6 + 3 * r + 5 * i) :
    Box.Represents [(recodedLeaf c r i n).toBox] {x | x ∈ fiber congMat congRhs ∧ x 2 = i} := by
  refine represents_affine _ _ _ _ (fun x => ![x 1 / 2]) (fun y x hy hx => ?_) (fun x hx => ?_)
  · have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    have hy := hy 0
    simp [dotProduct] at h0 h1 h2 h3 hy
    refine ⟨⟨mem_congFiber.2 (by omega), by omega⟩, funext fun j => ?_⟩
    obtain rfl := Subsingleton.elim j 0
    simp; omega
  · have h := mem_congFiber.1 hx.1
    have h2 : x 2 = i := hx.2
    refine ⟨fun j => ?_, fun j => ?_⟩
    · obtain rfl := Subsingleton.elim j 0
      simp; omega
    · fin_cases j <;> simp [dotProduct] <;> omega

theorem recBox_represents {i : ℕ} (hi : i ≤ 2) :
    Box.Represents [recBox i] {x | x ∈ fiber congMat congRhs ∧ x 2 = i} := by
  interval_cases i
  exacts [recodedLeaf_represents (by decide) (by decide) (by decide) (by decide),
    recodedLeaf_represents (by decide) (by decide) (by decide) (by decide),
    recodedLeaf_represents (by decide) (by decide) (by decide) (by decide)]

/-- Splitting on `z ∈ {0, 1, 2}` partitions the fiber. -/
theorem represents_split {bs : ℕ → Box (Fin 4 → ℕ)}
    (h : ∀ i ≤ 2, Box.Represents [bs i] {x | x ∈ fiber congMat congRhs ∧ x 2 = i}) :
    Box.Represents ([0, 1, 2].map bs) (fiber congMat congRhs) := by
  have h' := (h 0 (by decide)).append ((h 1 (by decide)).append (h 2 (by decide))
    (Set.disjoint_left.2 fun x h h' => by have := h.2; have := h'.2; omega))
    (Set.disjoint_left.2 fun x h h' => by
      have := h.2
      rcases h' with h' | h' <;> · have := h'.2; omega)
  have hS : fiber congMat congRhs = {x | x ∈ fiber congMat congRhs ∧ x 2 = 0} ∪
      ({x | x ∈ fiber congMat congRhs ∧ x 2 = 1} ∪
        {x | x ∈ fiber congMat congRhs ∧ x 2 = 2}) := by
    refine Set.Subset.antisymm (fun x hx => ?_) ?_
    · have h2 : x 2 = 0 ∨ x 2 = 1 ∨ x 2 = 2 := by have := mem_congFiber.1 hx; omega
      rcases h2 with h2 | h2 | h2
      exacts [Or.inl ⟨hx, h2⟩, Or.inr (Or.inl ⟨hx, h2⟩), Or.inr (Or.inr ⟨hx, h2⟩)]
    · rintro x (h | h | h) <;> exact h.1
  rw [hS]
  exact h'

theorem congBoxes_represents : Box.Represents congBoxes (fiber congMat congRhs) :=
  represents_split fun i _ => congLeaf_represents i

theorem recodedBoxes_represents : Box.Represents recodedBoxes (fiber congMat congRhs) :=
  represents_split fun _ => recBox_represents

/-- Finite enumeration of the three leaves: the last column of the table. -/
theorem congBoxes_validCount : congBoxes.map Box.validCount = [171, 171, 169] := by
  decide +kernel

/-- After recoding every tuple is valid. -/
theorem recodedBoxes_validCount :
    recodedBoxes.map Box.validCount = [171, 171, 169] ∧
      recodedBoxes.map Box.size = [171, 171, 169] := by
  decide +kernel

/-- The query has 511 solutions. -/
theorem ncard_congFiber : (fiber congMat congRhs).ncard = 511 := by
  rw [congBoxes_represents.ncard_eq, congBoxes_validCount]; rfl

/-- Two header bits and nine bits for `y`, without zero padding. -/
theorem wordLen_congBoxes :
    Padding.headerLen congBoxes = 2 ∧ congBoxes.map Padding.boxLen = [9, 9, 9] ∧
      Padding.wordLen congBoxes = 11 := by decide +kernel

/-- Two header bits and eight bits for `u`. -/
theorem wordLen_recodedBoxes :
    Padding.headerLen recodedBoxes = 2 ∧ recodedBoxes.map Padding.boxLen = [8, 8, 8] ∧
      Padding.wordLen recodedBoxes = 10 := by decide +kernel

/-- The word `10 100000001` (`i = 2`, `y = 257`) gives `(122, 257, 2, 0)`; changing the last bit
gives an even `y` and fails; the header `11` selects no leaf. -/
theorem decode_congBoxes :
    Padding.decode congBoxes [true, false, true, false, false, false, false, false, false, false,
        true] = some ![122, 257, 2, 0] ∧
      Padding.decode congBoxes [true, false, true, false, false, false, false, false, false, false,
        false] = none ∧
      ∀ v : List Bool, Padding.decode congBoxes (true :: true :: v) = none := by
  refine ⟨by decide +kernel, by decide +kernel, fun v => ?_⟩
  apply Padding.decode_eq_none_of_header
  rw [wordLen_congBoxes.1]
  simp [congBoxes, Padding.ofBits]

/-- The recoded word `10 10000000` (`u = 128`) gives the same output. -/
theorem decode_recodedBoxes :
    Padding.decode recodedBoxes [true, false, true, false, false, false, false, false, false,
      false] = some ![122, 257, 2, 0] := by decide +kernel

/-- Every solution has exactly one word of eleven bits, and one of ten bits after recoding. -/
theorem existsUnique_congWord {x : Fin 4 → ℕ} (hx : x ∈ fiber congMat congRhs) :
    (∃! u, u.length = 11 ∧ Padding.decode congBoxes u = some x) ∧
      ∃! u, u.length = 10 ∧ Padding.decode recodedBoxes u = some x := by
  have h₁ := Padding.existsUnique_word congBoxes_represents hx
  have h₂ := Padding.existsUnique_word recodedBoxes_represents hx
  rw [wordLen_congBoxes.2.2] at h₁
  rw [wordLen_recodedBoxes.2.2] at h₂
  exact ⟨h₁, h₂⟩

/-- One trial with the basic code succeeds with probability `511 / 2048`, the mean number of trials
is `2048 / 511`, and restarting gives an exactly uniform solution almost surely. -/
theorem congBoxes_sampler (cost : List Bool → ℕ) :
    (Uniform.padTrial congBoxes cost).succProb = 511 / 2048 ∧
      ∫⁻ ω, ((Uniform.padTrial congBoxes cost).trials ω : ℝ≥0∞) ∂fairBits = 2048 / 511 ∧
      UniformOutput fairBits (Uniform.padTrial congBoxes cost).output (fiber congMat congRhs) ∧
      fairBits {ω | (Uniform.padTrial congBoxes cost).output ω = none} = 0 := by
  have hr := congBoxes_represents
  have hne : (fiber congMat congRhs).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [ncard_congFiber]; decide)
  refine ⟨?_, ?_, Uniform.uniformOutput_of_decode hr (Uniform.padTrial_result _ _),
    Uniform.halts_of_decode hr hne (Uniform.padTrial_result _ _)⟩
  · rw [succProb_padTrial hr cost ncard_congFiber wordLen_congBoxes.2.2]; norm_num
  · rw [lintegral_trials_padTrial hr cost ncard_congFiber wordLen_congBoxes.2.2]; norm_num

/-- After recoding the success probability is `511 / 1024`, with the same output law. -/
theorem recodedBoxes_sampler (cost : List Bool → ℕ) :
    (Uniform.padTrial recodedBoxes cost).succProb = 511 / 1024 ∧
      UniformOutput fairBits (Uniform.padTrial recodedBoxes cost).output
        (fiber congMat congRhs) := by
  have hr := recodedBoxes_represents
  refine ⟨?_, Uniform.uniformOutput_of_decode hr (Uniform.padTrial_result _ _)⟩
  rw [succProb_padTrial hr cost ncard_congFiber wordLen_recodedBoxes.2.2]; norm_num

/-- Prefixes of the eight-bit field `u ≤ 168` of the third leaf: `10` leaves `[128, 191]`
unresolved, `100` leaves `[128, 159]` and is accepted, `11` leaves `[192, 255]` and is rejected. -/
theorem recoded_prefix :
    (Prefix.lo ![2] ![6] 0 = 128 ∧ Prefix.hi ![2] ![6] 0 = 191 ∧
      Prefix.step ![![1]] ![168] ![2] ![6] = .more) ∧
    (Prefix.lo ![4] ![5] 0 = 128 ∧ Prefix.hi ![4] ![5] 0 = 159 ∧
      Prefix.step ![![1]] ![168] ![4] ![5] = .accept) ∧
    (Prefix.lo ![3] ![6] 0 = 192 ∧ Prefix.hi ![3] ![6] 0 = 255 ∧
      Prefix.step ![![1]] ![168] ![3] ![6] = .reject) := by decide

end Congruence

/-! ## A three-by-three table -/

section Table

open LinearFiber.Tree LinearFiber.Vertices

/-- The matrix of the `3 × 3` table with row sums `(8, 1, 1)` and column sums `(6, 2, 2)`. -/
abbrev tabFiber : Set (Fin (3 * 3) → ℕ) :=
  fiber (tableMat 3 3) (tableRhs ![8, 1, 1] ![6, 2, 2])

/-- The cells are numbered row by row. -/
theorem mem_tabFiber {x : Fin (3 * 3) → ℕ} :
    x ∈ tabFiber ↔ (x 0 + x 1 + x 2 = 8 ∧ x 3 + x 4 + x 5 = 1 ∧ x 6 + x 7 + x 8 = 1) ∧
      x 0 + x 3 + x 6 = 6 ∧ x 1 + x 4 + x 7 = 2 ∧ x 2 + x 5 + x 8 = 2 := by
  rw [tabFiber, mem_fiber_tableMat]
  simp only [Fin.forall_fin_succ, Fin.sum_univ_three, IsEmpty.forall_iff, and_true]
  exact Iff.rfl

/-- The proposal of the tree formed by the first row and the first column. The free cells
`(1,1), (1,2), (2,1), (2,2)` are bits; the tree cells follow by eliminating leaves. -/
def treeBox : AffineBox (3 * 3) where
  dim := 4
  width := ![2, 2, 2, 2]
  width_pos := by decide
  den := 1
  den_pos := by decide
  offset := ![4, 2, 2, 1, 0, 0, 1, 0, 0]
  linear := !![1, 1, 1, 1; -1, 0, -1, 0; 0, -1, 0, -1; -1, -1, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0;
    0, 0, -1, -1; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The proposal with the upper left two-by-two block free. -/
def blockBox : AffineBox (3 * 3) where
  dim := 4
  width := ![7, 3, 2, 2]
  width_pos := by decide
  den := 1
  den_pos := by decide
  offset := ![0, 0, 8, 0, 0, 1, 6, 2, -7]
  linear := !![1, 0, 0, 0; 0, 1, 0, 0; -1, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, -1, -1;
    -1, 0, -1, 0; 0, -1, 0, -1; 1, 1, 1, 1]

theorem treeBox_represents : Box.Represents [treeBox.toBox] tabFiber := by
  refine represents_affine _ _ _ _ (fun x => ![x 4, x 5, x 7, x 8]) (fun y x hy hx => ?_)
    (fun x hx => ?_)
  · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true] at hx
    simp [dotProduct, Fin.sum_univ_four] at hx
    refine ⟨mem_tabFiber.2 (by omega), funext fun j => ?_⟩
    fin_cases j <;> simp <;> omega
  · have h := mem_tabFiber.1 hx
    refine ⟨fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp <;> omega
    · fin_cases j <;> simp [dotProduct, Fin.sum_univ_four] <;> omega

theorem blockBox_represents : Box.Represents [blockBox.toBox] tabFiber := by
  refine represents_affine _ _ _ _ (fun x => ![x 0, x 1, x 3, x 4]) (fun y x hy hx => ?_)
    (fun x hx => ?_)
  · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true] at hx
    simp [dotProduct, Fin.sum_univ_four] at hx
    refine ⟨mem_tabFiber.2 (by omega), funext fun j => ?_⟩
    fin_cases j <;> simp <;> omega
  · have h := mem_tabFiber.1 hx
    refine ⟨fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp <;> omega
    · fin_cases j <;> simp [dotProduct, Fin.sum_univ_four] <;> omega

/-- The validity test of `treeBox` on the four bits. -/
def treeTest (y : Fin 4 → ℕ) : Bool := treeBox.test y

/-- Both lower row sums are at most one. -/
def lowerRowsOk (y : Fin 4 → ℕ) : Bool := decide (y 0 + y 1 ≤ 1 ∧ y 2 + y 3 ≤ 1)

/-- Finite enumeration of the sixteen patterns: nine are valid, exactly those whose two lower row
sums are at most one. -/
theorem treeBox_enumeration :
    treeBox.toBox.size = 16 ∧ treeBox.toBox.validCount = 9 ∧
      ∀ y ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.range 2),
        treeTest y = lowerRowsOk y := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel

/-- The other choice of free cells has `7 · 3 · 2 · 2 = 84` candidates for the same nine tables. -/
theorem blockBox_enumeration :
    blockBox.toBox.size = 84 ∧ blockBox.toBox.validCount = 9 := by decide +kernel

/-- There are nine tables. -/
theorem ncard_tabFiber : tabFiber.ncard = 9 :=
  (ncard_eq_validCount treeBox_represents).trans treeBox_enumeration.2.1

/-- The nine tables, listed row by row. -/
theorem tabFiber_eq : tabFiber =
    ↑({![4, 2, 2, 1, 0, 0, 1, 0, 0], ![5, 2, 1, 1, 0, 0, 0, 0, 1], ![5, 1, 2, 1, 0, 0, 0, 1, 0],
      ![5, 2, 1, 0, 0, 1, 1, 0, 0], ![6, 2, 0, 0, 0, 1, 0, 0, 1], ![6, 1, 1, 0, 0, 1, 0, 1, 0],
      ![5, 1, 2, 0, 1, 0, 1, 0, 0], ![6, 1, 1, 0, 1, 0, 0, 0, 1],
      ![6, 0, 2, 0, 1, 0, 0, 1, 0]} : Finset (Fin (3 * 3) → ℕ)) := by
  symm
  refine Set.eq_of_subset_of_ncard_le (fun x hx => ?_) ?_ treeBox_represents.finite
  · have h : ∀ x ∈ ({![4, 2, 2, 1, 0, 0, 1, 0, 0], ![5, 2, 1, 1, 0, 0, 0, 0, 1],
        ![5, 1, 2, 1, 0, 0, 0, 1, 0], ![5, 2, 1, 0, 0, 1, 1, 0, 0], ![6, 2, 0, 0, 0, 1, 0, 0, 1],
        ![6, 1, 1, 0, 0, 1, 0, 1, 0], ![5, 1, 2, 0, 1, 0, 1, 0, 0], ![6, 1, 1, 0, 1, 0, 0, 0, 1],
        ![6, 0, 2, 0, 1, 0, 0, 1, 0]} : Finset (Fin (3 * 3) → ℕ)),
        (x 0 + x 1 + x 2 = 8 ∧ x 3 + x 4 + x 5 = 1 ∧ x 6 + x 7 + x 8 = 1) ∧
          x 0 + x 3 + x 6 = 6 ∧ x 1 + x 4 + x 7 = 2 ∧ x 2 + x 5 + x 8 = 2 := by decide +kernel
    exact mem_tabFiber.2 (h x (Finset.mem_coe.1 hx))
  · rw [ncard_tabFiber, Set.ncard_coe_finset]
    decide +kernel

/-- One trial of the tree sampler reads four bits and succeeds with probability exactly `9 / 16`;
restarting is almost surely finite and exactly uniform on the nine tables. -/
theorem treeBox_sampler (cost : List Bool → ℕ) :
    (singleBoxTrial treeBox.toBox cost).succProb = 9 / 16 ∧
      UniformOutput fairBits (singleBoxTrial treeBox.toBox cost).output tabFiber ∧
      fairBits {ω | (singleBoxTrial treeBox.toBox cost).output ω = none} = 0 := by
  have hr := treeBox_represents
  refine ⟨?_, singleBoxTrial_uniform hr cost, singleBoxTrial_halts hr
    (Set.nonempty_of_ncard_ne_zero (by rw [ncard_tabFiber]; decide)) cost⟩
  rw [singleBoxTrial_succProb hr, ncard_tabFiber, wordLen_singleton,
    boxLen_of_size (q := 4) treeBox_enumeration.1, ← ENNReal.inv_pow, ← div_eq_mul_inv]
  norm_num

theorem tab_min (e : Fin (3 * 3)) :
    min ((![8, 1, 1] : Fin 3 → ℕ) (cellRow e)) ((![6, 2, 2] : Fin 3 → ℕ) (cellCol e)) =
      (![6, 2, 2, 1, 1, 1, 1, 1, 1] : Fin (3 * 3) → ℕ) e := by
  revert e
  decide +kernel

/-- The cell maxima of the example. -/
theorem maxCoord_tab (e : Fin (3 * 3)) :
    maxCoord ℚ (tableMat 3 3) (tableRhs ![8, 1, 1] ![6, 2, 2]) e =
      ((![6, 2, 2, 1, 1, 1, 1, 1, 1] : Fin (3 * 3) → ℕ) e : ℚ) := by
  have h := maxCoord_tableMat (a := ![8, 1, 1]) (b := ![6, 2, 2]) (by decide) (cellRow e)
    (cellCol e)
  rw [cell_cellRow_cellCol] at h
  rw [h, ← Nat.cast_min, tab_min]

/-- A five-element set of cells of weight at least twelve contains the first row, so the
complement consists of cells of maximum one. -/
theorem prod_compl_of_weight : ∀ T : Finset (Fin (3 * 3)), T.card = 5 →
    12 ≤ ∑ e ∈ T, (![6, 2, 2, 1, 1, 1, 1, 1, 1] : Fin (3 * 3) → ℕ) e →
    ∏ e ∈ Tᶜ, ((![6, 2, 2, 1, 1, 1, 1, 1, 1] : Fin (3 * 3) → ℕ) e + 1) = 16 := by
  decide +kernel

/-- **Every** maximum-weight spanning tree gives a proposal box with 16 candidates, nine of them
valid, and trial success probability exactly `9 / 16`. -/
theorem maxWeightTree_sampler {T : Finset (Fin (3 * 3))}
    (hT : IsMaxWeightSpanningTree
      (maxCoord ℚ (tableMat 3 3) (tableRhs ![8, 1, 1] ![6, 2, 2])) T) (cost : List Bool → ℕ) :
    ∃ B : Box (Fin (3 * 3) → ℕ), Box.Represents [B] tabFiber ∧ B.dim = 4 ∧ B.size = 16 ∧
      B.validCount = 9 ∧ (singleBoxTrial B cost).succProb = 9 / 16 ∧
      UniformOutput fairBits (singleBoxTrial B cost).output tabFiber ∧
      fairBits {ω | (singleBoxTrial B cost).output ω = none} = 0 := by
  obtain ⟨B, hr, hd, hs, -, -, hu, hh⟩ :=
    tree_sampler (by decide) (by decide) ![8, 1, 1] ![6, 2, 2] (by decide) hT (by decide) cost
  have hw : 12 ≤ ∑ e ∈ T, (![6, 2, 2, 1, 1, 1, 1, 1, 1] : Fin (3 * 3) → ℕ) e := by
    have h := hT.2 _ (isSpanningTree_star (r := 3) (c := 3) (by decide) (by decide))
    simp only [maxCoord_tab] at h
    rw [← Nat.cast_sum, ← Nat.cast_sum, Nat.cast_le] at h
    exact le_trans (by decide) h
  have hsize : B.size = 16 := by
    rw [hs, ← prod_compl_of_weight T (by have := hT.1.card; omega) hw]
    exact Finset.prod_congr rfl fun e _ => by rw [tab_min]
  have hv := (ncard_eq_validCount hr).symm.trans ncard_tabFiber
  refine ⟨B, hr, hd, hsize, hv, ?_, hu, hh⟩
  rw [singleBoxTrial_succProb hr, ncard_tabFiber, wordLen_singleton,
    boxLen_of_size (q := 4) hsize, ← ENNReal.inv_pow, ← div_eq_mul_inv]
  norm_num

end Table

/-! ## Exact counts for the applications -/

section Applications

/-! ### Histograms with three prescribed moments on `{0, 1, 2, 3, 4}` -/

/-- The moment matrix with rows `1, i, i²`. -/
def momentMat : Matrix (Fin 3) (Fin 5) ℤ :=
  !![1, 1, 1, 1, 1; 0, 1, 2, 3, 4; 0, 1, 4, 9, 16]

theorem mem_momentFiber {N S T : ℤ} {x : Fin 5 → ℕ} :
    x ∈ fiber momentMat ![N, S, T] ↔ (x 0 + x 1 + x 2 + x 3 + x 4 : ℤ) = N ∧
      (x 1 + 2 * x 2 + 3 * x 3 + 4 * x 4 : ℤ) = S ∧
      (x 1 + 4 * x 2 + 9 * x 3 + 16 * x 4 : ℤ) = T := by
  rw [mem_fiber, funext_iff]
  simp [Fin.forall_fin_succ, momentMat, mulVec, dotProduct, Fin.sum_univ_five]

/-- The proposal with free entries `x₁ < w₁`, `x₃ < w₃` and denominator eight. -/
def momentBox (N S T : ℤ) (w₁ w₃ : ℕ) (h : ∀ j, 0 < ![w₁, w₃] j) : AffineBox 5 where
  dim := 2
  width := ![w₁, w₃]
  width_pos := h
  den := 8
  den_pos := by decide
  offset := ![8 * N - 6 * S + T, 0, 8 * S - 2 * T, 0, T - 2 * S]
  linear := !![-3, 1; 8, 0; -6, -6; 0, 8; 1, -3]

theorem momentBox_represents {N S T : ℤ} {w₁ w₃ : ℕ} (h : ∀ j, 0 < ![w₁, w₃] j)
    (hw : ∀ x ∈ fiber momentMat ![N, S, T], x 1 < w₁ ∧ x 3 < w₃) :
    Box.Represents [(momentBox N S T w₁ w₃ h).toBox] (fiber momentMat ![N, S, T]) := by
  refine represents_affine _ _ _ _ (fun x => ![x 1, x 3]) (fun y x hy hx => ?_) (fun x hx => ?_)
  · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true] at hx
    simp [dotProduct, Fin.sum_univ_two] at hx
    refine ⟨mem_momentFiber.2 (by omega), funext fun j => ?_⟩
    fin_cases j <;> simp <;> omega
  · have h := mem_momentFiber.1 hx
    refine ⟨fun j => ?_, fun j => ?_⟩
    · fin_cases j
      exacts [(hw x hx).1, (hw x hx).2]
    · fin_cases j <;> simp [dotProduct, Fin.sum_univ_two] <;> omega

/-- The rows of the table of moments that are exact counts: points of the fiber and candidates. -/
theorem moment_counts :
    ((fiber momentMat ![10, 20, 60]).ncard = 3 ∧
      (momentBox 10 20 60 7 7 (by decide)).toBox.size = 49) ∧
    ((fiber momentMat ![20, 40, 120]).ncard = 14 ∧
      (momentBox 20 40 120 14 14 (by decide)).toBox.size = 196) ∧
    ((fiber momentMat ![10, 0, 0]).ncard = 1 ∧
      (momentBox 10 0 0 1 1 (by decide)).toBox.size = 1) ∧
    ((fiber momentMat ![10, 1, 1]).ncard = 1 ∧
      (momentBox 10 1 1 2 1 (by decide)).toBox.size = 2) ∧
    (fiber momentMat ![10, 20, 61]).ncard = 0 ∧ (fiber momentMat ![10, 20, 41]).ncard = 0 := by
  have key : ∀ {N S T : ℤ} {w₁ w₃ : ℕ} (h : ∀ j, 0 < ![w₁, w₃] j),
      (∀ x ∈ fiber momentMat ![N, S, T], x 1 < w₁ ∧ x 3 < w₃) →
      (fiber momentMat ![N, S, T]).ncard = (momentBox N S T w₁ w₃ h).toBox.validCount :=
    fun h hw => ncard_eq_validCount (momentBox_represents h hw)
  refine ⟨⟨(key (w₁ := 7) (w₃ := 7) (by decide) ?_).trans (by decide +kernel), by decide +kernel⟩,
    ⟨(key (w₁ := 14) (w₃ := 14) (by decide) ?_).trans (by decide +kernel), by decide +kernel⟩,
    ⟨(key (w₁ := 1) (w₃ := 1) (by decide) ?_).trans (by decide +kernel), by decide +kernel⟩,
    ⟨(key (w₁ := 2) (w₃ := 1) (by decide) ?_).trans (by decide +kernel), by decide +kernel⟩,
    (key (w₁ := 7) (w₃ := 7) (by decide) ?_).trans (by decide +kernel),
    (key (w₁ := 1) (w₃ := 1) (by decide) ?_).trans (by decide +kernel)⟩ <;>
  · intro x hx
    have := mem_momentFiber.1 hx
    omega

/-- `(N, S, T) = (10, 1, 3)`: the real relaxation contains `(29/3, 0, 0, 1/3, 0)` and the signed
equations have the integral solution `(10, -1, 1, 0, 0)`, but the integer fiber is empty. -/
theorem moment_thin :
    (relax momentMat ![10, 1, 3]).Nonempty ∧
      momentMat *ᵥ ![10, -1, 1, 0, 0] = ![10, 1, 3] ∧ fiber momentMat ![10, 1, 3] = ∅ := by
  refine ⟨⟨![29 / 3, 0, 0, 1 / 3, 0], ?_, ?_⟩, by decide, ?_⟩
  · funext i
    fin_cases i <;> norm_num [momentMat, mulVec, dotProduct, Fin.sum_univ_five]
  · intro j; fin_cases j <;> norm_num
  · refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have := mem_momentFiber.1 hx
    omega

/-- `(N, S, T) = (10, 20, 41)`: the relaxation is nonempty, but parity excludes even signed integer
solutions. -/
theorem moment_parity :
    (relax momentMat ![10, 20, 41]).Nonempty ∧
      ∀ x : Fin 5 → ℤ, momentMat *ᵥ x ≠ ![10, 20, 41] := by
  refine ⟨⟨![0, 1 / 2, 9, 1 / 2, 0], ?_, ?_⟩, fun x hx => ?_⟩
  · funext i
    fin_cases i <;> norm_num [momentMat, mulVec, dotProduct, Fin.sum_univ_five]
  · intro j; fin_cases j <;> norm_num
  · have h1 := congrFun hx 1
    have h2 := congrFun hx 2
    simp [momentMat, mulVec, dotProduct, Fin.sum_univ_five] at h1 h2
    omega

/-! ### Replicated designs with three two-level factors -/

/-- The twelve pairs of cells of `{0, 1}³` differing in one coordinate; cell `v` has the binary
digits of `v` as levels. -/
def designMat : Matrix (Fin 12) (Fin 8) ℤ := Matrix.of fun e v =>
  if v = (![0, 2, 4, 6, 0, 1, 4, 5, 0, 1, 2, 3] : Fin 12 → Fin 8) e ∨
    v = (![1, 3, 5, 7, 2, 3, 6, 7, 4, 5, 6, 7] : Fin 12 → Fin 8) e then 1 else 0

theorem mem_designFiber {q : ℕ} {x : Fin 8 → ℕ} :
    x ∈ fiber designMat (fun _ => (q : ℤ)) ↔
      ∃ k ≤ q, x = ![k, q - k, q - k, k, q - k, k, k, q - k] := by
  rw [mem_fiber, funext_iff]
  simp only [Fin.forall_fin_succ, designMat, mulVec, dotProduct, Fin.sum_univ_eight]
  simp
  constructor
  · intro h
    refine ⟨x 0, by omega, funext fun j => ?_⟩
    fin_cases j <;> simp <;> omega
  · rintro ⟨k, hk, rfl⟩
    simp
    omega

/-- One interval draw `k < q + 1`. -/
def designBox (q : ℕ) : AffineBox 8 where
  dim := 1
  width := ![q + 1]
  width_pos := by simp
  den := 1
  den_pos := by decide
  offset := ![0, q, q, 0, q, 0, 0, q]
  linear := !![1; -1; -1; 1; -1; 1; 1; -1]

theorem designBox_represents (q : ℕ) :
    Box.Represents [(designBox q).toBox] (fiber designMat fun _ => (q : ℤ)) := by
  refine represents_affine _ _ _ _ (fun x => ![x 0]) (fun y x hy hx => ?_) (fun x hx => ?_)
  · have hy := hy 0
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true] at hx
    simp [dotProduct] at hx hy
    refine ⟨mem_designFiber.2 ⟨y 0, by omega, funext fun j => ?_⟩, funext fun j => ?_⟩
    · fin_cases j <;> simp <;> omega
    · obtain rfl := Subsingleton.elim j 0
      simp; omega
  · obtain ⟨k, hk, rfl⟩ := mem_designFiber.1 hx
    refine ⟨fun j => ?_, fun j => ?_⟩
    · obtain rfl := Subsingleton.elim j 0
      simp; omega
    · fin_cases j <;> simp [dotProduct] <;> omega

/-- There are `q + 1` count vectors, for every `q`. -/
theorem ncard_designFiber (q : ℕ) : (fiber designMat fun _ => (q : ℤ)).ncard = q + 1 := by
  have h : fiber designMat (fun _ => (q : ℤ)) =
      (fun k => ![k, q - k, q - k, k, q - k, k, k, q - k]) '' ↑(Finset.range (q + 1)) := by
    ext x
    simp [mem_designFiber, eq_comm]
  rw [h, Set.ncard_image_of_injective, Set.ncard_coe_finset, Finset.card_range]
  exact fun k k' h => congrFun h 0

/-- At `q = 4` a three-bit field gives acceptance `5 / 8`. -/
theorem design_acceptance (cost : List Bool → ℕ) :
    (Uniform.padTrial [(designBox 4).toBox] cost).succProb = 5 / 8 := by
  rw [succProb_padTrial (designBox_represents 4) cost (ncard_designFiber 4)
    (show Padding.wordLen _ = 3 by decide +kernel)]
  norm_num

/-! ### Restricted partitions with parts `2, 3, 5` -/

/-- The equation `2 x₁ + 3 x₂ + 5 x₃ = b`. -/
def partMat : Matrix (Fin 1) (Fin 3) ℤ := !![2, 3, 5]

theorem mem_partFiber {b : ℕ} {x : Fin 3 → ℕ} :
    x ∈ fiber partMat ![(b : ℤ)] ↔ 2 * x 0 + 3 * x 1 + 5 * x 2 = b := by
  rw [mem_fiber, funext_iff]
  simp [partMat, dotProduct, Fin.sum_univ_three]
  omega

/-- The elementary proposal: `x₁ ≤ b / 2`, `x₂ ≤ b / 3`, denominator five. -/
def partBox (b : ℕ) : AffineBox 3 where
  dim := 2
  width := ![b / 2 + 1, b / 3 + 1]
  width_pos := by simp [Fin.forall_fin_two]
  den := 5
  den_pos := by decide
  offset := ![0, 0, b]
  linear := !![5, 0; 0, 5; -2, -3]

theorem partBox_represents (b : ℕ) :
    Box.Represents [(partBox b).toBox] (fiber partMat ![(b : ℤ)]) := by
  refine represents_affine _ _ _ _ (fun x => ![x 0, x 1]) (fun y x hy hx => ?_) (fun x hx => ?_)
  · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true] at hx
    simp [dotProduct, Fin.sum_univ_two] at hx
    refine ⟨mem_partFiber.2 (by omega), funext fun j => ?_⟩
    fin_cases j <;> simp <;> omega
  · have h := mem_partFiber.1 hx
    refine ⟨fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp <;> omega
    · fin_cases j <;> simp [dotProduct, Fin.sum_univ_two]
      omega

/-- At `b = 100` the acceptance is `184 / 1734 = 0.106113…`. -/
theorem part_counts :
    (fiber partMat ![((100 : ℕ) : ℤ)]).ncard = 184 ∧ (partBox 100).toBox.size = 1734 :=
  ⟨(ncard_eq_validCount (partBox_represents 100)).trans (by decide +kernel), by decide +kernel⟩

/-! ### The prefix test on `u + v ≤ 7` with two three-bit fields -/

/-- Of the 64 words 36 pass. The first round decides 32 words (16 pass), the second 16 (8 pass)
and the third the remaining 16 (12 pass). Charging six bits to a success and the inspected bits to
a failure gives 304 bits in total, against 384 without the test. -/
theorem prefix_square :
    let W := Boundary.words ![3, 3]
    let R := fun w => Prefix.refine ![![1, 1]] ![7] ![3, 3] w 0 3
    W.card = 64 ∧ (W.filter fun w => (R w).1 = .accept).card = 36 ∧
      (W.filter fun w => (R w).2 = 1).card = 32 ∧ (W.filter fun w => R w = (.accept, 1)).card = 16 ∧
      (W.filter fun w => (R w).2 = 2).card = 16 ∧ (W.filter fun w => R w = (.accept, 2)).card = 8 ∧
      (W.filter fun w => (R w).2 = 3).card = 16 ∧ (W.filter fun w => R w = (.accept, 3)).card = 12 ∧
      ∑ w ∈ W, (if (R w).1 = .accept then 6 else 2 * (R w).2) = 304 := by
  decide +kernel

end Applications

/-! ## The theorem on a fixed matrix at the examples -/

section MainTheorem

/-- The answer of the fixed-matrix algorithm is the correct class. Stated for a general matrix so
that the algorithm is never unfolded on a concrete one. -/
theorem mainExec_decision_eq {k m : ℕ} {A : Matrix (Fin k) (Fin m) ℤ} {b : Fin k → ℤ}
    {c : FiberClass} (h : ClassifiesAs (fiber A b) c) : (Main.mainExec A b).decision = c :=
  ClassifiesAs.unique (S := fiber A b) (c := (Main.mainExec A b).decision) (c' := c)
    (Main.mainExec_classify b) h

/-- On an empty fiber the algorithm reads no random bits. -/
theorem mainExec_bitsRead_of_empty {k m : ℕ} {A : Matrix (Fin k) (Fin m) ℤ} {b : Fin k → ℤ}
    (h : fiber A b = ∅) (ω : ℕ → Bool) : (Main.mainExec A b).bitsRead ω = 0 :=
  (Main.mainExec_random_of_ne_finite (by rw [mainExec_decision_eq (c := .empty) h]; decide) ω).2.2

/-- The query with a congruence: the answer is `finite`, and the full statement holds for every
right-hand side of the same matrix. -/
theorem main_cong :
    (Main.mainExec congMat congRhs).decision = .finite ∧
      FiberStatement congMat (Main.mainExec congMat) :=
  ⟨mainExec_decision_eq (c := .finite) ⟨congBoxes_represents.finite,
      Set.nonempty_of_ncard_ne_zero (by rw [ncard_congFiber]; decide)⟩,
    Main.fiberStatement_mainExec congMat⟩

/-- `(N, S, T) = (10, 1, 3)`: the answer is `empty` without random bits, although the relaxation
and the signed equations are feasible; `(10, 20, 60)` gives `finite`. -/
theorem main_moment :
    ((Main.mainExec momentMat ![10, 1, 3]).decision = .empty ∧
      ∀ ω, (Main.mainExec momentMat ![10, 1, 3]).bitsRead ω = 0) ∧
    (Main.mainExec momentMat ![10, 20, 60]).decision = .finite := by
  have h : (fiber momentMat ![10, 20, 60]).ncard = 3 := moment_counts.1.1
  exact ⟨⟨mainExec_decision_eq (c := .empty) moment_thin.2.2,
      mainExec_bitsRead_of_empty moment_thin.2.2⟩,
    mainExec_decision_eq (c := .finite) ⟨Set.finite_of_ncard_ne_zero (by rw [h]; decide),
      Set.nonempty_of_ncard_ne_zero (by rw [h]; decide)⟩⟩

/-- The three-by-three table: the answer is `finite`. -/
theorem main_table :
    (Main.mainExec (Tree.tableMat 3 3) (Tree.tableRhs ![8, 1, 1] ![6, 2, 2])).decision =
      .finite :=
  mainExec_decision_eq (c := .finite) ⟨treeBox_represents.finite,
    Set.nonempty_of_ncard_ne_zero (by rw [ncard_tabFiber]; decide)⟩

/-- Restricted partitions with parts `2, 3, 5`: the total `1` is unattainable and the answer is
`empty`; `b = 100` gives `finite`. -/
theorem main_partition :
    (Main.mainExec partMat ![((1 : ℕ) : ℤ)]).decision = .empty ∧
      (Main.mainExec partMat ![((100 : ℕ) : ℤ)]).decision = .finite := by
  refine ⟨mainExec_decision_eq (c := .empty)
    (Set.eq_empty_of_forall_notMem fun x hx => ?_),
    mainExec_decision_eq (c := .finite) ⟨(partBox_represents 100).finite,
      Set.nonempty_of_ncard_ne_zero (by rw [part_counts.1]; decide)⟩⟩
  have := mem_partFiber.1 hx
  omega

/-- The replicated design: the answer is `finite` for every `q`. -/
theorem main_design (q : ℕ) :
    (Main.mainExec designMat fun _ => (q : ℤ)).decision = .finite :=
  mainExec_decision_eq (c := .finite) ⟨(designBox_represents q).finite,
    Set.nonempty_of_ncard_ne_zero (by rw [ncard_designFiber]; omega)⟩

end MainTheorem

end LinearFiber.Examples
