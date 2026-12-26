module

public import LinearFiber.Prefix
public import LinearFiber.Bits
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Probability that a row is still unresolved

A full word consists of `d` independent uniform binary fields, field `j` holding `W j < 2 ^ k j`
(`words k`). After round `r` of the refinement a row `a` with threshold `b` is unresolved,
`U_a(r)`, when `m_a ≤ b < M_a` (`Unresolved`).

* The width `M_a - m_a` does not depend on the bits read (`width`), and `2^r (M_a - m_a) ≤
  ∑ |a_j| 2^{k_j}` (`width_mul_le`). An unresolved row lies in the two-sided slab
  `|a · W - b| ≤ M_a - m_a` on the full word, whether or not the word passes
  (`abs_dot_sub_le_width`). A row whose nonzero coefficients sit on fields already read, for
  example the zero row, is never unresolved (`not_unresolved_of_read`, `not_unresolved_zero`).
* Lemma (Unresolved row): fixing all fields but one maximizing `|a_j| 2^{k_j}` and counting the
  slab on that line gives `Pr(U_a(r)) ≤ (2d + R) 2^{-r}`, `R` the ratio of the largest to the
  smallest nonzero absolute coefficient, uniformly in `k` and `b` (`card_unresolved_le`,
  `prob_unresolved_le`, `prob_unresolved_le_ratio`).
* Corollary (rounds): a further round needs an unresolved row, so
  `Pr(decisionRound > r) ≤ C₂ 2^{-r}` with `C₂ = n (2d + R)` for `n` rows (`roundConst`,
  `prob_lt_decisionRound_le`); the tail sum gives `E[decisionRound] ≤ 2 C₂`, a constant of the
  fixed rows (`sum_decisionRound_eq`, `expected_decisionRound_le`).
* The same statements under `fairBits`, the full word being the first `∑ k_j` bits of the stream
  cut into fields (`fieldsOfBits`). Its fields are uniform on the box (`fairBits_fields`,
  `lintegral_fields`), whence `fairBits_unresolved_le`, `fairBits_lt_decisionRound_le` and
  `lintegral_decisionRound_le`.

The probabilities concern the imagined full word with its original product law; nothing is
conditioned on earlier rounds being unresolved. The cost of a round is treated elsewhere.
-/

@[expose] public section

namespace LinearFiber.Boundary

open Prefix Finset

variable {d n : ℕ}

/-! ### The box of full words -/

/-- All full words: field `j` holds a number `W j < 2 ^ k j`. -/
def words (k : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun j => Finset.range (2 ^ k j)

theorem mem_words {k W : Fin d → ℕ} : W ∈ words k ↔ InRange k W := by
  simp [words, InRange]

theorem card_words (k : Fin d → ℕ) : (words k).card = 2 ^ ∑ j, k j := by
  simp [words, Finset.prod_pow_eq_pow_sum]

/-! ### Unresolved rows and their width -/

/-- `U_a(r)`: after round `r` of the full word `W` the row `a` is unresolved, `m_a ≤ b < M_a`. -/
def Unresolved (a : Fin d → ℤ) (b : ℤ) (k : Fin d → ℕ) (r : ℕ) (W : Fin d → ℕ) : Prop :=
  rowMin a (pre k W r) (rest k r) ≤ b ∧ b < rowMax a (pre k W r) (rest k r)

instance (a : Fin d → ℤ) (b : ℤ) (k : Fin d → ℕ) (r : ℕ) (W : Fin d → ℕ) :
    Decidable (Unresolved a b k r W) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `M_a - m_a` after round `r`; it does not depend on the bits read. -/
def width (a : Fin d → ℤ) (k : Fin d → ℕ) (r : ℕ) : ℤ := ∑ j, |a j| * ((2 : ℤ) ^ rest k r j - 1)

theorem rowMax_sub_rowMin_pre (a : Fin d → ℤ) (k W : Fin d → ℕ) (r : ℕ) :
    rowMax a (pre k W r) (rest k r) - rowMin a (pre k W r) (rest k r) = width a k r :=
  rowMax_sub_rowMin a _ _

theorem width_nonneg (a : Fin d → ℤ) (k : Fin d → ℕ) (r : ℕ) : 0 ≤ width a k r :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))

/-- The two-sided slab: an unresolved row is within the width of its threshold on the full word,
whether or not the word passes. -/
theorem abs_dot_sub_le_width {a : Fin d → ℤ} {b : ℤ} {k W : Fin d → ℕ} {r : ℕ}
    (h : Unresolved a b k r W) : |dot a W - b| ≤ width a k r := by
  rw [← rowMax_sub_rowMin_pre a k W]
  exact abs_dot_sub_le (completes_pre k W r) h.1 h.2.le

/-- `2^r (M_a - m_a) ≤ ∑ |a_j| 2^{k_j}`. -/
theorem width_mul_le (a : Fin d → ℤ) (k : Fin d → ℕ) (r : ℕ) :
    width a k r * 2 ^ r ≤ ∑ j, |a j| * 2 ^ k j := by
  rw [width, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simp only [rest]
  rcases le_or_gt (k j) r with h | h
  · rw [Nat.sub_eq_zero_of_le h]; simp
  · have : (2 : ℤ) ^ (k j - r) * 2 ^ r = 2 ^ k j := by
      rw [← pow_add, Nat.sub_add_cancel h.le]
    nlinarith [pow_pos (two_pos : (0 : ℤ) < 2) r]

/-- If every field with a nonzero coefficient is read, the row has width zero. This covers the
zero row. -/
theorem width_eq_zero {a : Fin d → ℤ} {k : Fin d → ℕ} {r : ℕ}
    (h : ∀ j, a j ≠ 0 → k j ≤ r) : width a k r = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases ha : a j = 0
  · simp [ha]
  · simp [rest, Nat.sub_eq_zero_of_le (h j ha)]

/-- A row whose nonzero coefficients sit on read fields is never unresolved; in particular a
zero row is never unresolved. -/
theorem not_unresolved_of_read {a : Fin d → ℤ} {b : ℤ} {k W : Fin d → ℕ} {r : ℕ}
    (h : ∀ j, a j ≠ 0 → k j ≤ r) : ¬ Unresolved a b k r W := by
  intro hu
  have := rowMax_sub_rowMin_pre a k W r
  rw [width_eq_zero h] at this
  have := hu.1; have := hu.2
  omega

theorem not_unresolved_zero (b : ℤ) (k W : Fin d → ℕ) (r : ℕ) :
    ¬ Unresolved (0 : Fin d → ℤ) b k r W :=
  not_unresolved_of_read fun _ h => absurd rfl h

/-! ### Counting a slab along one coordinate -/

/-- A finite set of naturals with `α (x - y) ≤ D` for all members has at most `D / α + 1`
elements. -/
theorem mul_card_le_of_diam (X : Finset ℕ) {α D : ℤ} (hα : 0 < α) (hD : 0 ≤ D)
    (h : ∀ x ∈ X, ∀ y ∈ X, α * ((x : ℤ) - y) ≤ D) : α * X.card ≤ D + α := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  set x₀ := X.min' hne
  set x₁ := X.max' hne
  have hsub : X ⊆ Finset.Icc x₀ x₁ := fun x hx =>
    Finset.mem_Icc.mpr ⟨X.min'_le x hx, X.le_max' x hx⟩
  have hcard : X.card ≤ x₁ + 1 - x₀ := (Finset.card_le_card hsub).trans (by simp)
  have hle : x₀ ≤ x₁ := X.min'_le _ (X.max'_mem hne)
  have h01 := h x₁ (X.max'_mem hne) x₀ (X.min'_mem hne)
  have hcard' : (X.card : ℤ) ≤ x₁ - x₀ + 1 := by
    have : (X.card : ℤ) ≤ ((x₁ + 1 - x₀ : ℕ) : ℤ) := by exact_mod_cast hcard
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this; linarith
  nlinarith

theorem dot_sub_dot_of_eq_off {a : Fin d → ℤ} {W W' : Fin d → ℕ} {j₀ : Fin d}
    (h : ∀ j, j ≠ j₀ → W j = W' j) :
    dot a W - dot a W' = a j₀ * ((W j₀ : ℤ) - W' j₀) := by
  rw [dot, dot, ← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
  · ring
  · intro j _ hj; rw [h j hj]; ring
  · simp

/-- The slab `|a · W - b| ≤ Δ` along a coordinate `j₀` with `a j₀ ≠ 0`: in each line it has at
most `2Δ / |a j₀| + 1` points, so `|a j₀| 2^{k j₀} #slab ≤ (2Δ + |a j₀|) #words`. -/
theorem card_slab_le (a : Fin d → ℤ) (b Δ : ℤ) (hΔ : 0 ≤ Δ) (k : Fin d → ℕ) {j₀ : Fin d}
    (hj₀ : a j₀ ≠ 0) :
    |a j₀| * 2 ^ k j₀ * ((words k).filter fun W => |dot a W - b| ≤ Δ).card ≤
      (2 * Δ + |a j₀|) * (words k).card := by
  set S := (words k).filter fun W => |dot a W - b| ≤ Δ
  set α := |a j₀|
  have hα : 0 < α := abs_pos.mpr hj₀
  set k' := Function.update k j₀ 0
  set f : (Fin d → ℕ) → (Fin d → ℕ) := fun W => Function.update W j₀ 0
  set m : ℕ := ((2 * Δ + α) / α).toNat
  have h0 : 0 ≤ (2 * Δ + α) / α := Int.ediv_nonneg (by linarith) hα.le
  have hm' : (m : ℤ) = (2 * Δ + α) / α := Int.toNat_of_nonneg h0
  have hm : α * m ≤ 2 * Δ + α := by
    rw [hm']
    exact Int.mul_ediv_self_le hα.ne'
  have hmaps : ∀ W ∈ S, f W ∈ words k' := by
    intro W hW
    have hW := mem_words.mp (Finset.mem_filter.mp hW).1
    refine mem_words.mpr fun j => ?_
    by_cases hj : j = j₀
    · subst hj; simp [f, k']
    · simp [f, k', Function.update_of_ne hj, hW j]
  have hfib : ∀ W' ∈ words k', (S.filter fun W => f W = W').card ≤ m := by
    intro W' _
    set T := S.filter fun W => f W = W'
    have hinj : Set.InjOn (fun W : Fin d → ℕ => W j₀) T := by
      intro W hW V hV hWV
      simp only [T, Finset.coe_filter, Set.mem_ofPred_eq] at hW hV
      funext j
      by_cases hj : j = j₀
      · subst hj; exact hWV
      · have h1 := congrFun hW.2 j; have h2 := congrFun hV.2 j
        simp only [f, Function.update_of_ne hj] at h1 h2
        rw [h1, h2]
    have hX : α * (T.image fun W => W j₀).card ≤ 2 * Δ + α := by
      refine mul_card_le_of_diam _ hα (by linarith) ?_
      simp only [Finset.mem_image]
      rintro _ ⟨W, hW, rfl⟩ _ ⟨V, hV, rfl⟩
      simp only [T, S, Finset.mem_filter] at hW hV
      have hoff : ∀ j, j ≠ j₀ → W j = V j := by
        intro j hj
        have h1 := congrFun hW.2 j; have h2 := congrFun hV.2 j
        simp only [f, Function.update_of_ne hj] at h1 h2
        rw [h1, h2]
      have hd := dot_sub_dot_of_eq_off (a := a) hoff
      have h1 := hW.1.2; have h2 := hV.1.2
      have hab : |a j₀ * ((W j₀ : ℤ) - V j₀)| ≤ 2 * Δ := by
        rw [← hd]
        calc |dot a W - dot a V| = |(dot a W - b) - (dot a V - b)| := by ring_nf
          _ ≤ |dot a W - b| + |dot a V - b| := abs_sub _ _
          _ ≤ 2 * Δ := by linarith
      rw [abs_mul] at hab
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hα.le).trans hab
    rw [Finset.card_image_of_injOn hinj] at hX
    have : (T.card : ℤ) ≤ m := by
      rw [hm']; exact (Int.le_ediv_iff_mul_le hα).mpr (by linarith)
    exact_mod_cast this
  have hS := Finset.card_le_mul_card_image_of_maps_to hmaps m hfib
  have hk : ∑ j, k j = k j₀ + ∑ j, k' j := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ _), ← Finset.add_sum_erase _ _
      (Finset.mem_univ j₀)]
    simp [Finset.sdiff_singleton_eq_erase]
  rw [card_words] at hS ⊢
  push_cast
  rw [hk, pow_add]
  have hS' : (S.card : ℤ) ≤ m * 2 ^ ∑ j, k' j := by exact_mod_cast hS
  calc α * 2 ^ k j₀ * S.card ≤ α * 2 ^ k j₀ * (m * 2 ^ ∑ j, k' j) :=
        mul_le_mul_of_nonneg_left hS' (by positivity)
    _ = (α * m) * (2 ^ k j₀ * 2 ^ ∑ j, k' j) := by ring
    _ ≤ (2 * Δ + α) * (2 ^ k j₀ * 2 ^ ∑ j, k' j) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring

/-! ### The unresolved-row lemma -/

/-- Lemma (Unresolved row), counting form. If every nonzero coefficient has absolute value at
least `c` and every coefficient at most `C`, then `#U_a(r) · 2^r · c ≤ (2dc + C) · #words`,
uniformly in the field lengths `k` and the threshold `b`. The proof conditions on all fields but
one maximizing `|a_j| 2^{k_j}` and counts the two-sided slab there. -/
theorem card_unresolved_le (a : Fin d → ℤ) (b : ℤ) (k : Fin d → ℕ) (r : ℕ) {c C : ℕ}
    (hc : ∀ j, a j ≠ 0 → (c : ℤ) ≤ |a j|) (hC : ∀ j, |a j| ≤ C) :
    ((words k).filter (Unresolved a b k r)).card * 2 ^ r * c ≤
      (2 * d * c + C) * (words k).card := by
  by_cases hread : ∀ j, a j ≠ 0 → k j ≤ r
  · rw [Finset.filter_false_of_mem fun W _ => not_unresolved_of_read hread]; simp
  push Not at hread
  obtain ⟨j₁, ha₁, hr₁⟩ := hread
  have : Nonempty (Fin d) := ⟨j₁⟩
  obtain ⟨j₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j => |a j| * (2 : ℤ) ^ k j) Finset.univ_nonempty
  set B := |a j₀| * (2 : ℤ) ^ k j₀
  have hB1 : |a j₁| * 2 ^ k j₁ ≤ B := hmax j₁ (Finset.mem_univ _)
  have hB0 : 0 < B := lt_of_lt_of_le (by have := abs_pos.mpr ha₁; positivity) hB1
  have ha₀ : a j₀ ≠ 0 := by intro h; simp [B, h] at hB0
  set Δ := width a k r
  set U := (words k).filter (Unresolved a b k r)
  set S := (words k).filter fun W => |dot a W - b| ≤ Δ
  have hsub : U ⊆ S := by
    intro W hW
    simp only [U, S, Finset.mem_filter] at hW ⊢
    exact ⟨hW.1, abs_dot_sub_le_width hW.2⟩
  have hUS : (U.card : ℤ) ≤ S.card := by exact_mod_cast Finset.card_le_card hsub
  have hslab := card_slab_le a b Δ (width_nonneg a k r) k ha₀
  have hΔ : Δ * 2 ^ r ≤ d * B := by
    refine (width_mul_le a k r).trans ?_
    have := Finset.sum_le_card_nsmul Finset.univ (fun j => |a j| * (2 : ℤ) ^ k j) B
      fun j _ => hmax j (Finset.mem_univ _)
    simpa using this
  have hα : |a j₀| ≤ C := hC j₀
  have hcB : (c : ℤ) * 2 ^ r ≤ B := by
    have h2 : (2 : ℤ) ^ r ≤ 2 ^ k j₁ := pow_le_pow_right₀ (by norm_num) hr₁.le
    calc (c : ℤ) * 2 ^ r ≤ |a j₁| * 2 ^ k j₁ :=
          mul_le_mul (hc j₁ ha₁) h2 (by positivity) (abs_nonneg _)
      _ ≤ B := hB1
  have hΔ0 := width_nonneg a k r
  zify
  set P : ℤ := ((words k).card : ℤ)
  have hP : 0 ≤ P := by positivity
  refine le_of_mul_le_mul_left ?_ hB0
  calc B * (U.card * 2 ^ r * c) = (B * U.card) * 2 ^ r * c := by ring
    _ ≤ (B * S.card) * 2 ^ r * c := by gcongr
    _ = (|a j₀| * 2 ^ k j₀ * S.card) * 2 ^ r * c := by ring
    _ ≤ ((2 * Δ + |a j₀|) * P) * 2 ^ r * c := by
        gcongr
    _ = 2 * (Δ * 2 ^ r) * c * P + |a j₀| * (c * 2 ^ r) * P := by ring
    _ ≤ 2 * (d * B) * c * P + C * B * P := by
        gcongr
    _ = B * ((2 * d * c + C) * P) := by ring

/-- Lemma (Unresolved row) as a probability under the uniform law of the full word:
`Pr(U_a(r)) ≤ (2d + C/c) 2^{-r}`. -/
theorem prob_unresolved_le (a : Fin d → ℤ) (b : ℤ) (k : Fin d → ℕ) (r : ℕ) {c C : ℕ}
    (hc0 : 0 < c) (hc : ∀ j, a j ≠ 0 → (c : ℤ) ≤ |a j|) (hC : ∀ j, |a j| ≤ C) :
    (((words k).filter (Unresolved a b k r)).card : ℝ) / (words k).card ≤
      (2 * d + C / c) * (1 / 2) ^ r := by
  have h := card_unresolved_le a b k r hc hC
  have hP : (0 : ℝ) < (words k).card := by rw [card_words]; positivity
  have h' : (((words k).filter (Unresolved a b k r)).card : ℝ) * 2 ^ r * c ≤
      (2 * d * c + C) * (words k).card := by exact_mod_cast h
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc0
  rw [div_le_iff₀ hP]
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  calc (((words k).filter (Unresolved a b k r)).card : ℝ)
      = (((words k).filter (Unresolved a b k r)).card * 2 ^ r * c) / (c * 2 ^ r) := by
        field_simp
    _ ≤ ((2 * d * c + C) * (words k).card) / (c * 2 ^ r) := by gcongr
    _ = (2 * d + C / c) * (1 / 2) ^ r * (words k).card := by
        rw [one_div, inv_pow]
        field_simp

/-! ### Constants of the fixed rows -/

/-- The largest absolute value of a coefficient. -/
def maxAbs {ι : Type*} [Fintype ι] (a : ι → ℤ) : ℕ := Finset.univ.sup fun i => (a i).natAbs

/-- The absolute values of the nonzero coefficients. -/
def nonzeroAbs {ι : Type*} [Fintype ι] (a : ι → ℤ) : Finset ℕ :=
  (Finset.univ.filter fun i => a i ≠ 0).image fun i => (a i).natAbs

/-- The smallest absolute value of a nonzero coefficient, and `1` if there is none. -/
def minAbs {ι : Type*} [Fintype ι] (a : ι → ℤ) : ℕ :=
  if h : (nonzeroAbs a).Nonempty then (nonzeroAbs a).min' h else 1

/-- `R`: the ratio of the largest to the smallest nonzero absolute coefficient (`0` for a zero
row). -/
noncomputable def ratio {ι : Type*} [Fintype ι] (a : ι → ℤ) : ℝ := maxAbs a / minAbs a

theorem abs_le_maxAbs {ι : Type*} [Fintype ι] (a : ι → ℤ) (i : ι) : |a i| ≤ maxAbs a := by
  have : (a i).natAbs ≤ maxAbs a := Finset.le_sup (f := fun i => (a i).natAbs) (Finset.mem_univ i)
  rw [Int.abs_eq_natAbs]; exact_mod_cast this

theorem minAbs_le_abs {ι : Type*} [Fintype ι] {a : ι → ℤ} {i : ι} (h : a i ≠ 0) :
    (minAbs a : ℤ) ≤ |a i| := by
  have hm : (a i).natAbs ∈ nonzeroAbs a :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [minAbs, Int.abs_eq_natAbs]
  split_ifs with h0
  · exact_mod_cast Finset.min'_le _ _ hm
  · exact absurd ⟨_, hm⟩ h0

theorem minAbs_pos {ι : Type*} [Fintype ι] (a : ι → ℤ) : 0 < minAbs a := by
  unfold minAbs
  split_ifs with h
  · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp ((nonzeroAbs a).min'_mem h)
    rw [← he]
    exact Int.natAbs_pos.mpr (Finset.mem_filter.mp hi).2
  · exact one_pos

theorem ratio_nonneg {ι : Type*} [Fintype ι] (a : ι → ℤ) : 0 ≤ ratio a := by
  unfold ratio; positivity

/-- **Lemma (Unresolved row).** For a row `a` on `d` independent uniform binary fields,
`Pr(U_a(r)) ≤ (2d + R) 2^{-r}`, where `R` is the ratio of the largest to the smallest nonzero
absolute coefficient. The bound is uniform in the field lengths `k` and the threshold `b`. -/
theorem prob_unresolved_le_ratio (a : Fin d → ℤ) (b : ℤ) (k : Fin d → ℕ) (r : ℕ) :
    (((words k).filter (Unresolved a b k r)).card : ℝ) / (words k).card ≤
      (2 * d + ratio a) * (1 / 2) ^ r :=
  prob_unresolved_le a b k r (minAbs_pos a) (fun _ h => minAbs_le_abs h) (abs_le_maxAbs a)

/-! ### Expected number of rounds -/

/-- All coefficients of a list of rows, as one family. -/
def entries (A : Fin n → Fin d → ℤ) : Fin n × Fin d → ℤ := fun p => A p.1 p.2

/-- The constant `C₂ = n (2d + R)` of Corollary (rounds), where `R` is the ratio of the largest
to the smallest nonzero absolute entry of the fixed rows. It depends only on the rows. -/
noncomputable def roundConst (A : Fin n → Fin d → ℤ) : ℝ := n * (2 * d + ratio (entries A))

theorem roundConst_nonneg (A : Fin n → Fin d → ℤ) : 0 ≤ roundConst A := by
  unfold roundConst; have := ratio_nonneg (entries A); positivity

/-- A further round after round `r` needs an unresolved row, so the event lies in the union of
the `U_{A_i}(r)`. Zero rows and rows whose fields are read contribute nothing
(`not_unresolved_of_read`). -/
theorem filter_lt_decisionRound_subset (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (k : Fin d → ℕ)
    (r : ℕ) :
    (words k).filter (fun W => r < decisionRound A b k W) ⊆
      Finset.univ.biUnion fun i => (words k).filter (Unresolved (A i) (b i) k r) := by
  intro W hW
  rw [Finset.mem_filter] at hW
  obtain ⟨i, hi⟩ := exists_unresolved_of_lt_decisionRound hW.2
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hW.1, hi⟩⟩

/-- `Pr(another round after round r) ≤ C₂ 2^{-r}`, uniformly in `k` and `b`. -/
theorem prob_lt_decisionRound_le (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (k : Fin d → ℕ)
    (r : ℕ) :
    (((words k).filter fun W => r < decisionRound A b k W).card : ℝ) / (words k).card ≤
      roundConst A * (1 / 2) ^ r := by
  have hP : (0 : ℝ) < (words k).card := by rw [card_words]; positivity
  have hrow : ∀ i, (((words k).filter (Unresolved (A i) (b i) k r)).card : ℝ) ≤
      (2 * d + ratio (entries A)) * (1 / 2) ^ r * (words k).card := by
    intro i
    rw [← div_le_iff₀ hP]
    exact prob_unresolved_le (A i) (b i) k r (minAbs_pos (entries A))
      (fun j h => minAbs_le_abs (a := entries A) (i := (i, j)) h)
      (fun j => abs_le_maxAbs (entries A) (i, j))
  rw [div_le_iff₀ hP]
  calc (((words k).filter fun W => r < decisionRound A b k W).card : ℝ)
      ≤ ((Finset.univ.biUnion fun i => (words k).filter (Unresolved (A i) (b i) k r)).card :
          ℝ) := by exact_mod_cast Finset.card_le_card (filter_lt_decisionRound_subset A b k r)
    _ ≤ ∑ i : Fin n, (((words k).filter (Unresolved (A i) (b i) k r)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin n, (2 * d + ratio (entries A)) * (1 / 2) ^ r * (words k).card :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = roundConst A * (1 / 2) ^ r * (words k).card := by
        simp [roundConst]; ring

/-- Tail-sum formula: the total of the decision rounds over all words is the sum over rounds `r`
of the number of words still undecided after round `r`. -/
theorem sum_decisionRound_eq (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (k : Fin d → ℕ) :
    ∑ W ∈ words k, decisionRound A b k W =
      ∑ r ∈ Finset.range (maxLen k), ((words k).filter fun W => r < decisionRound A b k W).card := by
  have h : ∀ W, decisionRound A b k W =
      ∑ r ∈ Finset.range (maxLen k), if r < decisionRound A b k W then 1 else 0 := by
    intro W
    rw [Finset.sum_boole, Nat.cast_id]
    have : (Finset.range (maxLen k)).filter (· < decisionRound A b k W) =
        Finset.range (decisionRound A b k W) := by
      ext r
      have := decisionRound_le_maxLen A b k W
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [this, Finset.card_range]
  rw [Finset.sum_congr rfl fun W _ => h W, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_boole, Nat.cast_id]

/-- **Corollary (rounds).** Under the uniform law of the full word, the expected index of the
deciding round is at most `2 C₂ = 2n(2d + R)`, a constant depending only on the fixed rows,
uniformly in the field lengths `k` and the thresholds `b`. -/
theorem expected_decisionRound_le (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (k : Fin d → ℕ) :
    (∑ W ∈ words k, (decisionRound A b k W : ℝ)) / (words k).card ≤ 2 * roundConst A := by
  have hP : (0 : ℝ) < (words k).card := by rw [card_words]; positivity
  have hsum : (∑ W ∈ words k, (decisionRound A b k W : ℝ)) =
      ∑ r ∈ Finset.range (maxLen k),
        (((words k).filter fun W => r < decisionRound A b k W).card : ℝ) := by
    exact_mod_cast sum_decisionRound_eq A b k
  rw [hsum, Finset.sum_div]
  calc ∑ r ∈ Finset.range (maxLen k),
        (((words k).filter fun W => r < decisionRound A b k W).card : ℝ) / (words k).card
      ≤ ∑ r ∈ Finset.range (maxLen k), roundConst A * (1 / 2) ^ r :=
        Finset.sum_le_sum fun r _ => prob_lt_decisionRound_le A b k r
    _ = roundConst A * ∑ r ∈ Finset.range (maxLen k), (1 / 2 : ℝ) ^ r := by
        rw [Finset.mul_sum]
    _ ≤ roundConst A * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (roundConst_nonneg A)
    _ = 2 * roundConst A := by ring

/-! ### The full word on a fair stream -/

section FairBits

open MeasureTheory
open scoped ENNReal

/-- A bijection between the `∑ k_j` bits of a full word and its tuple of fields. The bits are cut
into consecutive blocks of lengths `k_j`, and each block is read as a binary number. Any
bijection gives the same law of the fields; the order in which the procedure reads bits does not
enter here. -/
def fieldEquiv (k : Fin d → ℕ) : (Fin (∑ j, k j) → Bool) ≃ ((j : Fin d) → Fin (2 ^ k j)) :=
  (Equiv.arrowCongr finSigmaFinEquiv.symm (Equiv.refl Bool)).trans <|
    (Equiv.piCurry fun _ _ => Bool).trans <|
      Equiv.piCongrRight fun _ =>
        (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- The fields of a full word given by its list of bits. -/
def fieldsOfList (k : Fin d → ℕ) (u : List Bool) : Fin d → ℕ :=
  fun j => (fieldEquiv k (fun i => u.getD i false) j : ℕ)

/-- The fields of the full word formed by the first `∑ k_j` bits of a stream. -/
def fieldsOfBits (k : Fin d → ℕ) (ω : ℕ → Bool) : Fin d → ℕ :=
  fieldsOfList k (takeBits ω (∑ j, k j))

theorem fieldsOfList_ofFn (k : Fin d → ℕ) (w : Fin (∑ j, k j) → Bool) :
    fieldsOfList k (List.ofFn w) = fun j => (fieldEquiv k w j : ℕ) := by
  have : (fun i : Fin (∑ j, k j) => (List.ofFn w).getD i false) = w := by
    funext i; simp
  unfold fieldsOfList
  rw [this]

theorem fieldsOfBits_mem_words (k : Fin d → ℕ) (ω : ℕ → Bool) : fieldsOfBits k ω ∈ words k :=
  mem_words.mpr fun j => (fieldEquiv k _ j).isLt

/-- The bit words of length `∑ k_j` whose fields satisfy `P` are as many as the full words
satisfying `P`. -/
theorem card_filter_fieldsOfList (k : Fin d → ℕ) (P : (Fin d → ℕ) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun w : Fin (∑ j, k j) → Bool => P (fieldsOfList k (List.ofFn w))).card =
      ((words k).filter P).card := by
  refine Finset.card_bij (fun w _ => fun j => (fieldEquiv k w j : ℕ)) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fieldsOfList_ofFn] at hw
    exact Finset.mem_filter.mpr ⟨mem_words.mpr fun j => (fieldEquiv k w j).isLt, hw⟩
  · intro w _ w' _ h
    apply (fieldEquiv k).injective
    funext j
    exact Fin.ext (congrFun h j)
  · intro W hW
    rw [Finset.mem_filter, mem_words] at hW
    refine ⟨(fieldEquiv k).symm fun j => ⟨W j, hW.1 j⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, fieldsOfList_ofFn,
        Equiv.apply_symm_apply]
      exact hW.2
    · simp

/-- Under `fairBits` the fields are uniform on the box: an event of the full word has
probability `#{words in the event} · 2^{-∑ k_j}`. -/
theorem fairBits_fields (k : Fin d → ℕ) (P : (Fin d → ℕ) → Prop) [DecidablePred P] :
    fairBits {ω | P (fieldsOfBits k ω)} = ((words k).filter P).card * 2⁻¹ ^ ∑ j, k j := by
  have := Bits.fairBits_takeBits_mem (∑ j, k j) (fun u => P (fieldsOfList k u))
  rw [card_filter_fieldsOfList] at this
  exact this

theorem fairBits_fields_eq {k W : Fin d → ℕ} (hW : W ∈ words k) :
    fairBits {ω | fieldsOfBits k ω = W} = 2⁻¹ ^ ∑ j, k j := by
  rw [fairBits_fields k (· = W)]
  have : (words k).filter (· = W) = {W} := by
    ext V; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨hW, rfl⟩
  simp [this]

theorem measurableSet_fields (k : Fin d → ℕ) (P : (Fin d → ℕ) → Prop) :
    MeasurableSet {ω | P (fieldsOfBits k ω)} := by
  have hm : Measurable fun ω : ℕ → Bool => fun i : Fin (∑ j, k j) => ω i :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have : {ω | P (fieldsOfBits k ω)} =
      (fun ω : ℕ → Bool => fun i : Fin (∑ j, k j) => ω i) ⁻¹'
        {w | P (fieldsOfList k (List.ofFn w))} := by
    ext ω; rfl
  rw [this]
  exact hm (Set.toFinite _).measurableSet

/-- The expectation of a function of the fields is its average over the box. -/
theorem lintegral_fields (k : Fin d → ℕ) (f : (Fin d → ℕ) → ℝ≥0∞) :
    ∫⁻ ω, f (fieldsOfBits k ω) ∂fairBits = (∑ W ∈ words k, f W) * 2⁻¹ ^ ∑ j, k j := by
  classical
  have hf : (fun ω => f (fieldsOfBits k ω)) = fun ω =>
      ∑ W ∈ words k, {ω | fieldsOfBits k ω = W}.indicator (fun _ => f W) ω := by
    funext ω
    rw [Finset.sum_eq_single (fieldsOfBits k ω)]
    · simp
    · intro W _ hW; simp [Ne.symm hW]
    · intro h; exact absurd (fieldsOfBits_mem_words k ω) h
  rw [hf, lintegral_finsetSum _ fun W _ =>
    (measurable_const.indicator (measurableSet_fields k (· = W)))]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [lintegral_indicator_const (measurableSet_fields k (· = W)), fairBits_fields_eq hW]

theorem natCast_mul_two_inv_pow (N q : ℕ) :
    (N : ℝ≥0∞) * 2⁻¹ ^ q = ENNReal.ofReal ((N : ℝ) / 2 ^ q) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, Bits.two_inv_pow, div_eq_mul_inv]

/-- **Lemma (Unresolved row)** on a stream of fair bits. -/
theorem fairBits_unresolved_le (a : Fin d → ℤ) (b : ℤ) (k : Fin d → ℕ) (r : ℕ) :
    fairBits {ω | Unresolved a b k r (fieldsOfBits k ω)} ≤
      ENNReal.ofReal ((2 * d + ratio a) * (1 / 2) ^ r) := by
  rw [fairBits_fields k (Unresolved a b k r), natCast_mul_two_inv_pow]
  refine ENNReal.ofReal_le_ofReal ?_
  have := prob_unresolved_le_ratio a b k r
  rwa [card_words, Nat.cast_pow, Nat.cast_ofNat] at this

/-- `Pr(another round after round r) ≤ C₂ 2^{-r}` on a stream of fair bits. -/
theorem fairBits_lt_decisionRound_le (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (k : Fin d → ℕ)
    (r : ℕ) :
    fairBits {ω | r < decisionRound A b k (fieldsOfBits k ω)} ≤
      ENNReal.ofReal (roundConst A * (1 / 2) ^ r) := by
  rw [fairBits_fields k (fun W => r < decisionRound A b k W), natCast_mul_two_inv_pow]
  refine ENNReal.ofReal_le_ofReal ?_
  have := prob_lt_decisionRound_le A b k r
  rwa [card_words, Nat.cast_pow, Nat.cast_ofNat] at this

/-- **Corollary (rounds)** on a stream of fair bits: the expected index of the deciding round is
at most `2 C₂ = 2n(2d + R)`, uniformly in the field lengths and thresholds. -/
theorem lintegral_decisionRound_le (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ) (k : Fin d → ℕ) :
    ∫⁻ ω, (decisionRound A b k (fieldsOfBits k ω) : ℝ≥0∞) ∂fairBits ≤
      ENNReal.ofReal (2 * roundConst A) := by
  rw [lintegral_fields k fun W => (decisionRound A b k W : ℝ≥0∞), ← Nat.cast_sum,
    natCast_mul_two_inv_pow]
  refine ENNReal.ofReal_le_ofReal ?_
  have := expected_decisionRound_le A b k
  rwa [card_words, ← Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at this

end FairBits

/-! ### Boundary examples -/

-- One 3-bit field, row `x ≤ 4`: the unresolved words after rounds 0–3 are 8, 4 (prefix `1`,
-- interval `[4,7]`), 2 (prefix `10`, `[4,5]`) and 0 (all bits read).
example : (words ![3]).card = 8 := by decide
example : ((words ![3]).filter (Unresolved ![1] 4 ![3] 0)).card = 8 := by decide
example : ((words ![3]).filter (Unresolved ![1] 4 ![3] 1)).card = 4 := by decide
example : ((words ![3]).filter (Unresolved ![1] 4 ![3] 2)).card = 2 := by decide
example : ((words ![3]).filter (Unresolved ![1] 4 ![3] 3)).card = 0 := by decide
-- With threshold 3 every prefix is decided after one bit.
example : ((words ![3]).filter (Unresolved ![1] 3 ![3] 1)).card = 0 := by decide

-- The maximizing field finishes first: `a = (8, 1)`, `k = (1, 3)`, so `|a_j| 2^{k_j}` is
-- largest on field 0, which is read at round 1 while field 1 is not. Rows still unresolved:
-- 16, 4, 2, 0 for rounds 0–3, within `(2d + R) 2^{-r} · 16 = 12 · 2^{-r} · 16`.
example : ((words ![1, 3]).filter (Unresolved ![8, 1] 10 ![1, 3] 1)).card = 4 := by decide
example : ((words ![1, 3]).filter (Unresolved ![8, 1] 10 ![1, 3] 3)).card = 0 := by decide

-- No fields: one empty word, never unresolved.
example : (words (d := 0) ![]).card = 1 := by decide
example : ((words (d := 0) ![]).filter (Unresolved ![] 0 ![] 0)).card = 0 := by decide

-- A zero row is never unresolved, whatever the field lengths and the threshold.
example : ((words ![2, 2]).filter (Unresolved 0 0 ![2, 2] 0)).card = 0 := by decide

-- Constants: nonzero absolute values 3 and 6, so `R = 2`; a zero row has `R = 0`.
example : minAbs ![0, -3, 6] = 3 ∧ maxAbs ![0, -3, 6] = 6 := by decide
example : ratio ![0, -3, 6] = 2 := by
  rw [ratio, show minAbs ![0, -3, 6] = 3 by decide, show maxAbs ![0, -3, 6] = 6 by decide]
  norm_num
example : minAbs (0 : Fin 2 → ℤ) = 1 ∧ maxAbs (0 : Fin 2 → ℤ) = 0 := by decide

-- The example of the decision module: fields of lengths 2 and 3, rows `x₁ - x₂ ≤ 0` and
-- `x₂ ≤ 6`. Undecided after rounds 0–2: 32, 32, 12 of the 32 words; the decision rounds total
-- 76, an average 2.375 below the bound `2 C₂ = 2 · 2 · (2 · 2 + 1) = 20`.
example : ∑ W ∈ words ![2, 3], decisionRound ![![1, -1], ![0, 1]] ![0, 6] ![2, 3] W = 76 := by
  have h : ∀ W, decisionRound ![![1, -1], ![0, 1]] ![0, 6] ![2, 3] W =
      (refine ![![1, -1], ![0, 1]] ![0, 6] ![2, 3] W 0 (maxLen ![2, 3])).2 := fun W => by
    rw [refine_eq]
  simp only [h]
  decide
example : roundConst ![![1, -1], ![0, 1]] = 10 := by
  rw [roundConst, ratio, show minAbs (entries ![![1, -1], ![0, 1]]) = 1 by decide,
    show maxAbs (entries ![![1, -1], ![0, 1]]) = 1 by decide]
  norm_num

end LinearFiber.Boundary
