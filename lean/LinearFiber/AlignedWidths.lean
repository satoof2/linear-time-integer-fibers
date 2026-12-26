module

public import LinearFiber.SlotWidths

/-!
# Aligned field lengths of the retained leaves differ by a constant

For a fixed matrix `E`, a right-hand side `h` with bounded relaxation and the retained leaves of
the branching tree, list the field lengths of the selected coordinates of a leaf by decreasing
maximum and pad with zeros to `d = kernelDim E`. Entries in one column then differ by at most a
constant `alignedConst E` that depends only on `E`.

* `Conformal`: elementary (minimal support) kernel vectors and conformal decomposition.
  `exists_conformal_part` gives, for every kernel vector `w` and indices `i j`, a kernel vector
  `u` lying coordinatewise between `0` and `w` with `u j = w j` and
  `|u i| ≤ elemBound A i j * |w j|`.
* `maxCoord_fix_ge`: in a nonempty child `x_j = t` (`t ≤ M_j`) of a bounded node every maximum
  drops by at most `dropConst E * M_j`.
* `card_select_ge`: the number of selected coordinates with weight at least `a` is the kernel
  dimension after also fixing every coordinate of weight below `a`.
* `leafCount_le`, `le_leafCount`: along the tree the counts are sandwiched between those of the
  root with thresholds shifted by at most `kernelDim E * stepConst E`.
* `alignedField`, `sum_alignedField`, `alignedField_le`: the slot fields of `SlotWidths` read in
  reverse on the actual dimension, then zero; same sum, and columnwise difference at most
  `alignedConst E` between any two retained slots. `sum_sup_alignedField_le`: the sum of the
  column maxima exceeds the row sum of a retained slot by at most `kernelDim E * alignedConst E`.
* `cross_alignedWidth`: on the two leaves of `SlotWidths.CrossExample` the widths `(p + 1, q)`
  and `(p, q + 1)` are aligned as `(q, p + 1)` and `(q + 1, p)`.

The constants `dropConst E`, `stepConst E`, `alignedConst E` are defined by choice (like
`Partition.uniformThreshold E`); they depend only on `E`, not on `h`.
-/

@[expose] public section

open Matrix Module Submodule

namespace LinearFiber.AlignedWidths

/-! ## 1. Elementary vectors and conformal parts -/

section Conformal

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {k m : ℕ}

/-- Support of a vector. -/
def supp (w : Fin m → K) : Finset (Fin m) := Finset.univ.filter fun i => w i ≠ 0

omit [IsStrictOrderedRing K] in
theorem mem_supp {w : Fin m → K} {i : Fin m} : i ∈ supp w ↔ w i ≠ 0 := by simp [supp]

/-- `u` lies coordinatewise between `0` and `w`. -/
def Between (u w : Fin m → K) : Prop := ∀ i, (0 ≤ u i ∧ u i ≤ w i) ∨ (w i ≤ u i ∧ u i ≤ 0)

/-- `x` has the sign of `w` wherever it is nonzero, and vanishes off the support of `w`. -/
def SignConf (x w : Fin m → K) : Prop := ∀ i, 0 ≤ x i * w i ∧ (w i = 0 → x i = 0)

omit [IsStrictOrderedRing K] in
theorem between_zero (w : Fin m → K) : Between 0 w := fun i => by
  rcases le_total 0 (w i) with h | h
  · exact Or.inl ⟨le_rfl, by simpa using h⟩
  · exact Or.inr ⟨by simpa using h, le_rfl⟩

omit [IsStrictOrderedRing K] in
theorem between_self (w : Fin m → K) : Between w w := fun i => by
  rcases le_total 0 (w i) with h | h
  · exact Or.inl ⟨h, le_rfl⟩
  · exact Or.inr ⟨le_rfl, h⟩

theorem Between.abs_le {u w : Fin m → K} (h : Between u w) (i : Fin m) : |u i| ≤ |w i| := by
  rcases h i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
  · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith

theorem Between.eq_zero {u w : Fin m → K} (h : Between u w) {i : Fin m} (hi : w i = 0) :
    u i = 0 := by
  rcases h i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

/-- Two sign-conformal summands of `w` both lie between `0` and `w`. -/
theorem between_of_signConf {P Q w : Fin m → K} (hP : SignConf P w) (hQ : SignConf Q w)
    (hs : P + Q = w) : Between P w ∧ Between Q w := by
  have key : ∀ i, ((0 ≤ P i ∧ P i ≤ w i) ∨ (w i ≤ P i ∧ P i ≤ 0)) ∧
      ((0 ≤ Q i ∧ Q i ≤ w i) ∨ (w i ≤ Q i ∧ Q i ≤ 0)) := by
    intro i
    have hsi : P i + Q i = w i := congrFun hs i
    rcases lt_trichotomy (w i) 0 with hw | hw | hw
    · have hP' : P i ≤ 0 := nonpos_of_mul_nonneg_left (hP i).1 hw
      have hQ' : Q i ≤ 0 := nonpos_of_mul_nonneg_left (hQ i).1 hw
      exact ⟨Or.inr ⟨by linarith, hP'⟩, Or.inr ⟨by linarith, hQ'⟩⟩
    · have h1 := (hP i).2 hw
      have h2 := (hQ i).2 hw
      exact ⟨Or.inl ⟨h1.ge, by rw [h1, hw]⟩, Or.inl ⟨h2.ge, by rw [h2, hw]⟩⟩
    · have hP' : 0 ≤ P i := nonneg_of_mul_nonneg_left (hP i).1 hw
      have hQ' : 0 ≤ Q i := nonneg_of_mul_nonneg_left (hQ i).1 hw
      exact ⟨Or.inl ⟨hP', by linarith⟩, Or.inl ⟨hQ', by linarith⟩⟩
  exact ⟨fun i => (key i).1, fun i => (key i).2⟩

/-- Sum of parts below two complementary summands. -/
theorem Between.add {u₁ u₂ P Q w : Fin m → K} (h₁ : Between u₁ P) (h₂ : Between u₂ Q)
    (hP : Between P w) (hQ : Between Q w) (hs : P + Q = w) : Between (u₁ + u₂) w := by
  intro i
  have hsi : P i + Q i = w i := congrFun hs i
  simp only [Pi.add_apply]
  rcases h₁ i with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h₂ i with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rcases hP i with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases hQ i with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
    first
    | exact Or.inl ⟨by linarith, by linarith⟩
    | exact Or.inr ⟨by linarith, by linarith⟩

theorem abs_add_abs_of_between {P Q w : Fin m → K} (hP : Between P w) (hQ : Between Q w)
    (hs : P + Q = w) (j : Fin m) : |P j| + |Q j| = |w j| := by
  have hsj : P j + Q j = w j := congrFun hs j
  rcases hP j with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hQ j with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · rw [abs_of_nonneg a1, abs_of_nonneg b1, abs_of_nonneg (a1.trans a2)]; exact hsj
  · have : Q j = 0 := by linarith
    have : P j = w j := by linarith
    simp [*]
  · have : P j = 0 := by linarith
    have : Q j = w j := by linarith
    simp [*]
  · rw [abs_of_nonpos a2, abs_of_nonpos b2, abs_of_nonpos (a1.trans a2)]; linarith

theorem signConf_smul {x w : Fin m → K} (h : SignConf x w) {c : K} (hc : 0 ≤ c) :
    SignConf (c • x) w := fun i => by
  refine ⟨?_, fun hw => by simp [(h i).2 hw]⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact mul_nonneg hc (h i).1

theorem supp_smul {x : Fin m → K} {c : K} (hc : c ≠ 0) : supp (c • x) = supp x := by
  ext i; simp [mem_supp, hc]

omit [IsStrictOrderedRing K] in
theorem card_supp_lt {x w : Fin m → K} (h : SignConf x w) {i₀ : Fin m} (hx : x i₀ = 0)
    (hw : w i₀ ≠ 0) : (supp x).card < (supp w).card := by
  refine Finset.card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
  · rw [mem_supp] at hi ⊢
    exact fun hw' => hi ((h i).2 hw')
  · exact (mem_supp.1 (hsub (mem_supp.2 hw))) hx

/-- One step of the elimination: subtract the largest multiple `λ v` keeping the sign of `w`. -/
theorem exists_sub_smul {w v : Fin m → K} (hv : supp v ⊆ supp w) {k₁ : Fin m}
    (hk₁ : 0 < v k₁ * w k₁) :
    ∃ c : K, 0 < c ∧ SignConf (w - c • v) w ∧ ∃ i₀, (w - c • v) i₀ = 0 ∧ w i₀ ≠ 0 := by
  have hvw : ∀ i, w i = 0 → v i = 0 := fun i hw => by
    by_contra hv'
    exact (mem_supp.1 (hv (mem_supp.2 hv'))) hw
  set T := Finset.univ.filter fun i => 0 < v i * w i
  have hT : T.Nonempty := ⟨k₁, by simp [T, hk₁]⟩
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image T (fun i => w i / v i) hT
  have hi₀' : 0 < v i₀ * w i₀ := (Finset.mem_filter.1 hi₀).2
  have hv0 : v i₀ ≠ 0 := fun h0 => by simp [h0] at hi₀'
  have hw0 : w i₀ ≠ 0 := fun h0 => by simp [h0] at hi₀'
  have hc : 0 < w i₀ / v i₀ := by
    have : w i₀ / v i₀ = (v i₀ * w i₀) / (v i₀ * v i₀) := by field_simp
    rw [this]; exact div_pos hi₀' (mul_self_pos.2 hv0)
  refine ⟨w i₀ / v i₀, hc, fun i => ⟨?_, fun hw => ?_⟩, i₀, ?_, hw0⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hpos : 0 < v i * w i
    · have hle : w i₀ / v i₀ ≤ w i / v i := hmin i (by simp [T, hpos])
      have hvi : v i ≠ 0 := fun h0 => by simp [h0] at hpos
      have : (w i - w i₀ / v i₀ * v i) * w i = (v i * w i) * (w i / v i - w i₀ / v i₀) := by
        field_simp
      rw [this]
      exact mul_nonneg hpos.le (by linarith)
    · have : (w i - w i₀ / v i₀ * v i) * w i = w i * w i + (w i₀ / v i₀) * (-(v i * w i)) := by
        ring
      rw [this]
      exact add_nonneg (mul_self_nonneg _) (mul_nonneg hc.le (by linarith [not_lt.1 hpos]))
  · simp [hw, hvw i hw]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    simp

/-- A kernel vector that is not elementary is the sum of two sign-conformal kernel vectors of
smaller support. -/
theorem exists_split {A : Matrix (Fin k) (Fin m) K} {w v : Fin m → K} (hw : A *ᵥ w = 0)
    (hAv : A *ᵥ v = 0) (hv0 : v ≠ 0) (hv : supp v ⊂ supp w) :
    ∃ P Q : Fin m → K, A *ᵥ P = 0 ∧ A *ᵥ Q = 0 ∧ P + Q = w ∧ SignConf P w ∧ SignConf Q w ∧
      (supp P).card < (supp w).card ∧ (supp Q).card < (supp w).card := by
  -- Orient `v` so that it has the sign of `w` at some coordinate.
  obtain ⟨i₁, hi₁⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  have hwi₁ : w i₁ ≠ 0 := mem_supp.1 (hv.1 (mem_supp.2 hi₁))
  wlog hpos : 0 < v i₁ * w i₁ generalizing v
  · have hneg : 0 < (-v) i₁ * w i₁ := by
      have : v i₁ * w i₁ ≠ 0 := mul_ne_zero hi₁ hwi₁
      simp only [Pi.neg_apply, neg_mul]
      exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) this)
    refine this (v := -v) (by rw [Matrix.mulVec_neg, hAv, neg_zero]) (neg_ne_zero.2 hv0) ?_
      (by simpa using hi₁) hneg
    have : supp (-v) = supp v := by ext i; simp [mem_supp]
    rwa [this]
  have hvw : ∀ i, w i = 0 → v i = 0 := fun i hw' => by
    by_contra hv'
    exact (mem_supp.1 (hv.1 (mem_supp.2 hv'))) hw'
  obtain ⟨c₂, hc₂, hq, i₂, hq0, hw₂⟩ := exists_sub_smul hv.1 hpos
  have hAq : A *ᵥ (w - c₂ • v) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hw, hAv, smul_zero, sub_zero]
  by_cases hneg : ∃ i, v i * w i < 0
  · obtain ⟨i₃, hi₃⟩ := hneg
    have hsupp' : supp (-v) ⊆ supp w := by
      intro i hi; exact hv.1 (by simpa [mem_supp] using hi)
    obtain ⟨c₁, hc₁, hp, i₄, hp0, hw₄⟩ :=
      exists_sub_smul hsupp' (k₁ := i₃) (by simp only [Pi.neg_apply, neg_mul]; linarith)
    have hAp : A *ᵥ (w - c₁ • -v) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, hw, hAv, neg_zero,
        smul_zero, sub_zero]
    have hsum : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
    refine ⟨(c₂ / (c₁ + c₂)) • (w - c₁ • -v), (c₁ / (c₁ + c₂)) • (w - c₂ • v), ?_, ?_, ?_,
      signConf_smul hp (by positivity), signConf_smul hq (by positivity), ?_, ?_⟩
    · rw [Matrix.mulVec_smul, hAp, smul_zero]
    · rw [Matrix.mulVec_smul, hAq, smul_zero]
    · ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
      field_simp
      ring
    · rw [supp_smul (div_pos hc₂ (add_pos hc₁ hc₂)).ne']
      exact card_supp_lt hp hp0 hw₄
    · rw [supp_smul (div_pos hc₁ (add_pos hc₁ hc₂)).ne']
      exact card_supp_lt hq hq0 hw₂
  · push Not at hneg
    refine ⟨w - c₂ • v, c₂ • v, hAq, by rw [Matrix.mulVec_smul, hAv, smul_zero], by simp, hq,
      fun i => ⟨?_, fun hw' => by simp [hvw i hw']⟩, card_supp_lt hq hq0 hw₂, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact mul_nonneg hc₂.le (hneg i)
    · rw [supp_smul hc₂.ne']
      exact Finset.card_lt_card hv

/-- An elementary kernel vector: nonzero, with no nonzero kernel vector of strictly smaller
support. -/
def Elem (A : Matrix (Fin k) (Fin m) K) (w : Fin m → K) : Prop :=
  w ≠ 0 ∧ A *ᵥ w = 0 ∧ ∀ v, A *ᵥ v = 0 → supp v ⊂ supp w → v = 0

omit [IsStrictOrderedRing K] in
/-- Elementary vectors with the same support are proportional. -/
theorem Elem.eq_smul {A : Matrix (Fin k) (Fin m) K} {w w' : Fin m → K} (hw : Elem A w)
    (hw' : Elem A w') (hs : supp w' = supp w) {j : Fin m} (hj : w j ≠ 0) :
    w' = (w' j / w j) • w := by
  have hv : A *ᵥ (w' - (w' j / w j) • w) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hw.2.1, hw'.2.1, smul_zero, sub_zero]
  have hsub : supp (w' - (w' j / w j) • w) ⊂ supp w := by
    refine ⟨fun i hi => ?_, fun hsub => ?_⟩
    · rw [mem_supp] at hi ⊢
      intro hwi
      have : w' i = 0 := by
        by_contra h'; exact (mem_supp.1 (hs ▸ mem_supp.2 h')) hwi
      simp [hwi, this] at hi
    · have := mem_supp.1 (hsub (mem_supp.2 hj))
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      exact this (by field_simp; ring)
  exact sub_eq_zero.1 (hw.2.2 _ hv hsub)

open Classical in
/-- Ratio `|w i| / |w j|` of the elementary vectors with support `S` (`0` if none has
`w j ≠ 0`). -/
noncomputable def ratio (A : Matrix (Fin k) (Fin m) K) (i j : Fin m) (S : Finset (Fin m)) : K :=
  if hS : ∃ w, Elem A w ∧ supp w = S ∧ w j ≠ 0 then |hS.choose i| / |hS.choose j| else 0

theorem ratio_nonneg (A : Matrix (Fin k) (Fin m) K) (i j : Fin m) (S : Finset (Fin m)) :
    0 ≤ ratio A i j S := by
  unfold ratio; split_ifs <;> positivity

/-- Slope bound over all supports. -/
noncomputable def elemBound (A : Matrix (Fin k) (Fin m) K) (i j : Fin m) : K :=
  ∑ S : Finset (Fin m), ratio A i j S

theorem elemBound_nonneg (A : Matrix (Fin k) (Fin m) K) (i j : Fin m) : 0 ≤ elemBound A i j :=
  Finset.sum_nonneg fun S _ => ratio_nonneg A i j S

theorem Elem.abs_le {A : Matrix (Fin k) (Fin m) K} {w : Fin m → K} (hw : Elem A w) (i : Fin m)
    {j : Fin m} (hj : w j ≠ 0) : |w i| ≤ elemBound A i j * |w j| := by
  have hS : ∃ w', Elem A w' ∧ supp w' = supp w ∧ w' j ≠ 0 := ⟨w, hw, rfl, hj⟩
  have hr : ratio A i j (supp w) = |hS.choose i| / |hS.choose j| := by
    unfold ratio; simp only [hS, ↓reduceDIte]
  obtain ⟨hw₀, hs₀, hj₀⟩ := hS.choose_spec
  set w₀ := hS.choose
  have heq := Elem.eq_smul hw₀ hw hs₀.symm hj₀
  have hle : ratio A i j (supp w) ≤ elemBound A i j :=
    Finset.single_le_sum (f := ratio A i j) (fun S _ => ratio_nonneg A i j S)
      (Finset.mem_univ _)
  have hval : |w i| = ratio A i j (supp w) * |w j| := by
    rw [hr, heq]
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    have : |w₀ j| ≠ 0 := abs_ne_zero.2 hj₀
    field_simp
  rw [hval]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- **Conformal part.** For every kernel vector `w` there is a kernel vector `u` between `0` and
`w` with `u j = w j` and `|u i| ≤ elemBound A i j * |w j|`. -/
theorem exists_conformal_part (A : Matrix (Fin k) (Fin m) K) (i j : Fin m) :
    ∀ w : Fin m → K, A *ᵥ w = 0 → ∃ u, A *ᵥ u = 0 ∧ Between u w ∧ u j = w j ∧
      |u i| ≤ elemBound A i j * |w j| := by
  intro w
  induction hn : (supp w).card using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  intro hw
  have hR := elemBound_nonneg A i j
  by_cases hwj : w j = 0
  · exact ⟨0, by simp, between_zero w, by simp [hwj], by simp [hwj]⟩
  have hw0 : w ≠ 0 := fun h0 => hwj (by simp [h0])
  by_cases hel : ∀ v, A *ᵥ v = 0 → supp v ⊂ supp w → v = 0
  · exact ⟨w, hw, between_self w, rfl, Elem.abs_le ⟨hw0, hw, hel⟩ i hwj⟩
  push Not at hel
  obtain ⟨v, hAv, hv, hv0⟩ := hel
  obtain ⟨P, Q, hAP, hAQ, hs, hP, hQ, hcP, hcQ⟩ := exists_split hw hAv hv0 hv
  obtain ⟨hbP, hbQ⟩ := between_of_signConf hP hQ hs
  obtain ⟨u₁, hu₁, hb₁, hj₁, hi₁⟩ := ih _ (hn ▸ hcP) P rfl hAP
  obtain ⟨u₂, hu₂, hb₂, hj₂, hi₂⟩ := ih _ (hn ▸ hcQ) Q rfl hAQ
  refine ⟨u₁ + u₂, by rw [Matrix.mulVec_add, hu₁, hu₂, add_zero], hb₁.add hb₂ hbP hbQ hs,
    by simp [hj₁, hj₂, ← congrFun hs j], ?_⟩
  calc |(u₁ + u₂) i| ≤ |u₁ i| + |u₂ i| := abs_add_le _ _
    _ ≤ elemBound A i j * |P j| + elemBound A i j * |Q j| := add_le_add hi₁ hi₂
    _ = elemBound A i j * |w j| := by rw [← mul_add, abs_add_abs_of_between hbP hbQ hs]

end Conformal

/-! ## 2. Maxima drop by a bounded amount in a child -/

section Drop

open Branches Vertices

variable {k m : ℕ}

/-- Slope constant of `E`: bounds every ratio `|w i| / |w j|` of an elementary kernel vector. -/
noncomputable def dropConst (E : Matrix (Fin k) (Fin m) ℤ) : ℚ :=
  ∑ i, ∑ j, elemBound (cmat ℚ E) i j

theorem dropConst_nonneg (E : Matrix (Fin k) (Fin m) ℤ) : 0 ≤ dropConst E :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => elemBound_nonneg _ _ _

theorem elemBound_le_dropConst (E : Matrix (Fin k) (Fin m) ℤ) (i j : Fin m) :
    elemBound (cmat ℚ E) i j ≤ dropConst E :=
  (Finset.single_le_sum (f := fun j => elemBound (cmat ℚ E) i j)
    (fun _ _ => elemBound_nonneg _ _ _) (Finset.mem_univ j)).trans
  (Finset.single_le_sum (f := fun i => ∑ j, elemBound (cmat ℚ E) i j)
    (fun _ _ => Finset.sum_nonneg fun _ _ => elemBound_nonneg _ _ _) (Finset.mem_univ i))

theorem mem_poly_fix {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ} {n : Node m} {j : Fin m}
    (hj : j ∉ n.fixed) {t : ℕ} {x : Fin m → ℚ} :
    x ∈ poly ℚ ((n.fix j t).mat E) ((n.fix j t).rhs h) ↔
      x ∈ poly ℚ (n.mat E) (n.rhs h) ∧ x j = t := by
  simp only [Node.mat, Node.rhs, Node.fix, mem_poly_augMat, Finset.forall_mem_insert,
    Function.update_self]
  constructor
  · rintro ⟨hE, hjt, hS⟩
    refine ⟨⟨hE, fun i hi => ?_⟩, hjt⟩
    rw [hS i hi, Function.update_of_ne (by rintro rfl; exact hj hi)]
  · rintro ⟨⟨hE, hS⟩, hjt⟩
    refine ⟨hE, hjt, fun i hi => ?_⟩
    rw [hS i hi, Function.update_of_ne (by rintro rfl; exact hj hi)]

theorem bddAbove_poly {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ} {n : Node m}
    (hb : Bornology.IsBounded (n.relax E h)) (i : Fin m) :
    BddAbove ((fun x : Fin m → ℚ => x i) '' poly ℚ (n.mat E) (n.rhs h)) :=
  Density.bddAbove_poly_of_isBounded hb i

/-- **Drop of the maxima.** In a nonempty child `x_j = t` with `t ≤ M_j` of a bounded node,
`M_i - dropConst E * M_j ≤ M'_i ≤ M_i` for every coordinate `i`. -/
theorem maxCoord_fix_ge {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ} {n : Node m} {j : Fin m}
    (hj : j ∉ n.fixed) {t : ℕ} (hb : Bornology.IsBounded (n.relax E h))
    (hne : (poly ℚ ((n.fix j t).mat E) ((n.fix j t).rhs h)).Nonempty)
    (ht : (t : ℚ) ≤ maxCoord ℚ (n.mat E) (n.rhs h) j) (i : Fin m) :
    maxCoord ℚ (n.mat E) (n.rhs h) i - dropConst E * maxCoord ℚ (n.mat E) (n.rhs h) j ≤
        maxCoord ℚ ((n.fix j t).mat E) ((n.fix j t).rhs h) i ∧
      maxCoord ℚ ((n.fix j t).mat E) ((n.fix j t).rhs h) i ≤
        maxCoord ℚ (n.mat E) (n.rhs h) i := by
  set M := maxCoord ℚ (n.mat E) (n.rhs h)
  have hsub : poly ℚ ((n.fix j t).mat E) ((n.fix j t).rhs h) ⊆ poly ℚ (n.mat E) (n.rhs h) :=
    fun x hx => ((mem_poly_fix hj).1 hx).1
  have hneP : (poly ℚ (n.mat E) (n.rhs h)).Nonempty := hne.mono hsub
  have hbP := bddAbove_poly hb
  have hbC : ∀ i, BddAbove ((fun x : Fin m → ℚ => x i) ''
      poly ℚ ((n.fix j t).mat E) ((n.fix j t).rhs h)) :=
    fun i => (hbP i).mono (Set.image_mono hsub)
  have hgP := isGreatest_maxCoord hneP hbP
  have hgC := isGreatest_maxCoord hne hbC
  refine ⟨?_, ?_⟩
  · obtain ⟨xs, hxs, hxsi⟩ := exists_feasible_maxCoord hneP i
    have hxs' := (mem_feasible.1 hxs).2
    obtain ⟨y, hy⟩ := hne
    obtain ⟨hyP, hyj⟩ := (mem_poly_fix hj).1 hy
    have hxsE : xs ∈ poly ℚ E h := ((mem_poly_augMat (K := ℚ)).1 hxs').1
    have hyE : y ∈ poly ℚ E h := ((mem_poly_augMat (K := ℚ)).1 hyP).1
    set w := xs - y
    have hw : cmat ℚ E *ᵥ w = 0 := by
      rw [Matrix.mulVec_sub, (mem_poly.1 hxsE).1, (mem_poly.1 hyE).1, sub_self]
    obtain ⟨u, hu, hbu, huj, hui⟩ := exists_conformal_part (cmat ℚ E) i j w hw
    have hfix : ∀ l ∈ n.fixed, w l = 0 := by
      intro l hl
      have h1 := ((mem_poly_augMat (K := ℚ)).1 hxs').2 l hl
      have h2 := ((mem_poly_augMat (K := ℚ)).1 hyP).2 l hl
      simp only [w, Pi.sub_apply, h1, h2, sub_self]
    have hz : xs - u ∈ poly ℚ ((n.fix j t).mat E) ((n.fix j t).rhs h) := by
      refine (mem_poly_fix hj).2
        ⟨(mem_poly_augMat (K := ℚ)).2 ⟨⟨?_, fun l => ?_⟩, fun l hl => ?_⟩, ?_⟩
      · have h1 : E.map (Int.cast : ℤ → ℚ) *ᵥ xs = fun i => (h i : ℚ) := (mem_poly.1 hxsE).1
        have h2 : E.map (Int.cast : ℤ → ℚ) *ᵥ u = 0 := hu
        rw [Matrix.mulVec_sub, h1, h2, sub_zero]
      · have h1 := (mem_poly.1 hxsE).2 l
        have h2 := (mem_poly.1 hyE).2 l
        simp only [Pi.sub_apply]
        rcases hbu l with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · simp only [w, Pi.sub_apply] at a2; linarith
        · linarith
      · simp only [Pi.sub_apply, hbu.eq_zero (hfix l hl), sub_zero]
        exact ((mem_poly_augMat (K := ℚ)).1 hxs').2 l hl
      · simp only [Pi.sub_apply, huj, w]; rw [hyj]; ring
    have hle := (hgC i).2 ⟨_, hz, rfl⟩
    simp only [Pi.sub_apply] at hle
    have hxsj : xs j ≤ M j := (hgP j).2 ⟨xs, hxs', rfl⟩
    have hxsj0 : 0 ≤ xs j := (mem_poly.1 hxs').2 j
    have ht0 : (0 : ℚ) ≤ t := Nat.cast_nonneg t
    have hwj : |w j| ≤ M j := by
      simp only [w, Pi.sub_apply, hyj]
      rw [abs_sub_le_iff]; constructor <;> linarith
    have hR := elemBound_le_dropConst E i j
    have hR0 := elemBound_nonneg (cmat ℚ E) i j
    have h1 : elemBound (cmat ℚ E) i j * |w j| ≤ dropConst E * M j :=
      mul_le_mul hR hwj (abs_nonneg _) (dropConst_nonneg E)
    have h2 : u i ≤ |u i| := le_abs_self _
    have h3 : M i = xs i := hxsi.symm
    linarith
  · obtain ⟨c, hc, hci⟩ := exists_feasible_maxCoord hne i
    rw [← hci]
    exact (hgP i).2 ⟨c, hsub (mem_feasible.1 hc).2, rfl⟩

end Drop

/-! ## 3. Selected weights above a threshold and the kernel dimension -/

section Count

open _root_.LinearFiber.Order Vertices

/-- Along an order sorted by `M`, the selected coordinates with `p` span the same functionals as
all coordinates with `p`, for `p` closed downwards in `M`. -/
theorem card_select_filter {K : Type*} [Field K] {k m : ℕ} (G : Matrix (Fin k) (Fin m) K)
    (M : Fin m → ℚ) {l : List (Fin m)} (hall : ∀ i, i ∈ l)
    (hl : l.Pairwise fun a b => M a ≤ M b) (p : Fin m → Prop) [DecidablePred p]
    (hp : ∀ i j, p i → M j ≤ M i → p j) :
    ((select G l).toFinset.filter p).card =
      finrank K (span K (coordFun G '' {i | p i})) := by
  set sF := (select G l).toFinset.filter p
  have hspan : span K (coordFun G '' (sF : Set (Fin m))) = span K (coordFun G '' {i | p i}) := by
    refine le_antisymm (span_mono (Set.image_mono fun i hi => ?_)) (span_le.2 ?_)
    · exact (Finset.mem_filter.1 hi).2
    · rintro _ ⟨i, hi, rfl⟩
      refine span_image_mono (fun j hj => ?_) (coordFun_mem_span_select G _ hl (hall i))
      obtain ⟨hj₁, hj₂⟩ := hj
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hj₁, ?_⟩)
      rcases hj₂ with rfl | hj₂
      · exact hi
      · exact hp i j hi hj₂
  have hli : LinearIndepOn K (coordFun G) (sF : Set (Fin m)) :=
    (linearIndepOn_select G l).mono fun i hi =>
      List.mem_toFinset.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1
  rw [← hspan, Set.image_eq_range, finrank_span_eq_card hli]
  simp

/-- Vectors of the kernel of `augMat E S` vanishing on `T` are the kernel of `augMat E (S ∪ T)`. -/
noncomputable def coannEquiv {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m))
    (p : Fin m → Prop) [DecidablePred p] :
    (span ℚ (coordFun (cmat ℚ (Branches.augMat E S)) '' {i | p i})).dualCoannihilator ≃ₗ[ℚ]
      kernel (cmat ℚ (Branches.augMat E (S ∪ Finset.univ.filter p))) where
  toFun v := ⟨v.1.1, Branches.mem_kernel_augMat.2 ⟨(Branches.mem_kernel_augMat.1 v.1.2).1,
    fun i hi => by
      rcases Finset.mem_union.1 hi with hS | hT
      · exact (Branches.mem_kernel_augMat.1 v.1.2).2 i hS
      · have := (mem_dualCoannihilator _).1 v.2 (coordFun _ i)
          (subset_span ⟨i, (Finset.mem_filter.1 hT).2, rfl⟩)
        simpa using this⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨⟨u.1, Branches.mem_kernel_augMat.2 ⟨(Branches.mem_kernel_augMat.1 u.2).1,
    fun i hi => (Branches.mem_kernel_augMat.1 u.2).2 i (Finset.mem_union_left _ hi)⟩⟩,
    (mem_dualCoannihilator _).2 fun φ hφ => apply_eq_zero_of_mem_span hφ (by
      rintro _ ⟨i, hi, rfl⟩
      exact (Branches.mem_kernel_augMat.1 u.2).2 i
        (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)))⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {k m : ℕ}

/-- Number of coordinates selected at `S` along the order of `M` with weight at least `a`. -/
noncomputable def selCount (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m)) (M : Fin m → ℚ)
    (a : ℚ) : ℕ :=
  ((select (cmat ℚ (Branches.augMat E S)) (order M)).toFinset.filter fun j => a ≤ M j).card

/-- **Count formula.** The selected coordinates of weight at least `a` are as many as the kernel
dimension after fixing, in addition, every coordinate of weight below `a`. -/
theorem selCount_eq (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m)) (M : Fin m → ℚ)
    (a : ℚ) :
    selCount E S M a =
      Branches.kernelDim (Branches.augMat E (S ∪ Finset.univ.filter fun i => M i < a)) := by
  set G := cmat ℚ (Branches.augMat E S)
  set sel := select G (order M)
  have hall := mem_order M
  have hlen : sel.toFinset.card = finrank ℚ (kernel G) := by
    rw [List.toFinset_card_of_nodup (nodup_select G _), length_select hall]
  have hlt := card_select_filter G M hall (pairwise_order_le M) (fun i => M i < a)
    (fun i j hi hji => lt_of_le_of_lt hji hi)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := sel.toFinset) (fun j => M j < a)
  have hdual := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (span ℚ (coordFun G '' {i | M i < a}))
  rw [(coannEquiv E S fun i => M i < a).finrank_eq] at hdual
  have hneg : (sel.toFinset.filter fun j => ¬ M j < a) = sel.toFinset.filter fun j => a ≤ M j :=
    Finset.filter_congr fun j _ => not_lt
  have hc : selCount E S M a = (sel.toFinset.filter fun j => ¬ M j < a).card := by
    rw [hneg]; rfl
  have hk : Branches.kernelDim (Branches.augMat E (S ∪ Finset.univ.filter fun i => M i < a)) =
      finrank ℚ (kernel (cmat ℚ (Branches.augMat E (S ∪ Finset.univ.filter fun i => M i < a)))) :=
    rfl
  have hlt' : (sel.toFinset.filter fun i => M i < a).card =
      finrank ℚ (span ℚ (coordFun G '' {i | M i < a})) := hlt
  rw [hc, hk]
  omega

/-- Fixing more coordinates cannot increase the kernel dimension. -/
theorem kernelDim_augMat_anti (E : Matrix (Fin k) (Fin m) ℤ) {S S' : Finset (Fin m)}
    (hS : S ⊆ S') : Branches.kernelDim (Branches.augMat E S') ≤
      Branches.kernelDim (Branches.augMat E S) := by
  unfold Branches.kernelDim
  refine Submodule.finrank_mono fun w hw => ?_
  exact Branches.mem_kernel_augMat.2
    ⟨(Branches.mem_kernel_augMat.1 hw).1, fun j hj => (Branches.mem_kernel_augMat.1 hw).2 j (hS hj)⟩

theorem selCount_anti (E : Matrix (Fin k) (Fin m) ℤ) (S : Finset (Fin m)) (M : Fin m → ℚ)
    {a a' : ℚ} (h : a ≤ a') : selCount E S M a' ≤ selCount E S M a :=
  Finset.card_le_card fun j hj => by
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, h.trans hj.2⟩

end Count

/-! ## 4. Counts along the branching tree -/

section Tree

open Branches Vertices

variable {k m : ℕ}

/-- Count of a node: selected coordinates (along its own order) with maximum at least `a`. -/
noncomputable def nodeCount (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) (n : Node m)
    (a : ℚ) : ℕ :=
  selCount E n.fixed (maxCoord ℚ (n.mat E) (n.rhs h)) a

/-- Shift of the thresholds over one split: `⌈K (dropConst E + 1)⌉`. -/
noncomputable def stepConst (E : Matrix (Fin k) (Fin m) ℤ) : ℕ :=
  ⌈(Partition.uniformThreshold E : ℚ) * (dropConst E + 1)⌉₊

theorem le_stepConst (E : Matrix (Fin k) (Fin m) ℤ) :
    (Partition.uniformThreshold E : ℚ) * (dropConst E + 1) ≤ stepConst E :=
  Nat.le_ceil _

/-- **One split.** With the child `x_j = t` of a bounded node, where `t ≤ M_j < K`,
`count (n, a + B) ≤ count (child, a) ≤ count (n, a)` for `a ≥ 0`. -/
theorem nodeCount_fix {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ} {n : Node m} {j : Fin m}
    (hj : j ∉ n.fixed) {t K B : ℕ} (hB : (K : ℚ) * (dropConst E + 1) ≤ B)
    (hb : Bornology.IsBounded (n.relax E h))
    (hne : (poly ℚ ((n.fix j t).mat E) ((n.fix j t).rhs h)).Nonempty)
    (ht : (t : ℚ) ≤ maxCoord ℚ (n.mat E) (n.rhs h) j)
    (hK : maxCoord ℚ (n.mat E) (n.rhs h) j < K) {a : ℚ} (ha : 0 ≤ a) :
    nodeCount E h n (a + B) ≤ nodeCount E h (n.fix j t) a ∧
      nodeCount E h (n.fix j t) a ≤ nodeCount E h n a := by
  set M := maxCoord ℚ (n.mat E) (n.rhs h)
  have hd := maxCoord_fix_ge hj hb hne ht
  have hR := dropConst_nonneg E
  have hKB : (K : ℚ) ≤ B := by nlinarith [Nat.cast_nonneg (α := ℚ) K]
  unfold nodeCount
  rw [selCount_eq, selCount_eq, selCount_eq]
  have hfx : (n.fix j t).fixed = insert j n.fixed := rfl
  rw [hfx]
  constructor
  · apply kernelDim_augMat_anti
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith⟩)
      · exact Finset.mem_union_left _ hi
    · have hi' := (Finset.mem_filter.1 hi).2
      refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      have h1 := (hd i).1
      have h2 : dropConst E * M j ≤ dropConst E * K := mul_le_mul_of_nonneg_left hK.le hR
      have h3 : (K : ℚ) * (dropConst E + 1) = dropConst E * K + K := by ring
      have h4 : (0 : ℚ) ≤ K := Nat.cast_nonneg K
      linarith
  · apply kernelDim_augMat_anti
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hi)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2
        ⟨Finset.mem_univ _, lt_of_le_of_lt (hd i).2 (Finset.mem_filter.1 hi).2⟩)

/-- **Below a node.** For every leaf `n'` of the tree below a bounded node `n` and `a ≥ 0`,
`count (n, a + kernelDim (n) * B) ≤ count (n', a) ≤ count (n, a)`. -/
theorem nodeCount_leaves {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ} {K B : ℕ}
    (hB : (K : ℚ) * (dropConst E + 1) ≤ B) (n : Node m) (hb : Bornology.IsBounded (n.relax E h)) :
    ∀ n' ∈ (buildTree E h K n).leaves, ∀ a : ℚ, 0 ≤ a →
      nodeCount E h n (a + ((kernelDim (n.mat E) * B : ℕ) : ℚ)) ≤ nodeCount E h n' a ∧
        nodeCount E h n' a ≤ nodeCount E h n a := by
  intro n' hn'
  rw [buildTree] at hn'
  split_ifs at hn' with hne
  · dsimp only at hn'
    set M := Vertices.maxCoord ℚ (n.mat E) (n.rhs h)
    set sel := Order.select ((n.mat E).map (Int.cast : ℤ → ℚ)) (Order.order M)
    cases hfind : sel.find? (fun j => decide (M j < (K : ℚ))) with
    | none =>
      rw [hfind] at hn'
      simp only [BranchTree.leaves, List.mem_singleton] at hn'
      subst hn'
      intro a _
      exact ⟨selCount_anti _ _ _ (le_add_of_nonneg_right (Nat.cast_nonneg _)), le_rfl⟩
    | some j =>
      rw [hfind] at hn'
      have hj : j ∈ sel := List.mem_of_find?_eq_some hfind
      have hjK : M j < K := by simpa using List.find?_some hfind
      have hnot : j ∉ n.fixed := not_mem_fixed_of_mem_select hj
      simp only [BranchTree.leaves, List.mem_flatMap, List.mem_map, List.mem_range] at hn'
      obtain ⟨_, ⟨t, htr, rfl⟩, hmem⟩ := hn'
      have _hdec_t : kernelDim ((n.fix j t).mat E) < kernelDim (n.mat E) := kernelDim_fix_lt hj t
      have hbc := isBounded_relax_fix hnot t hb
      have ih := nodeCount_leaves hB (n.fix j t) hbc n' hmem
      have hnec : (poly ℚ ((n.fix j t).mat E) ((n.fix j t).rhs h)).Nonempty := by
        have h1 := leaf_relax_nonempty (E := E) (h := h) (K := K) (n.fix j t) n' hmem
        have h2 := leaf_relax_subset (E := E) (h := h) (K := K) (n.fix j t) n' hmem
        exact feasible_nonempty_iff.1 (relax_nonempty_iff.1 (h1.mono h2))
      have hM0 : 0 ≤ M j := Center.maxCoord_nonneg (feasible_nonempty_iff.1 hne) j
      have ht : (t : ℚ) ≤ M j :=
        le_trans (by exact_mod_cast Nat.lt_succ_iff.1 htr) (Nat.floor_le hM0)
      have hkd : kernelDim (n.mat E) = kernelDim ((n.fix j t).mat E) + 1 :=
        (kernelDim_insert_add_one hj).symm
      intro a ha
      obtain ⟨ih1, ih2⟩ := ih a ha
      have ha' : 0 ≤ a + ((kernelDim ((n.fix j t).mat E) * B : ℕ) : ℚ) := by positivity
      obtain ⟨s1, -⟩ := nodeCount_fix hnot hB hb hnec ht hjK ha'
      obtain ⟨-, s4⟩ := nodeCount_fix hnot hB hb hnec ht hjK ha
      refine ⟨?_, ih2.trans s4⟩
      have heq : a + ((kernelDim (n.mat E) * B : ℕ) : ℚ) =
          a + ((kernelDim ((n.fix j t).mat E) * B : ℕ) : ℚ) + B := by
        rw [hkd]; push_cast; ring
      rw [heq]
      exact s1.trans ih1
  · simp [BranchTree.leaves] at hn'
termination_by kernelDim (n.mat E)

/-- **Two leaves.** On a bounded root, the counts of two leaves compare with a threshold shift
`kernelDim E * stepConst E`. -/
theorem nodeCount_le_of_leaves {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax E h)) {n₁ n₂ : Node m}
    (h₁ : n₁ ∈ branchLeaves E h (Partition.uniformThreshold E))
    (h₂ : n₂ ∈ branchLeaves E h (Partition.uniformThreshold E)) {a : ℚ} (ha : 0 ≤ a) :
    nodeCount E h n₁ (a + ((kernelDim E * stepConst E : ℕ) : ℚ)) ≤ nodeCount E h n₂ a := by
  have hb' : Bornology.IsBounded ((Node.root m).relax E h) := by rwa [relax_root]
  have hd := kernelDim_root E
  have L := nodeCount_leaves (le_stepConst E) (Node.root m) hb'
  have ha' : 0 ≤ a + ((kernelDim E * stepConst E : ℕ) : ℚ) := by positivity
  have e1 := (L n₁ h₁ _ ha').2
  have e2 := (L n₂ h₂ a ha).1
  rw [hd] at e2
  exact e1.trans e2

end Tree

/-! ## 5. Aligned widths of the leaves -/

section Widths

open Branches Vertices _root_.LinearFiber.Order

variable {k m : ℕ}

/-- Per-rank comparison of two antitone sequences from their upper level counts. -/
theorem le_of_card_filter_le {g₁ g₂ : ℕ → ℕ} {D A : ℕ} (h₁ : Antitone g₁) (h₂ : Antitone g₂)
    (hpos : ∀ r, 1 ≤ g₂ r)
    (hc : ∀ c, 1 ≤ c → ((Finset.range D).filter fun r => c + A + 1 ≤ g₁ r).card ≤
      ((Finset.range D).filter fun r => c + 1 ≤ g₂ r).card)
    {r : ℕ} (hr : r < D) : g₁ r ≤ g₂ r + A := by
  by_contra hlt
  push Not at hlt
  have hc' := hc (g₂ r) (hpos r)
  have hge : r + 1 ≤ ((Finset.range D).filter fun r' => g₂ r + A + 1 ≤ g₁ r').card := by
    have hsub : Finset.range (r + 1) ⊆ (Finset.range D).filter fun r' => g₂ r + A + 1 ≤ g₁ r' := by
      intro r' hr'
      rw [Finset.mem_range] at hr'
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by
        have := h₁ (show r' ≤ r by omega); omega⟩
    simpa using Finset.card_le_card hsub
  have hle : ((Finset.range D).filter fun r' => g₂ r + 1 ≤ g₂ r').card ≤ r := by
    have hsub : ((Finset.range D).filter fun r' => g₂ r + 1 ≤ g₂ r') ⊆ Finset.range r := by
      intro r' hr'
      obtain ⟨-, hr'⟩ := Finset.mem_filter.1 hr'
      rw [Finset.mem_range]
      by_contra hn
      have := h₂ (show r ≤ r' by omega); omega
    simpa using Finset.card_le_card hsub
  omega

/-- The selected coordinates of a node along its own order. -/
noncomputable abbrev nodeSel (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) (n : Node m) :
    List (Fin m) :=
  select (cmat ℚ (n.mat E)) (Partition.leafOrder E h n)

/-- Outer width of rank `r` of a node, largest first: `⌊M⌋ + 1` of the selected coordinate with
the `r`-th largest maximum, and `1` past the dimension. -/
noncomputable def alignedWidth (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) (n : Node m)
    (r : ℕ) : ℕ :=
  if hr : r < (nodeSel E h n).length then
    ⌊maxCoord ℚ (n.mat E) (n.rhs h)
      ((nodeSel E h n)[(nodeSel E h n).length - 1 - r]'(by omega))⌋₊ + 1
  else 1

theorem one_le_alignedWidth (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) (n : Node m)
    (r : ℕ) : 1 ≤ alignedWidth E h n r := by
  unfold alignedWidth; split_ifs <;> omega

theorem alignedWidth_anti (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) (n : Node m) :
    Antitone (alignedWidth E h n) := by
  intro r r' hrr
  have hsorted : (nodeSel E h n).Pairwise fun a b =>
      maxCoord ℚ (n.mat E) (n.rhs h) a ≤ maxCoord ℚ (n.mat E) (n.rhs h) b :=
    (pairwise_order_le _).sublist (select_sublist _ _)
  unfold alignedWidth
  split_ifs with h1 h2 h2
  · refine Nat.add_le_add_right (Nat.floor_mono ?_) 1
    rcases Nat.lt_or_eq_of_le
      (show (nodeSel E h n).length - 1 - r' ≤ (nodeSel E h n).length - 1 - r by omega)
      with hlt | heq
    · exact List.pairwise_iff_getElem.1 hsorted _ _ _ _ hlt
    · simp only [heq, le_refl]
  · omega
  · omega
  · exact le_rfl

theorem alignedWidth_of_lt {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ} {n : Node m} {r : ℕ}
    (hr : r < (nodeSel E h n).length) :
    alignedWidth E h n r = ⌊maxCoord ℚ (n.mat E) (n.rhs h)
      ((nodeSel E h n)[(nodeSel E h n).length - 1 - r]'(by omega))⌋₊ + 1 := by
  unfold alignedWidth; simp only [hr, ↓reduceDIte]

theorem alignedWidth_of_ge {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ} {n : Node m} {r : ℕ}
    (hr : (nodeSel E h n).length ≤ r) : alignedWidth E h n r = 1 := by
  unfold alignedWidth; simp only [show ¬ r < (nodeSel E h n).length by omega, ↓reduceDIte]

/-- Level counts of the aligned widths are the counts of the node (thresholds `c ≥ 1`). -/
theorem card_alignedWidth {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ} {n : Node m} {D : ℕ}
    (hD : (nodeSel E h n).length ≤ D)
    (hM : ∀ j ∈ nodeSel E h n, 0 ≤ maxCoord ℚ (n.mat E) (n.rhs h) j) {c : ℕ} (hc : 1 ≤ c) :
    ((Finset.range D).filter fun r => c + 1 ≤ alignedWidth E h n r).card =
      nodeCount E h n c := by
  have hnd : (nodeSel E h n).Nodup := nodup_select _ _
  have hlt : ∀ r ∈ (Finset.range D).filter fun r => c + 1 ≤ alignedWidth E h n r,
      r < (nodeSel E h n).length := by
    intro r hr
    by_contra hge
    have := (Finset.mem_filter.1 hr).2
    rw [alignedWidth_of_ge (by omega)] at this
    omega
  change _ = ((nodeSel E h n).toFinset.filter
    fun j => (c : ℚ) ≤ maxCoord ℚ (n.mat E) (n.rhs h) j).card
  refine Finset.card_bij
    (fun r hr => (nodeSel E h n)[(nodeSel E h n).length - 1 - r]'(by have := hlt r hr; omega))
    ?_ ?_ ?_
  · intro r hr
    have hr' := hlt r hr
    have hw := (Finset.mem_filter.1 hr).2
    rw [alignedWidth_of_lt hr'] at hw
    refine Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.getElem_mem _), ?_⟩
    exact (Nat.le_floor_iff (hM _ (List.getElem_mem _))).1 (by omega)
  · intro r₁ hr₁ r₂ hr₂ heq
    have := (hnd.getElem_inj_iff).1 heq
    have := hlt r₁ hr₁; have := hlt r₂ hr₂
    omega
  · intro j hj
    obtain ⟨hjl, hjc⟩ := Finset.mem_filter.1 hj
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hjl)
    have hidx : (nodeSel E h n).length - 1 - ((nodeSel E h n).length - 1 - i) = i := by omega
    refine ⟨(nodeSel E h n).length - 1 - i,
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩, ?_⟩
    · rw [alignedWidth_of_lt (by omega)]
      have := (Nat.le_floor_iff (hM _ (List.getElem_mem hi))).2 hjc
      simp only [hidx]
      omega
    · simp only [hidx]

theorem nodeSel_length_le (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) (n : Node m) :
    (nodeSel E h n).length ≤ kernelDim E :=
  Partition.leafBox_dim_le E h n

theorem maxCoord_nonneg_of_leaf {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ} {n : Node m}
    (hn : n ∈ branchLeaves E h (Partition.uniformThreshold E)) (j : Fin m) :
    0 ≤ maxCoord ℚ (n.mat E) (n.rhs h) j :=
  Center.maxCoord_nonneg (feasible_nonempty_iff.1 (relax_nonempty_iff.1
    (leaf_relax_nonempty (Node.root m) n hn))) j

/-- **Aligned widths of two leaves.** On a bounded root, rank by rank,
`alignedWidth n₁ r ≤ alignedWidth n₂ r + kernelDim E * stepConst E`. -/
theorem alignedWidth_le {E : Matrix (Fin k) (Fin m) ℤ} {h : Fin k → ℤ}
    (hb : Bornology.IsBounded (relax E h)) {n₁ n₂ : Node m}
    (h₁ : n₁ ∈ branchLeaves E h (Partition.uniformThreshold E))
    (h₂ : n₂ ∈ branchLeaves E h (Partition.uniformThreshold E)) {r : ℕ} (hr : r < kernelDim E) :
    alignedWidth E h n₁ r ≤ alignedWidth E h n₂ r + kernelDim E * stepConst E := by
  refine le_of_card_filter_le (alignedWidth_anti E h n₁) (alignedWidth_anti E h n₂)
    (one_le_alignedWidth E h n₂) (fun c hc => ?_) hr
  rw [card_alignedWidth (nodeSel_length_le E h n₁) (fun j _ => maxCoord_nonneg_of_leaf h₁ j)
      (show 1 ≤ c + kernelDim E * stepConst E by omega),
    card_alignedWidth (nodeSel_length_le E h n₂) (fun j _ => maxCoord_nonneg_of_leaf h₂ j) hc]
  have := nodeCount_le_of_leaves hb h₁ h₂ (a := (c : ℚ)) (Nat.cast_nonneg c)
  push_cast at this ⊢
  exact this

theorem fieldLen_le_add {w w' A : ℕ} (hw' : 1 ≤ w') (h : w ≤ w' + A) :
    Padding.fieldLen w ≤ Padding.fieldLen w' + Padding.fieldLen (A + 1) := by
  rw [Padding.fieldLen_le_iff, pow_add]
  have h1 := Padding.le_two_pow_fieldLen w'
  have h2 := Padding.le_two_pow_fieldLen (A + 1)
  calc w ≤ w' + A := h
    _ ≤ w' * (A + 1) := by nlinarith
    _ ≤ 2 ^ Padding.fieldLen w' * 2 ^ Padding.fieldLen (A + 1) := Nat.mul_le_mul h1 h2

end Widths

/-! ## 6. Aligned slot fields -/

section Slots

open Branches TrialCost TrialRewind SlotWidths

variable {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)

/-- The constant `C_E = fieldLen (kernelDim E * stepConst E + 1)`. -/
noncomputable def alignedConst : ℕ :=
  Padding.fieldLen (kernelDim E * stepConst E + 1)

/-- **Aligned fields.** The slot fields of `SlotWidths.slotField` read in reverse on the actual
dimension of the slot (largest maximum first), then zero. -/
noncomputable def alignedField (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (r : Fin (kernelDim E)) : ℕ :=
  if _hr : r.val < (cleanSlotReadyFull E h idx).box.dim then
    compLen (cleanSlotReadyFull E h idx).box ((cleanSlotReadyFull E h idx).box.dim - 1 - r.val)
  else 0

/-- **Same sum.** Reversal on the actual dimension keeps `Σ_t slotField`. -/
theorem sum_alignedField (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    ∑ r, alignedField E h idx r = ∑ t, slotField E h idx t := by
  set B := (cleanSlotReadyFull E h idx).box
  have hD := cleanSlotReadyFull_dim_le E h idx
  unfold alignedField
  rw [sum_fin_dite_lt hD (fun j : Fin B.dim => compLen B (B.dim - 1 - j.val)),
    (sum_slotField E h idx).1, ← sum_compLen (D := B.dim) le_rfl]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  congr 1
  omega

theorem alignedField_of_emptyBox {h : Fin k → ℤ} {idx : Fin (Partition.maxBoxCount E)}
    (he : (cleanSlotReadyFull E h idx).box = Family.emptyBox m) (r : Fin (kernelDim E)) :
    alignedField E h idx r = 0 := by
  unfold alignedField; rw [he]; simp

theorem alignedField_eq_of_leafBox {h : Fin k → ℤ} {idx : Fin (Partition.maxBoxCount E)}
    {n : Node m} (hn : (cleanSlotReadyFull E h idx).box = Partition.leafBox E h n)
    (r : Fin (kernelDim E)) :
    alignedField E h idx r = Padding.fieldLen (alignedWidth E h n r) := by
  unfold alignedField alignedWidth
  rw [hn, CrossExample.leafBox_dim]
  split_ifs with hr
  · rw [CrossExample.compLen_leafBox, dite_eq_left_of_eq_true (eq_true (by omega))]
  · rfl

/-- A retained slot holds the box of a leaf of the tree. -/
theorem exists_leaf_of_mem {h : Fin k → ℤ} {idx : Fin (Partition.maxBoxCount E)}
    (hi : (cleanSlotReadyFull E h idx).box ∈ Partition.partitionBoxes E h) :
    ∃ n ∈ branchLeaves E h (Partition.uniformThreshold E),
      (cleanSlotReadyFull E h idx).box = Partition.leafBox E h n := by
  rw [Partition.partitionBoxes_eq_map_leafBox] at hi
  obtain ⟨n, hn, he⟩ := List.mem_map.1 hi
  exact ⟨n, (List.mem_filter.1 hn).1, he.symm⟩

/-- **Columnwise bounded difference.** For a bounded relaxation and two retained slots, every
aligned column differs by at most `alignedConst E`. -/
theorem alignedField_le {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    {i j : Fin (Partition.maxBoxCount E)}
    (hi : (cleanSlotReadyFull E h i).box ∈ Partition.partitionBoxes E h)
    (hj : (cleanSlotReadyFull E h j).box ∈ Partition.partitionBoxes E h)
    (r : Fin (kernelDim E)) :
    alignedField E h i r ≤ alignedField E h j r + alignedConst E := by
  obtain ⟨n₁, h₁, e₁⟩ := exists_leaf_of_mem E hi
  obtain ⟨n₂, h₂, e₂⟩ := exists_leaf_of_mem E hj
  rw [alignedField_eq_of_leafBox E e₁, alignedField_eq_of_leafBox E e₂]
  exact fieldLen_le_add (one_le_alignedWidth E h n₂ r) (alignedWidth_le hb h₁ h₂ r.isLt)

/-- Every slot is below a retained slot up to `alignedConst E` (inactive slots are zero). -/
theorem alignedField_le' {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    {i : Fin (Partition.maxBoxCount E)}
    (hi : (cleanSlotReadyFull E h i).box ∈ Partition.partitionBoxes E h)
    (j : Fin (Partition.maxBoxCount E)) (r : Fin (kernelDim E)) :
    alignedField E h j r ≤ alignedField E h i r + alignedConst E := by
  rcases cleanSlot_box_mem E h j with hj | hj
  · exact alignedField_le E hb hj hi r
  · rw [alignedField_of_emptyBox E hj]; exact Nat.zero_le _

/-- **Column maxima against a retained row.** `U - e_i ≤ d * C_E`, with
`U = Σ_r max_idx alignedField idx r` and `e_i = Σ_t slotField i t`. -/
theorem sum_sup_alignedField_le {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    {i : Fin (Partition.maxBoxCount E)}
    (hi : (cleanSlotReadyFull E h i).box ∈ Partition.partitionBoxes E h) :
    ∑ r, Finset.univ.sup (fun idx => alignedField E h idx r) ≤
      ∑ t, slotField E h i t + kernelDim E * alignedConst E := by
  calc ∑ r, Finset.univ.sup (fun idx => alignedField E h idx r)
      ≤ ∑ r : Fin (kernelDim E), (alignedField E h i r + alignedConst E) :=
        Finset.sum_le_sum fun r _ => Finset.sup_le fun j _ => alignedField_le' E hb hi j r
    _ = ∑ t, slotField E h i t + kernelDim E * alignedConst E := by
        rw [Finset.sum_add_distrib, sum_alignedField, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]

end Slots

/-! ## 7. Example: the two leaves of `SlotWidths.CrossExample` -/

section Example

open Branches SlotWidths.CrossExample

/-- In selection order the leaves `x₂ = 0`, `x₂ = 1` have widths `(p + 1, q)` and `(p, q + 1)`;
largest first they become `(q, p + 1)` and `(q + 1, p)`, then `1`. -/
theorem cross_alignedWidth {p q : ℕ} (hp : 3 ≤ p) (hq : p + 1 < q) :
    (alignedWidth crossMat (crossRhs p q) (child 0) 0 = q ∧
      alignedWidth crossMat (crossRhs p q) (child 0) 1 = p + 1 ∧
      alignedWidth crossMat (crossRhs p q) (child 0) 2 = 1) ∧
    (alignedWidth crossMat (crossRhs p q) (child 1) 0 = q + 1 ∧
      alignedWidth crossMat (crossRhs p q) (child 1) 1 = p ∧
      alignedWidth crossMat (crossRhs p q) (child 1) 2 = 1) := by
  have hp' : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (p : ℚ) + 1 < q := by exact_mod_cast hq
  have hq1 : ((q : ℚ) - 1) = ((q - 1 : ℕ) : ℚ) := by rw [Nat.cast_sub (by omega)]; simp
  have hp1 : ((p : ℚ) - 1) = ((p - 1 : ℕ) : ℚ) := by rw [Nat.cast_sub (by omega)]; simp
  have hs0 : nodeSel crossMat (crossRhs p q) (child 0) = [0, 1] := by
    unfold nodeSel Partition.leafOrder
    rw [maxCoord_child0 (by omega) (by omega), order_child0 _ _ (by linarith) (by linarith)]
    exact select_child _ _ (Or.inl rfl)
  have hs1 : nodeSel crossMat (crossRhs p q) (child 1) = [0, 1] := by
    unfold nodeSel Partition.leafOrder
    rw [maxCoord_child1 (by omega) (by omega), order_child1 _ _ (by linarith) (by linarith)]
    exact select_child _ _ (Or.inr rfl)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [alignedWidth_of_lt (by rw [hs0]; simp)]
    simp only [hs0, maxCoord_child0 (show 1 ≤ p by omega) (show 1 ≤ q by omega)]
    simp [hq1, Nat.sub_add_cancel (show 1 ≤ q by omega)]
  · rw [alignedWidth_of_lt (by rw [hs0]; simp)]
    simp only [hs0, maxCoord_child0 (show 1 ≤ p by omega) (show 1 ≤ q by omega)]
    simp
  · exact alignedWidth_of_ge (by rw [hs0]; simp)
  · rw [alignedWidth_of_lt (by rw [hs1]; simp)]
    simp only [hs1, maxCoord_child1 (show 1 ≤ p by omega) (show 1 ≤ q by omega)]
    simp
  · rw [alignedWidth_of_lt (by rw [hs1]; simp)]
    simp only [hs1, maxCoord_child1 (show 1 ≤ p by omega) (show 1 ≤ q by omega)]
    simp [hp1, Nat.sub_add_cancel (show 1 ≤ p by omega)]
  · exact alignedWidth_of_ge (by rw [hs1]; simp)

end Example

end LinearFiber.AlignedWidths
