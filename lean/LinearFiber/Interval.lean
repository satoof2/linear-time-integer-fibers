module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counting a residue class in a real interval

For a positive modulus `D`, a residue `r` and a closed real interval `[a, b]`, the integers of
`[a, b]` congruent to `r` modulo `D` are exactly `r + D * k` for `k` between
`⌈(a - r) / D⌉` and `⌊(b - r) / D⌋`. Their number is therefore given by a floor and a ceiling
(`card_residuesIn`). For an interval `[a, a + ℓ]` it lies between `⌊ℓ / D⌋₊` and `⌊ℓ / D⌋₊ + 1`
(`floor_le_card_residuesIn`, `card_residuesIn_le`), and the first `⌊ℓ / D⌋₊` elements are
`r + D * (⌈(a - r) / D⌉ + k)` (`residue_witness_mem`). Both endpoints of the interval are counted.
-/

@[expose] public section

namespace LinearFiber

/-- The integers of the closed real interval `[a, b]` that are congruent to `r` modulo `D`. -/
noncomputable def residuesIn (D r : ℤ) (a b : ℝ) : Finset ℤ :=
  (Finset.Icc ⌈a⌉ ⌊b⌋).filter (fun x => x ≡ r [ZMOD D])

theorem mem_residuesIn {D r : ℤ} {a b : ℝ} {x : ℤ} :
    x ∈ residuesIn D r a b ↔ a ≤ x ∧ (x : ℝ) ≤ b ∧ x ≡ r [ZMOD D] := by
  simp [residuesIn, Int.ceil_le, Int.le_floor, and_assoc]

/-- `r + D * k` lies in `[a, b]` exactly when `k` lies between the rescaled endpoints. -/
theorem mem_Icc_shift_iff {D : ℤ} (hD : 0 < D) (r k : ℤ) (a b : ℝ) :
    (a ≤ ((r + D * k : ℤ) : ℝ) ∧ ((r + D * k : ℤ) : ℝ) ≤ b) ↔
      (⌈(a - r) / D⌉ ≤ k ∧ k ≤ ⌊(b - r) / D⌋) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [Int.ceil_le, Int.le_floor, div_le_iff₀ hD', le_div_iff₀ hD']
  push_cast
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The residue class in `[a, b]` is the image of an integer interval under `k ↦ r + D * k`. -/
theorem residuesIn_eq_map {D : ℤ} (hD : 0 < D) (r : ℤ) (a b : ℝ) :
    residuesIn D r a b =
      (Finset.Icc ⌈(a - r) / D⌉ ⌊(b - r) / D⌋).map
        ⟨fun k => r + D * k, fun k₁ k₂ h => by
          simpa [hD.ne'] using (add_left_cancel h : D * k₁ = D * k₂)⟩ := by
  ext x
  simp only [Finset.mem_map, Finset.mem_Icc]
  constructor
  · intro hx
    obtain ⟨ha, hb, hr⟩ := mem_residuesIn.mp hx
    obtain ⟨k, hk⟩ := hr.symm.dvd
    have hxk : x = r + D * k := by linarith
    subst hxk
    exact ⟨k, (mem_Icc_shift_iff hD r k a b).mp ⟨ha, hb⟩, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨ha, hb⟩ := (mem_Icc_shift_iff hD r k a b).mpr hk
    exact mem_residuesIn.mpr ⟨ha, hb, Int.modEq_iff_dvd.mpr ⟨-k, by change r - (r + D * k) = D * -k; ring⟩⟩

/-- Exact count of a residue class in a closed real interval, by a floor and a ceiling. -/
theorem card_residuesIn {D : ℤ} (hD : 0 < D) (r : ℤ) (a b : ℝ) :
    (residuesIn D r a b).card = (⌊(b - r) / D⌋ + 1 - ⌈(a - r) / D⌉).toNat := by
  rw [residuesIn_eq_map hD, Finset.card_map, Int.card_Icc]

/-- The floor-and-ceiling inequality behind the interval count. -/
theorem ceil_add_floor_le_floor_add_add_one (v u : ℝ) : ⌈v⌉ + ⌊u⌋ ≤ ⌊v + u⌋ + 1 := by
  have h₁ : ⌈v⌉ ≤ ⌊v⌋ + 1 := Int.ceil_le_floor_add_one v
  have h₂ : ⌊v⌋ + ⌊u⌋ ≤ ⌊v + u⌋ := Int.le_floor_add v u
  omega

/-- The rescaled endpoints of `[a, a + ℓ]`. -/
theorem sub_div_add (D r : ℤ) (a ℓ : ℝ) : (a + ℓ - r) / D = (a - r) / D + ℓ / D := by
  ring

/-- **Interval count.** For a positive modulus `D`, every real interval `[a, a + ℓ]` contains
at least `⌊ℓ / D⌋₊` integers congruent to `r` modulo `D`. No sign condition on `ℓ` is needed,
since `⌊ℓ / D⌋₊ = 0` for `ℓ < 0`. -/
theorem floor_le_card_residuesIn {D : ℤ} (hD : 0 < D) (r : ℤ) (a ℓ : ℝ) :
    ⌊ℓ / D⌋₊ ≤ (residuesIn D r a (a + ℓ)).card := by
  rw [card_residuesIn hD, sub_div_add, ← Int.floor_toNat]
  apply Int.toNat_le_toNat
  have := ceil_add_floor_le_floor_add_add_one ((a - r) / D) (ℓ / D)
  omega

/-- The same bound with the integer floor, as in the statement `⌊ℓ / D⌋ ≤ #`. -/
theorem intFloor_le_card_residuesIn {D : ℤ} (hD : 0 < D) (r : ℤ) (a ℓ : ℝ) :
    ⌊ℓ / D⌋ ≤ ((residuesIn D r a (a + ℓ)).card : ℤ) := by
  have h := floor_le_card_residuesIn hD r a ℓ
  have h' : ⌊ℓ / D⌋ ≤ (⌊ℓ / D⌋₊ : ℤ) := by
    rw [← Int.floor_toNat]; exact Int.self_le_toNat _
  omega

/-- The explicit elements: `r + D * (⌈(a - r) / D⌉ + k)` for `k < ⌊ℓ / D⌋₊` lie in the class
counted in `[a, a + ℓ]`. -/
theorem residue_witness_mem {D : ℤ} (hD : 0 < D) (r : ℤ) (a ℓ : ℝ) {k : ℕ}
    (hk : k < ⌊ℓ / D⌋₊) :
    r + D * (⌈(a - r) / D⌉ + k) ∈ residuesIn D r a (a + ℓ) := by
  rw [residuesIn_eq_map hD]
  refine Finset.mem_map.mpr ⟨⌈(a - r) / D⌉ + k, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, rfl⟩
  rw [sub_div_add]
  have h₁ := ceil_add_floor_le_floor_add_add_one ((a - r) / D) (ℓ / D)
  have h₂ : (k : ℤ) + 1 ≤ ⌊ℓ / D⌋ := by
    have : (k : ℤ) < ((⌊ℓ / D⌋₊ : ℕ) : ℤ) := by exact_mod_cast hk
    rw [← Int.floor_toNat] at this
    omega
  omega

/-- The witnesses are pairwise distinct. -/
theorem residue_witness_injective {D : ℤ} (hD : 0 < D) (r : ℤ) (a : ℝ) :
    Function.Injective (fun k : ℕ => r + D * (⌈(a - r) / D⌉ + k)) := by
  intro k₁ k₂ h
  have : D * (⌈(a - r) / D⌉ + k₁) = D * (⌈(a - r) / D⌉ + k₂) := add_left_cancel h
  have := mul_left_cancel₀ hD.ne' this
  omega

/-- The count exceeds the lower bound by at most one. -/
theorem card_residuesIn_le {D : ℤ} (hD : 0 < D) (r : ℤ) (a ℓ : ℝ) :
    (residuesIn D r a (a + ℓ)).card ≤ ⌊ℓ / D⌋₊ + 1 := by
  rw [card_residuesIn hD, sub_div_add, ← Int.floor_toNat]
  have h : ⌊(a - r) / D + ℓ / D⌋ ≤ ⌈(a - r) / D⌉ + ⌊ℓ / D⌋ := by
    rw [Int.floor_le_iff]
    push_cast
    linarith [Int.le_ceil ((a - r) / D), Int.lt_floor_add_one (ℓ / D)]
  omega

/-! ### Boundary checks

Both endpoints are counted; the lower bound `⌊ℓ / D⌋₊` and the upper bound `⌊ℓ / D⌋₊ + 1` are
both attained; moving an endpoint off the class removes it. -/

section Examples

-- `[0, 3]`, `D = 3`, `r = 0`: both endpoints `0` and `3` lie in the class; count `2 = ⌊3/3⌋₊ + 1`.
example : (0 : ℤ) ∈ residuesIn 3 0 0 3 ∧ (3 : ℤ) ∈ residuesIn 3 0 0 3 := by
  norm_num [mem_residuesIn, Int.ModEq]
example : (residuesIn 3 0 0 3).card = 2 := by
  rw [card_residuesIn (by norm_num)]; norm_num

-- `[0, 3]`, `D = 3`, `r = 1`: only `1`; count `1 = ⌊3/3⌋₊`, the lower bound is attained.
example : (residuesIn 3 1 0 3).card = 1 := by
  rw [card_residuesIn (by norm_num)]; norm_num

-- `[0, 3 - 1/10]`, `D = 3`, `r = 0`: the right endpoint `3` is no longer counted.
example : (residuesIn 3 0 0 (3 - 1 / 10)).card = 1 := by
  rw [card_residuesIn (by norm_num)]; norm_num

-- Non-integer endpoints `[1/2, 7/2]`, `D = 3`, `r = 1`: only `1`; count `1 = ⌊3/3⌋₊`.
example : (residuesIn 3 1 (1 / 2) (1 / 2 + 3)).card = 1 := by
  rw [card_residuesIn (by norm_num)]; norm_num

-- A single point `[2, 2]` in the class `2 mod 5`: count `1`, bound `⌊0/5⌋₊ = 0`.
example : (residuesIn 5 2 2 (2 + 0)).card = 1 := by
  rw [card_residuesIn (by norm_num)]; norm_num

-- `ℓ < D`: `[1/2, 5/2]`, `D = 3`, `r = 0` contains no multiple of `3`; bound `⌊2/3⌋₊ = 0`.
example : (residuesIn 3 0 (1 / 2) (1 / 2 + 2)).card = 0 := by
  rw [card_residuesIn (by norm_num)]; norm_num

-- `ℓ < 0`: the interval is empty and the bound is `0`.
example : (residuesIn 3 0 1 (1 + -2)).card = 0 ∧ ⌊(-2 : ℝ) / (3 : ℤ)⌋₊ = 0 := by
  rw [card_residuesIn (by norm_num)]; norm_num

-- `D = 1` counts all integers: `[1/2, 1/2 + 4]` contains `1, 2, 3, 4`, bound `⌊4⌋₊ = 4`.
example : (residuesIn 1 0 (1 / 2) (1 / 2 + 4)).card = 4 := by
  rw [card_residuesIn (by norm_num)]; norm_num

end Examples

end LinearFiber
