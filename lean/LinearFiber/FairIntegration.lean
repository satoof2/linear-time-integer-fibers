module

public import LinearFiber.Fair
public import LinearFiber.Presburger

/-!
# Fair-bit integration for the three main theorems

Integration of the bit-operation realization of Procedure 4 (`Fair.Tape.machT`) into the three
main theorems:

* **Fixed integer matrix** (`fairMainExec`, `fairMain_spec`): on a trivial cone the deterministic
  phase is `Bounded.stdProg A` leaving `Bounded.stdOut A b` (`fairMainExec_runs`), and the random
  phase runs `Fair.Tape.machT` over the prepared boxes `stdFairBoxes A b` reading `Bounded.stdOut A b`;
  on a nontrivial cone it is `Main.coneExec A`. The same execution satisfies `FiberStatement` and
  `FairBitSpec`.
* **Fixed linear constraints** (`fairSignedExec`, `fairSigned_spec`): the deterministic phase is
  the same sum of branch program runs as `Signed.signedExec A H` (`Signed.branch_runs`), and the
  random phase runs `Fair.Tape.machT` over the concatenated prepared boxes of all trivial-cone
  branches with outputs relabelled by `Signed.conv`. The same execution satisfies `IneqStatement`
  and `FairBitSpec`.
* **Fixed Presburger formula** (`fairPresExec`, `fairPres_spec`): quantifier elimination followed
  by the same deterministic phase as `Presburger.presExec n p φ` (`Presburger.presTime_eq`), and
  one `Fair.Tape.machT` over the concatenated prepared boxes of all accepted pieces with outputs
  relabelled by `Presburger.presOut`. The same execution satisfies `SamplerSpec` and `FairBitSpec`.

These executions are distinct from the fixed-header executions and from the baseline padded-box
executions; each proves its own classification, uniformity, almost sure termination, expected
linear bit time and `log₂ |F| + O(1)` expected fair bits on the same execution.
-/

@[expose] public section

open Matrix Set MeasureTheory
open scoped ENNReal

namespace LinearFiber.FairIntegration

open LinearFiber.Fair LinearFiber.Fair.Tape

/-! ## Generic family lemmas for `machT` -/

section Family

variable {m : ℕ}

/-- All `(prepared box, residue key)` branches of a list of prepared boxes. -/
noncomputable def pairsOf (Xs : List (FairBox m)) : List (Pair m) :=
  Xs.flatMap fun X => (Normalize.keys X.affine).attach.toList.map fun κ => ⟨X, κ⟩

theorem rowsOf_pairsOf (Xs : List (FairBox m)) :
    rowsOf (pairsOf Xs) = normCode (Xs.map FairBox.affine) := by
  unfold rowsOf pairsOf normCode
  rw [List.map_flatMap, List.flatMap_map]
  congr 1
  funext X
  rw [List.map_map]
  rfl

theorem mem_pairsOf {Xs : List (FairBox m)} {p : Pair m} (hp : p ∈ pairsOf Xs) :
    p.1 ∈ Xs := by
  simp only [pairsOf, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨X, hX, κ, -, rfl⟩ := hp
  exact hX

theorem boxLen_rect_le (X : FairBox m) (κ : Normalize.Key X.affine) :
    Padding.boxLen (Normalize.rect X.affine κ) ≤ X.d * X.cs.length := by
  unfold Padding.boxLen
  have hle : ∀ j : Fin X.d, Padding.fieldLen (Normalize.side X.affine κ j) ≤ X.cs.length := by
    intro j
    unfold Padding.fieldLen Normalize.side
    rw [Nat.add_sub_cancel]
    have hW : (X.B.width j : ℤ) < 2 ^ (X.cs.length - 1) := X.fit.1 j
    have hW' : X.B.width j < 2 ^ (X.cs.length - 1) := by exact_mod_cast hW
    have hdiv : (X.B.width j - 1 - κ.val j) / X.F.den < 2 ^ (X.cs.length - 1) :=
      ((Nat.div_le_self _ _).trans (by omega)).trans_lt hW'
    exact (Nat.size_le.2 hdiv).trans (Nat.sub_le _ _)
  calc ∑ j : Fin X.d, Padding.fieldLen (Normalize.side X.affine κ j)
      ≤ ∑ _j : Fin X.d, X.cs.length := Finset.sum_le_sum fun j _ => hle j
    _ = X.d * X.cs.length := by simp

theorem payloadLen_le {α : Type*} {bs : List (Box α)} {L : ℕ}
    (h : ∀ B ∈ bs, Padding.boxLen B ≤ L) : Padding.payloadLen bs ≤ L := by
  induction bs with
  | nil => simp [Padding.payloadLen]
  | cons B bs ih =>
    simp only [Padding.payloadLen, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h B (by simp)) (ih fun B' hB' => h B' (by simp [hB']))

theorem len_rowsOf_pairsOf_le (Xs : List (FairBox m)) {s K d₀ L : ℕ}
    (hlen : Xs.length ≤ s) (hden : ∀ X ∈ Xs, X.affine.den ^ X.affine.dim ≤ K)
    (hdim : ∀ X ∈ Xs, X.affine.dim ≤ d₀) (htape : ∀ X ∈ Xs, X.cs.length ≤ L) :
    len (rowsOf (pairsOf Xs)) ≤ s * K + d₀ * L := by
  rw [rowsOf_pairsOf, len_normCode]
  unfold Padding.wordLen
  have hcnt : (Normalize.boxes (Xs.map FairBox.affine)).length ≤ s * K := by
    refine (Normalize.count (fun P hP => ?_)).trans
      (Nat.mul_le_mul_right _ (by simpa using hlen))
    obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hP
    exact hden X hX
  have hh : Padding.headerLen (Normalize.boxes (Xs.map FairBox.affine)) ≤ s * K :=
    (fieldLen_le_self _).trans hcnt
  have hp : Padding.payloadLen (Normalize.boxes (Xs.map FairBox.affine)) ≤ d₀ * L := by
    refine payloadLen_le fun B hB => ?_
    simp only [Normalize.boxes, Normalize.parts, List.mem_flatMap, List.mem_map] at hB
    obtain ⟨_, ⟨X, hX, rfl⟩, κ, -, rfl⟩ := hB
    exact (boxLen_rect_le X κ).trans (Nat.mul_le_mul (hdim X hX) (htape X hX))
  omega

/-- Every value returned by `Padding.decode` lies in the image of some box of the list. -/
theorem mem_biUnion_of_decode {α : Type*} {bs : List (Box α)} {u : List Bool} {y : α}
    (h : Padding.decode bs u = some y) : y ∈ ⋃ B ∈ bs, B.image := by
  unfold Padding.decode at h
  cases hget : bs[Padding.ofBits (List.take (Padding.headerLen bs) u)]? with
  | none => simp [hget] at h
  | some B =>
    simp only [hget] at h
    unfold Padding.decodeBox at h
    split_ifs at h with h1
    cases h
    exact Set.mem_iUnion₂.2 ⟨B, List.mem_of_getElem? hget,
      Box.mem_image.2 ⟨_, ⟨Box.mem_tuples.2 fun j => h1.2.1 j, h1.2.2⟩, rfl⟩⟩

theorem mem_of_machT_result {Xs : List (FairBox m)} {U : Set (Fin m → ℕ)}
    (hrep : Box.Represents ((Xs.map FairBox.affine).map AffineBox.toBox) U)
    {ω : ℕ → Bool} {y : Fin m → ℕ} (h : (machT (pairsOf Xs)).result ω = some y) : y ∈ U := by
  have h1 : machResult (rowsOf (pairsOf Xs)) ω = some y := by
    rw [← (machT_spec (pairsOf Xs) ω).2]; exact h
  rw [← decode_rearr] at h1
  have hrep' : Box.Represents ((rowsOf (pairsOf Xs)).map RowBox.box) U := by
    rw [rowsOf_pairsOf, map_box_normCode]; exact Normalize.represents hrep
  have hsplit := represents_split (rowsOf (pairsOf Xs)) hrep'
  rw [hsplit.cover]
  exact mem_biUnion_of_decode h1

theorem mem_of_machT_output {Xs : List (FairBox m)} {U : Set (Fin m → ℕ)}
    (hrep : Box.Represents ((Xs.map FairBox.affine).map AffineBox.toBox) U)
    {ω : ℕ → Bool} {y : Fin m → ℕ} (h : (machT (pairsOf Xs)).output ω = some y) : y ∈ U := by
  unfold Trial.output at h
  split_ifs at h with hex
  exact mem_of_machT_result hrep h

/-- Composing a uniform trial whose outputs always lie in `U` with a map injective on `U` gives a
uniform output on `f '' U`. -/
theorem uniformOutput_mapTrial {α β : Type*} {T : Trial α} {U : Set α} {f : α → β}
    (hu : UniformOutput fairBits T.output U) (hf : Set.InjOn f U)
    (hmem : ∀ ω y, T.output ω = some y → y ∈ U) :
    UniformOutput fairBits (Signed.mapTrial T f).output (f '' U) := by
  intro x
  by_cases hx : x ∈ f '' U
  · obtain ⟨u, huU, rfl⟩ := hx
    have hpre : (Signed.mapTrial T f).output ⁻¹' {some (f u)} = T.output ⁻¹' {some u} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Signed.mapTrial_output]
      constructor
      · intro h
        cases hT : T.output ω with
        | none => simp [hT] at h
        | some y =>
          simp only [hT, Option.map_some, Option.some.injEq] at h
          rw [hf (hmem ω y hT) huU h]
      · intro h
        rw [h]; rfl
    have hu_mem : f u ∈ f '' U := ⟨u, huU, rfl⟩
    rw [hpre, hu u, ite_eq_left huU, ite_eq_left hu_mem, hf.ncard_image]
  · have hpre : (Signed.mapTrial T f).output ⁻¹' {some x} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Signed.mapTrial_output,
        Set.mem_empty_iff_false, iff_false]
      intro h
      cases hT : T.output ω with
      | none => simp [hT] at h
      | some y =>
        simp only [hT, Option.map_some, Option.some.injEq] at h
        exact hx ⟨y, hmem ω y hT, h⟩
    rw [hpre, measure_empty, ite_eq_right hx]

/-- The fair-bit merged execution: answers `infinite` when `inf` holds, `empty` when `Xs` is
empty, and otherwise restarts `Fair.Tape.machT (pairsOf Xs)` with outputs relabelled by `f`. -/
noncomputable def fairMergedExec {N : ℕ} {α : Type*} (f : (Fin N → ℕ) → α) (inf : Bool)
    (cost : ℕ) (Xs : List (FairBox N)) : Execution α :=
  if inf then
    { decision := .infinite
      decideCost := cost
      sample := fun _ => none
      sampleCost := fun _ => 0
      bitsRead := fun _ => 0 }
  else if Xs.isEmpty then
    { decision := .empty
      decideCost := cost
      sample := fun _ => none
      sampleCost := fun _ => 0
      bitsRead := fun _ => 0 }
  else
    Execution.ofTrial .finite cost (Signed.mapTrial (machT (pairsOf Xs)) f)

section MergedLemmas

variable {N : ℕ} {α : Type*} (f : (Fin N → ℕ) → α) (cost : ℕ) (Xs : List (FairBox N))

@[simp] theorem fairMergedExec_decideCost (inf : Bool) :
    (fairMergedExec f inf cost Xs).decideCost = cost := by
  unfold fairMergedExec
  split_ifs <;> rfl

theorem fairMergedExec_true_random (ω : ℕ → Bool) :
    (fairMergedExec f true cost Xs).sample ω = none ∧
      (fairMergedExec f true cost Xs).sampleCost ω = 0 ∧
      (fairMergedExec f true cost Xs).bitsRead ω = 0 := ⟨rfl, rfl, rfl⟩

theorem fairMergedExec_false_nil (ω : ℕ → Bool) :
    (fairMergedExec f false cost []).sample ω = none ∧
      (fairMergedExec f false cost []).sampleCost ω = 0 ∧
      (fairMergedExec f false cost []).bitsRead ω = 0 := ⟨rfl, rfl, rfl⟩

theorem fairMergedExec_false_of_ne_nil (hne : Xs ≠ []) :
    fairMergedExec f false cost Xs =
      Execution.ofTrial .finite cost (Signed.mapTrial (machT (pairsOf Xs)) f) := by
  cases Xs with
  | nil => exact absurd rfl hne
  | cons X Xs => rfl

theorem fairMergedExec_false_decision_eq_finite_iff :
    (fairMergedExec f false cost Xs).decision = .finite ↔ Xs ≠ [] := by
  cases Xs <;> simp [fairMergedExec, Execution.ofTrial]

theorem fairMergedExec_false_decision_eq_empty_iff :
    (fairMergedExec f false cost Xs).decision = .empty ↔ Xs = [] := by
  cases Xs <;> simp [fairMergedExec, Execution.ofTrial]

variable {f cost Xs}

theorem ne_nil_of_represents_fair {U : Set (Fin N → ℕ)}
    (hrep : Box.Represents ((Xs.map FairBox.affine).map AffineBox.toBox) U) (hne : U.Nonempty) :
    Xs ≠ [] := by
  rintro rfl
  exact hne.ne_empty (Box.represents_nil.1 (by simpa using hrep))

theorem fairMergedExec_classify {U : Set (Fin N → ℕ)} (hf : Set.InjOn f U) {inf : Bool}
    (hinf : inf = true → (f '' U).Infinite)
    (hrep : inf = false → Box.Represents ((Xs.map FairBox.affine).map AffineBox.toBox) U ∧
      Box.Retained ((Xs.map FairBox.affine).map AffineBox.toBox)) :
    ClassifiesAs (f '' U) (fairMergedExec f inf cost Xs).decision := by
  cases inf with
  | true => exact hinf rfl
  | false =>
    obtain ⟨h1, h2⟩ := hrep rfl
    cases Xs with
    | nil =>
      have hU : U = ∅ := Box.represents_nil.1 (by simpa using h1)
      show f '' U = ∅
      rw [hU, Set.image_empty]
    | cons X Xs =>
      have hne : U.Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hU
        have := (h1.eq_empty_iff h2).1 hU
        simp at this
      exact Signed.ClassifiesAs.image (c := .finite) ⟨h1.finite, hne⟩ hf

theorem fairMergedExec_random_of_ne_finite {inf : Bool}
    (hd : (fairMergedExec f inf cost Xs).decision ≠ .finite) (ω : ℕ → Bool) :
    (fairMergedExec f inf cost Xs).sample ω = none ∧
      (fairMergedExec f inf cost Xs).sampleCost ω = 0 ∧
      (fairMergedExec f inf cost Xs).bitsRead ω = 0 := by
  cases inf with
  | true => exact fairMergedExec_true_random f cost Xs ω
  | false =>
    have hnil : Xs = [] := by
      by_contra hne
      exact hd ((fairMergedExec_false_decision_eq_finite_iff f cost Xs).2 hne)
    rw [hnil]
    exact fairMergedExec_false_nil f cost ω

end MergedLemmas

/-- **Uniform fair-bit and expected linear-time theorem for a family of `FairBox` lists.**
Given uniform structural bounds (`s, K, d₀, M, C₀`) and linear bounds on tape lengths (`L_tape`)
and branch step counts (`A_step`), `fairMergedExec` achieves uniformity, almost sure termination,
`log₂ |f '' U| + O(1)` expected fair bits, and expected `O(len)` sampling time on the same
execution. -/
theorem fairMergedExec_refinement {N : ℕ} {α : Type*} {U : Set (Fin N → ℕ)}
    {f : (Fin N → ℕ) → α} {cost : ℕ} {Xs : List (FairBox N)}
    (hf : Set.InjOn f U)
    (hrep : Box.Represents ((Xs.map FairBox.affine).map AffineBox.toBox) U) (hU : U.Nonempty)
    {s K d₀ M c : ℕ} {C₀ : ℝ}
    (hsize : Box.SizeBound ((Xs.map FairBox.affine).map AffineBox.toBox) C₀ U)
    (hlen : Xs.length ≤ s) (hden : ∀ X ∈ Xs, X.affine.den ^ X.affine.dim ≤ K)
    (hdim : ∀ X ∈ Xs, X.affine.dim ≤ d₀) (hcoef : ∀ X ∈ Xs, coefBound X.affine ≤ M)
    (hc : (2 : ℝ) ^ (d₀ + 1) * (s * K : ℕ) * C₀ ≤ 2 ^ c)
    {L_tape A_step : ℕ}
    (htape : ∀ X ∈ Xs, X.cs.length ≤ L_tape)
    (hA : ∀ X ∈ Xs, ∀ κ : Normalize.Key X.affine,
      X.K κ * (X.cs.length + extCells X.F) ≤ A_step) :
    let E := fairMergedExec f false cost Xs
    let C : ℝ := (d₀ + N) * (2 * d₀ + M)
    UniformOutput fairBits E.sample (f '' U) ∧
      fairBits {ω | E.sample ω = none} = 0 ∧
      ∫⁻ ω, E.bitsRead ω ∂fairBits ≤
        ENNReal.ofReal (Real.logb 2 (f '' U).ncard +
          (c + 1 + ((s * K : ℕ) + 2 + 2 * d₀ * C) * 2 ^ c)) ∧
      ∫⁻ ω, E.sampleCost ω ∂fairBits ≤
        (((s * K + d₀ * L_tape + 2 + A_step : ℕ) *
          (Nat.ceil (2 * C) + 2) * 2 ^ c : ℕ) : ℝ≥0∞) := by
  intro E C
  have hC0 : 0 ≤ C := by positivity
  have hne : Xs ≠ [] := ne_nil_of_represents_fair hrep hU
  have hE : E = Execution.ofTrial .finite cost (Signed.mapTrial (machT (pairsOf Xs)) f) :=
    fairMergedExec_false_of_ne_nil f cost Xs hne
  set ps := pairsOf Xs
  set rs := rowsOf ps
  have hrs : rs = normCode (Xs.map FairBox.affine) := rowsOf_pairsOf Xs
  have hrep' : Box.Represents (rs.map RowBox.box) U := by
    rw [hrs, map_box_normCode]; exact Normalize.represents hrep
  have hmd : Box.maxDim (Normalize.boxes (Xs.map FairBox.affine)) ≤ d₀ :=
    Normalize.dimension.trans (Fair.maxDim_le fun B hB => by
      obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hB
      obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hP
      exact hdim X hX)
  have hbl : (Normalize.boxes (Xs.map FairBox.affine)).length ≤ s * K :=
    (Normalize.count fun P hP => by
      obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hP
      exact hden X hX).trans (Nat.mul_le_mul_right _ (by simpa using hlen))
  have he : (2 : ℝ) ^ (Box.maxDim (Normalize.boxes (Xs.map FairBox.affine)) + 1) *
      (Normalize.boxes (Xs.map FairBox.affine)).length * C₀ ≤ 2 ^ c := by
    refine le_trans ?_ hc
    have hC₀ : 0 ≤ C₀ := by
      obtain ⟨X, hX⟩ := List.exists_mem_of_ne_nil Xs hne
      have h1 := hsize X.affine.toBox (List.mem_map_of_mem (List.mem_map_of_mem hX))
      have h2 : (0 : ℝ) < X.affine.toBox.size := by exact_mod_cast X.affine.toBox.size_pos
      have h3 : (0 : ℝ) < U.ncard := by
        exact_mod_cast (Set.ncard_pos hrep.finite).2 hU
      nlinarith
    gcongr
    norm_num
  obtain ⟨hq, hpr⟩ := Normalize.rate hrep hU hsize he
  have hq' : len rs ≤ c + Nat.clog 2 U.ncard := by rw [hrs, len_normCode]; exact hq
  have hp : (2⁻¹ : ℝ≥0∞) ^ c ≤ (fairTrial rs).succProb := by
    rw [fairTrial_succProb rs hrep', Boundary.natCast_mul_two_inv_pow, hrs, len_normCode,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hpr
  have hd : ∀ R ∈ rs, R.box.dim ≤ d₀ := by
    intro R hR
    rw [hrs] at hR
    obtain ⟨P, hP, r, rfl⟩ := mem_normCode hR
    obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hP
    exact hdim X hX
  have hCr : ∀ R ∈ rs, Boundary.roundConst R.rows ≤ C := by
    intro R hR
    rw [hrs] at hR
    obtain ⟨P, hP, r, rfl⟩ := mem_normCode hR
    obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hP
    refine (roundConst_normRows_le X.affine).trans ?_
    have h1 : (X.affine.dim : ℝ) ≤ d₀ := by exact_mod_cast hdim X hX
    have h2 : (coefBound X.affine : ℝ) ≤ M := by exact_mod_cast hcoef X hX
    show _ ≤ ((d₀ : ℝ) + N) * (2 * d₀ + M)
    gcongr
  have hA' : ∀ p ∈ ps, p.1.K p.2 * (p.1.cs.length + extCells p.1.F) ≤ A_step := fun p hp =>
    hA p.1 (mem_pairsOf hp) p.2
  obtain ⟨m₁, m₂, m₃, m₄⟩ := machT_refinement ps hrep' hU hC0 hq' hp hd hCr hA'
  have hh : (hdrLen rs : ℝ) ≤ (s * K : ℕ) := by
    rw [hrs, hdrLen_normCode]
    exact_mod_cast (fieldLen_le_self _).trans hbl
  have hlen_rs : len rs ≤ s * K + d₀ * L_tape :=
    len_rowsOf_pairsOf_le Xs hlen hden hdim htape
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hE]
    exact uniformOutput_mapTrial m₁ hf fun ω y hy => mem_of_machT_output hrep hy
  · rw [hE]
    simpa [Execution.ofTrial, Signed.mapTrial_output] using m₂
  · rw [hE, Execution.ofTrial, Signed.mapTrial_totalUsed, hf.ncard_image]
    refine m₃.trans (ENNReal.ofReal_le_ofReal ?_)
    have : (0 : ℝ) ≤ 2 ^ c := by positivity
    nlinarith
  · rw [hE, Execution.ofTrial, Signed.mapTrial_totalCost]
    refine m₄.trans ?_
    have h1 : ((len rs + 2 + A_step : ℕ) : ℝ≥0∞) ≤
        ((s * K + d₀ * L_tape + 2 + A_step : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (by omega : len rs + 2 + A_step ≤ s * K + d₀ * L_tape + 2 + A_step)
    have h2 : ENNReal.ofReal (2 * C) + 2 ≤ ((Nat.ceil (2 * C) + 2 : ℕ) : ℝ≥0∞) := by
      have hc1 : ENNReal.ofReal (2 * C) ≤ ((Nat.ceil (2 * C) : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
      push_cast
      gcongr
    have h3 : ENNReal.ofReal ((2 : ℝ) ^ c) = ((2 ^ c : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]; push_cast; rfl
    rw [h3]
    calc ((len rs + 2 + A_step : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (2 * C) + 2) * ((2 ^ c : ℕ) : ℝ≥0∞)
        ≤ ((s * K + d₀ * L_tape + 2 + A_step : ℕ) : ℝ≥0∞) *
            ((Nat.ceil (2 * C) + 2 : ℕ) : ℝ≥0∞) * ((2 ^ c : ℕ) : ℝ≥0∞) := by gcongr
      _ = (((s * K + d₀ * L_tape + 2 + A_step : ℕ) *
            (Nat.ceil (2 * C) + 2) * 2 ^ c : ℕ) : ℝ≥0∞) := by push_cast; rfl

end Family

/-! ## Prepared `FairBox` list for the bounded standard form -/

section BoundedFair

open Prepare Bounded Arithmetic

variable {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)

/-- The prepared `FairBox` of slot `idx` with shape `(S, l)`, reading `Bounded.stdOut E h`. -/
noncomputable def fairBoxOfSlot (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (S : Finset (Fin m)) (l : List (Fin m)) (hl : ∀ i, i ∈ l) (hmem : (S, l) ∈ shapeList m) :
    FairBox m where
  w := WW E
  d := slotDim E S l
  Λ := slotLayout E idx (slotDim E S l) (slotDim_le E S hl)
  F := slotShape E S l hl
  B := slotData E h idx S l hl
  cs := stdOut E h
  enc := encodes_slot E h idx S l hl
  fit := fits_slot E h idx hmem hl

/-- The prepared `FairBox` of slot `idx`, if the slot tag names a valid shape. -/
noncomputable def slotFairBox (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    Option (FairBox m) :=
  if num (tagT E idx) (prepCells E h) ≤ 0 then none
  else
    match hp : (shapeList m)[(num (tagT E idx) (prepCells E h)).toNat - 1]? with
    | none => none
    | some (S, l) =>
      if hl : ∀ i, i ∈ l then
        some (fairBoxOfSlot E h idx S l hl (List.mem_of_getElem? hp))
      else none

/-- All prepared `FairBox` branches of `E` on right-hand side `h`, all reading `Bounded.stdOut E h`. -/
noncomputable def stdFairBoxes (h : Fin k → ℤ) : List (FairBox m) :=
  (List.finRange (Partition.maxBoxCount E)).filterMap (slotFairBox E h)

theorem slotFairBox_eq_some {h : Fin k → ℤ} {idx : Fin (Partition.maxBoxCount E)}
    {X : FairBox m} (hX : slotFairBox E h idx = some X) :
    ∃ S l hl hmem, X = fairBoxOfSlot E h idx S l hl hmem := by
  unfold slotFairBox at hX
  split_ifs at hX
  split at hX
  · simp at hX
  · rename_i S l hp
    split_ifs at hX with hl
    exact ⟨S, l, hl, List.mem_of_getElem? hp, (Option.some.inj hX).symm⟩

theorem mem_stdFairBoxes {h : Fin k → ℤ} {X : FairBox m} (hX : X ∈ stdFairBoxes E h) :
    ∃ idx S l hl hmem, X = fairBoxOfSlot E h idx S l hl hmem := by
  obtain ⟨idx, -, hidx⟩ := List.mem_filterMap.1 hX
  obtain ⟨S, l, hl, hmem, rfl⟩ := slotFairBox_eq_some E hidx
  exact ⟨idx, S, l, hl, hmem, rfl⟩

theorem stdFairBoxes_cs {h : Fin k → ℤ} {X : FairBox m} (hX : X ∈ stdFairBoxes E h) :
    X.w = WW E ∧ HEq X.cs (stdOut E h) := by
  obtain ⟨_, _, _, _, _, rfl⟩ := mem_stdFairBoxes E hX
  exact ⟨rfl, HEq.rfl⟩

theorem fairBoxOfSlot_affine (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (S : Finset (Fin m)) (l : List (Fin m)) (hl : ∀ i, i ∈ l) (hmem : (S, l) ∈ shapeList m) :
    (fairBoxOfSlot E h idx S l hl hmem).affine =
      { dim := slotDim E S l
        width := fun t => max 1 (num (widT E idx ⟨t.val, lt_of_lt_of_le t.isLt
          (slotDim_le E S hl)⟩) (prepCells E h)).toNat
        width_pos := fun _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
        den := (Order.recovery (Vertices.cmat ℚ (Branches.augMat E S)) hl).den
        den_pos := (Order.recovery (Vertices.cmat ℚ (Branches.augMat E S)) hl).den_pos
        offset := fun i => num (offT E idx i) (prepCells E h)
        linear := (Order.recovery (Vertices.cmat ℚ (Branches.augMat E S)) hl).coefNum } := by
  simp only [fairBoxOfSlot, FairBox.affine, slotShape, slotData]
  congr 1
  · funext t
    rw [num_widT_postCells]
    omega
  · funext i
    exact num_postCells_of_ne E h (offT_ne_zero E idx i) (offT_ne_widT E idx · i)

theorem slotFairBox_affine (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    (slotFairBox E h idx).map FairBox.affine = decodeSlot E (prepCells E h) idx := by
  unfold slotFairBox decodeSlot
  simp only [tagT]
  by_cases htag : num (trackIdx (Track.boxTag idx : Track k m (Branches.kernelDim E)
    (Partition.maxBoxCount E))) (prepCells E h) ≤ 0
  · simp only [htag, ↓reduceIte, Option.map_none]
  · simp only [htag, ↓reduceIte]
    split
    · rename_i hp
      simp only [hp, Option.map_none]
    · rename_i S l hp
      simp only [hp]
      split_ifs with hl
      · simp only [Option.map_some]
        rw [fairBoxOfSlot_affine]
        rfl
      · rfl

theorem stdFairBoxes_map_affine (h : Fin k → ℤ) :
    (stdFairBoxes E h).map FairBox.affine = Partition.partitionAffineBoxes E h := by
  unfold stdFairBoxes
  rw [List.map_filterMap, ← decodeBoxes_prepCells, decodeBoxes]
  exact List.filterMap_congr fun idx _ => slotFairBox_affine E h idx

theorem stdFairBoxes_map_toBox (h : Fin k → ℤ) :
    ((stdFairBoxes E h).map FairBox.affine).map AffineBox.toBox = Partition.partitionBoxes E h := by
  rw [stdFairBoxes_map_affine]; rfl

theorem stdFairBoxes_length_le (h : Fin k → ℤ) :
    (stdFairBoxes E h).length ≤ Partition.maxBoxCount E := by
  unfold stdFairBoxes
  exact (List.length_filterMap_le _ _).trans (by simp)

/-- Tape length factor of `stdFairBoxes E`. -/
noncomputable def stdTapeConst : ℕ := 1 + headroom E + (slotMargin E + 1)

theorem stdTapeConst_pos : 1 ≤ stdTapeConst E := by unfold stdTapeConst; omega

theorem stdFairBoxes_cs_length_le (h : Fin k → ℤ) {X : FairBox m} (hX : X ∈ stdFairBoxes E h) :
    X.cs.length ≤ stdTapeConst E * inputLen h := by
  obtain ⟨_, _, _, _, _, rfl⟩ := mem_stdFairBoxes E hX
  show (stdOut E h).length ≤ _
  rw [length_stdOut]
  have h1 := one_le_inputLen h
  unfold stdTapeConst
  nlinarith

/-- Step-per-cell constant of a layout, shape, and residue key tuple. -/
noncomputable def KVal {w d : ℕ} [NeZero w] (Λ : TrialCost.Layout w d m)
    (F : TrialCost.Shape d m) (κ : Fin d → ℕ) : ℕ :=
  prepAllK Λ F κ + (testK Λ F κ + roundK Λ F κ + 9) +
    phaseCK Λ F κ + (4 * w + (2 * (extCells F * w + w) + 3))

/-- Maximum of `KVal` over all residue tuples `κ : Fin d → Fin F.den`. -/
noncomputable def maxKOn {w d : ℕ} [NeZero w] (Λ : TrialCost.Layout w d m)
    (F : TrialCost.Shape d m) : ℕ :=
  Finset.univ.sup fun r : Fin d → Fin F.den => KVal Λ F (fun j => (r j).val)

theorem fairBox_K_le_maxKOn {X : FairBox m} (κ : Normalize.Key X.affine) :
    X.K κ ≤ maxKOn X.Λ X.F := by
  let r : Fin X.d → Fin X.F.den := fun j =>
    ⟨κ.val j, Residue.lt_of_mem_residues (Finset.mem_filter.1 κ.property).1 j⟩
  have hval : (fun j => (r j).val) = κ.val := rfl
  show KVal X.Λ X.F κ.val ≤ _
  rw [← hval]
  exact Finset.le_sup (f := fun r : Fin X.d → Fin X.F.den => KVal X.Λ X.F (fun j => (r j).val))
    (Finset.mem_univ r)

/-- Step bound for a fixed slot and valid shape. -/
noncomputable def slotKBound (idx : Fin (Partition.maxBoxCount E))
    (S : Finset (Fin m)) (l : List (Fin m)) (hl : ∀ i, i ∈ l) : ℕ :=
  maxKOn (w := WW E) (d := slotDim E S l)
    (slotLayout E idx (slotDim E S l) (slotDim_le E S hl))
    (slotShape E S l hl)

/-- Uniform bound on `FairBox.K` over all slots and valid shapes of `E`. -/
noncomputable def fairKConst : ℕ :=
  ((List.finRange (Partition.maxBoxCount E)).map fun idx =>
    ((shapeList m).map fun p =>
      if hl : ∀ i, i ∈ p.2 then slotKBound E idx p.1 p.2 hl else 0).foldr max 0).foldr max 0

/-- Uniform bound on `extCells` over all valid shapes of `E`. -/
noncomputable def fairExtConst : ℕ :=
  ((shapeList m).map fun p =>
    if hl : ∀ i, i ∈ p.2 then extCells (slotShape E p.1 p.2 hl) else 0).foldr max 0

/-- Uniform per-input-bit step constant for a branch of `stdFairBoxes E h`. -/
noncomputable def fairBranchConst : ℕ :=
  fairKConst E * (stdTapeConst E + fairExtConst E)

theorem stdFairBoxes_K_le {h : Fin k → ℤ} {X : FairBox m} (hX : X ∈ stdFairBoxes E h)
    (κ : Normalize.Key X.affine) : X.K κ ≤ fairKConst E := by
  obtain ⟨idx, S, l, hl, hmem, rfl⟩ := mem_stdFairBoxes E hX
  refine (fairBox_K_le_maxKOn κ).trans ?_
  have h1 : slotKBound E idx S l hl ≤
      ((shapeList m).map fun p =>
        if hl : ∀ i, i ∈ p.2 then slotKBound E idx p.1 p.2 hl else 0).foldr max 0 :=
    le_foldr_max_of_mem (List.mem_map.2 ⟨(S, l), hmem, by simp [hl]⟩)
  exact h1.trans (le_foldr_max_of_mem (List.mem_map.2 ⟨idx, List.mem_finRange idx, rfl⟩))

theorem stdFairBoxes_extCells_le {h : Fin k → ℤ} {X : FairBox m} (hX : X ∈ stdFairBoxes E h) :
    extCells X.F ≤ fairExtConst E := by
  obtain ⟨_, S, l, hl, hmem, rfl⟩ := mem_stdFairBoxes E hX
  show extCells (slotShape E S l hl) ≤ fairExtConst E
  exact le_foldr_max_of_mem (List.mem_map.2 ⟨(S, l), hmem, by simp [hl]⟩)

theorem stdFairBoxes_branch_le (h : Fin k → ℤ) {X : FairBox m} (hX : X ∈ stdFairBoxes E h)
    (κ : Normalize.Key X.affine) :
    X.K κ * (X.cs.length + extCells X.F) ≤ fairBranchConst E * inputLen h := by
  have h1 := stdFairBoxes_K_le E hX κ
  have h2 := stdFairBoxes_cs_length_le E h hX
  have h3 := stdFairBoxes_extCells_le E hX
  have hL := one_le_inputLen h
  have h4 : X.cs.length + extCells X.F ≤ (stdTapeConst E + fairExtConst E) * inputLen h := by
    have : fairExtConst E ≤ fairExtConst E * inputLen h := Nat.le_mul_of_pos_right _ hL
    rw [Nat.add_mul]
    omega
  calc X.K κ * (X.cs.length + extCells X.F)
      ≤ fairKConst E * ((stdTapeConst E + fairExtConst E) * inputLen h) :=
        Nat.mul_le_mul h1 h4
    _ = fairBranchConst E * inputLen h := by unfold fairBranchConst; ring

theorem stdFairBoxes_dim_le {h : Fin k → ℤ} {X : FairBox m} (hX : X ∈ stdFairBoxes E h) :
    X.affine.dim ≤ Branches.kernelDim E := by
  have hmem : X.affine ∈ Partition.partitionAffineBoxes E h := by
    rw [← stdFairBoxes_map_affine]; exact List.mem_map_of_mem hX
  obtain ⟨n, hn⟩ := mem_partitionAffineBoxes E hmem
  rw [hn]
  exact Partition.leafBox_dim_le E h n

theorem stdFairBoxes_den_le {h : Fin k → ℤ} {X : FairBox m} (hX : X ∈ stdFairBoxes E h) :
    X.affine.den ^ X.affine.dim ≤ Partition.uniformDen E ^ Branches.kernelDim E := by
  have hmem : X.affine ∈ Partition.partitionAffineBoxes E h := by
    rw [← stdFairBoxes_map_affine]; exact List.mem_map_of_mem hX
  obtain ⟨n, hn⟩ := mem_partitionAffineBoxes E hmem
  rw [hn]
  exact (Nat.pow_le_pow_left (leafAffineBox_den_le E h n) _).trans
    (Nat.pow_le_pow_right (Partition.uniformDen_pos E) (Partition.leafBox_dim_le E h n))

theorem stdFairBoxes_coefBound_le {h : Fin k → ℤ} {X : FairBox m} (hX : X ∈ stdFairBoxes E h) :
    coefBound X.affine ≤ partitionCoefBound E := by
  have hmem : X.affine ∈ Partition.partitionAffineBoxes E h := by
    rw [← stdFairBoxes_map_affine]; exact List.mem_map_of_mem hX
  obtain ⟨n, hn⟩ := mem_partitionAffineBoxes E hmem
  rw [hn]
  exact leafAffineBox_coefBound_le E h n

end BoundedFair

/-! ## Theorem 1: Fixed integer matrix (`results:main` + `results:fair`) -/

section FairMain

open Bounded Main

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)

/-- **The fair-bit algorithm for a fixed integer matrix `A`.**
On a trivial cone it runs the deterministic preparation `Bounded.stdProg A` (leaving `stdOut A b`)
and restarts `Fair.Tape.machT` on `stdFairBoxes A b`; on a nontrivial cone it runs `Main.coneExec A`. -/
noncomputable def fairMainExec (b : Fin k → ℤ) : Execution (Fin m → ℕ) :=
  if Cone.fiberTrivial A then
    fairMergedExec id false (stdTime A b) (stdFairBoxes A b)
  else
    coneExec A b

variable {A}

theorem fairMainExec_of_trivial (hc : Cone.fiberTrivial A = true) (b : Fin k → ℤ) :
    fairMainExec A b = fairMergedExec id false (stdTime A b) (stdFairBoxes A b) := by
  simp [fairMainExec, hc]

theorem fairMainExec_of_nontrivial (hc : Cone.fiberTrivial A = false) (b : Fin k → ℤ) :
    fairMainExec A b = coneExec A b := by
  simp [fairMainExec, hc]

theorem fairMainExec_classify (b : Fin k → ℤ) :
    ClassifiesAs (fiber A b) (fairMainExec A b).decision := by
  cases hc : Cone.fiberTrivial A
  · rw [fairMainExec_of_nontrivial hc]
    exact coneExec_classify hc b
  · rw [fairMainExec_of_trivial hc]
    have hb := Cone.isBounded_relax (b := b) hc
    have hrep : Box.Represents (((stdFairBoxes A b).map FairBox.affine).map AffineBox.toBox)
        (fiber A b) ∧
      Box.Retained (((stdFairBoxes A b).map FairBox.affine).map AffineBox.toBox) := by
      rw [stdFairBoxes_map_toBox]
      exact ⟨Partition.partitionBoxes_represents hb, Partition.partitionBoxes_retained hb⟩
    simpa using fairMergedExec_classify (U := fiber A b) (f := id)
      (Set.injOn_id _) (by simp) (fun _ => hrep)

theorem fairMainExec_decideCost_eq (b : Fin k → ℤ) :
    (fairMainExec A b).decideCost = (mainExec A b).decideCost := by
  cases hc : Cone.fiberTrivial A
  · rw [fairMainExec_of_nontrivial hc, mainExec_of_nontrivial hc]
  · rw [fairMainExec_of_trivial hc, mainExec_of_trivial hc, fairMergedExec_decideCost,
      standardFamily_decideCost]

theorem fairMainExec_decision_eq (b : Fin k → ℤ) :
    (fairMainExec A b).decision = (mainExec A b).decision :=
  (fairMainExec_classify b).unique (mainExec_classify b)

/-- The deterministic phase of `fairMainExec A` is the exact same run of a fixed bit program as
`Main.mainExec A` (`Bounded.stdProg A` on a trivial cone, leaving `stdOut A b` which every branch
of `stdFairBoxes A b` reads; `Main.auxProg A` on a nontrivial cone). -/
theorem fairMainExec_runs (b : Fin k → ℤ) (ω : Cost.Stream) :
    (Cone.fiberTrivial A = true →
      Cost.Runs (stdProg A) (prepInput A b) ω
        ⟨Arithmetic.rest (stdOut A b) [], [],
          decide ((fairMainExec A b).decision ≠ .empty)⟩
        0 (fairMainExec A b).decideCost) ∧
    (Cone.fiberTrivial A = false →
      Cost.Runs (auxProg A) (mainInput A b) ω
        ⟨Arithmetic.rest ((auxStage A).out (inputTape A b)) [], [],
          decide ((fairMainExec A b).decision = .infinite)⟩
        0 (fairMainExec A b).decideCost) := by
  rw [fairMainExec_decision_eq, fairMainExec_decideCost_eq]
  exact mainExec_runs b ω

theorem fairMainExec_random_of_ne_finite {b : Fin k → ℤ}
    (h : (fairMainExec A b).decision ≠ .finite) (ω : ℕ → Bool) :
    (fairMainExec A b).sample ω = none ∧ (fairMainExec A b).sampleCost ω = 0 ∧
      (fairMainExec A b).bitsRead ω = 0 := by
  cases hc : Cone.fiberTrivial A
  · rw [fairMainExec_of_nontrivial hc]
    exact ⟨rfl, rfl, rfl⟩
  · rw [fairMainExec_of_trivial hc] at h ⊢
    exact fairMergedExec_random_of_ne_finite h ω

variable (A) in
/-- **Theorem (fixed integer matrix, fair-bit refinement)** (`results:main` + `results:fair`).
On the same execution `fairMainExec A`, classification takes deterministic `O_A(L)` bit time
(`fairMainExec_runs`), and on every finite nonempty fiber the output is exactly uniform, stops
almost surely, has expected bit time `O_A(L)`, and reads at most `log₂ |F_A(b)| + O_A(1)` fair bits
in expectation. -/
theorem fairMain_spec :
    FiberStatement A (fairMainExec A) ∧ FairBitSpec (fiber A) (fairMainExec A) := by
  have hdec : ∃ C : ℕ, ∀ b, (fairMainExec A b).decideCost ≤ C * inputLen b := by
    obtain ⟨C, hC⟩ := mainExec_decideCost_le (A := A)
    exact ⟨C, fun b => by rw [fairMainExec_decideCost_eq]; exact hC b⟩
  cases hc : Cone.fiberTrivial A
  · refine ⟨⟨fairMainExec_classify, hdec,
      fun b hf hne => absurd hf ((Cone.fiber_infinite_iff hne).2 hc),
      fun b hf hne => absurd hf ((Cone.fiber_infinite_iff hne).2 hc),
      ⟨0, fun b hf hne => absurd hf ((Cone.fiber_infinite_iff hne).2 hc)⟩⟩,
      ⟨0, fun b hf hne => absurd hf ((Cone.fiber_infinite_iff hne).2 hc)⟩⟩
  · set s := Partition.maxBoxCount A
    set K := Partition.uniformDen A ^ Branches.kernelDim A
    set d₀ := Branches.kernelDim A
    set M := partitionCoefBound A
    set C₀ := (Partition.minDensity A)⁻¹
    set C_row : ℝ := (d₀ + m) * (2 * d₀ + M)
    obtain ⟨c, hc_pow⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ (d₀ + 1) * (s * K : ℕ) * C₀)
      (by norm_num : (1 : ℝ) < 2)
    have hkey : ∀ b, (fiber A b).Nonempty →
        UniformOutput fairBits (fairMainExec A b).sample (fiber A b) ∧
        fairBits {ω | (fairMainExec A b).sample ω = none} = 0 ∧
        ∫⁻ ω, (fairMainExec A b).bitsRead ω ∂fairBits ≤
          ENNReal.ofReal (Real.logb 2 (fiber A b).ncard +
            (c + 1 + ((s * K : ℕ) + 2 + 2 * d₀ * C_row) * 2 ^ c)) ∧
        ∫⁻ ω, (fairMainExec A b).sampleCost ω ∂fairBits ≤
          (((s * K + d₀ * stdTapeConst A + 2 + fairBranchConst A) *
            (Nat.ceil (2 * C_row) + 2) * 2 ^ c * inputLen b : ℕ) : ℝ≥0∞) := by
      intro b hne
      rw [fairMainExec_of_trivial hc]
      have hb := Cone.isBounded_relax (b := b) hc
      have hrep : Box.Represents (((stdFairBoxes A b).map FairBox.affine).map AffineBox.toBox)
          (fiber A b) := by
        rw [stdFairBoxes_map_toBox]; exact Partition.partitionBoxes_represents hb
      have hsize : Box.SizeBound (((stdFairBoxes A b).map FairBox.affine).map AffineBox.toBox)
          C₀ (fiber A b) := by
        rw [stdFairBoxes_map_toBox]; exact Partition.partitionBoxes_sizeBound hb
      obtain ⟨r₁, r₂, r₃, r₄⟩ := fairMergedExec_refinement (f := id) (cost := stdTime A b)
        (Set.injOn_id _) hrep hne hsize (stdFairBoxes_length_le A b)
        (fun X hX => stdFairBoxes_den_le A hX) (fun X hX => stdFairBoxes_dim_le A hX)
        (fun X hX => stdFairBoxes_coefBound_le A hX) hc_pow.le
        (fun X hX => stdFairBoxes_cs_length_le A b hX)
        (fun X hX κ => stdFairBoxes_branch_le A b hX κ)
      simp only [Set.image_id] at r₁ r₃
      refine ⟨r₁, r₂, r₃, r₄.trans ?_⟩
      have hL := one_le_inputLen b
      have hlin : s * K + d₀ * (stdTapeConst A * inputLen b) + 2 +
          fairBranchConst A * inputLen b ≤
          (s * K + d₀ * stdTapeConst A + 2 + fairBranchConst A) * inputLen b := by
        have h1 : s * K ≤ s * K * inputLen b := Nat.le_mul_of_pos_right _ hL
        have h2 : 2 ≤ 2 * inputLen b := Nat.le_mul_of_pos_right _ hL
        nlinarith
      have hmul : (s * K + d₀ * (stdTapeConst A * inputLen b) + 2 +
          fairBranchConst A * inputLen b) * (Nat.ceil (2 * C_row) + 2) * 2 ^ c ≤
          (s * K + d₀ * stdTapeConst A + 2 + fairBranchConst A) *
            (Nat.ceil (2 * C_row) + 2) * 2 ^ c * inputLen b := by
        calc (s * K + d₀ * (stdTapeConst A * inputLen b) + 2 +
                fairBranchConst A * inputLen b) * (Nat.ceil (2 * C_row) + 2) * 2 ^ c
            ≤ ((s * K + d₀ * stdTapeConst A + 2 + fairBranchConst A) * inputLen b) *
                (Nat.ceil (2 * C_row) + 2) * 2 ^ c := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlin)
          _ = (s * K + d₀ * stdTapeConst A + 2 + fairBranchConst A) *
                (Nat.ceil (2 * C_row) + 2) * 2 ^ c * inputLen b := by ring
      exact Nat.cast_le.2 hmul
    refine ⟨⟨fairMainExec_classify, hdec, fun b _ hne => (hkey b hne).1,
      fun b _ hne => (hkey b hne).2.1,
      ⟨(s * K + d₀ * stdTapeConst A + 2 + fairBranchConst A) *
        (Nat.ceil (2 * C_row) + 2) * 2 ^ c, fun b _ hne => (hkey b hne).2.2.2⟩⟩,
      ⟨c + 1 + ((s * K : ℕ) + 2 + 2 * d₀ * C_row) * 2 ^ c,
        fun b _ hne => (hkey b hne).2.2.1⟩⟩

variable (A) in
/-- Expected total time of `fairMainExec A`, classification included, is `O_A(L)` for every `b`. -/
theorem totalTime_fairMainExec_linear :
    ∃ C : ℕ, ∀ b : Fin k → ℤ,
      ∫⁻ ω, totalTime (fairMainExec A b) ω ∂fairBits ≤ ((C * inputLen b : ℕ) : ℝ≥0∞) := by
  obtain ⟨hspec, -⟩ := fairMain_spec A
  obtain ⟨Cd, hCd⟩ := hspec.decide_linear
  obtain ⟨Cs, hCs⟩ := hspec.sample_linear
  refine ⟨Cd + Cs, fun b => ?_⟩
  by_cases hfin : (fairMainExec A b).decision = .finite
  · have hc := fairMainExec_classify (A := A) b
    rw [hfin] at hc
    refine (lintegral_totalTime_le _ (hCs b hc.1 hc.2)).trans ?_
    rw [Nat.add_mul, Nat.cast_add]
    exact add_le_add_left (by exact_mod_cast hCd b) _
  · have h0 : ∀ ω, totalTime (fairMainExec A b) ω = ((fairMainExec A b).decideCost : ℝ≥0∞) :=
      fun ω => by simp [totalTime, (fairMainExec_random_of_ne_finite hfin ω).2.1]
    simp_rw [h0]
    rw [lintegral_const, measure_univ, mul_one]
    exact_mod_cast (hCd b).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

end FairMain

/-! ## Theorem 2: Fixed linear constraints (`results:ineq` + `results:fair`) -/

section FairSigned

open Signed Bounded

variable {k l m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)

/-- Prepared `FairBox` list of sign branch `σ`: those of `stdFairBoxes` on a trivial cone, none
otherwise. -/
noncomputable def branchFairBoxes (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) :
    List (FairBox (m + m + m + l)) :=
  if trivialBranch A H σ then stdFairBoxes (signMat A H σ) (signRhs b h σ) else []

/-- Concatenated `FairBox` list of all sign branches. -/
noncomputable def signedFairBoxes (b : Fin k → ℤ) (h : Fin l → ℤ) :
    List (FairBox (m + m + m + l)) :=
  (allSigns m).flatMap (branchFairBoxes A H b h)

/-- **The fair-bit algorithm for `{x ∈ ℤ^m : A x = b, H x ≤ h}`.**
Uses the same deterministic phase as `Signed.signedExec A H` (`Signed.branch_runs`) and one
`Fair.Tape.machT` over `signedFairBoxes A H b h` with outputs relabelled by `Signed.conv`. -/
noncomputable def fairSignedExec (p : (Fin k → ℤ) × (Fin l → ℤ)) : Execution (Fin m → ℤ) :=
  fairMergedExec conv ((ingredients A H).anyInfinite p.1 p.2)
    ((ingredients A H).decideTime p.1 p.2) (signedFairBoxes A H p.1 p.2)

/-- Uniform constants over all `2^m` sign branches. -/
noncomputable def signedMaxDen : ℕ :=
  ∑ σ : Fin m → Bool,
    Partition.uniformDen (signMat A H σ) ^ Branches.kernelDim (signMat A H σ)

noncomputable def signedMaxCoef : ℕ :=
  ∑ σ : Fin m → Bool, partitionCoefBound (signMat A H σ)

noncomputable def signedTapeConst : ℕ :=
  (∑ σ : Fin m → Bool, stdTapeConst (signMat A H σ)) * (1 + 3 * m)

noncomputable def signedBranchConst : ℕ :=
  (∑ σ : Fin m → Bool, fairBranchConst (signMat A H σ)) * (1 + 3 * m)

variable {A H}

theorem mem_signedFairBoxes {b : Fin k → ℤ} {h : Fin l → ℤ}
    {X : FairBox (m + m + m + l)} (hX : X ∈ signedFairBoxes A H b h) :
    ∃ σ, trivialBranch A H σ = true ∧ X ∈ stdFairBoxes (signMat A H σ) (signRhs b h σ) := by
  obtain ⟨σ, -, hX⟩ := List.mem_flatMap.1 hX
  unfold branchFairBoxes at hX
  split_ifs at hX with hσ
  · exact ⟨σ, hσ, hX⟩
  · simp at hX

theorem signedFairBoxes_map_toBox (b : Fin k → ℤ) (h : Fin l → ℤ) :
    ((signedFairBoxes A H b h).map FairBox.affine).map AffineBox.toBox =
      ((ingredients A H).readyList b h).map TrialCost.Family.Ready.box := by
  rw [Ingredients.readyList_map_box]
  unfold signedFairBoxes
  simp only [List.map_flatMap]
  congr 1
  funext σ
  unfold branchFairBoxes Ingredients.branchReady
  split_ifs with hσ
  · rw [stdFairBoxes_map_toBox]
    exact ((ingredients A H).bounded σ).boxes_eq (signRhs b h σ) |>.symm
  · simp

theorem signedFairBoxes_represents {b : Fin k → ℤ} {h : Fin l → ℤ}
    (hinf : (ingredients A H).anyInfinite b h = false) :
    Box.Represents (((signedFairBoxes A H b h).map FairBox.affine).map AffineBox.toBox)
        (⋃ σ, branchFiber A H b h σ) ∧
      Box.Retained (((signedFairBoxes A H b h).map FairBox.affine).map AffineBox.toBox) := by
  rw [signedFairBoxes_map_toBox]
  exact Ingredients.readyList_represents hinf

theorem signedFairBoxes_sizeBound {b : Fin k → ℤ} {h : Fin l → ℤ}
    (hinf : (ingredients A H).anyInfinite b h = false) :
    Box.SizeBound (((signedFairBoxes A H b h).map FairBox.affine).map AffineBox.toBox)
      (Ingredients.minDensityAll A H)⁻¹ (⋃ σ, branchFiber A H b h σ) := by
  rw [signedFairBoxes_map_toBox]
  exact (Ingredients.readyList_densityBound (I := ingredients A H)).sizeBound
    Ingredients.minDensityAll_pos (Ingredients.readyList_represents hinf).1

theorem signedFairBoxes_length_le (b : Fin k → ℤ) (h : Fin l → ℤ) :
    (signedFairBoxes A H b h).length ≤ 2 ^ m * Ingredients.boxCountAll A H := by
  rw [← length_allSigns m]
  refine length_flatMap_le fun σ _ => ?_
  unfold branchFairBoxes
  split_ifs
  · exact (stdFairBoxes_length_le _ _).trans
      (Ingredients.le_sum_univ (fun τ => Partition.maxBoxCount (signMat A H τ)) σ)
  · simp

theorem signedFairBoxes_dim_le {b : Fin k → ℤ} {h : Fin l → ℤ}
    {X : FairBox (m + m + m + l)} (hX : X ∈ signedFairBoxes A H b h) :
    X.affine.dim ≤ m + m + m + l := by
  obtain ⟨σ, -, hX⟩ := mem_signedFairBoxes hX
  exact (stdFairBoxes_dim_le _ hX).trans (Partition.kernelDim_le _)

theorem signedFairBoxes_den_le {b : Fin k → ℤ} {h : Fin l → ℤ}
    {X : FairBox (m + m + m + l)} (hX : X ∈ signedFairBoxes A H b h) :
    X.affine.den ^ X.affine.dim ≤ signedMaxDen A H := by
  obtain ⟨σ, -, hX⟩ := mem_signedFairBoxes hX
  exact (stdFairBoxes_den_le _ hX).trans
    (Ingredients.le_sum_univ (fun τ =>
      Partition.uniformDen (signMat A H τ) ^ Branches.kernelDim (signMat A H τ)) σ)

theorem signedFairBoxes_coefBound_le {b : Fin k → ℤ} {h : Fin l → ℤ}
    {X : FairBox (m + m + m + l)} (hX : X ∈ signedFairBoxes A H b h) :
    coefBound X.affine ≤ signedMaxCoef A H := by
  obtain ⟨σ, -, hX⟩ := mem_signedFairBoxes hX
  exact (stdFairBoxes_coefBound_le _ hX).trans
    (Ingredients.le_sum_univ (fun τ => partitionCoefBound (signMat A H τ)) σ)

theorem signedFairBoxes_cs_length_le (b : Fin k → ℤ) (h : Fin l → ℤ)
    {X : FairBox (m + m + m + l)} (hX : X ∈ signedFairBoxes A H b h) :
    X.cs.length ≤ signedTapeConst A H * inputLen (Fin.append b h) := by
  obtain ⟨σ, -, hX⟩ := mem_signedFairBoxes hX
  calc X.cs.length ≤ stdTapeConst (signMat A H σ) * inputLen (signRhs b h σ) :=
        stdFairBoxes_cs_length_le _ _ hX
    _ ≤ (∑ τ, stdTapeConst (signMat A H τ)) * ((1 + 3 * m) * inputLen (Fin.append b h)) :=
        Nat.mul_le_mul (Ingredients.le_sum_univ (fun τ => stdTapeConst (signMat A H τ)) σ)
          (inputLen_signRhs_le b h σ)
    _ = signedTapeConst A H * inputLen (Fin.append b h) := by unfold signedTapeConst; ring

theorem signedFairBoxes_branch_le (b : Fin k → ℤ) (h : Fin l → ℤ)
    {X : FairBox (m + m + m + l)} (hX : X ∈ signedFairBoxes A H b h)
    (κ : Normalize.Key X.affine) :
    X.K κ * (X.cs.length + extCells X.F) ≤ signedBranchConst A H * inputLen (Fin.append b h) := by
  obtain ⟨σ, -, hX⟩ := mem_signedFairBoxes hX
  calc X.K κ * (X.cs.length + extCells X.F)
      ≤ fairBranchConst (signMat A H σ) * inputLen (signRhs b h σ) :=
        stdFairBoxes_branch_le _ _ hX κ
    _ ≤ (∑ τ, fairBranchConst (signMat A H τ)) * ((1 + 3 * m) * inputLen (Fin.append b h)) :=
        Nat.mul_le_mul (Ingredients.le_sum_univ (fun τ => fairBranchConst (signMat A H τ)) σ)
          (inputLen_signRhs_le b h σ)
    _ = signedBranchConst A H * inputLen (Fin.append b h) := by unfold signedBranchConst; ring

theorem fairSignedExec_classify (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    ClassifiesAs (ineqSet A H p.1 p.2) (fairSignedExec A H p).decision := by
  rw [← image_conv_iUnion]
  exact fairMergedExec_classify injOn_conv
    (fun hi => (image_conv_iUnion (A := A) (H := H)).symm ▸
      Ingredients.infinite_of_anyInfinite hi)
    signedFairBoxes_represents

theorem fairSignedExec_decision (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    (fairSignedExec A H p).decision = classOf (ineqSet A H p.1 p.2) :=
  (fairSignedExec_classify p).eq_classOf

theorem fairSignedExec_decideCost (p : (Fin k → ℤ) × (Fin l → ℤ)) :
    (fairSignedExec A H p).decideCost = ∑ σ, (ingredients A H).branchTime p.1 p.2 σ := by
  simp [fairSignedExec, Ingredients.decideTime, ingredients]

theorem fairSignedExec_random_of_ne_finite {p : (Fin k → ℤ) × (Fin l → ℤ)}
    (hd : (fairSignedExec A H p).decision ≠ .finite) (ω : ℕ → Bool) :
    (fairSignedExec A H p).sample ω = none ∧ (fairSignedExec A H p).sampleCost ω = 0 ∧
      (fairSignedExec A H p).bitsRead ω = 0 :=
  fairMergedExec_random_of_ne_finite hd ω

variable (A H) in
/-- **Theorem (fixed linear constraints, fair-bit refinement)** (`results:ineq` + `results:fair`).
On the same execution `fairSignedExec A H`, classification takes deterministic `O_{A,H}(L)` bit
time (the sum of the branch program runs of `Signed.branch_runs`), and on every finite nonempty
`ineqSet A H b h` the output is exactly uniform, stops almost surely, has expected bit time
`O_{A,H}(L)`, and reads at most `log₂ |ineqSet A H b h| + O_{A,H}(1)` fair bits in expectation. -/
theorem fairSigned_spec :
    IneqStatement A H (fairSignedExec A H) ∧
      FairBitSpec (fun p => ineqSet A H p.1 p.2) (fairSignedExec A H) := by
  set N := m + m + m + l
  set s := 2 ^ m * Ingredients.boxCountAll A H
  set K := signedMaxDen A H
  set d₀ := N
  set M := signedMaxCoef A H
  set C₀ := (Ingredients.minDensityAll A H)⁻¹
  set C_row : ℝ := (d₀ + N) * (2 * d₀ + M)
  obtain ⟨c, hc_pow⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ (d₀ + 1) * (s * K : ℕ) * C₀)
    (by norm_num : (1 : ℝ) < 2)
  have hkey : ∀ p : (Fin k → ℤ) × (Fin l → ℤ),
      (ineqSet A H p.1 p.2).Finite → (ineqSet A H p.1 p.2).Nonempty →
      UniformOutput fairBits (fairSignedExec A H p).sample (ineqSet A H p.1 p.2) ∧
      fairBits {ω | (fairSignedExec A H p).sample ω = none} = 0 ∧
      ∫⁻ ω, (fairSignedExec A H p).bitsRead ω ∂fairBits ≤
        ENNReal.ofReal (Real.logb 2 (ineqSet A H p.1 p.2).ncard +
          (c + 1 + ((s * K : ℕ) + 2 + 2 * d₀ * C_row) * 2 ^ c)) ∧
      ∫⁻ ω, (fairSignedExec A H p).sampleCost ω ∂fairBits ≤
        (((s * K + d₀ * signedTapeConst A H + 2 + signedBranchConst A H) *
          (Nat.ceil (2 * C_row) + 2) * 2 ^ c * inputLen (Fin.append p.1 p.2) : ℕ) : ℝ≥0∞) := by
    intro p hf hne
    have hinf := Ingredients.not_anyInfinite_of_finite (I := ingredients A H) hf
    unfold fairSignedExec
    rw [hinf, ← image_conv_iUnion]
    obtain ⟨r₁, r₂, r₃, r₄⟩ := fairMergedExec_refinement (f := conv)
      (cost := (ingredients A H).decideTime p.1 p.2) injOn_conv
      (signedFairBoxes_represents hinf).1 (Ingredients.iUnion_nonempty_of_nonempty hne)
      (signedFairBoxes_sizeBound hinf) (signedFairBoxes_length_le p.1 p.2)
      (fun X hX => signedFairBoxes_den_le hX) (fun X hX => signedFairBoxes_dim_le hX)
      (fun X hX => signedFairBoxes_coefBound_le hX) hc_pow.le
      (fun X hX => signedFairBoxes_cs_length_le p.1 p.2 hX)
      (fun X hX κ => signedFairBoxes_branch_le p.1 p.2 hX κ)
    refine ⟨r₁, r₂, r₃, r₄.trans ?_⟩
    have hL := one_le_inputLen (Fin.append p.1 p.2)
    have hlin : s * K + d₀ * (signedTapeConst A H * inputLen (Fin.append p.1 p.2)) + 2 +
        signedBranchConst A H * inputLen (Fin.append p.1 p.2) ≤
        (s * K + d₀ * signedTapeConst A H + 2 + signedBranchConst A H) *
          inputLen (Fin.append p.1 p.2) := by
      have h1 : s * K ≤ s * K * inputLen (Fin.append p.1 p.2) := Nat.le_mul_of_pos_right _ hL
      have h2 : 2 ≤ 2 * inputLen (Fin.append p.1 p.2) := Nat.le_mul_of_pos_right _ hL
      nlinarith
    have hmul : (s * K + d₀ * (signedTapeConst A H * inputLen (Fin.append p.1 p.2)) + 2 +
        signedBranchConst A H * inputLen (Fin.append p.1 p.2)) * (Nat.ceil (2 * C_row) + 2) *
        2 ^ c ≤
        (s * K + d₀ * signedTapeConst A H + 2 + signedBranchConst A H) *
          (Nat.ceil (2 * C_row) + 2) * 2 ^ c * inputLen (Fin.append p.1 p.2) := by
      calc (s * K + d₀ * (signedTapeConst A H * inputLen (Fin.append p.1 p.2)) + 2 +
              signedBranchConst A H * inputLen (Fin.append p.1 p.2)) *
            (Nat.ceil (2 * C_row) + 2) * 2 ^ c
          ≤ ((s * K + d₀ * signedTapeConst A H + 2 + signedBranchConst A H) *
              inputLen (Fin.append p.1 p.2)) * (Nat.ceil (2 * C_row) + 2) * 2 ^ c :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlin)
        _ = (s * K + d₀ * signedTapeConst A H + 2 + signedBranchConst A H) *
              (Nat.ceil (2 * C_row) + 2) * 2 ^ c * inputLen (Fin.append p.1 p.2) := by ring
    exact Nat.cast_le.2 hmul
  refine ⟨⟨fairSignedExec_classify,
    ⟨(ingredients A H).decideConst, fun p => by
      simp only [fairSignedExec, fairMergedExec_decideCost]
      exact Ingredients.decideTime_le p.1 p.2⟩,
    fun p hf hne => (hkey p hf hne).1,
    fun p hf hne => (hkey p hf hne).2.1,
    ⟨(s * K + d₀ * signedTapeConst A H + 2 + signedBranchConst A H) *
      (Nat.ceil (2 * C_row) + 2) * 2 ^ c, fun p hf hne => (hkey p hf hne).2.2.2⟩⟩,
    ⟨c + 1 + ((s * K : ℕ) + 2 + 2 * d₀ * C_row) * 2 ^ c,
      fun p hf hne => (hkey p hf hne).2.2.1⟩⟩

variable (A H) in
/-- Expected total time of `fairSignedExec A H`, classification included, is `O_{A,H}(L)`. -/
theorem totalTime_fairSignedExec_linear :
    ∃ C : ℕ, ∀ p : (Fin k → ℤ) × (Fin l → ℤ),
      ∫⁻ ω, totalTime (fairSignedExec A H p) ω ∂fairBits ≤
        ((C * inputLen (Fin.append p.1 p.2) : ℕ) : ℝ≥0∞) := by
  obtain ⟨hspec, -⟩ := fairSigned_spec A H
  obtain ⟨Cd, hCd⟩ := hspec.decide_linear
  obtain ⟨Cs, hCs⟩ := hspec.sample_linear
  refine ⟨Cd + Cs, fun p => ?_⟩
  by_cases hfin : (fairSignedExec A H p).decision = .finite
  · have hc := fairSignedExec_classify (A := A) (H := H) p
    rw [hfin] at hc
    refine (lintegral_totalTime_le _ (hCs p hc.1 hc.2)).trans ?_
    rw [Nat.add_mul, Nat.cast_add]
    exact add_le_add_left (by exact_mod_cast hCd p) _
  · have h0 : ∀ ω, totalTime (fairSignedExec A H p) ω = ((fairSignedExec A H p).decideCost : ℝ≥0∞) :=
      fun ω => by simp [totalTime, (fairSignedExec_random_of_ne_finite hfin ω).2.1]
    simp_rw [h0]
    rw [lintegral_const, measure_univ, mul_one]
    exact_mod_cast (hCd p).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

end FairSigned

/-! ## Theorem 3: Fixed Presburger formula (`results:pres` + `results:fair`) -/

section FairPresburger

open Elimination Presburger Signed Bounded

variable (n p : ℕ) (q : QF)

/-- Concatenated `FairBox` list of all accepted truth-value pieces. -/
noncomputable def presFairBoxes (t : Fin p → ℤ) : List (FairBox (nz n p q)) :=
  (acceptList q).flatMap fun θ => signedFairBoxes (wA n p q) (wH n p q θ.1) (wb q t) (wh q θ)

/-- **The fair-bit algorithm for a quantifier-free formula.** -/
noncomputable def fairQfExec (t : Fin p → ℤ) : Execution (Fin n → ℤ) :=
  fairMergedExec (presOut n p q) (presInf n p q t) (presTime n p q t) (presFairBoxes n p q t)

/-- **The fair-bit algorithm for a fixed Presburger formula**: eliminate quantifiers (fixed
syntax), then run `fairQfExec`. -/
noncomputable def fairPresExec (n p : ℕ) (φ : Formula) : (Fin p → ℤ) → Execution (Fin n → ℤ) :=
  fairQfExec n p φ.qe

/-- Uniform constants over all truth-value pieces. -/
noncomputable def presMaxDen : ℕ :=
  ∑ θ : Truth q, signedMaxDen (wA n p q) (wH n p q θ.1)

noncomputable def presMaxCoef : ℕ :=
  ∑ θ : Truth q, signedMaxCoef (wA n p q) (wH n p q θ.1)

noncomputable def presTapeConst : ℕ :=
  (∑ θ : Truth q, signedTapeConst (wA n p q) (wH n p q θ.1)) * wConst q

noncomputable def presBranchConst : ℕ :=
  (∑ θ : Truth q, signedBranchConst (wA n p q) (wH n p q θ.1)) * wConst q

variable {n p q}

theorem presFairBoxes_map_toBox (t : Fin p → ℤ) :
    ((presFairBoxes n p q t).map FairBox.affine).map AffineBox.toBox =
      (presReady n p q t).map TrialCost.Family.Ready.box := by
  rw [presReady_map_box]
  unfold presFairBoxes
  simp only [List.map_flatMap]
  congr 1
  funext θ
  exact signedFairBoxes_map_toBox (wb q t) (wh q θ)

theorem presFairBoxes_represents {t : Fin p → ℤ} (hinf : presInf n p q t = false) :
    Box.Represents (((presFairBoxes n p q t).map FairBox.affine).map AffineBox.toBox)
        (presU n p q t) ∧
      Box.Retained (((presFairBoxes n p q t).map FairBox.affine).map AffineBox.toBox) := by
  rw [presFairBoxes_map_toBox]
  exact presReady_represents hinf

theorem presFairBoxes_sizeBound {t : Fin p → ℤ} (hinf : presInf n p q t = false) :
    Box.SizeBound (((presFairBoxes n p q t).map FairBox.affine).map AffineBox.toBox)
      (presDensity n p q)⁻¹ (presU n p q t) := by
  rw [presFairBoxes_map_toBox]
  exact (presReady_densityBound t).sizeBound presDensity_pos (presReady_represents hinf).1

theorem presFairBoxes_length_le (t : Fin p → ℤ) :
    (presFairBoxes n p q t).length ≤ presListLen n p q := by
  refine length_flatMap_le fun θ _ => (signedFairBoxes_length_le _ _).trans ?_
  exact Finset.single_le_sum
    (f := fun θ : Truth q => 2 ^ nv n p q * Ingredients.boxCountAll (wA n p q) (wH n p q θ.1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ θ)

theorem presFairBoxes_dim_le {t : Fin p → ℤ} {X : FairBox (nz n p q)}
    (hX : X ∈ presFairBoxes n p q t) : X.affine.dim ≤ nz n p q := by
  obtain ⟨θ, -, hX⟩ := List.mem_flatMap.1 hX
  exact signedFairBoxes_dim_le hX

theorem presFairBoxes_den_le {t : Fin p → ℤ} {X : FairBox (nz n p q)}
    (hX : X ∈ presFairBoxes n p q t) : X.affine.den ^ X.affine.dim ≤ presMaxDen n p q := by
  obtain ⟨θ, -, hX⟩ := List.mem_flatMap.1 hX
  exact (signedFairBoxes_den_le hX).trans
    (Ingredients.le_sum_univ (fun θ : Truth q => signedMaxDen (wA n p q) (wH n p q θ.1)) θ)

theorem presFairBoxes_coefBound_le {t : Fin p → ℤ} {X : FairBox (nz n p q)}
    (hX : X ∈ presFairBoxes n p q t) : coefBound X.affine ≤ presMaxCoef n p q := by
  obtain ⟨θ, -, hX⟩ := List.mem_flatMap.1 hX
  exact (signedFairBoxes_coefBound_le hX).trans
    (Ingredients.le_sum_univ (fun θ : Truth q => signedMaxCoef (wA n p q) (wH n p q θ.1)) θ)

theorem presFairBoxes_cs_length_le (t : Fin p → ℤ) {X : FairBox (nz n p q)}
    (hX : X ∈ presFairBoxes n p q t) : X.cs.length ≤ presTapeConst n p q * inputLen t := by
  obtain ⟨θ, -, hX⟩ := List.mem_flatMap.1 hX
  calc X.cs.length ≤ signedTapeConst (wA n p q) (wH n p q θ.1) *
          inputLen (Fin.append (wb q t) (wh q θ)) :=
        signedFairBoxes_cs_length_le (wb q t) (wh q θ) hX
    _ ≤ (∑ θ' : Truth q, signedTapeConst (wA n p q) (wH n p q θ'.1)) * (wConst q * inputLen t) :=
        Nat.mul_le_mul
          (Ingredients.le_sum_univ
            (fun θ' : Truth q => signedTapeConst (wA n p q) (wH n p q θ'.1)) θ)
          (inputLen_wInput_le q t θ)
    _ = presTapeConst n p q * inputLen t := by unfold presTapeConst; ring

theorem presFairBoxes_branch_le (t : Fin p → ℤ) {X : FairBox (nz n p q)}
    (hX : X ∈ presFairBoxes n p q t) (κ : Normalize.Key X.affine) :
    X.K κ * (X.cs.length + extCells X.F) ≤ presBranchConst n p q * inputLen t := by
  obtain ⟨θ, -, hX⟩ := List.mem_flatMap.1 hX
  calc X.K κ * (X.cs.length + extCells X.F)
      ≤ signedBranchConst (wA n p q) (wH n p q θ.1) *
          inputLen (Fin.append (wb q t) (wh q θ)) :=
        signedFairBoxes_branch_le (wb q t) (wh q θ) hX κ
    _ ≤ (∑ θ' : Truth q, signedBranchConst (wA n p q) (wH n p q θ'.1)) *
          (wConst q * inputLen t) :=
        Nat.mul_le_mul
          (Ingredients.le_sum_univ
            (fun θ' : Truth q => signedBranchConst (wA n p q) (wH n p q θ'.1)) θ)
          (inputLen_wInput_le q t θ)
    _ = presBranchConst n p q * inputLen t := by unfold presBranchConst; ring

theorem fairQfExec_classify (t : Fin p → ℤ) :
    ClassifiesAs (qfSet n q t) (fairQfExec n p q t).decision := by
  rw [← image_presOut]
  exact fairMergedExec_classify (injOn_presOut t)
    (fun hi => by rw [image_presOut]; exact qfSet_infinite hi) presFairBoxes_represents

theorem fairQfExec_random_of_ne_finite {t : Fin p → ℤ}
    (hd : (fairQfExec n p q t).decision ≠ .finite) (ω : ℕ → Bool) :
    (fairQfExec n p q t).sample ω = none ∧ (fairQfExec n p q t).sampleCost ω = 0 ∧
      (fairQfExec n p q t).bitsRead ω = 0 :=
  fairMergedExec_random_of_ne_finite hd ω

/-- **Theorem (fixed quantifier-free formula, fair-bit refinement).** -/
theorem fairQf_spec :
    SamplerSpec (qfSet n q) inputLen (fairQfExec n p q) ∧
      FairBitSpec (qfSet n q) (fairQfExec n p q) := by
  set N := nz n p q
  set s := presListLen n p q
  set K := presMaxDen n p q
  set d₀ := N
  set M := presMaxCoef n p q
  set C₀ := (presDensity n p q)⁻¹
  set C_row : ℝ := (d₀ + N) * (2 * d₀ + M)
  obtain ⟨c, hc_pow⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ (d₀ + 1) * (s * K : ℕ) * C₀)
    (by norm_num : (1 : ℝ) < 2)
  have hkey : ∀ t : Fin p → ℤ, (qfSet n q t).Finite → (qfSet n q t).Nonempty →
      UniformOutput fairBits (fairQfExec n p q t).sample (qfSet n q t) ∧
      fairBits {ω | (fairQfExec n p q t).sample ω = none} = 0 ∧
      ∫⁻ ω, (fairQfExec n p q t).bitsRead ω ∂fairBits ≤
        ENNReal.ofReal (Real.logb 2 (qfSet n q t).ncard +
          (c + 1 + ((s * K : ℕ) + 2 + 2 * d₀ * C_row) * 2 ^ c)) ∧
      ∫⁻ ω, (fairQfExec n p q t).sampleCost ω ∂fairBits ≤
        (((s * K + d₀ * presTapeConst n p q + 2 + presBranchConst n p q) *
          (Nat.ceil (2 * C_row) + 2) * 2 ^ c * inputLen t : ℕ) : ℝ≥0∞) := by
    intro t hf hne
    have hinf := presInf_false hf
    unfold fairQfExec
    rw [hinf, ← image_presOut]
    obtain ⟨r₁, r₂, r₃, r₄⟩ := fairMergedExec_refinement (f := presOut n p q)
      (cost := presTime n p q t) (injOn_presOut t)
      (presFairBoxes_represents hinf).1 (presU_nonempty hne)
      (presFairBoxes_sizeBound hinf) (presFairBoxes_length_le t)
      (fun X hX => presFairBoxes_den_le hX) (fun X hX => presFairBoxes_dim_le hX)
      (fun X hX => presFairBoxes_coefBound_le hX) hc_pow.le
      (fun X hX => presFairBoxes_cs_length_le t hX)
      (fun X hX κ => presFairBoxes_branch_le t hX κ)
    refine ⟨r₁, r₂, r₃, r₄.trans ?_⟩
    have hL := one_le_inputLen t
    have hlin : s * K + d₀ * (presTapeConst n p q * inputLen t) + 2 +
        presBranchConst n p q * inputLen t ≤
        (s * K + d₀ * presTapeConst n p q + 2 + presBranchConst n p q) * inputLen t := by
      have h1 : s * K ≤ s * K * inputLen t := Nat.le_mul_of_pos_right _ hL
      have h2 : 2 ≤ 2 * inputLen t := Nat.le_mul_of_pos_right _ hL
      nlinarith
    have hmul : (s * K + d₀ * (presTapeConst n p q * inputLen t) + 2 +
        presBranchConst n p q * inputLen t) * (Nat.ceil (2 * C_row) + 2) * 2 ^ c ≤
        (s * K + d₀ * presTapeConst n p q + 2 + presBranchConst n p q) *
          (Nat.ceil (2 * C_row) + 2) * 2 ^ c * inputLen t := by
      calc (s * K + d₀ * (presTapeConst n p q * inputLen t) + 2 +
              presBranchConst n p q * inputLen t) * (Nat.ceil (2 * C_row) + 2) * 2 ^ c
          ≤ ((s * K + d₀ * presTapeConst n p q + 2 + presBranchConst n p q) * inputLen t) *
              (Nat.ceil (2 * C_row) + 2) * 2 ^ c :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlin)
        _ = (s * K + d₀ * presTapeConst n p q + 2 + presBranchConst n p q) *
              (Nat.ceil (2 * C_row) + 2) * 2 ^ c * inputLen t := by ring
    exact Nat.cast_le.2 hmul
  refine ⟨⟨fairQfExec_classify,
    ⟨presDecideConst n p q, fun t => by
      simp only [fairQfExec, fairMergedExec_decideCost]
      exact presTime_le t⟩,
    fun t hf hne => (hkey t hf hne).1,
    fun t hf hne => (hkey t hf hne).2.1,
    ⟨(s * K + d₀ * presTapeConst n p q + 2 + presBranchConst n p q) *
      (Nat.ceil (2 * C_row) + 2) * 2 ^ c, fun t hf hne => (hkey t hf hne).2.2.2⟩⟩,
    ⟨c + 1 + ((s * K : ℕ) + 2 + 2 * d₀ * C_row) * 2 ^ c,
      fun t hf hne => (hkey t hf hne).2.2.1⟩⟩

/-- **Theorem (fixed Presburger formula, fair-bit refinement)** (`results:pres` + `results:fair`).
On the same execution `fairPresExec n p φ`, classification takes deterministic `O_φ(L)` bit time
(`Presburger.presTime_eq`), and on every finite nonempty `solSet n φ t` the output is exactly
uniform, stops almost surely, has expected bit time `O_φ(L)`, and reads at most
`log₂ |solSet n φ t| + O_φ(1)` fair bits in expectation. -/
theorem fairPres_spec (φ : Formula) :
    SamplerSpec (solSet n φ) inputLen (fairPresExec n p φ) ∧
      FairBitSpec (solSet n φ) (fairPresExec n p φ) := by
  have h : solSet n φ = qfSet (p := p) n φ.qe := funext fun t => solSet_eq_qfSet φ t
  rw [h]
  exact fairQf_spec

theorem fairPresExec_decision (φ : Formula) (t : Fin p → ℤ) :
    (fairPresExec n p φ t).decision = classOf (solSet n φ t) :=
  ((fairPres_spec (n := n) (p := p) φ).1.classify t).eq_classOf

theorem fairPresExec_random_of_ne_finite (φ : Formula) {t : Fin p → ℤ}
    (hd : (fairPresExec n p φ t).decision ≠ .finite) (ω : ℕ → Bool) :
    (fairPresExec n p φ t).sample ω = none ∧ (fairPresExec n p φ t).sampleCost ω = 0 ∧
      (fairPresExec n p φ t).bitsRead ω = 0 :=
  fairQfExec_random_of_ne_finite hd ω

/-- Expected total time of `fairPresExec n p φ`, classification included, is `O_φ(L)`. -/
theorem totalTime_fairPresExec_linear (φ : Formula) :
    ∃ C : ℕ, ∀ t : Fin p → ℤ,
      ∫⁻ ω, totalTime (fairPresExec n p φ t) ω ∂fairBits ≤ ((C * inputLen t : ℕ) : ℝ≥0∞) := by
  obtain ⟨hspec, -⟩ := fairPres_spec (n := n) (p := p) φ
  obtain ⟨Cd, hCd⟩ := hspec.decide_linear
  obtain ⟨Cs, hCs⟩ := hspec.sample_linear
  refine ⟨Cd + Cs, fun t => ?_⟩
  by_cases hfin : (fairPresExec n p φ t).decision = .finite
  · have hc := hspec.classify t
    rw [hfin] at hc
    refine (lintegral_totalTime_le _ (hCs t hc.1 hc.2)).trans ?_
    rw [Nat.add_mul, Nat.cast_add]
    exact add_le_add_left (by exact_mod_cast hCd t) _
  · have h0 : ∀ ω, totalTime (fairPresExec n p φ t) ω =
        ((fairPresExec n p φ t).decideCost : ℝ≥0∞) :=
      fun ω => by simp [totalTime, (fairPresExec_random_of_ne_finite φ hfin ω).2.1]
    simp_rw [h0]
    rw [lintegral_const, measure_univ, mul_one]
    exact_mod_cast (hCd t).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

end FairPresburger

/-! ## Boundary examples -/

section Examples

/-- Trivial cone, finite nonempty fiber (`x₁ + x₂ = 2`): `fairMainExec` classifies as `finite`
and has the same decision and deterministic cost as `Main.mainExec`. -/
example : (fairMainExec !![(1 : ℤ), 1] ![2]).decision = .finite := by
  rw [fairMainExec_decision_eq]
  have hc : Cone.fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
  exact (Main.mainExec_classify (A := !![(1 : ℤ), 1]) ![2]).unique (c' := .finite)
    ⟨Cone.fiber_finite hc, ⟨![1, 1], by rw [mem_fiber]; decide⟩⟩

/-- Nontrivial cone, empty fiber (`2 x₁ - 2 x₂ = 1`): `fairMainExec` answers `empty` and reads no
random bits. -/
example (ω : ℕ → Bool) :
    (fairMainExec !![(2 : ℤ), -2] ![1]).decision = .empty ∧
      (fairMainExec !![(2 : ℤ), -2] ![1]).bitsRead ω = 0 := by
  have hd : (fairMainExec !![(2 : ℤ), -2] ![1]).decision = .empty :=
    (fairMainExec_classify (A := !![(2 : ℤ), -2]) ![1]).unique (c' := .empty)
      Main.fiber_two_neg_two_one
  exact ⟨hd, (fairMainExec_random_of_ne_finite (by rw [hd]; decide) ω).2.2⟩

/-- Signed linear constraints (`-2 ≤ x ≤ 3`): `fairSignedExec` classifies as `finite`. -/
example : (fairSignedExec (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] (0, ![3, 2])).decision =
    .finite := by
  rw [fairSignedExec_decision]
  have hf : (ineqSet (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] 0 ![3, 2]).Finite := by
    rw [Signed.ineqSet_interval]
    exact (Set.finite_Icc (-2 : ℤ) 3).image _
  have hne : (ineqSet (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] 0 ![3, 2]).Nonempty := by
    rw [Signed.ineqSet_interval]; exact ⟨![0], 0, by norm_num, rfl⟩
  exact (ClassifiesAs.eq_classOf (c := .finite) ⟨hf, hne⟩).symm

/-- Presburger formula (`0 ≤ x ≤ t ∧ ∃ y, 0 ≤ y ≤ x`): at `t = -1`, `fairPresExec` answers
`empty` and reads no random bits. -/
example (ω : ℕ → Bool) :
    (fairPresExec 1 1 Presburger.witnessInput ![-1]).decision = .empty ∧
      (fairPresExec 1 1 Presburger.witnessInput ![-1]).bitsRead ω = 0 := by
  have hd : (fairPresExec 1 1 Presburger.witnessInput ![-1]).decision = .empty := by
    rw [fairPresExec_decision]
    exact (ClassifiesAs.eq_classOf (c := .empty) Presburger.solSet_witness_neg).symm
  exact ⟨hd, (fairPresExec_random_of_ne_finite Presburger.witnessInput (by rw [hd]; decide) ω).2.2⟩

end Examples

end LinearFiber.FairIntegration
