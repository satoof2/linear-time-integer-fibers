module

public import LinearFiber.Uniform
public import LinearFiber.TrialCost
public import LinearFiber.Prepare
import LinearFiber.Cone

/-!
# Bounded standard form sampler

Composes the multi-box single-trial sampler (`LinearFiber.TrialCost.Family`), the uniform output
and acceptance-probability analysis (`LinearFiber.Uniform`), and the empty-branch decision into a
single procedure (`boundedExecution`) for bounded integer fibers:

* **Empty branch vs. restarts**: if the prepared branch list `rs` is empty, `boundedExecution`
  returns `FiberClass.empty` deterministically without reading random bits or restarting. If `rs`
  is nonempty, it returns `FiberClass.finite` and restarts `TrialCost.Family.sampler rs` on fresh
  independent fair bits until success.
* **Uniform per-trial cost and workspace bounds**: over any list of prepared branches whose length
  is bounded by `s_max` and whose fixed codes have bounded weight `W_max` and track width `w_max`,
  both the single-trial bit-operation cost and `TrialCost.Family.spaceBudget` are bounded by a
  fixed constant multiple of the tape length `n`.
* **General and `Partition`-specialized guarantees**: for any bounded fiber represented by
  `Partition.partitionBoxes E h`, connecting a deterministic linear-time preparation procedure
  yields correct classification, deterministic linear-time emptiness decision, exact uniform output
  on `fiber E h`, almost sure termination, linear expected sampling time, linear expected total
  time (preparation plus sampling), and linear workspace.
* **Standard form** (`bounded_standard_form`): `standardFamily E` instantiates this with one
  fixed deterministic bit program `stdProg E`: the preparation `Prepare.prepareProg E`, then a
  pass that clamps every box width to at least one, adds cells of headroom for the trials and adds
  the work tracks of the trials, then the emptiness bit. Every prepared branch is a trial of a
  fixed code on the very tape `stdOut E h` left by this run: the trial of slot `idx` reads the
  widths and offsets where the preparation wrote them. No further hypotheses remain.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace LinearFiber.Bounded

open LinearFiber.TrialCost.Family

/-! ## Empty-branch and restart composition -/

/-- Combined execution of a deterministic preparation phase (costing `decideCost` bit operations
and producing the prepared branch list `rs`) followed by restarts of `Family.sampler rs` if and
only if `rs` is nonempty. -/
noncomputable def boundedExecution {m : ℕ} (decideCost : ℕ) (rs : List (Ready m)) :
    Execution (Fin m → ℕ) :=
  if rs.isEmpty then
    { decision := .empty
      decideCost := decideCost
      sample := fun _ => none
      sampleCost := fun _ => 0
      bitsRead := fun _ => 0 }
  else
    Execution.ofTrial .finite decideCost (sampler rs)

/-- Total time (deterministic preparation/classification cost plus random sampling cost) on stream
`ω`. -/
noncomputable def totalTime {α : Type*} (e : Execution α) (ω : ℕ → Bool) : ℝ≥0∞ :=
  (e.decideCost : ℝ≥0∞) + e.sampleCost ω

@[simp] theorem boundedExecution_nil {m : ℕ} (decideCost : ℕ) :
    boundedExecution (m := m) decideCost [] =
      { decision := .empty
        decideCost := decideCost
        sample := fun _ => none
        sampleCost := fun _ => 0
        bitsRead := fun _ => 0 } := rfl

@[simp] theorem boundedExecution_cons {m : ℕ} (decideCost : ℕ) (r : Ready m)
    (rs : List (Ready m)) :
    boundedExecution decideCost (r :: rs) =
      Execution.ofTrial .finite decideCost (sampler (r :: rs)) := rfl

theorem boundedExecution_of_ne_nil {m : ℕ} (decideCost : ℕ) {rs : List (Ready m)}
    (hne : rs ≠ []) :
    boundedExecution decideCost rs = Execution.ofTrial .finite decideCost (sampler rs) := by
  cases rs with
  | nil => exact absurd rfl hne
  | cons r rs => rfl

@[simp] theorem boundedExecution_decideCost {m : ℕ} (decideCost : ℕ) (rs : List (Ready m)) :
    (boundedExecution decideCost rs).decideCost = decideCost := by
  cases rs <;> rfl

theorem boundedExecution_decision_eq_empty_iff {m : ℕ} (decideCost : ℕ) (rs : List (Ready m)) :
    (boundedExecution decideCost rs).decision = .empty ↔ rs = [] := by
  cases rs <;> simp [boundedExecution, Execution.ofTrial]

theorem boundedExecution_decision_eq_finite_iff {m : ℕ} (decideCost : ℕ) (rs : List (Ready m)) :
    (boundedExecution decideCost rs).decision = .finite ↔ rs ≠ [] := by
  cases rs <;> simp [boundedExecution, Execution.ofTrial]

@[simp] theorem totalTime_boundedExecution_nil {m : ℕ} (decideCost : ℕ) (ω : ℕ → Bool) :
    totalTime (boundedExecution (m := m) decideCost []) ω = (decideCost : ℝ≥0∞) := by
  simp [totalTime]

/-! ## Uniform per-trial cost and workspace bounds over bounded code families -/

/-- Uniform upper bound on `Family.factor codes` for any code list of length `s` whose entries all
have weight at most `W_max`. -/
def factorBound (W_max : ℕ) : ℕ → ℕ
  | 0 => 1
  | s + 1 => 12 * (W_max + factorBound W_max s + 1)

theorem factorBound_mono (W_max : ℕ) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    factorBound W_max s₁ ≤ factorBound W_max s₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans ?_
    simp only [factorBound]
    omega

theorem factor_le_factorBound {m : ℕ} {W_max : ℕ} {codes : List (Code m)}
    (hw : ∀ c ∈ codes, Ready.weight c ≤ W_max) :
    factor codes ≤ factorBound W_max codes.length := by
  induction codes with
  | nil => simp [factor, factorBound]
  | cons c cs ih =>
    simp only [factor, List.length_cons, factorBound]
    have hc : Ready.weight c ≤ W_max := hw c (by simp)
    have hcs : factor cs ≤ factorBound W_max cs.length := ih (fun c' hc' => hw c' (by simp [hc']))
    omega

/-- Uniform per-trial cost factor depending only on the maximum code weight `W_max` and maximum
number of boxes `s_max`. -/
def uniformTrialConst (W_max s_max : ℕ) : ℕ :=
  12 * factorBound W_max s_max + 2 * Padding.fieldLen s_max + 6

/-- Uniform workspace factor depending only on maximum track count `w_max`, maximum code weight
`W_max`, and maximum number of boxes `s_max`. -/
def uniformSpaceConst (w_max W_max s_max : ℕ) : ℕ :=
  s_max * w_max + uniformTrialConst W_max s_max

/-- Uniform single-trial bit-operation cost bound across all branch lists of length at most `s_max`
whose codes have weight at most `W_max` and whose tapes have length at most `n` (`1 ≤ n`). -/
theorem sampler_cost_le_uniform {m : ℕ} {W_max s_max : ℕ} {rs : List (Ready m)}
    (hlen : rs.length ≤ s_max) (hw : ∀ r ∈ rs, Ready.weight r.code ≤ W_max)
    {n : ℕ} (hn : 1 ≤ n) (hcs : ∀ r ∈ rs, r.cs.length ≤ n) (ω : Cost.Stream) :
    (sampler rs).cost ω ≤ uniformTrialConst W_max s_max * n := by
  have hbase : (sampler rs).cost ω ≤
      (12 * factor (rs.map Ready.code) + 2 * Padding.fieldLen (rs.map Ready.code).length + 6) * n := by
    obtain ⟨ht, hl, hwt⟩ := setup_bound rs n hn hcs
    have hh := Nat.mul_le_mul_left (2 * header rs) hn
    change time rs ω ≤ _
    rw [time, List.length_map, ← show header rs = Padding.fieldLen rs.length from rfl,
      Nat.add_mul, Nat.add_mul, Nat.mul_assoc 12]
    cases ha : pick rs ω with
    | none => rw [branchTime, Cost.Unary.drawTime_eq]; omega
    | some r =>
      have hm : r ∈ rs := List.mem_of_getElem? ha
      have hb := (r.bounds (shiftBits (pad (longest rs) (some r)).length
        (shiftBits (header rs) ω))).2
      have hu := (Nat.mul_le_mul_left (Ready.weight r.code) (hcs r hm)).trans (hwt r hm)
      have hp := pick_le ha
      rw [branchTime, Cost.Unary.drawTime_eq, (Cost.Unary.scan_spec _ _).2.2, Ready.marks_length,
        max_eq_left hp]
      have hd := pad_length (longest rs) r
      omega
  refine hbase.trans (Nat.mul_le_mul_right n ?_)
  have hf1 : factor (rs.map Ready.code) ≤ factorBound W_max (rs.map Ready.code).length :=
    factor_le_factorBound fun c hc => by
      rcases List.mem_map.1 hc with ⟨r, hr, rfl⟩
      exact hw r hr
  have hf2 : factorBound W_max (rs.map Ready.code).length ≤ factorBound W_max s_max :=
    factorBound_mono W_max (by simpa using hlen)
  have hfl : Padding.fieldLen (rs.map Ready.code).length ≤ Padding.fieldLen s_max := by
    rw [List.length_map]
    unfold Padding.fieldLen
    exact Nat.size_le_size (Nat.sub_le_sub_right hlen 1)
  unfold uniformTrialConst
  omega

/-- Uniform workspace bound across all branch lists of length at most `s_max` whose codes have
track count at most `w_max` and weight at most `W_max`, and whose tapes have length at most `n`
(`1 ≤ n`). -/
theorem spaceBudget_le_uniform {m : ℕ} {w_max W_max s_max : ℕ} {rs : List (Ready m)}
    (hlen : rs.length ≤ s_max) (hw_tr : ∀ r ∈ rs, r.code.w ≤ w_max)
    (hw : ∀ r ∈ rs, Ready.weight r.code ≤ W_max)
    {n : ℕ} (hn : 1 ≤ n) (hcs : ∀ r ∈ rs, r.cs.length ≤ n) (ω : Cost.Stream) :
    spaceBudget rs ω ≤ uniformSpaceConst w_max W_max s_max * n := by
  rw [spaceBudget, uniformSpaceConst, Nat.add_mul]
  refine Nat.add_le_add ?_ (sampler_cost_le_uniform hlen hw hn hcs ω)
  have hsum : (rs.map fun r => (Arithmetic.rest r.cs []).length).sum ≤ rs.length * (w_max * n) := by
    clear hlen hw hn
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul,
        Arithmetic.length_rest, List.length_nil, Nat.add_zero]
      have hr : r.code.w * r.cs.length ≤ w_max * n :=
        Nat.mul_le_mul (hw_tr r (by simp)) (hcs r (by simp))
      have hrs := ih (fun s hs => hw_tr s (by simp [hs])) (fun s hs => hcs s (by simp [hs]))
      simp only [Arithmetic.length_rest, List.length_nil, Nat.add_zero] at hrs
      omega
  exact hsum.trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hlen)

/-- Maximum code weight in a finite pool of fixed branch codes. -/
def poolMaxWeight {m : ℕ} (pool : List (Code m)) : ℕ :=
  (pool.map Ready.weight).foldr max 0

/-- Maximum track count in a finite pool of fixed branch codes. -/
def poolMaxWidth {m : ℕ} (pool : List (Code m)) : ℕ :=
  (pool.map Code.w).foldr max 0

private theorem le_foldr_max {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact le_max_left _ _
    · exact (ih ha').trans (le_max_right _ _)

theorem weight_le_poolMaxWeight {m : ℕ} {pool : List (Code m)} {c : Code m} (hc : c ∈ pool) :
    Ready.weight c ≤ poolMaxWeight pool :=
  le_foldr_max (List.mem_map_of_mem hc)

theorem width_le_poolMaxWidth {m : ℕ} {pool : List (Code m)} {c : Code m} (hc : c ∈ pool) :
    c.w ≤ poolMaxWidth pool :=
  le_foldr_max (List.mem_map_of_mem hc)

/-! ## Combining `boundedExecution` with `Uniform` -/

section GeneralBoxes

variable {m : ℕ}

/-- Classification correctness of `boundedExecution` for any retained box representation of `S`. -/
theorem boundedExecution_classify {S : Set (Fin m → ℕ)} {rs : List (Ready m)}
    (hrep : Box.Represents (rs.map Ready.box) S) (hret : Box.Retained (rs.map Ready.box))
    (decideCost : ℕ) :
    ClassifiesAs S (boundedExecution decideCost rs).decision := by
  cases rs with
  | nil =>
    simp only [boundedExecution_nil, ClassifiesAs]
    exact Box.represents_nil.1 (by simpa using hrep)
  | cons r rs =>
    simp only [boundedExecution_cons, Execution.ofTrial, ClassifiesAs]
    refine ⟨hrep.finite, ?_⟩
    rw [Set.nonempty_iff_ne_empty]
    intro hS
    have hnil := (hrep.eq_empty_iff hret).1 hS
    simp at hnil

/-- Exact uniform output of `boundedExecution` when `S` is nonempty. -/
theorem boundedExecution_uniform {S : Set (Fin m → ℕ)} {rs : List (Ready m)}
    (hrep : Box.Represents (rs.map Ready.box) S) (hS : S.Nonempty) (decideCost : ℕ) :
    UniformOutput fairBits (boundedExecution decideCost rs).sample S := by
  have hne : rs ≠ [] := by
    intro h0
    subst h0
    exact hS.ne_empty (Box.represents_nil.1 (by simpa using hrep))
  rw [boundedExecution_of_ne_nil decideCost hne]
  exact Uniform.ofTrial_uniform_of_decode .finite decideCost hrep
    (fun ω => (sampler_spec rs ω).2)

/-- Almost sure termination of `boundedExecution` when `S` is nonempty. -/
theorem boundedExecution_halts {S : Set (Fin m → ℕ)} {rs : List (Ready m)}
    (hrep : Box.Represents (rs.map Ready.box) S) (hS : S.Nonempty) (decideCost : ℕ) :
    fairBits {ω | (boundedExecution decideCost rs).sample ω = none} = 0 := by
  have hne : rs ≠ [] := by
    intro h0
    subst h0
    exact hS.ne_empty (Box.represents_nil.1 (by simpa using hrep))
  rw [boundedExecution_of_ne_nil decideCost hne]
  exact Uniform.ofTrial_halts_of_decode .finite decideCost hrep hS
    (fun ω => (sampler_spec rs ω).2)

/-- Expected sampling cost bound of `boundedExecution` under `DensityBound`, `maxDim ≤ d₀`,
`rs.length ≤ s₀`, and pointwise single-trial cost bound `K`. -/
theorem boundedExecution_sampleCost_le {S : Set (Fin m → ℕ)} {rs : List (Ready m)}
    (hrep : Box.Represents (rs.map Ready.box) S) (hS : S.Nonempty)
    {η : ℝ} (hη : 0 < η) (hden : Box.DensityBound (rs.map Ready.box) η)
    {d₀ s₀ : ℕ} (hd : Box.maxDim (rs.map Ready.box) ≤ d₀) (hs : rs.length ≤ s₀)
    {K : ℕ} (hK : ∀ ω, (sampler rs).cost ω ≤ K) (decideCost : ℕ) :
    ∫⁻ ω, (boundedExecution decideCost rs).sampleCost ω ∂fairBits ≤
      ((⌈((2 : ℝ) ^ (d₀ + 1) * s₀) / η⌉₊ * K : ℕ) : ℝ≥0∞) := by
  have hne : rs ≠ [] := by
    intro h0
    subst h0
    exact hS.ne_empty (Box.represents_nil.1 (by simpa using hrep))
  rw [boundedExecution_of_ne_nil decideCost hne]
  dsimp only [Execution.ofTrial]
  have hs' : (rs.map Ready.box).length ≤ s₀ := by simpa using hs
  have hp : ENNReal.ofReal (η / ((2 : ℝ) ^ (d₀ + 1) * s₀)) ≤ (sampler rs).succProb :=
    Uniform.succProb_ge_of_densityBound_le hrep hS hη hden hd hs'
      (fun ω => (sampler_spec rs ω).2)
  have hE : ∫⁻ ω, ((sampler rs).cost ω : ℝ≥0∞) ∂fairBits ≤ (K : ℝ≥0∞) := by
    calc ∫⁻ ω, ((sampler rs).cost ω : ℝ≥0∞) ∂fairBits
        ≤ ∫⁻ _ω, (K : ℝ≥0∞) ∂fairBits := lintegral_mono fun ω => by exact_mod_cast hK ω
      _ = (K : ℝ≥0∞) := by simp
  have h1 : ∫⁻ ω, (sampler rs).totalCost ω ∂fairBits ≤
      (K : ℝ≥0∞) / ENNReal.ofReal (η / ((2 : ℝ) ^ (d₀ + 1) * s₀)) :=
    (sampler rs).lintegral_restartSum_le
      ((sampler rs).determined_cost.comp _).measurable hE hp
  have hs0 : (0 : ℝ) < s₀ := by
    have : 0 < rs.length := List.length_pos_iff.2 hne
    exact_mod_cast lt_of_lt_of_le this hs
  have hpos : 0 < η / ((2 : ℝ) ^ (d₀ + 1) * s₀) := by positivity
  refine h1.trans ?_
  rw [div_eq_mul_inv, mul_comm, ← ENNReal.ofReal_inv_of_pos hpos, inv_div, Nat.cast_mul]
  refine mul_le_mul_left ?_ (K : ℝ≥0∞)
  have hle := ENNReal.ofReal_le_ofReal (Nat.le_ceil (((2 : ℝ) ^ (d₀ + 1) * s₀) / η))
  simpa using hle

/-- Expected total time (deterministic preparation plus random sampling) for any execution whose
expected sampling cost is bounded by `B`. -/
theorem lintegral_totalTime_le {α : Type*} (e : Execution α) {B : ℝ≥0∞}
    (hB : ∫⁻ ω, e.sampleCost ω ∂fairBits ≤ B) :
    ∫⁻ ω, totalTime e ω ∂fairBits ≤ (e.decideCost : ℝ≥0∞) + B := by
  unfold totalTime
  rw [lintegral_add_left measurable_const]
  simp only [lintegral_const, measure_univ, mul_one]
  exact add_le_add_right hB _

end GeneralBoxes

/-! ## Specialization to `Partition.partitionBoxes E h` -/

section PartitionBounded

variable {k m : ℕ}

/-- Bundled interface for a deterministic linear-time preparation procedure for a fixed matrix `E`
that outputs a list of `Family.Ready m` branch tapes matching `Partition.partitionBoxes E h`. -/
structure PreparedFamily (E : Matrix (Fin k) (Fin m) ℤ) where
  /-- Deterministic preparation time on input `h`. -/
  prepTime : (Fin k → ℤ) → ℕ
  /-- Prepared branch tapes on input `h`. -/
  branches : (Fin k → ℤ) → List (Ready m)
  /-- Fixed finite pool of branch codes used across all inputs `h`. -/
  codePool : List (Code m)
  /-- Constant factor for deterministic preparation time. -/
  prepConst : ℕ
  /-- Constant factor for prepared tape length. -/
  lenConst : ℕ
  lenConst_pos : 0 < lenConst
  prepTime_le : ∀ h, prepTime h ≤ prepConst * inputLen h
  boxes_eq : ∀ h, (branches h).map Ready.box = Partition.partitionBoxes E h
  codes_mem : ∀ h, ∀ r ∈ branches h, r.code ∈ codePool
  tape_len_le : ∀ h, ∀ r ∈ branches h, r.cs.length ≤ lenConst * inputLen h

/-- The combined bounded-fiber execution built from a `PreparedFamily E`. -/
noncomputable def PreparedFamily.exec {E : Matrix (Fin k) (Fin m) ℤ} (P : PreparedFamily E)
    (h : Fin k → ℤ) : Execution (Fin m → ℕ) :=
  boundedExecution (P.prepTime h) (P.branches h)

theorem PreparedFamily.branches_length_le {E : Matrix (Fin k) (Fin m) ℤ} (P : PreparedFamily E)
    (h : Fin k → ℤ) : (P.branches h).length ≤ Partition.maxBoxCount E := by
  have h1 := Partition.partitionBoxes_length_le E h
  rw [← P.boxes_eq h, List.length_map] at h1
  exact h1

/-- Deterministic linear-time classification (and emptiness decision) on bounded fibers. -/
theorem PreparedFamily.classify {E : Matrix (Fin k) (Fin m) ℤ} (P : PreparedFamily E)
    {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h)) :
    ClassifiesAs (fiber E h) (P.exec h).decision := by
  have hrep : Box.Represents ((P.branches h).map Ready.box) (fiber E h) := by
    rw [P.boxes_eq h]
    exact Partition.partitionBoxes_represents hb
  have hret : Box.Retained ((P.branches h).map Ready.box) := by
    rw [P.boxes_eq h]
    exact Partition.partitionBoxes_retained hb
  exact boundedExecution_classify hrep hret (P.prepTime h)

/-- Emptiness is decided deterministically: `(P.exec h).decision = .empty ↔ fiber E h = ∅`. -/
theorem PreparedFamily.decision_empty_iff {E : Matrix (Fin k) (Fin m) ℤ} (P : PreparedFamily E)
    {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h)) :
    (P.exec h).decision = .empty ↔ fiber E h = ∅ := by
  have hc := P.classify hb
  constructor
  · intro he
    rw [he] at hc
    exact hc
  · intro hS
    exact hc.unique hS

/-- Exact uniform output on every bounded nonempty fiber `fiber E h`. -/
theorem PreparedFamily.uniform {E : Matrix (Fin k) (Fin m) ℤ} (P : PreparedFamily E)
    {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h)) (hne : (fiber E h).Nonempty) :
    UniformOutput fairBits (P.exec h).sample (fiber E h) := by
  have hrep : Box.Represents ((P.branches h).map Ready.box) (fiber E h) := by
    rw [P.boxes_eq h]
    exact Partition.partitionBoxes_represents hb
  exact boundedExecution_uniform hrep hne (P.prepTime h)

/-- Almost sure termination on every bounded nonempty fiber `fiber E h`. -/
theorem PreparedFamily.halts {E : Matrix (Fin k) (Fin m) ℤ} (P : PreparedFamily E)
    {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h)) (hne : (fiber E h).Nonempty) :
    fairBits {ω | (P.exec h).sample ω = none} = 0 := by
  have hrep : Box.Represents ((P.branches h).map Ready.box) (fiber E h) := by
    rw [P.boxes_eq h]
    exact Partition.partitionBoxes_represents hb
  exact boundedExecution_halts hrep hne (P.prepTime h)

/-- Uniform single-trial cost bound for `P.branches h` across all inputs `h`. -/
theorem PreparedFamily.trial_cost_le {E : Matrix (Fin k) (Fin m) ℤ} (P : PreparedFamily E) :
    ∃ C : ℕ, ∀ (h : Fin k → ℤ) (ω : Cost.Stream),
      (sampler (P.branches h)).cost ω ≤ C * inputLen h := by
  refine ⟨uniformTrialConst (poolMaxWeight P.codePool) (Partition.maxBoxCount E) * P.lenConst,
    fun h ω => ?_⟩
  rw [Nat.mul_assoc]
  have hn : 1 ≤ P.lenConst * inputLen h :=
    Nat.mul_le_mul P.lenConst_pos (one_le_inputLen h)
  exact sampler_cost_le_uniform
    (P.branches_length_le h)
    (fun r hr => weight_le_poolMaxWeight (P.codes_mem h r hr))
    hn
    (P.tape_len_le h)
    ω

/-- Uniform workspace bound for `P.branches h` across all inputs `h`. -/
theorem PreparedFamily.space_le {E : Matrix (Fin k) (Fin m) ℤ} (P : PreparedFamily E) :
    ∃ C : ℕ, ∀ (h : Fin k → ℤ) (ω : Cost.Stream),
      spaceBudget (P.branches h) ω ≤ C * inputLen h := by
  refine ⟨uniformSpaceConst (poolMaxWidth P.codePool) (poolMaxWeight P.codePool)
      (Partition.maxBoxCount E) * P.lenConst, fun h ω => ?_⟩
  rw [Nat.mul_assoc]
  have hn : 1 ≤ P.lenConst * inputLen h :=
    Nat.mul_le_mul P.lenConst_pos (one_le_inputLen h)
  exact spaceBudget_le_uniform
    (P.branches_length_le h)
    (fun r hr => width_le_poolMaxWidth (P.codes_mem h r hr))
    (fun r hr => weight_le_poolMaxWeight (P.codes_mem h r hr))
    hn
    (P.tape_len_le h)
    ω

/-- Expected sampling cost is `O_E(L)` on every bounded nonempty fiber `fiber E h`. -/
theorem PreparedFamily.sample_linear {E : Matrix (Fin k) (Fin m) ℤ} (P : PreparedFamily E) :
    ∃ C : ℕ, ∀ (h : Fin k → ℤ), Bornology.IsBounded (relax E h) → (fiber E h).Nonempty →
      ∫⁻ ω, (P.exec h).sampleCost ω ∂fairBits ≤ ((C * inputLen h : ℕ) : ℝ≥0∞) := by
  obtain ⟨K_trial, hK⟩ := P.trial_cost_le
  refine ⟨Uniform.trialFactor E * K_trial, fun h hb hne => ?_⟩
  have hne_rs : P.branches h ≠ [] := by
    intro h0
    have hnil : Partition.partitionBoxes E h = [] := by
      rw [← P.boxes_eq h, h0]; rfl
    exact hne.ne_empty ((Partition.partitionBoxes_eq_nil_iff hb).2 hnil)
  unfold PreparedFamily.exec
  rw [boundedExecution_of_ne_nil (P.prepTime h) hne_rs]
  dsimp only [Execution.ofTrial]
  have hT : ∀ ω, (sampler (P.branches h)).result ω =
      Padding.decode (Partition.partitionBoxes E h)
        (takeBits ω (Padding.wordLen (Partition.partitionBoxes E h))) := by
    intro ω
    rw [← P.boxes_eq h]
    exact (sampler_spec (P.branches h) ω).2
  have hbound := Uniform.partition_lintegral_totalCost_le_nat hb hne hT (hK h)
  simpa [Nat.mul_assoc] using hbound

/-- Expected total time (preparation/classification plus sampling) is `O_E(L)` on every bounded
fiber `fiber E h` (empty or nonempty). -/
theorem PreparedFamily.totalTime_linear {E : Matrix (Fin k) (Fin m) ℤ} (P : PreparedFamily E) :
    ∃ C : ℕ, ∀ (h : Fin k → ℤ), Bornology.IsBounded (relax E h) →
      ∫⁻ ω, totalTime (P.exec h) ω ∂fairBits ≤ ((C * inputLen h : ℕ) : ℝ≥0∞) := by
  obtain ⟨C_samp, hC_samp⟩ := P.sample_linear
  refine ⟨P.prepConst + C_samp, fun h hb => ?_⟩
  by_cases hne : (fiber E h).Nonempty
  · have h1 := lintegral_totalTime_le (P.exec h) (hC_samp h hb hne)
    refine h1.trans ?_
    have hp : ((P.exec h).decideCost : ℝ≥0∞) ≤ ((P.prepConst * inputLen h : ℕ) : ℝ≥0∞) := by
      simp only [PreparedFamily.exec, boundedExecution_decideCost]
      exact_mod_cast P.prepTime_le h
    calc ((P.exec h).decideCost : ℝ≥0∞) + ((C_samp * inputLen h : ℕ) : ℝ≥0∞)
        ≤ ((P.prepConst * inputLen h : ℕ) : ℝ≥0∞) + ((C_samp * inputLen h : ℕ) : ℝ≥0∞) :=
          add_le_add_left hp _
      _ = (((P.prepConst + C_samp) * inputLen h : ℕ) : ℝ≥0∞) := by
          rw [Nat.add_mul, Nat.cast_add]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hnil : P.branches h = [] := by
      have hpb : Partition.partitionBoxes E h = [] :=
        (Partition.partitionBoxes_eq_nil_iff hb).1 hne
      rw [← P.boxes_eq h] at hpb
      exact List.map_eq_nil_iff.1 hpb
    have htot : ∀ ω, totalTime (P.exec h) ω = (P.prepTime h : ℝ≥0∞) := fun ω => by
      simp [PreparedFamily.exec, hnil, totalTime]
    simp_rw [htot]
    rw [lintegral_const, measure_univ, mul_one]
    have hle : P.prepTime h ≤ (P.prepConst + C_samp) * inputLen h :=
      (P.prepTime_le h).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    exact_mod_cast hle

/-- Full `SamplerSpec` on the subtype of bounded right-hand sides `{h // IsBounded (relax E h)}`
for any `PreparedFamily E`. -/
theorem PreparedFamily.samplerSpec {E : Matrix (Fin k) (Fin m) ℤ} (P : PreparedFamily E) :
    SamplerSpec (fun h : {h : Fin k → ℤ // Bornology.IsBounded (relax E h)} => fiber E h.1)
      (fun h => inputLen h.1) (fun h => P.exec h.1) where
  classify h := P.classify h.2
  decide_linear := ⟨P.prepConst, fun h => by
    simp only [PreparedFamily.exec, boundedExecution_decideCost]
    exact P.prepTime_le h.1⟩
  uniform h _ hne := P.uniform h.2 hne
  halts h _ hne := P.halts h.2 hne
  sample_linear := by
    obtain ⟨C, hC⟩ := P.sample_linear
    exact ⟨C, fun h _ hne => hC h.1 h.2 hne⟩

/-! ## Canonical per-branch tape construction for `Partition.partitionAffineBoxes` -/

/-- Canonical track count for a `TrialCost.Layout` with `d` box coordinates and `m` outputs. -/
def canonWidth (d m : ℕ) : ℕ := 1 + 4 * d + 3 * m + 1

instance canonWidth_neZero (d m : ℕ) : NeZero (canonWidth d m) :=
  ⟨by unfold canonWidth; omega⟩

/-- Concrete track assignment for `TrialCost.Slot d m` into `Fin (canonWidth d m)`, keeping track
`0` reserved for the start-of-tape mark. -/
def canonSlotIdx (d m : ℕ) : TrialCost.Slot d m → Fin (canonWidth d m)
  | .wid j => ⟨1 + j.val, by unfold canonWidth; omega⟩
  | .off r => ⟨1 + d + r.val, by unfold canonWidth; omega⟩
  | .dec j => ⟨1 + d + m + j.val, by unfold canonWidth; omega⟩
  | .mask j => ⟨1 + 2 * d + m + j.val, by unfold canonWidth; omega⟩
  | .field j => ⟨1 + 3 * d + m + j.val, by unfold canonWidth; omega⟩
  | .num r => ⟨1 + 4 * d + m + r.val, by unfold canonWidth; omega⟩
  | .out r => ⟨1 + 4 * d + 2 * m + r.val, by unfold canonWidth; omega⟩
  | .tmp => ⟨1 + 4 * d + 3 * m, by unfold canonWidth; omega⟩

theorem canonSlotIdx_injective (d m : ℕ) : Function.Injective (canonSlotIdx d m) := by
  intro s₁ s₂ h
  have hv := congrArg Fin.val h
  cases s₁ <;> cases s₂ <;> simp only [canonSlotIdx] at hv
  all_goals first
    | (congr 1; exact Fin.ext (by omega))
    | rfl
    | omega

theorem canonSlotIdx_ne_zero (d m : ℕ) (s : TrialCost.Slot d m) : canonSlotIdx d m s ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  cases s <;> simp [canonSlotIdx] at hv

/-- Canonical `TrialCost.Layout` for any `(d, m)`. -/
def canonLayout (d m : ℕ) : TrialCost.Layout (canonWidth d m) d m where
  idx := canonSlotIdx d m
  inj := canonSlotIdx_injective d m
  ne_zero := canonSlotIdx_ne_zero d m

/-- Signed integer value stored on track `t` of a canonical box tape. -/
def canonTrackVal {d m : ℕ} (B : TrialCost.BoxData d m) (t : Fin (canonWidth d m)) : ℤ :=
  if h1 : 1 ≤ t.val ∧ t.val < 1 + d then
    (B.width ⟨t.val - 1, by omega⟩ : ℤ)
  else if h2 : 1 + d ≤ t.val ∧ t.val < 1 + d + m then
    B.offset ⟨t.val - (1 + d), by omega⟩
  else 0

/-- Marked `n`-cell tape encoding `B : TrialCost.BoxData d m` on `canonLayout d m`. -/
def canonBoxTape {d m : ℕ} (n : ℕ) (B : TrialCost.BoxData d m) :
    List (Arithmetic.Cell (canonWidth d m)) :=
  List.ofFn fun i : Fin n => fun t : Fin (canonWidth d m) =>
    if t.val = 0 then decide (i.val = 0)
    else (Arithmetic.tcBits n (canonTrackVal B t)).getD i.val false

@[simp] theorem length_canonBoxTape {d m : ℕ} (n : ℕ) (B : TrialCost.BoxData d m) :
    (canonBoxTape n B).length = n := List.length_ofFn

theorem marked_canonBoxTape {d m : ℕ} {n : ℕ} (hn : 0 < n) (B : TrialCost.BoxData d m) :
    Arithmetic.Marked (canonBoxTape n B) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  refine ⟨_, _, List.ofFn_succ, by simp, fun c hc => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
  simp

theorem track_canonBoxTape {d m : ℕ} (n : ℕ) (B : TrialCost.BoxData d m)
    {t : Fin (canonWidth d m)} (ht : t ≠ 0) :
    Arithmetic.track t (canonBoxTape n B) = Arithmetic.tcBits n (canonTrackVal B t) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [canonBoxTape, Arithmetic.track, ht, List.getD_eq_getElem?_getD]

theorem encodes_canonBoxTape {d m : ℕ} {F : TrialCost.Shape d m} {B : TrialCost.BoxData d m}
    {n : ℕ} (hn : 0 < n) (hfit : TrialCost.Fits F B n) :
    TrialCost.Encodes (canonLayout d m) B (canonBoxTape n B) := by
  refine ⟨marked_canonBoxTape hn B, fun j => ?_, fun r => ?_⟩
  · have ht := (canonLayout d m).ne_zero (.wid j)
    rw [Arithmetic.num, track_canonBoxTape n B ht]
    have hval : canonTrackVal B ((canonLayout d m).idx (.wid j)) = (B.width j : ℤ) := by
      have hj : j.val < d := j.isLt
      simp [canonLayout, canonSlotIdx, canonTrackVal, hj]
    rw [hval]
    refine Arithmetic.sval_tcBits hn ⟨?_, hfit.1 j⟩
    have : (0 : ℤ) ≤ 2 ^ (n - 1) := by positivity
    omega
  · have ht := (canonLayout d m).ne_zero (.off r)
    rw [Arithmetic.num, track_canonBoxTape n B ht]
    have hval : canonTrackVal B ((canonLayout d m).idx (.off r)) = B.offset r := by
      have hr : r.val < m := r.isLt
      dsimp only [canonLayout, canonSlotIdx, canonTrackVal]
      split_ifs with h1 h2
      · omega
      · congr 1
        ext
        dsimp
        omega
      · omega
    rw [hval]
    have hsum_nn : 0 ≤ ∑ j, |F.linear r j| * (2 * (B.width j : ℤ)) :=
      Finset.sum_nonneg fun j _ => by positivity
    have habs : |B.offset r| < 2 ^ (n - 1) := lt_of_le_of_lt (by linarith) (hfit.2 r)
    rw [abs_lt] at habs
    exact Arithmetic.sval_tcBits hn ⟨habs.1.le, habs.2⟩

/-- Extra bit headroom needed beyond `intLen ≤ M` so that every intermediate numerator
`g_r + ∑_j G_{rj} y_j` fits in `M + shapeMargin F` bits for `TrialCost.Fits`. -/
def shapeMargin {d m : ℕ} (F : TrialCost.Shape d m) : ℕ :=
  (1 + 2 * Finset.univ.sup (fun r : Fin m => ∑ j : Fin d, (F.linear r j).natAbs)).size

theorem fits_of_intLen_le {d m : ℕ} (F : TrialCost.Shape d m) (B : TrialCost.BoxData d m)
    {M n : ℕ} (hM : 1 ≤ M) (hn : M + shapeMargin F ≤ n)
    (hoff : ∀ r, intLen (B.offset r) ≤ M)
    (hwid : ∀ j, intLen (B.width j : ℤ) ≤ M) :
    TrialCost.Fits F B n := by
  have hMle : M - 1 ≤ n - 1 := by omega
  have hwid_lt : ∀ j, (B.width j : ℤ) < 2 ^ (M - 1) := fun j => by
    have h1 := natAbs_lt_two_pow_intLen (B.width j : ℤ)
    have h2 : intLen (B.width j : ℤ) - 1 ≤ M - 1 := Nat.sub_le_sub_right (hwid j) 1
    have h3 : (B.width j) < 2 ^ (M - 1) := by
      simpa using h1.trans_le (Nat.pow_le_pow_right (by norm_num) h2)
    exact_mod_cast h3
  have hoff_lt : ∀ r, |B.offset r| < 2 ^ (M - 1) := fun r => by
    have h1 := natAbs_lt_two_pow_intLen (B.offset r)
    have h2 : intLen (B.offset r) - 1 ≤ M - 1 := Nat.sub_le_sub_right (hoff r) 1
    have h3 : (B.offset r).natAbs < 2 ^ (M - 1) :=
      h1.trans_le (Nat.pow_le_pow_right (by norm_num) h2)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h3
  refine ⟨fun j => (hwid_lt j).trans_le (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hMle),
    fun r => ?_⟩
  have hsum : ∑ j : Fin d, |F.linear r j| * (2 * (B.width j : ℤ)) ≤
      (2 * ∑ j : Fin d, ((F.linear r j).natAbs : ℤ)) * (2 ^ (M - 1) : ℤ) := by
    calc ∑ j : Fin d, |F.linear r j| * (2 * (B.width j : ℤ))
        ≤ ∑ j : Fin d, |F.linear r j| * (2 * (2 ^ (M - 1) : ℤ)) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (by linarith [hwid_lt j]) (abs_nonneg _)
      _ = ((2 : ℤ) * ∑ j : Fin d, ((F.linear r j).natAbs : ℤ)) * (2 ^ (M - 1) : ℤ) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Int.abs_eq_natAbs]
          ring
  have hsup : ∑ j : Fin d, (F.linear r j).natAbs ≤
      Finset.univ.sup (fun r' : Fin m => ∑ j : Fin d, (F.linear r' j).natAbs) :=
    Finset.le_sup (f := fun r' : Fin m => ∑ j : Fin d, (F.linear r' j).natAbs) (Finset.mem_univ r)
  have hpow_nat : 1 + 2 * Finset.univ.sup (fun r' : Fin m => ∑ j : Fin d, (F.linear r' j).natAbs) ≤
      2 ^ shapeMargin F := (Nat.lt_size_self _).le
  have hcoef : (1 : ℤ) + 2 * ∑ j : Fin d, ((F.linear r j).natAbs : ℤ) ≤ 2 ^ shapeMargin F := by
    have hnat : 1 + 2 * ∑ j : Fin d, (F.linear r j).natAbs ≤ 2 ^ shapeMargin F :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsup) 1).trans hpow_nat
    exact_mod_cast hnat
  have h2pos : (0 : ℤ) ≤ 2 ^ (M - 1) := by positivity
  have hexp : shapeMargin F + (M - 1) ≤ n - 1 := by omega
  calc |B.offset r| + ∑ j, |F.linear r j| * (2 * (B.width j : ℤ))
      < (2 ^ (M - 1) : ℤ) + (2 * ∑ j : Fin d, ((F.linear r j).natAbs : ℤ)) * (2 ^ (M - 1) : ℤ) :=
        add_lt_add_of_lt_of_le (hoff_lt r) hsum
    _ = (1 + 2 * ∑ j : Fin d, ((F.linear r j).natAbs : ℤ)) * (2 ^ (M - 1) : ℤ) := by ring
    _ ≤ (2 ^ shapeMargin F : ℤ) * (2 ^ (M - 1) : ℤ) :=
        mul_le_mul_of_nonneg_right hcoef h2pos
    _ = (2 ^ (shapeMargin F + (M - 1)) : ℤ) := by rw [pow_add]
    _ ≤ (2 ^ (n - 1) : ℤ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hexp

/-- Fixed `TrialCost.Shape` associated to a `(S, l)` pair for a fixed matrix `E`. -/
noncomputable def shapeOfPair (E : Matrix (Fin k) (Fin m) ℤ)
    (S : Finset (Fin m)) (l : List (Fin m)) (hl : ∀ i, i ∈ l) :
    TrialCost.Shape (Order.select (Vertices.cmat ℚ (Branches.augMat E S)) l).length m :=
  let P := Order.recovery (Vertices.cmat ℚ (Branches.augMat E S)) hl
  ⟨P.coefNum, P.den, P.den_pos⟩

/-- Fixed `Code m` associated to a `(S, l)` pair (`S : Finset (Fin m)`, `l : List (Fin m)` covering
all coordinates) for a fixed matrix `E`. -/
noncomputable def codeOfPair (E : Matrix (Fin k) (Fin m) ℤ)
    (S : Finset (Fin m)) (l : List (Fin m)) (hl : ∀ i, i ∈ l) : Code m :=
  let d := (Order.select (Vertices.cmat ℚ (Branches.augMat E S)) l).length
  let F := shapeOfPair E S l hl
  let Λ := canonLayout d m
  let hK := hasCode Λ F
  Code.ofTrial Λ F (Classical.choose hK) (Classical.choose_spec hK)

/-- Finite list of all `(S, l)` pairs with `l` a permutation of `List.finRange m`. -/
noncomputable def allShapePairs (m : ℕ) : List (Finset (Fin m) × List (Fin m)) :=
  (Finset.univ.toList).flatMap fun S =>
    ((List.finRange m).permutations).map fun l => (S, l)

theorem mem_allShapePairs {m : ℕ} (S : Finset (Fin m)) {l : List (Fin m)}
    (hl : l.Perm (List.finRange m)) : (S, l) ∈ allShapePairs m := by
  unfold allShapePairs
  rw [List.mem_flatMap]
  refine ⟨S, Finset.mem_toList.2 (Finset.mem_univ S), ?_⟩
  exact List.mem_map.2 ⟨l, List.mem_permutations.2 hl, rfl⟩

/-- Fixed finite pool of all `Code m`s that can ever appear among the leaves of
`Partition.partitionAffineBoxes E h` for any right-hand side `h`. -/
noncomputable def matrixCodePool (E : Matrix (Fin k) (Fin m) ℤ) : List (Code m) :=
  (allShapePairs m).filterMap fun p =>
    if hl : ∀ i, i ∈ p.2 then some (codeOfPair E p.1 p.2 hl) else none

theorem codeOfPair_mem_matrixCodePool (E : Matrix (Fin k) (Fin m) ℤ)
    (S : Finset (Fin m)) {l : List (Fin m)} (hperm : l.Perm (List.finRange m))
    (hl : ∀ i, i ∈ l) :
    codeOfPair E S l hl ∈ matrixCodePool E := by
  unfold matrixCodePool
  rw [List.mem_filterMap]
  refine ⟨(S, l), mem_allShapePairs S hperm, ?_⟩
  simp [hl]

/-- Uniform extra headroom across all fixed branch shapes of `E`. -/
noncomputable def matrixTrialMargin (E : Matrix (Fin k) (Fin m) ℤ) : ℕ :=
  ((allShapePairs m).filterMap fun p =>
    if hl : ∀ i, i ∈ p.2 then some (shapeMargin (shapeOfPair E p.1 p.2 hl)) else none).foldr max 0

theorem shapeMargin_le_matrixTrialMargin (E : Matrix (Fin k) (Fin m) ℤ)
    (S : Finset (Fin m)) {l : List (Fin m)} (hperm : l.Perm (List.finRange m))
    (hl : ∀ i, i ∈ l) :
    shapeMargin (shapeOfPair E S l hl) ≤ matrixTrialMargin E :=
  le_foldr_max (List.mem_filterMap.2 ⟨(S, l), mem_allShapePairs S hperm, by simp [hl]⟩)

/-- Construct a `Ready m` branch tape for a leaf node `n` of `Partition.retainedLeaves E h`,
given that its offsets and widths have `intLen ≤ M` (`1 ≤ M`). -/
noncomputable def readyOfLeaf (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ)
    (n : Branches.Node m) {M : ℕ} (hM : 1 ≤ M)
    (hoff : ∀ i, intLen ((Partition.leafAffineBox E h n).offset i) ≤ M)
    (hwid : ∀ t, intLen ((Partition.leafAffineBox E h n).width t : ℤ) ≤ M) : Ready m :=
  let l := Partition.leafOrder E h n
  let hl : ∀ i, i ∈ l := Order.mem_order _
  let hperm : l.Perm (List.finRange m) := Order.perm_order _
  let d := (Order.select (Vertices.cmat ℚ (Branches.augMat E n.fixed)) l).length
  let F := shapeOfPair E n.fixed l hl
  let Λ := canonLayout d m
  let hK := hasCode Λ F
  let B_aff := Partition.leafAffineBox E h n
  let B : TrialCost.BoxData d m :=
    { width := B_aff.width
      width_pos := B_aff.width_pos
      offset := B_aff.offset }
  let len := M + matrixTrialMargin E
  have hmargin : shapeMargin F ≤ matrixTrialMargin E :=
    shapeMargin_le_matrixTrialMargin E n.fixed hperm hl
  have hfit : TrialCost.Fits F B len :=
    fits_of_intLen_le F B hM (Nat.add_le_add_left hmargin M) hoff hwid
  Ready.ofTrial Λ F (Classical.choose hK) (Classical.choose_spec hK) (canonBoxTape len B) B
    (encodes_canonBoxTape (by omega) hfit) ((length_canonBoxTape len B).symm ▸ hfit)

theorem readyOfLeaf_box (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ)
    (n : Branches.Node m) {M : ℕ} (hM : 1 ≤ M)
    (hoff : ∀ i, intLen ((Partition.leafAffineBox E h n).offset i) ≤ M)
    (hwid : ∀ t, intLen ((Partition.leafAffineBox E h n).width t : ℤ) ≤ M) :
    (readyOfLeaf E h n hM hoff hwid).box = Partition.leafBox E h n := rfl

theorem readyOfLeaf_code_mem (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ)
    (n : Branches.Node m) {M : ℕ} (hM : 1 ≤ M)
    (hoff : ∀ i, intLen ((Partition.leafAffineBox E h n).offset i) ≤ M)
    (hwid : ∀ t, intLen ((Partition.leafAffineBox E h n).width t : ℤ) ≤ M) :
    (readyOfLeaf E h n hM hoff hwid).code ∈ matrixCodePool E :=
  codeOfPair_mem_matrixCodePool E n.fixed (Order.perm_order _) (Order.mem_order _)

theorem readyOfLeaf_length (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ)
    (n : Branches.Node m) {M : ℕ} (hM : 1 ≤ M)
    (hoff : ∀ i, intLen ((Partition.leafAffineBox E h n).offset i) ≤ M)
    (hwid : ∀ t, intLen ((Partition.leafAffineBox E h n).width t : ℤ) ≤ M) :
    (readyOfLeaf E h n hM hoff hwid).cs.length = M + matrixTrialMargin E :=
  length_canonBoxTape _ _

/-- Build a full `PreparedFamily E` from any deterministic linear-time preparation procedure
yielding `Partition.partitionAffineBoxes E h` with `intLen ≤ inputLen h + pad_E`. -/
noncomputable def preparedFamilyOfBounds (E : Matrix (Fin k) (Fin m) ℤ)
    (prepTime : (Fin k → ℤ) → ℕ) (prepConst pad_E : ℕ)
    (hprep : ∀ h, prepTime h ≤ prepConst * inputLen h)
    (hbits : ∀ h (B : AffineBox m), B ∈ Partition.partitionAffineBoxes E h →
      (∀ i, intLen (B.offset i) ≤ inputLen h + pad_E) ∧
      (∀ t, intLen (B.width t : ℤ) ≤ inputLen h + pad_E)) :
    PreparedFamily E where
  prepTime := prepTime
  branches h :=
    (Partition.retainedLeaves E h).attach.map fun ⟨n, hn⟩ =>
      have hmem : Partition.leafAffineBox E h n ∈ Partition.partitionAffineBoxes E h :=
        List.mem_map_of_mem hn
      have hb := hbits h _ hmem
      readyOfLeaf E h n (by have := one_le_inputLen h; omega) hb.1 hb.2
  codePool := matrixCodePool E
  prepConst := prepConst
  lenConst := 1 + pad_E + matrixTrialMargin E
  lenConst_pos := by omega
  prepTime_le := hprep
  boxes_eq h := by
    rw [List.map_map, Partition.partitionBoxes_eq_map_leafBox]
    have hcomp : (Ready.box ∘ fun x : {n // n ∈ Partition.retainedLeaves E h} =>
        readyOfLeaf E h x.1 (by have := one_le_inputLen h; omega)
          (hbits h _ (List.mem_map_of_mem x.2)).1
          (hbits h _ (List.mem_map_of_mem x.2)).2) =
        fun x => Partition.leafBox E h x.1 := funext fun _ => rfl
    rw [hcomp]
    change ((Partition.retainedLeaves E h).attach.map (Partition.leafBox E h ∘ Subtype.val)) = _
    rw [← List.map_map, List.attach_map_subtype_val]
  codes_mem h r hr := by
    rcases List.mem_map.1 hr with ⟨⟨n, hn⟩, _, rfl⟩
    exact readyOfLeaf_code_mem E h n _ _ _
  tape_len_le h r hr := by
    rcases List.mem_map.1 hr with ⟨⟨n, hn⟩, _, rfl⟩
    rw [readyOfLeaf_length]
    have hL : 1 ≤ inputLen h := one_le_inputLen h
    nlinarith

end PartitionBounded

/-! ## Standard form: connecting the deterministic preparation program -/

section StandardForm

variable {k m : ℕ}

/-- Canonical encoded input tape of `Prepare.prepareProg E` on right-hand side `h`. -/
noncomputable def prepInput (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) : Cost.Tape :=
  ⟨[], Arithmetic.physR (Prepare.initTape k m (Branches.kernelDim E) (Partition.maxBoxCount E)
    (inputLen h) h), false⟩

/-- Fixed all-zero stream; `Prepare.prepareProg` draws no random bits, so any stream works. -/
def zeroStream : Cost.Stream := fun _ => false

/-- Linear-time constant `C_E` of `Prepare.prepareProg E`. -/
noncomputable def prepConstOf (E : Matrix (Fin k) (Fin m) ℤ) : ℕ :=
  Classical.choose (Prepare.prepareProg_runs E)

theorem prepConstOf_spec (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) :
    ∃ cs_out time,
      Cost.Runs (Prepare.prepareProg E) (prepInput E h) zeroStream
        ⟨Arithmetic.rest cs_out [], [], decide (Partition.partitionBoxes E h ≠ [])⟩ 0 time ∧
      time ≤ prepConstOf E * inputLen h ∧
      Prepare.decodeBoxes E cs_out = Partition.partitionAffineBoxes E h :=
  Classical.choose_spec (Prepare.prepareProg_runs E) h [] false zeroStream

/-- Output cells written by `Prepare.prepareProg E` on input `h`. -/
noncomputable def prepOut (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) :=
  Classical.choose (prepConstOf_spec E h)

/-- Exact deterministic bit time of `Prepare.prepareProg E` on input `h`. -/
noncomputable def prepTimeOf (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) : ℕ :=
  Classical.choose (Classical.choose_spec (prepConstOf_spec E h))

theorem prepTimeOf_spec (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) :
    Cost.Runs (Prepare.prepareProg E) (prepInput E h) zeroStream
        ⟨Arithmetic.rest (prepOut E h) [], [], decide (Partition.partitionBoxes E h ≠ [])⟩ 0
        (prepTimeOf E h) ∧
      prepTimeOf E h ≤ prepConstOf E * inputLen h ∧
      Prepare.decodeBoxes E (prepOut E h) = Partition.partitionAffineBoxes E h :=
  Classical.choose_spec (Classical.choose_spec (prepConstOf_spec E h))

/-- The preparation is deterministic: it reads no random bits, so it runs identically on every
stream `ω`. -/
theorem prepTimeOf_runs (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) (ω : Cost.Stream) :
    Cost.Runs (Prepare.prepareProg E) (prepInput E h) ω
      ⟨Arithmetic.rest (prepOut E h) [], [], decide (Partition.partitionBoxes E h ≠ [])⟩ 0
      (prepTimeOf E h) :=
  (prepTimeOf_spec E h).1.replay fun _ hi => absurd hi (Nat.not_lt_zero _)

/-! ## Adding empty tracks to every cell

`widenProg w e` turns a marked tape at rest with cells of `w` tracks into the same tape with `e`
more tracks per cell, all `false`. A loop body with one state bit just left of the head first walks
left to the marked cell, rewriting every cell on the way with its zero tracks, and then walks right
to the rest position. `widenProg_reach` gives the exact bit time `widenTime w e n` on `n` cells. -/

section Widen

open LinearFiber.Cost LinearFiber.Arithmetic

variable {w : ℕ} (e : ℕ)

/-- The cell `c` followed by `e` tracks set to `false`. -/
def widenCell (c : Cell w) : Cell (w + e) := Fin.append c fun _ => false

theorem widenCell_castAdd (c : Cell w) (t : Fin w) : widenCell e c (Fin.castAdd e t) = c t :=
  Fin.append_left _ _ t

theorem enc_widenCell (c : Cell w) : (widenCell e c).enc = c.enc ++ List.replicate e false := by
  simp [widenCell, Cell.enc, List.ofFn_fin_append, List.ofFn_const]

theorem track_castAdd_map_widenCell (t : Fin w) (cs : List (Cell w)) :
    track (Fin.castAdd e t) (cs.map (widenCell e)) = track t cs := by
  simp [track, Function.comp_def, widenCell_castAdd]

theorem num_castAdd_map_widenCell (t : Fin w) (cs : List (Cell w)) :
    num (Fin.castAdd e t) (cs.map (widenCell e)) = num t cs := by
  simp only [num, track_castAdd_map_widenCell]

variable [NeZero w]

theorem widenCell_zero (c : Cell w) : widenCell e c 0 = c 0 := by
  have : (0 : Fin (w + e)) = Fin.castAdd e 0 := Fin.ext rfl
  rw [this, widenCell_castAdd]

theorem neZero_add_right : NeZero (w + e) :=
  ⟨by have := NeZero.pos w; omega⟩

attribute [local instance] neZero_add_right

theorem marked_map_widenCell {cs : List (Cell w)} (h : Marked cs) :
    Marked (cs.map (widenCell e)) := by
  obtain ⟨m, u, rfl, hm, hu⟩ := h
  refine ⟨widenCell e m, u.map (widenCell e), rfl, by rw [widenCell_zero, hm], fun c hc => ?_⟩
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
  rw [widenCell_zero, hu c' hc']

/-- Walking right: step over one widened cell. -/
def widenFwd : Prog := .seq (moveR (w + e)) (pushL [true])

/-- Walking left: read the cell on the left, write it back widened on the right, and keep in the
state whether it was the marked cell. -/
def widenBwd : Prog :=
  decodeL w fun bits =>
    .seq (pushs (widenCell e (Cell.dec w bits.reverse)).enc) (pushL [Cell.dec w bits.reverse 0])

/-- The loop body: the state bit (`true` once the marked cell is passed) selects the direction. -/
def widenBody : Prog :=
  decodeL 1 fun q => if q.headD false then widenFwd (w := w) e else widenBwd (w := w) e

/-- The whole program, from and to the rest position. -/
def widenProg : Prog :=
  .seq (pushL [false]) (.seq (.seq (widenBody (w := w) e) (.scan (widenBody (w := w) e)))
    (decodeL 1 fun _ => .skip))

/-- Bit steps of `widenProg` on `n` cells. -/
def widenTime (w e n : ℕ) : ℕ := n * (6 * w + 2 * e + 14) + 6

theorem reach_widenFwd_body (c : Cell (w + e)) (P : List (Cell (w + e))) (R E : List Bool) :
    Reach (widenBody (w := w) e) (true :: (physL P ++ E)) (c.enc ++ R)
      (At (true :: (physL (c :: P) ++ E)) R) (w + e + 6) := by
  have hf : Reach (widenFwd (w := w) e) (physL P ++ E) (c.enc ++ R)
      (At (true :: (physL (c :: P) ++ E)) R) (w + e + 2) := by
    have h₁ := reach_moveR' (l := c.enc) (n := w + e) (by simp) (physL P ++ E) R
    have h₂ := reach_pushL [true] (c.enc.reverse ++ (physL P ++ E)) R
    exact (h₁.seq h₂).mono (fun t ht => by simpa [List.append_assoc] using ht) (by simp)
  have := reach_decodeL' (f := fun q => if q.headD false then widenFwd (w := w) e
    else widenBwd (w := w) e) (l := [true]) (k := 1) rfl (L := physL P ++ E) hf
  exact this.mono (fun _ h => h) (by omega)

theorem reach_widenBwd_body (c : Cell w) (L : List (Cell w)) (R E : List Bool) :
    Reach (widenBody (w := w) e) (false :: (physL (c :: L) ++ E)) R
      (At (c 0 :: (physL L ++ E)) ((widenCell e c).enc ++ R)) (5 * w + e + 6) := by
  have hg : Reach (.seq (pushs (widenCell e (Cell.dec w c.enc.reverse.reverse)).enc)
      (pushL [Cell.dec w c.enc.reverse.reverse 0])) (physL L ++ E) R
      (At (c 0 :: (physL L ++ E)) ((widenCell e c).enc ++ R)) (w + e + 2) := by
    rw [List.reverse_reverse, Cell.dec_enc]
    have h₁ := reach_pushs (widenCell e c).enc (physL L ++ E) R
    have h₂ := reach_pushL [c 0] (physL L ++ E) ((widenCell e c).enc ++ R)
    exact (h₁.seq h₂).mono (fun t ht => by simpa using ht) (by simp)
  have hb := reach_decodeL' (f := fun bits =>
    Prog.seq (pushs (widenCell e (Cell.dec w bits.reverse)).enc)
      (pushL [Cell.dec w bits.reverse 0])) (l := c.enc.reverse) (k := w) (by simp)
    (L := physL L ++ E) hg
  have : Reach (widenBody (w := w) e) ([false] ++ (c.enc.reverse ++ (physL L ++ E))) R
      (At (c 0 :: (physL L ++ E)) ((widenCell e c).enc ++ R)) (4 * 1 + (4 * w + (w + e + 2))) :=
    reach_decodeL' (f := fun q => if q.headD false then widenFwd (w := w) e
      else widenBwd (w := w) e) (l := [false]) (k := 1) rfl hb
  rw [physL_cons, List.append_assoc]
  exact this.mono (fun _ h => h) (by omega)

theorem physR_cons_ne_nil {v : ℕ} [NeZero v] (c : Cell v) (R : List (Cell v)) :
    physR (c :: R) ≠ [] := by
  simp only [physR_cons, ne_eq, List.append_eq_nil_iff, not_and]
  intro hc
  have := congrArg List.length hc
  simp only [Cell.length_enc, List.length_nil] at this
  exact absurd this (NeZero.ne v)

theorem reach_widen_fwd_scan (E : List Bool) (Rw P : List (Cell (w + e))) :
    Reach (.scan (widenBody (w := w) e)) (true :: (physL P ++ E)) (physR Rw)
      (At (true :: (physL (Rw.reverse ++ P) ++ E)) []) (Rw.length * (w + e + 7) + 1) := by
  induction Rw generalizing P with
  | nil => exact (Reach.scan_done _ _).mono (fun t h => by simpa using h) (by simp)
  | cons c Rw ih =>
    have h := Reach.scan_more (physR_cons_ne_nil c Rw)
      (reach_widenFwd_body e c P (physR Rw) E) (ih (c :: P))
    exact h.mono (fun t ht => by simpa using ht) (by simp; ring)

theorem reach_widen_bwd_scan (E : List Bool) {m : Cell w} (hm : m 0 = true) (L : List (Cell w))
    (hL : ∀ c ∈ L, c 0 = false) (R : List (Cell (w + e))) (hR : R ≠ []) :
    Reach (.scan (widenBody (w := w) e)) (false :: (physL (L ++ [m]) ++ E)) (physR R)
      (At (true :: (physL (((L ++ [m]).reverse.map (widenCell e)) ++ R).reverse ++ E)) [])
      ((L.length + 1) * (5 * w + e + 7) + (R.length + L.length + 1) * (w + e + 7) + 1) := by
  have hne : physR R ≠ [] := by
    obtain ⟨c, R', rfl⟩ := List.exists_cons_of_ne_nil hR
    exact physR_cons_ne_nil c R'
  induction L generalizing R with
  | nil =>
    have h₁ := reach_widenBwd_body e m [] (physR R) E
    rw [hm] at h₁
    have h₂ := reach_widen_fwd_scan e E (widenCell e m :: R) []
    have h := Reach.scan_more hne h₁ (by simpa using h₂)
    exact h.mono (fun t ht => by simpa using ht) (by simp; ring)
  | cons c L ih =>
    have hc : c 0 = false := hL c (by simp)
    have h₁ := reach_widenBwd_body e c (L ++ [m]) (physR R) E
    rw [hc] at h₁
    have h₂ := ih (fun c' hc' => hL c' (by simp [hc'])) (widenCell e c :: R) (by simp)
      (physR_cons_ne_nil _ _)
    have h := Reach.scan_more hne (by simpa using h₁) h₂
    rw [List.cons_append, physL_cons, List.append_assoc]
    refine h.mono (fun t ht => ?_) ?_
    · simpa using ht
    · simp; ring

theorem reach_widen_body_scan (E : List Bool) {m : Cell w} (hm : m 0 = true) (L : List (Cell w))
    (hL : ∀ c ∈ L, c 0 = false) :
    Reach (.seq (widenBody (w := w) e) (.scan (widenBody (w := w) e)))
      (false :: (physL (L ++ [m]) ++ E)) []
      (At (true :: (physL ((L ++ [m]).reverse.map (widenCell e)).reverse ++ E)) [])
      ((L.length + 1) * (5 * w + e + 7) + (L.length + 1) * (w + e + 7)) := by
  cases L with
  | nil =>
    have h₁ := reach_widenBwd_body e m [] [] E
    rw [hm] at h₁
    have h₂ := reach_widen_fwd_scan e E [widenCell e m] []
    have h := h₁.seq (by simpa using h₂)
    exact h.mono (fun t ht => by simpa using ht) (by simp; ring)
  | cons c L =>
    have hc : c 0 = false := hL c (by simp)
    have h₁ := reach_widenBwd_body e c (L ++ [m]) [] E
    rw [hc] at h₁
    have h₂ := reach_widen_bwd_scan e E hm L (fun c' hc' => hL c' (by simp [hc']))
      [widenCell e c] (by simp)
    have h := h₁.seq (by simpa using h₂)
    exact h.mono (fun t ht => by simpa using ht) (by simp; ring)

/-- `widenProg` adds `e` zero tracks to every cell of a marked tape, from rest to rest. -/
theorem widenProg_reach {cs : List (Cell w)} (hcs : Marked cs) (E : List Bool) :
    Reach (widenProg (w := w) e) (rest cs E) [] (At (rest (cs.map (widenCell e)) E) [])
      (widenTime w e cs.length) := by
  obtain ⟨m, u, rfl, hm, hu⟩ := hcs
  have hL : ∀ c ∈ u.reverse, c 0 = false := fun c hc => hu c (List.mem_reverse.1 hc)
  have hrev : (m :: u).reverse = u.reverse ++ [m] := by simp
  have h₀ := reach_pushL [false] (rest (m :: u) E) []
  have h₁ := reach_widen_body_scan e E hm u.reverse hL
  have h₂ := reach_decodeL' (f := fun _ => (Prog.skip)) (l := [true]) (k := 1) rfl
    (L := physL ((u.reverse ++ [m]).reverse.map (widenCell e)).reverse ++ E) (R := [])
    (Reach.skip _ _)
  have h := h₀.seq (by simpa [rest, hrev] using h₁.seq (by simpa using h₂))
  refine h.mono (fun t ht => ?_) ?_
  · simpa [rest, List.map_reverse] using ht
  · simp [widenTime]; ring

end Widen


/-! ## Clamping a track to at least one -/

section Clamp

open LinearFiber.Cost LinearFiber.Arithmetic

open LinearFiber.Prepare

variable {w : ℕ} [NeZero w]

/-- Replace the number on track `t` by `max 1 (num t)`. -/
def clampStage (t : Fin w) (ht : t ≠ 0) : Stage w :=
  branchStage (signStage t) (affineStage 0 1 t ht)
    (branchStage (zeroStage t) (affineStage 0 1 t ht) (constBitStage false))

theorem linTime_sign (t : Fin w) : LinTime (signStage t) (11 * w + 42) := fun cs hcs =>
  ⟨by rw [signStage_out], by
    rw [signStage_time]
    have := Transducer.stageTime_le (w := w) (k := 2) (one_le_length_of_marked hcs)
    exact this.trans (le_of_eq (by ring))⟩

theorem preserves_sign (t : Fin w) (P : Fin w → Prop) : Preserves (signStage t) P :=
  fun cs _ _ _ => by rw [signStage_out]

/-- A constant for `clampStage` that does not depend on the track. -/
def clampConst (w : ℕ) : ℕ :=
  11 * w + 42 + max (36 * affBound (0 : Fin w → ℤ) 1 + 11 * w + 24)
    (11 * w + 42 + max (36 * affBound (0 : Fin w → ℤ) 1 + 11 * w + 24) 3 + 1) + 1

theorem linTime_clamp (t : Fin w) (ht : t ≠ 0) : LinTime (clampStage t ht) (clampConst w) :=
  (linTime_sign t).branch (linTime_affine _ _ t ht)
    ((linTime_zero t).branch (linTime_affine _ _ t ht) (linTime_constBit false))

theorem preserves_clamp (t : Fin w) (ht : t ≠ 0) : Preserves (clampStage t ht) (· ≠ t) :=
  (preserves_sign t _).branch (preserves_affine _ _ t ht _ (by simp))
    ((preserves_zero t _).branch (preserves_affine _ _ t ht _ (by simp))
      (preserves_constBit false _))

theorem clampStage_num (t : Fin w) (ht : t ≠ 0) {cs : List (Cell w)} (hcs : Marked cs)
    (h2 : 2 ≤ cs.length) : num t ((clampStage t ht).out cs) = max 1 (num t cs) := by
  have hne := ne_nil_of_marked hcs
  have hR : InRange cs.length (affVal (0 : Fin w → ℤ) 1 cs) := by
    have h4 : (2 : ℤ) ≤ 2 ^ (cs.length - 1) := by
      have : (2 : ℤ) ^ 1 ≤ 2 ^ (cs.length - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    simp only [InRange, affVal, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    constructor <;> linarith
  have haff : num t ((affineStage 0 1 t ht).out cs) = 1 := by
    rw [affineStage_affVal _ _ ht hne hR]; simp [affVal]
  simp only [clampStage, branchStage, signStage_out, zeroStage_out, constBitStage,
    signStage_bit t hne, zeroStage_bit]
  by_cases h₁ : num t cs < 0
  · simp only [h₁, decide_true, ↓reduceIte, haff]; omega
  · by_cases h₀ : num t cs = 0
    · have h0 : num t ((affineStage 0 1 t ht).out cs) = 1 := haff
      simp [h₀, h0]
    · simp only [h₁, h₀, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- Clamp every track of a list. -/
def clampList (ts : List {t : Fin w // t ≠ 0}) : Stage w :=
  Prepare.seqList (ts.map fun t => clampStage t.1 t.2)

theorem linTime_clampList (ts : List {t : Fin w // t ≠ 0}) :
    LinTime (clampList ts) (ts.length * clampConst w + 3) := by
  have := linTime_seqList (ts.map fun t => clampStage t.1 t.2) (clampConst w)
    (fun S hS => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hS
      exact linTime_clamp t.1 t.2)
  simpa [clampList] using this

theorem clampList_spec (ts : List {t : Fin w // t ≠ 0}) {cs : List (Cell w)} (hcs : Marked cs)
    (h2 : 2 ≤ cs.length) :
    Marked ((clampList ts).out cs) ∧ ((clampList ts).out cs).length = cs.length ∧
      (∀ t ∈ ts, num t.1 ((clampList ts).out cs) = max 1 (num t.1 cs)) ∧
      (∀ j, (∀ t ∈ ts, j ≠ t.1) → track j ((clampList ts).out cs) = track j cs) := by
  induction ts generalizing cs with
  | nil => exact ⟨hcs, rfl, fun t ht => by simp at ht, fun _ _ => rfl⟩
  | cons t ts ih =>
    have hm₁ := (clampStage t.1 t.2).marked cs hcs
    have hl₁ := ((linTime_clamp t.1 t.2) cs hcs).1
    obtain ⟨hm, hl, hnum, htr⟩ := ih hm₁ (by omega)
    have hout : (clampList (t :: ts)).out cs = (clampList ts).out ((clampStage t.1 t.2).out cs) :=
      rfl
    have hpres : ∀ j, j ≠ t.1 → track j ((clampStage t.1 t.2).out cs) = track j cs :=
      fun j hj => preserves_clamp t.1 t.2 cs hcs j hj
    have hnum₁ := clampStage_num t.1 t.2 hcs h2
    rw [hout]
    refine ⟨hm, hl.trans hl₁, fun q hq => ?_, fun j hj => ?_⟩
    · by_cases hqs : q ∈ ts
      · rw [hnum q hqs]
        by_cases hqt : q.1 = t.1
        · rw [hqt, hnum₁]; omega
        · rw [num, hpres q.1 hqt, ← num]
      · have hqt : q = t := by simpa [hqs] using hq
        subst hqt
        rw [num, htr q.1 (fun t' ht' e => hqs (by rw [Subtype.ext e]; exact ht')), ← num, hnum₁]
    · rw [htr j (fun t' ht' => hj t' (by simp [ht'])), hpres j (hj t (by simp))]

end Clamp

/-! ## The prepared tape read by the trials -/

section Pipeline

open LinearFiber.Cost LinearFiber.Arithmetic

open LinearFiber.Prepare

variable (E : Matrix (Fin k) (Fin m) ℤ)

attribute [local instance] neZero_add_right

/-- Number of work tracks of a trial with at most `kernelDim E` box coordinates. -/
noncomputable def trialExtra : ℕ := 3 * Branches.kernelDim E + 2 * m + 1

/-- Width of the tapes read by the trials: the tracks of the preparation and the work tracks. -/
noncomputable abbrev WW : ℕ := W E + trialExtra E

/-- Track of width `t` of slot `idx` in the preparation layout. -/
noncomputable def widT (idx : Fin (Partition.maxBoxCount E)) (t : Fin (Branches.kernelDim E)) :
    Fin (W E) :=
  trackIdx (Track.boxWid idx t : Track k m (Branches.kernelDim E) (Partition.maxBoxCount E))

/-- Track of offset `r` of slot `idx`. -/
noncomputable def offT (idx : Fin (Partition.maxBoxCount E)) (r : Fin m) : Fin (W E) :=
  trackIdx (Track.boxOff idx r : Track k m (Branches.kernelDim E) (Partition.maxBoxCount E))

/-- Track of the shape tag of slot `idx`. -/
noncomputable def tagT (idx : Fin (Partition.maxBoxCount E)) : Fin (W E) :=
  trackIdx (Track.boxTag idx : Track k m (Branches.kernelDim E) (Partition.maxBoxCount E))

/-- Track of the emptiness flag. -/
noncomputable def nonemptyT : Fin (W E) :=
  trackIdx (Track.nonempty : Track k m (Branches.kernelDim E) (Partition.maxBoxCount E))

theorem widT_ne_zero (idx : Fin (Partition.maxBoxCount E)) (t : Fin (Branches.kernelDim E)) :
    widT E idx t ≠ 0 := trackIdx_ne_zero (by simp)

theorem offT_ne_zero (idx : Fin (Partition.maxBoxCount E)) (r : Fin m) : offT E idx r ≠ 0 :=
  trackIdx_ne_zero (by simp)

theorem nonemptyT_ne_zero : nonemptyT E ≠ 0 := trackIdx_ne_zero (by simp)

/-- Number of box coordinates of the shape `(S, l)`. -/
noncomputable def slotDim (S : Finset (Fin m)) (l : List (Fin m)) : ℕ :=
  (Order.select (Vertices.cmat ℚ (Branches.augMat E S)) l).length

theorem slotDim_le (S : Finset (Fin m)) {l : List (Fin m)} (hl : ∀ i, i ∈ l) :
    slotDim E S l ≤ Branches.kernelDim E := by
  unfold slotDim
  rw [Order.length_select hl]
  exact Partition.kernelDim_augMat_le E S

/-- The fixed recovery of the shape `(S, l)`, as in `Prepare.decodeSlot`. -/
noncomputable def slotShape (S : Finset (Fin m)) (l : List (Fin m)) (hl : ∀ i, i ∈ l) :
    TrialCost.Shape (slotDim E S l) m :=
  let P := Order.recovery (Vertices.cmat ℚ (Branches.augMat E S)) hl
  ⟨P.coefNum, P.den, P.den_pos⟩

theorem le_foldr_max_of_mem {a : ℕ} {l : List ℕ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact le_max_left _ _
    · exact (ih ha').trans (le_max_right _ _)

/-- Extra cells needed by the trials of every shape (`fits_of_intLen_le`). -/
noncomputable def slotMargin : ℕ :=
  ((shapeList m).map fun p =>
    if hl : ∀ i, i ∈ p.2 then shapeMargin (slotShape E p.1 p.2 hl) else 0).foldr max 0

theorem shapeMargin_le_slotMargin {S : Finset (Fin m)} {l : List (Fin m)}
    (hmem : (S, l) ∈ shapeList m) (hl : ∀ i, i ∈ l) :
    shapeMargin (slotShape E S l hl) ≤ slotMargin E :=
  le_foldr_max_of_mem (List.mem_map.2 ⟨(S, l), hmem, by simp [hl]⟩)

/-- All width tracks. -/
noncomputable def widTracks : List {t : Fin (W E) // t ≠ 0} :=
  (List.finRange (Partition.maxBoxCount E)).flatMap fun idx =>
    (List.finRange (Branches.kernelDim E)).map fun t => ⟨widT E idx t, trackIdx_ne_zero (by simp)⟩

theorem mem_widTracks (idx : Fin (Partition.maxBoxCount E)) (t : Fin (Branches.kernelDim E)) :
    (⟨widT E idx t, trackIdx_ne_zero (by simp)⟩ : {t : Fin (W E) // t ≠ 0}) ∈ widTracks E := by
  simp only [widTracks, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨idx, t, rfl⟩

theorem ne_of_mem_widTracks {j : Fin (W E)}
    (hj : ∀ idx t, j ≠ widT E idx t) : ∀ t ∈ widTracks E, j ≠ t.1 := by
  intro t ht
  simp only [widTracks, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ht
  obtain ⟨idx, t', rfl⟩ := ht
  exact hj idx t'

/-- After the preparation: clamp every width to at least one and add `slotMargin E + 1` cells. -/
noncomputable def postStage : Stage (W E) :=
  (clampList (widTracks E)).seq (extendManyStage (slotMargin E + 1))

/-- The input tape of the preparation. -/
noncomputable def inTape (h : Fin k → ℤ) : List (Cell (W E)) :=
  initTape k m (Branches.kernelDim E) (Partition.maxBoxCount E) (inputLen h) h

/-- The tape left by `Prepare.prepareProg E`. -/
noncomputable def prepCells (h : Fin k → ℤ) : List (Cell (W E)) :=
  (fullPrepareStage E).out (inTape E h)

noncomputable def postCells (h : Fin k → ℤ) : List (Cell (W E)) :=
  (postStage E).out (prepCells E h)

/-- The tape read by every trial: the prepared tape with `trialExtra E` work tracks. -/
noncomputable def stdOut (h : Fin k → ℤ) : List (Cell (WW E)) :=
  (postCells E h).map (widenCell (trialExtra E))

/-- Final stage: the register tells whether some box was retained. -/
noncomputable def regStage : Stage (WW E) :=
  notStage (zeroStage (Fin.castAdd (trialExtra E) (nonemptyT E)))

/-- **The deterministic phase of the bounded standard form**: the preparation program, the
clamping and the extension of the tape, the work tracks, and the emptiness bit. -/
noncomputable def stdProg : Prog :=
  .seq (prepareProg E) (.seq (postStage E).prog
    (.seq (widenProg (w := W E) (trialExtra E)) (regStage E).prog))

/-- Exact bit time of `stdProg E` on input `h`. -/
noncomputable def stdTime (h : Fin k → ℤ) : ℕ :=
  (2 * (W E * inputLen h) + 1) + (fullPrepareStage E).time (inTape E h) +
    (postStage E).time (prepCells E h) +
    widenTime (W E) (trialExtra E) (postCells E h).length + (regStage E).time (stdOut E h)

theorem length_inTape (h : Fin k → ℤ) : (inTape E h).length = inputLen h :=
  length_initTape _ _ _ _ _ _

theorem marked_inTape (h : Fin k → ℤ) : Marked (inTape E h) :=
  marked_initTape _ _ _ _ (one_le_inputLen h) h

theorem validTape_ext (h : Fin k → ℤ) :
    ValidTape E h ((extendManyStage (w := W E) (headroom E)).out (inTape E h)) := by
  have hm₀ := marked_inTape E h
  refine ⟨(extendManyStage (headroom E)).marked _ hm₀, ?_, fun r => ?_⟩
  · rw [extendManyStage_length (headroom E) hm₀, length_inTape]
  · rw [extendManyStage_num (headroom E) hm₀ (trackIdx_ne_zero (by simp))]
    have hR : InRange (inputLen h) (h r) := by
      refine inRange_of_natAbs_lt ?_
      have h1 := natAbs_lt_two_pow_intLen (h r)
      have h2 := intLen_le_inputLen h r
      exact h1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact num_initTape_rhs _ _ _ _ (one_le_inputLen h) h r hR

theorem prepCells_eq (h : Fin k → ℤ) :
    prepCells E h = (prepareStage E).out ((extendManyStage (w := W E) (headroom E)).out
      (inTape E h)) := rfl

theorem decodeBoxes_prepCells (h : Fin k → ℤ) :
    decodeBoxes E (prepCells E h) = Partition.partitionAffineBoxes E h :=
  (prepareStage_spec E (validTape_ext E h)).1

theorem marked_prepCells (h : Fin k → ℤ) : Marked (prepCells E h) :=
  (fullPrepareStage E).marked _ (marked_inTape E h)

theorem length_prepCells (h : Fin k → ℤ) :
    (prepCells E h).length = inputLen h + headroom E := by
  obtain ⟨C, hC⟩ := linTime_prepareStage E
  have hv := validTape_ext E h
  rw [prepCells_eq, (hC _ hv.1).1, extendManyStage_length _ (marked_inTape E h), length_inTape]

theorem two_le_length_prepCells (h : Fin k → ℤ) : 2 ≤ (prepCells E h).length := by
  rw [length_prepCells]; have := two_le_headroom E; omega


theorem postCells_eq (h : Fin k → ℤ) : postCells E h =
    (extendManyStage (w := W E) (slotMargin E + 1)).out
      ((clampList (widTracks E)).out (prepCells E h)) := rfl

theorem marked_postCells (h : Fin k → ℤ) : Marked (postCells E h) :=
  (postStage E).marked _ (marked_prepCells E h)

theorem length_postCells (h : Fin k → ℤ) :
    (postCells E h).length = inputLen h + headroom E + (slotMargin E + 1) := by
  obtain ⟨hm, hl, -, -⟩ :=
    clampList_spec (widTracks E) (marked_prepCells E h) (two_le_length_prepCells E h)
  rw [postCells_eq, extendManyStage_length _ hm, hl, length_prepCells]

/-- Tracks other than the widths keep their numbers through `postStage`. -/
theorem num_postCells_of_ne (h : Fin k → ℤ) {j : Fin (W E)} (hj0 : j ≠ 0)
    (hj : ∀ idx t, j ≠ widT E idx t) : num j (postCells E h) = num j (prepCells E h) := by
  obtain ⟨hm, -, -, htr⟩ :=
    clampList_spec (widTracks E) (marked_prepCells E h) (two_le_length_prepCells E h)
  rw [postCells_eq, extendManyStage_num _ hm hj0, num, htr j (ne_of_mem_widTracks E hj), ← num]

theorem num_widT_postCells (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (t : Fin (Branches.kernelDim E)) :
    num (widT E idx t) (postCells E h) = max 1 (num (widT E idx t) (prepCells E h)) := by
  obtain ⟨hm, -, hnum, -⟩ :=
    clampList_spec (widTracks E) (marked_prepCells E h) (two_le_length_prepCells E h)
  rw [postCells_eq, extendManyStage_num _ hm (widT_ne_zero E idx t)]
  exact hnum _ (mem_widTracks E idx t)

theorem offT_ne_widT (idx idx' : Fin (Partition.maxBoxCount E)) (r : Fin m)
    (t : Fin (Branches.kernelDim E)) : offT E idx r ≠ widT E idx' t := by
  intro e
  have := trackIdx_injective e
  simp at this

theorem nonemptyT_ne_widT (idx : Fin (Partition.maxBoxCount E))
    (t : Fin (Branches.kernelDim E)) : nonemptyT E ≠ widT E idx t := by
  intro e
  have := trackIdx_injective e
  simp at this

theorem marked_stdOut (h : Fin k → ℤ) : Marked (stdOut E h) :=
  marked_map_widenCell _ (marked_postCells E h)

theorem length_stdOut (h : Fin k → ℤ) :
    (stdOut E h).length = inputLen h + headroom E + (slotMargin E + 1) := by
  rw [stdOut, List.length_map, length_postCells]

theorem regStage_out (h : Fin k → ℤ) : (regStage E).out (stdOut E h) = stdOut E h := by
  simp [regStage, notStage_out, zeroStage_out]

theorem prepareStage_bit_eq (cs : List (Cell (W E))) :
    (prepareStage E).bit cs = !decide (num (nonemptyT E) ((prepareStage E).out cs) = 0) := by
  unfold prepareStage
  simp only [Stage.seq, notStage_bit, notStage_out, zeroStage_out, zeroStage_bit]
  rfl

theorem regStage_bit (h : Fin k → ℤ) :
    (regStage E).bit (stdOut E h) = decide (Partition.partitionBoxes E h ≠ []) := by
  have hb := (prepareStage_spec E (validTape_ext E h)).2
  rw [prepareStage_bit_eq, ← prepCells_eq] at hb
  rw [← hb, regStage, notStage_bit, zeroStage_bit, stdOut, num_castAdd_map_widenCell,
    num_postCells_of_ne E h (nonemptyT_ne_zero E) (nonemptyT_ne_widT E)]

/-- `stdProg E` runs deterministically from the input tape of `h` to the prepared tape `stdOut E h`
in exactly `stdTime E h` bit steps, and leaves in the register whether a box was retained. -/
theorem stdProg_runs (h : Fin k → ℤ) (ω : Cost.Stream) :
    Cost.Runs (stdProg E) (prepInput E h) ω
      ⟨rest (stdOut E h) [], [], decide (Partition.partitionBoxes E h ≠ [])⟩ 0 (stdTime E h) := by
  have hm₀ := marked_inTape E h
  have r₀ := runs_toRest (inTape E h) [] false ω
  have r₁ := (fullPrepareStage E).runs hm₀ [] false (shiftBits 0 ω)
  have rP := Cost.Runs.seq r₀ r₁
  have r₂ := (postStage E).runs (marked_prepCells E h) [] ((fullPrepareStage E).bit (inTape E h))
    (shiftBits (0 + 0) ω)
  obtain ⟨⟨tl, tr, tb⟩, ⟨htl, htr⟩, r₃⟩ := widenProg_reach (w := W E) (trialExtra E)
    (marked_postCells E h) [] ((postStage E).bit (prepCells E h))
    (shiftBits 0 (shiftBits (0 + 0) ω))
  simp only at htl htr
  subst htl htr
  have r₄ := (regStage E).runs (marked_stdOut E h) [] tb
    (shiftBits 0 (shiftBits 0 (shiftBits (0 + 0) ω)))
  rw [regStage_out, regStage_bit] at r₄
  have r := Cost.Runs.seq rP (Cost.Runs.seq r₂ (Cost.Runs.seq r₃ r₄))
  refine runs_congr r rfl ?_
  simp only [stdTime, length_inTape]
  omega

theorem lin_aux {a b c L : ℕ} (hL : 1 ≤ L) : a + b * (L + c) ≤ (a + b * (1 + c)) * L := by
  have h1 : a ≤ a * L := Nat.le_mul_of_pos_right a hL
  have h2 : b * c ≤ b * c * L := Nat.le_mul_of_pos_right _ hL
  calc a + b * (L + c) = a + b * c + b * L := by ring
    _ ≤ a * L + b * c * L + b * L := by omega
    _ = (a + b * (1 + c)) * L := by ring

theorem stdTime_le : ∃ C : ℕ, ∀ h, stdTime E h ≤ C * inputLen h := by
  obtain ⟨Cp, hCp⟩ := linTime_prepareStage E
  have hCc := linTime_clampList (widTracks E)
  have hCr := (linTime_zero (Fin.castAdd (trialExtra E) (nonemptyT E))).not
  refine ⟨(1 + 2 * W E * (1 + 0)) +
    (headroom E * (8 * W E + 3) + 3 + Cp * (1 + headroom E)) +
    ((slotMargin E + 1) * (8 * W E + 3) + 3 +
      ((widTracks E).length * clampConst (W E) + 3) * (1 + headroom E)) +
    (6 + (6 * W E + 2 * trialExtra E + 14) * (1 + (headroom E + (slotMargin E + 1)))) +
    (0 + (11 * WW E + 42 + 4) * (1 + (headroom E + (slotMargin E + 1)))), fun h => ?_⟩
  have hL := one_le_inputLen h
  have hv := validTape_ext E h
  have h₁ : (fullPrepareStage E).time (inTape E h) ≤
      (headroom E * (8 * W E + 3) + 3 + Cp * (1 + headroom E)) * inputLen h := by
    have ht := (hCp _ hv.1).2
    rw [extendManyStage_length _ (marked_inTape E h), length_inTape] at ht
    show (extendManyStage (w := W E) (headroom E)).time (inTape E h) +
      (prepareStage E).time ((extendManyStage (headroom E)).out (inTape E h)) ≤ _
    rw [extendManyStage_time]
    exact (Nat.add_le_add_left ht _).trans (lin_aux hL)
  have h₂ : (postStage E).time (prepCells E h) ≤
      ((slotMargin E + 1) * (8 * W E + 3) + 3 +
        ((widTracks E).length * clampConst (W E) + 3) * (1 + headroom E)) * inputLen h := by
    have ht := (hCc _ (marked_prepCells E h)).2
    rw [length_prepCells] at ht
    show (clampList (widTracks E)).time (prepCells E h) +
      (extendManyStage (w := W E) (slotMargin E + 1)).time
        ((clampList (widTracks E)).out (prepCells E h)) ≤ _
    rw [extendManyStage_time, Nat.add_comm]
    exact (Nat.add_le_add_left ht _).trans (lin_aux hL)
  have h₃ : widenTime (W E) (trialExtra E) (postCells E h).length ≤
      (6 + (6 * W E + 2 * trialExtra E + 14) * (1 + (headroom E + (slotMargin E + 1)))) *
        inputLen h := by
    rw [length_postCells]
    unfold widenTime
    refine le_of_eq_of_le ?_ (lin_aux hL)
    ring
  have h₄ : (regStage E).time (stdOut E h) ≤
      (0 + (11 * WW E + 42 + 4) * (1 + (headroom E + (slotMargin E + 1)))) * inputLen h := by
    have ht := (hCr _ (marked_stdOut E h)).2
    rw [length_stdOut] at ht
    refine (ht.trans (le_of_eq ?_)).trans (lin_aux hL)
    ring
  have h₀ : 2 * (W E * inputLen h) + 1 ≤ (1 + 2 * W E * (1 + 0)) * inputLen h := by
    refine le_of_eq_of_le ?_ (lin_aux hL)
    ring
  unfold stdTime
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  omega

/-- Linear-time constant of `stdProg E`. -/
noncomputable def stdConst : ℕ := Classical.choose (stdTime_le E)

theorem stdTime_le_stdConst (h : Fin k → ℤ) : stdTime E h ≤ stdConst E * inputLen h :=
  Classical.choose_spec (stdTime_le E) h

/-! ### One trial layout per slot

The trial of slot `idx` reads the widths and offsets of the slot where the preparation wrote them
and uses the added tracks as work tracks. -/

/-- Track assignment of the trial of slot `idx` with `d ≤ kernelDim E` box coordinates. -/
noncomputable def slotIdx (idx : Fin (Partition.maxBoxCount E)) (d : ℕ)
    (hd : d ≤ Branches.kernelDim E) : TrialCost.Slot d m → Fin (WW E)
  | .wid j => Fin.castAdd (trialExtra E) (widT E idx ⟨j.val, lt_of_lt_of_le j.isLt hd⟩)
  | .off r => Fin.castAdd (trialExtra E) (offT E idx r)
  | .dec j => Fin.natAdd (W E) ⟨j.val, by have := j.isLt; unfold trialExtra; omega⟩
  | .mask j => Fin.natAdd (W E) ⟨Branches.kernelDim E + j.val, by
      have := j.isLt; unfold trialExtra; omega⟩
  | .field j => Fin.natAdd (W E) ⟨2 * Branches.kernelDim E + j.val, by
      have := j.isLt; unfold trialExtra; omega⟩
  | .num r => Fin.natAdd (W E) ⟨3 * Branches.kernelDim E + r.val, by
      have := r.isLt; unfold trialExtra; omega⟩
  | .out r => Fin.natAdd (W E) ⟨3 * Branches.kernelDim E + m + r.val, by
      have := r.isLt; unfold trialExtra; omega⟩
  | .tmp => Fin.natAdd (W E) ⟨3 * Branches.kernelDim E + 2 * m, by unfold trialExtra; omega⟩

theorem castAdd_ne_natAdd {a b : ℕ} (x : Fin a) (y : Fin b) :
    Fin.castAdd b x ≠ Fin.natAdd a y := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  have := x.isLt
  omega

theorem slotIdx_injective (idx : Fin (Partition.maxBoxCount E)) (d : ℕ)
    (hd : d ≤ Branches.kernelDim E) : Function.Injective (slotIdx E idx d hd) := by
  intro a b hab
  rcases a with j|r|j|j|j|r|r|_ <;> rcases b with j'|r'|j'|j'|j'|r'|r'|_ <;>
    simp only [slotIdx] at hab
  all_goals (try have := j.isLt); (try have := j'.isLt); (try have := r.isLt); (try have := r'.isLt)
  all_goals first
    | rfl
    | exact absurd hab (castAdd_ne_natAdd _ _)
    | exact absurd hab.symm (castAdd_ne_natAdd _ _)
    | exact absurd (Fin.castAdd_injective _ _ hab) (offT_ne_widT E _ _ _ _)
    | exact absurd (Fin.castAdd_injective _ _ hab).symm (offT_ne_widT E _ _ _ _)
    | (have h' := Fin.castAdd_injective _ _ hab
       simp only [widT, offT] at h'
       have h'' := trackIdx_injective h'
       simp only [Track.boxWid.injEq, Track.boxOff.injEq, Fin.mk.injEq, true_and] at h''
       first | (congr 1; exact Fin.ext h'') | (subst h''; rfl))
    | (have h' := Fin.natAdd_injective _ _ hab
       simp only [Fin.mk.injEq] at h'
       first | (congr 1; exact Fin.ext (by omega)) | (exfalso; omega))

theorem slotIdx_ne_zero (idx : Fin (Partition.maxBoxCount E)) (d : ℕ)
    (hd : d ≤ Branches.kernelDim E) (s : TrialCost.Slot d m) : slotIdx E idx d hd s ≠ 0 := by
  intro h0
  have hv := congrArg Fin.val h0
  have hW : 0 < W E := NeZero.pos _
  cases s <;> simp only [slotIdx, Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero] at hv
  · exact widT_ne_zero E idx _ (Fin.ext hv)
  · exact offT_ne_zero E idx _ (Fin.ext hv)
  all_goals omega

noncomputable def slotLayout (idx : Fin (Partition.maxBoxCount E)) (d : ℕ)
    (hd : d ≤ Branches.kernelDim E) : TrialCost.Layout (WW E) d m where
  idx := slotIdx E idx d hd
  inj := slotIdx_injective E idx d hd
  ne_zero := slotIdx_ne_zero E idx d hd

/-- The fixed code of the trial of slot `idx` with shape `(S, l)`. -/
noncomputable def codeOfSlot (idx : Fin (Partition.maxBoxCount E)) (S : Finset (Fin m))
    (l : List (Fin m)) (hl : ∀ i, i ∈ l) : Code m :=
  have hK := hasCode (slotLayout E idx (slotDim E S l) (slotDim_le E S hl)) (slotShape E S l hl)
  Code.ofTrial (slotLayout E idx (slotDim E S l) (slotDim_le E S hl)) (slotShape E S l hl)
    (Classical.choose hK) (Classical.choose_spec hK)

theorem one_le_num_widT_postCells (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (t : Fin (Branches.kernelDim E)) : 1 ≤ num (widT E idx t) (postCells E h) := by
  rw [num_widT_postCells]; omega

/-- Widths and offsets of slot `idx` as they stand on the prepared tape. -/
noncomputable def slotData (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (S : Finset (Fin m)) (l : List (Fin m)) (hl : ∀ i, i ∈ l) :
    TrialCost.BoxData (slotDim E S l) m where
  width t := (num (widT E idx ⟨t.val, lt_of_lt_of_le t.isLt (slotDim_le E S hl)⟩)
    (postCells E h)).toNat
  width_pos t := by have := one_le_num_widT_postCells E h idx ⟨t.val,
    lt_of_lt_of_le t.isLt (slotDim_le E S hl)⟩; omega
  offset r := num (offT E idx r) (postCells E h)

theorem encodes_slot (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (S : Finset (Fin m)) (l : List (Fin m)) (hl : ∀ i, i ∈ l) :
    TrialCost.Encodes (slotLayout E idx (slotDim E S l) (slotDim_le E S hl))
      (slotData E h idx S l hl) (stdOut E h) := by
  refine ⟨marked_stdOut E h, fun j => ?_, fun r => ?_⟩
  · show num (Fin.castAdd _ _) (stdOut E h) = _
    rw [stdOut, num_castAdd_map_widenCell]
    simp only [slotData]
    have := one_le_num_widT_postCells E h idx ⟨j.val, lt_of_lt_of_le j.isLt (slotDim_le E S hl)⟩
    omega
  · show num (Fin.castAdd _ _) (stdOut E h) = _
    rw [stdOut, num_castAdd_map_widenCell]
    rfl

theorem natAbs_num_le {w : ℕ} (j : Fin w) {cs : List (Cell w)} (hcs : cs ≠ []) :
    (num j cs).natAbs < 2 ^ cs.length := by
  have hne : track j cs ≠ [] := by simpa [track] using hcs
  have hr := sval_mem_range hne
  rw [length_track] at hr
  have hp : (2 : ℤ) ^ (cs.length - 1) < 2 ^ cs.length :=
    pow_lt_pow_right₀ (by norm_num) (by have := List.length_pos_of_ne_nil hcs; omega)
  have : ((num j cs).natAbs : ℤ) < 2 ^ cs.length := by
    rw [Int.natCast_natAbs, abs_lt]; unfold num; constructor <;> linarith [hr.1, hr.2]
  exact_mod_cast this

theorem fits_slot (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    {S : Finset (Fin m)} {l : List (Fin m)} (hmem : (S, l) ∈ shapeList m) (hl : ∀ i, i ∈ l) :
    TrialCost.Fits (slotShape E S l hl) (slotData E h idx S l hl) (stdOut E h).length := by
  have hne := ne_nil_of_marked (marked_prepCells E h)
  have hlen := length_prepCells E h
  refine fits_of_intLen_le _ _ (M := inputLen h + headroom E + 1) (by omega) ?_ ?_ ?_
  · rw [length_stdOut]; have := shapeMargin_le_slotMargin E hmem hl; omega
  · intro r
    show intLen (num (offT E idx r) (postCells E h)) ≤ _
    rw [num_postCells_of_ne E h (offT_ne_zero E idx r) (offT_ne_widT E idx · r)]
    refine intLen_le_of_natAbs_lt (by omega) ?_
    have := natAbs_num_le (offT E idx r) hne
    rw [hlen] at this
    simpa using this
  · intro t
    set t' : Fin (Branches.kernelDim E) := ⟨t.val, lt_of_lt_of_le t.isLt (slotDim_le E S hl)⟩
    show intLen ((num (widT E idx t') (postCells E h)).toNat : ℤ) ≤ _
    have h1 := one_le_num_widT_postCells E h idx t'
    rw [Int.toNat_of_nonneg (by omega), num_widT_postCells]
    refine intLen_le_of_natAbs_lt (by omega) ?_
    have := natAbs_num_le (widT E idx t') hne
    rw [hlen] at this
    have h2 : (1 : ℕ) < 2 ^ (inputLen h + headroom E) :=
      Nat.one_lt_two_pow (by have := two_le_headroom E; omega)
    simp only [Nat.add_sub_cancel]
    rcases le_total (num (widT E idx t') (prepCells E h)) 1 with hle | hle
    · rw [max_eq_left hle]; simpa using h2
    · rw [max_eq_right hle]; exact this

/-! ### Fixed tag-selecting mask preparation and trial code per slot

For each slot `idx`, a single fixed code `slotCode E idx` (depending only on `E` and `idx`, not on
the input `h` or the shape of the box) reads the tag written by the preparation on `stdOut E h`,
tests it against the fixed shape table, and runs the corresponding mask preparation (`slotPrep`)
or trial (`slotTrial`) — or stops with no bits and empty masks if the slot holds no box. -/

/-- The tag track of slot `idx` on `stdOut`. -/
noncomputable def tagW (idx : Fin (Partition.maxBoxCount E)) : Fin (WW E) :=
  Fin.castAdd (trialExtra E) (tagT E idx)

/-- The scratch track of the preparation on `stdOut`, used by the tag tests. -/
noncomputable def scrW : Fin (WW E) :=
  Fin.castAdd (trialExtra E)
    (trackIdx (Track.scr0 : Track k m (Branches.kernelDim E) (Partition.maxBoxCount E)))

/-- Mask track `t` of every trial layout `slotLayout`. -/
noncomputable def maskW (t : Fin (Branches.kernelDim E)) : Fin (WW E) :=
  Fin.natAdd (W E) ⟨Branches.kernelDim E + t.val, by
    have := t.isLt; unfold trialExtra; omega⟩

/-- Output track `r` of every trial layout `slotLayout`. -/
noncomputable def outW (r : Fin m) : Fin (WW E) :=
  Fin.natAdd (W E) ⟨3 * Branches.kernelDim E + m + r.val, by
    have := r.isLt; unfold trialExtra; omega⟩

/-- Fixed list of all mask tracks on `stdOut`. -/
noncomputable def slotMaskTracks : List (Fin (WW E)) :=
  (List.finRange (Branches.kernelDim E)).map (maskW E)

theorem castAdd_ne_zero_ww {t : Fin (W E)} (ht : t ≠ 0) : Fin.castAdd (trialExtra E) t ≠ 0 := by
  intro h
  apply ht
  have := congrArg Fin.val h
  exact Fin.ext (by simpa using this)

theorem scrW_ne_zero : scrW E ≠ 0 := castAdd_ne_zero_ww E (trackIdx_ne_zero (by simp))

theorem tagW_ne_scrW (idx : Fin (Partition.maxBoxCount E)) : tagW E idx ≠ scrW E := by
  intro h
  have := trackIdx_injective (Fin.castAdd_injective _ _ h)
  cases this

theorem widW_ne_scrW (idx : Fin (Partition.maxBoxCount E)) (t : Fin (Branches.kernelDim E)) :
    Fin.castAdd (trialExtra E) (widT E idx t) ≠ scrW E := by
  intro h
  have := trackIdx_injective (Fin.castAdd_injective _ _ h)
  cases this

theorem offW_ne_scrW (idx : Fin (Partition.maxBoxCount E)) (r : Fin m) :
    Fin.castAdd (trialExtra E) (offT E idx r) ≠ scrW E := by
  intro h
  have := trackIdx_injective (Fin.castAdd_injective _ _ h)
  cases this

theorem maskW_ne_scrW (t : Fin (Branches.kernelDim E)) : maskW E t ≠ scrW E :=
  (castAdd_ne_natAdd _ _).symm

/-- Two trial tapes agree except on the scratch track `scrW E`. -/
def Agree (cs₂ cs₁ : List (Cell (WW E))) : Prop :=
  cs₂.length = cs₁.length ∧ ∀ j, j ≠ scrW E → track j cs₂ = track j cs₁

theorem Agree.refl (cs : List (Cell (WW E))) : Agree E cs cs := ⟨rfl, fun _ _ => rfl⟩

theorem Agree.trans {E : Matrix (Fin k) (Fin m) ℤ} {cs₃ cs₂ cs₁ : List (Cell (WW E))}
    (h₃ : Agree E cs₃ cs₂) (h₂ : Agree E cs₂ cs₁) : Agree E cs₃ cs₁ :=
  ⟨h₃.1.trans h₂.1, fun j hj => (h₃.2 j hj).trans (h₂.2 j hj)⟩

theorem Agree.marked {E : Matrix (Fin k) (Fin m) ℤ} {cs₂ cs₁ : List (Cell (WW E))}
    (h : Agree E cs₂ cs₁) (hm : Marked cs₁) : Marked cs₂ :=
  marked_of_map hm (h.2 0 (Ne.symm (scrW_ne_zero E)))

theorem Agree.num_eq {E : Matrix (Fin k) (Fin m) ℤ} {cs₂ cs₁ : List (Cell (WW E))}
    (h : Agree E cs₂ cs₁) {j : Fin (WW E)} (hj : j ≠ scrW E) : num j cs₂ = num j cs₁ := by
  rw [num, num, h.2 j hj]

/-- Coefficients reading the tag of slot `idx`. -/
noncomputable def tagCoef (idx : Fin (Partition.maxBoxCount E)) : Fin (WW E) → ℤ :=
  fun j => if j = tagW E idx then 1 else 0

/-- Test whether the tag of slot `idx` equals `c`; only the scratch track changes. -/
noncomputable def tagTest (idx : Fin (Partition.maxBoxCount E)) (c : ℕ) : Stage (WW E) :=
  eqZeroStage (tagCoef E idx) (-(c : ℤ)) (scrW E) (scrW_ne_zero E)

theorem tagTest_agree (idx : Fin (Partition.maxBoxCount E)) (c : ℕ) (cs : List (Cell (WW E))) :
    Agree E ((tagTest E idx c).out cs) cs := by
  refine ⟨?_, fun j hj => ?_⟩
  · show ((zeroStage _).out ((affineStage _ _ _ _).out cs)).length = _
    rw [zeroStage_out, affineStage_length]
  · show track j ((zeroStage _).out ((affineStage _ _ _ _).out cs)) = _
    rw [zeroStage_out, affineStage_track _ _ _ cs hj]

theorem affVal_tagCoef (idx : Fin (Partition.maxBoxCount E)) (c : ℤ) (cs : List (Cell (WW E))) :
    affVal (tagCoef E idx) c cs = c + num (tagW E idx) cs := by
  simp [affVal, tagCoef]

theorem affBound_tagCoef (idx : Fin (Partition.maxBoxCount E)) (c : ℕ) :
    affBound (tagCoef E idx) (-(c : ℤ)) = c + 1 := by
  simp [affBound, coefNorm, tagCoef, apply_ite Int.natAbs]

/-- Time constant of one tag test. -/
noncomputable def testConst : ℕ := 36 * ((shapeList m).length + 1) + 22 * WW E + 66

theorem tagTest_time_le (idx : Fin (Partition.maxBoxCount E)) {c : ℕ}
    (hc : c ≤ (shapeList m).length) {cs : List (Cell (WW E))} (hcs : cs ≠ []) :
    (tagTest E idx c).time cs ≤ testConst E * cs.length := by
  have := eqZeroStage_time_le (tagCoef E idx) (-(c : ℤ)) (scrW_ne_zero E) hcs
  rw [affBound_tagCoef] at this
  refine this.trans (Nat.mul_le_mul_right _ ?_)
  unfold testConst; omega

theorem tagTest_linTime (idx : Fin (Partition.maxBoxCount E)) {c : ℕ}
    (hc : c ≤ (shapeList m).length) : TrialCost.LinTime (tagTest E idx c) (testConst E) :=
  fun cs hcs => ⟨tagTest_time_le E idx hc (ne_nil_of_marked hcs), (tagTest_agree E idx c cs).1⟩

/-- A shape `(S, l)` whose list `l` names every coordinate. -/
abbrev ValidShape (m : ℕ) := {p : Finset (Fin m) × List (Fin m) // ∀ i, i ∈ p.2}

/-- Keep a shape only if its list names every coordinate. -/
def selOf (o : Option (Finset (Fin m) × List (Fin m))) : Option (ValidShape m) :=
  o.bind fun p => if hl : ∀ i, i ∈ p.2 then some ⟨p, hl⟩ else none

/-- The shape with tag `c` (tags start at `1`), as `Prepare.decodeSlot` reads it. -/
def pairAt (m c : ℕ) : Option (Finset (Fin m) × List (Fin m)) := (shapeList m)[c - 1]?

/-- The trial stage of shape `q` in slot `idx`. -/
noncomputable def shapeTrial (idx : Fin (Partition.maxBoxCount E)) (q : ValidShape m) :
    TrialCost.RStage (WW E) :=
  TrialCost.trial (slotLayout E idx (slotDim E q.1.1 q.1.2) (slotDim_le E q.1.1 q.2))
    (slotShape E q.1.1 q.1.2 q.2)

/-- The mask preparation stage of shape `q` in slot `idx`. -/
noncomputable def shapePrep (idx : Fin (Partition.maxBoxCount E)) (q : ValidShape m) :
    Stage (WW E) :=
  TrialCost.prepL (slotLayout E idx (slotDim E q.1.1 q.1.2) (slotDim_le E q.1.1 q.2))
    (List.finRange (slotDim E q.1.1 q.1.2))

/-- Run the trial of the selected shape, or stop with `false` if there is none. -/
noncomputable def branchTrial (idx : Fin (Partition.maxBoxCount E)) :
    Option (ValidShape m) → TrialCost.RStage (WW E)
  | none => TrialCost.RStage.ofStage (constBitStage false)
  | some q => shapeTrial E idx q

/-- Run the mask preparation of the selected shape, or stop without writing any mask track. -/
noncomputable def branchPrep (idx : Fin (Partition.maxBoxCount E)) :
    Option (ValidShape m) → Stage (WW E)
  | none => constBitStage false
  | some q => shapePrep E idx q

/-- Test the tag against the candidate tags in turn and run the matching trial. -/
noncomputable def selTrial (idx : Fin (Partition.maxBoxCount E)) :
    List ℕ → TrialCost.RStage (WW E)
  | [] => TrialCost.RStage.ofStage (constBitStage false)
  | c :: cs => TrialCost.RStage.cond (TrialCost.RStage.ofStage (tagTest E idx c))
      (branchTrial E idx (selOf (pairAt m c))) (selTrial idx cs)

/-- Test the tag against the candidate tags in turn and run the matching mask preparation. -/
noncomputable def selPrep (idx : Fin (Partition.maxBoxCount E)) : List ℕ → Stage (WW E)
  | [] => constBitStage false
  | c :: cs => branchStage (tagTest E idx c)
      (branchPrep E idx (selOf (pairAt m c))) (selPrep idx cs)

/-- **The fixed trial program of slot `idx`.** Depends only on `E` and `idx`. -/
noncomputable def slotTrial (idx : Fin (Partition.maxBoxCount E)) : TrialCost.RStage (WW E) :=
  TrialCost.RStage.cond (TrialCost.RStage.ofStage (signStage (tagW E idx)))
    (TrialCost.RStage.ofStage (constBitStage false))
    (selTrial E idx (List.range' 1 (shapeList m).length))

/-- **The fixed mask preparation program of slot `idx`.** Depends only on `E` and `idx`. -/
noncomputable def slotPrep (idx : Fin (Partition.maxBoxCount E)) : Stage (WW E) :=
  branchStage (signStage (tagW E idx)) (constBitStage false)
    (selPrep E idx (List.range' 1 (shapeList m).length))

/-- The shape the tag of slot `idx` names on a trial tape, as `Prepare.decodeSlot` reads it. -/
noncomputable def slotSel (idx : Fin (Partition.maxBoxCount E)) (cs : List (Cell (WW E))) :
    Option (ValidShape m) :=
  if num (tagW E idx) cs ≤ 0 then none else selOf (pairAt m (num (tagW E idx) cs).toNat)

/-- Time constant of the selection, per cell. -/
noncomputable def selConst : ℕ := (11 * WW E + 42) + (shapeList m).length * (testConst E + 1) + 5

/-- Specification of a tag-selecting trial stage from a tape agreeing with `cs₁`. -/
def SelOK (idx : Fin (Partition.maxBoxCount E)) (cs₁ cs₂ : List (Cell (WW E)))
    (S : TrialCost.RStage (WW E)) (B : ℕ) : Option (ValidShape m) → Prop
  | none => ∀ ω, S.bit cs₂ ω = false ∧ S.used cs₂ ω = 0 ∧ S.time cs₂ ω ≤ B
  | some q => ∃ cs₃, Agree E cs₃ cs₁ ∧ ∀ ω,
      S.bit cs₂ ω = (shapeTrial E idx q).bit cs₃ ω ∧
      S.used cs₂ ω = (shapeTrial E idx q).used cs₃ ω ∧
      S.out cs₂ ω = (shapeTrial E idx q).out cs₃ ω ∧
      S.time cs₂ ω ≤ B + (shapeTrial E idx q).time cs₃ ω

/-- Specification of a tag-selecting mask preparation stage from a tape agreeing with `cs₁`. -/
def PrepOK (idx : Fin (Partition.maxBoxCount E)) (cs₁ cs₂ : List (Cell (WW E)))
    (S : Stage (WW E)) : Option (ValidShape m) → Prop
  | none => Agree E (S.out cs₂) cs₁
  | some q => ∃ cs₃, Agree E cs₃ cs₁ ∧ S.out cs₂ = (shapePrep E idx q).out cs₃

theorem branchTrial_spec (idx : Fin (Partition.maxBoxCount E)) {cs₁ cs₂ : List (Cell (WW E))}
    (hag : Agree E cs₂ cs₁) (o : Option (ValidShape m)) :
    SelOK E idx cs₁ cs₂ (branchTrial E idx o) 3 o := by
  cases o with
  | none => exact fun ω => ⟨rfl, rfl, le_rfl⟩
  | some q => exact ⟨cs₂, hag, fun ω => ⟨rfl, rfl, rfl, Nat.le_add_left _ _⟩⟩

theorem branchPrep_spec (idx : Fin (Partition.maxBoxCount E)) {cs₁ cs₂ : List (Cell (WW E))}
    (hag : Agree E cs₂ cs₁) (o : Option (ValidShape m)) :
    PrepOK E idx cs₁ cs₂ (branchPrep E idx o) o := by
  cases o with
  | none => exact hag
  | some q => exact ⟨cs₂, hag, rfl⟩

theorem selTrial_spec (idx : Fin (Partition.maxBoxCount E)) {cs₁ : List (Cell (WW E))}
    (hm : Marked cs₁) (htag : 0 ≤ num (tagW E idx) cs₁)
    (hN : ((shapeList m).length : ℤ) < 2 ^ (cs₁.length - 1)) :
    ∀ (cands : List ℕ) {cs₂ : List (Cell (WW E))}, Agree E cs₂ cs₁ →
      (∀ c ∈ cands, 1 ≤ c ∧ c ≤ (shapeList m).length) →
      SelOK E idx cs₁ cs₂ (selTrial E idx cands)
        (cands.length * (testConst E * cs₁.length + 1) + 3)
        (if (num (tagW E idx) cs₁).toNat ∈ cands then
          selOf (pairAt m (num (tagW E idx) cs₁).toNat) else none)
  | [], cs₂, _, _ => by
    simp only [List.not_mem_nil, ↓reduceIte]
    exact fun ω => ⟨rfl, rfl, by simp [selTrial, TrialCost.RStage.ofStage, constBitStage]⟩
  | c :: cands, cs₂, hag, hc => by
    have hm₂ := hag.marked hm
    have hne₂ := ne_nil_of_marked hm₂
    set cs₃ := (tagTest E idx c).out cs₂ with hcs₃
    have hag₃ : Agree E cs₃ cs₁ := (tagTest_agree E idx c cs₂).trans hag
    have hval : num (tagW E idx) cs₂ = num (tagW E idx) cs₁ := hag.num_eq (tagW_ne_scrW E idx)
    obtain ⟨hc1, hc2⟩ := hc c (by simp)
    have hR : InRange cs₂.length (affVal (tagCoef E idx) (-(c : ℤ)) cs₂) := by
      rw [affVal_tagCoef, hval, hag.1]
      have := (num_mem_range (j := tagW E idx) (ne_nil_of_marked hm)).2
      have : (c : ℤ) ≤ (shapeList m).length := by exact_mod_cast hc2
      constructor <;> omega
    have hbit : (tagTest E idx c).bit cs₂ = decide (num (tagW E idx) cs₁ = c) := by
      rw [tagTest, eqZeroStage_bit _ _ _ hne₂ hR, affVal_tagCoef, hval]
      simp only [decide_eq_decide]
      omega
    have htime : (tagTest E idx c).time cs₂ ≤ testConst E * cs₁.length := by
      have := tagTest_time_le E idx hc2 hne₂
      rwa [hag.1] at this
    have hstep : ∀ ω,
        (selTrial E idx (c :: cands)).bit cs₂ ω = (if decide (num (tagW E idx) cs₁ = c) then
          (branchTrial E idx (selOf (pairAt m c))).bit cs₃ ω
          else (selTrial E idx cands).bit cs₃ ω) ∧
        (selTrial E idx (c :: cands)).used cs₂ ω = (if decide (num (tagW E idx) cs₁ = c) then
          (branchTrial E idx (selOf (pairAt m c))).used cs₃ ω
          else (selTrial E idx cands).used cs₃ ω) ∧
        (selTrial E idx (c :: cands)).out cs₂ ω = (if decide (num (tagW E idx) cs₁ = c) then
          (branchTrial E idx (selOf (pairAt m c))).out cs₃ ω
          else (selTrial E idx cands).out cs₃ ω) ∧
        (selTrial E idx (c :: cands)).time cs₂ ω = (tagTest E idx c).time cs₂ +
          ((if decide (num (tagW E idx) cs₁ = c) then
            (branchTrial E idx (selOf (pairAt m c))).time cs₃ ω
          else (selTrial E idx cands).time cs₃ ω) + 1) := by
      intro ω
      simp only [selTrial, TrialCost.RStage.cond, TrialCost.RStage.ofStage,
        TrialCost.shiftBits_zero_eq, ← hbit, hcs₃]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | simp
    by_cases heq : num (tagW E idx) cs₁ = c
    · have hn : (num (tagW E idx) cs₁).toNat = c := by omega
      have hsel : (if (num (tagW E idx) cs₁).toNat ∈ c :: cands then
          selOf (pairAt m (num (tagW E idx) cs₁).toNat) else none) = selOf (pairAt m c) := by
        simp [hn]
      rw [hsel]
      have hb := branchTrial_spec E idx hag₃ (selOf (pairAt m c))
      cases ho : selOf (pairAt m c) with
      | none =>
        rw [ho] at hb
        intro ω
        obtain ⟨h1, h2, h3⟩ := hb ω
        obtain ⟨s1, s2, -, s4⟩ := hstep ω
        simp only [heq, decide_true, ↓reduceIte, ho] at s1 s2 s4
        refine ⟨s1.trans h1, s2.trans h2, ?_⟩
        rw [s4]
        simp only [List.length_cons]
        nlinarith
      | some q =>
        rw [ho] at hb
        obtain ⟨cs₄, hag₄, hb⟩ := hb
        refine ⟨cs₄, hag₄, fun ω => ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := hb ω
        obtain ⟨s1, s2, s3, s4⟩ := hstep ω
        simp only [heq, decide_true, ↓reduceIte, ho] at s1 s2 s3 s4
        refine ⟨s1.trans h1, s2.trans h2, s3.trans h3, ?_⟩
        rw [s4]
        simp only [List.length_cons]
        nlinarith
    · have hn : (num (tagW E idx) cs₁).toNat ≠ c := by omega
      have hsel : (if (num (tagW E idx) cs₁).toNat ∈ c :: cands then
          selOf (pairAt m (num (tagW E idx) cs₁).toNat) else none) =
          (if (num (tagW E idx) cs₁).toNat ∈ cands then
          selOf (pairAt m (num (tagW E idx) cs₁).toNat) else none) := by
        simp [hn]
      rw [hsel]
      have ih := selTrial_spec idx hm htag hN cands hag₃ (fun c' h' => hc c' (by simp [h']))
      generalize (if (num (tagW E idx) cs₁).toNat ∈ cands then
          selOf (pairAt m (num (tagW E idx) cs₁).toNat) else none) = o at ih ⊢
      cases o with
      | none =>
        intro ω
        obtain ⟨h1, h2, h3⟩ := ih ω
        obtain ⟨s1, s2, -, s4⟩ := hstep ω
        simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte] at s1 s2 s4
        refine ⟨s1.trans h1, s2.trans h2, ?_⟩
        rw [s4]
        simp only [List.length_cons]
        nlinarith
      | some q =>
        obtain ⟨cs₄, hag₄, ih⟩ := ih
        refine ⟨cs₄, hag₄, fun ω => ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := ih ω
        obtain ⟨s1, s2, s3, s4⟩ := hstep ω
        simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte] at s1 s2 s3 s4
        refine ⟨s1.trans h1, s2.trans h2, s3.trans h3, ?_⟩
        rw [s4]
        simp only [List.length_cons]
        nlinarith

theorem selPrep_spec (idx : Fin (Partition.maxBoxCount E)) {cs₁ : List (Cell (WW E))}
    (hm : Marked cs₁) (htag : 0 ≤ num (tagW E idx) cs₁)
    (hN : ((shapeList m).length : ℤ) < 2 ^ (cs₁.length - 1)) :
    ∀ (cands : List ℕ) {cs₂ : List (Cell (WW E))}, Agree E cs₂ cs₁ →
      (∀ c ∈ cands, 1 ≤ c ∧ c ≤ (shapeList m).length) →
      PrepOK E idx cs₁ cs₂ (selPrep E idx cands)
        (if (num (tagW E idx) cs₁).toNat ∈ cands then
          selOf (pairAt m (num (tagW E idx) cs₁).toNat) else none)
  | [], cs₂, hag, _ => by
    simp only [List.not_mem_nil, ↓reduceIte]
    exact hag
  | c :: cands, cs₂, hag, hc => by
    have hm₂ := hag.marked hm
    have hne₂ := ne_nil_of_marked hm₂
    set cs₃ := (tagTest E idx c).out cs₂ with hcs₃
    have hag₃ : Agree E cs₃ cs₁ := (tagTest_agree E idx c cs₂).trans hag
    have hval : num (tagW E idx) cs₂ = num (tagW E idx) cs₁ := hag.num_eq (tagW_ne_scrW E idx)
    obtain ⟨hc1, hc2⟩ := hc c (by simp)
    have hR : InRange cs₂.length (affVal (tagCoef E idx) (-(c : ℤ)) cs₂) := by
      rw [affVal_tagCoef, hval, hag.1]
      have := (num_mem_range (j := tagW E idx) (ne_nil_of_marked hm)).2
      have : (c : ℤ) ≤ (shapeList m).length := by exact_mod_cast hc2
      constructor <;> omega
    have hbit : (tagTest E idx c).bit cs₂ = decide (num (tagW E idx) cs₁ = c) := by
      rw [tagTest, eqZeroStage_bit _ _ _ hne₂ hR, affVal_tagCoef, hval]
      simp only [decide_eq_decide]
      omega
    have hout : (selPrep E idx (c :: cands)).out cs₂ =
        if decide (num (tagW E idx) cs₁ = c) then (branchPrep E idx (selOf (pairAt m c))).out cs₃
        else (selPrep E idx cands).out cs₃ := by
      simp [selPrep, branchStage, hbit, hcs₃]
    by_cases heq : num (tagW E idx) cs₁ = c
    · have hn : (num (tagW E idx) cs₁).toNat = c := by omega
      have hsel : (if (num (tagW E idx) cs₁).toNat ∈ c :: cands then
          selOf (pairAt m (num (tagW E idx) cs₁).toNat) else none) = selOf (pairAt m c) := by
        simp [hn]
      rw [hsel]
      have hb := branchPrep_spec E idx hag₃ (selOf (pairAt m c))
      simp only [heq, decide_true, ↓reduceIte] at hout
      cases ho : selOf (pairAt m c) with
      | none => rw [ho] at hb; show Agree E _ cs₁; rwa [hout, ho]
      | some q =>
        rw [ho] at hb
        obtain ⟨cs₄, hag₄, heq₄⟩ := hb
        exact ⟨cs₄, hag₄, by rw [hout, ho, heq₄]⟩
    · have hn : (num (tagW E idx) cs₁).toNat ≠ c := by omega
      have hsel : (if (num (tagW E idx) cs₁).toNat ∈ c :: cands then
          selOf (pairAt m (num (tagW E idx) cs₁).toNat) else none) =
          (if (num (tagW E idx) cs₁).toNat ∈ cands then
          selOf (pairAt m (num (tagW E idx) cs₁).toNat) else none) := by
        simp [hn]
      rw [hsel]
      have ih := selPrep_spec idx hm htag hN cands hag₃ (fun c' h' => hc c' (by simp [h']))
      simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte] at hout
      generalize (if (num (tagW E idx) cs₁).toNat ∈ cands then
          selOf (pairAt m (num (tagW E idx) cs₁).toNat) else none) = o at ih ⊢
      cases o with
      | none => show Agree E _ cs₁; rwa [hout]
      | some q =>
        obtain ⟨cs₄, hag₄, heq₄⟩ := ih
        exact ⟨cs₄, hag₄, by rw [hout, heq₄]⟩

theorem selOf_eq (idx : Fin (Partition.maxBoxCount E)) {cs : List (Cell (WW E))}
    (htag : 0 ≤ num (tagW E idx) cs) :
    (if (num (tagW E idx) cs).toNat ∈ List.range' 1 (shapeList m).length then
      selOf (pairAt m (num (tagW E idx) cs).toNat) else none) = slotSel E idx cs := by
  unfold slotSel
  by_cases h0 : num (tagW E idx) cs ≤ 0
  · have : (num (tagW E idx) cs).toNat = 0 := by omega
    simp [h0, this]
  · rw [ite_eq_right h0]
    by_cases hN : (num (tagW E idx) cs).toNat ≤ (shapeList m).length
    · rw [ite_eq_left (by rw [List.mem_range'_1]; omega)]
    · rw [ite_eq_right (by rw [List.mem_range'_1]; omega)]
      have : pairAt m (num (tagW E idx) cs).toNat = none := by
        unfold pairAt
        exact List.getElem?_eq_none (by omega)
      simp [this, selOf]

theorem slotTrial_spec (idx : Fin (Partition.maxBoxCount E)) {cs₁ : List (Cell (WW E))}
    (hm : Marked cs₁) (hN : ((shapeList m).length : ℤ) < 2 ^ (cs₁.length - 1)) :
    SelOK E idx cs₁ cs₁ (slotTrial E idx) (selConst E * cs₁.length) (slotSel E idx cs₁) := by
  have hne := ne_nil_of_marked hm
  have h1 := one_le_length_of_marked hm
  have hsign := signStage_bit (tagW E idx) hne
  have hst : (signStage (tagW E idx)).time cs₁ ≤ (11 * WW E + 42) * cs₁.length :=
    signStage_time_le _ hne
  have hsel : selConst E * cs₁.length = (11 * WW E + 42) * cs₁.length +
      ((shapeList m).length * (testConst E + 1) + 5) * cs₁.length := by
    unfold selConst; ring
  by_cases hneg : num (tagW E idx) cs₁ < 0
  · have hs : slotSel E idx cs₁ = none := by simp [slotSel, hneg.le]
    rw [hs]
    intro ω
    have h5 : 5 * 1 ≤ ((shapeList m).length * (testConst E + 1) + 5) * cs₁.length :=
      Nat.mul_le_mul (by omega) h1
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [slotTrial, TrialCost.RStage.cond, TrialCost.RStage.ofStage, hsign, hneg,
        decide_true, ↓reduceIte, constBitStage, signStage_out, Nat.add_zero]
    omega
  · have hsp := selTrial_spec E idx hm (by omega) hN (List.range' 1 (shapeList m).length)
      (Agree.refl E cs₁) (fun c hc => by rw [List.mem_range'_1] at hc; omega)
    rw [selOf_eq E idx (by omega)] at hsp
    have hbase : ∀ ω, (slotTrial E idx).bit cs₁ ω =
          (selTrial E idx (List.range' 1 (shapeList m).length)).bit cs₁ ω ∧
        (slotTrial E idx).used cs₁ ω =
          (selTrial E idx (List.range' 1 (shapeList m).length)).used cs₁ ω ∧
        (slotTrial E idx).out cs₁ ω =
          (selTrial E idx (List.range' 1 (shapeList m).length)).out cs₁ ω ∧
        (slotTrial E idx).time cs₁ ω = (signStage (tagW E idx)).time cs₁ +
          ((selTrial E idx (List.range' 1 (shapeList m).length)).time cs₁ ω + 1) := by
      intro ω
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [slotTrial, TrialCost.RStage.cond, TrialCost.RStage.ofStage, hsign, hneg,
          signStage_out, TrialCost.shiftBits_zero_eq]
    have hlen : (List.range' 1 (shapeList m).length).length = (shapeList m).length :=
      List.length_range' ..
    rw [hlen] at hsp
    generalize slotSel E idx cs₁ = o at hsp ⊢
    cases o with
    | none =>
      intro ω
      obtain ⟨s1, s2, -, s4⟩ := hbase ω
      obtain ⟨h1', h2', h3'⟩ := hsp ω
      refine ⟨s1.trans h1', s2.trans h2', ?_⟩
      rw [s4]
      nlinarith
    | some q =>
      obtain ⟨cs₃, hag₃, hsp⟩ := hsp
      refine ⟨cs₃, hag₃, fun ω => ?_⟩
      obtain ⟨s1, s2, s3, s4⟩ := hbase ω
      obtain ⟨h1', h2', h3', h4'⟩ := hsp ω
      refine ⟨s1.trans h1', s2.trans h2', s3.trans h3', ?_⟩
      rw [s4]
      nlinarith

theorem slotPrep_spec (idx : Fin (Partition.maxBoxCount E)) {cs₁ : List (Cell (WW E))}
    (hm : Marked cs₁) (hN : ((shapeList m).length : ℤ) < 2 ^ (cs₁.length - 1)) :
    PrepOK E idx cs₁ cs₁ (slotPrep E idx) (slotSel E idx cs₁) := by
  have hne := ne_nil_of_marked hm
  have hsign := signStage_bit (tagW E idx) hne
  by_cases hneg : num (tagW E idx) cs₁ < 0
  · have hs : slotSel E idx cs₁ = none := by simp [slotSel, hneg.le]
    rw [hs]
    show Agree E _ cs₁
    simp only [slotPrep, branchStage, hsign, hneg, decide_true, ↓reduceIte, constBitStage,
      signStage_out]
    exact Agree.refl E cs₁
  · have hsp := selPrep_spec E idx hm (by omega) hN (List.range' 1 (shapeList m).length)
      (Agree.refl E cs₁) (fun c hc => by rw [List.mem_range'_1] at hc; omega)
    rw [selOf_eq E idx (by omega)] at hsp
    have hout : (slotPrep E idx).out cs₁ =
        (selPrep E idx (List.range' 1 (shapeList m).length)).out cs₁ := by
      simp [slotPrep, branchStage, hsign, hneg, signStage_out]
    generalize slotSel E idx cs₁ = o at hsp ⊢
    cases o with
    | none => show Agree E _ cs₁; rwa [hout]
    | some q =>
      obtain ⟨cs₃, hag₃, heq₃⟩ := hsp
      exact ⟨cs₃, hag₃, by rw [hout, heq₃]⟩

/-! ### Unconditional linear-time certificates for `slotPrep` and `slotTrial` -/

private theorem trialCost_linTime_branchStage {w : ℕ} [NeZero w] {A Y N : Stage w}
    {Ka Ky Kn : ℕ} (hA : TrialCost.LinTime A Ka) (hY : TrialCost.LinTime Y Ky)
    (hN : TrialCost.LinTime N Kn) :
    TrialCost.LinTime (branchStage A Y N) (Ka + Ky + Kn + 1) := by
  intro cs hcs
  have hn := TrialCost.one_le_of_marked hcs
  obtain ⟨t₁, l₁⟩ := hA cs hcs
  obtain ⟨t₂, l₂⟩ := hY _ (A.marked cs hcs)
  obtain ⟨t₃, l₃⟩ := hN _ (A.marked cs hcs)
  rw [l₁] at t₂ l₂ t₃ l₃
  simp only [branchStage]
  split_ifs
  · exact ⟨by nlinarith, l₂⟩
  · exact ⟨by nlinarith, l₃⟩

/-- Linear-time constant for `shapeTrial E idx q` (and `shapePrep E idx q`). -/
noncomputable def shapeTrialConst (idx : Fin (Partition.maxBoxCount E)) (q : ValidShape m) : ℕ :=
  Classical.choose (hasCode (slotLayout E idx (slotDim E q.1.1 q.1.2) (slotDim_le E q.1.1 q.2))
    (slotShape E q.1.1 q.1.2 q.2))

theorem shapeTrial_rlinTime (idx : Fin (Partition.maxBoxCount E)) (q : ValidShape m) :
    TrialCost.RLinTime (shapeTrial E idx q) (shapeTrialConst E idx q) :=
  Classical.choose_spec (hasCode (slotLayout E idx (slotDim E q.1.1 q.1.2) (slotDim_le E q.1.1 q.2))
    (slotShape E q.1.1 q.1.2 q.2))

theorem shapePrep_linTime (idx : Fin (Partition.maxBoxCount E)) (q : ValidShape m) :
    TrialCost.LinTime (shapePrep E idx q) (shapeTrialConst E idx q) := by
  intro cs hcs
  have h := shapeTrial_rlinTime E idx q cs (fun _ => false) hcs
  exact ⟨le_trans (Nat.le_add_right _ _) h.1, TrialCost.prepL_length _ _ hcs⟩

noncomputable def branchTrialConst (idx : Fin (Partition.maxBoxCount E)) :
    Option (ValidShape m) → ℕ
  | none => 3
  | some q => shapeTrialConst E idx q

noncomputable def selTrialConst (idx : Fin (Partition.maxBoxCount E)) : List ℕ → ℕ
  | [] => 3
  | c :: cs => testConst E + branchTrialConst E idx (selOf (pairAt m c)) +
      selTrialConst idx cs + 1

/-- Common linear-time constant for both `slotPrep E idx` and `slotTrial E idx`. -/
noncomputable def slotTrialConst (idx : Fin (Partition.maxBoxCount E)) : ℕ :=
  (11 * WW E + 42) + 3 + selTrialConst E idx (List.range' 1 (shapeList m).length) + 1

theorem trialCost_linTime_constBit {w : ℕ} [NeZero w] (v : Bool) :
    TrialCost.LinTime (constBitStage (w := w) v) 3 := fun cs hcs =>
  ⟨by have := TrialCost.one_le_of_marked hcs; show 3 ≤ _; omega, rfl⟩

theorem trialCost_linTime_sign {w : ℕ} [NeZero w] (t : Fin w) :
    TrialCost.LinTime (signStage t) (11 * w + 42) := fun cs hcs =>
  ⟨(linTime_sign t cs hcs).2, (linTime_sign t cs hcs).1⟩

theorem selTrial_rlinTime (idx : Fin (Partition.maxBoxCount E)) :
    ∀ (cands : List ℕ), (∀ c ∈ cands, c ≤ (shapeList m).length) →
      TrialCost.RLinTime (selTrial E idx cands) (selTrialConst E idx cands)
  | [], _ => TrialCost.RLinTime.ofStage (trialCost_linTime_constBit false)
  | c :: cs, hc => by
    have h1 := TrialCost.RLinTime.ofStage (tagTest_linTime E idx (hc c (by simp)))
    have h2 : TrialCost.RLinTime (branchTrial E idx (selOf (pairAt m c)))
        (branchTrialConst E idx (selOf (pairAt m c))) := by
      cases selOf (pairAt m c) with
      | none => exact TrialCost.RLinTime.ofStage (trialCost_linTime_constBit false)
      | some q => exact shapeTrial_rlinTime E idx q
    have h3 := selTrial_rlinTime idx cs (fun c' hc' => hc c' (by simp [hc']))
    exact h1.cond h2 h3

theorem selPrep_linTime (idx : Fin (Partition.maxBoxCount E)) :
    ∀ (cands : List ℕ), (∀ c ∈ cands, c ≤ (shapeList m).length) →
      TrialCost.LinTime (selPrep E idx cands) (selTrialConst E idx cands)
  | [], _ => trialCost_linTime_constBit false
  | c :: cs, hc => by
    have h1 := tagTest_linTime E idx (hc c (by simp))
    have h2 : TrialCost.LinTime (branchPrep E idx (selOf (pairAt m c)))
        (branchTrialConst E idx (selOf (pairAt m c))) := by
      cases selOf (pairAt m c) with
      | none => exact trialCost_linTime_constBit false
      | some q => exact shapePrep_linTime E idx q
    have h3 := selPrep_linTime idx cs (fun c' hc' => hc c' (by simp [hc']))
    exact trialCost_linTime_branchStage h1 h2 h3

theorem slotTrial_rlinTime (idx : Fin (Partition.maxBoxCount E)) :
    TrialCost.RLinTime (slotTrial E idx) (slotTrialConst E idx) :=
  (TrialCost.RLinTime.ofStage (trialCost_linTime_sign (tagW E idx))).cond
    (TrialCost.RLinTime.ofStage (trialCost_linTime_constBit false))
    (selTrial_rlinTime E idx _ fun c hc => by rw [List.mem_range'_1] at hc; omega)

theorem slotPrep_linTime (idx : Fin (Partition.maxBoxCount E)) :
    TrialCost.LinTime (slotPrep E idx) (slotTrialConst E idx) :=
  trialCost_linTime_branchStage
    (trialCost_linTime_sign (tagW E idx))
    (trialCost_linTime_constBit false)
    (selPrep_linTime E idx _ fun c hc => by rw [List.mem_range'_1] at hc; omega)

/-- **The single fixed branch code of slot `idx`.** Depends only on `E` and `idx` (not on `h` or
the shape of the box in the slot): both `slotPrep E idx` and `slotTrial E idx` read the tag from
the prepared tape and select the shape dynamically. -/
noncomputable def slotCode (idx : Fin (Partition.maxBoxCount E)) : Code m where
  w := WW E
  prep := slotPrep E idx
  maskTracks := slotMaskTracks E
  prog := slotTrial E idx
  outTracks := outW E
  K := slotTrialConst E idx
  prep_bound := slotPrep_linTime E idx
  bound := slotTrial_rlinTime E idx

attribute [local instance] Code.nz

/-- Fixed list of all slot codes, one per slot `idx : Fin (Partition.maxBoxCount E)`. -/
noncomputable def stdSlotCodes : List (Code m) :=
  (List.finRange (Partition.maxBoxCount E)).map (slotCode E)

theorem slotCode_mem_stdSlotCodes (idx : Fin (Partition.maxBoxCount E)) :
    slotCode E idx ∈ stdSlotCodes E :=
  List.mem_map.2 ⟨idx, List.mem_finRange _, rfl⟩

/-! ### Correctness of `slotCode E idx` on `stdOut E h` -/

theorem tagT_ne_widT (idx idx' : Fin (Partition.maxBoxCount E))
    (t : Fin (Branches.kernelDim E)) : tagT E idx ≠ widT E idx' t := by
  intro e
  have := trackIdx_injective e
  simp at this

theorem num_tagW_stdOut (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    num (tagW E idx) (stdOut E h) = num (tagT E idx) (prepCells E h) := by
  rw [tagW, stdOut, num_castAdd_map_widenCell]
  exact num_postCells_of_ne E h (trackIdx_ne_zero (by simp)) (tagT_ne_widT E idx)

theorem track_maskW_stdOut (h : Fin k → ℤ) (t : Fin (Branches.kernelDim E)) :
    track (maskW E t) (stdOut E h) = List.replicate (stdOut E h).length false := by
  rw [stdOut, List.length_map]
  unfold track maskW
  rw [List.map_map]
  have hfun : (fun x : Cell (W E) => widenCell (trialExtra E) x
      (Fin.natAdd (W E) ⟨Branches.kernelDim E + t.val, by
        have := t.isLt; unfold trialExtra; omega⟩)) = fun _ => false :=
    funext fun x => Fin.append_right x (fun _ => false) _
  show List.map (fun x => widenCell (trialExtra E) x (Fin.natAdd (W E) _)) (postCells E h) = _
  rw [hfun, List.map_const']

theorem shapeList_length_lt (h : Fin k → ℤ) :
    ((shapeList m).length : ℤ) < 2 ^ ((stdOut E h).length - 1) := by
  have hl := length_stdOut E h
  have h1 := Prepare.scale_mul_two_pow_lt (E := E) (h := h) (n := (stdOut E h).length)
    (by omega)
  have h2 : (shapeList m).length ≤ Prepare.scaleConst E := by unfold Prepare.scaleConst; omega
  have h3 : Prepare.scaleConst E ≤ Prepare.scaleConst E * 2 ^ inputLen h :=
    Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  exact_mod_cast (h2.trans h3).trans_lt h1

theorem encodes_agree (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    {S : Finset (Fin m)} {l : List (Fin m)} (hl : ∀ i, i ∈ l) {cs₃ : List (Cell (WW E))}
    (hag : Agree E cs₃ (stdOut E h)) :
    TrialCost.Encodes (slotLayout E idx (slotDim E S l) (slotDim_le E S hl))
      (slotData E h idx S l hl) cs₃ := by
  have hE := encodes_slot E h idx S l hl
  exact ⟨hag.marked (marked_stdOut E h),
    fun j => (hag.num_eq (widW_ne_scrW E idx _)).trans (hE.width j),
    fun r => (hag.num_eq (offW_ne_scrW E idx r)).trans (hE.offset r)⟩

private theorem not_prepWrites_maskW_of_ge (idx : Fin (Partition.maxBoxCount E)) {d : ℕ}
    (hd : d ≤ Branches.kernelDim E) {t : Fin (Branches.kernelDim E)} (ht : d ≤ t.val)
    (j : Fin d) : ¬ TrialCost.PrepWrites (slotLayout E idx d hd) j (maskW E t) := by
  rintro (h | h | h) <;>
    (have hv := congrArg Fin.val h
     simp only [slotLayout, slotIdx, maskW, Fin.val_natAdd] at hv
     have := j.isLt; have := t.isLt; omega)

private theorem sum_fin_ite_lt {d D : ℕ} (hd : d ≤ D) (f : Fin d → ℕ) :
    ∑ t : Fin D, (if h : t.val < d then f ⟨t.val, h⟩ else 0) = ∑ j : Fin d, f j := by
  have h1 : ∑ t : Fin D, (if h : t.val < d then f ⟨t.val, h⟩ else 0) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin D => t.val < d),
        if h : t.val < d then f ⟨t.val, h⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> rfl
  rw [h1]
  refine Finset.sum_bij (fun t ht => ⟨t.val, (Finset.mem_filter.1 ht).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j _
    exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hd⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  · intro t ht
    have hlt : t.val < d := (Finset.mem_filter.1 ht).2
    simp [hlt]

theorem slotMarks_some (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    {S : Finset (Fin m)} {l : List (Fin m)} (hl : ∀ i, i ∈ l) (hmem : (S, l) ∈ shapeList m)
    (hTag : slotSel E idx (stdOut E h) = some ⟨(S, l), hl⟩) :
    ((slotCode E idx).maskTracks.flatMap fun t =>
      Cost.Unary.collect (track t ((slotCode E idx).prep.out (stdOut E h)))).length =
      Padding.boxLen (((slotShape E S l hl).box (slotData E h idx S l hl)).toBox) := by
  have hsp := slotPrep_spec E idx (marked_stdOut E h) (shapeList_length_lt E h)
  rw [hTag] at hsp
  obtain ⟨cs₃, hag₃, hout⟩ := hsp
  have hE := encodes_agree E h idx (S := S) (l := l) hl hag₃
  have hF : TrialCost.Fits (slotShape E S l hl) (slotData E h idx S l hl) cs₃.length :=
    hag₃.1 ▸ fits_slot E h idx hmem hl
  obtain ⟨_, hpres, hmask⟩ := TrialCost.prepL_spec _ (slotData E h idx S l hl).width _
    (List.nodup_finRange _) hE.marked (fun j _ => hE.width j)
    (slotData E h idx S l hl).width_pos hF.1
  change ((List.finRange (Branches.kernelDim E)).map (maskW E) |>.flatMap fun tr =>
    Cost.Unary.collect (track tr ((slotPrep E idx).out (stdOut E h)))).length = _
  rw [hout, List.flatMap_map, List.length_flatMap, ← Fin.sum_univ_def]
  have hterm : ∀ t : Fin (Branches.kernelDim E),
      (Cost.Unary.collect (track (maskW E t) ((shapePrep E idx ⟨(S, l), hl⟩).out cs₃))).length =
      if ht : t.val < slotDim E S l then
        Padding.fieldLen ((slotData E h idx S l hl).width ⟨t.val, ht⟩) else 0 := by
    intro t
    split_ifs with ht
    · have hm := (hmask ⟨t.val, ht⟩ (List.mem_finRange _)).2
      have htr : maskW E t =
          (slotLayout E idx (slotDim E S l) (slotDim_le E S hl)).idx (.mask ⟨t.val, ht⟩) := rfl
      rw [htr, shapePrep, hm, Ready.collect_mask]
    · have htr := hpres (maskW E t) fun j _ =>
        not_prepWrites_maskW_of_ge E idx (slotDim_le E S hl) (by omega) j
      rw [shapePrep, htr, hag₃.2 (maskW E t) (maskW_ne_scrW E t), track_maskW_stdOut,
        collect_replicate_false, List.length_nil]
  simp_rw [hterm]
  exact sum_fin_ite_lt (slotDim_le E S hl) fun j =>
    Padding.fieldLen ((slotData E h idx S l hl).width j)

theorem slotMarks_none (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (hTag : slotSel E idx (stdOut E h) = none) :
    ((slotCode E idx).maskTracks.flatMap fun t =>
      Cost.Unary.collect (track t ((slotCode E idx).prep.out (stdOut E h)))).length =
      Padding.boxLen (emptyBox m) := by
  have hsp := slotPrep_spec E idx (marked_stdOut E h) (shapeList_length_lt E h)
  rw [hTag] at hsp
  change ((List.finRange (Branches.kernelDim E)).map (maskW E) |>.flatMap fun tr =>
    Cost.Unary.collect (track tr ((slotPrep E idx).out (stdOut E h)))).length = _
  rw [List.flatMap_map, List.length_flatMap, ← Fin.sum_univ_def, boxLen_emptyBox]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [hsp.2 (maskW E t) (maskW_ne_scrW E t), track_maskW_stdOut, collect_replicate_false,
    List.length_nil]

theorem slotSample_some (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    {S : Finset (Fin m)} {l : List (Fin m)} (hl : ∀ i, i ∈ l) (hmem : (S, l) ∈ shapeList m)
    (hTag : slotSel E idx (stdOut E h) = some ⟨(S, l), hl⟩) (ω : Cost.Stream) :
    (TrialCost.stageTrial (slotCode E idx).prog (slotCode E idx).outTracks
        (marked_stdOut E h)).used ω =
      Padding.boxLen (((slotShape E S l hl).box (slotData E h idx S l hl)).toBox) ∧
    (TrialCost.stageTrial (slotCode E idx).prog (slotCode E idx).outTracks
        (marked_stdOut E h)).result ω =
      Padding.decode [((slotShape E S l hl).box (slotData E h idx S l hl)).toBox]
        (takeBits ω (Padding.boxLen (((slotShape E S l hl).box (slotData E h idx S l hl)).toBox))) := by
  have hs := slotTrial_spec E idx (marked_stdOut E h) (shapeList_length_lt E h)
  rw [hTag] at hs
  obtain ⟨cs₃, hag₃, hs⟩ := hs
  obtain ⟨h1, h2, h3, -⟩ := hs ω
  have hE := encodes_agree E h idx (S := S) (l := l) hl hag₃
  have hF : TrialCost.Fits (slotShape E S l hl) (slotData E h idx S l hl) cs₃.length :=
    hag₃.1 ▸ fits_slot E h idx hmem hl
  have k₁ := TrialCost.trialOf_spec _ _ _ hE hF ω
  have ew : Padding.wordLen [((slotShape E S l hl).box (slotData E h idx S l hl)).toBox] =
      Padding.boxLen (((slotShape E S l hl).box (slotData E h idx S l hl)).toBox) := by
    simp [Padding.wordLen, Padding.headerLen, Padding.payloadLen]
  rw [ew] at k₁
  refine ⟨?_, ?_⟩
  · show (slotTrial E idx).used (stdOut E h) ω = _
    rw [h2]
    exact k₁.1
  · have e₁ : (TrialCost.stageTrial (slotCode E idx).prog (slotCode E idx).outTracks
        (marked_stdOut E h)).result ω =
        (TrialCost.trialOf (slotLayout E idx (slotDim E S l) (slotDim_le E S hl))
          (slotShape E S l hl) hE.marked).result ω := by
      simp only [TrialCost.stageTrial, TrialCost.trialOf, slotCode, h1, h3]
      rfl
    exact e₁.trans k₁.2

theorem slotSample_none (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (hTag : slotSel E idx (stdOut E h) = none) (ω : Cost.Stream) :
    (TrialCost.stageTrial (slotCode E idx).prog (slotCode E idx).outTracks
        (marked_stdOut E h)).used ω = Padding.boxLen (emptyBox m) ∧
    (TrialCost.stageTrial (slotCode E idx).prog (slotCode E idx).outTracks
        (marked_stdOut E h)).result ω =
      Padding.decode [emptyBox m] (takeBits ω (Padding.boxLen (emptyBox m))) := by
  have hs := slotTrial_spec E idx (marked_stdOut E h) (shapeList_length_lt E h)
  rw [hTag] at hs
  obtain ⟨h1, h2, -⟩ := hs ω
  refine ⟨?_, ?_⟩
  · show (slotTrial E idx).used (stdOut E h) ω = _
    rw [boxLen_emptyBox]
    exact h2
  · simp only [TrialCost.stageTrial, slotCode, h1, Bool.false_eq_true, ↓reduceIte,
      boxLen_emptyBox, takeBits, List.ofFn_zero, decode_emptyBox]

/-- The prepared branch of slot `idx` with shape `(S, l)`: its code is the single fixed
tag-selecting code `slotCode E idx` and its tape is `stdOut E h`. -/
noncomputable def readyOfSlot (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (S : Finset (Fin m)) (l : List (Fin m)) (hl : ∀ i, i ∈ l) (hmem : (S, l) ∈ shapeList m)
    (hTag : slotSel E idx (stdOut E h) = some ⟨(S, l), hl⟩) : Ready m where
  code := slotCode E idx
  cs := stdOut E h
  marked := marked_stdOut E h
  box := ((slotShape E S l hl).box (slotData E h idx S l hl)).toBox
  marks_eq := slotMarks_some E h idx hl hmem hTag
  sample_eq := slotSample_some E h idx hl hmem hTag

/-- The prepared branch of an inactive slot `idx`: same fixed code `slotCode E idx` and tape
`stdOut E h`, representing `emptyBox m` (reads no bits and always rejects). -/
noncomputable def emptySlotReady (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (hTag : slotSel E idx (stdOut E h) = none) : Ready m where
  code := slotCode E idx
  cs := stdOut E h
  marked := marked_stdOut E h
  box := emptyBox m
  marks_eq := slotMarks_none E h idx hTag
  sample_eq := slotSample_none E h idx hTag

/-- The prepared branch of slot `idx`, read from the tag of the slot. -/
noncomputable def slotReady (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    Option (Ready m) :=
  if h0 : num (tagT E idx) (prepCells E h) ≤ 0 then none
  else
    match hp : (shapeList m)[(num (tagT E idx) (prepCells E h)).toNat - 1]? with
    | none => none
    | some (S, l) =>
      if hl : ∀ i, i ∈ l then
        have hTag : slotSel E idx (stdOut E h) = some ⟨(S, l), hl⟩ := by
          unfold slotSel pairAt
          rw [num_tagW_stdOut, ite_eq_right h0, hp]
          simp [selOf, hl]
        some (readyOfSlot E h idx S l hl (List.mem_of_getElem? hp) hTag)
      else none

theorem slotReady_eq_some {h : Fin k → ℤ} {idx : Fin (Partition.maxBoxCount E)} {r : Ready m}
    (hr : slotReady E h idx = some r) :
    ∃ S l hl hmem hTag, r = readyOfSlot E h idx S l hl hmem hTag := by
  unfold slotReady at hr
  split_ifs at hr
  split at hr
  · simp at hr
  · rename_i S l hp
    split_ifs at hr with hl
    exact ⟨S, l, hl, List.mem_of_getElem? hp, _, (Option.some.inj hr).symm⟩

theorem slotReady_none_iff_slotSel_none (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    slotReady E h idx = none ↔ slotSel E idx (stdOut E h) = none := by
  have hsel : slotSel E idx (stdOut E h) =
      if num (tagT E idx) (prepCells E h) ≤ 0 then none
      else selOf (shapeList m)[(num (tagT E idx) (prepCells E h)).toNat - 1]? := by
    unfold slotSel pairAt
    rw [num_tagW_stdOut]
  rw [hsel]
  unfold slotReady
  by_cases h0 : num (tagT E idx) (prepCells E h) ≤ 0
  · simp [h0]
  · simp only [h0, ↓reduceDIte, ↓reduceIte]
    split
    · rename_i hp
      simp [hp, selOf]
    · rename_i S l hp
      simp only [hp]
      by_cases hl : ∀ i, i ∈ l <;> simp [selOf, hl]

theorem box_readyOfSlot (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E))
    (S : Finset (Fin m)) (l : List (Fin m)) (hl : ∀ i, i ∈ l) (hmem : (S, l) ∈ shapeList m)
    (hTag : slotSel E idx (stdOut E h) = some ⟨(S, l), hl⟩) :
    (readyOfSlot E h idx S l hl hmem hTag).box =
      ({ dim := slotDim E S l
         width := fun t => max 1 (num (widT E idx ⟨t.val, lt_of_lt_of_le t.isLt
           (slotDim_le E S hl)⟩) (prepCells E h)).toNat
         width_pos := fun _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
         den := (Order.recovery (Vertices.cmat ℚ (Branches.augMat E S)) hl).den
         den_pos := (Order.recovery (Vertices.cmat ℚ (Branches.augMat E S)) hl).den_pos
         offset := fun i => num (offT E idx i) (prepCells E h)
         linear := (Order.recovery (Vertices.cmat ℚ (Branches.augMat E S)) hl).coefNum } :
        AffineBox m).toBox := by
  simp only [readyOfSlot, slotShape, slotData, TrialCost.Shape.box]
  congr 2
  · funext t
    rw [num_widT_postCells]
    omega
  · funext i
    exact num_postCells_of_ne E h (offT_ne_zero E idx i) (offT_ne_widT E idx · i)

theorem slotReady_box (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    (slotReady E h idx).map Ready.box =
      (decodeSlot E (prepCells E h) idx).map AffineBox.toBox := by
  unfold slotReady decodeSlot
  simp only [tagT]
  by_cases htag : num (trackIdx (Track.boxTag idx : Track k m (Branches.kernelDim E)
    (Partition.maxBoxCount E))) (prepCells E h) ≤ 0
  · simp only [htag, ↓reduceDIte, ↓reduceIte, Option.map_none]
  · simp only [htag, ↓reduceDIte, ↓reduceIte]
    split
    · rename_i hp
      simp only [hp, Option.map_none]
    · rename_i S l hp
      simp only [hp]
      split_ifs with hl
      · simp only [Option.map_some]
        rw [box_readyOfSlot]
        rfl
      · rfl

/-! ### The prepared family read from the tape -/

/-- Fixed finite pool of branch codes: one fixed tag-selecting code per slot (`stdSlotCodes E`). -/
noncomputable def stdCodePool : List (Code m) := stdSlotCodes E

/-- The prepared branches: one per slot whose tag names a shape, all reading `stdOut E h` with
their fixed tag-selecting code `slotCode E idx`. -/
noncomputable def stdBranches (h : Fin k → ℤ) : List (Ready m) :=
  (List.finRange (Partition.maxBoxCount E)).filterMap (slotReady E h)

theorem mem_stdBranches {h : Fin k → ℤ} {r : Ready m} (hr : r ∈ stdBranches E h) :
    ∃ idx S l hl hmem hTag, r = readyOfSlot E h idx S l hl hmem hTag := by
  obtain ⟨idx, -, hidx⟩ := List.mem_filterMap.1 hr
  obtain ⟨S, l, hl, hmem, hTag, rfl⟩ := slotReady_eq_some E hidx
  exact ⟨idx, S, l, hl, hmem, hTag, rfl⟩

theorem stdBranches_cs {h : Fin k → ℤ} {r : Ready m} (hr : r ∈ stdBranches E h) :
    r.code.w = WW E ∧ HEq r.cs (stdOut E h) := by
  obtain ⟨idx, S, l, hl, hmem, hTag, rfl⟩ := mem_stdBranches E hr
  exact ⟨rfl, HEq.rfl⟩

theorem stdBranches_boxes (h : Fin k → ℤ) :
    (stdBranches E h).map Ready.box = Partition.partitionBoxes E h := by
  unfold stdBranches Partition.partitionBoxes
  rw [List.map_filterMap, ← decodeBoxes_prepCells, decodeBoxes, List.map_filterMap]
  exact List.filterMap_congr fun idx _ => slotReady_box E h idx

/-- **The standard prepared family.** Its preparation time is the exact time of the run of
`stdProg E` (`stdProg_runs`), and every branch runs the single fixed tag-selecting code
`slotCode E idx` (from `stdCodePool E = stdSlotCodes E`) on the tape `stdOut E h` left by that
run: both mask preparation (`slotPrep E idx`) and trial execution (`slotTrial E idx`) read the tag
written on `stdOut E h` and select the shape dynamically, with their full selection cost charged
inside `Ready.work` and `Family.sampler.cost`. -/
noncomputable def standardFamily : PreparedFamily E where
  prepTime := stdTime E
  branches := stdBranches E
  codePool := stdCodePool E
  prepConst := stdConst E
  lenConst := 1 + headroom E + (slotMargin E + 1)
  lenConst_pos := by omega
  prepTime_le := stdTime_le_stdConst E
  boxes_eq := stdBranches_boxes E
  codes_mem h r hr := by
    obtain ⟨idx, S, l, hl, hmem, hTag, rfl⟩ := mem_stdBranches E hr
    exact slotCode_mem_stdSlotCodes E idx
  tape_len_le h r hr := by
    obtain ⟨idx, S, l, hl, hmem, hTag, rfl⟩ := mem_stdBranches E hr
    show (stdOut E h).length ≤ _
    rw [length_stdOut]
    have := lin_aux (a := 0) (b := 1) (c := headroom E + (slotMargin E + 1)) (one_le_inputLen h)
    simp only [zero_add, one_mul] at this
    calc inputLen h + headroom E + (slotMargin E + 1)
        = inputLen h + (headroom E + (slotMargin E + 1)) := by ring
      _ ≤ (1 + (headroom E + (slotMargin E + 1))) * inputLen h := this
      _ = (1 + headroom E + (slotMargin E + 1)) * inputLen h := by ring

theorem standardFamily_decideCost (h : Fin k → ℤ) :
    ((standardFamily E).exec h).decideCost = stdTime E h :=
  boundedExecution_decideCost _ _

theorem standardFamily_bit (h : Fin k → ℤ) :
    decide (((standardFamily E).exec h).decision ≠ .empty) =
      decide (Partition.partitionBoxes E h ≠ []) := by
  have : ((standardFamily E).exec h).decision = .empty ↔ Partition.partitionBoxes E h = [] := by
    unfold PreparedFamily.exec
    rw [boundedExecution_decision_eq_empty_iff, ← (standardFamily E).boxes_eq h]
    simp
  simp only [ne_eq, this]

/-- **Theorem (Bounded standard form)** (`sampling:bounded`). For a fixed integer matrix `E` there
are constants `C_prep`, `C_time`, `C_space` depending only on `E` such that, for every right-hand
side `h` with `relax E h` bounded, the single procedure `(standardFamily E).exec h`:
1. first runs the fixed bit program `stdProg E` deterministically (no random bits) in exactly
   `decideCost ≤ C_prep * inputLen h` bit steps, leaving the tape `stdOut E h`; its register bit
   decides emptiness;
2. the preparation wrote the boxes of `Partition.partitionAffineBoxes E h` on the tape, and every
   prepared branch reads exactly that tape (`stdOut E h`, with the work tracks) using its fixed
   tag-selecting code `slotCode E idx`;
3. classifies `fiber E h` correctly, with `.empty` iff `fiber E h = ∅` (no restarts then);
4. if `fiber E h` is nonempty, outputs an exactly uniform point of `fiber E h` and halts almost
   surely;
5. has expected total time (preparation plus sampling, tag selection included) at most
   `C_time * inputLen h`;
6. uses workspace at most `C_space * inputLen h` for the prepared list and one trial. -/
theorem bounded_standard_form :
    ∃ C_prep C_time C_space : ℕ, ∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) →
      let e := (standardFamily E).exec h
      (∀ ω, Cost.Runs (stdProg E) (prepInput E h) ω
          ⟨Arithmetic.rest (stdOut E h) [], [], decide (e.decision ≠ .empty)⟩ 0 e.decideCost) ∧
        e.decideCost ≤ C_prep * inputLen h ∧
        (Prepare.decodeBoxes E (prepCells E h) = Partition.partitionAffineBoxes E h ∧
          ∀ r ∈ (standardFamily E).branches h, r.code.w = WW E ∧ HEq r.cs (stdOut E h)) ∧
        ClassifiesAs (fiber E h) e.decision ∧
        (e.decision = .empty ↔ fiber E h = ∅) ∧
        ((fiber E h).Nonempty →
          UniformOutput fairBits e.sample (fiber E h) ∧
            fairBits {ω | e.sample ω = none} = 0) ∧
        ∫⁻ ω, totalTime e ω ∂fairBits ≤ ((C_time * inputLen h : ℕ) : ℝ≥0∞) ∧
        (∀ ω, spaceBudget ((standardFamily E).branches h) ω ≤ C_space * inputLen h) := by
  obtain ⟨C_time, hT⟩ := (standardFamily E).totalTime_linear
  obtain ⟨C_space, hS⟩ := (standardFamily E).space_le
  refine ⟨stdConst E, C_time, C_space, fun h hb => ?_⟩
  intro e
  refine ⟨fun ω => ?_, ?_, ⟨decodeBoxes_prepCells E h, fun r hr => stdBranches_cs E hr⟩,
    (standardFamily E).classify hb, (standardFamily E).decision_empty_iff hb,
    fun hne => ⟨(standardFamily E).uniform hb hne, (standardFamily E).halts hb hne⟩,
    hT h hb, hS h⟩
  · rw [standardFamily_bit, standardFamily_decideCost]
    exact stdProg_runs E h ω
  · rw [standardFamily_decideCost]
    exact stdTime_le_stdConst E h

/-! ### Fixed-header all-slots execution

Indexes all `Partition.maxBoxCount E` slots with a fixed header of `fieldLen (maxBoxCount E)` bits
and the fixed code list `stdSlotCodes E`, independent of the right-hand side `h`. Inactive slots
run the same fixed `slotCode E idx` on `stdOut E h`, read zero bits and reject (`emptyBox m`). -/

/-- Prepared branch of slot `idx` in the fixed-header all-slots model: active slots yield their
box, inactive slots yield `emptyBox m`, both with the same fixed code `slotCode E idx` and tape
`stdOut E h`. -/
noncomputable def slotReadyFull (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) : Ready m :=
  match hr : slotReady E h idx with
  | some r => r
  | none => emptySlotReady E h idx ((slotReady_none_iff_slotSel_none E h idx).1 hr)

theorem slotReadyFull_code (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    (slotReadyFull E h idx).code = slotCode E idx := by
  unfold slotReadyFull
  split
  · rename_i r hr
    obtain ⟨S, l, hl, hmem, hTag, rfl⟩ := slotReady_eq_some E hr
    rfl
  · rfl

theorem slotReadyFull_cs (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    (slotReadyFull E h idx).code.w = WW E ∧ HEq (slotReadyFull E h idx).cs (stdOut E h) := by
  unfold slotReadyFull
  split
  · rename_i r hr
    obtain ⟨S, l, hl, hmem, hTag, rfl⟩ := slotReady_eq_some E hr
    exact ⟨rfl, HEq.rfl⟩
  · exact ⟨rfl, HEq.rfl⟩

theorem slotReadyFull_length (h : Fin k → ℤ) (idx : Fin (Partition.maxBoxCount E)) :
    (slotReadyFull E h idx).cs.length = (stdOut E h).length := by
  unfold slotReadyFull
  split
  · rename_i r hr
    obtain ⟨S, l, hl, hmem, hTag, rfl⟩ := slotReady_eq_some E hr
    rfl
  · rfl

/-- Fixed-length list of all `Partition.maxBoxCount E` slots on `stdOut E h`. -/
noncomputable def stdSlots (h : Fin k → ℤ) : List (Ready m) :=
  (List.finRange (Partition.maxBoxCount E)).map (slotReadyFull E h)

theorem stdSlots_length (h : Fin k → ℤ) : (stdSlots E h).length = Partition.maxBoxCount E := by
  simp [stdSlots]

/-- Every slot has its fixed code `slotCode E idx`, completely independent of `h`. -/
theorem stdSlots_map_code (h : Fin k → ℤ) : (stdSlots E h).map Ready.code = stdSlotCodes E := by
  unfold stdSlots stdSlotCodes
  rw [List.map_map]
  exact List.map_congr_left fun idx _ => slotReadyFull_code E h idx

/-- The header length of `Family.sampler (stdSlots E h)` depends only on `E`. -/
theorem stdSlots_header (h : Fin k → ℤ) :
    header (stdSlots E h) = Padding.fieldLen (Partition.maxBoxCount E) := by
  rw [header, stdSlots_length]

theorem stdSlots_cs {h : Fin k → ℤ} {r : Ready m} (hr : r ∈ stdSlots E h) :
    r.code.w = WW E ∧ HEq r.cs (stdOut E h) := by
  obtain ⟨idx, -, rfl⟩ := List.mem_map.1 hr
  exact slotReadyFull_cs E h idx

private theorem represents_map_option_empty {bs : List (Option (Box (Fin m → ℕ)))}
    {S : Set (Fin m → ℕ)} (h : Box.Represents (bs.filterMap id) S) :
    Box.Represents (bs.map fun o => o.getD (emptyBox m)) S := by
  have hmem : ∀ B ∈ bs.map (fun o => o.getD (emptyBox m)),
      B ∈ bs.filterMap id ∨ B = emptyBox m := by
    intro B hB
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hB
    cases o with
    | none => exact Or.inr rfl
    | some B' => exact Or.inl (List.mem_filterMap.2 ⟨some B', ho, rfl⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rcases hmem B hB with hB' | rfl
    · exact h.injOn B hB'
    · simp [Set.InjOn]
  · have hpair := h.pairwise
    clear h hmem
    induction bs with
    | nil => exact List.Pairwise.nil
    | cons o bs ih =>
      cases o with
      | none =>
        have hpair' : (bs.filterMap id).Pairwise fun B B' => Disjoint B.image B'.image := by
          simpa [List.filterMap] using hpair
        simp only [List.map_cons, Option.getD_none, List.pairwise_cons]
        exact ⟨fun B' _ => by simp, ih hpair'⟩
      | some B =>
        have hpair' : (∀ B' ∈ bs.filterMap id, Disjoint B.image B'.image) ∧
            (bs.filterMap id).Pairwise fun B B' => Disjoint B.image B'.image := by
          simpa [List.filterMap, List.pairwise_cons] using hpair
        simp only [List.map_cons, Option.getD_some, List.pairwise_cons]
        refine ⟨fun B' hB' => ?_, ih hpair'.2⟩
        obtain ⟨o', ho', rfl⟩ := List.mem_map.1 hB'
        cases o' with
        | none => simp
        | some B'' => exact hpair'.1 B'' (List.mem_filterMap.2 ⟨some B'', ho', rfl⟩)
  · rw [h.cover]
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨B, hB, hx⟩
      obtain ⟨o, ho, hB'⟩ := List.mem_filterMap.1 hB
      cases o with
      | none => simp at hB'
      | some B' =>
        simp only [id_eq, Option.some.injEq] at hB'
        subst hB'
        exact ⟨B', List.mem_map.2 ⟨some B', ho, rfl⟩, hx⟩
    · rintro ⟨B, hB, hx⟩
      rcases hmem B hB with hB' | rfl
      · exact ⟨B, hB', hx⟩
      · simp at hx

theorem stdSlots_boxes_eq (h : Fin k → ℤ) :
    (stdSlots E h).map Ready.box =
      ((List.finRange (Partition.maxBoxCount E)).map fun idx =>
        (slotReady E h idx).map Ready.box).map fun o => o.getD (emptyBox m) := by
  unfold stdSlots
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun idx _ => ?_
  simp only [Function.comp_apply, slotReadyFull]
  split
  · rename_i r hr; simp [hr]
  · rename_i hr; simp [hr, emptySlotReady]

theorem stdSlots_filterMap_boxes (h : Fin k → ℤ) :
    (((List.finRange (Partition.maxBoxCount E)).map fun idx =>
      (slotReady E h idx).map Ready.box).filterMap id) = Partition.partitionBoxes E h := by
  rw [List.filterMap_map, ← stdBranches_boxes E h, stdBranches, List.map_filterMap]
  rfl

theorem stdSlots_represents {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h)) :
    Box.Represents ((stdSlots E h).map Ready.box) (fiber E h) := by
  rw [stdSlots_boxes_eq]
  refine represents_map_option_empty ?_
  rw [stdSlots_filterMap_boxes]
  exact Partition.partitionBoxes_represents hb

theorem stdSlots_box_mem {h : Fin k → ℤ} {B : Box (Fin m → ℕ)}
    (hB : B ∈ (stdSlots E h).map Ready.box) :
    B ∈ Partition.partitionBoxes E h ∨ B = emptyBox m := by
  rw [stdSlots_boxes_eq] at hB
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hB
  cases o with
  | none => exact Or.inr rfl
  | some B' =>
    left
    rw [← stdSlots_filterMap_boxes E h]
    exact List.mem_filterMap.2 ⟨some B', ho, rfl⟩

theorem stdSlots_maxDim_le (h : Fin k → ℤ) :
    Box.maxDim ((stdSlots E h).map Ready.box) ≤ Branches.kernelDim E := by
  have hle : ∀ B ∈ (stdSlots E h).map Ready.box, B.dim ≤ Branches.kernelDim E := by
    intro B hB
    rcases stdSlots_box_mem E hB with hB' | rfl
    · exact (Box.dim_le_maxDim hB').trans (Partition.partitionBoxes_maxDim_le E h)
    · exact Nat.zero_le _
  generalize (stdSlots E h).map Ready.box = bs at hle ⊢
  induction bs with
  | nil => simp [Box.maxDim]
  | cons B bs ih =>
    simp only [Box.maxDim, List.map_cons, List.foldr_cons]
    exact max_le (hle B (by simp)) (ih fun B' hB' => hle B' (by simp [hB']))

theorem stdSlots_sizeBound {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    (hne : (fiber E h).Nonempty) :
    Box.SizeBound ((stdSlots E h).map Ready.box) (Partition.minDensity E)⁻¹ (fiber E h) := by
  have hsb := (Partition.partitionBoxes_densityBound hb).sizeBound
    (Partition.minDensity_pos E) (Partition.partitionBoxes_represents hb)
  have hden_le_one : Partition.minDensity E ≤ 1 := by
    simpa using Partition.minDensity_le_pow E (Nat.zero_le _)
  have hinv_ge_one : (1 : ℝ) ≤ (Partition.minDensity E)⁻¹ :=
    one_le_inv₀ (Partition.minDensity_pos E) |>.2 hden_le_one
  have hcard_ge_one : (1 : ℝ) ≤ (fiber E h).ncard := by
    exact_mod_cast (Set.ncard_pos (Partition.partitionBoxes_represents hb).finite).2 hne
  intro B hB
  rcases stdSlots_box_mem E hB with hB' | rfl
  · exact hsb B hB'
  · simp only [emptyBox_size, Nat.cast_one]
    nlinarith

/-- **The fixed-header all-slots execution for a bounded standard form.**
Runs `stdProg E` deterministically; if its register bit is `false` (`partitionBoxes E h = []`),
returns `.empty` with no sampling; otherwise restarts `Family.sampler (stdSlots E h)`, whose
branch code list `stdSlotCodes E`, slot count `maxBoxCount E`, and header length
`fieldLen (maxBoxCount E)` are completely fixed by `E`. -/
noncomputable def fixedStandardExec (h : Fin k → ℤ) : Execution (Fin m → ℕ) :=
  if Partition.partitionBoxes E h = [] then
    { decision := .empty
      decideCost := stdTime E h
      sample := fun _ => none
      sampleCost := fun _ => 0
      bitsRead := fun _ => 0 }
  else
    Execution.ofTrial .finite (stdTime E h) (sampler (stdSlots E h))

theorem fixedStandardExec_decideCost (h : Fin k → ℤ) :
    (fixedStandardExec E h).decideCost = stdTime E h := by
  unfold fixedStandardExec
  split_ifs <;> rfl

theorem fixedStandardExec_bit (h : Fin k → ℤ) :
    decide ((fixedStandardExec E h).decision ≠ .empty) =
      decide (Partition.partitionBoxes E h ≠ []) := by
  unfold fixedStandardExec
  split_ifs with h0 <;> simp [h0, Execution.ofTrial]

theorem fixedStandardExec_classify {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h)) :
    ClassifiesAs (fiber E h) (fixedStandardExec E h).decision := by
  unfold fixedStandardExec
  split_ifs with h0
  · exact (Partition.partitionBoxes_eq_nil_iff hb).2 h0
  · refine ⟨(Partition.partitionBoxes_represents hb).finite, ?_⟩
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    exact h0 ((Partition.partitionBoxes_eq_nil_iff hb).1 hemp)

theorem fixedStandardExec_empty_iff {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h)) :
    (fixedStandardExec E h).decision = .empty ↔ fiber E h = ∅ := by
  have hc := fixedStandardExec_classify E hb
  constructor
  · intro he; rw [he] at hc; exact hc
  · intro hS; exact hc.unique hS

theorem fixedStandardExec_uniform {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    (hne : (fiber E h).Nonempty) :
    UniformOutput fairBits (fixedStandardExec E h).sample (fiber E h) := by
  have hne_bs : Partition.partitionBoxes E h ≠ [] := fun h0 =>
    hne.ne_empty ((Partition.partitionBoxes_eq_nil_iff hb).2 h0)
  unfold fixedStandardExec
  rw [ite_eq_right hne_bs]
  exact Uniform.ofTrial_uniform_of_decode .finite (stdTime E h) (stdSlots_represents E hb)
    fun ω => (sampler_spec (stdSlots E h) ω).2

theorem fixedStandardExec_halts {h : Fin k → ℤ} (hb : Bornology.IsBounded (relax E h))
    (hne : (fiber E h).Nonempty) :
    fairBits {ω | (fixedStandardExec E h).sample ω = none} = 0 := by
  have hne_bs : Partition.partitionBoxes E h ≠ [] := fun h0 =>
    hne.ne_empty ((Partition.partitionBoxes_eq_nil_iff hb).2 h0)
  unfold fixedStandardExec
  rw [ite_eq_right hne_bs]
  exact Uniform.ofTrial_halts_of_decode .finite (stdTime E h) (stdSlots_represents E hb) hne
    fun ω => (sampler_spec (stdSlots E h) ω).2

theorem stdSlots_len_le (h : Fin k → ℤ) :
    ∀ r ∈ stdSlots E h, r.cs.length ≤ (1 + headroom E + (slotMargin E + 1)) * inputLen h := by
  intro r hr
  obtain ⟨idx, -, rfl⟩ := List.mem_map.1 hr
  rw [slotReadyFull_length, length_stdOut]
  have := lin_aux (a := 0) (b := 1) (c := headroom E + (slotMargin E + 1)) (one_le_inputLen h)
  simp only [zero_add, one_mul] at this
  calc inputLen h + headroom E + (slotMargin E + 1)
      = inputLen h + (headroom E + (slotMargin E + 1)) := by ring
    _ ≤ (1 + (headroom E + (slotMargin E + 1))) * inputLen h := this
    _ = (1 + headroom E + (slotMargin E + 1)) * inputLen h := by ring

theorem stdSlots_cost_le :
    ∃ C : ℕ, ∀ (h : Fin k → ℤ) (ω : Cost.Stream),
      (sampler (stdSlots E h)).cost ω ≤ C * inputLen h := by
  obtain ⟨K, hK⟩ := sampler_cost_le (stdSlotCodes E)
  refine ⟨K * (1 + headroom E + (slotMargin E + 1)), fun h ω => ?_⟩
  rw [Nat.mul_assoc]
  have hn : 1 ≤ (1 + headroom E + (slotMargin E + 1)) * inputLen h :=
    Nat.mul_pos (by omega) (one_le_inputLen h)
  exact hK (stdSlots E h) (stdSlots_map_code E h) _ hn (stdSlots_len_le E h) ω

theorem stdSlots_space_le :
    ∃ C : ℕ, ∀ (h : Fin k → ℤ) (ω : Cost.Stream),
      spaceBudget (stdSlots E h) ω ≤ C * inputLen h := by
  obtain ⟨K, hK⟩ := spaceBudget_le (stdSlotCodes E)
  refine ⟨K * (1 + headroom E + (slotMargin E + 1)), fun h ω => ?_⟩
  rw [Nat.mul_assoc]
  have hn : 1 ≤ (1 + headroom E + (slotMargin E + 1)) * inputLen h :=
    Nat.mul_pos (by omega) (one_le_inputLen h)
  exact hK (stdSlots E h) (stdSlots_map_code E h) _ hn (stdSlots_len_le E h) ω

theorem fixedStandardExec_sample_linear :
    ∃ C : ℕ, ∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) → (fiber E h).Nonempty →
      ∫⁻ ω, (fixedStandardExec E h).sampleCost ω ∂fairBits ≤ ((C * inputLen h : ℕ) : ℝ≥0∞) := by
  obtain ⟨K_trial, hK⟩ := stdSlots_cost_le E
  refine ⟨Uniform.trialFactor E * K_trial, fun h hb hne => ?_⟩
  have hne_bs : Partition.partitionBoxes E h ≠ [] := fun h0 =>
    hne.ne_empty ((Partition.partitionBoxes_eq_nil_iff hb).2 h0)
  unfold fixedStandardExec
  rw [ite_eq_right hne_bs]
  dsimp only [Execution.ofTrial]
  have hp : ENNReal.ofReal (Uniform.minSuccProb E) ≤ (sampler (stdSlots E h)).succProb := by
    have h1 := Uniform.succProb_ge_of_sizeBound_le (stdSlots_represents E hb) hne
      (inv_pos.2 (Partition.minDensity_pos E)) (stdSlots_sizeBound E hb hne)
      (stdSlots_maxDim_le E h) (by rw [List.length_map, stdSlots_length])
      (fun ω => (sampler_spec (stdSlots E h) ω).2)
    have heq : ((2 : ℝ) ^ (Branches.kernelDim E + 1) * (Partition.maxBoxCount E : ℝ) *
        (Partition.minDensity E)⁻¹)⁻¹ = Uniform.minSuccProb E := by
      unfold Uniform.minSuccProb
      rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    rwa [heq] at h1
  have hE : ∫⁻ ω, ((sampler (stdSlots E h)).cost ω : ℝ≥0∞) ∂fairBits ≤
      ((K_trial * inputLen h : ℕ) : ℝ≥0∞) := by
    calc ∫⁻ ω, ((sampler (stdSlots E h)).cost ω : ℝ≥0∞) ∂fairBits
        ≤ ∫⁻ _ω, ((K_trial * inputLen h : ℕ) : ℝ≥0∞) ∂fairBits :=
          lintegral_mono fun ω => by exact_mod_cast hK h ω
      _ = ((K_trial * inputLen h : ℕ) : ℝ≥0∞) := by simp
  have h1 : ∫⁻ ω, (sampler (stdSlots E h)).totalCost ω ∂fairBits ≤
      ((K_trial * inputLen h : ℕ) : ℝ≥0∞) / ENNReal.ofReal (Uniform.minSuccProb E) :=
    (sampler (stdSlots E h)).lintegral_restartSum_le
      ((sampler (stdSlots E h)).determined_cost.comp _).measurable hE hp
  refine h1.trans ?_
  rw [div_eq_mul_inv, mul_comm, ← ENNReal.ofReal_inv_of_pos (Uniform.minSuccProb_pos E),
    Nat.mul_assoc, Nat.cast_mul]
  rw [Nat.cast_mul]
  gcongr
  · have hle := ENNReal.ofReal_le_ofReal (Nat.le_ceil (Uniform.minSuccProb E)⁻¹)
    simpa [Uniform.trialFactor] using hle
  · rw [Nat.cast_mul]

theorem fixedStandardExec_totalTime_linear :
    ∃ C : ℕ, ∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) →
      ∫⁻ ω, totalTime (fixedStandardExec E h) ω ∂fairBits ≤ ((C * inputLen h : ℕ) : ℝ≥0∞) := by
  obtain ⟨C_samp, hS⟩ := fixedStandardExec_sample_linear E
  refine ⟨stdConst E + C_samp, fun h hb => ?_⟩
  by_cases hne : (fiber E h).Nonempty
  · refine (lintegral_totalTime_le _ (hS h hb hne)).trans ?_
    rw [fixedStandardExec_decideCost, Nat.add_mul, Nat.cast_add]
    exact add_le_add_left (by exact_mod_cast stdTime_le_stdConst E h) _
  · have hnil : Partition.partitionBoxes E h = [] :=
      (Partition.partitionBoxes_eq_nil_iff hb).1 (Set.not_nonempty_iff_eq_empty.1 hne)
    have ht : ∀ ω, totalTime (fixedStandardExec E h) ω = (stdTime E h : ℝ≥0∞) := fun ω => by
      simp [totalTime, fixedStandardExec, hnil]
    simp_rw [ht]
    rw [lintegral_const, measure_univ, mul_one]
    exact_mod_cast (stdTime_le_stdConst E h).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

/-- **Theorem (Bounded standard form, fixed-header all-slots model).**
For a fixed integer matrix `E`, there are constants `C_prep`, `C_time`, `C_space` depending only
on `E` such that, for every right-hand side `h` with `relax E h` bounded, the single procedure
`fixedStandardExec E h`:
1. runs the fixed bit program `stdProg E` deterministically in `decideCost ≤ C_prep * inputLen h`
   steps, leaving `stdOut E h` and the emptiness register bit;
2. indexes all `Partition.maxBoxCount E` slots with the **fixed** code list `stdSlotCodes E` and
   **fixed** header length `Padding.fieldLen (Partition.maxBoxCount E)` (neither depending on `h`),
   with every slot running its fixed `slotPrep E idx` / `slotTrial E idx` directly on `stdOut E h`;
3. classifies `fiber E h` correctly, with `.empty` iff `fiber E h = ∅`;
4. if `fiber E h` is nonempty, outputs an exactly uniform point of `fiber E h` and halts almost
   surely;
5. has expected total time (preparation plus sampling, including tag selection and empty-slot
   rejection) at most `C_time * inputLen h`;
6. uses workspace at most `C_space * inputLen h`. -/
theorem bounded_fixed_standard_form :
    ∃ C_prep C_time C_space : ℕ, ∀ h : Fin k → ℤ, Bornology.IsBounded (relax E h) →
      let e := fixedStandardExec E h
      (∀ ω, Cost.Runs (stdProg E) (prepInput E h) ω
          ⟨Arithmetic.rest (stdOut E h) [], [], decide (e.decision ≠ .empty)⟩ 0 e.decideCost) ∧
        e.decideCost ≤ C_prep * inputLen h ∧
        ((stdSlots E h).map Ready.code = stdSlotCodes E ∧
          header (stdSlots E h) = Padding.fieldLen (Partition.maxBoxCount E) ∧
          ∀ r ∈ stdSlots E h, r.code.w = WW E ∧ HEq r.cs (stdOut E h)) ∧
        ClassifiesAs (fiber E h) e.decision ∧
        (e.decision = .empty ↔ fiber E h = ∅) ∧
        ((fiber E h).Nonempty →
          UniformOutput fairBits e.sample (fiber E h) ∧
            fairBits {ω | e.sample ω = none} = 0) ∧
        ∫⁻ ω, totalTime e ω ∂fairBits ≤ ((C_time * inputLen h : ℕ) : ℝ≥0∞) ∧
        (∀ ω, spaceBudget (stdSlots E h) ω ≤ C_space * inputLen h) := by
  obtain ⟨C_time, hT⟩ := fixedStandardExec_totalTime_linear E
  obtain ⟨C_space, hS⟩ := stdSlots_space_le E
  refine ⟨stdConst E, C_time, C_space, fun h hb => ?_⟩
  intro e
  refine ⟨fun ω => ?_, ?_,
    ⟨stdSlots_map_code E h, stdSlots_header E h, fun r hr => stdSlots_cs E hr⟩,
    fixedStandardExec_classify E hb, fixedStandardExec_empty_iff E hb,
    fun hne => ⟨fixedStandardExec_uniform E hb hne, fixedStandardExec_halts E hb hne⟩,
    hT h hb, hS h⟩
  · rw [fixedStandardExec_bit, fixedStandardExec_decideCost]
    exact stdProg_runs E h ω
  · rw [fixedStandardExec_decideCost]
    exact stdTime_le_stdConst E h

end Pipeline

/-- The register bit left by `stdProg E` is `true` exactly when the combined execution goes on to
sample, i.e. exactly when its decision is not `.empty`. -/
theorem standardFamily_decision_empty_iff_bit (E : Matrix (Fin k) (Fin m) ℤ) (h : Fin k → ℤ) :
    ((standardFamily E).exec h).decision = .empty ↔
      decide (Partition.partitionBoxes E h ≠ []) = false := by
  unfold PreparedFamily.exec
  rw [boundedExecution_decision_eq_empty_iff, ← (standardFamily E).boxes_eq h]
  simp

end StandardForm

/-! ## Boundary examples -/

section Examples

/-- Empty branch list `[]`: classifies `∅` deterministically as `.empty` with zero sampling
cost and zero bits read (no restarts). -/
example :
    let e := boundedExecution (m := 1) 7 []
    ClassifiesAs (∅ : Set (Fin 1 → ℕ)) e.decision ∧
      e.decision = .empty ∧
      e.decideCost = 7 ∧
      (∀ ω, e.sampleCost ω = 0) ∧
      (∀ ω, totalTime e ω = 7) := by
  intro e
  exact ⟨by simp [e, ClassifiesAs], rfl, rfl, fun _ => rfl, fun _ => by simp [e, totalTime]⟩

/-- Single-box nonempty branch `[r₁]` from `TrialCost.Examples`: represents `{![0], ![1], ![2]}`,
classifies as `.finite`, yields exact uniform output, and halts almost surely. -/
example :
    ∃ r : Ready 1,
      let S : Set (Fin 1 → ℕ) := {x | x 0 < 3}
      let e := boundedExecution 5 [r]
      ClassifiesAs S e.decision ∧
        e.decision = .finite ∧
        UniformOutput fairBits e.sample S ∧
        fairBits {ω | e.sample ω = none} = 0 := by
  obtain ⟨K, hK⟩ := hasCode TrialCost.Examples.Λ₁ TrialCost.Examples.F₁
  let r : Ready 1 :=
    Ready.ofTrial TrialCost.Examples.Λ₁ TrialCost.Examples.F₁ K hK
      TrialCost.Examples.cs₁ TrialCost.Examples.B₁
      TrialCost.Examples.enc₁ TrialCost.Examples.fits₁
  refine ⟨r, ?_⟩
  intro S e
  have hrep : Box.Represents ([r].map Ready.box) S := by
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · intro B hB
      simp only [List.map_singleton, List.mem_singleton] at hB
      subst hB
      intro y₁ _ y₂ _ heq
      funext j
      fin_cases j
      have h0 := congrFun heq 0
      simpa [Ready.box, Ready.ofTrial, r, TrialCost.Shape.box, AffineBox.toBox, AffineBox.out,
        AffineBox.numer, TrialCost.Examples.F₁, TrialCost.Examples.B₁, Matrix.mulVec,
        dotProduct] using h0
    · ext x
      simp only [S, Set.mem_ofPred_eq, List.map_singleton, Set.mem_iUnion, List.mem_singleton,
        exists_prop, exists_eq_left, Box.mem_image, Box.IsValid, Box.mem_tuples]
      constructor
      · intro hx
        refine ⟨x, ⟨fun j => by fin_cases j; exact hx, ?_⟩, ?_⟩
        · simp [Ready.ofTrial, r, TrialCost.Shape.box, AffineBox.toBox, AffineBox.test,
            AffineBox.numer, TrialCost.Examples.F₁, TrialCost.Examples.B₁, dotProduct]
        · funext i
          fin_cases i
          simp [Ready.ofTrial, r, TrialCost.Shape.box, AffineBox.toBox, AffineBox.out,
            AffineBox.numer, TrialCost.Examples.F₁, TrialCost.Examples.B₁, dotProduct]
      · rintro ⟨y, ⟨hy, _⟩, rfl⟩
        have hy0 := hy ⟨0, Nat.zero_lt_one⟩
        simpa [Ready.box, Ready.ofTrial, r, TrialCost.Shape.box, AffineBox.toBox, AffineBox.out,
          AffineBox.numer, TrialCost.Examples.F₁, TrialCost.Examples.B₁, dotProduct] using hy0
  have hret : Box.Retained ([r].map Ready.box) := by
    intro B hB
    simp only [List.map_singleton, List.mem_singleton] at hB
    subst hB
    have hmem : (fun _ : Fin r.box.dim => 0) ∈ r.box.validTuples := by
      rw [Box.mem_validTuples]
      refine ⟨(Box.mem_tuples).2 fun j => by
        dsimp only [Ready.box, Ready.ofTrial, r, TrialCost.Shape.box, AffineBox.toBox] at j ⊢
        fin_cases j; decide, ?_⟩
      simp [Ready.ofTrial, r, TrialCost.Shape.box, AffineBox.toBox, AffineBox.test,
        AffineBox.numer, TrialCost.Examples.F₁, TrialCost.Examples.B₁, dotProduct]
    exact Finset.card_pos.2 ⟨_, hmem⟩
  have hne : S.Nonempty := ⟨![0], by decide⟩
  exact ⟨boundedExecution_classify hrep hret 5, rfl,
    boundedExecution_uniform hrep hne 5,
    boundedExecution_halts hrep hne 5⟩

/-- Concrete bounded system `x₀ + x₁ = h` through the hypothesis-free `bounded_standard_form`:
every right-hand side is bounded (`Cone.isBounded_relax`); for `h = -1` the fiber is empty and the
decision is `.empty`, and for `h = 2` the output is exactly uniform on the nonempty fiber. -/
example :
    let E : Matrix (Fin 1) (Fin 2) ℤ := !![1, 1]
    ((standardFamily E).exec ![-1]).decision = .empty ∧
      UniformOutput fairBits ((standardFamily E).exec ![2]).sample (fiber E ![2]) := by
  intro E
  have hb : ∀ h, Bornology.IsBounded (relax E h) := fun _ =>
    Cone.isBounded_relax (by decide +kernel)
  obtain ⟨_, _, _, hS⟩ := bounded_standard_form E
  refine ⟨((hS _ (hb _)).2.2.2.2.1).2 ?_, ((hS _ (hb _)).2.2.2.2.2.1 ?_).1⟩
  · ext x
    simp only [Set.mem_empty_iff_false, iff_false, mem_fiber, E]
    intro hx
    have h0 := congrFun hx 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    omega
  · refine ⟨![1, 1], ?_⟩
    rw [mem_fiber]
    funext i
    fin_cases i
    simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Examples

end LinearFiber.Bounded
