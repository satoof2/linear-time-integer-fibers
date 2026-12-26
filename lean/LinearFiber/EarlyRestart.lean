module

public import LinearFiber.EarlyControl
public import LinearFiber.DecodedRestart
public import LinearFiber.LeftDecode

@[expose] public section

namespace LinearFiber.EarlyRestart

open Cost UnaryModel DecodedRestart EarlyControl FairReset FairIntegration
open Arithmetic Bounded Main Fair Fair.Tape LeftDecode MeasureTheory
open scoped ENNReal

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)

noncomputable section

def refTrial := resetT (branches A b)
def initial : Tape := ⟨Arithmetic.rest (stdOut A b) [], [], false⟩
def decode := outDecode (outW A)

theorem decode_slot {X : FairBox m} (hx : X ∈ stdFairBoxes A b)
    (cs : List (Cell X.w)) :
    decode A ⟨Arithmetic.rest cs [], [], true⟩ =
      fun i => (num (X.Λ.idx (.out i)) cs).toNat := by
  obtain ⟨idx, S, l, hl, hm, rfl⟩ := mem_stdFairBoxes A hx
  change List (Cell (WW A)) at cs
  change outDecode (outW A) ⟨Arithmetic.rest cs [], [], true⟩ =
    fun i => (num (outW A i) cs).toNat
  funext i
  simp [outDecode, leftCells_rest (Nat.pos_of_neZero (WW A))]

theorem end_spec {v : ℕ → Bool} {t : Tape}
    (h : EndState (initial A b).left (branches A b) [] v t) :
    t.right = [] ∧ (t.bit = false → t = initial A b) ∧
    (refTrial A b).result v = if t.bit then some (decode A t) else none := by
  unfold EndState at h
  unfold refTrial
  cases he : (resetT (branches A b)).result v with
  | none =>
    rw [he] at h
    change t = _ at h
    subst t
    exact ⟨rfl, fun _ => rfl, rfl⟩
  | some x =>
    rw [he] at h
    obtain ⟨p, hp, _, rfl, rfl⟩ := h
    have hx := mem_pairsOf (Xs := stdFairBoxes A b) (p := p) (List.mem_of_getElem? hp)
    exact ⟨rfl, by simp, congrArg some (decode_slot A b hx _).symm⟩

/-- The bound includes deterministic setup on each attempt, even if its cost varies by leaf. -/
def Implements (P : Prog) (extra : ℕ) : Prop :=
  ∀ v, ∃ t c, EndState (initial A b).left (branches A b) [] v t ∧
    Runs P (initial A b) v t ((refTrial A b).used v) c ∧
    c ≤ extra + ((refTrial A b).cost v + overhead (branches A b) v)

theorem specialized : Implements A b (control (branches A b)) 0 := by
  intro v
  obtain ⟨t, ht, r⟩ := std_runs [] A b v false
  exact ⟨t, _, ht, r, by simp [refTrial]⟩

structure Selector where
  select : Prog
  width : ℕ
  table : List Bool → Prog

def Selector.prog (s : Selector) := Prog.seq s.select (decodeR s.width s.table)

theorem selected (s : Selector) (tag : List Bool) (cost : ℕ) (size : tag.length = s.width)
    (place : Reach s.select (initial A b).left [] (At (initial A b).left tag) cost)
    (code : s.table tag = control (branches A b)) :
    Implements A b s.prog (cost + 3*s.width) := by
  intro v
  obtain ⟨t, ht, r⟩ :=
    selected_runs [] A b s.select s.width s.table tag cost size place code v false
  exact ⟨t, _, ht, r, by simp [refTrial, Nat.add_assoc]⟩

theorem directory {readTag : Prog} {load : ℕ → Prog} {C B : ℕ}
    (read : Reach readTag (initial A b).left []
      (At (initial A b).left (Directory.tag A b)) C)
    (marks : Directory.Places (initial A b).left (branches A b) load B) :
    Implements A b (Directory.run A readTag load) (C + 3 * Directory.width A + B) :=
  fun v => Directory.run_spec A b read marks v false

theorem bounded_implements {N : ℕ} (hn : inputLen b ≤ N) :
    Implements A b (Directory.bounded A N) (Directory.budget A b) :=
  fun v => Directory.bounded_runs A b hn v false

namespace Implements

variable {A b} {P : Prog} {extra : ℕ} (h : Implements A b P extra)

def attempt : Attempt P (initial A b) where
  final v := (h v).choose
  used := (refTrial A b).used
  time v := (h v).choose_spec.choose
  runs v := (h v).choose_spec.choose_spec.2.1
  restore v := (end_spec A b (h v).choose_spec.choose_spec.1).2.1

theorem right (v : ℕ → Bool) : (h.attempt.final v).right = [] :=
  (end_spec A b (h v).choose_spec.choose_spec.1).1

theorem decodes : Decodes h.attempt (refTrial A b) (decode A) where
  result v := (end_spec A b (h v).choose_spec.choose_spec.1).2.2
  used _ := rfl

theorem time_bound (v : ℕ → Bool) :
    h.attempt.time v ≤ 1 * (refTrial A b).cost v +
      (extra + 4 * len (rowsOf (branches A b)) + 7) := by
  have ho : overhead (branches A b) v ≤ 4 * len (rowsOf (branches A b)) + 7 := by
    unfold overhead
    rw [len_eq]
    split
    · omega
    · unfold Fair.padLen
      split <;> simp only [← Nat.add_assoc] <;> omega
  refine (h v).choose_spec.choose_spec.2.2.trans ?_
  change extra + ((refTrial A b).cost v + overhead (branches A b) v) ≤ _
  omega

include h

theorem halts (hp : (refTrial A b).succProb ≠ 0) :
    ∀ᵐ ω ∂fairBits, ∃ t n c, Runs (restartProg P) (initial A b) ω t n c ∧
      (refTrial A b).output ω = some (decode A t) ∧
      (n : ℝ≥0∞) = (refTrial A b).totalUsed ω := by
  filter_upwards [h.decodes.ae_runs rfl h.right h.time_bound hp] with ω hw
  obtain ⟨t, n, c, hr, ho, hn, _⟩ := hw
  exact ⟨t, n, c, hr, ho, hn⟩

theorem law (E : Set (Fin m → ℕ)) :
    fairBits {ω | ∃ t n c, Runs (restartProg P) (initial A b) ω t n c ∧ decode A t ∈ E} =
      fairBits {ω | ∃ x ∈ E, (refTrial A b).result ω = some x} / (refTrial A b).succProb :=
  h.decodes.fairBits_runs_decode_mem rfl h.right E

theorem all_fail (ω : ℕ → Bool) (hf : ∀ i, (refTrial A b).Fails ω i) :
    ¬ ∃ t n c, Runs (restartProg P) (initial A b) ω t n c :=
  (h.decodes.output_eq_none_iff_not_runs rfl h.right ω).mp
    ((Trial.output_eq_none_iff _ _).mpr hf)

theorem expected_time :
    ∫⁻ ω, restartTime h.attempt ω ∂fairBits ≤
      (∫⁻ ω, (refTrial A b).totalCost ω ∂fairBits) +
      (((extra + 4 * len (rowsOf (branches A b)) + 7 : ℕ) : ℝ≥0∞) + 4) *
        (refTrial A b).succProb⁻¹ + 1 := by
  rw [Trial.lintegral_totalCost]
  simpa using h.decodes.lintegral_restartTime_le h.time_bound

end Implements

open TrialCost Prepare

/-- Prepare only once, then normalize the decision bit before pushing the loop sentinel. -/
def program (P : Prog) := Prog.seq (stdProg A) (.seq (setBit false) (restartProg P))

theorem prepared {P : Prog} {v : ℕ → Bool} {t : Tape} {n c : ℕ}
    (r : Runs (restartProg P) (initial A b) v t n c) :
    Runs (program A P) (prepInput A b) v t n (stdTime A b + (3 + c)) := by
  have q := stdProg_runs A b v
  have f : Runs (setBit false)
      ⟨Arithmetic.rest (stdOut A b) [], [], decide (Partition.partitionBoxes A b ≠ [])⟩
      (shiftBits 0 v) (initial A b) 0 3 := .seq .step (.seq .step .step)
  have g := Runs.seq q (Runs.seq f (by simpa [shiftBits_zero_eq] using r :
    Runs (restartProg P) (initial A b) (shiftBits 0 (shiftBits 0 v)) t n c))
  simpa [program] using g

theorem prepared_iff {P : Prog} (v : ℕ → Bool) (t : Tape) :
    (∃ n c, Runs (program A P) (prepInput A b) v t n c) ↔
    (∃ n c, Runs (restartProg P) (initial A b) v t n c) := by
  constructor
  · rintro ⟨n, c, r⟩
    cases r with
    | seq prep more =>
      obtain ⟨rfl, rfl, rfl⟩ := (stdProg_runs A b v).unique prep
      cases more with
      | seq clear loop =>
        have f : Runs (setBit false)
            ⟨Arithmetic.rest (stdOut A b) [], [], decide (Partition.partitionBoxes A b ≠ [])⟩
            (shiftBits 0 v) (initial A b) 0 3 := .seq .step (.seq .step .step)
        obtain ⟨rfl, rfl, rfl⟩ := f.unique clear
        rw [shiftBits_zero_eq, shiftBits_zero_eq] at loop
        exact ⟨_, _, loop⟩
  · rintro ⟨n, c, r⟩
    exact ⟨_, _, prepared A b r⟩

theorem finite_trivial (hf : (fiber A b).Finite) (hn : (fiber A b).Nonempty) :
    Cone.fiberTrivial A = true := by
  cases h : Cone.fiberTrivial A
  · exact absurd hf ((Cone.fiber_infinite_iff hn).2 h)
  · rfl

theorem reference (hf : (fiber A b).Finite) (hn : (fiber A b).Nonempty) :
    (resetMainExec A b).sample = (refTrial A b).output ∧
    (resetMainExec A b).bitsRead = (refTrial A b).totalUsed ∧
    (resetMainExec A b).sampleCost = (refTrial A b).totalCost := by
  have hc := finite_trivial A b hf hn
  have rep : Box.Represents (((stdFairBoxes A b).map FairBox.affine).map AffineBox.toBox)
      (fiber A b) := by
    rw [stdFairBoxes_map_toBox]
    exact Partition.partitionBoxes_represents (Cone.isBounded_relax hc)
  rw [resetMainExec_of_trivial hc, resetMergedExec_false_of_ne_nil _ _ _
    (ne_nil_of_represents_fair rep hn)]
  simp only [Execution.ofTrial, Signed.mapTrial_totalUsed, Signed.mapTrial_totalCost,
    refTrial, branches, and_true]
  funext v
  simp [Signed.mapTrial_output]

theorem bit_bound :
    ∃ C : ℝ, ∀ b, (fiber A b).Finite → (fiber A b).Nonempty →
      ∀ {P extra} (h : Implements A b P extra),
      ∫⁻ ω, h.attempt.trial.totalUsed ω ∂fairBits ≤
        ENNReal.ofReal (Real.logb 2 (fiber A b).ncard + C) := by
  obtain ⟨C, hc⟩ := (resetMain_spec (A := A)).2
  refine ⟨C, fun b hf hn P extra h => ?_⟩
  have g := hc b hf hn
  rw [(reference A b hf hn).2.1] at g
  simpa only [h.decodes.totalUsed_eq] using g

/-- The same normalization rate as in resetT_refinement, uniform over right-hand sides. -/
theorem rate :
    ∃ c : ℕ, ∀ b, (fiber A b).Finite → (fiber A b).Nonempty →
      (2⁻¹ : ℝ≥0∞)^c ≤ (refTrial A b).succProb := by
  let d := Branches.kernelDim A
  let s := Partition.maxBoxCount A
  let K := Partition.uniformDen A ^ d
  let C := (Partition.minDensity A)⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (Partition.minDensity_pos A).le
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt ((2 : ℝ)^(d+1) * (s*K : ℕ) * C)
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨c, ?_⟩
  intro b hf hn
  let xs := stdFairBoxes A b
  let ps := xs.map FairBox.affine
  have hb := Cone.isBounded_relax (b := b) (finite_trivial A b hf hn)
  have rep : Box.Represents (ps.map AffineBox.toBox) (fiber A b) := by
    unfold ps xs
    rw [stdFairBoxes_map_toBox]
    exact Partition.partitionBoxes_represents hb
  have size : Box.SizeBound (ps.map AffineBox.toBox) C (fiber A b) := by
    unfold ps xs
    rw [stdFairBoxes_map_toBox]
    exact Partition.partitionBoxes_sizeBound hb
  have dim : Box.maxDim (Normalize.boxes ps) ≤ d :=
    Normalize.dimension.trans (Fair.maxDim_le fun B hB => by
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hB
      obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hP
      exact stdFairBoxes_dim_le A hX)
  have count : (Normalize.boxes ps).length ≤ s*K :=
    (Normalize.count fun P hP => by
      obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hP
      exact stdFairBoxes_den_le A hX).trans
        (Nat.mul_le_mul_right _ (by simpa [ps, xs] using stdFairBoxes_length_le A b))
  have e : (2 : ℝ)^(Box.maxDim (Normalize.boxes ps)+1) *
      (Normalize.boxes ps).length * C ≤ 2^c := by
    refine le_trans ?_ hc.le
    gcongr
    norm_num
  have pr := (Normalize.rate rep hn size e).2
  have r : Box.Represents ((rowsOf (branches A b)).map RowBox.box) (fiber A b) := by
    rw [branches, rowsOf_pairsOf, map_box_normCode]
    exact Normalize.represents rep
  rw [refTrial, succProb_eq_of_mach _ (fun ω => (resetT_spec _ ω).2),
    fairTrial_succProb _ r, Boundary.natCast_mul_two_inv_pow, branches, rowsOf_pairsOf,
    len_normCode, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal pr

theorem length_bound :
    ∃ L : ℕ, ∀ b, len (rowsOf (branches A b)) ≤ L * inputLen b := by
  refine ⟨Partition.maxBoxCount A * Partition.uniformDen A ^ Branches.kernelDim A +
    Branches.kernelDim A * stdTapeConst A, ?_⟩
  intro b
  have g := len_rowsOf_pairsOf_le (stdFairBoxes A b) (stdFairBoxes_length_le A b)
    (fun _ hx => stdFairBoxes_den_le A hx) (fun _ hx => stdFairBoxes_dim_le A hx)
    (fun _ hx => stdFairBoxes_cs_length_le A b hx)
  refine g.trans ?_
  rw [Nat.add_mul, Nat.mul_assoc (Branches.kernelDim A)]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (one_le_inputLen b)) _

/-- Expected steps including the single preparation and the three-step bit reset. -/
theorem linear (K : ℕ) :
    ∃ C : ℕ, ∀ b, (fiber A b).Finite → (fiber A b).Nonempty →
      ∀ {P extra} (h : Implements A b P extra), extra ≤ K * inputLen b →
      ((stdTime A b + 3 : ℕ) : ℝ≥0∞) + (∫⁻ ω, restartTime h.attempt ω ∂fairBits) ≤
        ((C * inputLen b : ℕ) : ℝ≥0∞) := by
  obtain ⟨c, hc⟩ := rate A
  obtain ⟨L, hl⟩ := length_bound A
  obtain ⟨M, hm⟩ := (resetMain_spec (A := A)).1.sample_linear
  refine ⟨stdConst A + 3 + M + (K + 4*L + 11)*2^c + 1, ?_⟩
  intro b hf hn P extra h he
  have inv : (refTrial A b).succProb⁻¹ ≤ ((2^c : ℕ) : ℝ≥0∞) := by
    simpa [ENNReal.inv_pow] using (ENNReal.inv_le_inv.mpr (hc b hf hn))
  have cost := hm b hf hn
  rw [(reference A b hf hn).2.2] at cost
  refine (add_le_add le_rfl h.expected_time).trans ?_
  refine (add_le_add le_rfl (add_le_add (add_le_add cost (mul_le_mul_of_nonneg_left inv bot_le))
    le_rfl)).trans ?_
  have pos := one_le_inputLen b
  have bound : extra + 4 * len (rowsOf (branches A b)) + 7 + 4 ≤
      (K + 4*L + 11) * inputLen b := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 4]
    have := hl b
    omega
  have g := Nat.mul_le_mul_right (2^c) bound
  have prep := stdTime_le_stdConst A b
  norm_cast
  conv_rhs => rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
                   Nat.mul_right_comm (K + 4*L + 11) (2^c)]
  omega

namespace Implements

variable {A b} {P : Prog} {extra : ℕ} (h : Implements A b P extra)
include h

theorem prepared_halts (hf : (fiber A b).Finite) (hn : (fiber A b).Nonempty) :
    ∀ᵐ ω ∂fairBits, ∃ t n c, Runs (program A P) (prepInput A b) ω t n c ∧
      (refTrial A b).output ω = some (decode A t) ∧
      (n : ℝ≥0∞) = (refTrial A b).totalUsed ω ∧
      (c : ℝ≥0∞) = ((stdTime A b + 3 : ℕ) : ℝ≥0∞) + restartTime h.attempt ω := by
  obtain ⟨d, hd⟩ := rate A
  have hp : (refTrial A b).succProb ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (pos_iff_ne_zero.mpr (pow_ne_zero d (by norm_num)) : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞)^d)
    (hd b hf hn))
  filter_upwards [h.halts hp] with ω hw
  obtain ⟨t, n, c, r, ho, hu⟩ := hw
  refine ⟨_, _, _, prepared A b r, ho, hu, ?_⟩
  rw [(h.decodes.of_runs rfl h.right r).2.2, ← Nat.add_assoc (stdTime A b) 3 c,
    Nat.cast_add]

open Classical in
theorem uniform (hf : (fiber A b).Finite) (hn : (fiber A b).Nonempty) (x : Fin m → ℕ) :
    fairBits {ω | ∃ t n c, Runs (restartProg P) (initial A b) ω t n c ∧ decode A t = x} =
      if x ∈ fiber A b then ((fiber A b).ncard : ℝ≥0∞)⁻¹ else 0 := by
  have g := (resetMain_spec (A := A)).1.uniform b hf hn
  rw [(reference A b hf hn).1] at g
  have e := h.decodes.runs_decode_mem_eq rfl h.right {x}
  simpa [Set.preimage] using (congrArg fairBits e).trans (by simpa [Set.preimage] using g x :
    fairBits {ω | ∃ y ∈ ({x} : Set (Fin m → ℕ)), (refTrial A b).output ω = some y} = _)

open Classical in
theorem program_uniform (hf : (fiber A b).Finite) (hn : (fiber A b).Nonempty)
    (x : Fin m → ℕ) :
    fairBits {ω | ∃ t n c, Runs (program A P) (prepInput A b) ω t n c ∧ decode A t = x} =
      if x ∈ fiber A b then ((fiber A b).ncard : ℝ≥0∞)⁻¹ else 0 := by
  rw [← h.uniform hf hn x]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, exists_and_right, prepared_iff]

theorem head_one {v : ℕ → Bool} {p : Pair m}
    (hp : (branches A b)[hdr (rowsOf (branches A b)) v]? = some p)
    (hd : 0 < Fair.padLen (rowsOf (branches A b)) p.row)
    (hv : v (hdrLen (rowsOf (branches A b))) = true) :
    h.attempt.final v = initial A b ∧
      h.attempt.used v = hdrLen (rowsOf (branches A b)) + 1 := by
  have ht := (padOne_eq_some (rowsOf (branches A b)) (R := p.row) (ω := v) (t := 0)).mpr
    ⟨hv, hd, by simp⟩
  obtain ⟨hr, hu, _⟩ := resetT_padding_reject _ hp ht
  refine ⟨h.attempt.restore v ?_, hu⟩
  have g := h.decodes.result v
  rw [refTrial, hr] at g
  split at g <;> simp_all

/-- Two branch rejections restore the same state even when the selected pairs differ. -/
theorem two_rejects (ω : ℕ → Bool) (p : Fin 2 → Pair m)
    (hp : ∀ i : Fin 2,
      let v := (refTrial A b).attempt ω i
      (branches A b)[hdr (rowsOf (branches A b)) v]? = some (p i) ∧
      padOne (rowsOf (branches A b)) (p i).row v = none ∧
      ((p i).1.prog (p i).2).bit (p i).1.cs (bstream (branches A b) (p i) v) = false)
    (hs : ¬ (refTrial A b).Fails ω 2) :
    (∀ i : Fin 2, h.attempt.final ((refTrial A b).attempt ω i) = initial A b) ∧
      (refTrial A b).output ω = some (decode A (h.attempt.final ((refTrial A b).attempt ω 2))) ∧
      ∃ t n c, Runs (restartProg P) (initial A b) ω t n c ∧
        (n : ℝ≥0∞) = (refTrial A b).totalUsed ω := by
  have fail : ∀ i < 2, (refTrial A b).Fails ω i := by
    intro i hi
    obtain ⟨e, z, g⟩ := hp ⟨i, hi⟩
    change (resetT (branches A b)).result ((refTrial A b).attempt ω i) = none
    simp only [resetT, e, z, FairBox.rewind_bit, g, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨t, n, c, r, _, u, _⟩ := h.decodes.runs_of_success rfl h.right ω ⟨2, hs⟩
  refine ⟨?_, ?_, t, n, c, r, u⟩
  · intro i
    apply h.attempt.restore
    rw [h.decodes.attempt_eq]
    exact h.decodes.bit_fail fail i i.isLt
  · rw [h.decodes.attempt_eq]
    exact h.decodes.output_eq fail hs

end Implements

/-- This coefficient depends on A only. The reader stops at the mark, not at depth N. -/
theorem budget_linear :
    ∃ K : ℕ, ∀ b, Directory.budget A b ≤ K * inputLen b := by
  obtain ⟨L, hl⟩ := length_bound A
  refine ⟨12 * (WW A * stdTapeConst A) + 4 * Directory.width A + L, ?_⟩
  intro b
  have pos := one_le_inputLen b
  have cells : (stdOut A b).length ≤ stdTapeConst A * inputLen b := by
    rw [length_stdOut]
    unfold stdTapeConst
    nlinarith
  have bits : (Directory.left A b).length ≤ WW A * stdTapeConst A * inputLen b := by
    rw [Directory.left, length_rest, List.length_nil, Nat.add_zero, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ cells
  unfold Directory.budget
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 12]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ bits)
    (Nat.le_mul_of_pos_right _ pos)) (hl b)

def boundedProgram (N : ℕ) := program A (Directory.bounded A N)

def fullTime {N : ℕ} (hn : inputLen b ≤ N) (v : ℕ → Bool) : ℝ≥0∞ :=
  ((stdTime A b + 3 : ℕ) : ℝ≥0∞) + restartTime (bounded_implements A b hn).attempt v

open Classical in
/-- Decoded runs, output law, expected bits and total expected steps from the raw input. -/
def Guarantees (P : Prog) (K : ℕ) (D : ℝ) : Prop :=
  ∃ time : (ℕ → Bool) → ℝ≥0∞,
    (∀ᵐ v ∂fairBits, ∃ t n c,
      Runs P (prepInput A b) v t n c ∧
      (refTrial A b).output v = some (decode A t) ∧
      (n : ℝ≥0∞) = (refTrial A b).totalUsed v ∧ (c : ℝ≥0∞) = time v) ∧
    (∀ x, fairBits {v | ∃ t n c,
      Runs P (prepInput A b) v t n c ∧ decode A t = x} =
        if x ∈ fiber A b then ((fiber A b).ncard : ℝ≥0∞)⁻¹ else 0) ∧
    (∫⁻ v, (refTrial A b).totalUsed v ∂fairBits ≤
      ENNReal.ofReal (Real.logb 2 (fiber A b).ncard + D)) ∧
    (∫⁻ v, time v ∂fairBits ≤ ((K * inputLen b : ℕ) : ℝ≥0∞))

/-- The constants are uniform even when the attempt program varies across a family. -/
theorem guarantees (M : ℕ) :
    ∃ (K : ℕ) (D : ℝ), ∀ b, (fiber A b).Finite → (fiber A b).Nonempty →
      ∀ {P extra}, Implements A b P extra → extra ≤ M * inputLen b →
        Guarantees A b (program A P) K D := by
  obtain ⟨K, hk⟩ := linear A M
  obtain ⟨D, hd⟩ := bit_bound A
  refine ⟨K, D, ?_⟩
  intro b hf he P extra h hb
  refine ⟨fun v => ((stdTime A b + 3 : ℕ) : ℝ≥0∞) + restartTime h.attempt v,
    h.prepared_halts hf he, h.program_uniform hf he, ?_, ?_⟩
  · simp_rw [h.decodes.totalUsed_eq]
    exact hd b hf he h
  · rw [lintegral_add_left measurable_const, lintegral_const]
    simpa using hk b hf he h hb

/-- For each cap, one program covers every smaller input. Both constants are independent
of the cap. No tag, mark generator, branch table or per-attempt cost bound is assumed. -/
theorem bounded_spec :
    ∃ (K : ℕ) (D : ℝ), ∀ N b, inputLen b ≤ N →
      (fiber A b).Finite → (fiber A b).Nonempty →
      Guarantees A b (boundedProgram A N) K D := by
  obtain ⟨M, hm⟩ := budget_linear A
  obtain ⟨K, D, g⟩ := guarantees A M
  exact ⟨K, D, fun N b hn hf he => g b hf he (bounded_implements A b hn) (hm b)⟩

/-- The fixed selector works on every input. Only the padding provider is a parameter. -/
theorem of_places (load : ℕ → Prog) (B : ℕ) :
    ∃ (K : ℕ) (D : ℝ), ∀ b, (fiber A b).Finite → (fiber A b).Nonempty →
      Directory.Places (Directory.left A b) (branches A b) load (B * inputLen b) →
      Guarantees A b (program A (Directory.run A (Directory.select A) load)) K D := by
  obtain ⟨M, hm⟩ := Directory.fixed_linear A
  obtain ⟨K, D, g⟩ := guarantees A (M + B)
  refine ⟨K, D, ?_⟩
  intro b hf he place
  apply g b hf he (directory A b (Directory.select_reach A b) place)
  rw [Nat.add_mul]
  exact Nat.add_le_add ((Nat.le_add_right _ (Directory.loadBudget A b)).trans (hm b)) le_rfl

section
variable [Directory.Headroom A]

def fixedProgram := program A (Directory.fixed A)

theorem fixed_implements_spread (h : Directory.Spread A b) :
    Implements A b (Directory.fixed A) (Directory.fixedBudget A b) :=
  fun v => Directory.fixed_runs_spread A b h v false

/-- The same program and decoder work for arbitrary input lengths with bounded spread. -/
theorem fixed_spec_spread :
    ∃ (K : ℕ) (D : ℝ), ∀ b, Directory.Spread A b →
      (fiber A b).Finite → (fiber A b).Nonempty → Guarantees A b (fixedProgram A) K D := by
  obtain ⟨M, hm⟩ := Directory.fixed_linear A
  obtain ⟨K, D, g⟩ := guarantees A M
  exact ⟨K, D, fun b h hf he => g b hf he (fixed_implements_spread A b h) (hm b)⟩

theorem fixed_implements (h : Directory.Common A b) :
    Implements A b (Directory.fixed A) (Directory.fixedBudget A b) :=
  fun v => Directory.fixed_runs A b h v false

/-- The same program and decoder work for arbitrary input lengths under the baseline condition. -/
theorem fixed_spec :
    ∃ (K : ℕ) (D : ℝ), ∀ b, Directory.Common A b →
      (fiber A b).Finite → (fiber A b).Nonempty → Guarantees A b (fixedProgram A) K D := by
  obtain ⟨M, hm⟩ := Directory.fixed_linear A
  obtain ⟨K, D, g⟩ := guarantees A M
  exact ⟨K, D, fun b h hf he => g b hf he (fixed_implements A b h) (hm b)⟩

/-- For kernel dimension at most one, no condition on the prepared boxes remains. -/
theorem fixed_spec_of_dim_le_one (hd : Branches.kernelDim A ≤ 1) :
    ∃ (K : ℕ) (D : ℝ), ∀ b, (fiber A b).Finite → (fiber A b).Nonempty →
      Guarantees A b (fixedProgram A) K D := by
  obtain ⟨K, D, g⟩ := fixed_spec A
  exact ⟨K, D, fun b => g b (Directory.common_of_dim A b hd)⟩

end

/-- Compile once for a given padding bound, independently of input length. -/
def forPadding (B : ℕ) : Prog :=
  let _ : Directory.Headroom A := ⟨B⟩
  fixedProgram A

theorem forPadding_spec (B : ℕ) :
    ∃ (K : ℕ) (D : ℝ), ∀ b, Directory.Fits A b B →
      (fiber A b).Finite → (fiber A b).Nonempty → Guarantees A b (forPadding A B) K D := by
  let localCfg : Directory.Headroom A := ⟨B⟩
  obtain ⟨K, D, h⟩ := fixed_spec_spread A
  exact ⟨K, D, fun b hb => h b (Directory.spread_of_fits A b hb)⟩

theorem volume_spec (C : ℕ) :
    ∃ (K : ℕ) (D : ℝ), ∀ b, Directory.VolumeRatio A b C →
      (fiber A b).Finite → (fiber A b).Nonempty →
      Guarantees A b (forPadding A (Padding.fieldLen C)) K D := by
  let localCfg : Directory.Headroom A := ⟨Padding.fieldLen C⟩
  obtain ⟨K, D, h⟩ := fixed_spec_spread A
  exact ⟨K, D, fun b hb => h b (Directory.spread_of_volume A b hb (Nat.le_add_left _ _))⟩

/-- One program for all finite nonempty fibers if normalized volumes are uniformly comparable. -/
theorem uniform_volume_spec
    (h : ∃ C, ∀ b, (fiber A b).Finite → (fiber A b).Nonempty → Directory.VolumeRatio A b C) :
    ∃ (P : Prog) (K : ℕ) (D : ℝ), ∀ b, (fiber A b).Finite → (fiber A b).Nonempty →
      Guarantees A b P K D := by
  obtain ⟨C, hc⟩ := h
  obtain ⟨K, D, g⟩ := volume_spec A C
  exact ⟨_, K, D, fun b hf he => g b (hc b hf he) hf he⟩

end
end LinearFiber.EarlyRestart
