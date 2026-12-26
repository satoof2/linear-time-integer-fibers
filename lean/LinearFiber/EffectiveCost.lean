module

public import LinearFiber.EffectiveTables

/-!
# Expected cost of the generated sampler

Step 1: a box-free bound on `E[totalCost + (B + 4) · trials + 1]`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace LinearFiber.EffectiveCost

theorem measurable_totalCost {α : Type*} (T : Trial α) : Measurable T.totalCost := by
  rw [Trial.totalCost_eq]
  exact T.measurable_restartSum (T.determined_cost.comp _).measurable

theorem measurable_trials {α : Type*} (T : Trial α) :
    Measurable fun ω => (T.trials ω : ℝ≥0∞) := by
  simp_rw [Trial.trials_eq_restartSum]
  exact T.measurable_restartSum measurable_one

/-- **Step 1.** Box-free: with `1 ≤ L`, `B ≤ a L`, `E totalCost ≤ c L` and `p⁻¹ ≤ r`,
`E[totalCost + (B + 4) · trials + 1] ≤ (c + (a + 4) r + 1) L`. No independence is used. -/
theorem lintegral_cost_le {α : Type*} (T : Trial α) {L B a c r : ℝ≥0∞} (hL : 1 ≤ L)
    (hB : B ≤ a * L) (hc : ∫⁻ ω, T.totalCost ω ∂fairBits ≤ c * L) (hr : T.succProb⁻¹ ≤ r) :
    ∫⁻ ω, T.totalCost ω + (B + 4) * (T.trials ω : ℝ≥0∞) + 1 ∂fairBits ≤
      (c + (a + 4) * r + 1) * L := by
  rw [lintegral_add_right _ measurable_const,
    lintegral_add_left (measurable_totalCost T),
    lintegral_const_mul _ (measurable_trials T), Trial.lintegral_trials, lintegral_const,
    measure_univ, mul_one]
  have h4 : B + 4 ≤ (a + 4) * L := by
    rw [add_mul]
    exact add_le_add hB ((by calc (4 : ℝ≥0∞) = 4 * 1 := (mul_one _).symm
      _ ≤ 4 * L := by gcongr))
  calc ∫⁻ ω, T.totalCost ω ∂fairBits + (B + 4) * T.succProb⁻¹ + 1
      ≤ c * L + (a + 4) * L * r + L := add_le_add (add_le_add hc (mul_le_mul' h4 hr)) hL
    _ = (c + (a + 4) * r + 1) * L := by ring


end LinearFiber.EffectiveCost

/-! ## Step 2: the sampler on the generated boxes, keeping the box data -/

namespace LinearFiber.EffectiveCost
open LinearFiber.EffectiveTables LinearFiber.EffectiveTables.Execution
open Arithmetic Arithmetic.Transducer Cost TrialCost Fair Fair.Tape FairIntegration FairReset
open EarlyControl EarlyControl.Directory Selection Packing LeftDecode Prepare Padding
open UnaryModel DecodedRestart
variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)

/-- `Execution.attempt_runs`, keeping the prepared tape and the identification with the
generated boxes. -/
theorem attempt_runs' (hb : Bornology.IsBounded (relax G b)) :
    ∃ (Xs : List (FairBox m)) (ps : List (Pair m)),
      PreparedTape G (Generation.output G b) Xs ∧ Xs.map FairBox.affine = Generation.boxes G b ∧
      Box.Represents ((Xs.map FairBox.affine).map AffineBox.toBox) (fiber G b) ∧
      ps.Perm (pairsOf Xs) ∧
      (∀ ω, Generation.time G b + (3 * (Generation.passes G).length + overhead ps ω) ≤
        (Generation.linearFactor G + fixedCost G) * inputLen b) ∧
      ∀ ω bit, ∃ u : Tape, u.right = [] ∧ (u.bit = false → u = ⟨Execution.left G b, [], false⟩) ∧
        (resetT ps).result ω = (if u.bit then some (result G u) else none) ∧
        Runs (attempt G) ⟨Execution.left G b, [], bit⟩ ω u ((resetT ps).used ω)
          (Generation.time G b + (3 * (Generation.passes G).length +
            ((resetT ps).cost ω + overhead ps ω))) := by
  have place := Generation.program_reach G b []
  obtain ⟨_, Xs, ht, hx, hr, hn, hp⟩ := Generation.output_spec G b hb
  rw [← Generation.decode_eq] at hp
  obtain ⟨ps, perm, eq⟩ := reorder hp
  have ok (p : Pair m) (hp : p ∈ ps) := ready G b ht (mem_pairsOf (perm.mem_iff.mp hp))
  refine ⟨Xs, ps, ht, hx, hr, perm, ?_, ?_⟩
  · intro ω
    have len := hp.length_eq
    rw [Generation.decode_eq, List.length_map] at len
    rw [Nat.add_mul]
    exact Nat.add_le_add (Generation.time_le G b)
      ((overhead_le G b hb hx perm len ω).trans (Nat.le_mul_of_pos_right _ (by
        unfold inputLen; omega)))
  intro ω bit
  have r : RReach (table G (Generation.message G b)) (Execution.left G b) [] ω
      (EndState (Execution.left G b) ps [] ω) ((resetT ps).used ω)
      ((resetT ps).cost ω + overhead ps ω) := by
    rw [table, eq]
    exact control_runs _ ps [] (fun p h => ⟨(ok p h).1, (ok p h).2.1 []⟩) ω
  have a := rreach_decodeR (f := table G) (Generation.message G b) r
  rw [List.append_nil] at a
  obtain ⟨⟨l, r', z⟩, ⟨el, er⟩, h⟩ := place bit ω
  dsimp only at el er
  subst l r'
  obtain ⟨u, hu, g⟩ := a z
  have done : u.right = [] ∧ (u.bit = false → u = ⟨Execution.left G b, [], false⟩) ∧
      (resetT ps).result ω = (if u.bit then some (result G u) else none) := by
    unfold EndState at hu
    cases he : (resetT ps).result ω <;> rw [he] at hu
    · change u = _ at hu
      subst u
      exact ⟨rfl, fun _ => rfl, rfl⟩
    · obtain ⟨p, hp, _, rfl, rfl⟩ := hu
      exact ⟨rfl, by simp, congrArg some ((ok p (List.mem_of_getElem? hp)).2.2 _).symm⟩
  refine ⟨u, done.1, done.2.1, done.2.2, ?_⟩
  rw [attempt, (Generation.reads_all G b).length_eq]
  simpa [Execution.left] using Runs.seq h (by rw [shiftBits_zero_eq]; exact g :
    Runs (decodeR (Generation.message G b).length (table G)) _ (shiftBits 0 ω) u
      ((resetT ps).used ω)
      (3 * (Generation.message G b).length + ((resetT ps).cost ω + overhead ps ω)))

open MeasureTheory
open scoped ENNReal

/-- The time half of `Execution.sampler_spec`, keeping the box data of the same witnesses. -/
theorem sampler_ae (hf : (fiber G b).Finite) (hn : (fiber G b).Nonempty) :
    ∃ (Xs : List (FairBox m)) (ps : List (Pair m)),
      PreparedTape G (Generation.output G b) Xs ∧ Xs.map FairBox.affine = Generation.boxes G b ∧
      Box.Represents ((Xs.map FairBox.affine).map AffineBox.toBox) (fiber G b) ∧
      ps.Perm (pairsOf Xs) ∧
      ∀ᵐ ω ∂fairBits, ∃ t n c, Runs (sampler G) (initial G b) ω t n c ∧
        (resetT ps).output ω = some (result G t) ∧ (n : ℝ≥0∞) = (resetT ps).totalUsed ω ∧
        (c : ℝ≥0∞) ≤ (resetT ps).totalCost ω +
          ((Execution.budget G b : ℝ≥0∞) + 4) * ((resetT ps).trials ω : ℝ≥0∞) + 1 := by
  have hc : Cone.fiberTrivial G = true := by
    cases h : Cone.fiberTrivial G
    · exact absurd hf ((Cone.fiber_infinite_iff hn).2 h)
    · rfl
  obtain ⟨Xs, ps, ht, hx, hr, hp, bound, run⟩ := attempt_runs' G b (Cone.isBounded_relax hc)
  choose final prop using fun v => run v false
  let a : Attempt (attempt G) (initial G b) := {
    final := final
    used := (resetT ps).used
    time := fun v => Generation.time G b + (3 * (Generation.passes G).length +
      ((resetT ps).cost v + overhead ps v))
    runs := fun v => (prop v).2.2.2
    restore := fun v => (prop v).2.1 }
  have rep := Execution.represents G b hr hp
  have dec : Decodes a (resetT ps) (result G) := ⟨fun v => (prop v).2.2.1, fun _ => rfl⟩
  have right : ∀ v, (a.final v).right = [] := fun v => (prop v).1
  have cost : ∀ v, a.time v ≤ 1 * (resetT ps).cost v + Execution.budget G b := by
    intro v
    dsimp only [a, Execution.budget]
    have := bound v
    omega
  have hr' := fun v => (resetT_spec ps v).2
  have pos := (Trial.fairBits_output_none_iff _).1 (halts_of_mach (rowsOf ps) hr' rep hn)
  refine ⟨Xs, ps, ht, hx, hr, hp, ?_⟩
  simpa only [Nat.cast_one, one_mul, sampler] using dec.ae_runs rfl right cost pos

end LinearFiber.EffectiveCost

/-! ## Step 3a: the valid fraction of the generated boxes

`Generation.leaf_spec` keeps only the positivity of the valid count; the density part of
`Density.relax_fraction` is recovered here from the same hypotheses. -/

namespace LinearFiber.EffectiveCost
open LinearFiber.EffectiveTables
open Branches Vertices _root_.LinearFiber.Order Density Selection Packing Matrix Residue
variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)

/-- The density constant of the generated boxes; it depends on `G` only. -/
noncomputable def eta : ℝ :=
  (Inner.delta m ((bound G : ℚ) : ℝ) / (2 * (commonDen G : ℝ))) ^ m

theorem eta_base_nonneg : 0 ≤ Inner.delta m ((bound G : ℚ) : ℝ) / (2 * (commonDen G : ℝ)) := by
  have h1 : (1 : ℝ) ≤ ((bound G : ℚ) : ℝ) := by exact_mod_cast (le_max_left _ _ : (1 : ℚ) ≤ bound G)
  have := Inner.delta_nonneg (m := m) (by linarith : (0 : ℝ) ≤ ((bound G : ℚ) : ℝ))
  positivity

theorem eta_base_le_one : Inner.delta m ((bound G : ℚ) : ℝ) / (2 * (commonDen G : ℝ)) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ ((bound G : ℚ) : ℝ) := by exact_mod_cast (le_max_left _ _ : (1 : ℚ) ≤ bound G)
  have hd1 : (1 : ℝ) ≤ (commonDen G : ℝ) := by exact_mod_cast commonDen_pos G
  have hδ : Inner.delta m ((bound G : ℚ) : ℝ) ≤ 1 := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp [Inner.delta]
    · unfold Inner.delta
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
  rw [div_le_one (by positivity)]
  linarith

theorem eta_pos : 0 < eta G := by
  unfold eta
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  · have h1 : (0 : ℝ) < ((bound G : ℚ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_left _ _ : (1 : ℚ) ≤ bound G)
    have := Inner.delta_pos hm h1
    have hd : (0 : ℝ) < (commonDen G : ℝ) := by exact_mod_cast commonDen_pos G
    positivity

theorem leaf_density (hb : Bornology.IsBounded (relax G b)) {n : Node m}
    (hn : n ∈ Generation.leaves G b) (hk : Generation.hasKey G b n = true) :
    eta G * ((affine G (Generation.leaf G b n)).toBox.size : ℝ) ≤
      (affine G (Generation.leaf G b n)).toBox.validCount := by
  rw [Generation.leaves_eq] at hn
  have hb_root : Bornology.IsBounded ((Node.root m).relax G b) := by rwa [relax_root]
  have hbn : Bornology.IsBounded (n.relax G b) := leaf_relax_isBounded hb_root hn
  have hne : (n.relax G b).Nonempty := leaf_relax_nonempty (Node.root m) n hn
  let M := maxCoord ℚ (n.mat G) (n.rhs b)
  let l := order M
  have hl := mem_order M
  have hp := perm_order M
  have hM : ∀ t, (threshold G : ℚ) ≤ M ((select (cmat ℚ (n.mat G)) l).get t) :=
    fun t => leaf_maxCoord_ge (Node.root m) n hn _ (List.get_mem _ _)
  have hlen : (select (cmat ℚ (n.mat G)) l).length ≤ m := by
    rw [length_select hl]
    exact (Submodule.finrank_le _).trans (by simp)
  simp only [Generation.hasKey, decide_eq_true_eq, Generation.leaf_eq] at hk ⊢
  suffices ∀ (J : List (Fin m)), J = select (cmat ℚ (n.mat G)) l →
      ∀ P : Recovery (cmat ℚ (n.mat G)) J.get,
      (∀ i, ∑ t, |P.coef i t| ≤ bound G) → P.den ≤ commonDen G →
      (recResidues P (n.rhs b)).Nonempty →
      eta G * ((outerAffineBox P (n.rhs b)).toBox.size : ℝ) ≤
        (outerAffineBox P (n.rhs b)).toBox.validCount by
    exact this _ (coordinates_eq (n.mat G) l) (explicitRecovery (n.mat G) hl)
      (row_le G n.fixed hp hl) (Nat.le_of_dvd (commonDen_pos G) (shape_dvd G n.fixed hp hl)) hk
  rintro J rfl P hc hd hr
  have r := relax_fraction hbn hne hl (pairwise_order_le M) P
    (show 1 ≤ bound G from le_max_left _ _) hc hd (threshold_spec G).2 hM
  refine le_trans ?_ (r.2.2.2 hr).2
  gcongr
  exact pow_le_pow_of_le_one (eta_base_nonneg G) (eta_base_le_one G) hlen

theorem density (hb : Bornology.IsBounded (relax G b)) :
    Box.DensityBound ((Generation.boxes G b).map AffineBox.toBox) (eta G) := by
  intro B hB
  simp only [Generation.boxes, Generation.inputs, Generation.retained, List.map_map,
    List.mem_map, List.mem_filter, Function.comp] at hB
  obtain ⟨n, ⟨hn, hk⟩, rfl⟩ := hB
  exact leaf_density G b hb hn hk

theorem sizeBound (hb : Bornology.IsBounded (relax G b)) :
    Box.SizeBound ((Generation.boxes G b).map AffineBox.toBox) (eta G)⁻¹ (fiber G b) :=
  (density G b hb).sizeBound (eta_pos G) (Generation.represents G b hb)

end LinearFiber.EffectiveCost

/-! ## Step 3b: constants of the fixed templates

Each box of a prepared tape is read through one of the finitely many templates of
`Selection.slots G`; every per-box constant is bounded by its sum over this fixed list. -/

namespace LinearFiber.EffectiveCost
open LinearFiber.EffectiveTables Selection Arithmetic Fair Fair.Tape FairIntegration FairReset Padding
open Boundary
variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)

theorem forall₂_mem {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {y : β} (hy : y ∈ l₂) : ∃ x ∈ l₁, R x y := by
  induction h with
  | nil => simp at hy
  | cons hr _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self .., hr⟩
    · obtain ⟨x, hx, r⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, r⟩

/-- All templates of all slots. -/
def temps : List (Output.Template (tapeWidth G) m) :=
  (slots G).flatMap fun s => s.shapes.filterMap id

theorem mem_temps {cs : List (Cell (tapeWidth G))} {Xs : List (FairBox m)}
    (h : PreparedTape G cs Xs) {X : FairBox m} (hX : X ∈ Xs) :
    ∃ e ∈ temps G, Output.Prepared cs e X := by
  obtain ⟨e, he, hp⟩ := forall₂_mem h hX
  refine ⟨e, ?_, hp⟩
  obtain ⟨s, hs, ha⟩ := List.mem_filterMap.1 he
  simp only [temps, List.mem_flatMap, List.mem_filterMap, id]
  refine ⟨s, hs, some e, ?_, rfl⟩
  simp only [Output.active] at ha
  split at ha
  · cases ha
  · rw [Option.join_eq_some_iff] at ha
    exact List.mem_of_getElem? ha

/-- The time per cell of a branch, written on a template. -/
def kForm (e : Output.Template (tapeWidth G) m) (κ : Fin e.dim → ℕ) : ℕ :=
  prepAllK e.layout e.shape κ + (testK e.layout e.shape κ + roundK e.layout e.shape κ + 9) +
    phaseCK e.layout e.shape κ +
    (4 * tapeWidth G + (2 * (extCells e.shape * tapeWidth G + tapeWidth G) + 3))

def kSum := ((temps G).map fun e =>
  ∑ κ ∈ Fintype.piFinset (fun _ : Fin e.dim => Finset.range e.shape.den), kForm G e κ).sum
def extSum := ((temps G).map fun e => extCells e.shape).sum
def restSum := ((temps G).map fun e => restoreConst (w := tapeWidth G) (extCells e.shape)).sum
def denSum := ((temps G).map fun e => e.shape.den ^ e.dim).sum
def dimSum := ((temps G).map fun e => e.dim).sum
def coefSum := ((temps G).map fun e =>
  1 + ∑ i, ∑ j, (e.shape.linear i j).natAbs * e.shape.den).sum

theorem prepared_bounds {cs : List (Cell (tapeWidth G))} {Xs : List (FairBox m)}
    (h : PreparedTape G cs Xs) {X : FairBox m} (hX : X ∈ Xs) :
    X.affine.den ^ X.affine.dim ≤ denSum G ∧ X.affine.dim ≤ dimSum G ∧
      coefBound X.affine ≤ coefSum G ∧ X.cs.length = cs.length ∧
      extCells X.F ≤ extSum G ∧ restoreConst (w := X.w) (extCells X.F) ≤ restSum G ∧
      ∀ κ : Normalize.Key X.affine, X.K κ ≤ kSum G := by
  obtain ⟨e, he, B, enc, fit, -, -, rfl⟩ := mem_temps G h hX
  have sum_le {f : Output.Template (tapeWidth G) m → ℕ} : f e ≤ ((temps G).map f).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem he)
  refine ⟨sum_le (f := fun e => e.shape.den ^ e.dim), sum_le (f := fun e => e.dim),
    sum_le (f := fun e => 1 + ∑ i, ∑ j, (e.shape.linear i j).natAbs * e.shape.den), rfl, sum_le (f := fun e => extCells e.shape),
    sum_le (f := fun e => restoreConst (w := tapeWidth G) (extCells e.shape)), fun κ => ?_⟩
  have hκ : κ.val ∈ Fintype.piFinset (fun _ : Fin e.dim => Finset.range e.shape.den) :=
    Fintype.mem_piFinset.2 fun j => Finset.mem_range.2
      (Residue.lt_of_mem_residues (Finset.mem_filter.1 κ.property).1 j)
  exact le_trans (Finset.single_le_sum (f := kForm G e) (fun _ _ => Nat.zero_le _) hκ)
    (sum_le (f := fun e =>
      ∑ κ ∈ Fintype.piFinset (fun _ : Fin e.dim => Finset.range e.shape.den), kForm G e κ))

theorem length_le {cs : List (Cell (tapeWidth G))} {Xs : List (FairBox m)}
    (h : PreparedTape G cs Xs) : Xs.length ≤ slotCount G := by
  rw [← h.length_eq, ← slots_length G]
  exact List.length_filterMap_le _ _

end LinearFiber.EffectiveCost

/-! ## Steps 3c–4: success rate, expected cost and bits of the generated-order trial -/

namespace LinearFiber.EffectiveCost
open LinearFiber.EffectiveTables Selection Arithmetic Fair Fair.Tape FairIntegration FairReset
open Padding Boundary MeasureTheory
open scoped ENNReal
variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)

theorem len_perm {α : Type*} {rs rs' : List (RowBox α)} (h : rs.Perm rs') :
    len rs = len rs' := by
  unfold len wordLen headerLen payloadLen
  rw [(h.map RowBox.box).length_eq,
    Output.max_perm ((h.map RowBox.box).map boxLen)]

theorem hdrLen_perm {α : Type*} {rs rs' : List (RowBox α)} (h : rs.Perm rs') :
    hdrLen rs = hdrLen rs' := by
  unfold hdrLen headerLen
  rw [(h.map RowBox.box).length_eq]

theorem bounded_of (hf : (fiber G b).Finite) (hn : (fiber G b).Nonempty) :
    Bornology.IsBounded (relax G b) := by
  have hc : Cone.fiberTrivial G = true := by
    cases h : Cone.fiberTrivial G
    · exact absurd hf ((Cone.fiber_infinite_iff hn).2 h)
    · rfl
  exact Cone.isBounded_relax hc

/-- Per-trial constants and rate, uniform in the right-hand side. Only the actual witnesses of
`sampler_ae` (prepared tape, generated boxes, the permutation) are assumed. -/
theorem cost_rate : ∃ (c γ : ℕ) (D : ℝ), ∀ b, (fiber G b).Finite → (fiber G b).Nonempty →
    ∀ (Xs : List (FairBox m)) (ps : List (Pair m)),
      PreparedTape G (Generation.output G b) Xs → Xs.map FairBox.affine = Generation.boxes G b →
      Box.Represents ((Xs.map FairBox.affine).map AffineBox.toBox) (fiber G b) →
      ps.Perm (pairsOf Xs) →
      (resetT ps).succProb⁻¹ ≤ ((2 ^ c : ℕ) : ℝ≥0∞) ∧
      ∫⁻ ω, (resetT ps).totalCost ω ∂fairBits ≤ (γ : ℝ≥0∞) * inputLen b ∧
      ∫⁻ ω, (resetT ps).totalUsed ω ∂fairBits ≤
        ENNReal.ofReal (Real.logb 2 (fiber G b).ncard + D) := by
  let s := slotCount G
  let K := denSum G
  let d₀ := dimSum G
  let Mc := coefSum G
  let C : ℝ := (d₀ + m) * (2 * d₀ + Mc)
  let C₀ : ℝ := (eta G)⁻¹
  have hC0 : 0 ≤ C := by positivity
  have hC₀ : 0 ≤ C₀ := inv_nonneg.2 (eta_pos G).le
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ (d₀ + 1) * (s * K : ℕ) * C₀)
    (by norm_num : (1 : ℝ) < 2)
  let Ov := Generation.overhead G
  let α := s * K + 6 + kSum G * extSum G + (d₀ + kSum G + restSum G) * (1 + Ov)
  refine ⟨c, α * (Nat.ceil (2 * C) + 2) * 2 ^ c,
    c + 1 + ((s * K : ℕ) + 2 + 2 * d₀ * C) * 2 ^ c, ?_⟩
  intro b hf hn Xs ps ht hx hrep hp
  have hb := bounded_of G b hf hn
  have hsize : Box.SizeBound ((Xs.map FairBox.affine).map AffineBox.toBox) C₀ (fiber G b) := by
    rw [hx]; exact sizeBound G b hb
  have bd := fun X (hX : X ∈ Xs) => prepared_bounds G ht hX
  have hne : Xs ≠ [] := ne_nil_of_represents_fair hrep hn
  set ps' := Xs.map FairBox.affine
  have hrs : rowsOf (pairsOf Xs) = normCode ps' := rowsOf_pairsOf Xs
  have hrows : (rowsOf ps).Perm (rowsOf (pairsOf Xs)) := hp.map Pair.row
  have hrep' : Box.Represents ((rowsOf ps).map RowBox.box) (fiber G b) :=
    Execution.represents G b hrep hp
  have hmd : Box.maxDim (Normalize.boxes ps') ≤ d₀ :=
    Normalize.dimension.trans (Fair.maxDim_le fun B hB => by
      obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hB
      obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hP
      exact (bd X hX).2.1)
  have hbl : (Normalize.boxes ps').length ≤ s * K :=
    (Normalize.count fun P hP => by
      obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hP
      exact (bd X hX).1).trans (Nat.mul_le_mul_right _ (by simpa [ps'] using length_le G ht))
  have he : (2 : ℝ) ^ (Box.maxDim (Normalize.boxes ps') + 1) *
      (Normalize.boxes ps').length * C₀ ≤ 2 ^ c := by
    refine le_trans ?_ hc.le
    gcongr
    norm_num
  obtain ⟨hq, hpr⟩ := Normalize.rate hrep hn hsize he
  have hlen : len (rowsOf ps) = wordLen (Normalize.boxes ps') := by
    rw [len_perm hrows, hrs, len_normCode]
  have hq' : len (rowsOf ps) ≤ c + Nat.clog 2 (fiber G b).ncard := by rw [hlen]; exact hq
  have hpp : (2⁻¹ : ℝ≥0∞) ^ c ≤ (fairTrial (rowsOf ps)).succProb := by
    rw [fairTrial_succProb _ hrep', Boundary.natCast_mul_two_inv_pow, hlen,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hpr
  have hd : ∀ R ∈ rowsOf ps, R.box.dim ≤ d₀ := by
    intro R hR
    rw [hrows.mem_iff, hrs] at hR
    obtain ⟨P, hP, r, rfl⟩ := mem_normCode hR
    obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hP
    exact (bd X hX).2.1
  have hCr : ∀ R ∈ rowsOf ps, Boundary.roundConst R.rows ≤ C := by
    intro R hR
    rw [hrows.mem_iff, hrs] at hR
    obtain ⟨P, hP, r, rfl⟩ := mem_normCode hR
    obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hP
    refine (roundConst_normRows_le X.affine).trans ?_
    have h1 : (X.affine.dim : ℝ) ≤ d₀ := by exact_mod_cast (bd X hX).2.1
    have h2 : (coefBound X.affine : ℝ) ≤ Mc := by exact_mod_cast (bd X hX).2.2.1
    show _ ≤ ((d₀ : ℝ) + m) * (2 * d₀ + Mc)
    gcongr
  obtain ⟨N, hNdef⟩ : ∃ N, (Generation.output G b).length = N := ⟨_, rfl⟩
  have hA : ∀ p ∈ ps, p.1.K p.2 * (p.1.cs.length + extCells p.1.F) +
      (restoreConst (w := p.1.w) (extCells p.1.F) * p.1.cs.length + 4) ≤
        kSum G * (N + extSum G) + restSum G * N + 4 := by
    intro p hp'
    obtain ⟨-, -, -, hcs, hex, hre, hk⟩ := bd p.1 (mem_pairsOf (hp.mem_iff.mp hp'))
    rw [hcs, hNdef]
    have h1 := Nat.mul_le_mul (hk p.2) (Nat.add_le_add_left hex N)
    have h2 := Nat.mul_le_mul_right N hre
    omega
  obtain ⟨-, -, m₃, m₄⟩ := resetT_refinement ps hrep' hn hC0 hq' hpp hd hCr hA
  refine ⟨?_, ?_, ?_⟩
  · rw [succProb_eq_of_mach _ (fun ω => (resetT_spec ps ω).2)]
    calc (fairTrial (rowsOf ps)).succProb⁻¹ ≤ ((2⁻¹ : ℝ≥0∞) ^ c)⁻¹ := ENNReal.inv_le_inv.2 hpp
      _ = ((2 ^ c : ℕ) : ℝ≥0∞) := by rw [ENNReal.inv_pow, inv_inv]; push_cast; rfl
  · refine m₄.trans ?_
    have hL : 1 ≤ inputLen b := one_le_inputLen b
    have hN : N ≤ (1 + Ov) * inputLen b := by
      have := Generation.output_length G b
      rw [hNdef] at this
      have : Ov ≤ Ov * inputLen b := Nat.le_mul_of_pos_right _ hL
      rw [Nat.add_mul, one_mul]
      omega
    have hl : len (rowsOf ps) ≤ s * K + d₀ * N := by
      rw [len_perm hrows]
      exact len_rowsOf_pairsOf_le Xs (length_le G ht) (fun X hX => (bd X hX).1)
        (fun X hX => (bd X hX).2.1) (fun X hX => ((bd X hX).2.2.2.1.trans hNdef).le)
    have h0 : len (rowsOf ps) + 2 + (kSum G * (N + extSum G) + restSum G * N + 4) ≤ α * inputLen b := by
      have e1 : len (rowsOf ps) + 2 + (kSum G * (N + extSum G) + restSum G * N + 4) ≤
          (s * K + 6 + kSum G * extSum G) + (d₀ + kSum G + restSum G) * N := by
        nlinarith
      have e2 : (s * K + 6 + kSum G * extSum G) ≤ (s * K + 6 + kSum G * extSum G) * inputLen b :=
        Nat.le_mul_of_pos_right _ hL
      have e3 : (d₀ + kSum G + restSum G) * N ≤
          (d₀ + kSum G + restSum G) * ((1 + Ov) * inputLen b) := Nat.mul_le_mul_left _ hN
      calc _ ≤ _ := e1
        _ ≤ _ := Nat.add_le_add e2 e3
        _ = α * inputLen b := by simp only [α]; ring
    have h1 : ((len (rowsOf ps) + 2 + (kSum G * (N + extSum G) + restSum G * N + 4) : ℕ) : ℝ≥0∞) ≤ ((α * inputLen b : ℕ) : ℝ≥0∞) := by
      exact_mod_cast h0
    have h2 : ENNReal.ofReal (2 * C) + 2 ≤ ((Nat.ceil (2 * C) + 2 : ℕ) : ℝ≥0∞) := by
      have hc1 : ENNReal.ofReal (2 * C) ≤ ((Nat.ceil (2 * C) : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
      push_cast
      gcongr
    have h3 : ENNReal.ofReal ((2 : ℝ) ^ c) = ((2 ^ c : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]; push_cast; rfl
    rw [h3]
    calc _ ≤ ((α * inputLen b : ℕ) : ℝ≥0∞) * ((Nat.ceil (2 * C) + 2 : ℕ) : ℝ≥0∞) *
          ((2 ^ c : ℕ) : ℝ≥0∞) := by gcongr
      _ = _ := by push_cast; ring
  · refine m₃.trans (ENNReal.ofReal_le_ofReal ?_)
    have hh : hdrLen (rowsOf ps) ≤ s * K := by
      rw [hdrLen_perm hrows, hdrLen, hrs, map_box_normCode]
      exact (fieldLen_le_self _).trans hbl
    have hh' : (hdrLen (rowsOf ps) : ℝ) ≤ ((s * K : ℕ) : ℝ) := by exact_mod_cast hh
    gcongr

end LinearFiber.EffectiveCost

/-! ## Step 5: expected linear time and `log₂ |fiber| + O(1)` expected bits of the sampler -/

namespace LinearFiber.EffectiveCost
open LinearFiber.EffectiveTables LinearFiber.EffectiveTables.Execution
open Arithmetic Cost Fair Fair.Tape FairIntegration FairReset UnaryModel MeasureTheory
open scoped ENNReal
variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ)

/-- **Expected cost of the generated sampler.** For a fixed `G` there are constants `K` and `D`
such that for every right-hand side `b` with a finite nonempty fiber, the run of
`Execution.sampler G` from `Execution.initial G b` has, almost surely, time at most a measurable
nonnegative budget `Z` with `E Z ≤ K · inputLen b`, and number of random bits equal to a
variable `N` with `E N ≤ log₂ |fiber G b| + D`. -/
theorem expected_cost : ∃ (K : ℕ) (D : ℝ), ∀ b : Fin k → ℤ,
    (fiber G b).Finite → (fiber G b).Nonempty →
    ∃ Z N : (ℕ → Bool) → ℝ≥0∞, Measurable Z ∧
      (∀ᵐ ω ∂fairBits, ∃ t n c, Runs (sampler G) (initial G b) ω t n c ∧
        (c : ℝ≥0∞) ≤ Z ω ∧ (n : ℝ≥0∞) = N ω) ∧
      ∫⁻ ω, Z ω ∂fairBits ≤ (K : ℝ≥0∞) * inputLen b ∧
      ∫⁻ ω, N ω ∂fairBits ≤ ENNReal.ofReal (Real.logb 2 (fiber G b).ncard + D) := by
  obtain ⟨c, γ, D, rate⟩ := cost_rate G
  let a := Generation.linearFactor G + fixedCost G
  refine ⟨γ + (a + 4) * 2 ^ c + 1, D, fun b hf hn => ?_⟩
  obtain ⟨Xs, ps, ht, hx, hr, hp, ae⟩ := sampler_ae G b hf hn
  obtain ⟨hs, hcost, hused⟩ := rate b hf hn Xs ps ht hx hr hp
  refine ⟨fun ω => (resetT ps).totalCost ω +
      ((Execution.budget G b : ℝ≥0∞) + 4) * ((resetT ps).trials ω : ℝ≥0∞) + 1,
    (resetT ps).totalUsed, ?_, ?_, ?_, hused⟩
  · exact ((measurable_totalCost _).add ((measurable_trials _).const_mul _)).add_const _
  · filter_upwards [ae] with ω hω
    obtain ⟨t, n, c', hrun, -, hn', hc'⟩ := hω
    exact ⟨t, n, c', hrun, hc', hn'⟩
  · have hL : (1 : ℝ≥0∞) ≤ inputLen b := by exact_mod_cast one_le_inputLen b
    have hB : (Execution.budget G b : ℝ≥0∞) ≤ (a : ℝ≥0∞) * inputLen b := by
      simp [Execution.budget, a]
    refine (lintegral_cost_le (resetT ps) hL hB hcost hs).trans (le_of_eq ?_)
    push_cast
    ring

end LinearFiber.EffectiveCost
