module

public import LinearFiber.EndToEndBank
import Mathlib.Tactic

/-!
# The fixed-matrix main theorem for one sample

Logical composition of `EndToEndBank` for `n = 1`. No new machine is built: the code is
`EndToEndBank.code A 1`, started from `EndToEndBank.start b q o`. The class is read from the
fixed bit `Cone.fiberTrivial A` and the decision bit, which is set by a draw-free prefix and
kept until the end. `Exec` is deterministic, so the final state, the bits read and the time
of a run are unique.
-/

@[expose] public section
namespace LinearFiber.MainCorollary

open Cost MultiTape BinaryOutput Many EndToEndBank OrdinaryFairOutput
open scoped ENNReal
open MeasureTheory

/-! ## Determinism of the multi-tape semantics -/

section Det
variable {B : Bank} {w : ℕ} {Q : Type} [Finite Q]

theorem Exec.unique {p : Code B w Q} {s t : State B Q} {ω : Stream} {n c : ℕ}
    (h : Exec p s ω t n c) {t' : State B Q} {n' c' : ℕ} (g : Exec p s ω t' n' c') :
    t' = t ∧ n' = n ∧ c' = c := by
  induction h generalizing t' n' c' with
  | skip => cases g; exact ⟨rfl, rfl, rfl⟩
  | step => cases g; exact ⟨rfl, rfl, rfl⟩
  | draw => cases g; exact ⟨rfl, rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases g with
    | seq g₁ g₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := ih₁ g₁
      obtain ⟨rfl, rfl, rfl⟩ := ih₂ g₂
      exact ⟨rfl, rfl, rfl⟩
  | branch _ ih =>
    cases g with
    | branch g =>
      obtain ⟨rfl, rfl, rfl⟩ := ih g
      exact ⟨rfl, rfl, rfl⟩
  | done e =>
    cases g with
    | done => exact ⟨rfl, rfl, rfl⟩
    | more e' => rw [e] at e'; cases e'
  | more e _ _ ih₁ ih₂ =>
    cases g with
    | done e' => rw [e] at e'; cases e'
    | more _ g₁ g₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := ih₁ g₁
      obtain ⟨rfl, rfl, rfl⟩ := ih₂ g₂
      exact ⟨rfl, rfl, rfl⟩

theorem Runs.unique {p : Code B w Q} {s t : State B Q} {ω : Stream} {n c : ℕ}
    (h : Runs p s ω t n c) {t' : State B Q} {n' c' : ℕ} (g : Runs p s ω t' n' c') :
    t' = t ∧ n' = n ∧ c' = c := by
  obtain ⟨d, hd, rfl⟩ := h
  obtain ⟨d', hd', rfl⟩ := g
  obtain ⟨rfl, rfl, rfl⟩ := Exec.unique hd hd'
  exact ⟨rfl, rfl, rfl⟩

end Det

/-! ## Reading the class -/

/-- Decoding with the fixed cone bit `c` and the decision bit `t`. -/
def decode (c t : Bool) : FiberClass :=
  if t then (if c then .finite else .infinite) else .empty

variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)

/-- The decision bit left by the draw-free prefix, decoded with the cone bit. -/
theorem decode_flag_finite (h : (ordFairOutExec A b).decision = .finite) :
    decode (Cone.fiberTrivial A) true = .finite := by
  have cl := ordFairOutExec_classify A b
  rw [h] at cl
  simp [decode, EarlyRestart.finite_trivial A b cl.1 cl.2]

theorem decode_flag_ne_finite (h : (ordFairOutExec A b).decision ≠ .finite) :
    decode (Cone.fiberTrivial A) (decide ((ordFairOutExec A b).decision = .infinite)) =
      (ordFairOutExec A b).decision := by
  have cl := ordFairOutExec_classify A b
  cases e : (ordFairOutExec A b).decision with
  | finite => exact absurd e h
  | empty => simp [decode]
  | infinite =>
    rw [e] at cl
    cases hc : Cone.fiberTrivial A with
    | true => exact absurd (Cone.fiber_finite hc) cl
    | false => simp [decode]

theorem decision_eq_classOf : (ordFairOutExec A b).decision = classOf (fiber A b) :=
  (ordFairOutExec_classify A b).unique (classifiesAs_classOf _)

/-! ## The draw-free prefix -/

theorem code_trivial (n : ℕ) (hc : Cone.fiberTrivial A = true) :
    EndToEndBank.code A n = ⟨Prepare.W A, .seq (decisionLift (ordStdProg A))
      (.branch (fun q _ => q.1.2) (samplerLift k _ (repeatCode A n)) .skip)⟩ := by
  rw [EndToEndBank.code, ite_eq_left hc]

theorem code_nontrivial (n : ℕ) (hc : Cone.fiberTrivial A = false) :
    EndToEndBank.code A n = ⟨_, decisionLift (AlignmentBounds.alignAuxProg A)⟩ := by
  rw [EndToEndBank.code, ite_eq_right (by simp [hc])]

/-- **Deterministic classification.** For every stream the prefix of `EndToEndBank.code A n`
reads no bit, takes `O_A(L)` time and leaves a decision bit that decodes to the class. With a
trivial cone the prefix is the first part of the `.seq`; otherwise it is the whole code. -/
theorem classify_prefix :
    ∃ K : ℕ, ∀ b q o ω, ∃ (s : SerialTracks.S k) (t : ℕ),
      decode (Cone.fiberTrivial A) s.1.2 = classOf (fiber A b) ∧ t ≤ K * inputLen b ∧
      (Cone.fiberTrivial A = true →
        Runs (decisionLift (k := k) (ordStdProg A)) (start b q o) ω
          (combine s (state {q with bit := false} [] o)) 0 t) ∧
      (Cone.fiberTrivial A = false →
        ∀ n, Runs (EndToEndBank.code A n).2 (start b q o) ω
          (combine s (state {q with bit := false} [] o)) 0 t) := by
  obtain ⟨D, hD⟩ := ordFairOutExec_decideCost_linear A
  refine ⟨MultiTape.rate (fullBank k) (EndToEndBank.code A 0).1 * (D + 1), fun b q o ω => ?_⟩
  have rate_pos : ∀ B w, 0 < MultiTape.rate B w := fun _ _ => by unfold MultiTape.rate; omega
  have hlin := (hD b).trans (Nat.le_add_right _ (inputLen b))
  have dec := decision_eq_classOf A b
  cases hc : Cone.fiberTrivial A with
  | true =>
    obtain ⟨s, ⟨d, hd, ed⟩, es⟩ := (ordFairOutExec_runs A b ω).1 hc
    have flag : s.1.2 = decide ((ordFairOutExec A b).decision ≠ .empty) := congrArg Prod.fst es
    have hw : (EndToEndBank.code A 0).1 = Prepare.W A := by rw [code_trivial A 0 hc]
    refine ⟨s, _, ?_, ?_, fun _ => ⟨d, decisionLift_exec hd _, rfl⟩, fun h => absurd h (by simp)⟩
    · rw [flag, ← dec]
      cases e : (ordFairOutExec A b).decision with
      | empty => simp [decode]
      | finite => simp [decode]
      | infinite =>
        have cl := ordFairOutExec_classify A b
        rw [e] at cl
        exact absurd (Cone.fiber_finite hc) cl
    · rw [hw, Nat.mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      have : d ≤ (ordFairOutExec A b).decideCost := by
        rw [ed]; exact Nat.le_mul_of_pos_left _ (rate_pos _ _)
      rw [Nat.add_mul, Nat.one_mul]
      exact this.trans hlin
  | false =>
    obtain ⟨s, ⟨d, hd, ed⟩, es⟩ := (ordFairOutExec_runs A b ω).2 hc
    have flag : s.1.2 = decide ((ordFairOutExec A b).decision = .infinite) := congrArg Prod.fst es
    have hne : (ordFairOutExec A b).decision ≠ .finite := by
      intro e
      have cl := ordFairOutExec_classify A b
      rw [e] at cl
      rw [EarlyRestart.finite_trivial A b cl.1 cl.2] at hc
      exact Bool.noConfusion hc
    refine ⟨s, MultiTape.rate (fullBank k) (EndToEndBank.code A 0).1 * d, ?_, ?_,
      fun h => absurd h (by simp),
      fun _ n => ?_⟩
    · rw [flag, ← hc, decode_flag_ne_finite A b hne, dec]
    · rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      have : d ≤ (ordFairOutExec A b).decideCost := by
        rw [ed]; exact Nat.le_mul_of_pos_left _ (rate_pos _ _)
      rw [Nat.add_mul, Nat.one_mul]
      exact this.trans hlin
    · have hw : (EndToEndBank.code A n).1 = (EndToEndBank.code A 0).1 := by
        unfold EndToEndBank.code; split <;> rfl
      rw [← hw]
      have e := code_nontrivial A n hc
      revert e
      generalize EndToEndBank.code A n = c
      rintro rfl
      exact ⟨d, decisionLift_exec hd _, rfl⟩

/-! ## One sample -/

/-- Uniform output of the reference sampler on a finite nonempty fiber. -/
theorem uniform_out (hf : (fiber A b).Finite) (he : (fiber A b).Nonempty) :
    UniformOutput fairBits (S A b).out (fiber A b) := by
  have hu := (FairReset.resetMain_spec (A := A)).1.uniform b hf he
  rwa [(EarlyRestart.reference A b hf he).1] at hu

theorem many_one_eq {ω : Stream} {xs : Fin 1 → Fin m → ℕ} :
    (S A b).many 1 ω = some xs ↔ (S A b).out ω = some (xs 0) := by
  rw [StopSampler.many_one]
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    exact hx
  · intro h
    rw [h, Option.map_some, Option.some.injEq]
    funext i
    rw [Subsingleton.elim i 0]

theorem words_one (xs : Fin 1 → Fin m → ℕ) : words xs = word (xs 0) := by
  simp [words]

/-- The infimum of the times of all runs, `⊤` if there is none. By `Runs.unique` it is the
time of the run when one exists. -/
noncomputable def runTime (n : ℕ) (q : Ctl) (o : List Bool) (ω : Stream) : ℝ≥0∞ :=
  ⨅ (t : Machine k) (u : ℕ) (time : ℕ)
    (_ : Runs (EndToEndBank.code A n).2 (start b q o) ω t u time),
    (time : ℝ≥0∞)

theorem runTime_eq {n : ℕ} {q : Ctl} {o : List Bool} {ω : Stream} {t : Machine k} {u time : ℕ}
    (h : Runs (EndToEndBank.code A n).2 (start b q o) ω t u time) : runTime A b n q o ω = time := by
  refine le_antisymm (iInf₂_le_of_le t u (iInf₂_le_of_le time h le_rfl)) ?_
  refine le_iInf₂ fun t' u' => le_iInf₂ fun time' g => ?_
  rw [(Runs.unique h g).2.2]

/-- **Main theorem for a fixed integer matrix, one sample.** One code `EndToEndBank.code A 1` and
the constants `K`, `D` are chosen before `b`. -/
theorem main_one :
    ∃ (K : ℕ) (D : ℝ), ∀ b,
      -- deterministic classification before any draw
      (∀ q o ω, ∃ (s : SerialTracks.S k) (t : ℕ),
        decode (Cone.fiberTrivial A) s.1.2 = classOf (fiber A b) ∧ t ≤ K * inputLen b ∧
        (Cone.fiberTrivial A = true →
          Runs (decisionLift (k := k) (ordStdProg A)) (start b q o) ω
            (combine s (state {q with bit := false} [] o)) 0 t) ∧
        (Cone.fiberTrivial A = false →
          Runs (EndToEndBank.code A 1).2 (start b q o) ω
            (combine s (state {q with bit := false} [] o)) 0 t)) ∧
      -- empty or infinite: no draw, output unchanged, the final state carries the class
      ((fiber A b = ∅ ∨ (fiber A b).Infinite) → ∀ q o ω, ∃ (s : SerialTracks.S k) (t : ℕ),
        decode (Cone.fiberTrivial A) s.1.2 = classOf (fiber A b) ∧ t ≤ K * inputLen b ∧
        Runs (EndToEndBank.code A 1).2 (start b q o) ω
          (combine s (state {q with bit := false} [] o)) 0 t) ∧
      -- finite nonempty: one uniform sample on the same run
      ((fiber A b).Finite → (fiber A b).Nonempty →
        UniformOutput fairBits (S A b).out (fiber A b) ∧
        (∫⁻ ω, (S A b).manyBits 1 ω ∂fairBits ≤
          ENNReal.ofReal (Real.logb 2 (fiber A b).ncard + D)) ∧
        Measurable (budget A b 1) ∧
        (∫⁻ ω, budget A b 1 ω ∂fairBits ≤ ((2 * K * inputLen b : ℕ) : ℝ≥0∞)) ∧
        (∀ᵐ ω ∂fairBits, ∀ q o, runTime A b 1 q o ω ≤ budget A b 1 ω) ∧
        (∀ q o, ∫⁻ ω, runTime A b 1 q o ω ∂fairBits ≤ ((2 * K * inputLen b : ℕ) : ℝ≥0∞)) ∧
        ∀ᵐ ω ∂fairBits, ∀ q o, ∃ (x : Fin m → ℕ) (s : SerialTracks.S k) (r : Ctl) (u time : ℕ),
          (S A b).out ω = some x ∧ x ∈ fiber A b ∧
          decode (Cone.fiberTrivial A) s.1.2 = .finite ∧ (S A b).manyBits 1 ω = u ∧
          Runs (EndToEndBank.code A 1).2 (start b q o) ω
            (combine s (state {r with bit := false} [] ((word x).reverse ++ o))) u time) := by
  obtain ⟨K₁, hK₁⟩ := classify_prefix A
  obtain ⟨K₂, hK₂⟩ := no_sample_linear A
  obtain ⟨K₃, D, hS⟩ := ordinary_spec A
  refine ⟨K₁ + K₂ + K₃, D, fun b => ⟨fun q o ω => ?_, fun hb q o ω => ?_, fun hf he => ?_⟩⟩
  · obtain ⟨s, t, h1, h2, h3, h4⟩ := hK₁ b q o ω
    refine ⟨s, t, h1, h2.trans (Nat.mul_le_mul_right _ (by omega)), h3, fun hc => h4 hc 1⟩
  · have hne : (ordFairOutExec A b).decision ≠ .finite := by
      rw [decision_eq_classOf]
      intro e
      have cl := classifiesAs_classOf (fiber A b)
      rw [e] at cl
      rcases hb with hb | hb
      · exact cl.2.ne_empty hb
      · exact hb cl.1
    obtain ⟨s, t, h1, h2, h3⟩ := hK₂ b hne 1 ω q o
    refine ⟨s, t, ?_, h2.trans (Nat.mul_le_mul_right _ (by omega)), h3⟩
    rw [h1, decode_flag_ne_finite A b hne, decision_eq_classOf]
  · obtain ⟨_, hbits, hbud, hae⟩ := hS b hf he 1
    have hb2 : ∫⁻ ω, budget A b 1 ω ∂fairBits ≤ ((2 * (K₁ + K₂ + K₃) * inputLen b : ℕ) : ℝ≥0∞) :=
      hbud.trans (by norm_cast; nlinarith [Nat.zero_le (inputLen b)])
    have hle : ∀ᵐ ω ∂fairBits, ∀ q o, runTime A b 1 q o ω ≤ budget A b 1 ω := by
      filter_upwards [hae] with ω hω
      intro q o
      obtain ⟨xs, s, r, u, time, _, _, _, ht, hr⟩ := hω q o
      rw [runTime_eq A b hr]
      exact ht
    refine ⟨uniform_out A b hf he, by simpa using hbits, ?_, hb2, hle,
      fun q o => (lintegral_mono_ae (hle.mono fun ω h => h q o)).trans hb2, ?_⟩
    · unfold budget
      exact ((measurable_const.add (((S A b).measurable_manySum (measurable_charge A b) 1).add
        measurable_const))).const_mul _
    · have hsupp : ∀ᵐ ω ∂fairBits, ∀ x, (S A b).out ω = some x → x ∈ fiber A b := by
        rw [ae_all_iff]
        intro x
        by_cases hx : x ∈ fiber A b
        · exact Filter.Eventually.of_forall fun _ _ => hx
        · have h0 := uniform_out A b hf he x
          rw [ite_eq_right hx] at h0
          refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) h0)
          simp only [Set.mem_ofPred_eq, Classical.not_imp] at hω
          exact hω.1
      filter_upwards [hae, hsupp] with ω hω hsω
      intro q o
      obtain ⟨xs, s, r, u, time, hx, hs, hu, _, hr⟩ := hω q o
      have hout := (many_one_eq A b).1 hx
      have mem : xs 0 ∈ fiber A b := hsω _ hout
      refine ⟨xs 0, s, r, u, time, hout, mem, ?_, hu, ?_⟩
      · rw [hs]
        simp [decode, EarlyRestart.finite_trivial A b hf he]
      · rwa [words_one] at hr

/-! ## Boundary cases -/

/-- A point fiber: almost surely the sampler returns that point (it may still read bits). -/
theorem main_one_point {x : Fin m → ℕ} (h : fiber A b = {x}) :
    ∀ᵐ ω ∂fairBits, (S A b).out ω = some x := by
  have hf : (fiber A b).Finite := by rw [h]; exact Set.finite_singleton x
  have he : (fiber A b).Nonempty := ⟨x, by rw [h]; rfl⟩
  have hu := uniform_out A b hf he
  have hall : ∀ᵐ ω ∂fairBits, ∀ y, (S A b).out ω = some y → y = x := by
    rw [ae_all_iff]
    intro y
    by_cases hy : y = x
    · exact Filter.Eventually.of_forall fun _ _ => hy
    · have h0 := hu y
      rw [h, ite_eq_right (by simpa using hy)] at h0
      refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) h0)
      simp only [Set.mem_ofPred_eq, Classical.not_imp] at hω
      exact hω.1
  have hnone : fairBits {ω | (S A b).out ω = none} = 0 := by
    have := (FairReset.resetMain_spec (A := A)).1.halts b hf he
    rwa [(EarlyRestart.reference A b hf he).1] at this
  have hdef : ∀ᵐ ω ∂fairBits, (S A b).out ω ≠ none := ae_iff.2 (by simpa using hnone)
  filter_upwards [hall, hdef] with ω h₁ h₂
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp h₂
  rw [hy, h₁ y hy]

/-- No columns: every output word is empty, so the output tape is unchanged. -/
theorem word_zero_cols (x : Fin 0 → ℕ) : word x = [] := by
  simp [word, InputEncoding.ordTuple_zero]

/-- No rows: every vector is feasible, so the class is `infinite` when there is a column. -/
theorem classOf_zero_rows (A : Matrix (Fin 0) (Fin (m + 1)) ℤ) (b : Fin 0 → ℤ) :
    classOf (fiber A b) = .infinite := by
  have hall : fiber A b = Set.univ := by
    ext x
    simp only [mem_fiber, Set.mem_univ, iff_true]
    funext i
    exact i.elim0
  have hinf : (fiber A b).Infinite := by
    rw [hall]
    exact Set.infinite_univ
  exact (classifiesAs_classOf (fiber A b)).unique (c' := .infinite) hinf

end LinearFiber.MainCorollary
