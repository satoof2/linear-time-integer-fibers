module

public import LinearFiber.OrdinaryMain
public import LinearFiber.SerialTracks

/-!
# The main theorem from ordinary binary input in linear time (independent heads)

`LinearFiber.SerialTracks` converts the ordinary signed binary tuple into the parallel-track
layouts `InputEncoding.inputCells A b` (trivial cone) and `Main.inputTape A b` (nontrivial cone)
in time `O_A(L)`, on the independent-head bank `SerialTracks.bank k` of `LinearFiber.MultiTape`.
`LinearFiber.OrdinaryMain` composed the placed-input back end of `RewindMain.rewindMainExec`
with the quadratic two-stack converters. This module composes the same back end with the linear
independent-head converters.

## Execution model

* **Deterministic phase.** One fixed code of `SerialTracks.bank k` per branch:
  the converter (`SerialTracks.build` or `SerialTracks.padded`), followed by the bit program
  that `cleanPrepProg A` (resp. `Main.auxProg A`) runs after its initial scan, compiled to the
  two stack heads by `MultiTape.compile` and lifted to the last two heads of the bank
  (`lift`). The lifted code leaves the input, counter and row heads alone and keeps the
  register bit in the control bit. Every tick is charged `rate (bank k) w`.
* **Charge.** The decision cost is `T_conv + R · (T_placed − T_scan)` exactly
  (`alignExec_decideCost_eq_add`), where `T_placed` is the placed-input decision cost of
  `rewindMainExec` and `T_scan` its replaced initial scan. The quadratic conversion of
  `OrdinaryMain.ordMainExec` is *not* added.
* **Sampling phase.** Unchanged: that of `rewindMainExec` (the `Cost.Unary` combined model of
  `TrialRewind`, per-slot `Cost.Runs`, restarts via `Execution.ofTrial`), in two-stack bit
  steps. It starts from the stack configuration held by the two output heads
  (`alignExec_handoff`); each slot preparation also runs, lifted, on the same bank.
  The trial phase is not compiled into the bank code together with the deterministic phase.
* **Output.** The sample is the decoded output track (`TrialCost.stageTrial`); the cost of
  writing it in ordinary binary is not charged.
-/

@[expose] public section

open Matrix Set MeasureTheory
open scoped ENNReal

namespace LinearFiber.AlignmentBounds

open LinearFiber.MultiTape
open LinearFiber.SerialTracks (bank Ctrl P S initial output Converts build padded
  independent_prepare independent_main)
open LinearFiber.TrialRewind LinearFiber.RewindMain LinearFiber.OrdinaryMain
open LinearFiber.Arithmetic (rest)
open LinearFiber.Arithmetic.Transducer (stageTime)
open LinearFiber.InputEncoding (ordTuple)

/-! ## 1. Draw-free executions do not depend on the stream -/

theorem exec_replay {B : Bank} {w : ℕ} {Q : Type} [Finite Q] {p : Code B w Q}
    {s t : State B Q} {ω : Cost.Stream} {n d : ℕ} (h : Exec p s ω t n d) :
    n = 0 → ∀ ω', Exec p s ω' t 0 d := by
  induction h with
  | skip => exact fun _ _ => .skip
  | step => exact fun _ _ => .step
  | draw => exact fun h => absurd h (by omega)
  | seq _ _ ih₁ ih₂ =>
    intro hn ω'
    exact .seq (ih₁ (by omega) ω') (ih₂ (by omega) _)
  | branch _ ih => exact fun hn ω' => .branch (ih hn ω')
  | done hf => exact fun _ _ => .done hf
  | more hf _ _ ih₁ ih₂ =>
    intro hn ω'
    exact .more hf (ih₁ (by omega) ω') (ih₂ (by omega) _)

theorem runs_replay {B : Bank} {w : ℕ} {Q : Type} [Finite Q] {p : Code B w Q}
    {s t : State B Q} {ω : Cost.Stream} {d : ℕ} (h : MultiTape.Runs p s ω t 0 d)
    (ω' : Cost.Stream) : MultiTape.Runs p s ω' t 0 d := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, exec_replay hx rfl ω', rfl⟩

/-! ## 2. Lifting stack codes to the last two heads of the bank -/

variable {k m w : ℕ}

/-- The input, counter and row heads, and the signs, kept while a stack code runs. -/
abbrev Frame (k : ℕ) := (Fin k → Bool) × Head × Head × (Fin k → Head)

def embed (fr : Frame k) (s : State stackBank Bool) : S k :=
  ((fr.1, s.1), fr.2.1, fr.2.2.1, fr.2.2.2, s.2.1, s.2.2)

def frameOf (u : S k) : Frame k := (u.1.1, u.2.1, u.2.2.1, u.2.2.2.1)

@[simp] theorem embed_frameOf (u : S k) : embed (frameOf u) (output u) = u := rfl

@[simp] theorem output_embed (fr : Frame k) (s : State stackBank Bool) :
    output (embed fr s) = s := rfl

/-- One-bit words are single pushes. -/
def liftAct : Act 1 → Act w
  | .stay => .stay
  | .next => .next
  | .back => .back
  | .pair => .pair
  | .erase => .erase
  | .put x => .put x
  | .replace x => .replace x
  | .word x => .put (x 0)

theorem act_liftAct (h : Head) (a : Act 1) : act h (liftAct (w := w) a) = act h a := by
  obtain ⟨l, _ | ⟨y, r⟩⟩ := h <;> cases a <;> simp [act, liftAct, advance, retreat]

@[simp] theorem act_stay (h : Head) : act h (.stay : Act w) = h := by
  obtain ⟨l, _ | ⟨y, r⟩⟩ := h <;> rfl

def liftStep (δ : Bool → stackBank.data Window → Bool × stackBank.data (Act 1)) :
    Ctrl k → (bank k).data Window → Ctrl k × (bank k).data (Act w) :=
  fun q v =>
    let d := δ q.2 v.2.2.2
    ((q.1, d.1), .stay, .stay, fun _ => .stay, liftAct d.2.1, liftAct d.2.2)

def lift : Code stackBank 1 Bool → P k w
  | .skip => .skip
  | .step δ => .step (liftStep δ)
  | .draw δ => .draw fun q x => (q.1, δ q.2 x)
  | .seq p q => .seq (lift p) (lift q)
  | .branch f p q => .branch (fun q v => f q.2 v.2.2.2) (lift p) (lift q)
  | .loop f p => .loop (fun q v => f q.2 v.2.2.2) (lift p)

theorem lift_ite (c : Bool) (p q : Code stackBank 1 Bool) :
    lift (k := k) (w := w) (if c then p else q) = if c then lift p else lift q := by
  cases c <;> rfl

theorem update_lift (fr : Frame k)
    (δ : Bool → stackBank.data Window → Bool × stackBank.data (Act 1))
    (s : State stackBank Bool) :
    update (liftStep (w := w) δ) (embed fr s) = embed fr (update δ s) := by
  obtain ⟨q, l, r⟩ := s
  simp only [update, embed, liftStep, stackBank, view]
  generalize δ q (see l, see r) = d
  obtain ⟨d₁, a₁, a₂⟩ := d
  simp only [move, act_stay]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
    (Prod.ext (act_liftAct l a₁) (act_liftAct r a₂)))))

theorem lift_exec (fr : Frame k) {c : Code stackBank 1 Bool} {s t : State stackBank Bool}
    {ω : Cost.Stream} {n d : ℕ} (h : Exec c s ω t n d) :
    Exec (lift (w := w) c) (embed fr s) ω (embed fr t) n d := by
  induction h with
  | skip => exact .skip
  | @step s ω δ =>
    rw [← update_lift]
    exact .step
  | draw => exact .draw
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch _ ih =>
    rw [lift_ite] at ih
    exact .branch ih
  | done hf => exact .done hf
  | more hf _ _ ih₁ ih₂ => exact .more hf ih₁ ih₂

/-- A two-stack bit program, compiled and lifted, at the bank's rate per bit step. -/
theorem lift_simulate (fr : Frame k) {p : Cost.Prog} {s t : Cost.Tape} {ω : Cost.Stream}
    {n d : ℕ} (h : Cost.Runs p s ω t n d) :
    MultiTape.Runs (lift (w := w) (compile p)) (embed fr (encode s)) ω (embed fr (encode t)) n
      (rate (bank k) w * d) :=
  ⟨d, lift_exec fr (simulate h), rfl⟩

/-- A draw-free bank run followed by a draw-free lifted stack program. -/
theorem runs_seq_lift {p : P k w} {c : Cost.Prog} {s u : S k} {t₀ t : Cost.Tape}
    {ω : Cost.Stream} {T d : ℕ} (hp : MultiTape.Runs p s ω u 0 T)
    (hu : output u = encode t₀) (hc : Cost.Runs c t₀ ω t 0 d) :
    MultiTape.Runs (.seq p (lift (compile c))) s ω (embed (frameOf u) (encode t)) 0
      (T + rate (bank k) w * d) := by
  obtain ⟨x, hx, rfl⟩ := hp
  have hl := lift_exec (w := w) (frameOf u) (simulate hc)
  rw [← hu, embed_frameOf] at hl
  exact ⟨x + d, .seq hx (exec_replay hl rfl _), by rw [Nat.mul_add]⟩

/-! ## 3. Splitting off the initial scan -/

theorem tail_of_seq₃ {p r t₂ br : Cost.Prog} {s u tf : Cost.Tape} {ω : Cost.Stream}
    {a n c : ℕ} (hp : Cost.Runs p s ω u 0 a)
    (h : Cost.Runs (.seq (.seq (.seq p r) t₂) br) s ω tf n c) :
    Cost.Runs (.seq (.seq r t₂) br) u ω tf n (c - a) ∧ a ≤ c := by
  cases h with
  | seq h₁ h₂ =>
    cases h₁ with
    | seq h₁₁ h₁₂ =>
      cases h₁₁ with
      | seq h₀ h₀' =>
        obtain ⟨rfl, rfl, rfl⟩ := hp.unique h₀
        have h0 : shiftBits 0 ω = ω := funext fun i => by simp [shiftBits]
        rw [h0] at h₀'
        simp only [Nat.zero_add] at h₁₂ h₂ ⊢
        refine ⟨?_, by omega⟩
        convert Cost.Runs.seq (Cost.Runs.seq h₀' h₁₂) h₂ using 1
        omega

theorem tail_of_seq {p q : Cost.Prog} {s u t : Cost.Tape} {ω : Cost.Stream} {a n c : ℕ}
    (hp : Cost.Runs p s ω u 0 a) (h : Cost.Runs (.seq p q) s ω t n c) :
    Cost.Runs q u ω t n (c - a) ∧ a ≤ c := by
  cases h with
  | seq h₀ h₁ =>
    obtain ⟨rfl, rfl, rfl⟩ := hp.unique h₀
    have h0 : shiftBits 0 ω = ω := funext fun i => by simp [shiftBits]
    rw [h0] at h₁
    refine ⟨?_, by omega⟩
    convert h₁ using 1 <;> omega

variable (A : Matrix (Fin k) (Fin m) ℤ)

/-- What `cleanPrepProg A` runs after its initial scan. -/
noncomputable def prepSuffix : Cost.Prog :=
  .seq (.seq (Prepare.fullPrepareStage A).prog (stdTail A))
    (.branch (resetWorkStageWith A true).prog .skip)

/-- The final stack configuration of the deterministic phase on a trivial cone. -/
noncomputable def prepFinal (b : Fin k → ℤ) : Cost.Tape :=
  ⟨rest (if Partition.partitionBoxes A b ≠ [] then cleanOut A b else Bounded.stdOut A b) [],
    [], decide (Partition.partitionBoxes A b ≠ [])⟩

/-- The final stack configuration of the deterministic phase on a nontrivial cone. -/
noncomputable def auxFinal (b : Fin k → ℤ) : Cost.Tape :=
  ⟨rest ((Main.auxStage A).out (Main.inputTape A b)) [], [],
    (Main.auxStage A).bit (Main.inputTape A b)⟩

theorem prepSuffix_runs (b : Fin k → ℤ) (ω : Cost.Stream) :
    Cost.Runs (prepSuffix A) ⟨rest (InputEncoding.inputCells A b) [], [], false⟩ ω
      (prepFinal A b) 0 (cleanPrepTime A b - prepScanTime A b) := by
  have h := cleanPrepProg_runs A b ω
  rw [cleanPrepProg_eq] at h
  exact (tail_of_seq₃ (Arithmetic.runs_toRest (InputEncoding.inputCells A b) [] false ω) h).1

theorem auxSuffix_runs (b : Fin k → ℤ) (ω : Cost.Stream) :
    Cost.Runs (Main.auxStage A).prog ⟨rest (Main.inputTape A b) [], [], false⟩ ω
      (auxFinal A b) 0 (Main.auxTime A b - auxScanTime A b) :=
  (tail_of_seq (Arithmetic.runs_toRest (Main.inputTape A b) [] false ω)
    (Main.auxProg_runs A b ω)).1

/-! ## 4. The deterministic programs on the bank -/

/-- Trivial cone: linear converter, then the rest of `cleanPrepProg A`, lifted. -/
noncomputable def alignPrepProg : P k (Prepare.W A) :=
  .seq (build k (Prepare.W A)) (lift (compile (prepSuffix A)))

/-- Nontrivial cone: padded linear converter, then the auxiliary stage, lifted. -/
noncomputable def alignAuxProg : P k (Prepare.W (Main.auxMat A)) :=
  .seq (padded k (Prepare.W (Main.auxMat A)) m (Main.padConst A - 2))
    (lift (compile (Main.auxStage A).prog))

/-- Rate per tick of the bank on each branch. -/
noncomputable def prepRate : ℕ := rate (bank k) (Prepare.W A)
noncomputable def auxRate : ℕ := rate (bank k) (Prepare.W (Main.auxMat A))

/-- Converter times, chosen on a fixed stream (no random bits are read). -/
noncomputable def prepConvTime (b : Fin k → ℤ) : ℕ :=
  Classical.choose (independent_prepare A b Bounded.zeroStream)

noncomputable def auxConvTime (b : Fin k → ℤ) : ℕ :=
  Classical.choose (independent_main A b Bounded.zeroStream)

theorem prepConvTime_spec (b : Fin k → ℤ) :
    Converts (build k (Prepare.W A)) b Bounded.zeroStream (InputEncoding.inputCells A b)
      (prepConvTime A b) ∧ prepConvTime A b ≤ prepRate A * 11 * inputLen b :=
  Classical.choose_spec (independent_prepare A b Bounded.zeroStream)

theorem auxConvTime_spec (b : Fin k → ℤ) :
    Converts (padded k (Prepare.W (Main.auxMat A)) m (Main.padConst A - 2)) b
        Bounded.zeroStream (Main.inputTape A b) (auxConvTime A b) ∧
      auxConvTime A b ≤ auxRate A * (18 + 6 * (Main.padConst A - 2)) * inputLen b :=
  Classical.choose_spec (independent_main A b Bounded.zeroStream)

/-- Exact decision cost on the bank. -/
noncomputable def alignDecideCost (b : Fin k → ℤ) : ℕ :=
  if Cone.fiberTrivial A then prepConvTime A b + prepRate A * (cleanPrepTime A b - prepScanTime A b)
  else auxConvTime A b + auxRate A * (Main.auxTime A b - auxScanTime A b)

theorem alignPrepProg_runs (b : Fin k → ℤ) (ω : Cost.Stream) :
    ∃ t, MultiTape.Runs (alignPrepProg A) (initial b) ω t 0
        (prepConvTime A b + prepRate A * (cleanPrepTime A b - prepScanTime A b)) ∧
      output t = encode (prepFinal A b) := by
  obtain ⟨u, hu, he⟩ := (prepConvTime_spec A b).1
  exact ⟨_, runs_seq_lift (runs_replay hu ω) he (prepSuffix_runs A b ω), rfl⟩

theorem alignAuxProg_runs (b : Fin k → ℤ) (ω : Cost.Stream) :
    ∃ t, MultiTape.Runs (alignAuxProg A) (initial b) ω t 0
        (auxConvTime A b + auxRate A * (Main.auxTime A b - auxScanTime A b)) ∧
      output t = encode (auxFinal A b) := by
  obtain ⟨u, hu, he⟩ := (auxConvTime_spec A b).1
  exact ⟨_, runs_seq_lift (runs_replay hu ω) he (auxSuffix_runs A b ω), rfl⟩

/-! ## 5. The execution -/

/-- **Execution from ordinary input with independent heads.** `rewindMainExec A b` with the
decision cost of the bank program. -/
noncomputable def alignExec (b : Fin k → ℤ) : Execution (Fin m → ℕ) :=
  { rewindMainExec A b with decideCost := alignDecideCost A b }

@[simp] theorem alignExec_decision (b : Fin k → ℤ) :
    (alignExec A b).decision = (rewindMainExec A b).decision := rfl

@[simp] theorem alignExec_sample (b : Fin k → ℤ) :
    (alignExec A b).sample = (rewindMainExec A b).sample := rfl

@[simp] theorem alignExec_sampleCost (b : Fin k → ℤ) :
    (alignExec A b).sampleCost = (rewindMainExec A b).sampleCost := rfl

@[simp] theorem alignExec_bitsRead (b : Fin k → ℤ) :
    (alignExec A b).bitsRead = (rewindMainExec A b).bitsRead := rfl

@[simp] theorem alignExec_decideCost (b : Fin k → ℤ) :
    (alignExec A b).decideCost = alignDecideCost A b := rfl

/-- Rate, converter time and replaced scan of the branch taken. -/
noncomputable def alignRate : ℕ := if Cone.fiberTrivial A then prepRate A else auxRate A

noncomputable def alignConvTime (b : Fin k → ℤ) : ℕ :=
  if Cone.fiberTrivial A then prepConvTime A b else auxConvTime A b

noncomputable def alignScanTime (b : Fin k → ℤ) : ℕ :=
  if Cone.fiberTrivial A then prepScanTime A b else auxScanTime A b

/-- **Exact charge.** Decision cost plus `R` times the replaced scan equals the converter time
plus `R` times the placed-input decision cost of `rewindMainExec`. The conversion is charged
once; the quadratic converter of `OrdinaryMain` does not occur. -/
theorem alignExec_decideCost_eq_add (b : Fin k → ℤ) :
    (alignExec A b).decideCost + alignRate A * alignScanTime A b =
      alignConvTime A b + alignRate A * (rewindMainExec A b).decideCost := by
  cases hc : Cone.fiberTrivial A
  · have := auxScanTime_le A b
    simp only [alignExec_decideCost, alignDecideCost, alignRate, alignScanTime, alignConvTime,
      hc, rewindMainExec_of_nontrivial hc, Bool.false_eq_true, ite_false]
    show _ = _ + _ * Main.auxTime A b
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel this]
  · have := prepScanTime_le A b
    simp only [alignExec_decideCost, alignDecideCost, alignRate, alignScanTime, alignConvTime,
      hc, rewindMainExec_of_trivial hc, rewindFixedExec_decideCost, ite_true]
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel this]

theorem alignExec_decideCost_le_add (b : Fin k → ℤ) :
    (alignExec A b).decideCost ≤
      alignConvTime A b + alignRate A * (rewindMainExec A b).decideCost := by
  have := alignExec_decideCost_eq_add A b
  omega

/-- **Deterministic phase.** For every stream, a fixed bank code (depending only on `A` and the
branch) reads `ordTuple b` on the input head, consumes no random bits, takes exactly
`(alignExec A b).decideCost`, and leaves on the two output heads the configuration of
`rewindMainExec_runs`, with the decision bit in the register. -/
theorem alignExec_runs (b : Fin k → ℤ) (ω : Cost.Stream) :
    (Cone.fiberTrivial A = true →
      ∃ t, MultiTape.Runs (alignPrepProg A) (initial b) ω t 0 (alignExec A b).decideCost ∧
        output t = encode
          ⟨rest (if Partition.partitionBoxes A b ≠ [] then cleanOut A b else Bounded.stdOut A b)
            [], [], decide ((alignExec A b).decision ≠ .empty)⟩) ∧
    (Cone.fiberTrivial A = false →
      ∃ t, MultiTape.Runs (alignAuxProg A) (initial b) ω t 0 (alignExec A b).decideCost ∧
        output t = encode
          ⟨rest ((Main.auxStage A).out (Main.inputTape A b)) [], [],
            decide ((alignExec A b).decision = .infinite)⟩) := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [alignExec_decision, rewindMainExec_of_trivial hc, rewindFixedExec_bit,
      alignExec_decideCost, alignDecideCost, ite_eq_left hc]
    exact alignPrepProg_runs A b ω
  · rw [alignExec_decision, rewindMainExec_of_nontrivial hc, Main.decide_coneExec_decision,
      alignExec_decideCost, alignDecideCost, hc]
    exact alignAuxProg_runs A b ω

/-- Hand-off on a trivial cone with nonempty fiber: the output heads hold
`⟨rest (cleanOut A b) [], [], true⟩`, the start of every slot preparation of `rewindMainExec`;
each slot preparation also runs, lifted, on the same bank without touching the other heads. -/
theorem alignExec_handoff (hc : Cone.fiberTrivial A = true) (b : Fin k → ℤ)
    (hne : Partition.partitionBoxes A b ≠ []) (ω : Cost.Stream) :
    ∃ t, MultiTape.Runs (alignPrepProg A) (initial b) ω t 0 (alignExec A b).decideCost ∧
      output t = encode ⟨rest (cleanOut A b) [], [], true⟩ ∧
      ∀ (idx : Fin (Partition.maxBoxCount A)) (ω' : Cost.Stream),
        Cost.Runs (slotPrepReset A idx).prog ⟨rest (cleanOut A b) [], [], true⟩ ω'
            ⟨rest (cleanOut A b) [], [], false⟩ 0
            ((Bounded.slotPrep A idx).time (cleanOut A b) +
              stageTime (Bounded.WW A) 1 (Bounded.stdOut A b).length) ∧
        MultiTape.Runs (lift (w := Prepare.W A) (compile (slotPrepReset A idx).prog)) t ω'
            (embed (frameOf t) (encode ⟨rest (cleanOut A b) [], [], false⟩)) 0
            (prepRate A * ((Bounded.slotPrep A idx).time (cleanOut A b) +
              stageTime (Bounded.WW A) 1 (Bounded.stdOut A b).length)) := by
  obtain ⟨t, ht, he⟩ := (alignExec_runs A b ω).1 hc
  rw [ite_eq_left hne, alignExec_decision, rewindMainExec_of_trivial hc, rewindFixedExec_bit,
    decide_eq_true hne] at he
  refine ⟨t, ht, he, fun idx ω' => ⟨slotPrepReset_runs A b idx true ω', ?_⟩⟩
  have := lift_simulate (w := Prepare.W A) (frameOf t) (slotPrepReset_runs A b idx true ω')
  rwa [← he, embed_frameOf] at this

/-! ## 6. Classification, law and halting -/

theorem alignExec_classify (b : Fin k → ℤ) :
    ClassifiesAs (fiber A b) (alignExec A b).decision :=
  rewindMainExec_classify A b

theorem alignExec_uniform (b : Fin k → ℤ) (hf : (fiber A b).Finite)
    (hne : (fiber A b).Nonempty) :
    UniformOutput fairBits (alignExec A b).sample (fiber A b) :=
  (fiberStatement_rewindMainExec A).uniform b hf hne

theorem alignExec_halts (b : Fin k → ℤ) (hf : (fiber A b).Finite)
    (hne : (fiber A b).Nonempty) :
    fairBits {ω | (alignExec A b).sample ω = none} = 0 :=
  (fiberStatement_rewindMainExec A).halts b hf hne

theorem alignExec_random_of_ne_finite {b : Fin k → ℤ}
    (h : (alignExec A b).decision ≠ .finite) :
    ∀ ω, (alignExec A b).sample ω = none ∧ (alignExec A b).sampleCost ω = 0 ∧
      (alignExec A b).bitsRead ω = 0 :=
  rewindMainExec_random_of_ne_finite h

/-! ## 7. Linear bounds -/

/-- Constant of the converter bound on the branch taken. -/
noncomputable def alignConvConst : ℕ :=
  if Cone.fiberTrivial A then prepRate A * 11 else auxRate A * (18 + 6 * (Main.padConst A - 2))

theorem alignConvTime_le (b : Fin k → ℤ) : alignConvTime A b ≤ alignConvConst A * inputLen b := by
  unfold alignConvTime alignConvConst
  split_ifs
  · exact (prepConvTime_spec A b).2
  · exact (auxConvTime_spec A b).2

/-- **Linear decision time** from ordinary input, for every fixed matrix. -/
theorem alignExec_decideCost_linear :
    ∃ C : ℕ, ∀ b : Fin k → ℤ, (alignExec A b).decideCost ≤ C * inputLen b := by
  obtain ⟨C₀, hC₀⟩ := rewindMainExec_decideCost_le A
  refine ⟨alignConvConst A + alignRate A * C₀, fun b => ?_⟩
  have h1 := alignExec_decideCost_le_add A b
  have h2 := Nat.mul_le_mul_left (alignRate A) (hC₀ b)
  have h3 := alignConvTime_le A b
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem alignExec_sample_linear :
    ∃ C : ℕ, ∀ b : Fin k → ℤ, (fiber A b).Finite → (fiber A b).Nonempty →
      ∫⁻ ω, (alignExec A b).sampleCost ω ∂fairBits ≤ ((C * inputLen b : ℕ) : ℝ≥0∞) :=
  (fiberStatement_rewindMainExec A).sample_linear

/-- **Main statement** (`FiberStatement`) from ordinary binary input, every fixed integer
matrix, in the independent-head model of the deterministic phase. -/
theorem fiberStatement_alignExec : FiberStatement A (alignExec A) := by
  have hF := fiberStatement_rewindMainExec A
  exact
    { classify := hF.classify
      decide_linear := alignExec_decideCost_linear A
      uniform := hF.uniform
      halts := hF.halts
      sample_linear := hF.sample_linear }

/-- **Expected total time** (conversion, preparation, trials and restoration) `O_A(L)`. -/
theorem alignExec_totalTime_linear :
    ∃ C : ℕ, ∀ b : Fin k → ℤ,
      ∫⁻ ω, Bounded.totalTime (alignExec A b) ω ∂fairBits ≤ ((C * inputLen b : ℕ) : ℝ≥0∞) := by
  obtain ⟨C₀, hC₀⟩ := totalTime_rewindMainExec_linear A
  obtain ⟨C₁, hC₁⟩ := alignExec_decideCost_linear A
  refine ⟨C₀ + C₁, fun b => ?_⟩
  have hd : (alignExec A b).decideCost ≤ (rewindMainExec A b).decideCost + C₁ * inputLen b :=
    (hC₁ b).trans (Nat.le_add_left _ _)
  refine (lintegral_totalTime_le_add (e := rewindMainExec A b) (e' := alignExec A b) rfl hd).trans
    ?_
  refine (add_le_add_left (hC₀ b) _).trans ?_
  rw [← Nat.cast_add, Nat.add_mul]

/-! ## 8. Bundled statement -/

/-- **Main theorem from ordinary binary input in linear time (independent heads).** For
`e := alignExec A b`:
1. the deterministic phase is a fixed bank code per branch on `initial b` (the input head
   holds `ordTuple b`), consuming no random bits, taking exactly `e.decideCost`, and leaving the
   configuration of `rewindMainExec_runs` with the decision bit on the output heads;
2. `e.decideCost + R · T_scan = T_conv + R · T_placed` exactly, and `e.decideCost ≤ C_dec · L`;
3. correct classification; on finite nonempty fibers exact uniformity, almost-sure halting and
   expected sampling cost `≤ C_samp · L`;
4. expected total time `≤ C_time · L`;
5. no random bits or sampling cost when the answer is not finite;
6. decision, output, sampling cost and random bits are those of `rewindMainExec A b`. -/
theorem align_main_theorem :
    ∃ C_dec C_samp C_time : ℕ, ∀ b : Fin k → ℤ,
      let e := alignExec A b
      (∀ ω,
        (Cone.fiberTrivial A = true →
          ∃ t, MultiTape.Runs (alignPrepProg A) (initial b) ω t 0 e.decideCost ∧
            output t = encode
              ⟨rest (if Partition.partitionBoxes A b ≠ [] then cleanOut A b
                else Bounded.stdOut A b) [], [], decide (e.decision ≠ .empty)⟩) ∧
        (Cone.fiberTrivial A = false →
          ∃ t, MultiTape.Runs (alignAuxProg A) (initial b) ω t 0 e.decideCost ∧
            output t = encode
              ⟨rest ((Main.auxStage A).out (Main.inputTape A b)) [], [],
                decide (e.decision = .infinite)⟩)) ∧
      e.decideCost + alignRate A * alignScanTime A b =
        alignConvTime A b + alignRate A * (rewindMainExec A b).decideCost ∧
      e.decideCost ≤ C_dec * inputLen b ∧
      ClassifiesAs (fiber A b) e.decision ∧
      ((fiber A b).Finite → (fiber A b).Nonempty →
        UniformOutput fairBits e.sample (fiber A b) ∧
          fairBits {ω | e.sample ω = none} = 0 ∧
          ∫⁻ ω, e.sampleCost ω ∂fairBits ≤ ((C_samp * inputLen b : ℕ) : ℝ≥0∞)) ∧
      ∫⁻ ω, Bounded.totalTime e ω ∂fairBits ≤ ((C_time * inputLen b : ℕ) : ℝ≥0∞) ∧
      (e.decision ≠ .finite → ∀ ω, e.sample ω = none ∧ e.sampleCost ω = 0 ∧ e.bitsRead ω = 0) ∧
      e.decision = (rewindMainExec A b).decision ∧ e.sample = (rewindMainExec A b).sample ∧
      e.sampleCost = (rewindMainExec A b).sampleCost ∧
      e.bitsRead = (rewindMainExec A b).bitsRead := by
  obtain ⟨C_dec, hD⟩ := alignExec_decideCost_linear A
  obtain ⟨C_samp, hS⟩ := alignExec_sample_linear A
  obtain ⟨C_time, hT⟩ := alignExec_totalTime_linear A
  refine ⟨C_dec, C_samp, C_time, fun b => ?_⟩
  exact ⟨fun ω => alignExec_runs A b ω, alignExec_decideCost_eq_add A b, hD b,
    alignExec_classify A b,
    fun hf hne => ⟨alignExec_uniform A b hf hne, alignExec_halts A b hf hne, hS b hf hne⟩,
    hT b, fun h => alignExec_random_of_ne_finite A h, rfl, rfl, rfl, rfl⟩

/-! ## 9. Boundary examples -/

section Examples

/-- Nontrivial cone (`x₁ - x₂ = 0`): `.infinite`, no random bits, linear statement. -/
example :
    (alignExec !![(1 : ℤ), -1] ![0]).decision = .infinite ∧
      (∀ ω, (alignExec !![(1 : ℤ), -1] ![0]).bitsRead ω = 0) ∧
      FiberStatement !![(1 : ℤ), -1] (alignExec !![(1 : ℤ), -1]) := by
  have hc : Cone.fiberTrivial !![(1 : ℤ), -1] = false := by decide +kernel
  have hinf : (fiber !![(1 : ℤ), -1] ![0]).Infinite :=
    (Cone.fiber_infinite_iff ⟨0, by simp [mem_fiber]⟩).2 hc
  have hd := (alignExec_classify !![(1 : ℤ), -1] ![0]).unique (c' := .infinite) hinf
  exact ⟨hd, fun ω =>
    (alignExec_random_of_ne_finite (A := !![(1 : ℤ), -1]) (by rw [hd]; decide) ω).2.2,
    fiberStatement_alignExec _⟩

/-- Trivial cone, empty (`x₁ + x₂ = -1`): output heads hold `stdOut` with register `false`. -/
example (ω : Cost.Stream) :
    (alignExec !![(1 : ℤ), 1] ![-1]).decision = .empty ∧
      ∃ t, MultiTape.Runs (alignPrepProg !![(1 : ℤ), 1]) (initial ![-1]) ω t 0
          (alignExec !![(1 : ℤ), 1] ![-1]).decideCost ∧
        output t = encode ⟨rest (Bounded.stdOut !![(1 : ℤ), 1] ![-1]) [], [], false⟩ := by
  have hc : Cone.fiberTrivial !![(1 : ℤ), 1] = true := by decide +kernel
  have hemp : fiber !![(1 : ℤ), 1] ![-1] = ∅ := by
    ext x
    simp only [mem_fiber, Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 := congrFun h 0
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h0
    omega
  have hd : (alignExec !![(1 : ℤ), 1] ![-1]).decision = .empty :=
    (alignExec_classify !![(1 : ℤ), 1] ![-1]).unique (c' := .empty) hemp
  have hb : Bornology.IsBounded (relax !![(1 : ℤ), 1] ![-1]) := Cone.isBounded_relax hc
  have hnil : Partition.partitionBoxes !![(1 : ℤ), 1] ![-1] = [] :=
    (Partition.partitionBoxes_eq_nil_iff hb).1 hemp
  obtain ⟨t, ht, he⟩ := (alignExec_runs !![(1 : ℤ), 1] ![-1] ω).1 hc
  rw [hd, hnil] at he
  simp only [ne_eq, not_true_eq_false, ite_false, decide_false] at he
  exact ⟨hd, t, ht, by simpa using he⟩

/-- Zero rows: the input head starts empty (`L = 1`) and the statement still applies. -/
example (A : Matrix (Fin 0) (Fin 2) ℤ) :
    ordTuple (Fin.elim0 : Fin 0 → ℤ) = [] ∧ FiberStatement A (alignExec A) :=
  ⟨rfl, fiberStatement_alignExec A⟩

end Examples

end LinearFiber.AlignmentBounds
