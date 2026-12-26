module

public import LinearFiber.EffectiveTables
public import LinearFiber.Main

/-!
# The nonempty bit from the generated tables, and the three-way classification

`Generation.program G` of `EffectiveTables` emits, from the prepared tape of `G`, a word
`message G b` that the fixed tables `Generation.tables G` decode into the list of
`(program, padding)` rows. Under a bounded relaxation this list is a permutation of the rows
of the prepared boxes, and those boxes represent the fiber and all have a valid tuple.

* `hasRow G b` is the bit "the decoded list is nonempty". `hasRow_iff`: with a bounded
  relaxation, `hasRow G b = true ↔ (fiber G b).Nonempty`.
* `classify`: a trivial cone uses `G = A` (true means finite), a nontrivial one the
  auxiliary bounded system `Main.auxMat A`, `Main.auxRhs b (Main.pow2Bound A b)`
  (true means infinite). `classify_spec` proves `ClassifiesAs (fiber A b) (classify A b)`.
* `decideProg G` runs the same reads as `Generation.program G` but keeps the read bits in the
  finite control and, at each leaf, sets the register to the constant `rowBit` of that leaf
  (`decideEmit`). It depends on `G` alone. `decideProg_runs`: from the prepared tape with empty
  right stack, any register and any stream, it keeps the tape, uses no random bits and leaves
  `hasRow G b` in the register, in time `decideTime G b ≤ (linearFactor G + 3) * inputLen b`.
* `PreparedDecision` names the interface for the preparation stage: a decision from the prepared
  state. `trivial_decision` and `cone_decision` give it with the classification and the linear
  bound (for the auxiliary system, in the length of the original right-hand side).
* `handoff` resets the register and enters `Execution.sampler` of `EffectiveTables` on the
  success side, and stops on the empty side.

The time from the ordinary input (the preparation of the tape) is not part of these theorems.
-/

@[expose] public section

open Matrix

namespace LinearFiber.EffectiveDecision
open Cost Arithmetic EffectiveTables Selection Generation Fair Fair.Tape FairIntegration
  EarlyControl.Directory

variable {k m : ℕ}

/-! ## 1. The nonempty bit under a bounded relaxation -/

/-- The bit of a decoded word: the decoded row list is nonempty. -/
def rowBit (T : Tables) (xs : List Bool) : Bool := !(decode T xs).isEmpty

/-- The bit of the generated tables at a right-hand side. -/
def hasRow (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) : Bool :=
  rowBit (tables G) (message G b)

/-- A box with a valid tuple has a residue key. -/
theorem keys_nonempty {P : AffineBox m} (h : 0 < P.toBox.validCount) :
    (Normalize.keys P).Nonempty := by
  obtain ⟨y, hy⟩ := Finset.card_pos.1 h
  obtain ⟨hw, hr, -⟩ := Residue.mem_validTuples_iff.1 hy
  exact ⟨fun j => y j % P.den, Finset.mem_filter.2
    ⟨hr, fun j => (Nat.mod_le _ _).trans_lt (hw j)⟩⟩

theorem pairsOf_eq_nil {Xs : List (FairBox m)}
    (hr : Box.Retained ((Xs.map FairBox.affine).map AffineBox.toBox)) :
    pairsOf Xs = [] ↔ Xs = [] := by
  constructor
  · intro h
    cases Xs with
    | nil => rfl
    | cons X Xs =>
      exfalso
      obtain ⟨r, hr'⟩ := keys_nonempty (hr X.affine.toBox (by simp))
      have h' : (Normalize.keys X.affine).attach.toList.map
          (fun κ => (⟨X, κ⟩ : Pair m)) = [] := by
        simp only [pairsOf, List.flatMap_cons, List.append_eq_nil_iff] at h
        exact h.1
      have hm : (⟨X, ⟨r, hr'⟩⟩ : Pair m) ∈ (Normalize.keys X.affine).attach.toList.map
          (fun κ => (⟨X, κ⟩ : Pair m)) :=
        List.mem_map.2 ⟨⟨r, hr'⟩, by simp, rfl⟩
      rw [h'] at hm
      simp at hm
  · rintro rfl
    rfl

/-- With a bounded relaxation, the decoded list is nonempty exactly when the fiber is. -/
theorem hasRow_iff (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)
    (hb : Bornology.IsBounded (relax G b)) : hasRow G b = true ↔ (fiber G b).Nonempty := by
  obtain ⟨-, -, Xs, -, hrep, hret, hp⟩ := program_spec G b hb []
  have e1 : hasRow G b = true ↔ pairsOf Xs ≠ [] := by
    rw [hasRow, rowBit, Bool.not_eq_true', List.isEmpty_eq_false_iff, Ne,
      ← List.length_eq_zero_iff, hp.length_eq, List.length_map, List.length_eq_zero_iff]
  rw [e1, Ne, pairsOf_eq_nil hret, Set.nonempty_iff_ne_empty, Ne, hrep.eq_empty_iff hret,
    List.map_eq_nil_iff, List.map_eq_nil_iff]

/-! ## 2. The three-way classification -/

/-- The answer from the cone flag and the nonempty bit. -/
def classOfBit (triv bit : Bool) : FiberClass :=
  if bit then (if triv then .finite else .infinite) else .empty

/-- The bit that the decision computes: the original system for a trivial cone, the auxiliary
bounded system otherwise. -/
def decisionBit (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) : Bool :=
  if Cone.fiberTrivial A then hasRow A b
  else hasRow (Main.auxMat A) (Main.auxRhs b (Main.pow2Bound A b))

def classify (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) : FiberClass :=
  classOfBit (Cone.fiberTrivial A) (decisionBit A b)

theorem decisionBit_iff (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) :
    decisionBit A b = true ↔ (fiber A b).Nonempty := by
  unfold decisionBit
  split
  next hc => exact hasRow_iff A b (Cone.isBounded_relax hc)
  next =>
    rw [hasRow_iff _ _ (Main.isBounded_relax_auxMat A b _)]
    exact Main.auxFiber_nonempty_iff (Main.witnessBound_le_pow2Bound A b)

/-- The answer is correct; in particular an empty fiber is never classified as infinite. -/
theorem classOfBit_spec (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) {bit : Bool}
    (h : bit = true ↔ (fiber A b).Nonempty) :
    ClassifiesAs (fiber A b) (classOfBit (Cone.fiberTrivial A) bit) := by
  unfold classOfBit
  cases bit with
  | false =>
    exact Set.not_nonempty_iff_eq_empty.1 fun hn => Bool.false_ne_true (h.2 hn)
  | true =>
    have hn := h.1 rfl
    cases hc : Cone.fiberTrivial A with
    | true => exact ⟨Cone.fiber_finite hc, hn⟩
    | false => exact (Cone.fiber_infinite_iff hn).2 hc

theorem classify_spec (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) :
    ClassifiesAs (fiber A b) (classify A b) :=
  classOfBit_spec A b (decisionBit_iff A b)

/-! ## 3. The executed bit -/

/-- Run the reads, keep the read bits in the finite control, and set the register to the constant
`f xs` at the leaf of the read word `xs`. Only the fixed list of reads and `f` enter the code. -/
def decideEmit : List Prog → (List Bool → Bool) → Prog
  | [], f => setBit (f [])
  | p :: ps, f => .seq p (.branch (decideEmit ps fun l => f (true :: l))
      (decideEmit ps fun l => f (false :: l)))

theorem decideEmit_runs (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) (E : List Bool)
    {ps : List Prog} {xs : List Bool} (h : List.Forall₂ (readsBit G b) ps xs)
    (f : List Bool → Bool) (bit : Bool) (v : Stream) :
    Runs (decideEmit ps f) ⟨rest (output G b) E, [], bit⟩ v ⟨rest (output G b) E, [], f xs⟩ 0
      (ps.length * (readTime G (extra G) (output G b).length + 1) + 3) := by
  induction h generalizing f bit v with
  | nil =>
    obtain ⟨t, ht, r⟩ := reach_setBit (f []) (rest (output G b) E) [] bit v
    subst ht
    simpa [decideEmit] using r
  | @cons p x ps xs h _ ih =>
    have q := h E bit v
    have r := ih (fun l => f (x :: l)) x (shiftBits 0 v)
    let T := readTime G (extra G) (output G b).length
    rw [decideEmit, List.length_cons, Nat.succ_mul, show
      ps.length * (T + 1) + (T + 1) + 3 = T + (ps.length * (T + 1) + 3 + 1) by omega]
    cases x <;> exact Runs.seq q (.branch r)

/-- The decision program of `G`: no right-hand side enters its code. -/
def decideProg (G : Matrix (Fin k) (Fin m) ℤ) : Prog := decideEmit (passes G) (rowBit (tables G))

def decideTime (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) : ℕ :=
  (passes G).length * (readTime G (extra G) (output G b).length + 1) + 3

/-- From the prepared tape (any suffix `E` of the left stack, empty right stack, any register,
any stream) the program keeps the tape, draws no bit and leaves `hasRow G b`. No assumption on
`b`; the meaning of the bit needs a bounded relaxation (`hasRow_iff`). -/
theorem decideProg_runs (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) (E : List Bool)
    (bit : Bool) (v : Stream) :
    Runs (decideProg G) ⟨rest (output G b) E, [], bit⟩ v
      ⟨rest (output G b) E, [], hasRow G b⟩ 0 (decideTime G b) := by
  have h := reads_all G b
  have r := decideEmit_runs G b E h (rowBit (tables G)) bit v
  exact r

/-! ## 4. Time -/

theorem decideTime_le_time (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) :
    decideTime G b ≤ time G b + 3 := by
  unfold decideTime time
  have : (passes G).length * (readTime G (extra G) (output G b).length + 1) ≤
      (passes G).length * (readTime G (extra G) (output G b).length + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- The number of reads depends on `G` only; each read is linear in the prepared tape, whose
length is `inputLen b` plus a constant of `G`. -/
theorem decideTime_le (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) :
    decideTime G b ≤ (linearFactor G + 3) * inputLen b := by
  have h1 := decideTime_le_time G b
  have h2 := time_le G b
  have h3 := one_le_inputLen b
  rw [Nat.add_mul]
  omega

/-! ## 5. The interface: decision from the prepared state -/

/-- `p` decides from the prepared state of `G`: from the prepared tape of `b` (any suffix `E`
below it), empty right stack, any register and stream, it stops in `T b` steps with the same
stacks, no random bit, and the register `bit b`. The preparation of the tape from the ordinary
input is a separate stage. -/
def PreparedDecision (G : Matrix (Fin k) (Fin m) ℤ) (p : Prog) (T : (Fin k → ℤ) → ℕ)
    (bit : (Fin k → ℤ) → Bool) : Prop :=
  ∀ b E bit₀ (v : Stream),
    Runs p ⟨rest (output G b) E, [], bit₀⟩ v ⟨rest (output G b) E, [], bit b⟩ 0 (T b)

theorem preparedDecision (G : Matrix (Fin k) (Fin m) ℤ) :
    PreparedDecision G (decideProg G) (decideTime G) (hasRow G) :=
  fun b E bit₀ v => decideProg_runs G b E bit₀ v

/-- Trivial cone: the program of `A` itself decides, true means finite, in linear time. -/
theorem trivial_decision (A : Matrix (Fin k) (Fin m) ℤ) (hc : Cone.fiberTrivial A = true) :
    PreparedDecision A (decideProg A) (decideTime A) (hasRow A) ∧
    (∀ b, decideTime A b ≤ (linearFactor A + 3) * inputLen b) ∧
    ∀ b, ClassifiesAs (fiber A b) (classOfBit true (hasRow A b)) ∧
      classify A b = classOfBit true (hasRow A b) := by
  refine ⟨preparedDecision A, decideTime_le A, fun b => ?_⟩
  have e : classify A b = classOfBit true (hasRow A b) := by
    rw [classify, decisionBit, hc]
    rfl
  exact ⟨e ▸ classify_spec A b, e⟩

/-- The auxiliary right-hand side used for a nontrivial cone. -/
def auxInput (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) : Fin (k + m) → ℤ :=
  Main.auxRhs b (Main.pow2Bound A b)

/-- The linear factor in the length of the original right-hand side. -/
def coneFactor (A : Matrix (Fin k) (Fin m) ℤ) : ℕ :=
  (linearFactor (Main.auxMat A) + 3) * (1 + m * (2 + (Witness.witnessConst A).size))

theorem inputLen_auxInput_le (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) :
    inputLen (auxInput A b) ≤ (1 + m * (2 + (Witness.witnessConst A).size)) * inputLen b := by
  rw [auxInput, Main.inputLen_auxRhs_pow2Bound]
  have h := one_le_inputLen b
  have : m * (1 + (Witness.witnessConst A).size + inputLen b) ≤
      m * ((2 + (Witness.witnessConst A).size) * inputLen b) := by
    apply Nat.mul_le_mul_left
    nlinarith
  rw [Nat.add_mul, one_mul, Nat.mul_assoc]
  omega

/-- Nontrivial cone: the program of the auxiliary matrix decides from the prepared tape of the
auxiliary right-hand side, true means infinite, false means empty, and the time is linear in the
length of the original right-hand side. -/
theorem cone_decision (A : Matrix (Fin k) (Fin m) ℤ) (hc : Cone.fiberTrivial A = false) :
    PreparedDecision (Main.auxMat A) (decideProg (Main.auxMat A))
      (decideTime (Main.auxMat A)) (hasRow (Main.auxMat A)) ∧
    (∀ b, decideTime (Main.auxMat A) (auxInput A b) ≤ coneFactor A * inputLen b) ∧
    ∀ b, ClassifiesAs (fiber A b) (classOfBit false (hasRow (Main.auxMat A) (auxInput A b))) ∧
      classify A b = classOfBit false (hasRow (Main.auxMat A) (auxInput A b)) := by
  refine ⟨preparedDecision _, fun b => ?_, fun b => ?_⟩
  · refine (decideTime_le _ _).trans ?_
    rw [coneFactor, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (inputLen_auxInput_le A b)
  · have e : classify A b = classOfBit false (hasRow (Main.auxMat A) (auxInput A b)) := by
      rw [classify, decisionBit, hc]
      rfl
    exact ⟨e ▸ classify_spec A b, e⟩

/-! ## 6. Handing the success side to the sampler of `EffectiveTables` -/

/-- Decide; on the success side reset the register to `false` (the start register of
`Execution.initial`) and run `Execution.sampler`; on the empty side stop. -/
def handoff (G : Matrix (Fin k) (Fin m) ℤ) : Prog :=
  .seq (decideProg G) (.branch (.seq (setBit false) (Execution.sampler G)) .skip)

theorem shift_zero (v : Stream) : shiftBits 0 v = v := by
  funext i
  simp [shiftBits]

/-- Empty side: the tape is kept and the register is `false`, without random bits. -/
theorem handoff_empty (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) (h : hasRow G b = false)
    (bit : Bool) (v : Stream) :
    Runs (handoff G) ⟨Execution.left G b, [], bit⟩ v ⟨Execution.left G b, [], false⟩ 0
      (decideTime G b + 1) := by
  have r := decideProg_runs G b [] bit v
  rw [h] at r
  exact Runs.seq r (.branch .skip)

/-- Success side: every run of the sampler from `Execution.initial G b` is a run of `handoff`
with the same output tape and random bits, and four more steps. -/
theorem handoff_sample (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ) (h : hasRow G b = true)
    (bit : Bool) {v : Stream} {t : Tape} {n c : ℕ}
    (r : Runs (Execution.sampler G) (Execution.initial G b) v t n c) :
    Runs (handoff G) ⟨Execution.left G b, [], bit⟩ v t n (decideTime G b + (3 + c + 1)) := by
  have d := decideProg_runs G b [] bit v
  rw [h] at d
  obtain ⟨s, hs, q⟩ := reach_setBit false (Execution.left G b) [] true (shiftBits 0 v)
  subst hs
  have r' : Runs (Execution.sampler G) ⟨Execution.left G b, [], false⟩ (shiftBits 0 (shiftBits 0 v))
      t n c := by
    rw [shift_zero, shift_zero]
    exact r
  have hb : Runs (.branch (.seq (setBit false) (Execution.sampler G)) .skip)
      ⟨Execution.left G b, [], true⟩ (shiftBits 0 v) t (0 + n) (3 + c + 1) :=
    .branch (Runs.seq q r')
  have := Runs.seq d hb
  show Runs _ ⟨rest (output G b) [], [], bit⟩ _ _ _ _
  simpa [handoff] using this

/-! ## 7. Checks on small systems (semantics of `classify`) -/

theorem classify_eq {A : Matrix (Fin k) (Fin m) ℤ} {b : Fin k → ℤ} {c : FiberClass}
    (h : ClassifiesAs (fiber A b) c) : classify A b = c :=
  (classify_spec A b).eq_classOf.trans h.eq_classOf.symm

/-- `2 x = 1`: empty (trivial cone, the bit of `A` itself). -/
theorem check_odd : classify !![(2 : ℤ)] ![1] = .empty := by
  refine classify_eq (Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_)
  have := congrFun hx 0
  simp [mulVec, dotProduct] at this
  omega

/-- `2 x = 4`: the single point `x = 2`, finite. -/
theorem check_even : classify !![(2 : ℤ)] ![4] = .finite := by
  refine classify_eq ⟨(Set.finite_singleton (fun _ => 2 : Fin 1 → ℕ)).subset fun x hx => ?_,
    ⟨fun _ => 2, by funext i; fin_cases i; simp [mulVec, dotProduct]⟩⟩
  have := congrFun hx 0
  simp [mulVec, dotProduct] at this
  funext i
  fin_cases i
  simp
  omega

/-- `x₀ - x₁ = 0`: the diagonal, infinite. -/
theorem check_diagonal : classify !![(1 : ℤ), -1] ![0] = .infinite := by
  refine classify_eq (Set.infinite_of_injective_forall_mem
    (f := fun t : ℕ => (fun _ => t : Fin 2 → ℕ)) (fun s t h => congrFun h 0) fun t => ?_)
  funext i
  fin_cases i
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- No columns: the empty sum is `0`, so a nonzero right-hand side gives an empty fiber. -/
theorem check_no_columns : classify (0 : Matrix (Fin 1) (Fin 0) ℤ) ![1] = .empty := by
  refine classify_eq (Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_)
  have := congrFun hx 0
  simp at this

/-- No columns, zero right-hand side: the single empty tuple. -/
theorem check_no_columns_zero : classify (0 : Matrix (Fin 1) (Fin 0) ℤ) ![0] = .finite := by
  refine classify_eq ⟨Set.toFinite _, ⟨Fin.elim0, ?_⟩⟩
  funext i
  fin_cases i
  simp

/-- `2 x₀ - 2 x₁ = 1`: the cone is nontrivial (the diagonal solves the homogeneous system), the
decision goes through the auxiliary system, its bit is false and the answer is empty, not
infinite. -/
theorem check_cone_empty :
    Cone.fiberTrivial !![(2 : ℤ), -2] = false ∧
    hasRow (Main.auxMat !![(2 : ℤ), -2]) (auxInput !![(2 : ℤ), -2] ![1]) = false ∧
    classify !![(2 : ℤ), -2] ![1] = .empty := by
  have hinf : (fiber !![(2 : ℤ), -2] ![0]).Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun t : ℕ => (fun _ => t : Fin 2 → ℕ)) (fun s t h => congrFun h 0) fun t => ?_
    funext i
    fin_cases i
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hc : Cone.fiberTrivial !![(2 : ℤ), -2] = false :=
    (Cone.fiber_infinite_iff hinf.nonempty).1 hinf
  have he : classify !![(2 : ℤ), -2] ![1] = .empty := by
    refine classify_eq (Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_)
    have := congrFun hx 0
    simp [mulVec, dotProduct, Fin.sum_univ_two] at this
    omega
  refine ⟨hc, ?_, he⟩
  have e := ((cone_decision _ hc).2.2 ![1]).2
  rw [he] at e
  cases h : hasRow (Main.auxMat !![(2 : ℤ), -2]) (auxInput !![(2 : ℤ), -2] ![1]) with
  | false => rfl
  | true => rw [h, classOfBit] at e; simp at e

end LinearFiber.EffectiveDecision
