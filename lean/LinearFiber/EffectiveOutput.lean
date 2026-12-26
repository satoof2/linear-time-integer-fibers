module

public import LinearFiber.EffectiveTables
public import LinearFiber.BinaryOutput
import Mathlib.Tactic

/-!
# Writing the generated sample in ordinary binary

The generated sampler `EffectiveTables.Execution.sampler G = restartProg (attempt G)` runs from
`Execution.initial G b`. This file appends the ordinary code of its result to an output tape.

* `tracks G`: the output coordinates `Execution.outTrack G i` of the generated tape, each read as
  a nonnegative value. `outBits_result`: for any cells, the frames written are
  `ordTuple (fun i => (Execution.result G ⟨rest cs [], [], true⟩ i : ℤ))`; with `m = 0` the empty
  word (`outBits_zero`).
* Shape of a successful final tape. `prepared_cells`: a box of a prepared tape has the width of
  the generated tape, so marked cells of the box are marked cells of `tapeWidth G`.
  `attempt_shape` strengthens `Execution.attempt_data` (accepted branch: `FairBox.marked_prog_out`
  and the width from `PreparedTape`), `simulation_shape` strengthens `Execution.simulation_data`.
  `final_shape`: every halting run of the sampler ends in `⟨rest cs [], [], true⟩` for marked
  `cs`, through the first success of `restartProg_runs_of_attempt` and uniqueness of runs.
* `write G = emitAll (tracks G)`: `write_exec` appends `word x` (reversed) to the output head,
  keeps the cells, the right stack and the register, draws no bit. `sample G` runs the compiled
  sampler on the same heads, then `write G`. `sample_exec`: from any halting run of the sampler,
  same stream, same bits, local time `c + allTicks (tracks G) cs`. `sample_unique`: every run of
  `sample G` on that stream is this one. `sample_law`: the written word has the uniform law on
  the fiber.
* Cost. `allTicks_bound`, `space_bound`, `sample_time`: the local time of `sample G` is at most
  `outFactor G * (inputLen b + c)`, with `outFactor G` determined by `G`.

The times are local steps of `BinaryOutput.Bk` (`MultiTape.Exec` indices). A step of the bit
machine is one local step of `liftC (compile p)`. Converting to bit operations multiplies by the
rate of the final bank once (`rate Bk 1 = 101` here).
-/

@[expose] public section

namespace LinearFiber.EffectiveOutput
open Arithmetic Arithmetic.Transducer Cost TrialCost Fair Fair.Tape FairIntegration FairReset
open EarlyControl LeftDecode Prepare Padding
open EffectiveTables EffectiveTables.Selection EffectiveTables.Packing
open BinaryOutput InputEncoding
variable {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)

/-! ## 1. The output coordinates -/

/-- The output tracks of the generated tape, in order, as nonnegative values. -/
def tracks : List (Spec (tapeWidth G)) :=
  List.ofFn fun i => ⟨Execution.outTrack G i, Execution.outTrack G i, false⟩

theorem length_tracks : (tracks G).length = m := List.length_ofFn

theorem result_rest (cs : List (Cell (tapeWidth G))) (bit : Bool) :
    Execution.result G ⟨rest cs [], [], bit⟩ =
      fun i => (num (Execution.outTrack G i) cs).toNat := by
  funext i
  simp [Execution.result, outDecode, leftCells_rest (Nat.pos_of_neZero (tapeWidth G))]

/-- The ordinary code of a tuple of naturals. -/
def word (x : Fin m → ℕ) : List Bool := ordTuple fun i => (x i : ℤ)

theorem word_injective : Function.Injective (word (m := m)) := by
  intro x y h
  have h' := ordTuple_injective h
  funext i
  exact_mod_cast congrFun h' i

theorem outBits_result (cs : List (Cell (tapeWidth G))) :
    outBits (tracks G) cs = word (Execution.result G ⟨rest cs [], [], true⟩) := by
  rw [tracks, outBits_ofFn, result_rest, word]
  simp [val]

theorem outBits_zero (G : Matrix (Fin k) (Fin 0) ℤ) (cs : List (Cell (tapeWidth G))) :
    outBits (tracks G) cs = [] := by
  rw [outBits_result]
  rfl

/-! ## 2. Shape of a successful final tape -/

/-- A box of a prepared tape has the width of the generated tape. -/
theorem prepared_cells {cs₀ : List (Cell (tapeWidth G))} {Xs : List (FairBox m)}
    (h : PreparedTape G cs₀ Xs) {X : FairBox m} (hx : X ∈ Xs) (l : List (Cell X.w))
    (hl : Marked l) : ∃ r : List (Cell (tapeWidth G)), Marked r ∧ rest l [] = rest r [] := by
  have pre : ∃ e ∈ Active G cs₀, Output.Prepared cs₀ e X := by
    change List.Forall₂ _ (Active G cs₀) Xs at h
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    have hi : i.val < (Active G cs₀).length := h.length_eq.symm ▸ i.isLt
    exact ⟨_, List.get_mem _ ⟨i.val, hi⟩, h.get hi i.isLt⟩
  obtain ⟨e, -, B, enc, fit, _, _, rfl⟩ := pre
  exact ⟨l, hl, rfl⟩

open Execution in
/-- `Execution.attempt_data` with the shape of the accepting final tape. -/
theorem attempt_shape (hb : Bornology.IsBounded (relax G b)) :
    ∃ (Xs : List (FairBox m)) (ps : List (Pair m)),
      PreparedTape G (Generation.output G b) Xs ∧ Xs.map FairBox.affine = Generation.boxes G b ∧
      Box.Represents ((Xs.map FairBox.affine).map AffineBox.toBox) (fiber G b) ∧
      ps.Perm (pairsOf Xs) ∧
      (∀ ω, Generation.time G b + (3 * (Generation.passes G).length + overhead ps ω) ≤
        (Generation.linearFactor G + fixedCost G) * inputLen b) ∧
      ∀ ω bit, ∃ u : Tape, u.right = [] ∧ (u.bit = false → u = ⟨left G b, [], false⟩) ∧
        (u.bit = true → ∃ cs : List (Cell (tapeWidth G)), Marked cs ∧
          u = ⟨rest cs [], [], true⟩) ∧
        (resetT ps).result ω = (if u.bit then some (result G u) else none) ∧
        Runs (attempt G) ⟨left G b, [], bit⟩ ω u ((resetT ps).used ω)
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
  have r : RReach (table G (Generation.message G b)) (left G b) [] ω
      (EndState (left G b) ps [] ω) ((resetT ps).used ω)
      ((resetT ps).cost ω + overhead ps ω) := by
    rw [table, eq]
    exact control_runs _ ps [] (fun p h => ⟨(ok p h).1, (ok p h).2.1 []⟩) ω
  have a := rreach_decodeR (f := table G) (Generation.message G b) r
  rw [List.append_nil] at a
  obtain ⟨⟨l, r', z⟩, ⟨el, er⟩, h⟩ := place bit ω
  dsimp only at el er
  subst l r'
  obtain ⟨u, hu, g⟩ := a z
  have done : u.right = [] ∧ (u.bit = false → u = ⟨left G b, [], false⟩) ∧
      (u.bit = true → ∃ cs : List (Cell (tapeWidth G)), Marked cs ∧
        u = ⟨rest cs [], [], true⟩) ∧
      (resetT ps).result ω = (if u.bit then some (result G u) else none) := by
    unfold EndState at hu
    cases he : (resetT ps).result ω <;> rw [he] at hu
    · change u = _ at hu
      subst u
      exact ⟨rfl, fun _ => rfl, fun h => (by cases h), rfl⟩
    · obtain ⟨p, hp, _, rfl, rfl⟩ := hu
      have mem := perm.mem_iff.mp (List.mem_of_getElem? hp)
      obtain ⟨cs, hm, e⟩ := prepared_cells G ht (mem_pairsOf mem) _
        (FairBox.marked_prog_out p.1 p.2 (bstream ps p ω))
      exact ⟨rfl, by simp, fun _ => ⟨cs, hm, by rw [e]⟩,
        congrArg some ((ok p (List.mem_of_getElem? hp)).2.2 _).symm⟩
  refine ⟨u, done.1, done.2.1, done.2.2.1, done.2.2.2, ?_⟩
  rw [attempt, (Generation.reads_all G b).length_eq]
  simpa [left] using Runs.seq h (by rw [shiftBits_zero_eq]; exact g :
    Runs (decodeR (Generation.message G b).length (table G)) _ (shiftBits 0 ω) u
      ((resetT ps).used ω)
      (3 * (Generation.message G b).length + ((resetT ps).cost ω + overhead ps ω)))

open UnaryModel DecodedRestart Execution

/-- `Execution.simulation_data` with the shape of every accepting final tape. -/
theorem simulation_shape (hf : (fiber G b).Finite) (hn : (fiber G b).Nonempty) :
    ∃ (ps : List (Pair m)) (a : Attempt (attempt G) (initial G b)),
      Box.Represents ((rowsOf ps).map RowBox.box) (fiber G b) ∧
      Decodes a (resetT ps) (result G) ∧
      (∀ v, (a.final v).right = []) ∧
      (∀ v, a.time v ≤ 1 * (resetT ps).cost v + budget G b) ∧
      ∀ v, (a.final v).bit = true → ∃ cs : List (Cell (tapeWidth G)), Marked cs ∧
        a.final v = ⟨rest cs [], [], true⟩ := by
  have hc : Cone.fiberTrivial G = true := by
    cases h : Cone.fiberTrivial G
    · exact absurd hf ((Cone.fiber_infinite_iff hn).2 h)
    · rfl
  obtain ⟨Xs, ps, _, _, hr, hp, bound, run⟩ := attempt_shape G b (Cone.isBounded_relax hc)
  choose final prop using fun v => run v false
  let a : Attempt (attempt G) (initial G b) := {
    final := final
    used := (resetT ps).used
    time := fun v => Generation.time G b + (3 * (Generation.passes G).length +
      ((resetT ps).cost v + overhead ps v))
    runs := fun v => (prop v).2.2.2.2
    restore := fun v => (prop v).2.1 }
  refine ⟨ps, a, represents G b hr hp, ⟨fun v => (prop v).2.2.2.1, fun _ => rfl⟩,
    fun v => (prop v).1, ?_, fun v => (prop v).2.2.1⟩
  intro v
  dsimp only [a, budget]
  have := bound v
  omega

/-- **Shape of a halting run.** Every halting run of the generated sampler ends with marked cells
of the generated width at rest, an empty right stack and the register set. -/
theorem final_shape (hf : (fiber G b).Finite) (hn : (fiber G b).Nonempty)
    {ω : Stream} {t : Tape} {n c : ℕ} (hr : Runs (sampler G) (initial G b) ω t n c) :
    ∃ cs : List (Cell (tapeWidth G)), Marked cs ∧ t = ⟨rest cs [], [], true⟩ ∧
      (rest cs []).length ≤ (left G b).length + c := by
  classical
  obtain ⟨ps, a, -, dec, right, -, shape⟩ := simulation_shape G b hf hn
  have hex : ∃ j, ¬ (resetT ps).Fails ω j := by
    by_contra hall
    push Not at hall
    exact restartProg_not_runs_of_forall_fails a rfl ω
      (fun j => (dec.fails_iff ω j).1 (hall j)) hr
  set j := Nat.find hex
  have hs : ¬ (resetT ps).Fails ω j := Nat.find_spec hex
  have hfl : ∀ i < j, (resetT ps).Fails ω i := fun i hi => not_not.mp (Nat.find_min hex hi)
  have hb := dec.bit_succ hs
  have run := restartProg_runs_of_attempt a rfl right j ω (dec.bit_fail hfl) hb
  obtain ⟨e, -, -⟩ := run.unique hr
  obtain ⟨cs, hm, ec⟩ := shape _ hb
  have ht : t = ⟨rest cs [], [], true⟩ := e.trans ec
  refine ⟨cs, hm, ht, ?_⟩
  have := hr.space_le
  rw [ht] at this
  simpa [Tape.space, initial] using this

/-! ## 3. Writing on the output head -/

/-- The prepared heads: left stack `l`, the other tapes clear, the output tape `o` before the
head. -/
def state (q : Ctl) (l o : List Bool) : St :=
  mk q ⟨l, []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨o, []⟩

/-- The output head. -/
def outHead (s : St) : MultiTape.Head := s.2.2.2.2

/-- Write the result of the generated tape. -/
def write : Prg := emitAll (tracks G)

/-- **Writing alone.** From marked cells at rest, append the code of the result; cells, right
stack, work tapes and register bit are kept, no bit is drawn. -/
theorem write_exec {cs : List (Cell (tapeWidth G))} (hcs : Marked cs) (q : Ctl)
    (o : List Bool) :
    ∃ r : Ctl, r.bit = q.bit ∧
      MultiTape.Pure (write G) (state q (rest cs []) o)
        (state r (rest cs []) ((word (result G ⟨rest cs [], [], true⟩)).reverse ++ o))
        (allTicks (tracks G) cs) := by
  obtain ⟨r, hr, e⟩ := emitAll_exec hcs [] ⟨[], []⟩ (tracks G) q o
  refine ⟨r, hr, ?_⟩
  rw [← outBits_result]
  exact e

/-- The compiled generated sampler on the same heads, then the output. -/
def sample : Prg := .seq (liftC (MultiTape.compile (sampler G))) (write G)

/-- **Sampling with output.** From every halting run of the generated sampler: the same stream,
the same bits, the code of the result appended once, local time `c + allTicks`. -/
theorem sample_exec (hf : (fiber G b).Finite) (hn : (fiber G b).Nonempty)
    {ω : Stream} {t : Tape} {n c : ℕ} (hr : Runs (sampler G) (initial G b) ω t n c)
    (q : Ctl) (o : List Bool) :
    ∃ (cs : List (Cell (tapeWidth G))) (r : Ctl),
      Marked cs ∧ t = ⟨rest cs [], [], true⟩ ∧ r.bit = true ∧
      (rest cs []).length ≤ (left G b).length + c ∧
      MultiTape.Exec (sample G) (state {q with bit := false} (left G b) o) ω
        (state r (rest cs []) ((word (result G t)).reverse ++ o)) n
        (c + allTicks (tracks G) cs) := by
  obtain ⟨cs, hm, rfl, hl⟩ := final_shape G b hf hn hr
  obtain ⟨r, br, er⟩ := write_exec G hm {q with bit := true} o
  refine ⟨cs, r, hm, rfl, br, hl, ?_⟩
  exact MultiTape.Exec.seq
    (liftC_exec (MultiTape.simulate hr) q ⟨[], []⟩ ⟨[], []⟩ ⟨o, []⟩) (er _)

section Det
variable {B : MultiTape.Bank} {w : ℕ} {Q : Type} [Finite Q]

/-- `MultiTape.Exec` is deterministic (as `MainCorollary.Exec.unique`, kept here to avoid the
import). -/
theorem exec_unique {p : MultiTape.Code B w Q} {s t : MultiTape.State B Q} {ω : Stream}
    {n c : ℕ} (h : MultiTape.Exec p s ω t n c) {t' : MultiTape.State B Q} {n' c' : ℕ}
    (g : MultiTape.Exec p s ω t' n' c') : t' = t ∧ n' = n ∧ c' = c := by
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

end Det

/-- On a stream where the sampler halts, every run of `sample G` is the one of `sample_exec`. -/
theorem sample_unique (hf : (fiber G b).Finite) (hn : (fiber G b).Nonempty)
    {ω : Stream} {t : Tape} {n c : ℕ} (hr : Runs (sampler G) (initial G b) ω t n c)
    (q : Ctl) (o : List Bool) {s : St} {n' c' : ℕ}
    (g : MultiTape.Exec (sample G) (state {q with bit := false} (left G b) o) ω s n' c') :
    ∃ (cs : List (Cell (tapeWidth G))) (r : Ctl),
      Marked cs ∧ t = ⟨rest cs [], [], true⟩ ∧ r.bit = true ∧
      (rest cs []).length ≤ (left G b).length + c ∧
      s = state r (rest cs []) ((word (result G t)).reverse ++ o) ∧ n' = n ∧
      c' = c + allTicks (tracks G) cs := by
  obtain ⟨cs, r, hm, ht, br, hl, e⟩ := sample_exec G b hf hn hr q o
  obtain ⟨h1, h2, h3⟩ := exec_unique e g
  exact ⟨cs, r, hm, ht, br, hl, h1, h2, h3⟩

open MeasureTheory
open scoped ENNReal

/-- Almost every stream has a halting run of the generated sampler. -/
theorem ae_halts (hf : (fiber G b).Finite) (hn : (fiber G b).Nonempty) :
    ∀ᵐ ω ∂fairBits, ∃ t n c, Runs (sampler G) (initial G b) ω t n c := by
  obtain ⟨-, ps, -, h⟩ := sampler_spec G b hf hn
  filter_upwards [h] with ω ⟨t, n, c, hr, _⟩
  exact ⟨t, n, c, hr⟩

open Classical in
/-- **Law of the written word.** The word appended by `sample G` is the code of a uniform element
of the fiber. -/
theorem sample_law (hf : (fiber G b).Finite) (hn : (fiber G b).Nonempty) (q : Ctl)
    (o : List Bool) (x : Fin m → ℕ) :
    fairBits {ω | ∃ s n c, MultiTape.Exec (sample G) (state {q with bit := false} (left G b) o)
        ω s n c ∧ outHead s = ⟨(word x).reverse ++ o, []⟩} =
      if x ∈ fiber G b then ((fiber G b).ncard : ℝ≥0∞)⁻¹ else 0 := by
  rw [← (sampler_spec G b hf hn).1 x]
  apply measure_congr
  filter_upwards [ae_halts G b hf hn] with ω ⟨t, n, c, hr⟩
  constructor
  · rintro ⟨s, n', c', g, hs⟩
    obtain ⟨cs, r, -, -, -, -, rfl, -, -⟩ := sample_unique G b hf hn hr q o g
    have e : word (result G t) = word x := by
      have := congrArg MultiTape.Head.past hs
      simpa [outHead, state, BinaryOutput.mk] using this
    exact ⟨t, n, c, hr, word_injective e⟩
  · rintro ⟨t', n', c', hr', hx⟩
    obtain ⟨rfl, rfl, rfl⟩ := hr.unique hr'
    obtain ⟨cs, r, -, -, -, -, e⟩ := sample_exec G b hf hn hr q o
    exact ⟨_, _, _, e, by rw [hx]; rfl⟩

/-! ## 4. Cost -/

/-- Local steps of the output per cell. -/
def writeFactor := m * (4 * tapeWidth G + 35)

theorem allTicks_bound {cs : List (Cell (tapeWidth G))} (hcs : Marked cs) :
    allTicks (tracks G) cs ≤ writeFactor G * cs.length := by
  have hne : cs ≠ [] := by
    obtain ⟨c, u, rfl, -⟩ := hcs
    exact List.cons_ne_nil _ _
  have := allTicks_le (tracks G) hne
  rw [length_tracks] at this
  unfold writeFactor
  rw [Nat.mul_assoc]
  exact this

/-- The prepared left stack is linear in the input. -/
theorem left_length :
    (left G b).length ≤ tapeWidth G * (Generation.overhead G + 1) * inputLen b := by
  have h := Generation.output_length G b
  have hL : 1 ≤ inputLen b := by unfold inputLen; omega
  rw [left, length_rest, List.length_nil, Nat.add_zero]
  calc tapeWidth G * (Generation.output G b).length
      ≤ tapeWidth G * (inputLen b + Generation.overhead G) := Nat.mul_le_mul_left _ h
    _ ≤ tapeWidth G * ((Generation.overhead G + 1) * inputLen b) := by
        apply Nat.mul_le_mul_left
        nlinarith
    _ = _ := by ring

/-- The cells at the end of a run: at most the space of the run. -/
theorem space_bound {cs : List (Cell (tapeWidth G))} {c : ℕ}
    (hl : (rest cs []).length ≤ (left G b).length + c) :
    cs.length ≤ tapeWidth G * (Generation.overhead G + 1) * inputLen b + c := by
  have hw : 1 ≤ tapeWidth G := Nat.pos_of_neZero _
  rw [length_rest, List.length_nil, Nat.add_zero] at hl
  have := left_length G b
  have : cs.length ≤ tapeWidth G * cs.length := Nat.le_mul_of_pos_left _ hw
  omega

/-- The constant of the output stage, determined by `G`. -/
def outFactor := writeFactor G * (tapeWidth G * (Generation.overhead G + 1) + 1) + 1

theorem sample_cost_le {cs : List (Cell (tapeWidth G))} {c : ℕ} (hcs : Marked cs)
    (hl : (rest cs []).length ≤ (left G b).length + c) :
    c + allTicks (tracks G) cs ≤ outFactor G * (inputLen b + c) := by
  have h1 := allTicks_bound G hcs
  have h2 := space_bound G b hl
  unfold outFactor
  set F := writeFactor G
  set W := tapeWidth G * (Generation.overhead G + 1)
  set L := inputLen b
  have h3 : allTicks (tracks G) cs ≤ F * (W * L + c) :=
    h1.trans (Nat.mul_le_mul_left _ h2)
  have h4 : c + F * (W * L + c) ≤ (F * (W + 1) + 1) * (L + c) := by
    nlinarith [Nat.zero_le (F * W * c), Nat.zero_le (F * L), Nat.zero_le L]
  omega

/-- **Time of the output stage** for every halting run of the generated sampler. -/
theorem sample_time (hf : (fiber G b).Finite) (hn : (fiber G b).Nonempty)
    {ω : Stream} {t : Tape} {n c : ℕ} (hr : Runs (sampler G) (initial G b) ω t n c)
    (q : Ctl) (o : List Bool) :
    ∃ (r : Ctl) (d : ℕ), r.bit = true ∧ d ≤ outFactor G * (inputLen b + c) ∧
      MultiTape.Exec (sample G) (state {q with bit := false} (left G b) o) ω
        (state r t.left ((word (result G t)).reverse ++ o)) n d := by
  obtain ⟨cs, r, hm, rfl, br, hl, e⟩ := sample_exec G b hf hn hr q o
  exact ⟨r, _, br, sample_cost_le G b hm hl, e⟩

/-- **Expected bits and time with output.** The quantities equal the bits and local steps of the
actual runs of `sample G` almost surely. No bit is drawn by the output. -/
theorem sample_complexity (hf : (fiber G b).Finite) (hn : (fiber G b).Nonempty) (q : Ctl)
    (o : List Bool) :
    ∃ bits time : (ℕ → Bool) → ℝ≥0∞,
      (∀ᵐ ω ∂fairBits, ∃ s n d,
        MultiTape.Exec (sample G) (state {q with bit := false} (left G b) o) ω s n d ∧
        bits ω = n ∧ time ω = d) ∧
      (∫⁻ ω, bits ω ∂fairBits) ≤
        ENNReal.ofReal (Real.logb 2 (fiber G b).ncard + bitAllowance G) ∧
      (∫⁻ ω, time ω ∂fairBits) ≤
        ((outFactor G * (1 + stepFactor G) * inputLen b : ℕ) : ℝ≥0∞) := by
  classical
  obtain ⟨bits, time, runs, hb, ht⟩ := generated_complexity G b hf hn
  let P := fun ω => ∃ s n d,
    MultiTape.Exec (sample G) (state {q with bit := false} (left G b) o) ω s n d
  let time' : (ℕ → Bool) → ℝ≥0∞ := fun ω =>
    if h : P ω then (h.choose_spec.choose_spec.choose : ℝ≥0∞) else ⊤
  have key : ∀ᵐ ω ∂fairBits, (∃ s n d,
      MultiTape.Exec (sample G) (state {q with bit := false} (left G b) o) ω s n d ∧
        bits ω = n ∧ time' ω = d) ∧
      time' ω ≤ (outFactor G : ℝ≥0∞) * (inputLen b + time ω) := by
    filter_upwards [runs] with ω ⟨t, n, c, hr, hbits, htime⟩
    obtain ⟨r, d, -, hd, e⟩ := sample_time G b hf hn hr q o
    have h : P ω := ⟨_, _, _, e⟩
    have hc := h.choose_spec.choose_spec.choose_spec
    obtain ⟨-, -, hcd⟩ := exec_unique e hc
    have ht' : time' ω = d := by simp only [time', dite_eq_left h, hcd]
    refine ⟨⟨_, n, d, e, hbits, ht'⟩, ?_⟩
    rw [ht', htime]
    exact_mod_cast hd
  refine ⟨bits, time', key.mono fun _ h => h.1, hb, ?_⟩
  calc (∫⁻ ω, time' ω ∂fairBits)
      ≤ ∫⁻ ω, (outFactor G : ℝ≥0∞) * (inputLen b + time ω) ∂fairBits :=
        lintegral_mono_ae (key.mono fun _ h => h.2)
    _ = (outFactor G : ℝ≥0∞) * (inputLen b + ∫⁻ ω, time ω ∂fairBits) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one]
    _ ≤ (outFactor G : ℝ≥0∞) * (inputLen b + ((stepFactor G * inputLen b : ℕ) : ℝ≥0∞)) := by
        gcongr
    _ = _ := by push_cast; ring

end LinearFiber.EffectiveOutput
