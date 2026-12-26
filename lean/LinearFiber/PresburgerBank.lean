module

public import LinearFiber.Presburger
public import LinearFiber.BranchInput
public import LinearFiber.MultiTape

/-!
# Ordinary binary inputs of the accepted pieces (independent heads)

For a quantifier-free formula `q` and a truth vector `θ`, the piece input of
`LinearFiber.Presburger` is `Fin.append (wb q t) (wh q θ)`: the parameter `t`, then the constant
parts of the congruence terms, then the fixed right-hand side of the piece. In the ordinary
encoding this is `ordTuple t` followed by a fixed word `pieceConst q θ` that does not depend on
`t` (`ordTuple_wInput`). No arithmetic on `t` is involved.

## Execution model

The generation runs on the independent-head bank `genBank K B` of `LinearFiber.MultiTape`:
one source head holding the ordinary input `ordTuple t`, `K` branch heads, and an arbitrary
bank `B` that the generation does not touch. The control state is kept unchanged.

* `genTo j c` copies the source onto branch head `j` while reading it, appends the fixed word
  `c` bit by bit, and rewinds both heads. From `⟨[], r⟩` on the source and an empty branch head
  it ends with the source back at `⟨[], r⟩` and the branch head at `⟨[], r ++ c⟩`: both words
  are in the future, in reading order (`genTo_exec`). It takes `6|r| + 3|c| + 3` ticks; the
  fixed word is charged bit by bit.
* `genList` runs `genTo` for a list of targets; `presGen q` writes, for the `j`-th accepted
  truth vector of `acceptList q`, the piece input on branch head `j` (`presGen_runs`). It is
  draw-free and takes at most `presGenConst q · L(t)` charged time (`presGen_time_le`).
* `presGen_connect` composes the generation with an arbitrary branch decision code on the same
  bank, given only by its run from the generated configuration (no decision code of the signed
  branches is assumed).
-/

@[expose] public section

open Matrix

namespace LinearFiber.PresburgerBank

open LinearFiber.Elimination LinearFiber.Presburger LinearFiber.InputEncoding
open LinearFiber.MultiTape

/-! ## 1. The fixed word of a piece -/

/-- The ordinary encoding of the constant parts of the congruence terms. -/
def congConst (q : QF) : List Bool := ordTuple fun i => termCst (dterm q i)

/-- The fixed word that the ordinary encoding of the piece input adds after `ordTuple t`. -/
def pieceConst (q : QF) (θ : Truth q) : List Bool := congConst q ++ ordTuple (wh q θ)

theorem ordTuple_wb {p : ℕ} (q : QF) (t : Fin p → ℤ) :
    ordTuple (wb q t) = ordTuple t ++ congConst q := by
  rw [wb, BranchInput.ordTuple_append, congConst]

/-- **The piece input in ordinary binary** is the input followed by a fixed word. -/
theorem ordTuple_wInput {p : ℕ} (q : QF) (t : Fin p → ℤ) (θ : Truth q) :
    ordTuple (Fin.append (wb q t) (wh q θ)) = ordTuple t ++ pieceConst q θ := by
  rw [BranchInput.ordTuple_append, ordTuple_wb, pieceConst, List.append_assoc]

/-- The total length of the fixed words of all truth vectors. -/
def constLen (q : QF) : ℕ := ∑ θ : Truth q, (pieceConst q θ).length

theorem length_pieceConst_le (q : QF) (θ : Truth q) : (pieceConst q θ).length ≤ constLen q :=
  Finset.single_le_sum (f := fun θ : Truth q => (pieceConst q θ).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ θ)

theorem length_pieceConst (q : QF) (θ : Truth q) :
    (pieceConst q θ).length =
      2 * ∑ i, intLen (termCst (dterm q i)) + 2 * ndvd q +
        (2 * ∑ i, intLen (wh q θ i) + 2 * (nle q + (ndvd q + ndvd q))) := by
  rw [pieceConst, congConst, List.length_append, length_ordTuple, length_ordTuple]

/-! ## 2. Generation on independent heads -/

/-- A source head, `K` branch heads and a bank `B` left alone by the generation. -/
abbrev genBank (K : ℕ) (B : Bank) : Bank := .pair .one (.pair (.vec K) B)

/-- The empty head. -/
def blank : Head := ⟨[], []⟩

variable {K : ℕ} {B : Bank} {w : ℕ} {Q : Type} [Finite Q]

/-- Stay on every head of `B`. -/
def stayAll : (B : Bank) → B.data (Act w)
  | .one => .stay
  | .pair a b => (stayAll a, stayAll b)
  | .vec _ => fun _ => .stay

theorem act_stay (h : Head) : act h (.stay : Act w) = h := by
  obtain ⟨l, _ | ⟨y, r⟩⟩ := h <;> rfl

theorem move_stayAll : ∀ (B : Bank) (x : B.data Head), move (w := w) B x (stayAll B) = x
  | .one, x => act_stay x
  | .pair a b, (x, y) => by
    change (move a x (stayAll a), move b y (stayAll b)) = (x, y)
    rw [move_stayAll a x, move_stayAll b y]
  | .vec _, f => funext fun i => act_stay (w := w) (f i)

/-- Act on branch head `j` only. -/
def sel (j : Fin K) (a : Act w) : Fin K → Act w := fun i => if i = j then a else .stay

theorem act_sel (f : Fin K → Head) (j : Fin K) (a : Act w) :
    (fun i => act (f i) (sel j a i)) = Function.update f j (act (f j) a) := by
  funext i
  by_cases h : i = j
  · subst h; simp [sel]
  · simp [sel, h, act_stay]

omit [Finite Q] in
/-- One step that keeps the control, acts with `a` on the source, `g` on the branch heads, and
leaves `B` alone. -/
theorem update_gen (δ : Q → (genBank K B).data Window → Q × (genBank K B).data (Act w))
    (qc : Q) (src : Head) (f : Fin K → Head) (e : B.data Head) (a : Act w) (g : Fin K → Act w)
    (hδ : δ qc (view (genBank K B) (src, f, e)) = (qc, a, g, stayAll B)) :
    update δ ((qc, src, f, e) : State (genBank K B) Q) =
      (qc, act src a, (fun i => act (f i) (g i)), e) := by
  unfold update
  rw [hδ]
  change (qc, act src a, (fun i => act (f i) (g i)), move B e (stayAll B)) = _
  rw [move_stayAll]

theorem pure_step {δ : Q → (genBank K B).data Window → Q × (genBank K B).data (Act w)}
    {s t : State (genBank K B) Q} (h : update δ s = t) : Pure (.step δ) s t 1 :=
  fun _ => h ▸ .step

/-- Copy the rest of the source onto the end of branch head `j` while reading it. -/
def copyTo (j : Fin K) : Code (genBank K B) w Q :=
  .loop (fun _ v => v.1.2.1.isSome)
    (.step fun qc v => (qc, .next, sel j (.put (v.1.2.1.getD false)), stayAll B))

theorem copyTo_exec (j : Fin K) (qc : Q) (e : B.data Head) :
    ∀ (r l o : List Bool) (f : Fin K → Head), f j = ⟨o, []⟩ →
      Pure (copyTo (B := B) (w := w) j) (qc, ⟨l, r⟩, f, e)
        (qc, ⟨r.reverse ++ l, []⟩, Function.update f j ⟨r.reverse ++ o, []⟩, e)
        (2 * r.length + 1)
  | [], l, o, f, hf => by
    rw [List.reverse_nil, List.nil_append, List.nil_append, ← hf, Function.update_eq_self]
    exact fun _ => .done rfl
  | x :: r, l, o, f, hf => by
    have ih := copyTo_exec j qc e r (x :: l) (x :: o) (Function.update f j ⟨x :: o, []⟩)
      (by simp)
    rw [Function.update_idem] at ih
    rw [List.reverse_cons, List.append_assoc, List.append_assoc, List.singleton_append,
      List.singleton_append, List.length_cons,
      show 2 * (r.length + 1) + 1 = 1 + (2 * r.length + 1) + 1 by omega]
    refine Pure.more rfl (pure_step ?_) ih
    rw [update_gen _ qc _ f e .next (sel j (.put x)) rfl, act_sel, hf]
    rfl

/-- Append the fixed word `c` to branch head `j`, one bit per tick. -/
def putTo (j : Fin K) : List Bool → Code (genBank K B) w Q
  | [] => .skip
  | x :: c => .seq (.step fun qc _ => (qc, .stay, sel j (.put x), stayAll B)) (putTo j c)

theorem putTo_exec (j : Fin K) (qc : Q) (src : Head) (e : B.data Head) :
    ∀ (c o : List Bool) (f : Fin K → Head), f j = ⟨o, []⟩ →
      Pure (putTo (B := B) (w := w) j c) (qc, src, f, e)
        (qc, src, Function.update f j ⟨c.reverse ++ o, []⟩, e) c.length
  | [], o, f, hf => by
    rw [List.reverse_nil, List.nil_append, ← hf, Function.update_eq_self]
    exact fun _ => .skip
  | x :: c, o, f, hf => by
    have ih := putTo_exec j qc src e c (x :: o) (Function.update f j ⟨x :: o, []⟩) (by simp)
    rw [Function.update_idem] at ih
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm]
    refine Pure.seq (pure_step ?_) ih
    rw [update_gen _ qc src f e .stay (sel j (.put x)) rfl, act_sel, hf, act_stay]
    rfl

/-- Rewind the source to its start. -/
def rewindSrc : Code (genBank K B) w Q :=
  .loop (fun _ v => v.1.1.isSome) (.step fun qc _ => (qc, .back, fun _ => .stay, stayAll B))

theorem rewindSrc_exec (qc : Q) (f : Fin K → Head) (e : B.data Head) :
    ∀ (l r : List Bool),
      Pure (rewindSrc (K := K) (B := B) (w := w)) (qc, ⟨l, r⟩, f, e)
        (qc, ⟨[], l.reverse ++ r⟩, f, e) (2 * l.length + 1)
  | [], r => fun _ => .done rfl
  | x :: l, r => by
    have ih := rewindSrc_exec qc f e l (x :: r)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 2 * (l.length + 1) + 1 = 1 + (2 * l.length + 1) + 1 by omega]
    refine Pure.more rfl (pure_step ?_) ih
    rw [update_gen _ qc _ f e .back (fun _ => .stay) rfl]
    change (qc, (⟨l, x :: r⟩ : Head), (fun i => act (f i) (.stay : Act w)), e) = _
    simp only [act_stay]
    rfl

/-- Rewind branch head `j` to its start. -/
def rewindTo (j : Fin K) : Code (genBank K B) w Q :=
  .loop (fun _ v => (v.2.1 j).1.isSome) (.step fun qc _ => (qc, .stay, sel j .back, stayAll B))

theorem rewindTo_exec (j : Fin K) (qc : Q) (src : Head) (e : B.data Head) :
    ∀ (l r : List Bool) (f : Fin K → Head), f j = ⟨l, r⟩ →
      Pure (rewindTo (B := B) (w := w) j) (qc, src, f, e)
        (qc, src, Function.update f j ⟨[], l.reverse ++ r⟩, e) (2 * l.length + 1)
  | [], r, f, hf => by
    rw [List.reverse_nil, List.nil_append, ← hf, Function.update_eq_self]
    refine fun _ => .done ?_
    change (see (f j)).1.isSome = false
    rw [hf]
    rfl
  | x :: l, r, f, hf => by
    have ih := rewindTo_exec j qc src e l (x :: r) (Function.update f j ⟨l, x :: r⟩) (by simp)
    rw [Function.update_idem] at ih
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 2 * (l.length + 1) + 1 = 1 + (2 * l.length + 1) + 1 by omega]
    refine Pure.more ?_ (pure_step ?_) ih
    · change (see (f j)).1.isSome = true
      rw [hf]
      rfl
    · rw [update_gen _ qc src f e .stay (sel j .back) rfl, act_sel, hf, act_stay]
      rfl

/-- Copy the source onto branch head `j`, append `c`, rewind both. -/
def genTo (j : Fin K) (c : List Bool) : Code (genBank K B) w Q :=
  .seq (copyTo j) (.seq (putTo j c) (.seq rewindSrc (rewindTo j)))

/-- Ticks of `genTo` on a source word `r` and a fixed word `c`. -/
def genTicks (r c : List Bool) : ℕ := 6 * r.length + 3 * c.length + 3

/-- **One branch input.** From the source `⟨[], r⟩` and an empty branch head `j`, the source
returns to `⟨[], r⟩` and the branch head holds `r ++ c` in its future, in reading order. Other
heads are unchanged. -/
theorem genTo_exec (j : Fin K) (c : List Bool) (qc : Q) (r : List Bool) (f : Fin K → Head)
    (e : B.data Head) (hf : f j = blank) :
    Pure (genTo (B := B) (w := w) j c) (qc, ⟨[], r⟩, f, e)
      (qc, ⟨[], r⟩, Function.update f j ⟨[], r ++ c⟩, e) (genTicks r c) := by
  have h1 := copyTo_exec (B := B) (w := w) j qc e r [] [] f hf
  simp only [List.append_nil] at h1
  have h2 := putTo_exec (B := B) (w := w) j qc ⟨r.reverse, []⟩ e c r.reverse
    (Function.update f j ⟨r.reverse, []⟩) (by simp)
  rw [Function.update_idem, ← List.reverse_append] at h2
  have h3 := rewindSrc_exec (K := K) (B := B) (w := w) qc
    (Function.update f j ⟨(r ++ c).reverse, []⟩) e r.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h3
  have h4 := rewindTo_exec (B := B) (w := w) j qc ⟨[], r⟩ e (r ++ c).reverse []
    (Function.update f j ⟨(r ++ c).reverse, []⟩) (by simp)
  rw [Function.update_idem, List.reverse_reverse, List.append_nil, List.length_reverse,
    List.length_append] at h4
  have h := Pure.seq h1 (Pure.seq h2 (Pure.seq h3 h4))
  rw [show 2 * r.length + 1 + (c.length + (2 * r.length + 1 + (2 * (r.length + c.length) + 1)))
    = genTicks r c by unfold genTicks; ring] at h
  exact h

theorem genTicks_le (r c : List Bool) (S : ℕ) (hc : c.length ≤ S) :
    genTicks r c ≤ 6 * r.length + 3 * S + 3 := by
  unfold genTicks; omega

/-! ## 3. Several branch inputs, one head each -/

/-- Run `genTo` for each target in order. -/
def genList : List (Fin K × List Bool) → Code (genBank K B) w Q
  | [] => .skip
  | x :: l => .seq (genTo x.1 x.2) (genList l)

/-- The branch heads after `genList`. -/
def fill (r : List Bool) (f : Fin K → Head) (l : List (Fin K × List Bool)) : Fin K → Head :=
  l.foldl (fun g x => Function.update g x.1 ⟨[], r ++ x.2⟩) f

/-- Total ticks of `genList`. -/
def listTicks (r : List Bool) (l : List (Fin K × List Bool)) : ℕ :=
  (l.map fun x => genTicks r x.2).sum

theorem fill_not_mem (r : List Bool) :
    ∀ (l : List (Fin K × List Bool)) (f : Fin K → Head) (i : Fin K), i ∉ l.map Prod.fst →
      fill r f l i = f i
  | [], _, _, _ => rfl
  | x :: l, f, i, hi => by
    simp only [List.map_cons, List.mem_cons, not_or] at hi
    rw [fill, List.foldl_cons, ← fill, fill_not_mem r l _ i hi.2,
      Function.update_of_ne hi.1]

theorem fill_mem (r : List Bool) :
    ∀ (l : List (Fin K × List Bool)) (f : Fin K → Head), (l.map Prod.fst).Nodup →
      ∀ x ∈ l, fill r f l x.1 = ⟨[], r ++ x.2⟩
  | [], _, _, _, hx => absurd hx List.not_mem_nil
  | y :: l, f, hn, x, hx => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [fill, List.foldl_cons, ← fill]
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [fill_not_mem r l _ x.1 hn.1, Function.update_self]
    · exact fill_mem r l _ hn.2 x hx

/-- **Several branch inputs.** Distinct targets on empty branch heads: the source returns to
`⟨[], r⟩`, every target head `j` holds `r ++ c` in its future, all other heads are unchanged. -/
theorem genList_exec (qc : Q) (r : List Bool) (e : B.data Head) :
    ∀ (l : List (Fin K × List Bool)) (f : Fin K → Head), (l.map Prod.fst).Nodup →
      (∀ x ∈ l, f x.1 = blank) →
      Pure (genList (B := B) (w := w) l) (qc, ⟨[], r⟩, f, e)
        (qc, ⟨[], r⟩, fill r f l, e) (listTicks r l)
  | [], f, _, _ => fun _ => .skip
  | x :: l, f, hn, hb => by
    rw [List.map_cons, List.nodup_cons] at hn
    have h1 := genTo_exec (B := B) (w := w) x.1 x.2 qc r f e (hb x List.mem_cons_self)
    have h2 := genList_exec qc r e l (Function.update f x.1 ⟨[], r ++ x.2⟩) hn.2 (fun y hy => by
      have hne : y.1 ≠ x.1 := fun h => hn.1 (h ▸ List.mem_map_of_mem hy)
      rw [Function.update_of_ne hne]
      exact hb y (List.mem_cons_of_mem _ hy))
    have h := Pure.seq h1 h2
    rw [listTicks, List.map_cons, List.sum_cons, ← listTicks]
    exact h

theorem listTicks_le (r : List Bool) (l : List (Fin K × List Bool)) (S : ℕ)
    (hS : ∀ x ∈ l, x.2.length ≤ S) :
    listTicks r l ≤ l.length * (6 * r.length + 3 * S + 3) := by
  induction l with
  | nil => simp [listTicks]
  | cons x l ih =>
    rw [listTicks, List.map_cons, List.sum_cons, ← listTicks, List.length_cons, Nat.succ_mul]
    have h1 := genTicks_le r x.2 S (hS x List.mem_cons_self)
    have h2 := ih fun y hy => hS y (List.mem_cons_of_mem _ hy)
    omega

/-! ## 4. The accepted pieces of a fixed formula -/

section Pieces

variable (q : QF)

/-- Number of accepted truth vectors: fixed data. -/
noncomputable abbrev nacc : ℕ := (acceptList (q := q)).length

/-- The `j`-th accepted truth vector, in the order of `acceptList`. -/
noncomputable def accAt (j : Fin (nacc q)) : Truth q := (acceptList (q := q)).get j

/-- Branch head `j` receives the fixed word of the `j`-th accepted truth vector. -/
noncomputable def presTargets : List (Fin (nacc q) × List Bool) :=
  (List.finRange (nacc q)).map fun j => (j, pieceConst q (accAt q j))

/-- The generation of all piece inputs. -/
noncomputable def presGen (B : Bank) (w : ℕ) (Q : Type) [Finite Q] :
    Code (genBank (nacc q) B) w Q :=
  genList (presTargets q)

/-- The charged time of `presGen`, at the rate of its bank. -/
noncomputable def presGenTime (B : Bank) (w : ℕ) {p : ℕ} (t : Fin p → ℤ) : ℕ :=
  rate (genBank (nacc q) B) w * listTicks (ordTuple t) (presTargets q)

/-- The piece inputs in ordinary binary, one per branch head. -/
noncomputable def pieceHeads {p : ℕ} (t : Fin p → ℤ) : Fin (nacc q) → Head :=
  fun j => ⟨[], ordTuple (Fin.append (wb q t) (wh q (accAt q j)))⟩

theorem map_fst_presTargets : (presTargets q).map Prod.fst = List.finRange (nacc q) := by
  simp [presTargets, List.map_map, Function.comp_def]

theorem fill_presTargets {p : ℕ} (t : Fin p → ℤ) :
    fill (ordTuple t) (fun _ => blank) (presTargets q) = pieceHeads q t := by
  funext j
  have hj : (j, pieceConst q (accAt q j)) ∈ presTargets q :=
    List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩
  rw [fill_mem (ordTuple t) _ _ (by rw [map_fst_presTargets]; exact List.nodup_finRange _) _ hj,
    pieceHeads, ordTuple_wInput]

/-- **All piece inputs from the ordinary input.** For every parameter `t` and every stream, the
generation reads no bit. The source returns to `⟨[], ordTuple t⟩` and branch head `j` holds
`ordTuple (wb q t, wh q θ_j)` in its future, for the `j`-th accepted `θ_j`. The control and the
bank `B` are unchanged. -/
theorem presGen_runs (B : Bank) (w : ℕ) {Q : Type} [Finite Q] {p : ℕ} (t : Fin p → ℤ)
    (qc : Q) (e : B.data Head) (ω : Cost.Stream) :
    MultiTape.Runs (presGen q B w Q) (qc, ⟨[], ordTuple t⟩, fun _ => blank, e) ω
      (qc, ⟨[], ordTuple t⟩, pieceHeads q t, e) 0 (presGenTime q B w t) := by
  have h := genList_exec (B := B) (w := w) qc (ordTuple t) e (presTargets q) (fun _ => blank)
    (by rw [map_fst_presTargets]; exact List.nodup_finRange _) (fun _ _ => rfl)
  rw [fill_presTargets] at h
  exact ⟨_, h ω, rfl⟩

/-- The constant of `presGen_time_le`: fixed by `q`, `B` and `w`. -/
noncomputable def presGenConst (B : Bank) (w : ℕ) : ℕ :=
  rate (genBank (nacc q) B) w * (nacc q * (27 + 3 * constLen q))

theorem length_presTargets : (presTargets q).length = nacc q := by simp [presTargets]

/-- **Linear time.** The generation of all piece inputs costs at most
`presGenConst q B w · L(t)`; the fixed words are charged bit by bit. -/
theorem presGen_time_le (B : Bank) (w : ℕ) {p : ℕ} (t : Fin p → ℤ) :
    presGenTime q B w t ≤ presGenConst q B w * inputLen t := by
  have hl := listTicks_le (ordTuple t) (presTargets q) (constLen q) (by
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
    exact length_pieceConst_le q _)
  rw [length_presTargets] at hl
  have hr := (length_ordTuple_bounds t).2
  have hL := one_le_inputLen t
  have hk : 6 * (ordTuple t).length + 3 * constLen q + 3 ≤ (27 + 3 * constLen q) * inputLen t := by
    have : (27 + 3 * constLen q) * inputLen t = 27 * inputLen t + 3 * constLen q * inputLen t := by
      ring
    have h2 : 3 * constLen q ≤ 3 * constLen q * inputLen t := Nat.le_mul_of_pos_right _ hL
    omega
  unfold presGenTime presGenConst
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ (hl.trans ?_)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hk

/-- Time of one piece: at most `(27 + 3 · constLen q) · L(t)` ticks, for every `θ`. -/
theorem genTicks_piece_le {p : ℕ} (t : Fin p → ℤ) (θ : Truth q) :
    genTicks (ordTuple t) (pieceConst q θ) ≤ (27 + 3 * constLen q) * inputLen t := by
  have h1 := genTicks_le (ordTuple t) _ _ (length_pieceConst_le q θ)
  have hr := (length_ordTuple_bounds t).2
  have hL := one_le_inputLen t
  have : (27 + 3 * constLen q) * inputLen t = 27 * inputLen t + 3 * constLen q * inputLen t := by
    ring
  have h2 : 3 * constLen q ≤ 3 * constLen q * inputLen t := Nat.le_mul_of_pos_right _ hL
  omega

/-- **Connection with an arbitrary branch decision.** Any code `D` on the same bank, given only
by its run from the generated configuration, follows the generation: the draws are those of `D`
and the charged time adds `presGenTime`. -/
theorem presGen_connect (B : Bank) (w : ℕ) {Q : Type} [Finite Q] {p : ℕ} (t : Fin p → ℤ)
    (qc : Q) (e : B.data Head) (ω : Cost.Stream) {D : Code (genBank (nacc q) B) w Q}
    {u : State (genBank (nacc q) B) Q} {n T : ℕ}
    (hD : MultiTape.Runs D (qc, ⟨[], ordTuple t⟩, pieceHeads q t, e) ω u n T) :
    MultiTape.Runs (.seq (presGen q B w Q) D) (qc, ⟨[], ordTuple t⟩, fun _ => blank, e) ω u n
      (presGenTime q B w t + T) := by
  obtain ⟨a, ha, hta⟩ := presGen_runs q B w t qc e ω
  obtain ⟨d, hd, rfl⟩ := hD
  have hs : shiftBits 0 ω = ω := funext fun i => by simp [shiftBits]
  refine ⟨a + d, ?_, by rw [hta, Nat.mul_add]⟩
  have h := Exec.seq ha (hs ▸ hd)
  rwa [Nat.zero_add] at h

end Pieces

/-- Without accepted truth vectors the generation is `skip` and costs nothing. -/
theorem presGenTime_of_nacc_eq_zero (q : QF) (B : Bank) (w : ℕ) {p : ℕ} (t : Fin p → ℤ)
    (h : nacc q = 0) : presGenTime q B w t = 0 := by
  have hl : presTargets q = [] := List.eq_nil_of_length_eq_zero (by rw [length_presTargets, h])
  simp [presGenTime, hl, listTicks]

/-! ## 5. Boundary examples -/

section Examples

/-- `x ≤ 0`: no congruence atom, so no congruence constant. -/
def leVar : QF := .le (.var 0)

example : congConst leVar = [] := rfl

/-- The negated inequality `¬ (x ≤ 0)` becomes `-x ≤ -1`: its constant is `-1`. -/
example : wh leVar ((fun _ => false, fun _ => false) : Truth leVar) = ![-1] := by
  funext i; fin_cases i; rfl

example : pieceConst leVar ((fun _ => false, fun _ => false) : Truth leVar) =
    [true, true, true, true, false, false] := by decide

/-- The true inequality keeps the constant `0`. -/
example : pieceConst leVar ((fun _ => true, fun _ => false) : Truth leVar) =
    [true, false, false, false] := by decide

/-- `x + 3 ≤ 0` true: the constant is `-3`. -/
def leShift : QF := .le (.add (.var 0) (.const 3))

example : wh leShift ((fun _ => true, fun _ => false) : Truth leShift) = ![-3] := by
  funext i; fin_cases i; rfl

example : pieceConst leShift ((fun _ => true, fun _ => false) : Truth leShift) =
    ordTuple ![-3] := by decide

/-- `2 ∣ x - 5`: the congruence constant `-5`, and the residue bounds of a false congruence. -/
def dvdShift : QF := .dvd 2 (by norm_num) (.add (.var 0) (.const (-5)))

example : congConst dvdShift = ordTuple ![-5] := by decide

example : wh dvdShift ((fun _ => false, fun _ => false) : Truth dvdShift) = ![1, -1] := by
  funext i; fin_cases i <;> rfl

example : wh dvdShift ((fun _ => false, fun _ => true) : Truth dvdShift) = ![0, 0] := by
  funext i; fin_cases i <;> rfl

/-- No parameter (`p = 0`): the piece input is the fixed word alone, generated in
`3 |c| + 3` ticks. -/
example (q : QF) (θ : Truth q) (t : Fin 0 → ℤ) :
    ordTuple (Fin.append (wb q t) (wh q θ)) = pieceConst q θ := by
  rw [ordTuple_wInput, ordTuple_zero, List.nil_append]

example (c : List Bool) : genTicks [] c = 3 * c.length + 3 := by simp [genTicks]

/-- With the parameter `t = (-4)`, the ordinary input is followed by the fixed word. -/
example : ordTuple (Fin.append (wb leVar ![-4])
    (wh leVar ((fun _ => false, fun _ => false) : Truth leVar))) =
      ordTuple ![-4] ++ [true, true, true, true, false, false] := by
  rw [ordTuple_wInput]; decide

end Examples

end LinearFiber.PresburgerBank
