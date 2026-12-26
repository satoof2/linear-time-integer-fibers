module

public import LinearFiber.TrialCost

/-!
# Consuming the padding on the prepared tape

The fixed-length reference trial reads `(Family.pad (Family.longest rs) a).length` padding bits
and keeps only whether they are all zero. This module compiles that work, for masks that are
already on the tape, into one fixed `Cost.Prog` with an exact `Cost.Runs` derivation.

* `passProg gs`: for a fixed list `gs` of groups of tracks, one rewind and one forward pass over a
  marked tape at rest. On every cell and every group `g` such that some track of `g` is set and the
  selected track of `g` is not, it draws one bit and clears a zero flag on a one; it never stops
  drawing early. The tape and everything below it are restored.
* `passProg_runs`: exactly `passDraws gs cs` random bits, the register is
  `zeros (List.replicate (passDraws gs cs) ()) v`, exact time `passTime w cs.length (passDraws gs cs)`,
  independent of the stream and the initial register; `passTime_le` bounds it linearly in the
  number of cells.
* `passDraws_prefix`: if each track of a group carries a prefix mask (as written by `maskOf`), the
  number of draws is the largest mask length minus the selected one (`0` selected for `none`).
* `padProg_runs`: with one prefix-mask track of length `boxLen` per branch of `rs`, the program
  reads exactly `Family.pad (Family.longest rs) a` and leaves `zeros` of it in the register.

## Scope

`padProg_runs` assumes a tape on which the masks of *all* branches are present at once, each on
its own track and as one prefix interval. The prepared tapes of the slot family do not have this
form: the masks of one branch are spread over several tracks (their lengths add up), and all
branches share the same mask tracks, written one branch at a time by the preparation stage. With
several tracks per branch, the per-cell rule of `passProg` counts the componentwise maximum, which
is the maximum of the sums only when one branch dominates in every component
(see the last examples). Nothing here connects to `cleanOut` or `slotPrep`.
-/

@[expose] public section

namespace LinearFiber.MaskPadding

open LinearFiber.Cost LinearFiber.Cost.Unary LinearFiber.Arithmetic LinearFiber.TrialCost

/-! ## Runs from an arbitrary register -/

/-- `p` runs from stacks `L`, `R` with any register on the stream `v` to stacks `L'`, `R'`
with some register, drawing `n` bits in `c` steps. -/
def RunsAny (p : Prog) (L R : List Bool) (v : Stream) (L' R' : List Bool) (n c : ℕ) : Prop :=
  ∀ b, ∃ b', Runs p ⟨L, R, b⟩ v ⟨L', R', b'⟩ n c

theorem shiftBits_zero (v : Stream) : shiftBits 0 v = v := by
  funext i; simp [shiftBits]

theorem shiftBits_shiftBits (a b : ℕ) (v : Stream) :
    shiftBits a (shiftBits b v) = shiftBits (b + a) v := by
  funext i; simp [shiftBits, Nat.add_assoc]

namespace RunsAny

variable {p q : Prog} {L R L' R' L₁ R₁ L₂ R₂ : List Bool} {v : Stream} {n m c d : ℕ}

theorem cast {L'' : List Bool} {n' c' : ℕ} (h : RunsAny p L R v L' R' n c) (hL : L' = L'')
    (hn : n = n') (hc : c = c') : RunsAny p L R v L'' R' n' c' := by
  subst hL hn hc; exact h

theorem of_reach (h : Reach p L R (At L' R') c) (v : Stream) : RunsAny p L R v L' R' 0 c := by
  intro b
  obtain ⟨⟨L₁, R₁, b₁⟩, ⟨e₁, e₂⟩, r⟩ := h b v
  simp only at e₁ e₂
  subst e₁ e₂
  exact ⟨b₁, r⟩

theorem seq (h₁ : RunsAny p L R v L₁ R₁ n c) (h₂ : RunsAny q L₁ R₁ (shiftBits n v) L₂ R₂ m d) :
    RunsAny (.seq p q) L R v L₂ R₂ (n + m) (c + d) := by
  intro b
  obtain ⟨b₁, r₁⟩ := h₁ b
  obtain ⟨b₂, r₂⟩ := h₂ b₁
  exact ⟨b₂, .seq r₁ r₂⟩

theorem seq0 (h₁ : RunsAny p L R v L₁ R₁ 0 c) (h₂ : RunsAny q L₁ R₁ v L₂ R₂ m d) :
    RunsAny (.seq p q) L R v L₂ R₂ m (c + d) := by
  have := seq h₁ (by rw [shiftBits_zero]; exact h₂)
  simpa using this

theorem scan_done (body : Prog) (L : List Bool) (v : Stream) :
    RunsAny (.scan body) L [] v L [] 0 1 :=
  fun b => ⟨b, .done rfl⟩

theorem scan_more {body : Prog} (hne : R ≠ []) (h₁ : RunsAny body L R v L₁ R₁ n c)
    (h₂ : RunsAny (.scan body) L₁ R₁ (shiftBits n v) L₂ [] m d) :
    RunsAny (.scan body) L R v L₂ [] (n + m) (c + d + 1) := by
  intro b
  obtain ⟨b₁, r₁⟩ := h₁ b
  obtain ⟨b₂, r₂⟩ := h₂ b₁
  exact ⟨b₂, .more hne r₁ r₂⟩

theorem scan_more0 {body : Prog} (hne : R ≠ []) (h₁ : RunsAny body L R v L₁ R₁ 0 c)
    (h₂ : RunsAny (.scan body) L₁ R₁ v L₂ [] m d) :
    RunsAny (.scan body) L R v L₂ [] m (c + d + 1) := by
  have := scan_more hne h₁ (by rw [shiftBits_zero]; exact h₂)
  simpa using this

theorem decodeL {f : List Bool → Prog} (l : List Bool) (h : RunsAny (f l) L R v L' R' n c) :
    RunsAny (Arithmetic.decodeL l.length f) (l ++ L) R v L' R' n (4 * l.length + c) := by
  induction l generalizing f with
  | nil => simpa [Arithmetic.decodeL] using h
  | cons x l ih =>
    intro b
    obtain ⟨b', r⟩ := ih (f := fun l => f (x :: l)) h x
    refine ⟨b', ?_⟩
    have r0 : Runs (.seq (.step .left) (.seq (.step .read) (.step .pop)))
        ⟨x :: (l ++ L), R, b⟩ v ⟨l ++ L, R, x⟩ 0 3 := .seq .step (.seq .step .step)
    have rb : Runs (.branch (Arithmetic.decodeL l.length fun l => f (true :: l))
        (Arithmetic.decodeL l.length fun l => f (false :: l))) ⟨l ++ L, R, x⟩ (shiftBits 0 v)
        ⟨L', R', b'⟩ n (4 * l.length + c + 1) := by
      apply Runs.branch; rw [shiftBits_zero]; cases x <;> exact r
    exact runs_congr (Runs.seq r0 rb) (by simp) (by simp; omega)

theorem decodeR {f : List Bool → Prog} (l : List Bool) (h : RunsAny (f l) L R v L' R' n c) :
    RunsAny (Arithmetic.decodeR l.length f) L (l ++ R) v L' R' n (3 * l.length + c) := by
  induction l generalizing f with
  | nil => simpa [Arithmetic.decodeR] using h
  | cons x l ih =>
    intro b
    obtain ⟨b', r⟩ := ih (f := fun l => f (x :: l)) h x
    refine ⟨b', ?_⟩
    have r0 : Runs (.seq (.step .read) (.step .pop)) ⟨L, x :: (l ++ R), b⟩ v ⟨L, l ++ R, x⟩ 0 2 :=
      .seq .step .step
    have rb : Runs (.branch (Arithmetic.decodeR l.length fun l => f (true :: l))
        (Arithmetic.decodeR l.length fun l => f (false :: l))) ⟨L, l ++ R, x⟩ (shiftBits 0 v)
        ⟨L', R', b'⟩ n (3 * l.length + c + 1) := by
      apply Runs.branch; rw [shiftBits_zero]; cases x <;> exact r
    exact runs_congr (Runs.seq r0 rb) (by simp) (by simp; omega)

end RunsAny

/-! ## The zero flag -/

theorem zeros_replicate_add (a b : ℕ) (v : Stream) :
    zeros (List.replicate (a + b) ()) v =
      (zeros (List.replicate a ()) v && zeros (List.replicate b ()) (shiftBits a v)) := by
  induction a generalizing v with
  | zero => simp [zeros, shiftBits_zero]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, List.replicate_succ, List.replicate_succ, zeros,
      zeros, ih, shiftBits_shiftBits, Bool.and_assoc, Nat.add_comm 1 a]

theorem replicate_length_unit (d : Stack) : List.replicate d.length () = d :=
  (List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩).symm

/-- `n` draws, each clearing the flag on a one; the continuation receives the flag. -/
def drawsK : ℕ → Bool → (Bool → Prog) → Prog
  | 0, z, k => k z
  | n + 1, z, k => .seq .draw (.branch (drawsK n false k) (drawsK n z k))

theorem drawsK_runs {k : Bool → Prog} {L R R' : List Bool} {F : Bool → List Bool} {c : ℕ}
    (hk : ∀ z u, RunsAny (k z) L R u (F z) R' 0 c) :
    ∀ (n : ℕ) (z : Bool) (v : Stream),
      RunsAny (drawsK n z k) L R v (F (z && zeros (List.replicate n ()) v)) R' n (2 * n + c)
  | 0, z, v => (hk z v).cast (by simp [zeros]) rfl (by omega)
  | n + 1, z, v => by
    intro b
    obtain ⟨b', r⟩ := drawsK_runs hk n (if v 0 then false else z) (shiftBits 1 v) (v 0)
    refine ⟨b', ?_⟩
    have e : (if v 0 = true then drawsK n false k else drawsK n z k) =
        drawsK n (if v 0 then false else z) k := by cases v 0 <;> rfl
    have rb : Runs (.branch (drawsK n false k) (drawsK n z k)) ⟨L, R, v 0⟩ (shiftBits 1 v)
        ⟨F ((if v 0 then false else z) && zeros (List.replicate n ()) (shiftBits 1 v)), R', b'⟩
        n (2 * n + c + 1) := by
      apply Runs.branch; rw [e]; exact r
    have h2 := Runs.seq (Runs.draw (s := ⟨L, R, b⟩) (ω := v)) rb
    have e2 : F ((if v 0 then false else z) && zeros (List.replicate n ()) (shiftBits 1 v)) =
        F (z && zeros (List.replicate (n + 1) ()) v) := by
      rw [List.replicate_succ, zeros]; cases v 0 <;> simp
    rw [e2] at h2
    exact runs_congr h2 (by omega) (by omega)

/-! ## Groups of tracks and the number of draws -/

variable {w : ℕ}

/-- The selected track of a group, `false` when nothing is selected. -/
def selBit (s : Option (Fin w)) (c : Cell w) : Bool :=
  match s with
  | none => false
  | some i => c i

/-- A fixed group: candidate tracks and an optional selected track. -/
structure Group (w : ℕ) where
  tracks : List (Fin w)
  sel : Option (Fin w)

/-- A cell needs a draw for a group if a track of the group is set and the selected one is not. -/
def Group.need (g : Group w) (c : Cell w) : Bool :=
  g.tracks.any (fun j => c j) && !selBit g.sel c

def cellDraws : List (Group w) → Cell w → ℕ
  | [], _ => 0
  | g :: gs, c => (if g.need c then 1 else 0) + cellDraws gs c

def passDraws (gs : List (Group w)) : List (Cell w) → ℕ
  | [] => 0
  | c :: cs => cellDraws gs c + passDraws gs cs

theorem cellDraws_le (gs : List (Group w)) (c : Cell w) : cellDraws gs c ≤ gs.length := by
  induction gs with
  | nil => simp [cellDraws]
  | cons g gs ih => simp only [cellDraws, List.length_cons]; split <;> omega

theorem passDraws_le (gs : List (Group w)) (cs : List (Cell w)) :
    passDraws gs cs ≤ gs.length * cs.length := by
  induction cs with
  | nil => simp [passDraws]
  | cons c cs ih =>
    simp only [passDraws, List.length_cons, Nat.mul_succ]
    have := cellDraws_le gs c
    omega

theorem passDraws_append (gs : List (Group w)) (A B : List (Cell w)) :
    passDraws gs (A ++ B) = passDraws gs A + passDraws gs B := by
  induction A with
  | nil => simp [passDraws]
  | cons c A ih => simp only [List.cons_append, passDraws, ih]; omega

theorem passDraws_cons_group (g : Group w) (gs : List (Group w)) (cs : List (Cell w)) :
    passDraws (g :: gs) cs = passDraws [g] cs + passDraws gs cs := by
  induction cs with
  | nil => simp [passDraws]
  | cons c cs ih => simp only [passDraws, cellDraws, ih]; omega

/-! ## The program -/

section prog
variable [NeZero w]

/-- One loop step after decoding the state `[fwd, z]` and the cell under the head. While
rewinding (`fwd = false`) on an unmarked cell, move left. On the marked cell or when moving
forward, draw `cellDraws gs c` bits, update the flag, move right and enter the forward state. -/
def act (gs : List (Group w)) (qs cs : List Bool) : Prog :=
  match qs with
  | [fwd, z] =>
    if (fwd || Cell.dec w cs 0) = true then
      .seq (pushs cs)
        (drawsK (cellDraws gs (Cell.dec w cs)) z fun z' => .seq (moveR w) (pushL [true, z']))
    else .seq (pushs cs) (.seq (moveL w) (pushL [false, z]))
  | _ => .skip

def body (gs : List (Group w)) : Prog :=
  decodeL 2 fun qs => decodeR w fun cs => act gs qs cs

/-- From the rest position: bring the last cell under the head, start rewinding with the flag
set, loop, and move the flag into the register. -/
def passProg (gs : List (Group w)) : Prog :=
  .seq (moveL w) (.seq (pushL [false, true])
    (.seq (.scan (body gs)) (decodeL 2 fun qs => setBit (qs.getD 1 false))))

/-- Exact bit time of `passProg` on `n` cells with `K` draws. -/
def passTime (w n K : ℕ) : ℕ := w + 4 + (((n - 1) + n) * (5 * w + 13) + 2 * K + 1) + 11

omit [NeZero w] in
theorem passTime_le {n K g : ℕ} (hn : 1 ≤ n) (hK : K ≤ g * n) :
    passTime w n K ≤ (11 * w + 30 + 2 * g) * n := by
  unfold passTime
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1 + n - 1 = n by omega]
  nlinarith

theorem physR_cons_ne_nil (c : Cell w) (R : List (Cell w)) : physR (c :: R) ≠ [] := by
  intro h
  have := congrArg List.length h
  simp at this
  have := Nat.pos_of_neZero w
  omega

section steps
variable (gs : List (Group w)) (E : List Bool)

theorem proc_step (c : Cell w) (fwd z : Bool) (hc : (fwd || c 0) = true) (L R : List (Cell w))
    (v : Stream) :
    RunsAny (body gs) (fwd :: z :: (physL L ++ E)) (physR (c :: R)) v
      (true :: (z && zeros (List.replicate (cellDraws gs c) ()) v) :: (physL (c :: L) ++ E))
      (physR R) (cellDraws gs c) (5 * w + 12 + 2 * cellDraws gs c) := by
  have hk : ∀ z' u, RunsAny (.seq (moveR w) (pushL [true, z'])) (physL L ++ E)
      (c.enc ++ physR R) u (true :: z' :: (physL (c :: L) ++ E)) (physR R) 0 (w + 4) :=
    fun z' u => ((RunsAny.of_reach (reach_moveR' (Cell.length_enc c) _ _) u).seq0
      (RunsAny.of_reach (reach_pushL [true, z'] _ _) u)).cast (by simp [physL_cons]) rfl (by simp)
  have hd := drawsK_runs (F := fun z' => true :: z' :: (physL (c :: L) ++ E)) hk (cellDraws gs c) z v
  have hp := (RunsAny.of_reach (reach_pushs c.enc (physL L ++ E) (physR R)) v).seq0 hd
  have hact : RunsAny (act gs [fwd, z] c.enc) (physL L ++ E) (physR R) v
      (true :: (z && zeros (List.replicate (cellDraws gs c) ()) v) :: (physL (c :: L) ++ E))
      (physR R) (cellDraws gs c) (w + (2 * cellDraws gs c + (w + 2 * 2))) := by
    simp only [act, Cell.dec_enc, hc, ↓reduceIte]
    exact hp.cast rfl rfl (by simp)
  have hdR := RunsAny.decodeR (f := fun cs => act gs [fwd, z] cs) c.enc hact
  rw [Cell.length_enc] at hdR
  have hdL := RunsAny.decodeL (f := fun qs => decodeR w fun cs => act gs qs cs) [fwd, z] hdR
  exact hdL.cast rfl rfl (by simp; omega)

theorem rewind_step (c d : Cell w) (z : Bool) (hc : c 0 = false) (L R : List (Cell w))
    (v : Stream) :
    RunsAny (body gs) (false :: z :: (physL (d :: L) ++ E)) (physR (c :: R)) v
      (false :: z :: (physL L ++ E)) (physR (d :: c :: R)) 0 (5 * w + 12) := by
  have hact : RunsAny (act gs [false, z] c.enc) (physL (d :: L) ++ E) (physR R) v
      (false :: z :: (physL L ++ E)) (physR (d :: c :: R)) 0 (w + (w + 2 * 2)) := by
    have h0 := RunsAny.of_reach (reach_pushs c.enc (physL (d :: L) ++ E) (physR R)) v
    have h1 := RunsAny.of_reach (reach_moveL' (l := d.enc.reverse) (n := w) (by simp)
      (physL L ++ E) (c.enc ++ physR R)) v
    have h2 := RunsAny.of_reach (reach_pushL [false, z] (physL L ++ E)
      (d.enc.reverse.reverse ++ (c.enc ++ physR R))) v
    have h12 := h1.seq0 h2
    simp only [List.reverse_reverse] at h12
    have h012 := h0.seq0 (by simpa [physL_cons, List.append_assoc] using h12)
    simp only [act, Cell.dec_enc, hc, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    exact h012.cast (by simp) rfl (by simp)
  have hdR := RunsAny.decodeR (f := fun cs => act gs [false, z] cs) c.enc hact
  rw [Cell.length_enc] at hdR
  have hdL := RunsAny.decodeL (f := fun qs => decodeR w fun cs => act gs qs cs) [false, z] hdR
  exact hdL.cast rfl rfl (by simp; omega)

theorem fwd_scan : ∀ (R L : List (Cell w)) (z : Bool) (v : Stream),
    RunsAny (.scan (body gs)) (true :: z :: (physL L ++ E)) (physR R) v
      (true :: (z && zeros (List.replicate (passDraws gs R) ()) v) :: (physL (R.reverse ++ L) ++ E))
      [] (passDraws gs R) (R.length * (5 * w + 13) + 2 * passDraws gs R + 1)
  | [], L, z, v => (RunsAny.scan_done _ _ v).cast (by simp [passDraws, zeros]) rfl
      (by simp [passDraws])
  | c :: R, L, z, v => by
    have h₁ := proc_step gs E c true z rfl L R v
    have h₂ := fwd_scan R (c :: L) (z && zeros (List.replicate (cellDraws gs c) ()) v)
      (shiftBits (cellDraws gs c) v)
    refine (RunsAny.scan_more (physR_cons_ne_nil c R) h₁ h₂).cast ?_ (by simp [passDraws])
      (by simp only [passDraws, List.length_cons]; ring)
    simp [passDraws, zeros_replicate_add, Bool.and_assoc]

theorem marked_snoc {A : List (Cell w)} {c : Cell w} (h : Marked (A ++ [c])) (hA : A ≠ []) :
    Marked A ∧ c 0 = false := by
  obtain ⟨m, u, e, hm, hu⟩ := h
  obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil hA
  simp only [List.cons_append, List.cons.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨⟨a, A', rfl, hm, fun x hx => hu x (by simp [hx])⟩, hu c (by simp)⟩

theorem rewind_scan : ∀ (L : List (Cell w)) (c : Cell w) (R : List (Cell w)) (z : Bool)
    (v : Stream), Marked (L.reverse ++ [c]) →
    RunsAny (.scan (body gs)) (false :: z :: (physL L ++ E)) (physR (c :: R)) v
      (true :: (z && zeros (List.replicate (passDraws gs (L.reverse ++ c :: R)) ()) v) ::
        (physL (L.reverse ++ c :: R).reverse ++ E)) []
      (passDraws gs (L.reverse ++ c :: R))
      ((L.length + (L.reverse ++ c :: R).length) * (5 * w + 13) +
        2 * passDraws gs (L.reverse ++ c :: R) + 1)
  | [], c, R, z, v, hm => by
    have hc : c 0 = true := by
      obtain ⟨m, u, e, hm, -⟩ := hm
      simp only [List.reverse_nil, List.nil_append, List.cons.injEq] at e
      rw [e.1]; exact hm
    have h₁ := proc_step gs E c false z (by simp [hc]) [] R v
    have h₂ := fwd_scan gs E R [c] (z && zeros (List.replicate (cellDraws gs c) ()) v)
      (shiftBits (cellDraws gs c) v)
    refine (RunsAny.scan_more (physR_cons_ne_nil c R) h₁ h₂).cast ?_ (by simp [passDraws])
      (by simp only [passDraws, List.reverse_nil, List.nil_append, List.length_cons,
        List.length_nil]; ring)
    simp [passDraws, zeros_replicate_add, Bool.and_assoc]
  | d :: L, c, R, z, v, hm => by
    have hm' : Marked ((L.reverse ++ [d]) ++ [c]) := by simpa using hm
    obtain ⟨hmL, hc⟩ := marked_snoc hm' (by simp)
    have h₁ := rewind_step gs E c d z hc L R v
    have h₂ := rewind_scan L d (c :: R) z v hmL
    have e : L.reverse ++ d :: c :: R = (d :: L).reverse ++ c :: R := by simp
    rw [e] at h₂
    exact (RunsAny.scan_more0 (physR_cons_ne_nil c R) h₁ h₂).cast rfl rfl
      (by simp only [List.length_cons]; ring)

end steps

/-- **The padding pass.** On a marked tape at rest above any fixed `E`, `passProg gs` restores
the tape, reads exactly `passDraws gs cs` random bits (even after a one) and leaves
`zeros` of them in the register, in exactly `passTime w cs.length (passDraws gs cs)` steps. -/
theorem passProg_runs (gs : List (Group w)) {cs : List (Cell w)} (hcs : Marked cs)
    (E : List Bool) (b : Bool) (v : Stream) :
    Runs (passProg gs) ⟨rest cs E, [], b⟩ v
      ⟨rest cs E, [], zeros (List.replicate (passDraws gs cs) ()) v⟩ (passDraws gs cs)
      (passTime w cs.length (passDraws gs cs)) := by
  have hne : cs ≠ [] := by obtain ⟨m, u, rfl, -⟩ := hcs; simp
  obtain ⟨A, y, rfl⟩ := exists_append_singleton hne
  set K := passDraws gs (A ++ [y])
  have hL : rest (A ++ [y]) E = y.enc.reverse ++ (physL A.reverse ++ E) := by
    simp [rest, physL_cons]
  -- the scan followed by the final decoding, for every stream
  have h34 : ∀ (u : Stream) (b₂ : Bool),
      Runs (.seq (.scan (body gs)) (decodeL 2 fun qs => setBit (qs.getD 1 false)))
        ⟨false :: true :: (physL A.reverse ++ E), physR [y], b₂⟩ u
        ⟨rest (A ++ [y]) E, [], zeros (List.replicate K ()) u⟩ K
        ((A.reverse.length + (A.reverse.reverse ++ [y]).length) * (5 * w + 13) + 2 * K + 1 +
          (4 * 2 + 3)) := by
    intro u b₂
    have h3 := rewind_scan gs E A.reverse y [] true u (by simpa using hcs)
    simp only [List.reverse_reverse, Bool.true_and] at h3
    obtain ⟨b₃, r₃⟩ := h3 b₂
    have h4 := reach_decodeL (f := fun qs => setBit (qs.getD 1 false))
      [true, zeros (List.replicate K ()) u]
      (reach_setBit (zeros (List.replicate K ()) u) (physL (A ++ [y]).reverse ++ E) [])
    obtain ⟨t, ht, r₄⟩ := h4 b₃ (shiftBits K u)
    subst ht
    exact runs_congr (Runs.seq r₃ r₄) (by simp [K]) (by simp [K])
  rw [hL]
  have h1 := RunsAny.of_reach (reach_moveL' (l := y.enc.reverse) (n := w) (by simp)
    (physL A.reverse ++ E) []) v
  have h2 := RunsAny.of_reach (reach_pushL [false, true] (physL A.reverse ++ E)
    (y.enc.reverse.reverse ++ [])) (shiftBits 0 v)
  obtain ⟨b₁, r₁⟩ := h1 b
  obtain ⟨b₂, r₂⟩ := h2 b₁
  have r₃ := h34 (shiftBits 0 (shiftBits 0 v)) b₂
  simp only [List.reverse_reverse, List.append_nil, physR_cons, physR_nil] at r₁ r₂ r₃
  rw [hL] at r₃
  have := Runs.seq r₁ (Runs.seq r₂ r₃)
  rw [shiftBits_zero, shiftBits_zero] at this
  refine runs_congr this (by simp) ?_
  simp only [passTime, List.length_append, List.length_reverse, Nat.add_sub_cancel,
    List.length_cons, List.length_nil]
  ring

/-- The time of `passProg_runs` is linear in the number of cells, uniformly in the stream. -/
theorem passProg_time_le (gs : List (Group w)) {cs : List (Cell w)} (hcs : Marked cs) :
    passTime w cs.length (passDraws gs cs) ≤ (11 * w + 30 + 2 * gs.length) * cs.length := by
  have hne : 1 ≤ cs.length := by obtain ⟨m, u, rfl, -⟩ := hcs; simp
  exact passTime_le hne (passDraws_le gs cs)

end prog

/-! ## Prefix masks: the largest length minus the selected one -/

/-- Tracks paired with the lengths of their masks. -/
def maxLen (ps : List (Fin w × ℕ)) : ℕ := (ps.map Prod.snd).foldr max 0

def selLen : Option (Fin w × ℕ) → ℕ
  | none => 0
  | some p => p.2

/-- Each listed track holds a prefix mask of the given length, as written by `maskOf`. -/
def PrefixMasks (ps : List (Fin w × ℕ)) (cs : List (Cell w)) : Prop :=
  ∀ p ∈ ps, track p.1 cs = List.replicate p.2 true ++ List.replicate (cs.length - p.2) false

def group (ps : List (Fin w × ℕ)) (sel : Option (Fin w × ℕ)) : Group w :=
  ⟨ps.map Prod.fst, sel.map Prod.fst⟩

/-- Shorten every mask by one. -/
def dec1 (p : Fin w × ℕ) : Fin w × ℕ := (p.1, p.2 - 1)

theorem le_maxLen {ps : List (Fin w × ℕ)} {p : Fin w × ℕ} (hp : p ∈ ps) : p.2 ≤ maxLen ps := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    simp only [maxLen, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hp with rfl | hp
    · exact le_max_left _ _
    · exact (ih hp).trans (le_max_right _ _)

theorem maxLen_le {ps : List (Fin w × ℕ)} {n : ℕ} (h : ∀ p ∈ ps, p.2 ≤ n) : maxLen ps ≤ n := by
  induction ps with
  | nil => simp [maxLen]
  | cons q ps ih =>
    simp only [maxLen, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h q (by simp)) (ih fun p hp => h p (by simp [hp]))

theorem maxLen_dec1 (ps : List (Fin w × ℕ)) : maxLen (ps.map dec1) = maxLen ps - 1 := by
  induction ps with
  | nil => simp [maxLen]
  | cons q ps ih =>
    simp only [maxLen, List.map_map, List.map_cons, List.foldr_cons] at ih ⊢
    rw [show (Prod.snd ∘ dec1) = fun p : Fin w × ℕ => p.2 - 1 from rfl] at ih ⊢
    rw [ih, dec1]
    omega

theorem group_dec1 (ps : List (Fin w × ℕ)) (sel : Option (Fin w × ℕ)) :
    group (ps.map dec1) (sel.map dec1) = group ps sel := by
  simp only [group, List.map_map, Option.map_map]
  rfl

theorem cons_eq_prefix {x : Bool} {t : List Bool} {a n : ℕ}
    (h : x :: t = List.replicate a true ++ List.replicate (n + 1 - a) false) :
    x = decide (0 < a) ∧ t = List.replicate (a - 1) true ++ List.replicate (n - (a - 1)) false := by
  cases a with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.sub_zero, List.replicate_succ,
      List.cons.injEq] at h
    simp [h.1, h.2]
  | succ a =>
    rw [show n + 1 - (a + 1) = n - a by omega, List.replicate_succ, List.cons_append,
      List.cons.injEq] at h
    simp [h.1, h.2]

theorem any_prefix {ps : List (Fin w × ℕ)} {c : Cell w}
    (h : ∀ p ∈ ps, c p.1 = decide (0 < p.2)) :
    (ps.map Prod.fst).any (fun j => c j) = decide (0 < maxLen ps) := by
  induction ps with
  | nil => simp [maxLen]
  | cons q ps ih =>
    simp only [List.map_cons, List.any_cons, maxLen, List.foldr_cons] at ih ⊢
    rw [h q (by simp), ih (fun p hp => h p (by simp [hp]))]
    by_cases h1 : 0 < q.2
    · simp [h1]
    · simp [h1]; rfl

/-- **Counting rule for prefix masks.** For one group whose tracks hold prefix masks, the
number of draws is the largest length minus the selected length. -/
theorem passDraws_prefix : ∀ (cs : List (Cell w)) (ps : List (Fin w × ℕ))
    (sel : Option (Fin w × ℕ)), (∀ p, sel = some p → p ∈ ps) → PrefixMasks ps cs →
    passDraws [group ps sel] cs = maxLen ps - selLen sel
  | [], ps, sel, hsel, h => by
    have h0 : ∀ p ∈ ps, p.2 = 0 := fun p hp => by
      have := congrArg List.length (h p hp)
      simp at this; omega
    have : maxLen ps = 0 := Nat.le_zero.1 (maxLen_le (fun p hp => (h0 p hp).le))
    simp [passDraws, this]
  | c :: cs, ps, sel, hsel, h => by
    have hc : ∀ p ∈ ps, c p.1 = decide (0 < p.2) ∧
        track p.1 cs = List.replicate (p.2 - 1) true ++ List.replicate (cs.length - (p.2 - 1)) false :=
      fun p hp => cons_eq_prefix (by simpa using h p hp)
    have ih := passDraws_prefix cs (ps.map dec1) (sel.map dec1)
      (fun p hp => by
        obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
        exact List.mem_map_of_mem (hsel q hq))
      (fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact (hc q hq).2)
    rw [group_dec1, maxLen_dec1] at ih
    have hs : selLen sel ≤ maxLen ps := by
      cases sel with
      | none => simp [selLen]
      | some p => exact le_maxLen (hsel p rfl)
    have hsel' : selBit (sel.map Prod.fst) c = decide (0 < selLen sel) := by
      cases sel with
      | none => simp [selBit, selLen]
      | some p => simp only [selBit, selLen, Option.map_some]; exact (hc p (hsel p rfl)).1
    have hany := any_prefix (c := c) (ps := ps) (fun p hp => (hc p hp).1)
    have hsd : selLen (sel.map dec1) = selLen sel - 1 := by
      cases sel <;> simp [selLen, dec1]
    rw [hsd] at ih
    rw [passDraws, ih]
    simp only [cellDraws, Group.need, group, hany, hsel']
    by_cases h1 : 0 < maxLen ps <;> by_cases h2 : 0 < selLen sel <;> simp [h1, h2] <;> omega

/-! ## The padding of the slot family -/

/-- One group: the mask track of each branch, and the track of the selected branch. -/
def padGroup {k : ℕ} (t : Fin k → Fin w) (a : Option (Fin k)) : Group w :=
  ⟨List.ofFn t, a.map t⟩

/-- **Padding of the fixed-length reference on a prefix-mask layout.** Suppose the tape has,
for every branch `j` of `rs`, a track `t j` holding a prefix mask of length `boxLen` of its box.
For the selected branch `a` (or `none`), the fixed program `passProg [padGroup t a]` reads exactly
`d = Family.pad (Family.longest rs) (a.map (rs[·]))`, restores the tape and leaves `zeros d v` in
the register, in linear time (`passProg_time_le`). -/
theorem padProg_runs [NeZero w] {m : ℕ} (rs : List (Family.Ready m)) (t : Fin rs.length → Fin w)
    (a : Option (Fin rs.length)) {cs : List (Cell w)} (hcs : Marked cs)
    (htr : ∀ j, track (t j) cs = List.replicate (Padding.boxLen rs[j].box) true ++
      List.replicate (cs.length - Padding.boxLen rs[j].box) false)
    (E : List Bool) (b : Bool) (v : Stream) :
    Runs (passProg [padGroup t a]) ⟨rest cs E, [], b⟩ v
      ⟨rest cs E, [], zeros (Family.pad (Family.longest rs) (a.map fun j => rs[j])) v⟩
      (Family.pad (Family.longest rs) (a.map fun j => rs[j])).length
      (passTime w cs.length (Family.pad (Family.longest rs) (a.map fun j => rs[j])).length) := by
  set f : Fin rs.length → Fin w × ℕ := fun j => (t j, Padding.boxLen rs[j].box) with hf
  have hg : group (List.ofFn f) (a.map f) = padGroup t a := by
    simp only [group, padGroup, List.map_ofFn, Option.map_map]
    rfl
  have hcount := passDraws_prefix cs (List.ofFn f) (a.map f)
    (fun p hp => by
      obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 hp
      exact List.mem_ofFn.2 ⟨j, rfl⟩)
    (fun p hp => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
      exact htr j)
  rw [hg] at hcount
  have hmax : maxLen (List.ofFn f) = (Family.longest rs).length := by
    rw [Family.longest_length, maxLen, List.map_ofFn, Padding.payloadLen, List.map_map]
    congr 1
    exact List.ofFn_getElem_eq_map rs (Padding.boxLen ∘ Family.Ready.box)
  have hlen : passDraws [padGroup t a] cs =
      (Family.pad (Family.longest rs) (a.map fun j => rs[j])).length := by
    rw [hcount, hmax]
    cases a with
    | none => simp [selLen, Family.pad]
    | some j => simp [selLen, hf, Family.pad_length]
  have := passProg_runs [padGroup t a] hcs E b v
  rw [hlen, replicate_length_unit] at this
  exact this

/-! ## Regression examples -/

section examples

/-- Cells of width 4: track 0 marks the first cell, tracks 1–3 hold one mask each. -/
private def cell4 (a b c d : Bool) : Cell 4 := ![a, b, c, d]

/-- Masks of lengths 3, 1 and 2 on tracks 1, 2 and 3 over four cells. -/
private def tape4 : List (Cell 4) :=
  [cell4 true true true true, cell4 false true false true, cell4 false true false false,
    cell4 false false false false]

private def g4 (s : Option (Fin 4)) : Group 4 := ⟨[1, 2, 3], s⟩

example : Marked tape4 := ⟨_, _, rfl, rfl, by decide⟩

/-- Several tracks: selecting the mask of length 1 draws `3 - 1` bits. -/
example : passDraws [g4 (some 2)] tape4 = 2 := by decide

/-- Equal length: selecting the longest mask draws nothing. -/
example : passDraws [g4 (some 1)] tape4 = 0 := by decide

/-- Out of range or empty slot: without a selection, all `3` bits are read. -/
example : passDraws [g4 none] tape4 = 3 := by decide

/-- No branch at all: nothing is read. -/
example : passDraws [(⟨[], none⟩ : Group 4)] tape4 = 0 := by decide

/-- A one in the first padding bit: both bits are still read and the flag is cleared. -/
example : zeros (List.replicate (passDraws [g4 (some 2)] tape4) ()) (fun i => decide (i = 0)) =
    false := by decide

/-- The run of the example, with the exact number of bits and steps. -/
example (b : Bool) (v : Stream) :
    Runs (passProg [g4 (some 2)]) ⟨rest tape4 [], [], b⟩ v
      ⟨rest tape4 [], [], zeros (List.replicate 2 ()) v⟩ 2 (passTime 4 4 2) := by
  have := passProg_runs [g4 (some 2)] (cs := tape4) ⟨_, _, rfl, rfl, by decide⟩ [] b v
  rwa [show passDraws [g4 (some 2)] tape4 = 2 by decide] at this

/-- **Componentwise maximum is not the maximum of sums.** Two branches with two mask tracks each,
lengths `(2, 0)` on tracks 1, 2 and `(0, 2)` on tracks 3, 4. Both sums are `2`, so the reference
reads no padding for either branch, but one group per component (maxima `2` and `2`) draws `2`
bits for each of them. -/
private def tape5 : List (Cell 5) :=
  [![true, true, false, false, true], ![false, true, false, false, true],
    ![false, false, false, false, false]]

example : passDraws [⟨[1, 3], some 1⟩, ⟨[2, 4], some 2⟩] tape5 = 2 := by decide

example : passDraws [⟨[1, 3], some 3⟩, ⟨[2, 4], some 4⟩] tape5 = 2 := by decide

end examples

end LinearFiber.MaskPadding
