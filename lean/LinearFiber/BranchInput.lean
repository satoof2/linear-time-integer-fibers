module

public import LinearFiber.InputEncoding
public import LinearFiber.InputConversion
public import LinearFiber.MaskStorage

/-!
# Branch inputs of signed systems from one tape

`Signed.signedExec` runs one fixed program per sign pattern, each on its own placed tape
(`InputEncoding.signedExec_decideCost_runs`); the deterministic time is the sum of these runs.
This file asks what it costs to produce the branch inputs from one tape, and proves:

* **Ordinary encoding.** The ordinary encoding of a branch right-hand side is the encoding of
  `(b, h)` followed by a fixed word (`ordTuple_signRhs`, `length_signSuffix`).
* **Head positions.** Over any run of a fixed program the right stack grows by at most the size
  of the program (`right_length_le_add_progSize`). Hence no fixed program puts a branch tape with
  the head on its first bit in front of anything, starting from the ordinary input
  (`no_prog_front_branchTape`) or from another branch tape (`no_prog_front_branchTape_keep`).
  Branch inputs can only be formed at rest.
* **Reuse at rest.** A *carrier* is a marked tape at rest holding `(b, h)` on some tracks. A fixed
  program turns a carrier into the at-rest input cells of any branch in time linear in its length
  (`enter_reach`): it extends or cuts a fixed number of cells and rewrites every cell once
  (`MaskStorage.Paired.resizeProg`). Nothing is copied to a second region.
* **Trivial branches.** The deterministic phase of a branch with a trivial cone runs on top of any
  fixed contents of the left stack; its output tape `stdOut` is again a carrier (`trivialStep`).
* **Chains.** Fixed programs run any finite sequence of such steps from one carrier, keep every
  result bit in the control and pass the collected bits to a continuation (`Chain.reach`).
  The time is the sum of the step times plus one test per step.
* **All branches trivial.** For a system whose sign branches all have trivial cones, one fixed
  program decides emptiness from one carrier (`allTrivial_reach`): the register tells whether the
  solution set is nonempty, and the time is the sum of the branch times without their initial
  scans plus a linear term per branch (`allTrivialTime_le`).
* **Mixed systems.** For any system the branches with a trivial cone run from one carrier
  (`trivialPart_reach`, `trivialPart_time_le`).
* **Ordinary input.** A carrier is formed from the ordinary encoding of `(b, h)` by the existing
  quadratic conversion (`ordinary_allTrivial`); the remaining work is linear.

## Scope

* Branches with a nontrivial cone are not run from a carrier: their input `Main.inputTape` has
  `padConst * L` cells and the length marker `2 ^ L`, whose construction is quadratic in the
  existing conversion, and the preservation of the carrier tracks by `Main.auxStage` is not shown.
* Each step overwrites the prepared tape of the previous branch; only the last one remains. The
  sampling phase of `Signed.signedExec` reads the prepared tapes of all finite branches, so it is
  not covered.
* No lower bound is claimed for copying a tape to a second region.
-/

@[expose] public section

open Matrix

namespace LinearFiber.BranchInput

open Cost Arithmetic InputEncoding Signed

/-! ## 1. Ordinary encoding of branch right-hand sides -/

theorem ordTuple_eq_flatten : ∀ {k : ℕ} (b : Fin k → ℤ),
    ordTuple b = (List.ofFn fun i => frame (ordBits (b i))).flatten
  | 0, b => by simp [ordTuple]
  | k + 1, b => by
    rw [ordTuple, ordTuple_eq_flatten (fun i => b i.succ), List.ofFn_succ, List.flatten_cons]

theorem ordTuple_append {k l : ℕ} (b : Fin k → ℤ) (c : Fin l → ℤ) :
    ordTuple (Fin.append b c) = ordTuple b ++ ordTuple c := by
  rw [ordTuple_eq_flatten, ordTuple_eq_flatten, ordTuple_eq_flatten, ← List.flatten_append,
    ← List.ofFn_fin_append]
  congr 2
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- The fixed word that the ordinary encoding of a branch right-hand side adds to that of
`(b, h)`: the encodings of `0 ∈ ℤ^m` and of `[σ]`. -/
def signSuffix {m : ℕ} (σ : Fin m → Bool) : List Bool :=
  ordTuple (0 : Fin m → ℤ) ++ ordTuple (signInd σ)

theorem ordTuple_signRhs {k l m : ℕ} (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) :
    ordTuple (signRhs b h σ) = ordTuple (Fin.append b h) ++ signSuffix σ := by
  simp [signRhs, ordTuple_append, signSuffix]

theorem length_ordTuple_eq {k : ℕ} (b : Fin k → ℤ) :
    (ordTuple b).length = ∑ i, (2 * intLen (b i) + 2) := by
  rw [ordTuple_eq_flatten, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  simp [length_frame, length_ordBits]

/-- Each coordinate costs `4` bits, each negative sign `2` more. -/
theorem length_signSuffix {m : ℕ} (σ : Fin m → Bool) :
    (signSuffix σ).length = 8 * m + 2 * (Finset.univ.filter fun i => σ i = true).card := by
  rw [signSuffix, List.length_append, length_ordTuple_eq, length_ordTuple_eq]
  have h1 : ∀ i : Fin m, 2 * intLen ((0 : Fin m → ℤ) i) + 2 = 4 := fun i => by
    simp [intLen]
  have h2 : ∀ i : Fin m, 2 * intLen (signInd σ i) + 2 = 4 + 2 * if σ i = true then 1 else 0 :=
    fun i => by cases hσ : σ i <;> simp [signInd, intLen, hσ]
  simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
  ring

example : signSuffix ![true] = [true, false, false, false, true, false, true, true, false, false] :=
  by decide
example : signSuffix ![false] = [true, false, false, false, true, false, false, false] := by
  decide
example : (signSuffix (fun _ : Fin 0 => true)) = [] := rfl

/-! ## 2. Head positions

`InputConversion.runs_size_or_right_le` says that a run of a fixed program is either short or
ends with a short right stack. Combined with the growth bound per step, the right stack grows by
at most `progSize p` over any run. -/

open InputConversion (progSize runs_size_or_right_le runs_right_length_le_add ordInput)

theorem right_length_le_add_progSize {p : Prog} {s t : Tape} {ω : Stream} {n c : ℕ}
    (h : Runs p s ω t n c) : t.right.length ≤ s.right.length + progSize p := by
  rcases runs_size_or_right_le h with hc | hr
  · have := runs_right_length_le_add h
    omega
  · omega

/-- A family of target tapes whose right stack exceeds that of the start by more than any
constant cannot be reached by one fixed program. -/
theorem no_prog_of_right_unbounded {X : Type*} (start target : X → Tape)
    (hu : ∀ C : ℕ, ∃ x, (start x).right.length + C < (target x).right.length) :
    ¬ ∃ p : Prog, ∀ x (ω : Stream), ∃ n c, Runs p (start x) ω (target x) n c := by
  rintro ⟨p, hp⟩
  obtain ⟨x, hx⟩ := hu (progSize p)
  obtain ⟨n, c, h⟩ := hp x (fun _ => false)
  have := right_length_le_add_progSize h
  omega

section HeadPosition

variable {k l m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)

/-- Every branch tape has at least six bits per bit of `inputLen (b, h)`. -/
theorem six_mul_le_length_branchTape (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) :
    6 * inputLen (Fin.append b h) ≤ (branchTape A H b h σ).right.length := by
  have hs := inputLen_le_signRhs b h σ
  unfold branchTape
  split_ifs
  · rw [length_prepInput]
    have := le_W (signMat A H σ)
    exact (Nat.mul_le_mul (by omega) hs)
  · rw [length_mainInput]
    have hW := le_W_auxMat (signMat A H σ)
    have hP := one_le_padConst (signMat A H σ)
    calc 6 * inputLen (Fin.append b h)
        ≤ 6 * (Main.padConst (signMat A H σ) * inputLen (signRhs b h σ)) :=
          Nat.mul_le_mul_left _ (hs.trans (Nat.le_mul_of_pos_left _ hP))
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- Inputs `(b, h)` of arbitrarily large length, when `k + l ≥ 1`. -/
theorem exists_large (hkl : 0 < k + l) (n : ℕ) :
    ∃ (b : Fin k → ℤ) (h : Fin l → ℤ), n ≤ inputLen (Fin.append b h) := by
  refine ⟨fun i => InputConversion.largeTuple (k + l) n (Fin.castAdd l i),
    fun i => InputConversion.largeTuple (k + l) n (Fin.natAdd k i), ?_⟩
  have e : Fin.append (fun i => InputConversion.largeTuple (k + l) n (Fin.castAdd l i))
      (fun i => InputConversion.largeTuple (k + l) n (Fin.natAdd k i)) =
      InputConversion.largeTuple (k + l) n := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp
  rw [e]
  exact InputConversion.n_le_inputLen_largeTuple hkl n

/-- From the ordinary input of `(b, h)`, no fixed program ends with the head on the first bit of
the tape of a branch `σ`, whatever follows it on the right and whatever lies on the left. -/
theorem no_prog_front_branchTape (hkl : 0 < k + l) (σ : Fin m → Bool)
    (left : (Fin k → ℤ) → (Fin l → ℤ) → List Bool)
    (after : (Fin k → ℤ) → (Fin l → ℤ) → List Bool) :
    ¬ ∃ p : Prog, ∀ (b : Fin k → ℤ) (h : Fin l → ℤ) (ω : Stream), ∃ n c,
      Runs p (ordInput (Fin.append b h)) ω
        ⟨left b h, (branchTape A H b h σ).right ++ after b h, false⟩ n c := by
  rintro ⟨p, hp⟩
  refine no_prog_of_right_unbounded (X := (Fin k → ℤ) × (Fin l → ℤ))
    (fun x => ordInput (Fin.append x.1 x.2))
    (fun x => ⟨left x.1 x.2, (branchTape A H x.1 x.2 σ).right ++ after x.1 x.2, false⟩)
    (fun C => ?_) ⟨p, fun x ω => hp x.1 x.2 ω⟩
  obtain ⟨b, h, hL⟩ := exists_large hkl (C + 1)
  refine ⟨(b, h), ?_⟩
  have h1 := (length_ordTuple_bounds (Fin.append b h)).2
  have h2 := six_mul_le_length_branchTape A H b h σ
  simp only [ordInput, List.length_append]
  omega

/-- Starting from the placed tape of one branch, no fixed program puts the tape of a branch `τ`
with the head on its first bit in front of the original tape: keeping a placed copy is not free
even when the number of branches is fixed. -/
theorem no_prog_front_branchTape_keep (hkl : 0 < k + l) (σ τ : Fin m → Bool)
    (left : (Fin k → ℤ) → (Fin l → ℤ) → List Bool) :
    ¬ ∃ p : Prog, ∀ (b : Fin k → ℤ) (h : Fin l → ℤ) (ω : Stream), ∃ n c,
      Runs p (branchTape A H b h σ) ω
        ⟨left b h, (branchTape A H b h τ).right ++ (branchTape A H b h σ).right, false⟩ n c := by
  rintro ⟨p, hp⟩
  refine no_prog_of_right_unbounded (X := (Fin k → ℤ) × (Fin l → ℤ))
    (fun x => branchTape A H x.1 x.2 σ)
    (fun x => ⟨left x.1 x.2, (branchTape A H x.1 x.2 τ).right ++
      (branchTape A H x.1 x.2 σ).right, false⟩)
    (fun C => ?_) ⟨p, fun x ω => hp x.1 x.2 ω⟩
  obtain ⟨b, h, hL⟩ := exists_large hkl (C + 1)
  refine ⟨(b, h), ?_⟩
  have h2 := six_mul_le_length_branchTape A H b h τ
  simp only [List.length_append]
  omega

end HeadPosition

/-! ## 3. Carriers and the at-rest branch layouts

A carrier holds a tuple `v` on some tracks of a marked tape at rest, with `inputLen v + off`
cells. The input cells of a branch are a cellwise image of a carrier of the right length: the
marker is kept, every right-hand-side track is a carried track, all `false` (the value `0`) or the
marker itself (the value `1`, whose two's complement is `1 0 0 …`). -/

section Carrier

/-- Where a coordinate of a branch right-hand side comes from. -/
inductive Src (K : ℕ)
  | copy (j : Fin K)
  | zero
  | unit
  deriving DecidableEq

/-- The value of a coordinate. -/
def Src.val {K : ℕ} (v : Fin K → ℤ) : Src K → ℤ
  | .copy j => v j
  | .zero => 0
  | .unit => 1

/-- A carrier format: cells of `w` tracks, the coordinate `j` on track `src j`, and
`inputLen v + off` cells. -/
structure Carrier (K : ℕ) where
  w : ℕ
  nz : NeZero w
  src : Fin K → Fin w
  src_ne : ∀ j, src j ≠ 0
  off : ℕ

attribute [instance] Carrier.nz

variable {K : ℕ}

/-- The tape `cs` carries `v` in the format `C`. -/
def Carrier.Holds (C : Carrier K) (v : Fin K → ℤ) (cs : List (Cell C.w)) : Prop :=
  Marked cs ∧ cs.length = inputLen v + C.off ∧ ∀ j, num (C.src j) cs = v j

/-- The bit of a target coordinate read from a carrier cell. -/
def Src.bit (C : Carrier K) (c : Cell C.w) : Src K → Bool
  | .copy j => c (C.src j)
  | .zero => false
  | .unit => c 0

/-- The cell of the target layout made from one carrier cell. -/
def specCell {k' : ℕ} (C : Carrier K) (spec : Fin k' → Src K) (W' : ℕ) [NeZero W']
    (c : Cell C.w) : Cell W' :=
  fun tr => if tr = 0 then c 0
    else if hlt : tr.val - 1 < k' then (spec ⟨tr.val - 1, hlt⟩).bit C c else false

theorem marked_getElem_zero {w : ℕ} [NeZero w] {cs : List (Cell w)} (h : Marked cs) (i : ℕ)
    (hi : i < cs.length) : cs[i] 0 = decide (i = 0) := by
  obtain ⟨m, u, rfl, hm, hu⟩ := h
  cases i with
  | zero => simp [hm]
  | succ i => simpa using hu _ (List.getElem_mem (l := u) (by simpa using hi))

theorem marked_take {w : ℕ} [NeZero w] {cs : List (Cell w)} (h : Marked cs) {n : ℕ}
    (hn : 0 < n) : Marked (cs.take n) := by
  obtain ⟨m, u, rfl, hm, hu⟩ := h
  obtain ⟨n, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  exact ⟨m, u.take n, rfl, hm, fun c hc => hu c (List.mem_of_mem_take hc)⟩

theorem take_tcBits : ∀ {n N : ℕ} (v : ℤ), n ≤ N → (tcBits N v).take n = tcBits n v
  | 0, _, v, _ => by simp [tcBits]
  | n + 1, N + 1, v, h => by simp [tcBits, take_tcBits (v / 2) (show n ≤ N by omega)]
  | _ + 1, 0, _, h => absurd h (by omega)

theorem tcBits_one (n : ℕ) : tcBits (n + 1) 1 = true :: List.replicate n false := by
  simp [tcBits, tcBits_zero_right]

theorem getD_replicate_false (n i : ℕ) : (List.replicate n false)[i]?.getD false = false := by
  rw [List.getElem?_replicate]; split <;> rfl

/-- **Branch cells from a carrier.** On a marked tape of `n` cells whose carried tracks are the
`n`-bit two's complement of `v`, the cellwise map gives the layout of the target right-hand
side. -/
theorem map_specCell {k' : ℕ} (C : Carrier K) (spec : Fin k' → Src K) (W' : ℕ) [NeZero W']
    (v : Fin K → ℤ) {n : ℕ} {cs : List (Cell C.w)} (hm : Marked cs) (hl : cs.length = n)
    (ht : ∀ j, track (C.src j) cs = tcBits n (v j)) :
    cs.map (specCell C spec W') = InputConversion.rhsLayout W' n (fun r => (spec r).val v) := by
  unfold InputConversion.rhsLayout
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  have hi : i < cs.length := by simpa using h1
  have hin : i < n := hl ▸ hi
  funext tr
  rw [List.getElem_map, List.getElem_ofFn]
  simp only [specCell]
  by_cases h0 : tr = 0
  · simp [h0, marked_getElem_zero hm i hi]
  · simp only [h0, ite_false]
    by_cases hlt : tr.val - 1 < k'
    · simp only [hlt, dite_true]
      cases spec ⟨tr.val - 1, hlt⟩ with
      | copy j =>
        simp [Src.bit, Src.val, ← ht j, track, List.getD_eq_getElem?_getD, hi]
      | zero => simp [Src.bit, Src.val, tcBits_zero_right, getD_replicate_false]
      | unit =>
        obtain ⟨n, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
        rw [Src.bit, Src.val, marked_getElem_zero hm i hi, tcBits_one]
        cases i <;> simp [getD_replicate_false]
    · simp [hlt]

/-! ### Cutting cells at rest -/

/-- Remove the top `q` cells of `w` tracks from a tape at rest. -/
def cutProg (w q : ℕ) : Prog := .seq (moveL (w * q)) (.scan (.step .pop))

theorem scan_pop (L R : List Bool) :
    Reach (.scan (.step .pop)) L R (At L []) (2 * R.length + 1) := by
  induction R with
  | nil => exact Reach.scan_done _ L
  | cons x R ih =>
    have h := Reach.scan_more (by simp)
      (Reach.step .pop (L := L) (R := x :: R) (L' := L) (R' := R) fun _ => ⟨rfl, rfl⟩) ih
    exact h.mono (fun _ h => h) (by simp; ring)

theorem cutProg_reach {w : ℕ} (cs ds : List (Cell w)) (E : List Bool) :
    Reach (cutProg w ds.length) (rest (cs ++ ds) E) [] (At (rest cs E) [])
      (3 * (w * ds.length) + 1) := by
  have e : rest (cs ++ ds) E = (physR ds).reverse ++ rest cs E := by
    simp [rest_eq, physR_append]
  have h₁ := reach_moveL (physR ds).reverse (rest cs E) []
  rw [List.length_reverse, length_physR, List.reverse_reverse, List.append_nil] at h₁
  have h₂ := scan_pop (rest cs E) (physR ds)
  rw [length_physR] at h₂
  rw [e]
  exact (h₁.seq h₂).mono (fun _ h => h) (by ring)

/-! ### Entering a branch layout -/

variable {k' : ℕ}

/-- From a carrier in format `C`, form the layout of `spec` on `inputLen v + d` cells: extend or
cut a fixed number of cells, then rewrite every cell. -/
def enterProg (C : Carrier K) (spec : Fin k' → Src K) (W' : ℕ) [NeZero W'] (d : ℕ) : Prog :=
  .seq (Prepare.extendManyStage (w := C.w) (d - C.off)).prog
    (.seq (cutProg C.w (C.off - d)) (MaskStorage.Paired.resizeProg (specCell C spec W')))

/-- Bit time of `enterProg` when `L = inputLen v`. -/
def enterTime (C : Carrier K) (W' d L : ℕ) : ℕ :=
  ((d - C.off) * (8 * C.w + 3) + 3) + (3 * (C.w * (C.off - d)) + 1) +
    MaskStorage.Paired.resizeTime C.w W' (L + d)

theorem enter_reach (C : Carrier K) (spec : Fin k' → Src K) (W' : ℕ) [NeZero W'] (d : ℕ)
    {v : Fin K → ℤ} {cs : List (Cell C.w)} (hc : C.Holds v cs) (E : List Bool) :
    Reach (enterProg C spec W' d) (rest cs E) []
      (At (rest (InputConversion.rhsLayout W' (inputLen v + d) (fun r => (spec r).val v)) E) [])
      (enterTime C W' d (inputLen v)) := by
  obtain ⟨hm, hl, hv⟩ := hc
  set S := Prepare.extendManyStage (w := C.w) (d - C.off)
  set cs₁ := S.out cs
  have hm₁ : Marked cs₁ := S.marked cs hm
  have hl₁ : cs₁.length = inputLen v + C.off + (d - C.off) := by
    rw [Prepare.extendManyStage_length _ hm, hl]
  have hv₁ : ∀ j, num (C.src j) cs₁ = v j := fun j => by
    rw [Prepare.extendManyStage_num _ hm (C.src_ne j), hv j]
  set n := inputLen v + d
  have hL := one_le_inputLen v
  have hdrop : (cs₁.drop n).length = C.off - d := by rw [List.length_drop, hl₁]; omega
  have hmt : Marked (cs₁.take n) := marked_take hm₁ (by omega)
  have hlt : (cs₁.take n).length = n := by rw [List.length_take, hl₁]; omega
  have htr : ∀ j, track (C.src j) (cs₁.take n) = tcBits n (v j) := fun j => by
    have e : tcBits cs₁.length (v j) = track (C.src j) cs₁ :=
      InputConversion.tcBits_eq_of_sval (by simp [track]) (by omega) (hv₁ j)
    rw [track, List.map_take, ← track, ← e, take_tcBits _ (by omega)]
  have h₀ : Reach S.prog (rest cs E) [] (At (rest (cs₁.take n ++ cs₁.drop n) E) [])
      ((d - C.off) * (8 * C.w + 3) + 3) := by
    rw [List.take_append_drop]
    refine (S.reach cs E hm).mono (fun t ht => by subst ht; exact ⟨rfl, rfl⟩) ?_
    exact Prepare.extendManyStage_time _ _
  have h₁ := cutProg_reach (cs₁.take n) (cs₁.drop n) E
  rw [hdrop] at h₁
  have h₂ := MaskStorage.Paired.resizeProg_reach (specCell C spec W') hmt E
  rw [map_specCell C spec W' v hmt hlt htr, hlt] at h₂
  exact (h₀.seq (h₁.seq h₂)).mono (fun _ h => h) (by simp [enterTime, n]; ring)

end Carrier

/-! ## 4. Steps and chains

A step runs from any carrier in one format to a carrier in another, on top of any fixed contents
`E` of the left stack, and leaves a result bit in the register. A chain of steps is compiled into
one fixed program: after each step the program branches on the register, so every result bit is
kept in the control and the next step starts from the carrier left by the previous one. The
program text depends only on the steps (it doubles with each step), never on the input. -/

section Chain

variable {K : ℕ}

/-- A step from carriers in format `C` to carriers in format `D`. -/
structure Step (C D : Carrier K) where
  prog : Prog
  bit : (Fin K → ℤ) → Bool
  time : (Fin K → ℤ) → ℕ
  reach : ∀ v cs, C.Holds v cs → ∀ E : List Bool, ∃ ds, D.Holds v ds ∧
    Reach prog (rest cs E) [] (· = ⟨rest ds E, [], bit v⟩) (time v)

/-- A finite sequence of composable steps. -/
inductive Chain : Carrier K → Type
  | nil (C : Carrier K) : Chain C
  | cons {C D : Carrier K} (s : Step C D) (ch : Chain D) : Chain C

namespace Chain

/-- The fixed program: run the steps and pass the list of result bits to the continuation. -/
def prog : {C : Carrier K} → Chain C → (List Bool → Prog) → Prog
  | _, .nil _, k => k []
  | _, .cons s ch, k =>
    .seq s.prog (.branch (ch.prog fun bs => k (true :: bs)) (ch.prog fun bs => k (false :: bs)))

/-- The result bits, in order. -/
def bits : {C : Carrier K} → Chain C → (Fin K → ℤ) → List Bool
  | _, .nil _, _ => []
  | _, .cons s ch, v => s.bit v :: ch.bits v

/-- Total time of the steps and of one register test per step. -/
def time : {C : Carrier K} → Chain C → (Fin K → ℤ) → ℕ
  | _, .nil _, _ => 0
  | _, .cons s ch, v => s.time v + 1 + ch.time v

/-- The format of the final carrier. -/
def last : {C : Carrier K} → Chain C → Carrier K
  | C, .nil _ => C
  | _, .cons _ ch => ch.last

/-- The number of steps. -/
def length : {C : Carrier K} → Chain C → ℕ
  | _, .nil _ => 0
  | _, .cons _ ch => ch.length + 1

theorem length_bits {C : Carrier K} (ch : Chain C) (v : Fin K → ℤ) :
    (ch.bits v).length = ch.length := by
  induction ch with
  | nil => rfl
  | cons s ch ih => simp [bits, length, ih]

/-- **Running a chain.** From a carrier of `v`, the program runs every step, keeps the result
bits and continues with the continuation on the final carrier; the time is that of the steps,
one test per step and the continuation. -/
theorem reach {C : Carrier K} (ch : Chain C) (k : List Bool → Prog) {v : Fin K → ℤ}
    {cs : List (Cell C.w)} (hc : C.Holds v cs) (E : List Bool) {P : Tape → Prop} {c : ℕ}
    (hk : ∀ ds, ch.last.Holds v ds → Reach (k (ch.bits v)) (rest ds E) [] P c) :
    Reach (ch.prog k) (rest cs E) [] P (ch.time v + c) := by
  induction ch generalizing k with
  | nil C =>
    exact (hk cs hc).mono (fun _ h => h) (by simp [time])
  | cons s ch ih =>
    intro b ω
    obtain ⟨ds, hds, hr⟩ := s.reach v cs hc E
    obtain ⟨t₁, rfl, r₁⟩ := hr b ω
    have hk' : ∀ ds', ch.last.Holds v ds' →
        Reach ((fun bs => k (s.bit v :: bs)) (ch.bits v)) (rest ds' E) [] P c := hk
    obtain ⟨t₂, hP, r₂⟩ := ih (fun bs => k (s.bit v :: bs)) hds hk' (s.bit v) (shiftBits 0 ω)
    have rb : Runs (.branch (ch.prog fun bs => k (true :: bs)) (ch.prog fun bs => k (false :: bs)))
        ⟨rest ds E, [], s.bit v⟩ (shiftBits 0 ω) t₂ 0 (ch.time v + c + 1) := by
      apply Runs.branch
      cases hb : s.bit v
      · simpa [hb] using r₂
      · simpa [hb] using r₂
    exact ⟨t₂, hP, runs_congr (Runs.seq r₁ rb) rfl (by simp only [time]; ring)⟩

end Chain

end Chain

/-! ## 5. Trivial branches on top of fixed contents -/

section Trivial

open Prepare in
/-- The right-hand-side tracks survive the preparation stage. -/
theorem preserves_prepareStage_rhs {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ) :
    Preserves (prepareStage E) (fun tr => ∃ r : Fin k, tr =
      trackIdx (Track.rhs r : Track k m (Branches.kernelDim E) (Partition.maxBoxCount E))) := by
  unfold prepareStage
  refine (preserves_affine _ _ _ _ _ ?_).seq ((preserves_seqList _ _ ?_).seq
    (((preserves_nodeStage E _ _ _).mono fun j hj => Or.inl hj).seq (preserves_zero _ _).not))
  · rintro ⟨r, hr⟩
    exact absurd (trackIdx_injective hr) (by simp)
  · intro S hS
    obtain ⟨idx, -, rfl⟩ := List.mem_map.1 hS
    refine preserves_affine _ _ _ _ _ ?_
    rintro ⟨r, hr⟩
    exact absurd (trackIdx_injective hr) (by simp)

variable {k m : ℕ} (E : Matrix (Fin k) (Fin m) ℤ)

/-- The deterministic phase of the bounded standard form (`Bounded.stdProg`) without its
initial scan. -/
noncomputable def tailProg : Prog :=
  .seq (Prepare.fullPrepareStage E).prog (.seq (Bounded.postStage E).prog
    (.seq (Bounded.widenProg (w := Prepare.W E) (Bounded.trialExtra E)) (Bounded.regStage E).prog))

/-- Its exact bit time. -/
noncomputable def tailTime (h : Fin k → ℤ) : ℕ :=
  (Prepare.fullPrepareStage E).time (Bounded.inTape E h) +
    (Bounded.postStage E).time (Bounded.prepCells E h) +
    Bounded.widenTime (Prepare.W E) (Bounded.trialExtra E) (Bounded.postCells E h).length +
    (Bounded.regStage E).time (Bounded.stdOut E h)

theorem stdTime_eq (h : Fin k → ℤ) :
    Bounded.stdTime E h = (2 * (Prepare.W E * inputLen h) + 1) + tailTime E h := by
  simp only [Bounded.stdTime, tailTime]
  ring

theorem rhsLayout_eq_inTape (h : Fin k → ℤ) :
    InputConversion.rhsLayout (Prepare.W E) (inputLen h) h = Bounded.inTape E h := rfl

/-- The tail runs on top of any fixed contents `L` of the left stack and leaves the prepared tape
and the emptiness bit. -/
theorem tail_reach (h : Fin k → ℤ) (L : List Bool) :
    Reach (tailProg E) (rest (Bounded.inTape E h) L) []
      (· = ⟨rest (Bounded.stdOut E h) L, [], decide (Partition.partitionBoxes E h ≠ [])⟩)
      (tailTime E h) := by
  have r₁ := (Prepare.fullPrepareStage E).reach _ L (Bounded.marked_inTape E h)
  have r₂ := (Bounded.postStage E).reach _ L (Bounded.marked_prepCells E h)
  have r₃ := Bounded.widenProg_reach (w := Prepare.W E) (Bounded.trialExtra E)
    (Bounded.marked_postCells E h) L
  have r₄ := (Bounded.regStage E).reach _ L (Bounded.marked_stdOut E h)
  rw [Bounded.regStage_out, Bounded.regStage_bit] at r₄
  have a₁ : Reach (Prepare.fullPrepareStage E).prog (rest (Bounded.inTape E h) L) []
      (At (rest (Bounded.prepCells E h) L) []) _ :=
    r₁.mono (fun t ht => by subst ht; exact ⟨rfl, rfl⟩) rfl
  have a₂ : Reach (Bounded.postStage E).prog (rest (Bounded.prepCells E h) L) []
      (At (rest (Bounded.postCells E h) L) []) _ :=
    r₂.mono (fun t ht => by subst ht; exact ⟨rfl, rfl⟩) rfl
  exact (a₁.seq (a₂.seq (r₃.seq r₄))).mono (fun _ h => h) (by simp only [tailTime]; ring)

end Trivial

/-! ## 6. Signed systems: one carrier for the trivial branches -/

section SignedSteps

variable {k l m : ℕ}

/-- The components `b` and `h` of a tuple on `k + l` coordinates. -/
def bOf (v : Fin (k + l) → ℤ) : Fin k → ℤ := fun i => v (Fin.castAdd l i)
def hOf (v : Fin (k + l) → ℤ) : Fin l → ℤ := fun i => v (Fin.natAdd k i)

theorem append_bOf_hOf (v : Fin (k + l) → ℤ) : Fin.append (bOf v) (hOf v) = v := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [bOf, hOf]

/-- The right-hand side `(b, h, 0, [σ])` of the branch `σ` read from `(b, h)`. -/
def signSpec (σ : Fin m → Bool) : Fin (k + l + m + m) → Src (k + l) :=
  Fin.append (Fin.append (fun j => Src.copy j) fun _ => Src.zero)
    fun i => if σ i then Src.unit else Src.zero

theorem signSpec_val (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) :
    (fun r => (signSpec (k := k) (l := l) σ r).val (Fin.append b h)) = signRhs b h σ := by
  funext r
  refine Fin.addCases (fun r => ?_) (fun i => ?_) r
  · refine Fin.addCases (fun r => ?_) (fun i => ?_) r
    · simp [signSpec, signRhs, Src.val]
    · simp [signSpec, signRhs, Src.val]
  · cases hσ : σ i <;> simp [signSpec, signRhs, signInd, Src.val, hσ]

/-- The fixed number of cells that the branch `σ` adds to `inputLen (b, h)`. -/
def signOff (σ : Fin m → Bool) : ℕ := inputLen (0 : Fin m → ℤ) + inputLen (signInd σ) - 2

theorem inputLen_signRhs_eq (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) :
    inputLen (signRhs b h σ) = inputLen (Fin.append b h) + signOff σ := by
  have h1 := inputLen_append (Fin.append (Fin.append b h) (0 : Fin m → ℤ)) (signInd σ)
  have h2 := inputLen_append (Fin.append b h) (0 : Fin m → ℤ)
  have h3 := one_le_inputLen (signInd σ)
  have h4 := one_le_inputLen (0 : Fin m → ℤ)
  unfold signRhs signOff
  omega

variable (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)

instance neZero_WW {k' m' : ℕ} (E : Matrix (Fin k') (Fin m') ℤ) : NeZero (Bounded.WW E) :=
  ⟨(Nat.add_pos_left (NeZero.pos (Prepare.W E)) _).ne'⟩

/-- The track of the coordinate `j` of `(b, h)` in the prepared tape of the branch `σ`. -/
noncomputable def stdSrc (σ : Fin m → Bool) (j : Fin (k + l)) : Fin (Bounded.WW (signMat A H σ)) :=
  Fin.castAdd _ (Prepare.trackIdx (Prepare.Track.rhs (Fin.castAdd m (Fin.castAdd m j)) :
    Prepare.Track (k + l + m + m) (m + m + m + l) (Branches.kernelDim (signMat A H σ))
      (Partition.maxBoxCount (signMat A H σ))))

theorem stdSrc_ne (σ : Fin m → Bool) (j : Fin (k + l)) : stdSrc A H σ j ≠ 0 := by
  intro e
  have := congrArg Fin.val e
  simp [stdSrc, Prepare.trackIdx] at this

/-- The prepared tape `stdOut` of a branch carries `(b, h)` on its right-hand-side tracks. -/
noncomputable abbrev stdCarrier (σ : Fin m → Bool) : Carrier (k + l) where
  w := Bounded.WW (signMat A H σ)
  nz := inferInstance
  src := stdSrc A H σ
  src_ne := stdSrc_ne A H σ
  off := signOff σ + Prepare.headroom (signMat A H σ) + (Bounded.slotMargin (signMat A H σ) + 1)

theorem stdCarrier_holds (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool) :
    (stdCarrier A H σ).Holds (Fin.append b h)
      (Bounded.stdOut (signMat A H σ) (signRhs b h σ)) := by
  refine ⟨Bounded.marked_stdOut _ _, ?_, fun j => ?_⟩
  · rw [Bounded.length_stdOut, inputLen_signRhs_eq]
    simp only
    omega
  · have hne : Prepare.trackIdx (Prepare.Track.rhs (Fin.castAdd m (Fin.castAdd m j)) :
        Prepare.Track (k + l + m + m) (m + m + m + l) (Branches.kernelDim (signMat A H σ))
          (Partition.maxBoxCount (signMat A H σ))) ≠ 0 := Prepare.trackIdx_ne_zero (by simp)
    have hm := (Prepare.extendManyStage (w := Prepare.W (signMat A H σ))
      (Prepare.headroom (signMat A H σ))).marked _ (Bounded.marked_inTape _ (signRhs b h σ))
    show num (stdSrc A H σ j) _ = _
    rw [stdSrc, Bounded.stdOut, Bounded.num_castAdd_map_widenCell,
      Bounded.num_postCells_of_ne _ _ hne
        (fun idx t e => absurd (Prepare.trackIdx_injective e) (by simp)),
      Bounded.prepCells_eq, (preserves_prepareStage_rhs _).num_eq hm ⟨_, rfl⟩,
      Prepare.extendManyStage_num _ (Bounded.marked_inTape _ _) hne, Bounded.inTape,
      Prepare.num_initTape_rhs _ _ _ _ (one_le_inputLen _) _ _ (inRange_inputLen _ _)]
    simp [signRhs]

/-- **One trivial branch from a carrier.** Form the input cells of the branch `σ` at rest, then
run the deterministic phase of the bounded standard form without its initial scan. The result
bit tells whether some box was retained, the new carrier is the prepared tape. -/
noncomputable def trivialStep (C : Carrier (k + l)) (σ : Fin m → Bool) :
    Step C (stdCarrier A H σ) where
  prog := .seq (enterProg C (signSpec σ) (Prepare.W (signMat A H σ)) (signOff σ))
    (tailProg (signMat A H σ))
  bit v := decide (Partition.partitionBoxes (signMat A H σ) (signRhs (bOf v) (hOf v) σ) ≠ [])
  time v := enterTime C (Prepare.W (signMat A H σ)) (signOff σ) (inputLen v) +
    tailTime (signMat A H σ) (signRhs (bOf v) (hOf v) σ)
  reach v cs hc L := by
    have e₁ := enter_reach C (signSpec σ) (Prepare.W (signMat A H σ)) (signOff σ) hc L
    have hv : (fun j => (signSpec (k := k) (l := l) σ j).val v) = signRhs (bOf v) (hOf v) σ := by
      conv_lhs => rw [← append_bOf_hOf v]
      exact signSpec_val _ _ σ
    have hn : inputLen v + signOff σ = inputLen (signRhs (bOf v) (hOf v) σ) := by
      rw [inputLen_signRhs_eq, append_bOf_hOf]
    rw [hv, hn, rhsLayout_eq_inTape] at e₁
    refine ⟨Bounded.stdOut (signMat A H σ) (signRhs (bOf v) (hOf v) σ), ?_,
      e₁.seq (tail_reach _ _ L)⟩
    have := stdCarrier_holds A H (bOf v) (hOf v) σ
    rwa [append_bOf_hOf] at this

open Classical in
/-- On a trivial cone the result bit is the nonemptiness of the branch fiber, and the time of the
whole bounded standard form is the time charged for the branch in `Signed.signedExec`. -/
theorem trivial_bit_time (b : Fin k → ℤ) (h : Fin l → ℤ) (σ : Fin m → Bool)
    (hσ : trivialBranch A H σ = true) :
    decide (Partition.partitionBoxes (signMat A H σ) (signRhs b h σ) ≠ []) =
        decide (branchFiber A H b h σ).Nonempty ∧
      Bounded.stdTime (signMat A H σ) (signRhs b h σ) = (ingredients A H).branchTime b h σ := by
  have r₁ := Bounded.stdProg_runs (signMat A H σ) (signRhs b h σ) (fun _ => false)
  have r₂ := (branch_runs b h σ (fun _ => false)).1 hσ
  obtain ⟨e, -, et⟩ := r₁.unique r₂
  exact ⟨(congrArg Tape.bit e).symm, et.symm⟩

end SignedSteps

/-! ## 7. All branches of one system from one carrier -/

section AllTrivial

variable {k l m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)

theorem bOf_append (b : Fin k → ℤ) (h : Fin l → ℤ) : bOf (Fin.append b h) = b := by
  funext i; simp [bOf]

theorem hOf_append (b : Fin k → ℤ) (h : Fin l → ℤ) : hOf (Fin.append b h) = h := by
  funext i; simp [hOf]

/-- Trivial steps for a list of sign patterns, from a carrier in format `C`; each step starts from
the prepared tape of the previous branch. -/
noncomputable def trivialChain : (C : Carrier (k + l)) → List (Fin m → Bool) → Chain C
  | C, [] => .nil C
  | C, σ :: τs => .cons (trivialStep A H C σ) (trivialChain (stdCarrier A H σ) τs)

theorem trivialChain_bits (C : Carrier (k + l)) (τs : List (Fin m → Bool))
    (v : Fin (k + l) → ℤ) :
    (trivialChain A H C τs).bits v = τs.map fun σ =>
      decide (Partition.partitionBoxes (signMat A H σ) (signRhs (bOf v) (hOf v) σ) ≠ []) := by
  induction τs generalizing C with
  | nil => rfl
  | cons σ τs ih => simp only [trivialChain, Chain.bits, List.map_cons, ih]; rfl

/-- **One program for all branches.** Run every sign pattern from one carrier, then set the
register to whether some branch retained a box. -/
noncomputable def allProg (C : Carrier (k + l)) : Prog :=
  (trivialChain A H C (allSigns m)).prog fun bs => setBit (bs.any id)

/-- Its exact bit time. -/
noncomputable def allTime (C : Carrier (k + l)) (v : Fin (k + l) → ℤ) : ℕ :=
  (trivialChain A H C (allSigns m)).time v + 3

theorem ineqSet_finite_of_allTrivial (hall : ∀ σ, trivialBranch A H σ = true)
    (b : Fin k → ℤ) (h : Fin l → ℤ) : (ineqSet A H b h).Finite := by
  rw [← image_conv_iUnion]
  exact (Set.finite_iUnion fun σ => Cone.fiber_finite (hall σ)).image _

open Classical in
/-- If every sign branch has a trivial cone, `Signed.signedExec` answers `finite` or `empty`
according to whether the solution set is nonempty. -/
theorem signedExec_decision_of_allTrivial (hall : ∀ σ, trivialBranch A H σ = true)
    (b : Fin k → ℤ) (h : Fin l → ℤ) :
    (signedExec A H (b, h)).decision =
      if (ineqSet A H b h).Nonempty then .finite else .empty := by
  have hc := (ineqStatement_signedExec A H).classify (b, h)
  have hf := ineqSet_finite_of_allTrivial A H hall b h
  cases hd : (signedExec A H (b, h)).decision with
  | empty =>
    rw [hd] at hc
    simp only [ClassifiesAs] at hc
    simp [hc]
  | finite =>
    rw [hd] at hc
    simp only [ClassifiesAs] at hc
    simp [hc.2]
  | infinite =>
    rw [hd] at hc
    exact absurd hf hc

open Classical in
/-- **All branches from one carrier.** If every sign branch has a trivial cone, the fixed program
`allProg A H C` runs from any carrier of `(b, h)` at rest, on top of any fixed contents `L`, and
leaves in the register whether `ineqSet A H b h` is nonempty. With the finiteness of the set
this is the decision of `Signed.signedExec` (`signedExec_decision_of_allTrivial`). -/
theorem allTrivial_reach (hall : ∀ σ, trivialBranch A H σ = true) (C : Carrier (k + l))
    {b : Fin k → ℤ} {h : Fin l → ℤ} {cs : List (Cell C.w)} (hc : C.Holds (Fin.append b h) cs)
    (L : List Bool) :
    Reach (allProg A H C) (rest cs L) []
      (fun t => ∃ ds : List Bool, t = ⟨ds ++ L, [], decide (ineqSet A H b h).Nonempty⟩)
      (allTime A H C (Fin.append b h)) := by
  have key : ∀ σ, decide (Partition.partitionBoxes (signMat A H σ) (signRhs b h σ) ≠ []) =
      decide (branchFiber A H b h σ).Nonempty := fun σ => (trivial_bit_time A H b h σ (hall σ)).1
  have hbit : ((trivialChain A H C (allSigns m)).bits (Fin.append b h)).any id =
      decide (ineqSet A H b h).Nonempty := by
    rw [trivialChain_bits, bOf_append, hOf_append, List.any_map]
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff, ← image_conv_iUnion,
      Set.image_nonempty, Set.nonempty_iUnion]
    simp only [Function.comp, id, key, decide_eq_true_iff]
    exact ⟨fun ⟨σ, _, hσ⟩ => ⟨σ, hσ⟩, fun ⟨σ, hσ⟩ => ⟨σ, mem_allSigns σ, hσ⟩⟩
  unfold allProg allTime
  refine (trivialChain A H C (allSigns m)).reach _ hc L (fun ds _ => ?_)
  exact (reach_setBit _ _ _).mono (fun t ht => ⟨physL ds.reverse, by rw [ht, hbit]; rfl⟩) rfl

/-! ### Systems with nontrivial branches -/

/-- The sign patterns whose branch has a trivial cone. -/
noncomputable def trivialList : List (Fin m → Bool) :=
  (allSigns m).filter fun σ => trivialBranch A H σ

/-- All trivial branches of any system from one carrier. -/
noncomputable def trivialPartProg (C : Carrier (k + l)) : Prog :=
  (trivialChain A H C (trivialList A H)).prog fun bs => setBit (bs.any id)

open Classical in
/-- **Mixed systems.** For any `A, H`, the branches with a trivial cone run from one carrier and
the register tells whether one of them is nonempty. The branches with a nontrivial cone are not
run; they still need their placed tapes. -/
theorem trivialPart_reach (C : Carrier (k + l)) {b : Fin k → ℤ} {h : Fin l → ℤ}
    {cs : List (Cell C.w)} (hc : C.Holds (Fin.append b h) cs) (L : List Bool) :
    Reach (trivialPartProg A H C) (rest cs L) []
      (fun t => ∃ ds : List Bool, t = ⟨ds ++ L, [],
        decide (∃ σ, trivialBranch A H σ = true ∧ (branchFiber A H b h σ).Nonempty)⟩)
      ((trivialChain A H C (trivialList A H)).time (Fin.append b h) + 3) := by
  have hbit : ((trivialChain A H C (trivialList A H)).bits (Fin.append b h)).any id =
      decide (∃ σ, trivialBranch A H σ = true ∧ (branchFiber A H b h σ).Nonempty) := by
    rw [trivialChain_bits, bOf_append, hOf_append, List.any_map, Bool.eq_iff_iff,
      List.any_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨σ, hm, hσ⟩
      have ht : trivialBranch A H σ = true := (List.mem_filter.1 hm).2
      refine ⟨σ, ht, ?_⟩
      have := (trivial_bit_time A H b h σ ht).1
      simp only [Function.comp, id] at hσ
      rw [this, decide_eq_true_iff] at hσ
      exact hσ
    · rintro ⟨σ, ht, hσ⟩
      refine ⟨σ, List.mem_filter.2 ⟨mem_allSigns σ, ht⟩, ?_⟩
      simp only [Function.comp, id]
      rw [(trivial_bit_time A H b h σ ht).1, decide_eq_true_iff]
      exact hσ
  unfold trivialPartProg
  refine (trivialChain A H C (trivialList A H)).reach _ hc L (fun ds _ => ?_)
  exact (reach_setBit _ _ _).mono (fun t ht => ⟨physL ds.reverse, by rw [ht, hbit]; rfl⟩) rfl

/-! ### Time -/

/-- Entering a branch layout is linear in `L`. -/
theorem enterTime_le (C : Carrier (k + l)) (W' d : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    enterTime C W' d L ≤ (((d - C.off) * (8 * C.w + 3) + 3) + (3 * (C.w * (C.off - d)) + 1) +
      (1 + d) * (4 * C.w + 2 * W' + 14) + 6) * L := by
  unfold enterTime MaskStorage.Paired.resizeTime
  generalize (d - C.off) * (8 * C.w + 3) + 3 + (3 * (C.w * (C.off - d)) + 1) = a
  generalize 4 * C.w + 2 * W' + 14 = B
  nlinarith [Nat.le_mul_of_pos_right a hL, Nat.le_mul_of_pos_right (d * B) hL]

/-- Along a list of sign patterns, the chain costs the full bounded standard forms of the
branches plus a term linear in `inputLen (b, h)`: the cuts and rewrites of the carriers and one
test per step. The initial scans of the standard forms are not needed (`stdTime_eq`). -/
theorem trivialChain_time_le (C : Carrier (k + l)) (τs : List (Fin m → Bool)) :
    ∃ D : ℕ, ∀ v, (trivialChain A H C τs).time v ≤
      (τs.map fun σ => Bounded.stdTime (signMat A H σ) (signRhs (bOf v) (hOf v) σ)).sum +
        D * inputLen v := by
  induction τs generalizing C with
  | nil => exact ⟨0, fun v => by simp [trivialChain, Chain.time]⟩
  | cons σ τs ih =>
    obtain ⟨D, hD⟩ := ih (stdCarrier A H σ)
    set W' := Prepare.W (signMat A H σ)
    set e := ((signOff σ - C.off) * (8 * C.w + 3) + 3) + (3 * (C.w * (C.off - signOff σ)) + 1) +
      (1 + signOff σ) * (4 * C.w + 2 * W' + 14) + 6
    refine ⟨e + 1 + D, fun v => ?_⟩
    have hL := one_le_inputLen v
    have he : enterTime C W' (signOff σ) (inputLen v) ≤ e * inputLen v :=
      enterTime_le C W' (signOff σ) hL
    have ht := stdTime_eq (signMat A H σ) (signRhs (bOf v) (hOf v) σ)
    have hr := hD v
    have hm : (e + 1 + D) * inputLen v = e * inputLen v + inputLen v + D * inputLen v := by ring
    have ht' : tailTime (signMat A H σ) (signRhs (bOf v) (hOf v) σ) + 1 ≤
        Bounded.stdTime (signMat A H σ) (signRhs (bOf v) (hOf v) σ) := by
      rw [ht]
      linarith [Nat.zero_le (2 * (Prepare.W (signMat A H σ) *
        inputLen (signRhs (bOf v) (hOf v) σ)))]
    simp only [trivialChain, Chain.time, List.map_cons, List.sum_cons]
    show enterTime C W' (signOff σ) (inputLen v) +
      tailTime (signMat A H σ) (signRhs (bOf v) (hOf v) σ) + 1 + _ ≤ _
    linarith

/-- **Comparison with the placed-input execution.** If every branch is trivial, the one-carrier
program costs at most the deterministic time of `Signed.signedExec` (the sum of the branch runs,
each on its own placed tape) plus a fixed multiple of `inputLen (b, h)`. -/
theorem allTime_le (hall : ∀ σ, trivialBranch A H σ = true) (C : Carrier (k + l)) :
    ∃ D : ℕ, ∀ (b : Fin k → ℤ) (h : Fin l → ℤ),
      allTime A H C (Fin.append b h) ≤
        (signedExec A H (b, h)).decideCost + D * inputLen (Fin.append b h) := by
  obtain ⟨D, hD⟩ := trivialChain_time_le A H C (allSigns m)
  refine ⟨D + 3, fun b h => ?_⟩
  have h₁ := hD (Fin.append b h)
  rw [bOf_append, hOf_append] at h₁
  have h₂ : ((allSigns m).map fun σ => Bounded.stdTime (signMat A H σ) (signRhs b h σ)).sum =
      (signedExec A H (b, h)).decideCost := by
    rw [signedExec_decideCost, allSigns, Finset.sum_map_toList]
    exact Finset.sum_congr rfl fun σ _ => (trivial_bit_time A H b h σ (hall σ)).2
  have := one_le_inputLen (Fin.append b h)
  unfold allTime
  nlinarith

/-- For any system, the trivial part costs at most the sum of the times charged for the trivial
branches in `Signed.signedExec` plus a fixed multiple of `inputLen (b, h)`. -/
theorem trivialPart_time_le (C : Carrier (k + l)) :
    ∃ D : ℕ, ∀ (b : Fin k → ℤ) (h : Fin l → ℤ),
      (trivialChain A H C (trivialList A H)).time (Fin.append b h) + 3 ≤
        ((trivialList A H).map fun σ => (ingredients A H).branchTime b h σ).sum +
          D * inputLen (Fin.append b h) := by
  obtain ⟨D, hD⟩ := trivialChain_time_le A H C (trivialList A H)
  refine ⟨D + 3, fun b h => ?_⟩
  have h₁ := hD (Fin.append b h)
  rw [bOf_append, hOf_append] at h₁
  have h₂ : ((trivialList A H).map fun σ => Bounded.stdTime (signMat A H σ) (signRhs b h σ)) =
      (trivialList A H).map fun σ => (ingredients A H).branchTime b h σ :=
    List.map_congr_left fun σ hm => (trivial_bit_time A H b h σ (List.mem_filter.1 hm).2).2
  rw [h₂] at h₁
  have := one_le_inputLen (Fin.append b h)
  nlinarith

/-- The one-carrier program is linear in `inputLen (b, h)`. -/
theorem allTime_linear (hall : ∀ σ, trivialBranch A H σ = true) (C : Carrier (k + l)) :
    ∃ D : ℕ, ∀ (b : Fin k → ℤ) (h : Fin l → ℤ),
      allTime A H C (Fin.append b h) ≤ D * inputLen (Fin.append b h) := by
  obtain ⟨D, hD⟩ := allTime_le A H hall C
  obtain ⟨c, hc⟩ := (ineqStatement_signedExec A H).decide_linear
  exact ⟨c + D, fun b h => (hD b h).trans (by have := hc (b, h); simp only at this; nlinarith)⟩

end AllTrivial

/-! ## 8. From the ordinary encoding -/

section Ordinary

/-- The layout `InputConversion.rhsLayout` built from the ordinary input: the coordinate `j` on
track `j + 1`, exactly `inputLen v` cells. -/
abbrev rhsCarrier (K : ℕ) : Carrier K where
  w := K + 5
  nz := ⟨by omega⟩
  src j := ⟨j.val + 1, by omega⟩
  src_ne j e := by simpa using congrArg Fin.val e
  off := 0

theorem rhsCarrier_holds {K : ℕ} (v : Fin K → ℤ) :
    (rhsCarrier K).Holds v (InputConversion.rhsLayout (K + 5) (inputLen v) v) := by
  refine ⟨InputConversion.marked_rhsLayout (one_le_inputLen v) v, by
    simp [InputConversion.rhsLayout], fun j => ?_⟩
  have hj : ((rhsCarrier K).src j : Fin (K + 5)) ≠ 0 := (rhsCarrier K).src_ne j
  have hlt : ((rhsCarrier K).src j).val - 1 < K := by simp
  have e : (⟨((rhsCarrier K).src j).val - 1, hlt⟩ : Fin K) = j := Fin.ext (by simp)
  show sval (track _ _) = _
  rw [InputConversion.track_rhsLayout]
  simp only [hj, ↓reduceIte, hlt, ↓reduceDIte, e]
  exact sval_tcBits (one_le_inputLen v) (inRange_inputLen v j)

variable {k l m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)

/-- The whole deterministic phase from the ordinary encoding of `(b, h)`: the existing conversion
to `rhsLayout` (quadratic), then the one-carrier program. -/
noncomputable def ordAllProg : Prog :=
  .seq (InputConversion.buildRhsLayoutProg (k + l + 5) (k + l) (by omega))
    (allProg A H (rhsCarrier (k + l)))

open Classical in
/-- **Ordinary input, all branches trivial.** One fixed program reads the ordinary encoding of
`(b, h)`, draws no random bit and leaves in the register whether `ineqSet A H b h` is nonempty.
Its time is the quadratic conversion of `InputConversion` plus a linear term; only the
conversion is not linear. -/
theorem ordinary_allTrivial (hall : ∀ σ, trivialBranch A H σ = true) :
    ∃ D : ℕ, ∀ (b : Fin k → ℤ) (h : Fin l → ℤ) (ω : Stream), ∃ (left : List Bool) (t : ℕ),
      Runs (ordAllProg A H) (ordInput (Fin.append b h)) ω
        ⟨left, [], decide (ineqSet A H b h).Nonempty⟩ 0 t ∧
      t ≤ (415 * (k + l + 5) + 1680) * inputLen (Fin.append b h) ^ 2 +
        D * inputLen (Fin.append b h) := by
  obtain ⟨D, hD⟩ := allTime_linear A H hall (rhsCarrier (k + l))
  refine ⟨D, fun b h ω => ?_⟩
  obtain ⟨t₁, r₁, h₁⟩ := InputConversion.buildRhsLayoutProg_runs (k + l + 5) (k + l)
    (by omega) (Fin.append b h) ω
  obtain ⟨t, ⟨ds, rfl⟩, r₂⟩ := allTrivial_reach A H hall (rhsCarrier (k + l))
    (rhsCarrier_holds (Fin.append b h)) [] false (shiftBits 0 ω)
  exact ⟨ds ++ [], _, Runs.seq r₁ r₂, by have := hD b h; omega⟩

end Ordinary

/-! ## 9. Boundary examples -/

section Examples

-- The ordinary encoding of a branch right-hand side ends with the fixed suffix.
example : ordTuple (signRhs (m := 1) ![(3 : ℤ)] (fun i : Fin 0 => i.elim0) ![true]) =
    ordTuple ![(3 : ℤ)] ++ signSuffix ![true] := by
  decide

-- One coordinate: the branch adds `inputLen 0 + inputLen [σ] - 2` cells, `2` or `3`.
example : signOff ![false] = 2 := by decide
example : signOff ![true] = 3 := by decide
-- No variable: one branch, nothing added beyond `inputLen (b, h)`.
example : signOff (fun i : Fin 0 => i.elim0) = 0 := by decide

-- A carrier of `-2` on `inputLen = 4` cells, rewritten cellwise into the layout of the right-hand
-- side `(-2, 0, 1)` of the negative branch of one variable: the bits of `-2`, all `false`, and the
-- marker copied to the track of `1`. (After `enterProg` extends it to `4 + 3` cells.)
example : (InputConversion.rhsLayout 6 7 ![(-2 : ℤ)]).map
      (specCell (rhsCarrier 1) (signSpec (k := 1) (l := 0) ![true]) 6) =
    InputConversion.rhsLayout 6 7 (signRhs ![(-2 : ℤ)] (fun i : Fin 0 => i.elim0) ![true]) := by
  decide

-- The same with the positive branch: the track of `[σ]` is all `false`.
example : (InputConversion.rhsLayout 6 6 ![(5 : ℤ)]).map
      (specCell (rhsCarrier 1) (signSpec (k := 1) (l := 0) ![false]) 6) =
    InputConversion.rhsLayout 6 6 (signRhs ![(5 : ℤ)] (fun i : Fin 0 => i.elim0) ![false]) := by
  decide

/-- `-2 ≤ x ≤ 3` and its translates `-h₂ ≤ x ≤ h₁`: both sign branches have a trivial cone, so
one fixed program decides emptiness from one carrier, for every `(h₁, h₂)`. -/
example : ∀ σ, trivialBranch (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] σ = true := by
  decide +kernel

open Classical in
example (h : Fin 2 → ℤ) {cs : List (Cell (rhsCarrier (0 + 2)).w)}
    (hc : (rhsCarrier (0 + 2)).Holds (Fin.append (0 : Fin 0 → ℤ) h) cs) :
    Reach (allProg (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] (rhsCarrier (0 + 2))) (rest cs [])
      [] (fun t => ∃ ds : List Bool, t = ⟨ds ++ [], [],
        decide (ineqSet (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] 0 h).Nonempty⟩)
      (allTime (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ); -1] (rhsCarrier (0 + 2))
        (Fin.append 0 h)) :=
  allTrivial_reach _ _ (by decide +kernel) _ hc []

/-- `x ≤ 5` has a branch with a nontrivial cone (`x ≤ -1`): it is outside the scope of
`allTrivial_reach`. -/
example : ¬ ∀ σ, trivialBranch (0 : Matrix (Fin 0) (Fin 1) ℤ) !![(1 : ℤ)] σ = true := by
  intro h
  have := h ![true]
  revert this
  decide +kernel

-- An empty chain runs only its continuation.
example (C : Carrier 1) (k : List Bool → Prog) : (Chain.nil C).prog k = k [] := rfl

end Examples

end LinearFiber.BranchInput
