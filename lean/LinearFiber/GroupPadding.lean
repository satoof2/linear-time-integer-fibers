module

public import LinearFiber.MaskPadding

/-!
# Padding over several mask components under a common longest branch

The reference trial reads `max_j (Σ_t f j t) - Σ_t f a t` padding bits, where `f j t` is the length
of the `t`-th mask component of branch `j` and `a` the selected branch. One group per component
(`MaskPadding.passDraws_cons_group`) counts `Σ_t (max_j f j t - f a t)` instead. The two agree
when one branch `j₀` dominates in every component: `∀ j t, f j t ≤ f j₀ t`.

* `sup_sum_eq_of_dominant`, `sum_sup_eq_of_dominant`: under domination, the largest sum and the
  sum of componentwise maxima are both `Σ_t f j₀ t` (`Finset.sup` over a finite set of branches).
* `compGroups tr a`: one group per component, built only from the track layout `tr` and the
  selection `a`. It does not mention the lengths `f` nor the dominating branch `j₀`.
* `passDraws_compGroups`: with prefix masks of length `f j t` on track `tr j t`, the number of
  draws is `Σ_t f j₀ t - Σ_t f a t` (`Σ_t f j₀ t` for `none`).
* `groupPadProg_runs`: if moreover `boxLen` of branch `j` is `Σ_t f j t`, the fixed program
  `passProg (compGroups tr a)` reads exactly `Family.pad (Family.longest rs) a`.

## Scope

Domination is a hypothesis, not a property of actual inputs: lengths `(2,0)` and `(0,2)` have no
dominating branch (see the examples). The layout hypothesis (every component of every branch on
its own track, all present at once, as a prefix mask) is not established for any prepared tape.
-/

@[expose] public section

namespace LinearFiber.GroupPadding

open LinearFiber.Cost LinearFiber.Cost.Unary LinearFiber.Arithmetic LinearFiber.TrialCost
open LinearFiber.MaskPadding

/-! ## Step 1: the largest sum under a dominating branch -/

section table
variable {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- Under a branch `j₀` dominating every component, the largest sum is the sum of `j₀`. -/
theorem sup_sum_eq_of_dominant (f : ι → τ → ℕ) (j₀ : ι) (h : ∀ j t, f j t ≤ f j₀ t) :
    Finset.univ.sup (fun j => ∑ t, f j t) = ∑ t, f j₀ t :=
  le_antisymm
    (Finset.sup_le fun j _ => Finset.sum_le_sum fun t _ => h j t)
    (Finset.le_sup (f := fun j => ∑ t, f j t) (Finset.mem_univ j₀))

/-- Under a dominating branch the componentwise maxima add up to the sum of `j₀`. -/
theorem sum_sup_eq_of_dominant (f : ι → τ → ℕ) (j₀ : ι) (h : ∀ j t, f j t ≤ f j₀ t) :
    ∑ t, Finset.univ.sup (fun j => f j t) = ∑ t, f j₀ t :=
  Finset.sum_congr rfl fun t _ =>
    le_antisymm (Finset.sup_le fun j _ => h j t) (Finset.le_sup (f := fun j => f j t)
      (Finset.mem_univ j₀))

/-- Without branches the largest sum is `0`. -/
theorem sup_sum_of_isEmpty [IsEmpty ι] (f : ι → τ → ℕ) :
    Finset.univ.sup (fun j => ∑ t, f j t) = 0 := by
  simp [Finset.univ_eq_empty]

/-- The sum of differences to a dominating column, by `(a - b) + b = a`. -/
theorem sum_sub_of_le (F G : τ → ℕ) (h : ∀ t, G t ≤ F t) :
    ∑ t, (F t - G t) = ∑ t, F t - ∑ t, G t := by
  have hadd : ∑ t, (F t - G t) + ∑ t, G t = ∑ t, F t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => Nat.sub_add_cancel (h t)
  omega

end table

theorem foldr_max_le {l : List ℕ} {x : ℕ} (h : ∀ y ∈ l, y ≤ x) : l.foldr max 0 ≤ x := by
  induction l with
  | nil => simp
  | cons y l ih => exact max_le (h y (by simp)) (ih fun z hz => h z (by simp [hz]))

theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

/-- The fold `foldr max 0` of a list is any member that bounds the list. -/
theorem foldr_max_eq {l : List ℕ} {x : ℕ} (hx : x ∈ l) (h : ∀ y ∈ l, y ≤ x) :
    l.foldr max 0 = x :=
  le_antisymm (foldr_max_le h) (le_foldr_max hx)

/-! ## Step 2: one group per component -/

variable {w k n : ℕ}

/-- Draws of a list of groups as the sum of the draws of each group. -/
theorem passDraws_eq_sum (gs : List (Group w)) (cs : List (Cell w)) :
    passDraws gs cs = (gs.map fun g => passDraws [g] cs).sum := by
  induction gs with
  | nil =>
    induction cs with
    | nil => rfl
    | cons c cs ih => simpa [passDraws, cellDraws] using ih
  | cons g gs ih => rw [passDraws_cons_group, ih, List.map_cons, List.sum_cons]

/-- The pairs (track, length) of component `t` over all branches. -/
def compPairs (tr : Fin k → Fin n → Fin w) (f : Fin k → Fin n → ℕ) (t : Fin n) :
    List (Fin w × ℕ) :=
  List.ofFn fun j => (tr j t, f j t)

/-- **The groups.** One group per component `t`: the tracks `tr j t` of all branches and the
track of the selected branch. Built from the layout `tr` and the selection `a` only. -/
def compGroups (tr : Fin k → Fin n → Fin w) (a : Option (Fin k)) : List (Group w) :=
  List.ofFn fun t => ⟨List.ofFn fun j => tr j t, a.map fun j => tr j t⟩

theorem compGroups_length (tr : Fin k → Fin n → Fin w) (a : Option (Fin k)) :
    (compGroups tr a).length = n := by simp [compGroups]

theorem compGroup_eq (tr : Fin k → Fin n → Fin w) (f : Fin k → Fin n → ℕ) (a : Option (Fin k))
    (t : Fin n) :
    (⟨List.ofFn fun j => tr j t, a.map fun j => tr j t⟩ : Group w) =
      group (compPairs tr f t) (a.map fun j => (tr j t, f j t)) := by
  simp only [group, compPairs, List.map_ofFn, Option.map_map]
  rfl

theorem maxLen_compPairs (tr : Fin k → Fin n → Fin w) (f : Fin k → Fin n → ℕ) (j₀ : Fin k)
    (h : ∀ j t, f j t ≤ f j₀ t) (t : Fin n) : maxLen (compPairs tr f t) = f j₀ t :=
  le_antisymm
    (maxLen_le fun p hp => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
      exact h j t)
    (le_maxLen (p := (tr j₀ t, f j₀ t)) (List.mem_ofFn.2 ⟨j₀, rfl⟩))

/-- Selected length of component `t`, `0` without a selection. -/
def selComp (f : Fin k → Fin n → ℕ) (a : Option (Fin k)) (t : Fin n) : ℕ :=
  match a with
  | none => 0
  | some j => f j t

/-- **Counting over components.** With a prefix mask of length `f j t` on track `tr j t` for
every branch and component, and a branch `j₀` dominating every component, the groups draw the
sum of `j₀` minus the sum of the selected branch. -/
theorem passDraws_compGroups (tr : Fin k → Fin n → Fin w) (f : Fin k → Fin n → ℕ)
    (a : Option (Fin k)) {cs : List (Cell w)}
    (htr : ∀ j t, track (tr j t) cs = List.replicate (f j t) true ++
      List.replicate (cs.length - f j t) false)
    (j₀ : Fin k) (hdom : ∀ j t, f j t ≤ f j₀ t) :
    passDraws (compGroups tr a) cs = ∑ t, f j₀ t - ∑ t, selComp f a t := by
  have hcomp : ∀ t, passDraws [(⟨List.ofFn fun j => tr j t, a.map fun j => tr j t⟩ : Group w)] cs =
      f j₀ t - selComp f a t := by
    intro t
    rw [compGroup_eq tr f a t, passDraws_prefix cs _ _
      (fun p hp => by
        obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 hp
        exact List.mem_ofFn.2 ⟨j, rfl⟩)
      (fun p hp => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
        exact htr j t),
      maxLen_compPairs tr f j₀ hdom t]
    cases a <;> rfl
  rw [passDraws_eq_sum, compGroups, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_def, hcomp]
  exact sum_sub_of_le _ _ fun t => by cases a <;> simp [selComp, hdom]

/-- Without branches nothing is drawn. -/
theorem passDraws_compGroups_zero (tr : Fin 0 → Fin n → Fin w) (cs : List (Cell w)) :
    passDraws (compGroups tr none) cs = 0 := by
  rw [passDraws_eq_sum]
  simp only [compGroups, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_eq_zero fun t _ => ?_
  have : ∀ cs : List (Cell w),
      passDraws [(⟨List.ofFn (fun j : Fin 0 => tr j t), none⟩ : Group w)] cs = 0 := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [passDraws, cellDraws, Group.need] at ih ⊢; exact ih
  exact this cs

/-! ## Step 3: the padding of the reference trial -/

/-- **Padding over several components.** Suppose that for every branch `j` of `rs` and every
component `t`, track `tr j t` holds a prefix mask of length `f j t`, that `boxLen` of branch `j`
is `Σ_t f j t`, and that some branch `j₀` dominates every component. Then the fixed program
`passProg (compGroups tr a)` restores the tape, reads exactly
`d = Family.pad (Family.longest rs) (a.map (rs[·]))` and leaves `zeros d v` in the register.
The program depends on `tr` and `a` only; `j₀` is used in the proof, not at run time. -/
theorem groupPadProg_runs [NeZero w] {m : ℕ} (rs : List (Family.Ready m))
    (tr : Fin rs.length → Fin n → Fin w) (f : Fin rs.length → Fin n → ℕ)
    (a : Option (Fin rs.length)) {cs : List (Cell w)} (hcs : Marked cs)
    (htr : ∀ j t, track (tr j t) cs = List.replicate (f j t) true ++
      List.replicate (cs.length - f j t) false)
    (hbox : ∀ j, Padding.boxLen rs[j].box = ∑ t, f j t)
    (j₀ : Fin rs.length) (hdom : ∀ j t, f j t ≤ f j₀ t)
    (E : List Bool) (b : Bool) (v : Stream) :
    Runs (passProg (compGroups tr a)) ⟨rest cs E, [], b⟩ v
      ⟨rest cs E, [], zeros (Family.pad (Family.longest rs) (a.map fun j => rs[j])) v⟩
      (Family.pad (Family.longest rs) (a.map fun j => rs[j])).length
      (passTime w cs.length (Family.pad (Family.longest rs) (a.map fun j => rs[j])).length) := by
  have hmax : (Family.longest rs).length = ∑ t, f j₀ t := by
    rw [Family.longest_length, Padding.payloadLen, List.map_map]
    apply foldr_max_eq
    · exact List.mem_map.2 ⟨rs[j₀], List.getElem_mem _, hbox j₀⟩
    · intro y hy
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      simp only [Function.comp_apply]
      have := hbox ⟨i, hi⟩
      simp only [Fin.getElem_fin] at this
      rw [this]
      exact Finset.sum_le_sum fun t _ => hdom _ t
  have hlen : passDraws (compGroups tr a) cs =
      (Family.pad (Family.longest rs) (a.map fun j => rs[j])).length := by
    rw [passDraws_compGroups tr f a htr j₀ hdom]
    cases a with
    | none => simp [selComp, Family.pad, hmax]
    | some j =>
      have := hbox j
      simp only [Fin.getElem_fin] at this
      simp [selComp, Family.pad_length, hmax, this]
  have := passProg_runs (compGroups tr a) hcs E b v
  rw [hlen, replicate_length_unit] at this
  exact this

/-- The time of `groupPadProg_runs` is linear in the number of cells, with a constant fixed by
the width and the number of components. -/
theorem groupPadProg_time_le [NeZero w] (tr : Fin k → Fin n → Fin w) (a : Option (Fin k))
    {cs : List (Cell w)} (hcs : Marked cs) :
    passTime w cs.length (passDraws (compGroups tr a) cs) ≤ (11 * w + 30 + 2 * n) * cs.length := by
  simpa [compGroups_length] using passProg_time_le (compGroups tr a) hcs

/-! ## Regression examples -/

section examples

/-- Step 1 on concrete tables. -/
example : Finset.univ.sup (fun j : Fin 2 => ∑ t : Fin 2, ![![3, 1], ![2, 1]] j t) = 4 :=
  sup_sum_eq_of_dominant _ 0 (by decide)

/-- Crossing table `(2,0)`, `(0,2)`: no dominating branch, and the sum of the componentwise maxima
`4` differs from the largest sum `2`. -/
example : ¬ ∃ j₀ : Fin 2, ∀ j t : Fin 2, ![![2, 0], ![0, 2]] j t ≤ ![![2, 0], ![0, 2]] j₀ t := by
  decide

example : ∑ t : Fin 2, Finset.univ.sup (fun j : Fin 2 => ![![2, 0], ![0, 2]] j t) = 4 ∧
    Finset.univ.sup (fun j : Fin 2 => ∑ t : Fin 2, ![![2, 0], ![0, 2]] j t) = 2 := by decide

/-- Width 5: track 0 marks the first cell. Branch 0 has masks `(2, 1)` on tracks 1, 2 and
branch 1 has `(1, 0)` on tracks 3, 4. Branch 0 dominates. -/
private def tape : List (Cell 5) :=
  [![true, true, true, true, false], ![false, true, false, false, false],
    ![false, false, false, false, false]]

private def tr2 : Fin 2 → Fin 2 → Fin 5 := ![![1, 2], ![3, 4]]
private def f2 : Fin 2 → Fin 2 → ℕ := ![![2, 1], ![1, 0]]

private theorem tape_tr : ∀ j t, track (tr2 j t) tape = List.replicate (f2 j t) true ++
    List.replicate (tape.length - f2 j t) false := by decide

/-- Two components, the shorter branch selected: `3 - 1 = 2` draws. -/
example : passDraws (compGroups tr2 (some 1)) tape = 2 := by
  rw [passDraws_compGroups tr2 f2 _ tape_tr 0 (by decide)]; decide

/-- Equal sums: selecting the dominating branch draws nothing. -/
example : passDraws (compGroups tr2 (some 0)) tape = 0 := by
  rw [passDraws_compGroups tr2 f2 _ tape_tr 0 (by decide)]; decide

/-- `none`: the whole largest sum `3` is drawn. -/
example : passDraws (compGroups tr2 none) tape = 3 := by
  rw [passDraws_compGroups tr2 f2 _ tape_tr 0 (by decide)]; decide

/-- One component: the single-group count of `MaskPadding`. -/
example : passDraws (compGroups (fun j (_ : Fin 1) => tr2 j 0) (some 1)) tape = 1 := by decide

/-- No component: nothing is drawn. -/
example : passDraws (compGroups (fun _ (t : Fin 0) => t.elim0 : Fin 2 → Fin 0 → Fin 5) none)
    tape = 0 := by decide

/-- The crossing layout `(2,0)`, `(0,2)` of `MaskPadding`: the groups draw `2` for each branch,
whereas the reference reads `0`. Domination fails, so the theorem does not apply. -/
private def tapeX : List (Cell 5) :=
  [![true, true, false, false, true], ![false, true, false, false, true],
    ![false, false, false, false, false]]

example : passDraws (compGroups (![![1, 2], ![3, 4]] : Fin 2 → Fin 2 → Fin 5) (some 0)) tapeX = 2 :=
  by decide

end examples

end LinearFiber.GroupPadding
