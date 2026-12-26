module

public import LinearFiber.InputConversion
import all LinearFiber.InputConversion

/-!
# Input-dependent cost of the ordinary preparation program

For fixed positive row count, `ordinaryPrepare_iff` characterizes the families
on which the existing program takes linear time. All but one row must have
uniformly bounded magnitude length. The exceptional row may depend on the input.
The lower bound concerns this specific implementation.

The private traversal and unpacking lemmas of InputConversion are imported
to relate exact machine step counts to the same compiled program.
-/

@[expose] public section

namespace LinearFiber.InputConversion.MultiRow

open Cost Arithmetic InputEncoding

variable {w : ℕ} [NeZero w] (tData tCur tSrc tDst : Fin w) (sign : Bool)

/-- Machine transitions after rewind, including the final unsuccessful search. -/
def steps (gap bits tail : ℕ) := bits * (2 * gap + 3) + (gap + tail)

/-- The cleared source replaces the next cursor cell in the gap at every iteration. -/
theorem copy_exact (hCurSrc : tCur ≠ tSrc)
    (carry : Bool) (pre : List (Cell w)) (cur : Cell w) (mid src suf : List (Cell w))
    (hmidNe : mid ≠ [])
    (hcurC : cur tCur = true)
    (hmidC : ∀ x ∈ mid, x tCur = false) (hmidS : ∀ x ∈ mid, x tSrc = false)
    (hsrcC : ∀ x ∈ src, x tCur = false) (hsrcS : ∀ x ∈ src, x tSrc = true)
    (hsufS : ∀ x ∈ suf, x tSrc = false) :
    ∃ (q' : CopyQ) (outCells : List (Cell w)),
      (copyMagMachine tData tCur tSrc tDst sign).Halts
        (.seekSrc carry) (cur :: pre.reverse) (mid ++ src ++ suf) q' outCells.reverse
        (steps mid.length src.length suf.length) := by
  induction src generalizing carry pre cur mid with
  | nil =>
    refine ⟨.seekSrc carry, pre ++ cur :: mid ++ suf, ?_⟩
    · have hms : ∀ x ∈ mid ++ suf, x tSrc = false := by
        intro x hx; rcases List.mem_append.1 hx with h | h
        · exact hmidS x h
        · exact hsufS x h
      have hrevEq : (mid ++ suf).reverse ++ cur :: pre.reverse =
          (pre ++ cur :: mid ++ suf).reverse := by
        simp [List.append_assoc]
      have hhalt : (copyMagMachine tData tCur tSrc tDst sign).Halts (.seekSrc carry)
          ((mid ++ suf).reverse ++ cur :: pre.reverse) [] (.seekSrc carry)
          (pre ++ cur :: mid ++ suf).reverse 0 := by
        rw [hrevEq]
        exact Machine.Halts.halt
      simpa [steps] using copyMag_seekSrc_skip tData tCur tSrc tDst sign carry (mid ++ suf)
        (cur :: pre.reverse) [] hms hhalt
  | cons s src ih =>
    obtain ⟨nxt, mid0, rfl⟩ := List.exists_cons_of_ne_nil hmidNe
    have hnxtC : nxt tCur = false := hmidC nxt List.mem_cons_self
    have hnxtS : nxt tSrc = false := hmidS nxt List.mem_cons_self
    have hmid0C : ∀ x ∈ mid0, x tCur = false := fun x hx => hmidC x (List.mem_cons_of_mem nxt hx)
    have hmid0S : ∀ x ∈ mid0, x tSrc = false := fun x hx => hmidS x (List.mem_cons_of_mem nxt hx)
    have hsC : s tCur = false := hsrcC s List.mem_cons_self
    have hsS : s tSrc = true := hsrcS s List.mem_cons_self
    have hsrc'C : ∀ x ∈ src, x tCur = false := fun x hx => hsrcC x (List.mem_cons_of_mem s hx)
    have hsrc'S : ∀ x ∈ src, x tSrc = true := fun x hx => hsrcS x (List.mem_cons_of_mem s hx)
    let x := s tData
    let outBit := if sign && !carry then !x else x
    let carry' := carry && !x
    let cur' := setTrack (setTrack cur tCur false) tDst outBit
    let nxt' := setTrack nxt tCur true
    let s' := setTrack s tSrc false
    have hnxt'C : nxt' tCur = true := by simp [nxt']
    have hs'C : s' tCur = false := by simp [s', hCurSrc, hsC]
    have hs'S : s' tSrc = false := by simp [s']
    have hmid'C : ∀ y ∈ mid0 ++ [s'], y tCur = false := by
      intro y hy; rcases List.mem_append.1 hy with h | h
      · exact hmid0C y h
      · simp only [List.mem_singleton] at h; subst h; exact hs'C
    have hmid'S : ∀ y ∈ mid0 ++ [s'], y tSrc = false := by
      intro y hy; rcases List.mem_append.1 hy with h | h
      · exact hmid0S y h
      · simp only [List.mem_singleton] at h; subst h; exact hs'S
    let steps' := steps (mid0 ++ [s']).length src.length suf.length
    obtain ⟨q', outCells, hhalts'⟩ :=
      ih carry' (pre ++ [cur']) nxt' (mid0 ++ [s']) (by simp)
        hnxt'C hmid'C hmid'S hsrc'C hsrc'S
    -- Assemble the machine steps for this iteration:
    -- 1. `seekSrc` skips `nxt :: mid0` (`mid0.length + 1` steps)
    -- 2. At `s`, clears `tSrc` and moves left (`1` step)
    -- 3. `seekCur` skips `mid0.reverse` and `nxt` (`mid0.length + 1` steps)
    -- 4. At `cur`, writes `cur'` and moves right (`1` step)
    -- 5. At `nxt`, writes `nxt'` and moves right (`1` step)
    -- 6. Continuation `hhalts'` (`steps'` steps)
    have hstep5 : (copyMagMachine tData tCur tSrc tDst sign).Halts
        (.markNext carry') (cur' :: pre.reverse) (nxt :: mid0 ++ s' :: src ++ suf)
        q' outCells.reverse (steps' + 1) := by
      have hδ : (copyMagMachine tData tCur tSrc tDst sign).δ (.markNext carry') nxt =
          (.seekSrc carry', nxt', .right) := by simp [copyMagMachine, nxt']
      refine Machine.Halts.right hδ ?_
      simpa [List.append_assoc, steps'] using hhalts'
    have hstep4 : (copyMagMachine tData tCur tSrc tDst sign).Halts
        (.seekCur outBit carry') pre.reverse (cur :: nxt :: mid0 ++ s' :: src ++ suf)
        q' outCells.reverse (steps' + 2) := by
      have hδ : (copyMagMachine tData tCur tSrc tDst sign).δ (.seekCur outBit carry') cur =
          (.markNext carry', cur', .right) := by simp [copyMagMachine, hcurC, cur']
      exact Machine.Halts.right hδ hstep5
    have hstep23 : (copyMagMachine tData tCur tSrc tDst sign).Halts
        (.seekSrc carry) ((nxt :: mid0).reverse ++ cur :: pre.reverse) (s :: src ++ suf)
        q' outCells.reverse (mid0.length + 2 + (steps' + 2)) := by
      -- `(nxt :: mid0).reverse` is non-empty; split its head `d` and tail `A`:
      obtain ⟨d, A, hdA⟩ : ∃ d A, (nxt :: mid0).reverse = d :: A :=
        ⟨(nxt :: mid0).reverse.head (by simp), (nxt :: mid0).reverse.tail,
          (List.cons_head_tail (by simp)).symm⟩
      have hmemAll : ∀ y ∈ d :: A, y tCur = false := by
        intro y hy; rw [← hdA] at hy
        have hy' := List.mem_reverse.1 hy
        rcases List.mem_cons.1 hy' with rfl | h
        · exact hnxtC
        · exact hmid0C y h
      have hdC : d tCur = false := hmemAll d List.mem_cons_self
      have hAC : ∀ y ∈ A, y tCur = false := fun y hy => hmemAll y (List.mem_cons_of_mem d hy)
      have hlenA : A.length = mid0.length := by
        have := congrArg List.length hdA
        simp at this; omega
      have hrev : A.reverse ++ [d] = nxt :: mid0 := by
        have := congrArg List.reverse hdA
        simpa using this.symm
      have hδs : (copyMagMachine tData tCur tSrc tDst sign).δ (.seekSrc carry) s =
          (.seekCur outBit carry', s', .left) := by
        simp [copyMagMachine, hsS, x, outBit, carry', s']
      have hafter : (copyMagMachine tData tCur tSrc tDst sign).Halts
          (.seekCur outBit carry') (cur :: pre.reverse)
          (A.reverse ++ d :: s' :: (src ++ suf)) q' outCells.reverse (steps' + 2 + 1) := by
        have heq : A.reverse ++ d :: s' :: (src ++ suf) = nxt :: mid0 ++ s' :: src ++ suf := by
          rw [← hrev]; simp [List.append_assoc]
        rw [heq]
        have hδn : (copyMagMachine tData tCur tSrc tDst sign).δ (.seekCur outBit carry') nxt =
            (.seekCur outBit carry', nxt, .left) := by simp [copyMagMachine, hnxtC]
        exact Machine.Halts.left hδn hstep4
      have hskip := copyMag_seekCur_skip tData tCur tSrc tDst sign outBit carry'
        A (cur :: pre.reverse) (s' :: (src ++ suf)) d hdC hAC hafter
      rw [hdA]
      exact (Machine.Halts.left hδs (by simpa [List.append_assoc] using hskip)).congr_steps
        (by omega)
    have hstep1 : (copyMagMachine tData tCur tSrc tDst sign).Halts
        (.seekSrc carry) (cur :: pre.reverse) ((nxt :: mid0) ++ (s :: src ++ suf))
        q' outCells.reverse ((nxt :: mid0).length + (mid0.length + 2 + (steps' + 2))) :=
      copyMag_seekSrc_skip tData tCur tSrc tDst sign carry (nxt :: mid0) (cur :: pre.reverse)
        (s :: src ++ suf) (fun y hy => by
          rcases List.mem_cons.1 hy with rfl | h
          · exact hnxtS
          · exact hmid0S y h) hstep23
    refine ⟨q', outCells, ?_⟩
    rw [List.append_assoc]
    exact hstep1.congr_steps (by simp [steps', steps, Nat.succ_mul]; omega)

/-- The second sign cell ends the gap. No cells follow the last magnitude. -/
def secondSteps (b : Fin 2 → ℤ) := steps (compPos b 1) (b 1).natAbs.size 0

theorem two_layout (b : Fin 2 → ℤ) :
    compPos b 1 = 2 + (b 0).natAbs.size ∧
    inputLen b = 1 + compPos b 1 + (b 1).natAbs.size := by
  rw [show compPos b 1 = 1 + intLen (b 0) from
    (compPos_succ b (r := 0) (by decide)).trans (by rw [compPos_zero]; rfl)]
  simp [inputLen, Fin.sum_univ_two, intLen]
  omega

theorem second_formula (b : Fin 2 → ℤ) :
    secondSteps b = 2 * (b 0).natAbs.size * (b 1).natAbs.size +
      7 * (b 1).natAbs.size + (b 0).natAbs.size + 2 := by
  unfold secondSteps steps
  rw [(two_layout b).1]
  ring

theorem short_row (b : Fin 2 → ℤ) (d : ℕ)
    (h : (b 0).natAbs.size ≤ d ∨ (b 1).natAbs.size ≤ d) :
    secondSteps b ≤ (2 * d + 7) * inputLen b := by
  rw [second_formula, (two_layout b).2, (two_layout b).1]
  rcases h with h | h
  · nlinarith [Nat.mul_le_mul_right (b 1).natAbs.size h]
  · nlinarith [Nat.mul_le_mul_left (b 0).natAbs.size h]

theorem zero_row (b : Fin 2 → ℤ) (h : b 0 = 0 ∨ b 1 = 0) :
    secondSteps b ≤ 7 * inputLen b := by
  apply short_row b 0
  rcases h with h | h <;> simp [h]

theorem second_unbounded (C : ℕ) :
    ∃ b : Fin 2 → ℤ, C * inputLen b < secondSteps b := by
  refine ⟨fun _ => ((2 ^ C : ℕ) : ℤ), ?_⟩
  rw [second_formula, (two_layout _).2, (two_layout _).1]
  simp only [Int.natAbs_natCast, Nat.size_pow]
  nlinarith

omit [NeZero w] in
private theorem unique_time {M : Machine w} {q a b : M.Q}
    {L R A B : List (Cell w)} {n m : ℕ}
    (h : M.Halts q L R a A n) (g : M.Halts q L R b B m) : n = m := by
  induction h generalizing m with
  | halt => cases g; rfl
  | right e _ ih =>
    cases g with
    | right f t => rw [e] at f; cases f; exact congrArg Nat.succ (ih t)
    | left f _ => rw [e] at f; cases f
  | left e _ ih =>
    cases g with
    | right f _ => rw [e] at f; cases f
    | left f t => rw [e] at f; cases f; exact congrArg Nat.succ (ih t)

/-- Exact time for any run from the second row's marked configuration after rewind. -/
theorem second_exact (b : Fin 2 → ℤ) (hCurSrc : tCur ≠ tSrc)
    (cur : Cell w) (mid src : List (Cell w))
    (hm : mid.length = compPos b 1) (hs : src.length = (b 1).natAbs.size)
    (hc : cur tCur = true)
    (hmidC : ∀ x ∈ mid, x tCur = false) (hmidS : ∀ x ∈ mid, x tSrc = false)
    (hsrcC : ∀ x ∈ src, x tCur = false) (hsrcS : ∀ x ∈ src, x tSrc = true)
    (q : CopyQ) (out : List (Cell w)) (n : ℕ)
    (run : (copyMagMachine tData tCur tSrc tDst sign).Halts
      (.seekSrc sign) [cur] (mid ++ src) q out n) :
    n = secondSteps b := by
  have hne : mid ≠ [] := by
    intro h
    rw [h, List.length_nil, (two_layout b).1] at hm
    omega
  obtain ⟨_, _, h⟩ := copy_exact tData tCur tSrc tDst sign hCurSrc sign [] cur mid src []
    hne hc hmidC hmidS hsrcC hsrcS (by simp)
  simp only [List.reverse_nil, List.append_nil, List.length_nil, hm, hs] at h
  exact unique_time run h

/-- Total number of magnitude bits weighted by their distance from the destination. -/
def work {k : ℕ} (b : Fin k → ℤ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => work b r + if h : r < k then compPos b r * (b ⟨r,h⟩).natAbs.size else 0

-- Refine the unpacking proof in InputConversion with two-sided costs.
set_option maxHeartbeats 2000000 in
private theorem copy_timed (hCurSrc : tCur ≠ tSrc) (hDstCur : tDst ≠ tCur)
    (hDstSrc : tDst ≠ tSrc)
    (cs : List (Cell w)) (pos len : ℕ) (hpos : 1 ≤ pos) (hbound : pos + 1 + len ≤ cs.length)
    (hm : Marked cs)
    (hcur : ∀ i (hi : i < cs.length), cs[i] tCur = decide (i = 0))
    (hsrc : ∀ i (hi : i < cs.length), cs[i] tSrc = decide (pos + 1 ≤ i ∧ i < pos + 1 + len)) :
    ∃ (outCells : List (Cell w)) (steps : ℕ) (hlen : outCells.length = cs.length),
      (∀ i (hi : i < outCells.length),
        outCells[i] =
          let orig := cs[i]'(hlen ▸ hi)
          let c1 := if i < len then
            setTrack orig tDst
              ((tcStream sign sign ((cs.drop (pos + 1)).take len |>.map (· tData))).getD i false)
            else orig
          let c2 := setTrack c1 tSrc false
          setTrack c2 tCur (decide (i = len))) ∧
      Reach ((copyMagMachine tData tCur tSrc tDst sign).prog (.rewind sign) fun _ => false)
        (rest cs []) [] (· = ⟨rest outCells [], [], false⟩)
        ((copyMagMachine tData tCur tSrc tDst sign).progTime steps) ∧
      pos * len ≤ steps ∧ steps ≤ 2 * (pos * len) + 5 * cs.length := by
  obtain ⟨m, u, rfl, hm0, hu0⟩ := hm
  have huNe : u ≠ [] := by
    intro h; subst h; simp at hbound; omega
  -- Split `m :: u = m :: mid ++ src ++ suf` where `mid` has length `pos`, `src` has length `len`.
  let mid := u.take pos
  let src := (u.drop pos).take len
  let suf := (u.drop pos).drop len
  have hmidLen : mid.length = pos := by
    simp only [List.length_cons] at hbound
    simp [mid]; omega
  have hsrcLen : src.length = len := by
    simp only [List.length_cons] at hbound
    simp [src]; omega
  have huSplit : u = mid ++ src ++ suf := by
    simp only [mid, src, suf, List.append_assoc, List.take_append_drop]
  have hcsSplit : m :: u = [] ++ m :: mid ++ src ++ suf := by
    simp [huSplit, List.append_assoc]
  have hmidNe : mid ≠ [] := by intro h; simp [h] at hmidLen; omega
  have hmC : m tCur = true := hcur 0 (by simp)
  have hmS : m tSrc = false := by
    have h0 := hsrc 0 (by simp)
    have hnot : ¬ (pos + 1 ≤ 0 ∧ 0 < pos + 1 + len) := by omega
    simpa [hnot] using h0
  have hmidC : ∀ x ∈ mid, x tCur = false := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have hj' : j + 1 < (m :: u).length := by simp [mid] at hj; simp; omega
    have hget : (m :: u)[j + 1]'hj' = mid[j]'hj := by simp [mid, List.getElem_take]
    rw [← hget, hcur (j + 1) hj']; simp
  have hmidS : ∀ x ∈ mid, x tSrc = false := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have hj' : j + 1 < (m :: u).length := by simp [mid] at hj; simp; omega
    have hget : (m :: u)[j + 1]'hj' = mid[j]'hj := by simp [mid, List.getElem_take]
    rw [← hget, hsrc (j + 1) hj']
    have hnot : ¬ (pos + 1 ≤ j + 1 ∧ j + 1 < pos + 1 + len) := by simp [mid] at hj; omega
    exact decide_eq_false hnot
  have hsrcC : ∀ x ∈ src, x tCur = false := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have hj' : pos + 1 + j < (m :: u).length := by omega
    have hget : (m :: u)[pos + 1 + j]'hj' = src[j]'hj := by
      simp only [src, List.getElem_take, List.getElem_drop]
      have hsub : pos + 1 + j = (pos + j) + 1 := by omega
      simp [hsub]
    rw [← hget, hcur (pos + 1 + j) hj']
    have : pos + 1 + j ≠ 0 := by omega
    simp
  have hsrcS : ∀ x ∈ src, x tSrc = true := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have hj' : pos + 1 + j < (m :: u).length := by omega
    have hget : (m :: u)[pos + 1 + j]'hj' = src[j]'hj := by
      simp only [src, List.getElem_take, List.getElem_drop]
      have hsub : pos + 1 + j = (pos + j) + 1 := by omega
      simp [hsub]
    rw [← hget, hsrc (pos + 1 + j) hj']
    have : pos + 1 ≤ pos + 1 + j ∧ pos + 1 + j < pos + 1 + len := by omega
    simp [this]
  have hsufC : ∀ x ∈ suf, x tCur = false := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have hj' : pos + 1 + len + j < (m :: u).length := by simp [suf] at hj; simp; omega
    have hget : (m :: u)[pos + 1 + len + j]'hj' = suf[j]'hj := by
      simp only [suf, List.getElem_drop]
      have hsub : pos + 1 + len + j = (pos + (len + j)) + 1 := by omega
      simp [hsub]
    rw [← hget, hcur (pos + 1 + len + j) hj']
    have : pos + 1 + len + j ≠ 0 := by omega
    simp
  have hsufS : ∀ x ∈ suf, x tSrc = false := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have hj' : pos + 1 + len + j < (m :: u).length := by simp [suf] at hj; simp; omega
    have hget : (m :: u)[pos + 1 + len + j]'hj' = suf[j]'hj := by
      simp only [suf, List.getElem_drop]
      have hsub : pos + 1 + len + j = (pos + (len + j)) + 1 := by omega
      simp [hsub]
    rw [← hget, hsrc (pos + 1 + len + j) hj']
    have : ¬ (pos + 1 ≤ pos + 1 + len + j ∧ pos + 1 + len + j < pos + 1 + len) := by omega
    simp
  obtain ⟨q', outCells, steps₁, hlen₁, hout₁, hhalts₁, hsteps₁⟩ :=
    copyMag_loop tData tCur tSrc tDst sign hCurSrc hDstCur hDstSrc
      sign [] m mid src suf hmidNe (by simp) (by simp) hmC hmS hmidC hmidS hsrcC hsrcS hsufC hsufS
  obtain ⟨_, _, hex⟩ := copy_exact tData tCur tSrc tDst sign hCurSrc sign [] m mid src suf
    hmidNe hmC hmidC hmidS hsrcC hsrcS hsufS
  have he := unique_time hhalts₁ hex
  rw [hmidLen, hsrcLen, steps] at he
  -- Now prepend the rewind from the last cell of `m :: u`:
  obtain ⟨u', z, hu_last⟩ := exists_append_singleton huNe
  have hcs_last : m :: u = (m :: u') ++ [z] := by simp [hu_last]
  have hz0 : z 0 = false := hu0 z (by rw [hu_last]; simp)
  have hu'0 : ∀ x ∈ u'.reverse, x 0 = false := fun x hx =>
    hu0 x (by rw [hu_last]; exact List.mem_append_left _ (List.mem_reverse.1 hx))
  have hrev_eq : u'.reverse.reverse ++ z :: [] = mid ++ src ++ suf := by
    simp [← hu_last, huSplit]
  have hrewind := copyMag_rewind_halts tData tCur tSrc tDst sign sign u'.reverse [] m z hm0 hz0 hu'0
    (by rw [hrev_eq]; exact hhalts₁)
  have hprog := (copyMagMachine tData tCur tSrc tDst sign).reach_prog (Nat.pos_of_neZero w) []
    (post := fun _ => false) (fun _ => rfl)
    (xs := m :: u') (z := z) (by simpa [List.reverse_cons] using hrewind)
  have hprog' : Reach ((copyMagMachine tData tCur tSrc tDst sign).prog (.rewind sign) fun _ => false)
      (rest (m :: u) []) [] (· = ⟨rest outCells [], [], false⟩)
      ((copyMagMachine tData tCur tSrc tDst sign).progTime (u'.reverse.length + 2 + steps₁)) := by
    rw [hcs_last]
    exact hprog.mono (fun t ht => by simpa [rest] using ht) (by simp)
  have hlenOut : outCells.length = (m :: u).length := by rw [hlen₁, ← hcsSplit]
  have hsrcEq : src = ((m :: u).drop (pos + 1)).take len := by
    simp [src, List.drop_succ_cons]
  refine ⟨outCells, u'.reverse.length + 2 + steps₁, hlenOut, ?_, hprog', ?_⟩
  · intro i hi
    have h := hout₁ i hi
    simp only [List.length_nil, Nat.zero_le, true_and, zero_add, Nat.sub_zero, hsrcLen] at h
    rw [h]
    have hgetEq : ([] ++ m :: mid ++ src ++ suf)[i]'(hlen₁ ▸ hi) = (m :: u)[i]'(hlenOut ▸ hi) :=
      List.getElem_of_eq hcsSplit.symm _
    rw [hgetEq, hsrcEq]
  · have hlen_u' : u'.reverse.length + 2 = (m :: u).length := by
      rw [hcs_last]; simp
    have hsize := congrArg List.length huSplit
    simp only [List.length_append, hmidLen, hsrcLen] at hsize
    rw [hlen_u', he, List.length_cons]
    constructor <;> nlinarith

set_option maxHeartbeats 3000000 in
private theorem row_timed {k : ℕ} (hk : k + 1 ≤ w)
    (tData tSep tCur tSrc : Fin w)
    (hD0 : tData ≠ 0) (hS0 : tSep ≠ 0) (hC0 : tCur ≠ 0) (hR0 : tSrc ≠ 0)
    (hDS : tData ≠ tSep) (hDC : tData ≠ tCur) (hDR : tData ≠ tSrc)
    (hSC : tSep ≠ tCur) (hSR : tSep ≠ tSrc) (hCR : tCur ≠ tSrc)
    (hDgt : k < tData.val) (hSgt : k < tSep.val) (hCgt : k < tCur.val) (hRgt : k < tSrc.val)
    (b : Fin k → ℤ) (r : Fin k) (cs : List (Cell w))
    (hinv : UnpackInv hk tData tSep tCur tSrc b r.val cs) :
    ∃ cs' time,
      UnpackInv hk tData tSep tCur tSrc b (r.val + 1) cs' ∧
      Reach (unpackCompProg tData tSep tCur tSrc (rhsTrackOf hk r) hS0 hC0 hR0
          (rhsTrackOf_ne_zero hk r))
        (rest cs []) [] (· = ⟨rest cs' [], [], false⟩) time ∧
      compPos b r.val * (b r).natAbs.size ≤ time ∧
      time ≤ (200 * w + 800) * (compPos b r.val * (b r).natAbs.size + inputLen b) := by
  let tDst := rhsTrackOf hk r
  have hDst0 : tDst ≠ 0 := rhsTrackOf_ne_zero hk r
  have hDstD : tDst ≠ tData := fun h => by
    have := congrArg Fin.val h; simp [tDst, rhsTrackOf] at this; omega
  have hDstS : tDst ≠ tSep := fun h => by
    have := congrArg Fin.val h; simp [tDst, rhsTrackOf] at this; omega
  have hDstC : tDst ≠ tCur := fun h => by
    have := congrArg Fin.val h; simp [tDst, rhsTrackOf] at this; omega
  have hDstR : tDst ≠ tSrc := fun h => by
    have := congrArg Fin.val h; simp [tDst, rhsTrackOf] at this; omega
  let pos := compPos b r.val
  let len := (b r).natAbs.size
  let sign := decide (b r < 0)
  have hL : cs.length = inputLen b := hinv.len
  have hpos1 : 1 ≤ pos := by simp [pos, compPos]
  have hpos_succ : compPos b (r.val + 1) = pos + 1 + len := by
    have h1 := compPos_succ b r.isLt
    simp only [Fin.eta] at h1
    have hint : intLen (b r) = len + 1 := by unfold intLen; omega
    omega
  have hbound : pos + 1 + len ≤ cs.length := by
    rw [hL, ← hpos_succ]; exact compPos_le_inputLen b (r.val + 1)
  have hm : Marked cs := by
    have hne : cs ≠ [] := by intro h; rw [h] at hL; have := one_le_inputLen b; simp at hL; omega
    obtain ⟨m, u, hcs⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨m, u, hcs, ?_, fun c hc => ?_⟩
    · have h0 := hinv.mark 0 (by simp [hcs])
      have heq : cs[0]'(by simp [hcs]) = m := by rw [List.getElem_of_eq hcs]; rfl
      simpa [heq] using h0
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
      have h1 := hinv.mark (j + 1) (by simp [hcs]; omega)
      have heq : cs[j + 1]'(by simp [hcs]; omega) = u[j]'hj := by rw [List.getElem_of_eq hcs]; rfl
      simpa [heq] using h1
  obtain ⟨hptSep, hptData, hptMag⟩ := parsedTape_comp_spec tData tSep hDS b r
  have hsepBefore : ∀ i (hi : i < cs.length), i < pos → cs[i] tSep = false := by
    intro i hi hlt; rw [hinv.sep i hi]; dsimp only [pos] at hlt; simp [hlt]
  have hsepAt : (cs[pos]'(by omega)) tSep = true := by
    rw [hinv.sep pos (by omega)]
    have hnot : ¬ pos < compPos b r.val := Nat.lt_irrefl _
    simp only [hnot, ite_false]
    exact hptSep
  have hsepMag : ∀ i (hi : i < cs.length), pos + 1 ≤ i → i < pos + 1 + len → cs[i] tSep = false := by
    intro i hi hge hlt
    rw [hinv.sep i hi]
    have hnot : ¬ i < compPos b r.val := by dsimp only [pos] at hge; omega
    simp only [hnot, ite_false]
    have hj : i - (pos + 1) < len := by omega
    have hidx : compPos b r.val + 1 + (i - (pos + 1)) = i := by dsimp only [pos]; omega
    have h := (hptMag (i - (pos + 1)) hj).1
    have hget : (parsedTape w tData tSep b)[i]'(by rw [length_parsedTape, ← hL]; exact hi) =
        (parsedTape w tData tSep b)[compPos b r.val + 1 + (i - (pos + 1))]'(by
          rw [length_parsedTape, ← hL]; omega) := by congr 1; exact hidx.symm
    rw [hget]; exact h
  have hsepAfter : ∀ (h : pos + 1 + len < cs.length), (cs[pos + 1 + len]'h) tSep = true := by
    intro h
    rw [hinv.sep (pos + 1 + len) h]
    have hnot : ¬ pos + 1 + len < compPos b r.val := by dsimp only [pos]; omega
    simp only [hnot, ite_false]
    have hr1 : r.val + 1 < k := by
      by_contra hge
      have heq : r.val + 1 = k := by omega
      rw [← hpos_succ, heq, compPos_k, ← hL] at h
      omega
    have hnext := (parsedTape_comp_spec tData tSep hDS b ⟨r.val + 1, hr1⟩).1
    have hget : (parsedTape w tData tSep b)[pos + 1 + len]'(by rw [length_parsedTape, ← hL]; exact h) =
        (parsedTape w tData tSep b)[compPos b (r.val + 1)]'(by
          rw [length_parsedTape, ← hL, hpos_succ]; exact h) := by congr 1; exact hpos_succ.symm
    rw [hget]; exact hnext
  -- Stage 1: `markCompStage`
  let st1 := markCompStage tData tSep tCur tSrc hS0 hC0 hR0
  let cs1 := st1.out cs
  obtain ⟨hlen1, hbit1, hcells1⟩ :=
    markComp_spec tData tSep tCur tSrc hS0 hC0 hR0 cs pos len hpos1 hbound hm
      hsepBefore hsepAt hsepMag hsepAfter
  change cs1.length = cs.length at hlen1
  have hbit1_eq : st1.bit cs = sign := by
    rw [hbit1, hinv.data pos (by omega)]; exact hptData
  have hm1 : Marked cs1 := st1.marked cs hm
  have hcur1 : ∀ i (hi : i < cs1.length), cs1[i] tCur = decide (i = 0) := by
    intro i hi
    have hi' : i < cs.length := hlen1 ▸ hi
    dsimp only [cs1]
    rw [hcells1 i hi']
    by_cases hi0 : i = 0
    · subst hi0
      have hne1 : (0 : ℕ) ≠ pos := by omega
      have hne2 : ¬ (pos + 1 ≤ 0 ∧ 0 < pos + 1 + len) := by omega
      simp [hne1]
    · simp only [hi0, ite_false, decide_false]
      split_ifs
      · simp [hSC.symm, hinv.cur i hi']
      · simp [hCR, hinv.cur i hi']
      · exact hinv.cur i hi'
  have hsrc1 : ∀ i (hi : i < cs1.length), cs1[i] tSrc = decide (pos + 1 ≤ i ∧ i < pos + 1 + len) := by
    intro i hi
    have hi' : i < cs.length := hlen1 ▸ hi
    dsimp only [cs1]
    rw [hcells1 i hi']
    by_cases hmag : pos + 1 ≤ i ∧ i < pos + 1 + len
    · have hne : i ≠ pos := by omega
      simp [hne, hmag]
    · simp only [hmag, ite_false]
      split_ifs <;> simp [hSR.symm, hCR.symm, hinv.src i hi']
  -- Stage 2: `copyMagMachine`
  obtain ⟨cs2, steps2, hlen2, hcells2, hreach2, hsteps2⟩ :=
    copy_timed tData tCur tSrc tDst sign hCR hDstC hDstR cs1 pos len hpos1
      (hlen1.symm ▸ hbound) hm1 hcur1 hsrc1
  have hcur2 : ∀ i (hi : i < cs2.length), cs2[i] tCur = decide (i = len) := by
    intro i hi; rw [hcells2 i hi]; simp
  have hm2 : Marked cs2 := by
    have hne : cs2 ≠ [] := by intro h; rw [h] at hlen2; simp at hlen2; omega
    obtain ⟨m, u, hcs2⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨m, u, hcs2, ?_, fun c hc => ?_⟩
    · have h0 := hcells2 0 (by simp [hcs2])
      have hc0 := hcells1 0 (by omega)
      have hmark0 := hinv.mark 0 (by omega)
      have hne1 : (0 : ℕ) ≠ pos := by omega
      have hne2 : ¬ (pos + 1 ≤ 0 ∧ 0 < pos + 1 + len) := by omega
      have hget0 : cs2[0]'(by simp [hcs2]) = m := by rw [List.getElem_of_eq hcs2]; rfl
      have htrue : (cs2[0]'(by simp [hcs2])) 0 = true := by
        rw [h0]
        have hcs1_0 : (cs1[0]'(by rw [hlen1]; omega)) 0 = true := by
          dsimp only [cs1]; rw [hc0]; simp [hne1, hC0.symm, hmark0]
        split_ifs <;> simp [hC0.symm, hR0.symm, hDst0.symm, hcs1_0]
      simpa [hget0] using htrue
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
      have hj2 : j + 1 < cs2.length := by simp [hcs2]; omega
      have hj1 : j + 1 < cs.length := by omega
      have h0 := hcells2 (j + 1) hj2
      have hc0 := hcells1 (j + 1) hj1
      have hmark := hinv.mark (j + 1) hj1
      have hgetj : cs2[j + 1]'hj2 = u[j]'hj := by rw [List.getElem_of_eq hcs2]; rfl
      have hfalse : (cs2[j + 1]'hj2) 0 = false := by
        rw [h0]
        have hcs1_j : (cs1[j + 1]'(by rw [hlen1]; omega)) 0 = false := by
          dsimp only [cs1]; rw [hc0]
          split_ifs <;> simp [hS0.symm, hR0.symm, hC0.symm, hmark]
        split_ifs <;> simp [hC0.symm, hR0.symm, hDst0.symm, hcs1_j]
      simpa [hgetj] using hfalse
  -- Stage 3: `signExtStage`
  let st3 := signExtStage tCur tDst sign hC0 hDst0
  let cs3 := st3.out cs2
  -- Compose `h1` and `branch` directly in `Runs` (since `h1` sets `bit = sign`!):
  have h1 := st1.reach cs [] hm
  have h3 := st3.reach cs2 [] hm2
  have h23 : Reach (.seq ((copyMagMachine tData tCur tSrc tDst sign).prog (.rewind sign) fun _ => false)
      st3.prog) (rest cs1 []) [] (· = ⟨rest cs3 [], [], false⟩)
      ((copyMagMachine tData tCur tSrc tDst sign).progTime steps2 + st3.time cs2) :=
    (hreach2.mono (fun t ht => by subst ht; exact ⟨rfl, rfl⟩) rfl).seq h3
  have hall : Reach (unpackCompProg tData tSep tCur tSrc tDst hS0 hC0 hR0 hDst0)
      (rest cs []) [] (· = ⟨rest cs3 [], [], false⟩)
      (st1.time cs + ((copyMagMachine tData tCur tSrc tDst sign).progTime steps2 + st3.time cs2 + 1)) := by
    intro breg ω
    obtain ⟨t1, ht1, hr1⟩ := h1 breg ω
    rw [ht1, hbit1_eq] at hr1
    obtain ⟨t3, ht3, hr23⟩ := h23 sign (shiftBits 0 ω)
    have hrb : Runs (.branch
        (.seq ((copyMagMachine tData tCur tSrc tDst true).prog (.rewind true) fun _ => false)
          (signExtStage tCur tDst true hC0 hDst0).prog)
        (.seq ((copyMagMachine tData tCur tSrc tDst false).prog (.rewind false) fun _ => false)
          (signExtStage tCur tDst false hC0 hDst0).prog))
        ⟨rest cs1 [], [], sign⟩ (shiftBits 0 ω) t3 0
      ((copyMagMachine tData tCur tSrc tDst sign).progTime steps2 + st3.time cs2 + 1) := by
      apply Runs.branch
      unfold st3 at hr23 ⊢
      generalize sign = s at hr23 ⊢
      cases s <;> exact hr23
    exact ⟨t3, ht3, runs_congr (Runs.seq hr1 hrb) rfl rfl⟩
  obtain ⟨cs', time, inv', reach', _⟩ :=
    unpackComp_step hk tData tSep tCur tSrc hD0 hS0 hC0 hR0 hDS hDC hDR hSC hSR hCR
      hDgt hSgt hCgt hRgt b r cs hinv
  refine ⟨cs', time, inv', reach', ?_⟩
  obtain ⟨_, _, run⟩ := hall false (fun _ => false)
  obtain ⟨_, _, run'⟩ := reach' false (fun _ => false)
  rw [(run.unique run').2.2]
  have hL1 : 1 ≤ inputLen b := one_le_inputLen b
  have ht1 : st1.time cs ≤ (18 * 4 + 11 * w + 6) * inputLen b := by
    simpa [st1, markCompStage, markCompTransducer, Transducer.rightStage, codeBool3, hL] using
      Transducer.stageTime_le (w := w) (k := 4) (n := inputLen b) hL1
  have ht3 : st3.time cs2 ≤ (18 * 2 + 11 * w + 6) * inputLen b := by
    simpa [st3, signExtStage, signExtTransducer, Transducer.rightStage, Code.bool, hlen2, hlen1,
      hL] using Transducer.stageTime_le (w := w) (k := 2) (n := inputLen b) hL1
  rw [hlen1, hL] at hsteps2
  change pos * len ≤ _ ∧ _ ≤ (200 * w + 800) * (pos * len + inputLen b)
  simp only [Machine.progTime, Machine.cost, copyMagMachine, copyQCode]
  constructor
  · nlinarith [hsteps2.1]
  · nlinarith [hsteps2.2, Nat.mul_le_mul_left w hsteps2.2,
      Nat.mul_le_mul_left w hL1, Nat.zero_le (w * (pos * len))]

private theorem prefix_timed {k : ℕ} (hk : k + 1 ≤ w)
    (tData tSep tCur tSrc : Fin w)
    (hD0 : tData ≠ 0) (hS0 : tSep ≠ 0) (hC0 : tCur ≠ 0) (hR0 : tSrc ≠ 0)
    (hDS : tData ≠ tSep) (hDC : tData ≠ tCur) (hDR : tData ≠ tSrc)
    (hSC : tSep ≠ tCur) (hSR : tSep ≠ tSrc) (hCR : tCur ≠ tSrc)
    (hDgt : k < tData.val) (hSgt : k < tSep.val) (hCgt : k < tCur.val) (hRgt : k < tSrc.val)
    (b : Fin k → ℤ) (r : ℕ) (hr : r ≤ k) :
    ∃ cs time,
      UnpackInv hk tData tSep tCur tSrc b r cs ∧
      Reach (unpackPrefixProg hk tData tSep tCur tSrc hS0 hC0 hR0 r hr)
        (rest (parsedTape w tData tSep b) []) [] (At (rest cs []) []) time ∧
      work b r ≤ time ∧ time ≤ (200 * w + 800) * (work b r + r * inputLen b) := by
  induction r with
  | zero =>
    refine ⟨parsedTape w tData tSep b, 0,
      unpackInv_zero hk tData tSep tCur tSrc hD0 hS0 hC0 hR0 hDC hSC hDR hSR hDgt hSgt b,
      Reach.skip _ _, by simp [work]⟩
  | succ r ih =>
    obtain ⟨cs₁, t₁, hinv₁, hreach₁, htime₁⟩ := ih (by omega)
    obtain ⟨cs₂, t₂, hinv₂, hreach₂, htime₂⟩ :=
      row_timed hk tData tSep tCur tSrc hD0 hS0 hC0 hR0 hDS hDC hDR hSC hSR hCR
        hDgt hSgt hCgt hRgt b ⟨r, hr⟩ cs₁ hinv₁
    refine ⟨cs₂, t₁ + t₂, hinv₂,
      hreach₁.seq (hreach₂.mono (fun t ht => by subst ht; exact ⟨rfl, rfl⟩) rfl), ?_⟩
    rw [work, dite_eq_left (show r < k from hr)]
    dsimp only at htime₂
    constructor
    · exact Nat.add_le_add htime₁.1 htime₂.1
    · exact (Nat.add_le_add htime₁.2 htime₂.2).trans (by ring_nf; exact le_rfl)

theorem layout_timed (w k : ℕ) (hw : k + 5 ≤ w) (b : Fin k → ℤ) (ω : Stream) :
    letI : NeZero w := ⟨by omega⟩
    ∃ time,
      Runs (buildRhsLayoutProg w k hw) (ordInput b) ω
        ⟨rest (rhsLayout w (inputLen b) b) [], [], false⟩ 0 time ∧
      work b k ≤ time ∧ time ≤ (200 * w + 800) * (work b k + (k + 1) * inputLen b) := by
  let : NeZero w := ⟨by omega⟩
  let tData : Fin w := ⟨w - 1, by omega⟩
  let tSep : Fin w := ⟨w - 2, by omega⟩
  let tCur : Fin w := ⟨w - 3, by omega⟩
  let tSrc : Fin w := ⟨w - 4, by omega⟩
  have hD0 : tData ≠ 0 := by intro h; have := congrArg Fin.val h; simp [tData] at this; omega
  have hS0 : tSep ≠ 0 := by intro h; have := congrArg Fin.val h; simp [tSep] at this; omega
  have hC0 : tCur ≠ 0 := by intro h; have := congrArg Fin.val h; simp [tCur] at this; omega
  have hR0 : tSrc ≠ 0 := by intro h; have := congrArg Fin.val h; simp [tSrc] at this; omega
  have hDS : tData ≠ tSep := by intro h; have := congrArg Fin.val h; simp [tData, tSep] at this; omega
  have hDC : tData ≠ tCur := by intro h; have := congrArg Fin.val h; simp [tData, tCur] at this; omega
  have hDR : tData ≠ tSrc := by intro h; have := congrArg Fin.val h; simp [tData, tSrc] at this; omega
  have hSC : tSep ≠ tCur := by intro h; have := congrArg Fin.val h; simp [tSep, tCur] at this; omega
  have hSR : tSep ≠ tSrc := by intro h; have := congrArg Fin.val h; simp [tSep, tSrc] at this; omega
  have hCR : tCur ≠ tSrc := by intro h; have := congrArg Fin.val h; simp [tCur, tSrc] at this; omega
  have hDgt : k < tData.val := by simp [tData]; omega
  have hSgt : k < tSep.val := by simp [tSep]; omega
  have hCgt : k < tCur.val := by simp [tCur]; omega
  have hRgt : k < tSrc.val := by simp [tSrc]; omega
  have hparse := parseProg_runs w tData tSep b ω
  obtain ⟨cs, tUnpack, hinv, hreachU, htimeU⟩ :=
    prefix_timed (by omega) tData tSep tCur tSrc hD0 hS0 hC0 hR0
      hDS hDC hDR hSC hSR hCR hDgt hSgt hCgt hRgt b k le_rfl

  obtain ⟨tU, ⟨hl, hr⟩, runU⟩ := hreachU false (shiftBits 0 ω)
  cases tU with
  | mk left right bit =>
    change left = _ at hl
    change right = _ at hr
    subst left right
    have hm : Marked cs := by
      have hne : cs ≠ [] := by
        intro h; rw [h] at hinv; have := one_le_inputLen b; have := hinv.len; simp at this; omega
      obtain ⟨m, u, hcs⟩ := List.exists_cons_of_ne_nil hne
      refine ⟨m, u, hcs, ?_, fun c hc => ?_⟩
      · have h0 := hinv.mark 0 (by simp [hcs])
        have heq : cs[0]'(by simp [hcs]) = m := by rw [List.getElem_of_eq hcs]; rfl
        simpa [heq] using h0
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
        have h1 := hinv.mark (j + 1) (by simp [hcs]; omega)
        have heq : cs[j + 1]'(by simp [hcs]; omega) = u[j]'hj := by rw [List.getElem_of_eq hcs]; rfl
        simpa [heq] using h1
    let stClear := clearTrackStage tData hD0
    have clear := stClear.runs hm [] bit (shiftBits 0 (shiftBits 0 ω))
    have combined := Runs.seq hparse (Runs.seq runU clear)
    obtain ⟨d, run, _⟩ := buildRhsLayoutProg_runs w k hw b ω
    refine ⟨d, run, ?_⟩
    rw [(combined.unique run).2.2]
    have hL1 := one_le_inputLen b
    have hp := parseTime_le w b
    have hc : stClear.time cs ≤ (18 * 2 + 11 * w + 6) * inputLen b := by
      simpa [stClear, clearTrackStage, clearTrackTransducer, Transducer.rightStage, Code.bool,
        hinv.len] using Transducer.stageTime_le (w := w) (k := 2) (n := inputLen b) hL1
    constructor
    · omega
    · nlinarith [htimeU.2]

variable {k m : ℕ}

/-- All but one magnitude have bounded bit length. The exceptional row can vary. -/
theorem work_short (b : Fin k → ℤ) (d : ℕ) (j : Fin k)
    (h : ∀ i, i ≠ j → (b i).natAbs.size ≤ d) (r : ℕ) (hr : r ≤ k) :
    work b r ≤ r * ((1 + k * (1 + d) + d) * inputLen b) := by
  induction r with
  | zero => simp [work]
  | succ r ih =>
    rw [work, dite_eq_left (show r < k from hr), Nat.succ_mul]
    apply Nat.add_le_add (ih (by omega))
    by_cases e : (⟨r, hr⟩ : Fin k) = j
    · have hp : compPos b r ≤ 1 + k * (1 + d) := by
        unfold compPos
        apply Nat.add_le_add_left
        calc
          _ ≤ ∑ _ : Fin k, (1 + d) := by
            apply Finset.sum_le_sum
            intro i _
            split
            · unfold intLen
              exact Nat.add_le_add_left (h i (by intro eq; have := congrArg Fin.val (eq.trans e.symm); simp at this; omega)) _
            · omega
          _ = _ := by simp
      have hl := compPos_le_inputLen b (r + 1)
      rw [compPos_succ b (show r < k from hr), intLen] at hl
      exact Nat.mul_le_mul (by omega) (by omega)
    · exact (Nat.mul_le_mul (compPos_le_inputLen b r) (h _ e)).trans
        (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega))

open Prepare Partition

variable (A : Matrix (Fin k) (Fin m) ℤ)

theorem prep_timed (b : Fin k → ℤ) (ω : Stream) :
    ∃ t, Runs (prepRestProg A) (ordInput b) ω ⟨rest (inputCells A b) [], [], false⟩ 0 t ∧
      work b k ≤ t ∧ t ≤ (200 * W A + 800) * (work b k + (k + 1) * inputLen b) := by
  exact layout_timed (W A) k (by have := le_W A; omega) b ω

theorem ordinaryPrepare_short (d : ℕ) :
    ∃ C : ℕ, ∀ b : Fin k → ℤ, (∃ j, ∀ i, i ≠ j → (b i).natAbs.size ≤ d) →
      ∀ ω, ∃ cs t,
        Runs (.seq (prepRestProg A) (fullPrepareStage A).prog) (ordInput b) ω
          ⟨rest cs [], [], decide (partitionBoxes A b ≠ [])⟩ 0 t ∧
        t ≤ C * inputLen b ∧ decodeBoxes A cs = partitionAffineBoxes A b := by
  obtain ⟨C, hC⟩ := ordinaryPrepare_runs A (prepRestProg A)
    (fun b => (200 * W A + 800) * (work b k + (k + 1) * inputLen b)) (by
      intro b ω
      obtain ⟨t, run, _, ht⟩ := prep_timed A b ω
      exact ⟨t, run, ht⟩)
  refine ⟨(200 * W A + 800) * (k * (1 + k * (1 + d) + d) + (k + 1)) + C, ?_⟩
  rintro b ⟨j, hj⟩ ω
  obtain ⟨cs, t, run, ht, hd⟩ := hC b ω
  refine ⟨cs, t, run, ht.trans ?_, hd⟩
  rw [Nat.add_mul _ C, Nat.mul_assoc, Nat.add_mul _ (k + 1), Nat.mul_assoc k]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add (work_short b d j hj k le_rfl) le_rfl)) le_rfl

theorem work_mono (b : Fin k → ℤ) : Monotone (work b) := by
  apply monotone_nat_of_le_succ
  intro r
  rw [work]
  exact Nat.le_add_right _ _

theorem work_unbounded (hk : 2 ≤ k) (C : ℕ) :
    ∃ b : Fin k → ℤ, C * inputLen b < work b k := by
  let n := C * (k + 1)
  let b : Fin k → ℤ := fun _ => ((2 ^ n : ℕ) : ℤ)
  have hl : inputLen b = 1 + k * (1 + (n + 1)) := by
    simp [inputLen, intLen, b, Nat.size_pow]
  have hp : compPos b 1 = 1 + (1 + (n + 1)) := by
    rw [compPos_succ b (r := 0) (by omega), compPos_zero]
    simp [intLen, b, Nat.size_pow]

  refine ⟨b, lt_of_lt_of_le ?_ (work_mono b hk)⟩
  rw [hl, work, dite_eq_left (show 1 < k by omega), hp]
  have hs : (b ⟨1, hk⟩).natAbs.size = n + 1 := by simp [b, Nat.size_pow]
  rw [hs]
  have he : C * k ≤ n := by unfold n; nlinarith
  have hc : C ≤ n := by unfold n; nlinarith
  nlinarith [Nat.mul_le_mul_right (1 + (n + 1)) he]

/-- Even allowing any final tape and draw count, the existing converter has no
uniform linear time bound for two or more rows. -/
theorem prepRestProg_unbounded (hk : 2 ≤ k) (C : ℕ) :
    ∃ b : Fin k → ℤ, ∀ ω t n d,
      Runs (prepRestProg A) (ordInput b) ω t n d → C * inputLen b < d := by
  obtain ⟨b, hb⟩ := work_unbounded hk C
  refine ⟨b, fun ω t n d run => ?_⟩
  obtain ⟨_, actual, lo, _⟩ := prep_timed A b ω
  rw [(actual.unique run).2.2]
  exact hb.trans_le lo

private theorem work_pair (b : Fin k → ℤ) (i j : Fin k) (h : i.val < j.val) :
    (b i).natAbs.size * (b j).natAbs.size ≤ work b k := by

  have hp : (b i).natAbs.size ≤ compPos b j.val := by
    have hs := Finset.single_le_sum (f := fun r : Fin k =>
      if r.val < j.val then intLen (b r) else 0) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    rw [ite_eq_left h, intLen] at hs
    unfold compPos
    omega
  apply le_trans _ (work_mono b (show j.val + 1 ≤ k from j.isLt))
  rw [work, dite_eq_left j.isLt]
  exact (Nat.mul_le_mul_right _ hp).trans (Nat.le_add_left _ _)

theorem short_of_work (hk : 0 < k) (b : Fin k → ℤ) (C : ℕ)
    (hc : work b k ≤ C * inputLen b) :
    ∃ j, ∀ i, i ≠ j → (b i).natAbs.size ≤ C * (1 + 2 * k) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => (b i).natAbs.size) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  refine ⟨j, fun i h => ?_⟩
  have hi := hj i (Finset.mem_univ _)
  by_cases hz : (b j).natAbs.size = 0
  · omega
  have hp : (b i).natAbs.size * (b j).natAbs.size ≤ work b k := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => h (Fin.ext e)) with lt | gt
    · exact work_pair b i j lt
    · rw [Nat.mul_comm]; exact work_pair b j i gt
  have hl : inputLen b ≤ (1 + 2 * k) * (b j).natAbs.size := by
    calc
      inputLen b ≤ 1 + ∑ _ : Fin k, (1 + (b j).natAbs.size) :=
        Nat.add_le_add_left (Finset.sum_le_sum fun r hr => Nat.add_le_add_left (hj r hr) 1) 1
      _ = 1 + k * (1 + (b j).natAbs.size) := by simp
      _ ≤ _ := by nlinarith [Nat.mul_le_mul_left k (show 1 ≤ (b j).natAbs.size by omega)]
  have bound := hp.trans (hc.trans (Nat.mul_le_mul_left C hl))
  rw [← Nat.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_right bound (by omega)

/-- Characterization for the existing preparation program on any input family. -/
theorem ordinaryPrepare_iff (hk : 0 < k) (P : (Fin k → ℤ) → Prop) :
    (∃ C : ℕ, ∀ b, P b → ∀ ω, ∃ cs t,
      Runs (.seq (prepRestProg A) (fullPrepareStage A).prog) (ordInput b) ω
        ⟨rest cs [], [], decide (partitionBoxes A b ≠ [])⟩ 0 t ∧
      t ≤ C * inputLen b ∧ decodeBoxes A cs = partitionAffineBoxes A b) ↔
    (∃ d : ℕ, ∀ b, P b → ∃ j, ∀ i, i ≠ j → (b i).natAbs.size ≤ d) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C * (1 + 2 * k), fun b hb => short_of_work hk b C ?_⟩
    obtain ⟨cs, t, run, ht, _⟩ := hC b hb (fun _ => false)
    obtain ⟨_, actual, lo, _⟩ := prep_timed A b (fun _ => false)
    generalize hdraw : (0 : ℕ) = draws at run
    cases run with
    | seq first _ =>
      have he := (actual.unique first).2.2
      omega
  · rintro ⟨d, hd⟩
    obtain ⟨C, hC⟩ := ordinaryPrepare_short A d
    exact ⟨C, fun b hb => hC b (hd b hb)⟩

end LinearFiber.InputConversion.MultiRow
