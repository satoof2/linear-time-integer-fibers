module

public import LinearFiber.UnaryModel

/-!
# A fixed decoder for the cells on the left stack

A tape at rest holds its cells on the left stack as `rest cs [] = physL cs.reverse`, each cell
reversed. For a fixed positive width `w` this bit string determines `cs`. This module gives a
computable decoder `leftCells w` and the decoder of the output tracks built on it.

* `physL_injective`, `rest_nil_injective`: for `0 < w` the left stack determines the cells.
* `leftCells_rest`: `leftCells w (rest cs []) = cs`, so `leftCells w` is a left inverse of
  `fun cs => rest cs []`. On bit strings that are not of this form its value is unspecified.
* `outDecode outT t i = (num (outT i) (leftCells w t.left)).toNat` depends only on the fixed output
  tracks `outT` and on the tape `t`: it receives no right-hand side, no random stream and no
  intended answer.
* `outDecode_rest`: on `t = ⟨rest cs [], [], b⟩`, reading `some (outDecode outT t)` when the
  register is set and `none` otherwise is `UnaryModel.tapeOutput outT cs b`.

The decoder is an observation convention applied to the final tape. Nothing here bounds the time
needed to write the output to the right stack.
-/

@[expose] public section

namespace LinearFiber.LeftDecode

open LinearFiber.Cost LinearFiber.Arithmetic LinearFiber.UnaryModel

variable {w : ℕ}

/-! ## 1. Cutting a bit string into cells -/

/-- Cut `l` into blocks of `w` bits, at most `n` of them; each block is read reversed, as `physL`
stores it. -/
def chunks (w : ℕ) : ℕ → List Bool → List (Cell w)
  | 0, _ => []
  | n + 1, l => if l = [] then [] else Cell.dec w (l.take w).reverse :: chunks w n (l.drop w)

/-- The cells whose left stack, at rest, is `l` (nearest cell last, as in `rest`). -/
def leftCells (w : ℕ) (l : List Bool) : List (Cell w) := (chunks w l.length l).reverse

theorem length_physL (L : List (Cell w)) : (physL L).length = w * L.length := by
  induction L with
  | nil => simp
  | cons c L ih => simp [ih]; ring

theorem chunks_physL (hw : 0 < w) (L : List (Cell w)) :
    ∀ n, (physL L).length ≤ n → chunks w n (physL L) = L := by
  induction L with
  | nil => intro n _; cases n <;> simp [chunks]
  | cons c L ih =>
    intro n hn
    have hlen : (physL (c :: L)).length = w + (physL L).length := by simp
    cases n with
    | zero => omega
    | succ n =>
      have hne : physL (c :: L) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have htake : (physL (c :: L)).take w = c.enc.reverse := by simp
      have hdrop : (physL (c :: L)).drop w = physL L := by simp
      simp only [chunks, hne, ite_false, htake, hdrop, List.reverse_reverse, Cell.dec_enc]
      rw [ih n (by omega)]

/-! ## 2. The left stack determines the cells -/

theorem leftCells_physL (hw : 0 < w) (cs : List (Cell w)) :
    leftCells w (physL cs.reverse) = cs := by
  simp [leftCells, chunks_physL hw cs.reverse _ le_rfl]

theorem leftCells_rest (hw : 0 < w) (cs : List (Cell w)) : leftCells w (rest cs []) = cs := by
  simpa [rest] using leftCells_physL hw cs

theorem leftInverse_leftCells (hw : 0 < w) :
    Function.LeftInverse (leftCells w) (fun cs : List (Cell w) => rest cs []) :=
  leftCells_rest hw

theorem rest_nil_injective (hw : 0 < w) :
    Function.Injective (fun cs : List (Cell w) => rest cs []) :=
  (leftInverse_leftCells hw).injective

theorem physL_injective (hw : 0 < w) : Function.Injective (physL : List (Cell w) → List Bool) := by
  intro L L' h
  have h' : rest L.reverse [] = rest L'.reverse [] := by simp [rest, h]
  simpa using rest_nil_injective hw h'

/-- Without the hypothesis `0 < w` the left stack is always empty and determines nothing. -/
theorem physL_width_zero (L : List (Cell 0)) : physL L = [] := by
  have := length_physL L
  simpa using this

/-! ## 3. Decoding the output tracks -/

/-- Read the output tracks `outT` from the cells on the left stack of `t`. -/
def outDecode {m : ℕ} (outT : Fin m → Fin w) (t : Tape) (i : Fin m) : ℕ :=
  (num (outT i) (leftCells w t.left)).toNat

theorem outDecode_rest [NeZero w] {m : ℕ} (outT : Fin m → Fin w) (cs : List (Cell w)) (b : Bool) :
    (if (⟨rest cs [], [], b⟩ : Tape).bit then some (outDecode outT ⟨rest cs [], [], b⟩) else none)
      = tapeOutput outT cs b := by
  have : outDecode outT ⟨rest cs [], [], b⟩ = fun i => (num (outT i) cs).toNat := by
    funext i; simp [outDecode, leftCells_rest (Nat.pos_of_neZero w)]
  simp [tapeOutput, this]

/-- The same statement for any tape of that shape, as `DecodedRestart.Decodes` uses it. -/
theorem outDecode_eq [NeZero w] {m : ℕ} (outT : Fin m → Fin w) (cs : List (Cell w)) {t : Tape}
    (ht : t = ⟨rest cs [], [], t.bit⟩) :
    (if t.bit then some (outDecode outT t) else none) = tapeOutput outT cs t.bit := by
  rw [ht]; exact outDecode_rest outT cs t.bit

/-! ## 4. Examples -/

section Examples

/-- Empty tape: the output reads as zero. -/
example : outDecode (w := 1) (fun _ : Fin 1 => 0) ⟨rest ([] : List (Cell 1)) [], [], true⟩ = fun _ => 0 := by
  funext i; simp [outDecode, leftCells, chunks, rest, num, track, sval]

/-- Two cells of width 2 are recovered. -/
example : leftCells 2 (rest [![true, false], ![false, true]] []) =
    [![true, false], ![false, true]] :=
  leftCells_rest (by norm_num) _

/-- A failed register reads as `none`, whatever the cells. -/
example (outT : Fin 3 → Fin 2) (cs : List (Cell 2)) :
    (if (⟨rest cs [], [], false⟩ : Tape).bit then some (outDecode outT ⟨rest cs [], [], false⟩)
      else none) = none := by
  simp

example (outT : Fin 3 → Fin 2) (cs : List (Cell 2)) :
    tapeOutput outT cs false = none := by
  rw [← outDecode_rest]; simp

end Examples

end LinearFiber.LeftDecode
