module

public import LinearFiber.EffectiveDecision
public import LinearFiber.EffectiveInput
import Mathlib.Tactic

@[expose] public section
namespace LinearFiber.EffectiveAuxInput
open MultiTape SerialTracks AlignmentBounds InputConversion InputEncoding
open Arithmetic (Cell rest tcBits Marked)
open EffectiveTables EffectiveTables.Selection EffectiveDecision
variable {k m w : ℕ}

def render (m : ℕ) (bit : Bool) [NeZero w] : Render k w := fun flag _ data j =>
  if j = 0 then flag else if h : j.val-1 < k then data ⟨_,h⟩
  else if j.val-1 < k+m then bit else false

def extra (m s : ℕ) := if m = 0 then 0 else s
def tailCount (m s : ℕ) := m + (m-1)*s

variable (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)
local notation "s₀" => Nat.size (Witness.witnessConst A)
local notation "L₀" => inputLen b
local notation "v₀" => auxInput A b

theorem length_eq : inputLen v₀ = L₀ + extra m s₀ + (m*L₀ + tailCount m s₀) := by
  rw [auxInput, Main.inputLen_auxRhs_pow2Bound]
  cases m <;> simp [extra, tailCount] ; ring

private theorem readBit (x : ℤ) (n i : ℕ) (hn : intLen x ≤ n) (hi : i < n) :
    (tcBits n x).getD i false = (digits x).getD i (sign x) := by
  rw [tcBits_eq_tcStream_append hn]
  change (digits x ++ List.replicate (n-x.natAbs.size) (sign x)).getD i false = _
  have hd : (digits x).length = x.natAbs.size := by simp [digits, length_tcStream, length_magBits]
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : i < (digits x).length
  · rw [List.getElem?_append_left h, List.getElem?_eq_getElem h]; rfl
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_getElem (by simp; omega),
      List.getElem_replicate, List.getElem?_eq_none (by omega)]
    rfl

variable [NeZero w]
def fill (m : ℕ) (bit : Bool) (sg : Fin k → Bool) : Cell w :=
  render m bit false sg sg

theorem cell_eq (i : ℕ) (hi : i < inputLen v₀) :
    (rhsLayout w (inputLen v₀) v₀)[i]'(by simpa [rhsLayout] using hi) =
      render m (decide (i < L₀ + extra m s₀)) (decide (i = 0)) (sign ∘ b)
        (fun r => (digits (b r)).getD i (sign (b r))) := by
  funext j
  unfold rhsLayout render
  erw [List.getElem_ofFn]
  split_ifs with hj g h
  · rfl
  · let r : Fin k := ⟨j.val-1,h⟩
    have e : v₀ ⟨j.val-1,by omega⟩ = b r :=
      Fin.append_left (α := ℤ) b (fun _ : Fin m => (Main.pow2Bound A b : ℤ)) r
    rw [e, readBit _ _ _ ((intLen_le_inputLen b r).trans (by rw [length_eq]; omega)) hi]
  · have hm : 0 < m := by omega
    let r : Fin m := ⟨j.val-1-k,by omega⟩
    have e : (⟨j.val-1,g⟩ : Fin (k+m)) = Fin.natAdd k r := by
      ext; simp [r]; omega
    have er : v₀ (Fin.natAdd k r) = (Main.pow2Bound A b : ℤ) :=
      Fin.append_right b (fun _ : Fin m => (Main.pow2Bound A b : ℤ)) r
    erw [e, er, EffectiveInput.Assembly.getD_tcBits_nat _ _ _ hi,
      Main.pow2Bound, Nat.testBit_two_pow_sub_one, extra, ite_eq_right (by omega), Nat.add_comm]
  · omega
  · rfl

def frontCells (m w : ℕ) [NeZero w] (b : Fin k → ℤ) : List (Cell w) :=
  columns (w := w) (render (k := k) m true) (sign ∘ b) true (fun i => ⟨[],digits (b i)⟩) (inputLen b)

theorem layout :
    rhsLayout w (inputLen v₀) v₀ =
      (frontCells m w b ++ List.replicate (extra m s₀) (fill m true (sign ∘ b))) ++
      List.replicate (m*L₀ + tailCount m s₀) (fill m false (sign ∘ b)) := by
  apply List.ext_getElem
  · simp only [rhsLayout, List.length_ofFn, List.length_append, frontCells, columns,
      List.length_replicate, length_eq]
  intro i hi _
  have hn : i < inputLen v₀ := by simpa [rhsLayout] using hi
  rw [cell_eq A b i hn]
  have hf : (frontCells m w b).length = L₀ := by simp [frontCells, columns]
  by_cases h : i < L₀
  · rw [List.getElem_append_left (by simp [hf]; omega), List.getElem_append_left (by omega)]
    simp [frontCells, columns, show i < L₀ + extra m s₀ by omega]
  have hp := one_le_inputLen b
  have hd : (fun r => (digits (b r)).getD i (sign (b r))) = sign ∘ b := by
    funext r
    have hr := intLen_le_inputLen b r
    unfold intLen at hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
      simp [digits, length_tcStream, length_magBits]; omega)]
    rfl
  rw [hd, decide_eq_false (show i ≠ 0 by omega)]
  by_cases he : i < L₀ + extra m s₀
  · rw [List.getElem_append_left (by simp [hf]; omega), List.getElem_append_right (by omega),
      List.getElem_replicate, decide_eq_true he]
    rfl
  · rw [List.getElem_append_right (by simp [hf]; omega), List.getElem_replicate, decide_eq_false he]
    rfl

def pad (m : ℕ) : Render k w := fun _ sg _ => fill m false sg

omit [NeZero w] in
private theorem rest_join (l r : List (Cell w)) :
    rest r (rest l []) = rest (l ++ r) [] := by
  simp [rest, Arithmetic.physL_append]

def rounds (k w m : ℕ) [NeZero w] : ℕ → P k w
  | 0 => .skip
  | p+1 => .seq (pass (pad m)) (rounds k w m p)


private theorem rounds_exec (b : Fin k → ℤ) (m : ℕ)
    (p : ℕ)
    (r : Fin k → Head) (ys : List (Cell w)) :
    ∃ r', Pure (rounds k w m p)
      (cfg (sign ∘ b) false (inputEnd b) ⟨marks (inputLen b),[]⟩ r (rest ys []))
      (cfg (sign ∘ b) false (inputEnd b) ⟨marks (inputLen b),[]⟩ r'
        (rest (ys ++ List.replicate (p*inputLen b) (fill m false (sign ∘ b))) []))
      (p*(4*inputLen b+2)) := by
  induction p generalizing r ys with
  | zero =>
    simp [rounds]
    exact ⟨r,fun _ => .skip⟩
  | succ p ih =>
    obtain ⟨r₁,h₁⟩ := EffectiveInput.Bank.pass_exec' (pad (w := w) m) (sign ∘ b) false (inputEnd b) r
      (inputLen b) (one_le_inputLen b) (rest ys [])
    have he : columns (pad (w := w) m) (sign ∘ b) false r (inputLen b) =
        List.replicate (inputLen b) (fill m false (sign ∘ b)) := by
      simp [columns, pad, List.ofFn_const]
    rw [he, rest_join] at h₁
    obtain ⟨r₂,h₂⟩ := ih r₁ (ys ++ List.replicate (inputLen b) (fill m false (sign ∘ b)))
    rw [Nat.succ_mul, Nat.add_comm (p*inputLen b), List.replicate_add, ← List.append_assoc,
      Nat.succ_mul, Nat.add_comm (p*(4*inputLen b+2))]
    exact ⟨r₂, Pure.seq h₁ h₂⟩

def fixed (k w m : ℕ) [NeZero w] (bit : Bool) : ℕ → P k w
  | 0 => .skip
  | n+1 => .seq (fixed k w m bit n) (.step fun q _ =>
      (q, .stay, .stay, (fun _ => .stay), .word (fill m bit q.1), .stay))

theorem fixed_exec (m : ℕ) (bit : Bool) (n : ℕ) (r : Fin k → Head) (ys : List (Cell w)) :
    Pure (fixed k w m bit n)
      (cfg (sign ∘ b) false (inputEnd b) ⟨marks L₀,[]⟩ r (rest ys []))
      (cfg (sign ∘ b) false (inputEnd b) ⟨marks L₀,[]⟩ r
        (rest (ys ++ List.replicate n (fill m bit (sign ∘ b))) [])) n := by
  induction n with
  | zero => simp [fixed]; exact fun _ => .skip
  | succ n ih =>
    rw [fixed, List.replicate_add, ← List.append_assoc, ← rest_join]
    refine Pure.seq ih ?_
    intro ω
    convert Exec.step using 1
    simp [update, bank, cfg, move, rest, Arithmetic.physL, act]
    rfl

def align (w : ℕ) [NeZero w] : P k w :=
  .seq (.seq (.seq (.seq (parse k w) (pass (render m true)))
    (fixed k w m true (extra m s₀))) (rounds k w m m)) (fixed k w m false (tailCount m s₀))

def steps : ℕ := 1+4*(L₀-1)+(4*L₀+2)+extra m s₀+m*(4*L₀+2)+tailCount m s₀

theorem align_runs (ω : Cost.Stream) :
    ∃ u, MultiTape.Runs (align A w) (initial b) ω u 0 (rate (bank k) w * steps A b) ∧
      output u = encode ⟨rest (rhsLayout w (inputLen v₀) v₀) [], [], false⟩ := by
  obtain ⟨r,h⟩ := EffectiveInput.Bank.pass_exec' (w := w) (render m true) (sign ∘ b) true
    (inputEnd b) (fun i => ⟨[],digits (b i)⟩) L₀ (one_le_inputLen b) []
  let ys := frontCells m w b ++ List.replicate (extra m s₀) (fill m true (sign ∘ b))
  have h₁ := fixed_exec b m true (extra m s₀) r (frontCells m w b)
  obtain ⟨r',h₂⟩ := rounds_exec b m m r ys
  have h₃ := fixed_exec b m false (tailCount m s₀) r'
    (ys ++ List.replicate (m*L₀) (fill m false (sign ∘ b)))
  have hr := Pure.seq (Pure.seq (Pure.seq (Pure.seq (parse_exec b) h) h₁) h₂) h₃
  rw [layout, List.replicate_add, ← List.append_assoc]
  exact ⟨_, ⟨_, hr ω, rfl⟩, rfl⟩

local notation "G₀" => Main.auxMat A

/-- The input bank still has only k row heads. -/
noncomputable def prep : P k (tapeWidth G₀) :=
  .seq (align A (tapeWidth G₀)) (lift (MultiTape.compile (EffectiveInput.Assembly.suffix G₀).prog))

theorem prep_runs : ∃ K, ∀ (b : Fin k → ℤ) (ω : Cost.Stream), ∃ u t,
    t ≤ K * inputLen b ∧
    output u = encode (Execution.initial G₀ (auxInput A b)) ∧
    MultiTape.Runs (prep A) (initial b) ω u 0 t := by
  obtain ⟨C,hC⟩ := EffectiveInput.Assembly.suffix_time G₀
  let R := rate (bank k) (tapeWidth G₀)
  let D := 1 + m * (2 + s₀)
  refine ⟨R * (8 + 6*m + D + C*D), ?_⟩
  intro x ω
  let v := auxInput A x
  obtain ⟨u,hu,ho⟩ := align_runs (w := tapeWidth G₀) A x ω
  have hm : Marked (rhsLayout (tapeWidth G₀) (inputLen v) v) :=
    marked_rhsLayout (one_le_inputLen v) v
  have hs := (EffectiveInput.Assembly.suffix G₀).runs hm [] false ω
  rw [EffectiveInput.Assembly.suffix_out, EffectiveInput.Assembly.suffix_bit] at hs
  refine ⟨_, _, ?_, AlignmentBounds.output_embed _ _, runs_seq_lift hu ho hs⟩
  have hn : inputLen v ≤ D * inputLen x := inputLen_auxInput_le A x
  have ht : steps A x ≤ (8 + 6*m + D) * inputLen x := by
    have hl := one_le_inputLen x
    have hml := Nat.mul_le_mul_left m hl
    unfold v at hn
    rw [length_eq] at hn
    unfold steps
    nlinarith [Nat.sub_add_cancel hl]
  have hc := (hC v).trans (Nat.mul_le_mul_left C hn)
  rw [← Nat.mul_add, Nat.mul_assoc R, Nat.add_mul, Nat.mul_assoc C]
  exact Nat.mul_le_mul_left R (Nat.add_le_add ht hc)

theorem hcone : ∃ K, Cone.fiberTrivial A = false →
    ∀ (b : Fin k → ℤ) (ω : Cost.Stream), ∃ u t,
    t ≤ K * inputLen b ∧
    output u = encode (Execution.initial G₀ (auxInput A b)) ∧
    MultiTape.Runs (prep A) (initial b) ω u 0 t := by
  obtain ⟨K,h⟩ := prep_runs A
  exact ⟨K, fun _ => h⟩

end LinearFiber.EffectiveAuxInput
