module

public import LinearFiber.MultiTape
public import LinearFiber.InputConversion

/-!
# Serial binary input with independent heads

The bank has an input head, a length counter, one head per row and the
two output stack heads. The parser converts magnitudes to two's complement
as it reads them. Each row is rewound immediately. The counter is traversed
backwards and restored on every output pass, including the last pass.
The finite control holds the signs and a bit reused for carry and markers.
-/

@[expose] public section
namespace LinearFiber.SerialTracks

open MultiTape InputConversion InputEncoding
open Arithmetic (Cell rest physL tcBits)
open Cost (Stream)

abbrev bank (k : ℕ) := Bank.pair .one (.pair .one (.pair (.vec k) (.pair .one .one)))
abbrev Ctrl (k : ℕ) := (Fin k → Bool) × Bool
abbrev P (k w : ℕ) := Code (bank k) w (Ctrl k)
abbrev S (k : ℕ) := State (bank k) (Ctrl k)

variable {k w : ℕ}

def blank : Head := ⟨[],[]⟩

def cfg (sg : Fin k → Bool) (flag : Bool) (a z : Head) (rows : Fin k → Head)
    (out : List Bool) : S k :=
  ((sg,flag), a, z, rows, ⟨out,[]⟩, blank)

def marks (n : ℕ) := List.replicate n true

def startRow (w : ℕ) (i : Fin k) : P k w :=
  .step fun q v =>
    let x := v.1.2.2.getD false
    ((Function.update q.1 i x,x), .pair, .put true, fun _ => .stay, .stay, .stay)

def magnitude (w : ℕ) (i : Fin k) : P k w :=
  .loop (fun _ v => v.1.2.1.getD false) (.step fun q v =>
    let x := v.1.2.2.getD false
    let y := if q.1 i && !q.2 then !x else x
    ((q.1,q.2 && !x), .pair, .put true,
      (fun j => if j = i then .put y else .stay), .stay, .stay))

def resetRow (w : ℕ) (i : Fin k) : P k w :=
  .loop (fun _ v => (v.2.2.1 i).1.isSome) (.step fun q _ =>
    (q, .stay, .stay, (fun j => if j = i then .back else .stay), .stay, .stay))

def finishRow (w k : ℕ) : P k w :=
  .step fun q _ => ((q.1,true), .pair, .stay, (fun _ => .stay), .stay, .stay)

def readRow (w : ℕ) (i : Fin k) : P k w :=
  .seq (startRow w i) (.seq (magnitude w i) (.seq (resetRow w i) (finishRow w k)))

private theorem onRow (i : Fin k) (r : Fin k → Head) (h : Head) (a : Act w) :
    (fun j => act (Function.update r i h j) (if j = i then a else .stay)) =
      Function.update r i (act h a) := by
  funext j
  by_cases he : j = i
  · subst j; simp
  · simp [he, act]

private theorem reset_exec (i : Fin k) (sg : Fin k → Bool) (f : Bool)
    (a z : Head) (r : Fin k → Head) (l u : List Bool) :
    Pure (resetRow w i) (cfg sg f a z (Function.update r i ⟨l,u⟩) [])
      (cfg sg f a z (Function.update r i ⟨[],l.reverse ++ u⟩) []) (2*l.length+1) := by
  induction l generalizing u with
  | nil =>
    intro ω
    apply Exec.done
    simp [cfg, bank, view, see]
  | cons x l ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 2*(l.length+1)+1 = 1+(2*l.length+1)+1 by omega]
    unfold resetRow
    refine Pure.more ?_ ?_ (ih (x::u))
    · simp [cfg, bank, view, see]
    · intro ω
      convert Exec.step using 1
      simp only [update, cfg, bank, move, onRow]
      rfl

private theorem mag_exec (i : Fin k) (sg : Fin k → Bool) (f : Bool)
    (r : Fin k → Head) (xs l u past : List Bool) (n : ℕ) :
    ∃ g, Pure (magnitude w i)
      (cfg sg f ⟨past,frame xs ++ u⟩ ⟨marks n,[]⟩ (Function.update r i ⟨l,[]⟩) [])
      (cfg sg g ⟨(xs.flatMap (fun x => [true,x])).reverse ++ past,false::false::u⟩
        ⟨marks (n+xs.length),[]⟩
        (Function.update r i ⟨(tcStream (sg i) f xs).reverse ++ l,[]⟩) [])
      (2*xs.length+1) := by
  induction xs generalizing f l past n with
  | nil => exact ⟨f, fun _ => .done rfl⟩
  | cons x xs ih =>
    let y := if sg i && !f then !x else x
    obtain ⟨g,h⟩ := ih (f && !x) (y::l) (x::true::past) (n+1)
    refine ⟨g, ?_⟩
    simp only [frame_cons, List.cons_append, List.flatMap_cons,
      List.append_assoc, List.reverse_cons, List.nil_append, List.length_cons, tcStream]
    rw [show n+(xs.length+1)=n+1+xs.length by omega,
      show 2*(xs.length+1)+1 = 1+(2*xs.length+1)+1 by omega]
    unfold magnitude
    refine Pure.more rfl ?_ h
    intro ω
    convert Exec.step using 1
    simp only [update, cfg, bank, view, see, move, onRow, y, marks, List.replicate_succ]
    rfl

def sign (x : ℤ) := decide (x < 0)
def digits (x : ℤ) := tcStream (sign x) (sign x) (magBits x.natAbs)

private theorem row_exec (i : Fin k) (sg : Fin k → Bool)
    (r : Fin k → Head) (hr : r i = blank) (x : ℤ) (past u : List Bool) (n : ℕ) :
    Pure (readRow w i)
      (cfg sg true ⟨past,frame (ordBits x) ++ u⟩ ⟨marks n,[]⟩ r [])
      (cfg (Function.update sg i (sign x)) true
        ⟨(frame (ordBits x)).reverse ++ past,u⟩ ⟨marks (n+intLen x),[]⟩
        (Function.update r i ⟨[],digits x⟩) [])
      (1+(2*x.natAbs.size+1+(2*x.natAbs.size+1+1))) := by
  let s := Function.update sg i (sign x)
  let xs := magBits x.natAbs
  obtain ⟨g,h⟩ := mag_exec (w := w) i s (sign x) r xs [] u (sign x::true::past) (n+1)
  have hs : s i = sign x := by simp [s]
  have hx : xs.length = x.natAbs.size := length_magBits _
  rw [hs, hx, List.append_nil, show n+1+x.natAbs.size=n+intLen x by unfold intLen; omega] at h
  have hd : (digits x).length = x.natAbs.size := by simp [digits, length_tcStream, length_magBits]
  have hreset := reset_exec (w := w) i s g
    ⟨(xs.flatMap (fun b => [true,b])).reverse ++ sign x::true::past,false::false::u⟩
    ⟨marks (n+intLen x),[]⟩ r (digits x).reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, hd] at hreset
  unfold readRow
  refine Pure.seq ?_ (Pure.seq h (Pure.seq hreset ?_))
  · intro ω
    unfold startRow
    convert Exec.step using 1
    rw [show Function.update r i ⟨[],[]⟩ = r by rw [show (⟨[],[]⟩ : Head) = r i from hr.symm, Function.update_eq_self]]
    simp only [update, cfg, bank, view, see, move, ordBits, frame_cons, marks,
      List.replicate_succ]
    rfl
  · intro ω
    unfold finishRow
    convert Exec.step using 1
    simp [update, cfg, bank, move, ordBits, frame, act, advance, xs, sign,
      List.append_assoc, s]

def readRows (w : ℕ) : List (Fin k) → P k w
  | [] => .skip
  | i :: is => .seq (readRow w i) (readRows w is)

def frames (b : Fin k → ℤ) (is : List (Fin k)) :=
  is.flatMap fun i => frame (ordBits (b i))

def weight (b : Fin k → ℤ) (is : List (Fin k)) :=
  (is.map fun i => intLen (b i)).sum

private theorem read_exec (b : Fin k → ℤ) (is : List (Fin k)) (hn : is.Nodup)
    (sg : Fin k → Bool) (r : Fin k → Head) (past : List Bool) (n : ℕ)
    (h : ∀ i ∈ is, r i = blank)
    (hd : ∀ i ∉ is, sg i = sign (b i) ∧ r i = ⟨[], digits (b i)⟩) :
    Pure (readRows w is)
      (cfg sg true ⟨past,frames b is⟩ ⟨marks n,[]⟩ r [])
      (cfg (fun i => sign (b i)) true ⟨(frames b is).reverse ++ past,[]⟩
        ⟨marks (n+weight b is),[]⟩ (fun i => ⟨[],digits (b i)⟩) [])
      (4*weight b is) := by
  induction is generalizing sg r past n with
  | nil =>
    simp only [List.not_mem_nil, not_false_eq_true, forall_const] at hd
    have hs : sg = fun i => sign (b i) := funext fun i => (hd i).1
    have hr : r = fun i => (⟨[],digits (b i)⟩ : Head) := funext fun i => (hd i).2
    subst sg r
    simp [readRows, frames, weight]
    exact fun _ => .skip
  | cons i is ih =>
    obtain ⟨hi, hn'⟩ := List.nodup_cons.mp hn
    have hrow := row_exec (w := w) i sg r (h i (by simp)) (b i) past (frames b is) n
    have ht := ih hn' (Function.update sg i (sign (b i)))
      (Function.update r i ⟨[],digits (b i)⟩) ((frame (ordBits (b i))).reverse ++ past)
      (n+intLen (b i)) (by
        intro j hj
        have ne : j ≠ i := by rintro rfl; contradiction
        simp [ne, h j (by simp [hj])]) (by
        intro j hj
        by_cases he : j = i
        · subst j; simp
        · simpa [he] using hd j (by simp [he,hj]))
    have hall := Pure.seq hrow ht
    simp only [readRows, frames, weight, List.flatMap_cons, List.map_cons, List.sum_cons,
      List.reverse_append, List.append_assoc, Nat.add_assoc] at hall ⊢
    convert hall using 1
    unfold intLen
    omega

private theorem all_frames : ∀ {k : ℕ} (b : Fin k → ℤ),
    frames b (List.finRange k) = ordTuple b ∧ weight b (List.finRange k) + 1 = inputLen b
  | 0, b => by simp [frames, weight, ordTuple, inputLen]
  | k+1, b => by
    obtain ⟨hf,hw⟩ := all_frames (fun i : Fin k => b i.succ)
    simp only [frames, weight, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
      List.map_cons, List.map_map, Function.comp_def, List.sum_cons, ordTuple, inputLen,
      Fin.sum_univ_succ] at hf hw ⊢
    exact ⟨by rw [hf], by omega⟩

def initial (b : Fin k → ℤ) : S k :=
  cfg (fun _ => false) false ⟨[], ordTuple b⟩ blank (fun _ => blank) []

def inputEnd (b : Fin k → ℤ) : Head := ⟨(ordTuple b).reverse,[]⟩

def parse (k w : ℕ) : P k w :=
  .seq (.step fun q _ => ((q.1,true), .stay, .put true, (fun _ => .stay), .stay, .stay))
    (readRows w (List.finRange k))

theorem parse_exec (b : Fin k → ℤ) :
    Pure (parse k w) (initial b)
      (cfg (sign ∘ b) true (inputEnd b) ⟨marks (inputLen b),[]⟩
        (fun i => ⟨[],digits (b i)⟩) []) (1 + 4*(inputLen b-1)) := by
  have h := read_exec (w := w) b (List.finRange k) (List.nodup_finRange k)
    (fun _ => false) (fun _ => blank) [] 1 (by simp) (by simp)
  obtain ⟨hf,hw⟩ := all_frames b
  rw [hf, List.append_nil, Nat.add_comm 1, hw,
    show weight b (List.finRange k) = inputLen b - 1 by omega] at h
  unfold parse
  exact Pure.seq (fun _ => .step) h

abbrev Render (k w : ℕ) := Bool → (Fin k → Bool) → (Fin k → Bool) → Cell w

def emit (f : Render k w) : P k w :=
  .loop (fun _ v => v.2.1.1.isSome) (.step fun q v =>
    ((q.1,false), .stay, .back, (fun _ => .next),
      .word (f q.2 q.1 (fun i => (v.2.2.1 i).2.1.getD (q.1 i))), .stay))

def restore (k w : ℕ) : P k w :=
  .loop (fun _ v => v.2.1.2.1.isSome) (.step fun q _ =>
    (q, .stay, .next, (fun _ => .stay), .stay, .stay))

def pass (f : Render k w) : P k w := .seq (emit f) (restore k w)

def columns (f : Render k w) (sg : Fin k → Bool) (flag : Bool)
    (r : Fin k → Head) (n : ℕ) :=
  List.ofFn fun j : Fin n => f (flag && decide (j.val = 0)) sg
    (fun i => (r i).future.getD j.val (sg i))

private theorem column_cons (f : Render k w) (sg : Fin k → Bool) (flag : Bool)
    (r : Fin k → Head) (n : ℕ) :
    columns f sg flag r (n+1) =
      f flag sg (fun i => (r i).future.head?.getD (sg i)) ::
        columns f sg false (advance ∘ r) n := by
  have h (i : Fin k) (j : ℕ) :
      (advance (r i)).future.getD j (sg i) = (r i).future.getD (j+1) (sg i) := by
    obtain ⟨l, u, he⟩ : ∃ l u, r i = ⟨l,u⟩ := ⟨_,_,rfl⟩
    rw [he]
    cases u <;> simp [advance,List.getD_eq_getElem?_getD]
  have zero (l : List Bool) (x : Bool) : l.getD 0 x = l.head?.getD x := by cases l <;> rfl
  simp only [columns, List.ofFn_succ, Function.comp_apply, h, Fin.val_succ, Fin.val_zero, zero]
  simp

private theorem emit_exec (f : Render k w) (sg : Fin k → Bool) (flag : Bool)
    (a : Head) (r : Fin k → Head) (n m : ℕ) (out : List Bool) :
    ∃ r', Pure (emit f) (cfg sg flag a ⟨marks n,marks m⟩ r out)
      (cfg sg (flag && decide (n = 0)) a ⟨[],marks (n+m)⟩ r'
        (rest (columns f sg flag r n) out)) (2*n+1) := by
  induction n generalizing flag r m out with
  | zero =>
    refine ⟨r, ?_⟩
    simp [columns, rest, physL]
    exact fun _ => .done rfl
  | succ n ih =>
    let c := f flag sg (fun i => (r i).future.head?.getD (sg i))
    obtain ⟨r',hr⟩ := ih false (advance ∘ r) (m+1) (c.enc.reverse ++ out)
    refine ⟨r', ?_⟩
    have he : rest (columns f sg flag r (n+1)) out =
        rest (columns f sg false (advance ∘ r) n) (c.enc.reverse ++ out) := by
      rw [column_cons]
      simp [rest, physL, List.append_assoc, c]
    rw [he, show n+1+m = n+(m+1) by omega,
      show 2*(n+1)+1 = 1+(2*n+1)+1 by omega]
    simp only [Nat.succ_ne_zero, decide_false, Bool.and_false, Bool.false_and] at hr ⊢
    unfold emit
    refine Pure.more ?_ ?_ hr
    · simp [bank, cfg, view, see, marks, List.replicate_succ]
    · intro ω
      convert Exec.step using 1
      simp only [update, bank, cfg, move, view, see, marks, List.replicate_succ]
      rfl

private theorem restore_exec (sg : Fin k → Bool) (flag : Bool) (a : Head)
    (r : Fin k → Head) (n m : ℕ) (out : List Bool) :
    Pure (restore k w) (cfg sg flag a ⟨marks m,marks n⟩ r out)
      (cfg sg flag a ⟨marks (m+n),[]⟩ r out) (2*n+1) := by
  induction n generalizing m with
  | zero => exact fun _ => .done rfl
  | succ n ih =>
    rw [show m+(n+1)=m+1+n by omega, show 2*(n+1)+1 = 1+(2*n+1)+1 by omega]
    unfold restore
    refine Pure.more ?_ ?_ (ih (m+1))
    · simp [bank,cfg,view,see,marks,List.replicate_succ]
    · intro ω
      convert Exec.step using 1
      simp only [update,bank,cfg,move,marks,List.replicate_succ]
      rfl

private theorem pass_exec (f : Render k w) (sg : Fin k → Bool) (flag : Bool)
    (a : Head) (r : Fin k → Head) (n : ℕ) (hn : 0 < n) (out : List Bool) :
    ∃ r', Pure (pass f) (cfg sg flag a ⟨marks n,[]⟩ r out)
      (cfg sg false a ⟨marks n,[]⟩ r' (rest (columns f sg flag r n) out)) (4*n+2) := by
  obtain ⟨r',h⟩ := emit_exec f sg flag a r n 0 out
  have g := restore_exec (w := w) sg false a r' n 0 (rest (columns f sg flag r n) out)
  simp only [Nat.ne_of_gt hn, decide_false, Bool.and_false, Nat.add_zero, Nat.zero_add] at h g
  rw [show 4*n+2 = 2*n+1+(2*n+1) by omega]
  exact ⟨r', Pure.seq h g⟩

variable [NeZero w]

def base : Render k w := fun flag _ data j =>
  if j = 0 then flag else if h : j.val-1 < k then data ⟨j.val-1,h⟩ else false

private theorem extend_get (l : List Bool) (x : Bool) (n i : ℕ) (hi : i < n) :
    l.getD i x = (l ++ List.replicate (n-l.length) x).getD i false := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : i < l.length
  · rw [List.getElem?_append_left h, List.getElem?_eq_getElem h]
    rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_append_right (by omega),
      List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]
    rfl

theorem base_columns (b : Fin k → ℤ) :
    columns base (sign ∘ b) true (fun i => ⟨[],digits (b i)⟩) (inputLen b) =
      rhsLayout w (inputLen b) b := by
  unfold columns rhsLayout
  congr 1
  funext i j
  simp only [base, Bool.true_and, Function.comp_apply]
  split_ifs with hj h
  · rfl
  · let r : Fin k := ⟨j.val-1,h⟩
    rw [tcBits_eq_tcStream_append (intLen_le_inputLen b r)]
    simpa only [digits, sign, length_tcStream, length_magBits] using
      extend_get (digits (b r)) (sign (b r)) (inputLen b) i.val i.isLt
  · rfl

def padding (m : ℕ) : Render k w := fun flag sg _ =>
  auxCell k m flag (base false sg sg)

private theorem pad_value (b : Fin k → ℤ) (xs : List (Cell w)) (z : Cell w)
    (hz : rhsLayout w (inputLen b) b = xs ++ [z]) (m : ℕ) (flag : Bool) :
    auxCell k m flag (base false (sign ∘ b) (sign ∘ b)) = auxCell k m flag z := by
  funext j
  by_cases h : j = 0
  · simp [auxCell, h]
  by_cases a : j.val - 1 < k
  · let r : Fin k := ⟨j.val-1,a⟩
    have hs := congrArg (Arithmetic.track j) hz
    simp only [track_rhsLayout, h, ite_false, a, dite_true, Arithmetic.track_append,
      Arithmetic.track_cons, Arithmetic.track_nil] at hs
    have hv := Arithmetic.sval_tcBits (one_le_inputLen b) (inRange_inputLen b r)
    rw [hs] at hv
    simp only [auxCell, h, ite_false, a, ite_true, base, dite_true, Function.comp_apply, sign]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, ← hv, Arithmetic.sval_append_singleton_neg_iff]
  · simp [auxCell,h,a]

def build (k w : ℕ) [NeZero w] : P k w := .seq (parse k w) (pass base)

private theorem build_exec (b : Fin k → ℤ) :
    ∃ r, Pure (build k w) (initial b)
      (cfg (sign ∘ b) false (inputEnd b) ⟨marks (inputLen b),[]⟩ r
        (rest (rhsLayout w (inputLen b) b) []))
      (1+4*(inputLen b-1)+(4*inputLen b+2)) := by
  obtain ⟨r,h⟩ := pass_exec (w := w) base (sign ∘ b) true (inputEnd b)
    (fun i => ⟨[],digits (b i)⟩) (inputLen b) (one_le_inputLen b) []
  rw [base_columns] at h
  exact ⟨r, Pure.seq (parse_exec b) h⟩

omit [NeZero w] in
private theorem rest_join (l r : List (Cell w)) :
    rest r (rest l []) = rest (l ++ r) [] := by
  simp [rest, Arithmetic.physL_append]

def passes (k w m : ℕ) [NeZero w] : ℕ → P k w
  | 0 => .skip
  | p+1 => .seq (pass (padding m)) (passes k w m p)

variable {m : ℕ}

private theorem passes_exec (b : Fin k → ℤ) (m : ℕ) (xs : List (Cell w)) (z : Cell w)
    (hz : rhsLayout w (inputLen b) b = xs ++ [z]) (p : ℕ)
    (r : Fin k → Head) (ys : List (Cell w)) :
    ∃ r', Pure (passes k w m p)
      (cfg (sign ∘ b) false (inputEnd b) ⟨marks (inputLen b),[]⟩ r (rest ys []))
      (cfg (sign ∘ b) false (inputEnd b) ⟨marks (inputLen b),[]⟩ r'
        (rest (ys ++ List.replicate (p*inputLen b) (auxCell k m false z)) []))
      (p*(4*inputLen b+2)) := by
  induction p generalizing r ys with
  | zero =>
    simp [passes]
    exact ⟨r,fun _ => .skip⟩
  | succ p ih =>
    obtain ⟨r₁,h₁⟩ := pass_exec (padding (w := w) m) (sign ∘ b) false (inputEnd b) r
      (inputLen b) (one_le_inputLen b) (rest ys [])
    have he : columns (padding m) (sign ∘ b) false r (inputLen b) =
        List.replicate (inputLen b) (auxCell k m false z) := by
      simp [columns, padding, pad_value b xs z hz, List.ofFn_const]
    rw [he, rest_join] at h₁
    obtain ⟨r₂,h₂⟩ := ih r₁ (ys ++ List.replicate (inputLen b) (auxCell k m false z))
    rw [Nat.succ_mul, Nat.add_comm (p*inputLen b), List.replicate_add, ← List.append_assoc,
      Nat.succ_mul, Nat.add_comm (p*(4*inputLen b+2))]
    exact ⟨r₂, Pure.seq h₁ h₂⟩

def setFirst (k w : ℕ) : P k w :=
  .step fun q _ => ((q.1,true), .stay, .stay, (fun _ => .stay), .stay, .stay)

def padded (k w m p : ℕ) [NeZero w] : P k w :=
  .seq (build k w) (.seq (setFirst k w) (passes k w m (p+1)))

theorem padded_exec (b : Fin k → ℤ) (m p : ℕ) :
    ∃ r, Pure (padded k w m p) (initial b)
      (cfg (sign ∘ b) false (inputEnd b) ⟨marks (inputLen b),[]⟩ r
        (rest (rhsLayout w ((p+2)*inputLen b)
          (Main.auxRhs (m := m) b (2 ^ inputLen b))) []))
      (1+4*(inputLen b-1)+(4*inputLen b+2)+(1+(4*inputLen b+2+p*(4*inputLen b+2)))) := by
  have hL := one_le_inputLen b
  have hne : rhsLayout w (inputLen b) b ≠ [] := by
    intro he
    have h := congrArg List.length he
    simp [rhsLayout] at h
    omega
  obtain ⟨xs,z,hz⟩ := Arithmetic.exists_append_singleton hne
  obtain ⟨r,h⟩ := build_exec (w := w) b
  obtain ⟨r₁,h₁⟩ := pass_exec (padding (w := w) m) (sign ∘ b) true (inputEnd b) r
    (inputLen b) hL (rest (rhsLayout w (inputLen b) b) [])
  have he : columns (padding m) (sign ∘ b) true r (inputLen b) =
      [auxCell k m true z] ++ List.replicate (inputLen b-1) (auxCell k m false z) := by
    generalize inputLen b = n at hL ⊢
    cases n with
    | zero => omega
    | succ n =>
      rw [column_cons]
      simp [columns, padding, pad_value b xs z hz, List.ofFn_const]
  rw [he, rest_join] at h₁
  obtain ⟨r₂,h₂⟩ := passes_exec b m xs z hz p r₁
    (rhsLayout w (inputLen b) b ++ ([auxCell k m true z] ++
      List.replicate (inputLen b-1) (auxCell k m false z)))
  have ht : (p+2)*inputLen b = inputLen b + 1 + ((inputLen b-1)+p*inputLen b) := by
    rw [Nat.add_mul]; omega
  rw [ht, auxLayout_split b xs z hz, ← hz, List.replicate_add]
  simp only [List.append_assoc] at h₂ ⊢
  refine ⟨r₂, Pure.seq h (Pure.seq ?_ (Pure.seq h₁ h₂))⟩
  exact fun _ => .step

/-- The last pair of physical heads is handed off without inspecting the workspace. -/
def output (s : S k) : State stackBank Bool := (s.1.2, s.2.2.2.2)

def Converts (p : P k w) (b : Fin k → ℤ) (ω : Stream)
    (cs : List (Cell w)) (time : ℕ) :=
  ∃ t, Runs p (initial b) ω t 0 time ∧ output t = encode ⟨rest cs [],[],false⟩

open Prepare Main
variable (A : Matrix (Fin k) (Fin m) ℤ)

theorem independent_prepare (b : Fin k → ℤ) (ω : Stream) :
    ∃ time, Converts (build k (W A)) b ω (inputCells A b) time ∧
      time ≤ rate (bank k) (W A) * 11 * inputLen b := by
  obtain ⟨_,h⟩ := build_exec (w := W A) b
  refine ⟨_, ⟨_, ⟨_, h ω, rfl⟩, rfl⟩, ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by have := one_le_inputLen b; omega)

theorem independent_main (b : Fin k → ℤ) (ω : Stream) :
    ∃ time, Converts (padded k (W (auxMat A)) m (padConst A - 2)) b ω (inputTape A b) time ∧
      time ≤ rate (bank k) (W (auxMat A)) * (18 + 6 * (padConst A - 2)) * inputLen b := by
  obtain ⟨_,h⟩ := padded_exec (w := W (auxMat A)) b m (padConst A - 2)
  rw [Nat.sub_add_cancel (show 2 ≤ padConst A by unfold padConst; omega)] at h
  refine ⟨_, ⟨_, ⟨_, h ω, rfl⟩, rfl⟩, ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have hl := one_le_inputLen b
  have he : inputLen b - 1 ≤ inputLen b := Nat.sub_le _ _
  nlinarith [Nat.mul_le_mul_left (padConst A - 2) hl]

omit [NeZero w] in
/-- Replace the initial scan of a bit program. The two output heads become
the two stack heads of the compiled suffix, with unchanged stream. -/
theorem Converts.handoff {p : P k w} {b : Fin k → ℤ} {ω : Stream} {cs : List (Cell w)}
    {time a c n : ℕ} {scan suffix : Cost.Prog} {s t : Cost.Tape}
    (h : Converts p b ω cs time)
    (hs : Cost.Runs scan s ω ⟨rest cs [],[],false⟩ 0 a)
    (hr : Cost.Runs (.seq scan suffix) s ω t n c) :
    ∃ u d, Runs p (initial b) ω u 0 time ∧
      Runs (compile suffix) (output u) ω (encode t) n d ∧
      time + d = time + 41 * (c - a) := by
  obtain ⟨u,hu,he⟩ := h
  cases hr with
  | seq first last =>
    obtain ⟨rfl,rfl,rfl⟩ := hs.unique first
    rw [show shiftBits 0 ω = ω from funext fun i => by simp [shiftBits]] at last
    rename_i m₁ a₁ d₁
    refine ⟨u,41*d₁,hu,?_,?_⟩
    · rw [he]
      simpa using simulate_bits last
    · omega

-- Empty input, signed zero, negative carry propagation and unequal/equal lengths.
example : ordTuple (Fin.elim0 : Fin 0 → ℤ) = [] := rfl
example : digits 0 = [] := by decide
example : digits (-4) = [false,false,true] := by decide
example : inputLen ![(0 : ℤ), -1024] = 14 := by decide
example : inputLen ![(7 : ℤ), -5] = 9 := by decide

end LinearFiber.SerialTracks
