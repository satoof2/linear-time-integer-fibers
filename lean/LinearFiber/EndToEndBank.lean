module
public import LinearFiber.OrdinaryFairOutput
public import LinearFiber.BaselineBound
import Mathlib.Tactic

@[expose] public section
namespace LinearFiber.EndToEndBank
open Cost UnaryModel DecodedRestart EarlyControl FairReset FairIntegration
open Arithmetic Bounded Main Fair Fair.Tape LeftDecode EarlyRestart
open MultiTape BinaryOutput InputEncoding Many
open scoped ENNReal
noncomputable section
variable {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (b : Fin k → ℤ)

def tracks : List (Spec (WW A)) :=
  List.ofFn fun i => ⟨outW A i, outW A i, false⟩

theorem shape {v : Cost.Stream} {t : Tape}
    (h : EndState (initial A b).left (branches A b) [] v t) (ht : t.bit = true) :
    ∃ cs : List (Cell (WW A)), Marked cs ∧ t = ⟨Arithmetic.rest cs [], [], true⟩ := by
  unfold EndState at h
  cases he : (resetT (branches A b)).result v with
  | none =>
    rw [he] at h
    change t = _ at h
    subst t
    contradiction
  | some x =>
    rw [he] at h
    obtain ⟨p, hp, _, rfl, _⟩ := h
    have hx := mem_pairsOf (Xs := stdFairBoxes A b) (p := p) (List.mem_of_getElem? hp)
    have hm := FairBox.marked_prog_out p.1 p.2 (bstream (branches A b) p v)
    generalize (p.1.prog p.2).out p.1.cs (bstream (branches A b) p v) = cs at hm ⊢
    suffices ∀ X : FairBox m, X ∈ stdFairBoxes A b → ∀ l : List (Cell X.w), Marked l →
        ∃ r : List (Cell (WW A)), Marked r ∧ Arithmetic.rest l [] = Arithmetic.rest r [] by
      obtain ⟨r, hr, e⟩ := this _ hx cs hm
      exact ⟨r, hr, by rw [e]⟩
    intro X hX l hl
    obtain ⟨_, _, _, _, _, rfl⟩ := mem_stdFairBoxes A hX
    exact ⟨l, hl, rfl⟩

def state (q : Ctl) (l o : List Bool) : St :=
  mk q ⟨l, []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩ ⟨o, []⟩

def sample (P : Prog) : Prg :=
  .seq (liftC (compile (restartProg P))) (emitAll (tracks A))

theorem sample_exec {P : Prog} {d : ℕ} (h : Implements A b P d)
    (ω : Cost.Stream) (hex : ∃ j, ¬ (refTrial A b).Fails ω j) (q : Ctl) (o : List Bool) :
    ∃ (cs : List (Cell (WW A))) (r : Ctl) (x : Fin m → ℕ) (n c : ℕ),
      Marked cs ∧ (Arithmetic.rest cs []).length ≤ (initial A b).left.length + c ∧ r.bit = true ∧ (refTrial A b).output ω = some x ∧
      (n : ℝ≥0∞) = (refTrial A b).totalUsed ω ∧ restartTime h.attempt ω = c ∧
      Exec (sample A P) (state {q with bit := false} (initial A b).left o) ω
        (state r (Arithmetic.rest cs []) ((ordTuple fun i => (x i : ℤ)).reverse ++ o))
        n (c + allTicks (tracks A) cs) := by
  classical
  let j := Nat.find hex
  have hf : ∀ i < j, (refTrial A b).Fails ω i :=
    fun i hi => not_not.mp (Nat.find_min hex hi)
  have hs : ¬ (refTrial A b).Fails ω j := Nat.find_spec hex
  have hb := h.decodes.bit_succ hs
  have run := restartProg_runs_of_attempt h.attempt rfl h.right j ω (h.decodes.bit_fail hf) hb
  obtain ⟨t,n,c,hr,ho,hn,hc⟩ := h.decodes.runs_of_success rfl h.right ω hex
  obtain ⟨e,_,_⟩ := run.unique hr
  have hend : EndState (initial A b).left (branches A b) [] (h.attempt.trial.attempt ω j) t :=
    e.symm ▸ (show EndState _ _ _ _ (h.attempt.final (h.attempt.trial.attempt ω j)) from
      (h _).choose_spec.choose_spec.1)
  obtain ⟨cs,hm,rfl⟩ := shape A b hend (e.symm ▸ hb)
  obtain ⟨r,br,er⟩ := emitAll_exec hm [] ⟨[],[]⟩ (tracks A) {q with bit := true} o
  refine ⟨cs,r,_,n,c,hm,by simpa [Tape.space, initial] using hr.space_le,br,ho,hn,hc,?_⟩
  have eq : outBits (tracks A) cs =
      ordTuple fun i => (decode A ⟨Arithmetic.rest cs [], [], true⟩ i : ℤ) := by
    rw [tracks, outBits_ofFn]
    simp [val, decode, outDecode, leftCells_rest (Nat.pos_of_neZero (WW A))]
  rw [eq] at er
  exact Exec.seq (liftC_exec (simulate hr) q ⟨[],[]⟩ ⟨[],[]⟩ ⟨o,[]⟩) (er _)

abbrev B := Bank.pair .one Bk
abbrev C := Code B 1 Ctl
def frameSt (a : Head) (s : St) : State B Ctl := (s.1,a,s.2)

def embed : Prg → C
  | .skip => .skip
  | .step δ => .step fun q v => ((δ q v.2).1,.stay,(δ q v.2).2)
  | .draw δ => .draw δ
  | .seq p r => .seq (embed p) (embed r)
  | .branch f p r => .branch (fun q v => f q v.2) (embed p) (embed r)
  | .loop f p => .loop (fun q v => f q v.2) (embed p)

theorem embed_exec {p : Prg} {s t : St} {ω : Cost.Stream} {n c : ℕ}
    (h : Exec p s ω t n c) (a : Head) :
    Exec (embed p) (frameSt a s) ω (frameSt a t) n c := by
  induction h with
  | skip => exact .skip
  | step => exact .step
  | draw => exact .draw
  | seq _ _ i j => exact .seq i j
  | @branch s ω t n c p r f _ ih =>
    apply Exec.branch
    change Exec (if f s.1 (view Bk s.2) then embed p else embed r) _ _ _ _ _
    split <;> rename_i e <;> simpa [e] using ih
  | done e => exact .done e
  | more e _ _ i j => exact .more e i j

def home (q : Ctl) (l r w o : List Bool) := frameSt ⟨l,r⟩ (state q w o)
def back : C := .loop (fun _ v => v.1.1.isSome)
  (.step fun q _ => (q,.back,acts .stay .stay .stay .stay))
def copy : C := .loop (fun _ v => v.1.2.1.isSome)
  (.step fun q v => (q,.next,acts (.put (v.1.2.1.getD false)) .stay .stay .stay))
def wipe : C := .loop (fun _ v => v.2.1.1.1.isSome)
  (.step fun q _ => (q,.stay,acts .erase .stay .stay .stay))

theorem back_exec (q : Ctl) (l r o : List Bool) :
    Pure back (home q l r [] o) (home q [] (l.reverse ++ r) [] o) (2*l.length+1) := by
  induction l generalizing r with
  | nil => exact fun _ => .done rfl
  | cons x l ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 2*(l.length+1)+1 = 1+(2*l.length+1)+1 by omega]
    exact Pure.more rfl (fun _ => .step) (ih (x::r))

theorem copy_exec (q : Ctl) (l r o : List Bool) :
    Pure copy (home q l r l o) (home q (r.reverse ++ l) [] (r.reverse ++ l) o)
      (2*r.length+1) := by
  induction r generalizing l with
  | nil => exact fun _ => .done rfl
  | cons x r ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 2*(r.length+1)+1 = 1+(2*r.length+1)+1 by omega]
    exact Pure.more rfl (fun _ => .step) (ih (x::l))

theorem wipe_exec (q : Ctl) (l w o : List Bool) :
    Pure wipe (home q l [] w o) (home q l [] [] o) (2*w.length+1) := by
  induction w with
  | nil => exact fun _ => .done rfl
  | cons x w ih =>
    rw [List.length_cons, show 2*(w.length+1)+1 = 1+(2*w.length+1)+1 by omega]
    exact Pure.more rfl (fun _ => .step) ih

abbrev cfg : Directory.Headroom A := ⟨BaselineBound.padBound A⟩
def trialCode : Prog := letI := cfg A; Directory.fixed A
def cycleCode : C := .seq (.seq back copy) (.seq (embed (sample A (trialCode A)))
  (.seq wipe (.step fun q _ => ({q with bit := false},.stay,acts .stay .stay .stay .stay))))

def S := Restarted.toStopSampler (refTrial A b)

def ready (q : Ctl) (o : List Bool) := home {q with bit := false} (initial A b).left [] [] o
def word (x : Fin m → ℕ) := ordTuple fun i => (x i : ℤ)

open MeasureTheory

def overheadBound : ℕ :=
  let _localCfg := cfg A
  Directory.fixedBudget A b + 4 * len (rowsOf (branches A b)) + 7

def retryBound (ω : Cost.Stream) : ℝ≥0∞ :=
  (refTrial A b).totalCost ω +
    ((overheadBound A b : ℝ≥0∞) + 4) * ((refTrial A b).trials ω : ℝ≥0∞) + 1

def factor := (tracks A).length * (4 * WW A + 35) + 7

def charge (ω : Cost.Stream) : ℝ≥0∞ :=
  factor A * (((initial A b).left.length : ℝ≥0∞) + retryBound A b ω + 1)

theorem charge_le {cs : List (Cell (WW A))} {c : ℕ} {ω : Cost.Stream}
    (hm : Marked cs) (hs : (Arithmetic.rest cs []).length ≤ (initial A b).left.length + c)
    (hc : (c : ℝ≥0∞) ≤ retryBound A b ω) :
    let l := (initial A b).left
    ((2*l.length+1 + (2*l.reverse.length+1) +
      (c + allTicks (tracks A) cs + (2*(Arithmetic.rest cs []).length+1+1)) : ℕ) : ℝ≥0∞)
      ≤ charge A b ω := by
  have hlen : cs.length ≤ (initial A b).left.length + c := by
    rw [length_rest, List.length_nil, Nat.add_zero] at hs
    exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_neZero _)).trans hs
  have ht := allTicks_le (tracks A) (Prepare.ne_nil_of_marked hm)
  rw [← Nat.mul_assoc] at ht
  have hh := ht.trans (Nat.mul_le_mul_left _ hlen)
  unfold charge
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl hc) le_rfl) bot_le)
  norm_cast
  simp only [factor, List.length_reverse, Nat.add_mul, Nat.mul_add] at hh ⊢
  omega

theorem cycle_exec (hf : (fiber A b).Finite) (he : (fiber A b).Nonempty)
    (ω : Cost.Stream) (x : Fin m → ℕ) (hx : (S A b).out ω = some x)
    (q : Ctl) (o : List Bool) :
    ∃ (n t : ℕ) (r : Ctl), (S A b).stop ω = n ∧ (t : ℝ≥0∞) ≤ charge A b ω ∧
      Exec (cycleCode A) (ready A b q o) ω (ready A b r ((word x).reverse ++ o)) n t := by
  classical
  let _localCfg := cfg A
  have h := fixed_implements_spread A b (Directory.spread_of_fits A b
    (BaselineBound.fits_of_fiber A b hf he))
  change (refTrial A b).output ω = some x at hx
  have hex : ∃ j, ¬ (refTrial A b).Fails ω j := by
    by_contra! hall
    rw [(Trial.output_eq_none_iff _ _).mpr hall] at hx
    contradiction
  obtain ⟨cs,r,y,n,c,hm,hs,_,hy,hn,hc,hr⟩ := sample_exec A b h ω hex q o
  rw [hx] at hy
  cases hy
  obtain ⟨u,hu⟩ := ((S A b).exists_stop_iff ω).mpr (by rw [show (S A b).out ω = _ from hx]; simp)
  have en : n = u := by
    have eq : (n : ℝ≥0∞) = u := hn.trans ((S A b).bits_eq ω u hu)
    exact_mod_cast eq
  subst u
  let l := (initial A b).left
  let z := {q with bit := false}
  have ha := back_exec z l [] o
  have hb := copy_exec z [] l.reverse o
  simp only [List.append_nil, List.reverse_reverse] at ha hb
  have hd := wipe_exec r l (Arithmetic.rest cs []) ((word x).reverse ++ o)

  have run :=
    (Exec.seq (embed_exec hr ⟨l,[]⟩) (Exec.seq (hd _) (Exec.step (δ :=
      fun (q : Ctl) (_ : B.data Window) => ({q with bit := false},Act.stay,acts .stay .stay .stay .stay)))))
  have pre := (ha.seq hb) ω
  have join : ∀ {p : C} {s t : State B Ctl} {i j : ℕ}, Exec p s ω t i j →
      Exec p s (shiftBits 0 ω) t i j := by
        rw [TrialCost.shiftBits_zero_eq]
        exact fun h => h
  have full := Exec.seq pre (join run)
  rw [Nat.zero_add] at full
  have bound : (c : ℝ≥0∞) ≤ retryBound A b ω := by
    rw [← hc]
    simpa only [retryBound, overheadBound, Nat.cast_one, one_mul] using
      h.decodes.restartTime_le h.time_bound ω
  exact ⟨n,_,r,hu,charge_le A b hm hs bound,full⟩

def repeatCode : ℕ → C
  | 0 => .skip
  | n+1 => .seq (cycleCode A) (repeatCode n)

def words {n : ℕ} (xs : Fin n → Fin m → ℕ) := (List.ofFn xs).flatMap word

theorem repeat_exec (hf : (fiber A b).Finite) (he : (fiber A b).Nonempty)
    (n : ℕ) (ω : Cost.Stream) (xs : Fin n → Fin m → ℕ)
    (hx : (S A b).many n ω = some xs) (q : Ctl) (o : List Bool) :
    ∃ (u t : ℕ) (r : Ctl), (S A b).manyBits n ω = (u : ℝ≥0∞) ∧
      (t : ℝ≥0∞) ≤ (S A b).manySum (charge A b) n ω ∧
      Exec (repeatCode A n) (ready A b q o) ω
        (ready A b r ((words xs).reverse ++ o)) u t := by
  induction n generalizing ω q o with
  | zero =>
    refine ⟨0,0,q,by simp [StopSampler.manyBits, StopSampler.manySum],by simp [StopSampler.manySum],?_⟩
    simp [words, repeatCode]
    exact .skip
  | succ n ih =>
    rw [StopSampler.many] at hx
    cases h : (S A b).out ω with
    | none => simp [h] at hx
    | some x =>
      cases g : (S A b).many n ((S A b).rest ω) with
      | none => simp [h,g] at hx
      | some ys =>
        simp [h,g] at hx
        subst xs
        obtain ⟨u,t,r,hu,ht,hr⟩ := cycle_exec A b hf he ω x h q o
        obtain ⟨v,d,s,hv,hd,hs⟩ := ih _ ys g r ((word x).reverse ++ o)
        refine ⟨u+v,t+d,s,?_,?_,?_⟩
        · unfold StopSampler.manyBits at hv ⊢
          rw [StopSampler.manySum, Set.indicator_of_mem
            (show ω ∈ {w | (S A b).out w ≠ none} by simp [h]), hv,
            (S A b).bits_eq ω u hu, Nat.cast_add]
        · rw [StopSampler.manySum, Set.indicator_of_mem
            (show ω ∈ {w | (S A b).out w ≠ none} by simp [h]), Nat.cast_add]
          exact add_le_add ht hd
        · rw [(S A b).rest_of_stop hu] at hs
          simpa [words, List.ofFn_succ, repeatCode] using Exec.seq hr hs

open MeasureTheory

theorem repeat_spec :
    ∃ D : ℝ, ∀ b, (fiber A b).Finite → (fiber A b).Nonempty → ∀ n : ℕ,
      UniformOutput fairBits ((S A b).many n) (Set.univ.pi fun _ => fiber A b) ∧
      (∫⁻ ω, (S A b).manyBits n ω ∂fairBits ≤
        n * ENNReal.ofReal (Real.logb 2 (fiber A b).ncard + D)) ∧
      ∀ᵐ ω ∂fairBits, ∀ q o, ∃ (xs : Fin n → Fin m → ℕ) (u t : ℕ) (r : Ctl),
        (S A b).many n ω = some xs ∧ (S A b).manyBits n ω = u ∧
        MultiTape.Runs (repeatCode A n) (ready A b q o) ω
          (ready A b r ((words xs).reverse ++ o)) u (MultiTape.rate B 1 * t) := by
  obtain ⟨D,hD⟩ := (resetMain_spec (A := A)).2
  refine ⟨D, fun b hf he n => ?_⟩
  have hu := (resetMain_spec (A := A)).1.uniform b hf he
  have hh := (resetMain_spec (A := A)).1.halts b hf he
  have hb := hD b hf he
  rw [(reference A b hf he).1] at hu hh
  rw [(reference A b hf he).2.1] at hb
  refine ⟨(S A b).uniformOutput_many hf hu n,
    ((S A b).lintegral_manyBits_le n).trans (mul_le_mul_of_nonneg_left hb bot_le), ?_⟩
  have ha : ∀ᵐ ω ∂fairBits, (S A b).many n ω ≠ none :=
    ae_iff.mpr (by simpa using (S A b).fairBits_many_none hh n)
  filter_upwards [ha] with ω hw
  intro q o
  obtain ⟨xs,hx⟩ := Option.ne_none_iff_exists'.mp hw
  obtain ⟨u,t,r,hu',_,hr⟩ := repeat_exec A b hf he n ω xs hx q o
  exact ⟨xs,u,t,r,hx,hu',t,hr,rfl⟩

open OrdinaryFairOutput

/-- Interface between the two banks. The left stack becomes the saved head.
This states two runs and does not charge or implement a change of bank. -/
theorem staged (hf : (fiber A b).Finite) (he : (fiber A b).Nonempty)
    (n : ℕ) (ω : Cost.Stream) (xs : Fin n → Fin m → ℕ)
    (hx : (S A b).many n ω = some xs) (q : Ctl) (o : List Bool) :
    ∃ (s : SerialTracks.S k) (u t : ℕ) (r : Ctl),
      MultiTape.Runs (ordStdProg A) (SerialTracks.initial b) ω s 0
        (ordFairOutExec A b).decideCost ∧
      (S A b).manyBits n ω = u ∧
      Exec (repeatCode A n)
        (frameSt (SerialTracks.output s).2.1 (state {q with bit := false} [] o)) ω
        (ready A b r ((words xs).reverse ++ o)) u t := by
  obtain ⟨s,hs,es⟩ := (ordFairOutExec_runs A b ω).1 (finite_trivial A b hf he)
  obtain ⟨u,t,r,hu,_,hr⟩ := repeat_exec A b hf he n ω xs hx q o
  refine ⟨s,u,t,r,hs,hu,?_⟩
  rw [es]
  exact hr


/-! The decision bank lends its left stack to the sampler as the saved head. -/
abbrev fullBank (k : ℕ) := Bank.pair (SerialTracks.bank k) Bk
abbrev controlPair (k : ℕ) := SerialTracks.Ctrl k × Ctl
abbrev Full (k w : ℕ) := Code (fullBank k) w (controlPair k)
abbrev Machine (k : ℕ) := State (fullBank k) (controlPair k)
variable {w : ℕ}

def combine (s : SerialTracks.S k) (r : St) : Machine k := ((s.1,r.1),s.2,r.2)

def decisionLift : SerialTracks.P k w → Full k w
  | .skip => .skip
  | .step δ => .step fun q v =>
    let d := δ q.1 v.1
    ((d.1,q.2),d.2,(.stay,.stay),.stay,.stay,.stay)
  | .draw δ => .draw fun q x => (δ q.1 x,q.2)
  | .seq p r => .seq (decisionLift p) (decisionLift r)
  | .branch f p r => .branch (fun q v => f q.1 v.1) (decisionLift p) (decisionLift r)
  | .loop f p => .loop (fun q v => f q.1 v.1) (decisionLift p)

theorem decisionLift_exec {p : SerialTracks.P k w} {s t : SerialTracks.S k}
    {ω : Cost.Stream} {n c : ℕ} (h : Exec p s ω t n c) (a : St) :
    Exec (decisionLift p) (combine s a) ω (combine t a) n c := by
  induction h with
  | skip => exact .skip
  | step => exact .step
  | draw => exact .draw
  | seq _ _ i j => exact .seq i j
  | @branch s ω t n c p r f _ ih =>
    apply Exec.branch
    change Exec (if f s.1 (view _ s.2) then decisionLift p else decisionLift r) _ _ _ _ _
    split <;> rename_i e <;> simpa [e] using ih
  | done e => exact .done e
  | more e _ _ i j => exact .more e i j

/-- A one-bit word is a single put even when the target width is larger. -/
def widen (w : ℕ) : Act 1 → Act w
  | .stay => .stay
  | .next => .next
  | .back => .back
  | .pair => .pair
  | .erase => .erase
  | .put x => .put x
  | .replace x => .replace x
  | .word x => .put (x 0)

theorem widen_act (h : Head) (a : Act 1) : act h (widen w a) = act h a := by
  obtain ⟨l,_|⟨x,r⟩⟩ := h <;> cases a <;> rfl

def attach (s : SerialTracks.S k) (t : State B Ctl) : Machine k :=
  ((s.1,t.1),(s.2.1,s.2.2.1,s.2.2.2.1,t.2.1,s.2.2.2.2.2),t.2.2)

def windows (v : (fullBank k).data Window) : B.data Window :=
  (v.1.2.2.2.1,v.2)

def actions (k w : ℕ) (a : B.data (Act 1)) : (fullBank k).data (Act w) :=
  ((.stay,.stay,(fun _ => .stay),widen w a.1,.stay),
    (widen w a.2.1.1,widen w a.2.1.2),widen w a.2.2.1,widen w a.2.2.2.1,widen w a.2.2.2.2)

def samplerLift (k w : ℕ) : C → Full k w
  | .skip => .skip
  | .step δ => .step fun q v =>
    let d := δ q.2 (windows v)
    ((q.1,d.1),actions k w d.2)
  | .draw δ => .draw fun q x => (q.1,δ q.2 x)
  | .seq p r => .seq (samplerLift k w p) (samplerLift k w r)
  | .branch f p r => .branch (fun q v => f q.2 (windows v)) (samplerLift k w p) (samplerLift k w r)
  | .loop f p => .loop (fun q v => f q.2 (windows v)) (samplerLift k w p)

theorem samplerLift_exec {p : C} {s t : State B Ctl} {ω : Cost.Stream} {n c : ℕ}
    (h : Exec p s ω t n c) (a : SerialTracks.S k) :
    Exec (samplerLift k w p) (attach a s) ω (attach a t) n c := by
  induction h with
  | skip => exact .skip
  | @step s ω δ =>
    rw [samplerLift]
    convert Exec.step using 1
    let d := δ s.1 (view B s.2)
    suffices ∀ z : Ctl × B.data (Act 1),
        attach a (z.1,move B s.2 z.2) =
          ((a.1,z.1),move (fullBank k) (attach a s).2 (actions k w z.2)) from this d
    rintro ⟨q,x,⟨l,r⟩,u,v,o⟩
    refine Prod.ext rfl ?_
    apply Prod.ext
    · exact congrArg (fun h : Head =>
        (a.2.1,a.2.2.1,a.2.2.2.1,h,a.2.2.2.2.2)) (widen_act (w := w) s.2.1 x).symm
    · exact Prod.ext (Prod.ext (widen_act _ l).symm (widen_act _ r).symm)
        (Prod.ext (widen_act _ u).symm (Prod.ext (widen_act _ v).symm (widen_act _ o).symm))
  | draw => exact .draw
  | seq _ _ i j => exact .seq i j
  | @branch s ω t n c p r f _ ih =>
    apply Exec.branch
    change Exec (if f s.1 (view B s.2) then samplerLift k w p else samplerLift k w r) _ _ _ _ _
    split <;> rename_i e <;> simpa [e] using ih
  | done e => exact .done e
  | more e _ _ i j => exact .more e i j

def code (n : ℕ) : Σ w, Full k w :=
  if Cone.fiberTrivial A then
    ⟨_, .seq (decisionLift (ordStdProg A))
      (.branch (fun q _ => q.1.2) (samplerLift k _ (repeatCode A n)) .skip)⟩
  else ⟨_, decisionLift (AlignmentBounds.alignAuxProg A)⟩

def start (q : Ctl) (o : List Bool) : Machine k :=
  combine (SerialTracks.initial b) (state {q with bit := false} [] o)

theorem finite_exec (hf : (fiber A b).Finite) (he : (fiber A b).Nonempty)
    (n : ℕ) (ω : Cost.Stream) (q : Ctl) (o : List Bool)
    {u t : ℕ} {r : Ctl} {out : List Bool}
    (hr : Exec (repeatCode A n) (ready A b q o) ω (ready A b r out) u t) :
    ∃ (s : SerialTracks.S k) (d : ℕ), s.1.2 = true ∧
      (ordFairOutExec A b).decideCost = MultiTape.rate (SerialTracks.bank k) (Prepare.W A) * d ∧
      Exec (code A n).2 (start b q o) ω (combine s (state {r with bit := false} [] out))
        u (d + (t+1)) := by
  have hc := finite_trivial A b hf he
  obtain ⟨s,⟨d,hd,ed⟩,es⟩ := (ordFairOutExec_runs A b ω).1 hc
  have cl := (ordFairOutExec_classify A b).unique (c' := .finite) ⟨hf,he⟩
  rw [cl] at es
  have flag : s.1.2 = true := congrArg Prod.fst es
  have left : s.2.2.2.2.1 = ⟨(initial A b).left,[]⟩ :=
    congrArg (fun z => z.2.1) es
  refine ⟨s,d,flag,ed,?_⟩
  rw [code, ite_eq_left hc]
  have hr' := samplerLift_exec (w := Prepare.W A) hr s
  have e (z : Ctl) (l : List Bool) : attach s (ready A b z l) =
      combine s (state {z with bit := false} [] l) := by
    change ((s.1,_),(_,_,_,(⟨(initial A b).left,[]⟩ : Head),_),_) = _
    rw [← left]
    rfl
  rw [e,e] at hr'
  rw [← Nat.zero_add u]
  refine Exec.seq (m := u) (d := t+1) (decisionLift_exec hd (state {q with bit := false} [] o)) (Exec.branch (c := t) ?_)
  rw [TrialCost.shiftBits_zero_eq]
  change Exec (if s.1.2 then _ else Code.skip) _ _ _ _ _
  rw [flag]
  exact hr'

theorem no_sample_exec (h : (ordFairOutExec A b).decision ≠ .finite)
    (n : ℕ) (ω : Cost.Stream) (q : Ctl) (o : List Bool) :
    ∃ (s : SerialTracks.S k) (d : ℕ),
      s.1.2 = decide ((ordFairOutExec A b).decision = .infinite) ∧
      d ≤ (ordFairOutExec A b).decideCost + 1 ∧
      Exec (code A n).2 (start b q o) ω (combine s (state {q with bit := false} [] o)) 0 d := by
  cases hc : Cone.fiberTrivial A with
  | false =>
    obtain ⟨s,⟨d,hd,ed⟩,es⟩ := (ordFairOutExec_runs A b ω).2 hc
    refine ⟨s,d,congrArg Prod.fst es,?_,?_⟩
    · rw [ed]
      exact (Nat.le_mul_of_pos_left _ (by unfold MultiTape.rate; omega)).trans (Nat.le_succ _)
    · rw [code, hc, ite_eq_right (by decide : ¬ false = true)]
      exact decisionLift_exec hd _
  | true =>
    obtain ⟨s,⟨d,hd,ed⟩,es⟩ := (ordFairOutExec_runs A b ω).1 hc
    have cl := ordFairOutExec_classify A b
    have empty : (ordFairOutExec A b).decision = .empty := by
      cases e : (ordFairOutExec A b).decision with
      | empty => rfl
      | finite => exact absurd e h
      | infinite =>
        rw [e] at cl
        exact False.elim (cl (Cone.fiber_finite hc))
    rw [empty] at es ⊢
    have flag : s.1.2 = false := congrArg Prod.fst es
    refine ⟨s,d+1,flag,?_,?_⟩
    · rw [ed]
      exact Nat.succ_le_succ (Nat.le_mul_of_pos_left _ (by unfold MultiTape.rate; omega))
    · rw [code, ite_eq_left hc]
      refine Exec.seq (m := 0) (d := 1) (decisionLift_exec hd (state {q with bit := false} [] o)) (Exec.branch (c := 0) ?_)
      change Exec (if s.1.2 then _ else Code.skip) _ _ _ 0 0
      rw [flag]
      exact .skip

theorem measurable_trials :
    Measurable fun ω => ((refTrial A b).trials ω : ℝ≥0∞) := by
  simp_rw [Trial.trials_eq_restartSum]
  exact (refTrial A b).measurable_restartSum measurable_one

theorem measurable_retry : Measurable (retryBound A b) :=
  (((S A b).measurable_cost.add ((measurable_trials A b).const_mul _)).add measurable_const)

theorem measurable_charge : Measurable (charge A b) :=
  ((measurable_const.add (measurable_retry A b)).add measurable_const).const_mul _

theorem retry_linear :
    ∃ K : ℕ, ∀ b, (fiber A b).Finite → (fiber A b).Nonempty →
      ∫⁻ ω, retryBound A b ω ∂fairBits ≤ ((K * inputLen b : ℕ) : ℝ≥0∞) := by
  let _localCfg := cfg A
  obtain ⟨K,hK⟩ := Directory.fixed_linear A
  obtain ⟨c,hc⟩ := EarlyRestart.rate A
  obtain ⟨L,hl⟩ := EarlyRestart.length_bound A
  obtain ⟨M,hm⟩ := (resetMain_spec (A := A)).1.sample_linear
  refine ⟨M + (K + 4*L + 11)*2^c + 1, ?_⟩
  intro b hf hn
  have inv : (refTrial A b).succProb⁻¹ ≤ ((2^c : ℕ) : ℝ≥0∞) := by
    simpa [ENNReal.inv_pow] using (ENNReal.inv_le_inv.mpr (hc b hf hn))
  have cost := hm b hf hn
  rw [(reference A b hf hn).2.2] at cost
  have hC : Measurable (refTrial A b).totalCost := (S A b).measurable_cost
  unfold retryBound
  rw [lintegral_add_right _ measurable_const, lintegral_add_left hC,
    lintegral_const_mul _ (measurable_trials A b), Trial.lintegral_trials]
  simp only [lintegral_const, measure_univ, mul_one]
  refine (add_le_add (add_le_add cost (mul_le_mul_of_nonneg_left inv bot_le)) le_rfl).trans ?_
  have pos := one_le_inputLen b
  have bound : overheadBound A b + 4 ≤ (K + 4*L + 11) * inputLen b := by
    change Directory.fixedBudget A b + 4 * len (rowsOf (branches A b)) + 7 + 4 ≤ _
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 4]
    have := hl b
    have := hK b
    omega
  have g := Nat.mul_le_mul_right (2^c) bound
  norm_cast
  conv_rhs => rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm (K + 4*L + 11) (2^c)]
  omega

theorem charge_linear :
    ∃ K : ℕ, ∀ b, (fiber A b).Finite → (fiber A b).Nonempty →
      ∫⁻ ω, charge A b ω ∂fairBits ≤ ((K * inputLen b : ℕ) : ℝ≥0∞) := by
  obtain ⟨K,hK⟩ := retry_linear A
  refine ⟨factor A * (WW A * stdTapeConst A + K + 1), ?_⟩
  intro b hf he
  have pos := one_le_inputLen b
  have cells : (stdOut A b).length ≤ stdTapeConst A * inputLen b := by
    rw [length_stdOut]
    unfold stdTapeConst
    nlinarith
  have bits : (initial A b).left.length ≤ WW A * stdTapeConst A * inputLen b := by
    simp only [initial, length_rest, List.length_nil, Nat.add_zero, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ cells
  have hc : Measurable fun ω => ((initial A b).left.length : ℝ≥0∞) + retryBound A b ω + 1 :=
    (measurable_const.add (measurable_retry A b)).add measurable_const
  unfold charge
  rw [lintegral_const_mul _ hc,
    lintegral_add_right _ measurable_const, lintegral_add_left measurable_const]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [Nat.mul_assoc (factor A), Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine (add_le_add (add_le_add le_rfl (hK b hf he)) le_rfl).trans ?_
  norm_cast
  rw [Nat.add_mul, Nat.add_mul]
  omega

/-- Measurable upper bound for the bit cost of the same run. -/
def budget (n : ℕ) (ω : Cost.Stream) : ℝ≥0∞ :=
  MultiTape.rate (fullBank k) (Prepare.W A) *
    (((ordFairOutExec A b).decideCost : ℝ≥0∞) + ((S A b).manySum (charge A b) n ω + 1))

theorem budget_linear :
    ∃ K : ℕ, ∀ b, (fiber A b).Finite → (fiber A b).Nonempty → ∀ n : ℕ,
      ∫⁻ ω, budget A b n ω ∂fairBits ≤ ((K * ((n+1)*inputLen b) : ℕ) : ℝ≥0∞) := by
  obtain ⟨D,hD⟩ := ordFairOutExec_decideCost_linear A
  obtain ⟨M,hM⟩ := charge_linear A
  let R := MultiTape.rate (fullBank k) (Prepare.W A)
  refine ⟨R * (D + M + 1), ?_⟩
  intro b hf he n
  have hm := (S A b).measurable_manySum (measurable_charge A b) n
  have hc : Measurable fun ω => ((ordFairOutExec A b).decideCost : ℝ≥0∞) +
      ((S A b).manySum (charge A b) n ω + 1) :=
    measurable_const.add (hm.add measurable_const)
  unfold budget
  rw [lintegral_const_mul _ hc,
    lintegral_add_left measurable_const, lintegral_add_right _ measurable_const]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [Nat.mul_assoc R, Nat.cast_mul R]
  apply mul_le_mul_of_nonneg_left _ bot_le
  have h := ((S A b).lintegral_manySum_le (measurable_charge A b) n).trans
    (mul_le_mul_of_nonneg_left (hM b hf he) bot_le)
  refine (add_le_add le_rfl (add_le_add h le_rfl)).trans ?_
  norm_cast
  have pos := one_le_inputLen b
  have hd := hD b
  have h₁ := Nat.mul_le_mul_left D (Nat.le_mul_of_pos_left (inputLen b) (Nat.succ_pos n))
  have h₂ := Nat.mul_le_mul_left M (Nat.mul_le_mul_right (inputLen b) (Nat.le_succ n))
  have h₃ := Nat.le_mul_of_pos_left (inputLen b) (Nat.succ_pos n)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_left_comm n M]
  rw [← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add (hd.trans h₁) h₂) (pos.trans h₃)

theorem ordinary_exec (hf : (fiber A b).Finite) (he : (fiber A b).Nonempty)
    (n : ℕ) (ω : Cost.Stream) (xs : Fin n → Fin m → ℕ)
    (hx : (S A b).many n ω = some xs) (q : Ctl) (o : List Bool) :
    ∃ (s : SerialTracks.S k) (r : Ctl) (u time : ℕ),
      s.1.2 = true ∧ (S A b).manyBits n ω = u ∧ (time : ℝ≥0∞) ≤ budget A b n ω ∧
      MultiTape.Runs (code A n).2 (start b q o) ω
        (combine s (state {r with bit := false} [] ((words xs).reverse ++ o))) u time := by
  obtain ⟨u,t,r,hu,ht,hr⟩ := repeat_exec A b hf he n ω xs hx q o
  obtain ⟨s,d,hs,hd,h⟩ := finite_exec A b hf he n ω q o hr
  refine ⟨s,r,u,_,hs,hu,?_,_,h,rfl⟩
  have le : d ≤ (ordFairOutExec A b).decideCost := by
    rw [hd]
    exact Nat.le_mul_of_pos_left _ (by unfold MultiTape.rate; omega)
  have hw : (code A n).1 = Prepare.W A := by rw [code, ite_eq_left (finite_trivial A b hf he)]
  rw [hw, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr le) (add_le_add ht le_rfl)) bot_le


/-- Ordinary input, fixed number of samples and one stream. The time budget
bounds the charged run pointwise, so no independence of time and success is needed. -/
theorem ordinary_spec :
    ∃ (K : ℕ) (D : ℝ), ∀ b, (fiber A b).Finite → (fiber A b).Nonempty → ∀ n : ℕ,
      UniformOutput fairBits ((S A b).many n) (Set.univ.pi fun _ => fiber A b) ∧
      (∫⁻ ω, (S A b).manyBits n ω ∂fairBits ≤
        n * ENNReal.ofReal (Real.logb 2 (fiber A b).ncard + D)) ∧
      (∫⁻ ω, budget A b n ω ∂fairBits ≤ ((K * ((n+1)*inputLen b) : ℕ) : ℝ≥0∞)) ∧
      ∀ᵐ ω ∂fairBits, ∀ q o, ∃ (xs : Fin n → Fin m → ℕ) (s : SerialTracks.S k)
          (r : Ctl) (u time : ℕ),
        (S A b).many n ω = some xs ∧ s.1.2 = true ∧ (S A b).manyBits n ω = u ∧
        (time : ℝ≥0∞) ≤ budget A b n ω ∧
        MultiTape.Runs (code A n).2 (start b q o) ω
          (combine s (state {r with bit := false} [] ((words xs).reverse ++ o))) u time := by
  obtain ⟨K,hK⟩ := budget_linear A
  obtain ⟨D,hD⟩ := repeat_spec A
  refine ⟨K,D,?_⟩
  intro b hf he n
  obtain ⟨hu,hb,ha⟩ := hD b hf he n
  refine ⟨hu,hb,hK b hf he n,?_⟩
  filter_upwards [ha] with ω hw
  intro q o
  obtain ⟨xs,_,_,_,hx,_⟩ := hw q o
  obtain ⟨s,r,u,t,h⟩ := ordinary_exec A b hf he n ω xs hx q o
  exact ⟨xs,s,r,u,t,hx,h⟩

theorem no_sample_linear :
    ∃ K : ℕ, ∀ b, (ordFairOutExec A b).decision ≠ .finite →
      ∀ n ω q o, ∃ (s : SerialTracks.S k) (t : ℕ),
        s.1.2 = decide ((ordFairOutExec A b).decision = .infinite) ∧
        t ≤ K * inputLen b ∧
        MultiTape.Runs (code A n).2 (start b q o) ω
          (combine s (state {q with bit := false} [] o)) 0 t := by
  obtain ⟨D,hD⟩ := ordFairOutExec_decideCost_linear A
  refine ⟨MultiTape.rate (fullBank k) (code A 0).1 * (D+1),?_⟩
  intro b h n ω q o
  obtain ⟨s,d,hs,hd,hr⟩ := no_sample_exec A b h n ω q o
  refine ⟨s,_,hs,?_,d,hr,rfl⟩
  have hw : (code A n).1 = (code A 0).1 := by unfold code; split <;> rfl
  rw [hw, Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  exact Nat.mul_le_mul_left _ (hd.trans (Nat.add_le_add (hD b) (one_le_inputLen b)))

/-! Boundary cases at the interface to ordinary_exec. -/

theorem zero_samples (ω : Cost.Stream) :
    (S A b).many 0 ω = some Fin.elim0 ∧ (S A b).manyBits 0 ω = 0 ∧
      words (Fin.elim0 : Fin 0 → Fin m → ℕ) = [] := by
  exact ⟨rfl,rfl,by simp [words]⟩

theorem empty_words {n : ℕ} (xs : Fin n → Fin 0 → ℕ) : words xs = [] := by
  simp [words, word, ordTuple_zero]

theorem two_rejections (ω : Cost.Stream) (x : Fin m → ℕ)
    (h₀ : (refTrial A b).Fails ω 0) (h₁ : (refTrial A b).Fails ω 1)
    (h₂ : (refTrial A b).result ((refTrial A b).attempt ω 2) = some x) :
    (S A b).many 1 ω = some (fun _ => x) := by
  have hf : ∀ j < 2, (refTrial A b).Fails ω j := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact h₀
    · exact h₁
  have hs : ¬ (refTrial A b).Fails ω 2 := by
    unfold Trial.Fails
    rw [h₂]
    exact Option.some_ne_none _
  have hx : (S A b).out ω = some x :=
    (Restarted.output_of_first (refTrial A b) hf hs).trans h₂
  rw [StopSampler.many_one, hx]
  rfl

/-- No equality of branch indices or of the two accepted values is needed. -/
theorem consecutive (ω : Cost.Stream) (x y : Fin m → ℕ)
    (hx : (refTrial A b).result ω = some x)
    (hy : (refTrial A b).result ((S A b).rest ω) = some y) :
    (S A b).many 2 ω = some (Fin.cons x (fun _ : Fin 1 => y)) := by
  have first (v : Cost.Stream) (z : Fin m → ℕ) (h : (refTrial A b).result v = some z) :
      (S A b).out v = some z := by
    have hz : (refTrial A b).result ((refTrial A b).attempt v 0) = some z := by
      simpa [Trial.attempt, Trial.start, TrialCost.shiftBits_zero_eq] using h
    have hs : ¬ (refTrial A b).Fails v 0 := by
      unfold Trial.Fails
      rw [hz]
      exact Option.some_ne_none _
    exact (Restarted.output_of_first (refTrial A b) (by simp) hs).trans hz
  rw [StopSampler.many_succ, first _ _ hx, StopSampler.many_one, first _ _ hy]
  rfl

end
end LinearFiber.EndToEndBank
