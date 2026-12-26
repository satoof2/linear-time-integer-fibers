module

public import LinearFiber.MergedBank

/-! # Repeated merged sampling with one deterministic preparation -/

@[expose] public section
namespace LinearFiber.MergedMany
open MergedBank MultiTape Cost Fair Fair.Tape FairReset BinaryOutput Padding Prefix
open EarlyControl.Directory SignedBank FairIntegration Signed Bounded Elimination Presburger
open Arithmetic TrialCost ResetMany InputEncoding Prepare Main MeasureTheory Many
open scoped Classical ENNReal

noncomputable section
variable {k m n N : ℕ}

theorem retryLocal {cs : List Prg} {ps : List (Pair m)} {sel : Selector m}
    {encode : (Fin m → ℕ) → List Bool} (h : Implements k cs ps sel encode) :
    ∃ (cap : ps.length ≤ k) (tag : TableKey k cs),
    tag = tableTag cs (ps.map (entry sel)) ∧
    ∀ q : Register k, q.1 = countOf ps cap → ∀ (a : Head) (o : List Bool) (r : Ctl), r.bit = false →
    ∀ (ω : Stream) (x : Fin m → ℕ), (outT ps sel).output ω = some x →
      ∃ (q' : Register k) (r' : Ctl) (u time : ℕ),
        q'.1 = countOf ps cap ∧ r'.bit = true ∧
        (u : ℝ≥0∞) = (outT ps sel).totalUsed ω ∧
        (time : ℝ≥0∞) ≤ (overhead k cs + 8 : ℕ) * (outT ps sel).totalCost ω ∧
        Exec (retry k cs) (stage tag ps q a o r) ω
          (stage tag ps q' a ((encode x).reverse ++ o) r') u time := by
  classical
  obtain ⟨cap,tag,htag,step⟩ := h
  refine ⟨cap,tag,htag,?_⟩
  intro q hcount a o r hr ω x hx
  let T := outT ps sel
  have ok : ∃ n, ¬ T.Fails ω n := by
    by_contra! hn
    have bad := ((T.output_eq_none_iff ω).mpr hn).symm.trans hx
    contradiction
  have hf : ∀ i < Nat.find ok, T.Fails ω i := fun i hi =>
    not_not.mp (Nat.find_min ok hi)
  have hs : T.result (T.attempt ω (Nat.find ok)) = some x := by
    change T.output ω = _ at hx
    rwa [Trial.output, dite_eq_left ok] at hx
  have pos (v : Stream) : 1 ≤ T.cost v := by
    unfold T
    rw [cost_split]
    omega
  obtain ⟨q',r',t,hq,hb,ht,g⟩ := retry_exec
    (show PerAttempt tag ps (countOf ps cap) T encode from step)
    pos a o x ω _ hf hs q hcount r hr
  refine ⟨q',r',_,t,hq,hb,through_cast T T.used ω _ hf (Nat.find_spec ok),?_,g⟩
  change (t : ℝ≥0∞) ≤ _ * T.totalCost ω
  rw [Trial.totalCost_eq, ← through_cast T T.cost ω _ hf (Nat.find_spec ok), ← Nat.cast_mul]
  exact Nat.cast_le.mpr ht

def Reusable {n : ℕ} (k : ℕ) (cs : List Prg) (ps : List (Pair m))
    (sel : Selector m) (run : Execution (Fin n → ℤ)) : Prop :=
  ∃ (cap : ps.length ≤ k) (tag : TableKey k cs),
    tag = tableTag cs (ps.map (entry sel)) ∧
    ∀ q : Register k, q.1 = countOf ps cap → ∀ (a : Head) (o : List Bool) (r : Ctl), r.bit = false →
    ∀ (ω : Stream) (y : Fin n → ℤ), run.sample ω = some y →
      ∃ (q' : Register k) (r' : Ctl) (u time : ℕ),
        q'.1 = countOf ps cap ∧ r'.bit = true ∧
        (u : ℝ≥0∞) = run.bitsRead ω ∧
        (time : ℝ≥0∞) ≤ (overhead k cs + 8 : ℕ) * run.sampleCost ω ∧
        Exec (retry k cs) (stage tag ps q a o r) ω
          (stage tag ps q' a ((ordTuple y).reverse ++ o) r') u time

theorem mergedLocal {n : ℕ} (f : (Fin m → ℕ) → Fin n → ℤ) (inf : Bool)
    (cost : ℕ) (xs : List (FairBox m)) (sel : Selector m) {cs : List Prg}
    (h : Implements k cs (pairsOf xs) sel (fun y => ordTuple (f y))) :
    Reusable k cs (pairsOf xs) sel (outMergedExec f inf cost xs sel) := by
  obtain ⟨cap,tag,htag,g⟩ := retryLocal h
  refine ⟨cap,tag,htag,?_⟩
  intro q hcount a o r hr ω y hy
  unfold outMergedExec at hy ⊢
  split_ifs at hy ⊢
  simp only [Execution.ofTrial,mapTrial_output] at hy
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hy
  simp only [Execution.ofTrial,mapTrial_totalCost,mapTrial_totalUsed]
  exact g q hcount a o r hr ω x hx


def clearBit (k : ℕ) (cs : List Prg) : Universal k cs :=
  .step fun q _ => ((q.1,q.2.1,{q.2.2 with bit := false}),bconst .stay _)

def loopCode (k : ℕ) (cs : List Prg) : ℕ → Universal k cs
  | 0 => .skip
  | j+1 => .seq (retry k cs) (.seq (clearBit k cs) (loopCode k cs j))

def words {j : ℕ} (xs : Fin j → Fin N → ℤ) := (List.ofFn (fun i => ordTuple (xs i))).flatten

theorem loop_exec {cs : List Prg} {ps : List (Pair m)} {sel : Selector m}
    {e : Execution (Fin N → ℤ)} (h : Reusable k cs ps sel e) (stop : HasStopSampler e) :
    ∃ (cap : ps.length ≤ k) (tag : TableKey k cs),
    tag = tableTag cs (ps.map (entry sel)) ∧
    ∀ (j : ℕ) (q : Register k), q.1 = countOf ps cap → ∀ (a : Head) (o : List Bool)
    (r : Ctl), r.bit = false → ∀ ω xs, (manyRun e j).sample ω = some xs →
      ∃ (q' : Register k) (r' : Ctl) (u t : ℕ), q'.1 = countOf ps cap ∧ r'.bit = false ∧
        (u : ℝ≥0∞) = (manyRun e j).bitsRead ω ∧
        (t : ℝ≥0∞) ≤ (overhead k cs + 8 : ℕ) * (manyRun e j).sampleCost ω + j ∧
        Exec (loopCode k cs j) (stage tag ps q a o r) ω
          (stage tag ps q' a ((words xs).reverse ++ o) r') u t := by
  obtain ⟨cap,tag,htag,g⟩ := h
  refine ⟨cap,tag,htag,?_⟩
  let S := samplerOf e
  have desc : Describes S e := describes_samplerOf stop
  intro j
  induction j with
  | zero =>
    intro q hq a o r hr ω xs _
    refine ⟨q,r,0,0,hq,hr,by simp [manyRun,manyExec,StopSampler.manyBits,StopSampler.manySum],
      by simp,?_⟩
    simp [words,loopCode]
    exact .skip
  | succ j ih =>
    intro q hq a o r hr ω xs hx
    change S.many (j+1) ω = some xs at hx
    rw [StopSampler.many] at hx
    cases h : S.out ω with
    | none => simp [h] at hx
    | some x =>
      cases f : S.many j (S.rest ω) with
      | none => simp [h,f] at hx
      | some ys =>
        simp [h,f] at hx
        subst xs
        obtain ⟨p,b,u,t,hp,_,hu,ht,run⟩ := g q hq a o r hr ω x (by rwa [desc.sample])
        rw [desc.bitsRead] at hu
        rw [desc.sampleCost] at ht
        obtain ⟨v,hv⟩ := (S.exists_stop_iff ω).2 (by simp [h])
        have eq : u = v := Nat.cast_injective (hu.trans (S.bits_eq ω v hv))
        subst v
        let out := (ordTuple x).reverse ++ o
        obtain ⟨p',b',w,d,hp',hb',hw,hd,tail⟩ :=
          ih p hp a out {b with bit := false} rfl (S.rest ω) ys f
        have reset : Exec (clearBit k cs) (stage tag ps p a out b) (shiftBits u ω)
            (stage tag ps p a out {b with bit := false}) 0 1 := by
          have z : Exec (clearBit k cs) (stage tag ps p a out b) (shiftBits u ω) _ 0 1 := Exec.step
          convert z using 1
          simp only [update,move_stay]
          rfl
        refine ⟨p',b',u+w,t+(1+d),hp',hb',?_,?_,?_⟩
        · change _ = S.manySum S.bits (j+1) ω
          rw [StopSampler.manySum,Set.indicator_of_mem
            (show ω ∈ {v | S.out v ≠ none} by simp [h]),Nat.cast_add,hu,hw]
          rfl
        · change _ ≤ _ * S.manySum S.cost (j+1) ω + _
          change _ ≤ _ * S.manySum S.cost j (S.rest ω) + _ at hd
          rw [StopSampler.manySum,Set.indicator_of_mem
            (show ω ∈ {v | S.out v ≠ none} by simp [h]),mul_add]
          push_cast at ht hd ⊢
          exact (add_le_add ht (add_le_add le_rfl hd)).trans (le_of_eq (by ring))
        · rw [S.rest_of_stop hv] at tail
          have tick := Exec.seq reset (by
            rw [show shiftBits 0 (shiftBits u ω) = shiftBits u ω by funext i; simp [shiftBits]]
            exact tail : Exec (loopCode k cs j) _ _ (stage tag ps p' a ((words ys).reverse ++ out) b') w d)
          simpa [words,List.ofFn_succ,loopCode,out] using Exec.seq run tick


open MergedBank.Assembly
variable {ι : Type} {xs : ι → Fin n → List Bool} {L : ι → ℕ}
  {ps : ι → List (Pair m)} {sel : Selector m} {N : ℕ}

variable {cs : List Prg}

def PreparedMany (k : ℕ) (cs : List Prg) (xs : ι → Fin n → List Bool)
    (L : ι → ℕ) (run : ι → Execution (Fin N → ℤ)) :=
  ∃ (D : Bank) (U : Type) (_ : Finite U) (z : State D U) (K : ℕ), ∀ j : ℕ, ∃
    (c : MultiTape.Code (.pair (combined n k) D) 1 (Controls n k cs × U)),
    ∀ i o ω y, (manyRun (run i) j).sample ω = some y →
      ∃ z' s, ∃ u b : ℕ, (u : ℝ≥0∞) = (manyRun (run i) j).bitsRead ω ∧
        (b : ℝ≥0∞) ≤ (K * L i : ℕ) +
          ((overhead k cs + 8 : ℕ) * (manyRun (run i) j).sampleCost ω + j) ∧
        outputTape s = ⟨(words y).reverse ++ o,[]⟩ ∧
        Exec c (join (raw k cs (xs i) o) z) ω (join s z') u b

theorem prepareMany (ha : Assembled k L xs ps sel) (pos : ∀ i, 1 ≤ L i)
    (run : ι → Execution (Fin N → ℤ)) (real : ∀ i, Reusable k cs (ps i) sel (run i))
    (stop : ∀ i, HasStopSampler (run i))
    (C B : ℕ) (hl : ∀ i j, (xs i j).length ≤ C * L i)
    (hm : ∀ i, payLen (rowsOf (ps i)) ≤ B * L i) :
    PreparedMany k cs xs L run := by
  have cap (i : ι) : (ps i).length ≤ k := by obtain ⟨h,_⟩ := real i; exact h
  obtain ⟨f,hf,D,U,hU,z,c,K,h⟩ := loader ha pos cap cs
  let A := setupBound n k C B
  refine ⟨D,U,hU,z,K+A,fun j => ?_⟩
  let body : MultiTape.Code (combined n k) 1 (Controls n k cs) :=
    .seq (setup n k cs) (lift (Lens.snd _ _) (CLens.snd _ _) (loopCode k cs j))
  refine ⟨.seq c (lift (Lens.fst _ _) (CLens.fst _ _) body),
    ?_⟩
  intro i o ω y hy
  obtain ⟨z',b,hb,g⟩ := h (i,o) trivial
  change b ≤ K * L i at hb
  let s := loaded cs (xs i) (f i) (ps i) sel (cap i) o
  change MultiTape.Pure c (join (raw k cs (xs i) o) z) (join s z') b at g
  obtain ⟨cap',tag,htag,a⟩ := loop_exec (real i) (stop i)
  subst tag
  let key : TableKey k cs := tableTag cs ((ps i).map (entry sel))
  let q := emptyReg (countOf (ps i) cap')
  let head : Head := ⟨[],[]⟩
  obtain ⟨t,ht,p⟩ := setup_exec (xs i) (f i) (ps i) cap' (hf i) _ (hl i) key q head o zeroCtl
  obtain ⟨q',r',u,d,_,_,hu,hd,e⟩ := a j q rfl head o zeroCtl rfl ω y hy
  let mid := surround (xs i) (f i) (ps i) (stage key (ps i) q head o zeroCtl)
  let v := surround (xs i) (f i) (ps i) (stage key (ps i) q' head ((words y).reverse ++ o) r')
  have ex : Exec body s ω v u (t+d) := by
    rw [← Nat.zero_add u]
    refine Exec.seq (p ω) ?_
    rw [show shiftBits 0 ω = ω by funext i; simp [shiftBits]]
    exact lift_exec (Lens.snd (storage n k) _) (CLens.snd _ _) mid.1 mid.2 e
  refine ⟨z',v,u,b+(t+d),hu,?_,rfl,?_⟩
  · have scale : setupBound n k (C * L i) (payLen (rowsOf (ps i))) ≤ A * L i := by
      unfold A setupBound
      simp only [Nat.add_mul,Nat.mul_assoc]
      have hpos := pos i
      have h1 := Nat.mul_le_mul_left k (show 4*(C*L i)+2 ≤ 4*(C*L i)+2*L i by omega)
      have h2 := Nat.mul_le_mul_left (Finset.univ : Finset (Assignment n k)).toList.length hpos
      have := hm i
      omega
    rw [← Nat.add_assoc,Nat.cast_add]
    exact add_le_add (Nat.cast_le.mpr (by simp only [Nat.add_mul]; omega)) hd
  · rw [← Nat.zero_add u]
    refine Exec.seq (g ω) ?_
    rw [show shiftBits 0 ω = ω by funext i; simp [shiftBits]]
    exact lift_exec (Lens.fst _ _) (CLens.fst _ _) (join s z').1 (join s z').2 ex

variable {l : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (H : Matrix (Fin l) (Fin m) ℤ)
  (b : Fin k → ℤ) (h : Fin l → ℤ) (N p : ℕ) (q : QF) (φ : Formula)

theorem signedMany (xs : Inputs k l → Fin n → List Bool)
    (src : (Fin m → Bool) → Fin n) (hs : Function.Injective src)
    (hx : ∀ y σ, trivialBranch A H σ = true →
      xs y (src σ) = Arithmetic.rest (stdOut (signMat A H σ) (signRhs y.1 y.2 σ)) [])
    (C : ℕ) (hl : ∀ y j, (xs y j).length ≤ C * signLen y) :
    PreparedMany (signedCapacity A H) (signsTable A H signedSel) xs
      signLen (outSignedExec A H) := by
  let E := fun j => signMat A H (Function.invFun src j)
  have g := assemble A (fun _ : Unit => H) [()] (fun y : Inputs k l => y.1)
    (fun y _ => y.2) signedSel (by unfold Stable; intros; rfl) (signedCapacity A H)
    signLen (fun y => one_le_inputLen _) xs (fun _ => src) E
    (by intros; unfold E; rw [Function.leftInverse_invFun hs _]) (fun y _ _ => hx y)
    (signedTapeConst A H) (fun y _ _ σ _ => sign_length A H y.1 y.2 σ)
  unfold family at g
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at g
  refine prepareMany g (fun _ => one_le_inputLen _) _
    (fun y => mergedLocal _ _ _ _ _ (signed_implements A H y.1 y.2))
    (fun y => hasStopSampler_outSignedExec y) C ((m+m+m+l)*signedTapeConst A H) hl ?_
  intro y
  have e := signed_prepare_bound A H y.1 y.2
  rw [Nat.mul_assoc,signLen]
  omega

theorem presMany (xs : (Fin p → ℤ) → Fin n → List Bool)
    (src : Truth φ.qe × (Fin (nv N p φ.qe) → Bool) → Fin n)
    (hs : Function.Injective src)
    (hx : ∀ t θ, θ ∈ acceptList φ.qe → ∀ σ,
      trivialBranch (wA N p φ.qe) (wH N p φ.qe θ.1) σ = true →
      xs t (src (θ,σ)) = Arithmetic.rest (stdOut (signMat (wA N p φ.qe)
        (wH N p φ.qe θ.1) σ) (signRhs (wb φ.qe t) (wh φ.qe θ) σ)) [])
    (C : ℕ) (hl : ∀ t j, (xs t j).length ≤ C * inputLen t) :
    PreparedMany (presCapacity N p φ.qe) (piecesTable N p φ.qe) xs
      inputLen (outPresExec N p φ) := by
  let E := fun j => signMat (wA N p φ.qe)
    (wH N p φ.qe (Function.invFun src j).1.1) (Function.invFun src j).2
  have g := assemble (wA N p φ.qe) (fun θ : Truth φ.qe => wH N p φ.qe θ.1)
    (acceptList φ.qe) (fun t : Fin p → ℤ => wb φ.qe t) (fun _ => wh φ.qe)
    (presSel N p φ.qe) (by unfold Stable; intros; rfl) (presCapacity N p φ.qe)
    inputLen one_le_inputLen xs (fun θ σ => src (θ,σ)) E
    (by intros; unfold E; rw [Function.leftInverse_invFun hs _]) hx
    (presTapeConst N p φ.qe) (fun t θ _ σ _ => piece_length N p φ.qe t θ σ)
  refine prepareMany (ps := fun t => pairsOf (presFairBoxes N p φ.qe t)) g one_le_inputLen _
    (fun t => mergedLocal _ _ _ _ _ (pres_implements N p φ.qe t))
    (fun t => hasStopSampler_outQfExec t) C (nz N p φ.qe * presTapeConst N p φ.qe) hl ?_
  intro y
  have e := pres_prepare_bound N p φ y
  rw [Nat.mul_assoc]
  omega

theorem signedSources :
    PreparedMany (signedCapacity A H) (signsTable A H signedSel) (signedTapes A H)
      signLen (outSignedExec A H) := by
  unfold signedTapes
  refine signedMany A H _ (Fintype.equivFin _) (Equiv.injective _) ?_ _
    (originals_length _ _ _ signLen (signedTapeConst A H)
      (fun y σ => sign_length A H y.1 y.2 σ))
  intro y σ ht
  unfold originals
  rw [Equiv.symm_apply_apply]
  simp [ht]

theorem presSources :
    PreparedMany (presCapacity N p φ.qe) (piecesTable N p φ.qe) (presTapes N p φ)
      inputLen (outPresExec N p φ) := by
  unfold presTapes
  refine presMany N p φ _ (Fintype.equivFin _) (Equiv.injective _) ?_ _
    (originals_length _ _ _ inputLen (presTapeConst N p φ.qe)
      (fun t j => piece_length N p φ.qe t j.1 j.2))
  intro t θ hθ σ ht
  unfold originals
  rw [Equiv.symm_apply_apply]
  simp [enabled,rhs,matrices,hθ,ht]


open MergedBank.Front PresburgerBank
variable {d N : ℕ}

def Statistics (S : ι → Set (Fin N → ℤ)) (L : ι → ℕ)
    (run : ι → Execution (Fin N → ℤ)) :=
  ∃ (C : ℕ) (δ : ℝ), ∀ i, (S i).Finite → (S i).Nonempty → ∀ j : ℕ,
    UniformOutput fairBits (manyRun (run i) j).sample (Set.univ.pi fun _ => S i) ∧
    fairBits {ω | (manyRun (run i) j).sample ω = none} = 0 ∧
    ∫⁻ ω, totalTime (manyRun (run i) j) ω ∂fairBits ≤ (C * ((j+1)*L i) : ℕ) ∧
    ∫⁻ ω, (manyRun (run i) j).bitsRead ω ∂fairBits ≤
      ENNReal.ofReal (j * Real.logb 2 (S i).ncard + j * δ)

def ManyMachine (n d k : ℕ) (cs : List Prg) (L : ι → ℕ) (r : ι → List Bool)
    (S : ι → Set (Fin N → ℤ)) (run : ι → Execution (Fin N → ℤ)) :=
  ∃ (K : ℕ) (δ : ℝ), ∀ j : ℕ,
  ∃ (D F : Bank) (U V : Type) (_ : Finite U) (_ : Finite V) (z : State D U) (w : State F V)
    (c : MultiTape.Code (whole n d k D F) 1 (Full d k cs U V))
    (budget : ι → Stream → ℝ≥0∞),
    ∀ i, Measurable (budget i) ∧ ClassifiesAs (S i) (run i).decision ∧
      ((run i).decision ≠ .finite → ∀ ω o, ∃ s t, t ≤ K * L i ∧
        decOf s.1.1.1 = (run i).decision ∧ s.2.2.1.2.2.2.2.2 = (⟨o,[]⟩ : Head) ∧
        MultiTape.Runs c (start n d k cs z w (r i) o) ω s 0 t) ∧
      ((run i).decision = .finite →
        (∫⁻ ω, budget i ω ∂fairBits) ≤ (K * ((j+1)*L i) : ℕ) ∧
        UniformOutput fairBits (manyRun (run i) j).sample (Set.univ.pi fun _ => S i) ∧
        (∫⁻ ω, (manyRun (run i) j).bitsRead ω ∂fairBits) ≤
          ENNReal.ofReal (j * (Real.logb 2 (S i).ncard + δ)) ∧
        ∀ᵐ ω ∂fairBits, ∀ o : List Bool, ∃ y s, ∃ u t : ℕ, (manyRun (run i) j).sample ω = some y ∧
          (u : ℝ≥0∞) = (manyRun (run i) j).bitsRead ω ∧ (t : ℝ≥0∞) ≤ budget i ω ∧
          decOf s.1.1.1 = .finite ∧ s.2.2.1.2.2.2.2.2 = (⟨(words y).reverse ++ o,[]⟩ : Head) ∧
          MultiTape.Runs c (start n d k cs z w (r i) o) ω s u t)

theorem connectMany {L : ι → ℕ} {a : ι → Fin n → Head} {x : ι → Fin d → List Bool}
    {f : ι → Flags} {r : ι → List Bool} {S : ι → Set (Fin N → ℤ)}
    {run : ι → Execution (Fin N → ℤ)}
    (prep : Ready L r a x f) (hd : ∀ i, decOf (f i) = (run i).decision)
    (spec : SamplerSpec S L run) (pos : ∀ i, 1 ≤ L i)
    (sam : PreparedMany k cs x L run) (stats : Statistics S L run) :
    ManyMachine n d k cs L r S run := by
  obtain ⟨D,U,hU,z,c,K,g⟩ := prep
  obtain ⟨F,V,hV,w,J,sam⟩ := sam
  obtain ⟨C,δ,stats⟩ := stats
  let R := rate (whole n d k D F) 1
  let A := K+1+J+1
  let H := overhead k cs + 8
  refine ⟨R*(A+H*C),δ,fun j => ?_⟩
  obtain ⟨p,hp⟩ := sam j
  let l := (Lens.snd _ _).comp (wiring n d k D F)
  let test := fun q : Full d k cs U V => fun _ : (whole n d k D F).data Window =>
    decide (decOf q.1.1 = .finite)
  let code : MultiTape.Code (whole n d k D F) 1 (Full d k cs U V) :=
    .seq (lift (Lens.fst _ _) (CLens.fst _ _) c)
      (.branch test (lift l (CLens.snd _ _) p) .skip)
  let bound := fun i ω => (R : ℝ≥0∞) * ((A * ((j+1)*L i) : ℕ) +
    (H : ℝ≥0∞) * (manyRun (run i) j).sampleCost ω)
  refine ⟨D,F,U,V,hU,hV,z,w,code,bound,?_⟩
  intro i
  obtain ⟨z',b,hb,pre⟩ := g i trivial
  let mid := fun o => join (join (staged (r i) (f i) (a i) (x i)) z')
    (join (raw k cs (fun _ : Fin d => []) o) w)
  have first (o : List Bool) : MultiTape.Pure
      (lift (Lens.fst _ _) (CLens.fst _ _) c)
      (start n d k cs z w (r i) o) (mid o) b :=
    lift_pure (Lens.fst _ _) (CLens.fst _ _) (start n d k cs z w (r i) o).1
      (start n d k cs z w (r i) o).2 pre
  have hpos := pos i
  refine ⟨?_,spec.classify i,?_,?_⟩
  · exact measurable_const.mul (measurable_const.add (measurable_const.mul
      ((samplerOf (run i)).measurable_manySum (samplerOf (run i)).measurable_cost j)))
  · intro hn ω o
    refine ⟨mid o,R*(b+1),?_,hd i,rfl,b+1,Exec.seq (m := 0) (first o ω) (.branch (c := 0) ?_),rfl⟩
    · rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      unfold A
      simp only [Nat.add_mul]
      omega
    · change Exec (if decide (decOf (f i) = .finite) then _ else _) _ _ _ _ _
      simp only [hd,decide_eq_true_eq,hn,ite_false]
      exact .skip
  · intro hfin
    have h := spec.classify i
    rw [hfin] at h
    obtain ⟨hu,halt,cost,bits⟩ := stats i h.1 h.2 j
    refine ⟨?_,hu,by rwa [mul_add],?_⟩
    · have le : ∫⁻ ω, (manyRun (run i) j).sampleCost ω ∂fairBits ≤ (C * ((j+1)*L i) : ℕ) :=
        (lintegral_mono (fun ω => le_add_self (a := (manyRun (run i) j).sampleCost ω)
          (b := ((manyRun (run i) j).decideCost : ℝ≥0∞)))).trans cost
      unfold bound
      rw [lintegral_const_mul' _ _ (by simp),lintegral_add_left measurable_const,
        lintegral_const,measure_univ,mul_one,lintegral_const_mul' _ _ (by simp)]
      refine (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left le bot_le)) bot_le).trans ?_
      push_cast
      exact le_of_eq (by ring)
    have ae : ∀ᵐ ω ∂fairBits, (manyRun (run i) j).sample ω ≠ none := by
      rw [ae_iff]
      simpa using halt
    filter_upwards [ae] with ω hw
    intro o
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp hw
    obtain ⟨w',s,u,v,he,ht,ho,ex⟩ := hp i o ω y hy
    have hx := lift_exec l (CLens.snd (Flags × U) _) (mid o).1 (mid o).2 ex
    let last := emb l (CLens.snd (Flags × U) _) (mid o).1 (mid o).2 (join s w')
    refine ⟨y,last,u,R*(b+(v+1)),hy,he,?_,(hd i).trans hfin,ho,b+(v+1),?_,rfl⟩
    · rw [Nat.cast_mul]
      apply mul_le_mul_of_nonneg_left _ bot_le
      rw [show b+(v+1) = b+1+v by omega,Nat.cast_add]
      have scale : b+1+J*L i+j ≤ A*((j+1)*L i) := by
        have h2 := Nat.mul_le_mul_left j hpos
        unfold A
        simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul]
        omega
      refine (add_le_add le_rfl ht).trans ?_
      rw [add_comm (_ * _ : ℝ≥0∞) (j : ℝ≥0∞),← add_assoc,← add_assoc,← Nat.cast_add,← Nat.cast_add]
      exact add_le_add (Nat.cast_le.mpr scale) le_rfl
    · rw [← Nat.zero_add u]
      refine Exec.seq (first o ω) (.branch ?_)
      change Exec (if decide (decOf (f i) = .finite) then _ else _) _ _ _ _ _
      simp only [hd,hfin,decide_true,ite_true,show shiftBits 0 ω = ω by funext j; simp [shiftBits]]
      exact hx


theorem signed_machine (A : Matrix (Fin k) (Fin m) ℤ) (G : Matrix (Fin l) (Fin m) ℤ) :
    ManyMachine 1 (Fintype.card (Fin m → Bool)) (signedCapacity A G)
      (signsTable A G signedSel) signLen (fun x => ordTuple (Fin.append x.1 x.2))
      (fun x => ineqSet A G x.1 x.2) (outSignedExec A G) := by
  refine connectMany (signed_ready A G) (signed_decision A G) (outSigned_spec A G).1
    (fun _ => one_le_inputLen _) (signedSources A G) ?_
  obtain ⟨C,δ,h⟩ := many_out_ineq A G
  exact ⟨C,δ,fun i hf hn j => ((h i).2.2 hf hn j).2⟩

theorem pres_machine (N p : ℕ) (φ : Formula) :
    ManyMachine (nacc φ.qe) (Fintype.card (Truth φ.qe × (Fin (nv N p φ.qe) → Bool)))
      (presCapacity N p φ.qe) (piecesTable N p φ.qe) inputLen ordTuple
      (solSet N φ) (outPresExec N p φ) := by
  refine connectMany (pres_ready N p φ) (pres_decision N p φ.qe) (outPres_spec φ).1
    one_le_inputLen (presSources N p φ) ?_
  obtain ⟨C,δ,h⟩ := many_out_pres (n := N) (p := p) φ
  exact ⟨C,δ,fun i hf hn j => ((h i).2.2 hf hn j).2⟩

theorem zero_sample (e : Execution (Fin N → ℤ)) (ω : Stream) :
    (manyRun e 0).sample ω = some Fin.elim0 ∧ (manyRun e 0).bitsRead ω = 0 ∧
    words (N := N) (j := 0) Fin.elim0 = [] := by
  simp [manyRun,manyExec,StopSampler.many,StopSampler.manyBits,StopSampler.manySum,words]

theorem words_one (x : Fin 1 → Fin N → ℤ) : words x = ordTuple (x 0) := by
  simp [words,List.ofFn_succ]

theorem words_two (x : Fin 2 → Fin N → ℤ) (o : List Bool) :
    (words x).reverse ++ o =
      (ordTuple (x 1)).reverse ++ ((ordTuple (x 0)).reverse ++ o) := by
  simp [words,List.ofFn_succ]

end
end LinearFiber.MergedMany
