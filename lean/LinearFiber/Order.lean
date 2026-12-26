module

public import LinearFiber.Core
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Permutation
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Choosing the free coordinates

Let `V = ker G` for a matrix `G` over a field and let `λᵢ(v) = vᵢ` be the coordinate functionals
restricted to `V`. Given a list `l` of all coordinate indices, `select G l` scans `l` and keeps an
index exactly when its functional is not in the span of the functionals kept so far.

* `select G l` is a basis sublist: the kept functionals are linearly independent
  (`linearIndependent_select`), they form a basis of the dual of `V` (`selectBasis`), and their
  number is `dim V` (`length_select`).
* A `Recovery G sel` is a pair of matrices `U`, `C` with `U G + C E = 1`, `G C = 0`, `E C = 1`,
  where `E x = x ∘ sel`. Every solution of `G x = g` is `x = U g + C (x ∘ sel)`, and for a consistent
  `g` the map `y ↦ U g + C y` is injective onto the solutions (`Recovery.mulVec_eq_iff`,
  `Recovery.point_injective`). The matrix `C` is unique (`Recovery.coef_eq`), and a recovery over
  `ℚ` maps to any field of characteristic zero (`Recovery.map`, `Recovery.ratCast`).
* `recovery G hl` is a recovery for the selected list; it depends only on `G` and `l`.
* Order of dependence (`coef_ne_zero_le`): if `l` is sorted by a key `M` (for instance the maxima
  `Mᵢ = max_Q xᵢ`, with `order M` ordering by increasing key and breaking ties by index), then
  `Cᵢⱼ ≠ 0` implies `M_{sel j} ≤ Mᵢ`.
* Over `ℚ`, `Recovery.den` clears the denominators and `Recovery.affineBox` is the affine box with
  output `(U' g + C' y) / D`; its valid tuples are mapped injectively onto the integer solutions
  with `x ∘ sel` in the box (`Recovery.injOn_affineBox`, `Recovery.image_affineBox`).
* `exists_coef_bound`: the coefficients of the recoveries of all orders are bounded by one
  constant depending on `G` only.

The selection uses classical decisions of linear dependence. For a fixed matrix it is a function on
the finite set of orders of the indices, so it is a fixed table; its bit cost is not treated here.
-/

@[expose] public section

open Matrix Module Submodule

namespace LinearFiber

namespace Order

/-! ## Selection matrices and recoveries -/

section Recovery

variable {R : Type*} [CommRing R] {k m d : ℕ}

/-- The matrix `E` with `E x = x ∘ sel`. -/
def selMat (sel : Fin d → Fin m) : Matrix (Fin d) (Fin m) R :=
  Matrix.of fun t i => if sel t = i then 1 else 0

theorem selMat_mulVec (sel : Fin d → Fin m) (x : Fin m → R) : selMat sel *ᵥ x = x ∘ sel := by
  funext t
  simp [selMat, mulVec, dotProduct]

theorem map_selMat {S : Type*} [CommRing S] (f : R →+* S) (sel : Fin d → Fin m) :
    (selMat sel : Matrix (Fin d) (Fin m) R).map f = selMat sel := by
  ext t i
  simp only [selMat, map_apply, of_apply]
  split_ifs <;> simp

theorem matrix_ext_mulVec {a b : ℕ} {A B : Matrix (Fin a) (Fin b) R}
    (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa [Matrix.toLin'_apply] using h x)

/-- A recovery map for the equations `G x = g` and the free coordinates `sel`: matrices `U`
(`base`) and `C` (`coef`) with `U G + C E = 1`, `G C = 0` and `E C = 1`, where `E x = x ∘ sel`. -/
structure Recovery (G : Matrix (Fin k) (Fin m) R) (sel : Fin d → Fin m) where
  base : Matrix (Fin m) (Fin k) R
  coef : Matrix (Fin m) (Fin d) R
  base_mul_add : base * G + coef * (selMat sel : Matrix (Fin d) (Fin m) R) = 1
  mul_coef : G * coef = 0
  selMat_mul_coef : (selMat sel : Matrix (Fin d) (Fin m) R) * coef = 1

namespace Recovery

variable {G : Matrix (Fin k) (Fin m) R} {sel : Fin d → Fin m} (P : Recovery G sel)

/-- The recovered point `U g + C y`. -/
def point (g : Fin k → R) (y : Fin d → R) : Fin m → R := P.base *ᵥ g + P.coef *ᵥ y

/-- Every vector is recovered from `G x` and its free coordinates. -/
theorem eq_point (x : Fin m → R) : x = P.point (G *ᵥ x) (x ∘ sel) := by
  have h := congrArg (· *ᵥ x) P.base_mul_add
  simp only [add_mulVec, ← mulVec_mulVec, one_mulVec, selMat_mulVec] at h
  exact h.symm

theorem mulVec_coef (y : Fin d → R) : G *ᵥ (P.coef *ᵥ y) = 0 := by
  rw [mulVec_mulVec, P.mul_coef, zero_mulVec]

theorem coef_comp (y : Fin d → R) : (P.coef *ᵥ y) ∘ sel = y := by
  rw [← selMat_mulVec, mulVec_mulVec, P.selMat_mul_coef, one_mulVec]

/-- The `j`-th column of `C` lies in the kernel and has free coordinates `Pi.single j 1`. -/
theorem coef_col_comp (j : Fin d) : (fun i => P.coef i j) ∘ sel = Pi.single j 1 := by
  have := P.coef_comp (Pi.single j 1)
  rw [mulVec_single_one] at this
  exact this

/-- `C_{sel t, j} = δ_{tj}`: the rows of the free coordinates form the identity. -/
theorem coef_sel (t j : Fin d) : P.coef (sel t) j = if t = j then 1 else 0 := by
  have := congrFun (P.coef_col_comp j) t
  simp only [Function.comp_apply] at this
  rw [this, Pi.single_apply]

theorem mulVec_base {g : Fin k → R} (hg : ∃ x, G *ᵥ x = g) : G *ᵥ (P.base *ᵥ g) = g := by
  obtain ⟨x, rfl⟩ := hg
  have h := congrArg (G *ᵥ ·) (P.eq_point x)
  simp only [point, mulVec_add, P.mulVec_coef, add_zero] at h
  exact h.symm

theorem base_comp {g : Fin k → R} (hg : ∃ x, G *ᵥ x = g) : (P.base *ᵥ g) ∘ sel = 0 := by
  obtain ⟨x, rfl⟩ := hg
  funext t
  have h1 := congrFun (P.eq_point x) (sel t)
  have h2 := congrFun (P.coef_comp (x ∘ sel)) t
  simp only [point, Pi.add_apply, Function.comp_apply] at h1 h2
  simp only [Function.comp_apply, Pi.zero_apply]
  linear_combination -h1 - h2

theorem mulVec_point {g : Fin k → R} (hg : ∃ x, G *ᵥ x = g) (y : Fin d → R) :
    G *ᵥ P.point g y = g := by
  simp [point, mulVec_add, P.mulVec_base hg, P.mulVec_coef]

theorem point_comp {g : Fin k → R} (hg : ∃ x, G *ᵥ x = g) (y : Fin d → R) :
    P.point g y ∘ sel = y := by
  funext t
  have h1 := congrFun (P.base_comp hg) t
  have h2 := congrFun (P.coef_comp y) t
  simp only [Function.comp_apply, Pi.zero_apply] at h1 h2
  simp [point, h1, h2]

/-- `y ↦ U g + C y` is injective, whether or not `g` is consistent. -/
theorem point_injective (g : Fin k → R) : Function.Injective (P.point g) := by
  intro y y' h
  have := congrArg (· ∘ sel) h
  simp only [point] at this
  funext t
  have h1 := congrFun this t
  have h2 := congrFun (P.coef_comp y) t
  have h3 := congrFun (P.coef_comp y') t
  simp only [Function.comp_apply, Pi.add_apply] at h1 h2 h3
  linear_combination h1 - h2 + h3

/-- For a consistent right-hand side, the solutions are exactly the recovered points of their own
free coordinates. -/
theorem mulVec_eq_iff {g : Fin k → R} (hg : ∃ x, G *ᵥ x = g) {x : Fin m → R} :
    G *ᵥ x = g ↔ x = P.point g (x ∘ sel) := by
  constructor
  · rintro rfl
    exact P.eq_point x
  · intro h
    rw [h]
    exact P.mulVec_point hg _

/-- For a consistent right-hand side, `y ↦ U g + C y` is a bijection onto the solutions. -/
theorem solutions_eq_range {g : Fin k → R} (hg : ∃ x, G *ᵥ x = g) :
    {x | G *ᵥ x = g} = Set.range (P.point g) := by
  ext x
  constructor
  · intro hx
    exact ⟨x ∘ sel, ((P.mulVec_eq_iff hg).1 hx).symm⟩
  · rintro ⟨y, rfl⟩
    exact P.mulVec_point hg y

/-- The matrix `C` is determined by `G` and `sel`. -/
theorem coef_eq (Q : Recovery G sel) : P.coef = Q.coef := by
  calc P.coef = (Q.base * G + Q.coef * selMat sel) * P.coef := by
        rw [Q.base_mul_add, Matrix.one_mul]
    _ = Q.base * (G * P.coef) + Q.coef * (selMat sel * P.coef) := by
        rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = Q.coef := by
        rw [P.mul_coef, P.selMat_mul_coef, Matrix.mul_zero, zero_add, Matrix.mul_one]

/-- A recovery transported along a ring homomorphism. -/
def map {S : Type*} [CommRing S] (f : R →+* S) : Recovery (G.map f) sel where
  base := P.base.map f
  coef := P.coef.map f
  base_mul_add := by
    rw [← Matrix.map_mul, ← map_selMat f, ← Matrix.map_mul, ← Matrix.map_add _ (map_add f),
      P.base_mul_add,
      Matrix.map_one _ f.map_zero f.map_one]
  mul_coef := by rw [← Matrix.map_mul, P.mul_coef, Matrix.map_zero _ f.map_zero]
  selMat_mul_coef := by
    rw [← map_selMat f, ← Matrix.map_mul, P.selMat_mul_coef, Matrix.map_one _ f.map_zero f.map_one]

@[simp] theorem map_coef {S : Type*} [CommRing S] (f : R →+* S) : (P.map f).coef = P.coef.map f :=
  rfl

@[simp] theorem map_base {S : Type*} [CommRing S] (f : R →+* S) : (P.map f).base = P.base.map f :=
  rfl

end Recovery

end Recovery

/-- A rational recovery for an integer matrix, transported to a field of characteristic zero
(for instance `ℝ`). -/
def Recovery.ratCast {k m d : ℕ} {G : Matrix (Fin k) (Fin m) ℤ} {sel : Fin d → Fin m}
    (P : Recovery (G.map (Int.cast : ℤ → ℚ)) sel) (K : Type*) [Field K] [CharZero K] :
    Recovery (G.map (Int.cast : ℤ → K)) sel :=
  have hG : (G.map (Int.cast : ℤ → ℚ)).map (Rat.castHom K) = G.map (Int.cast : ℤ → K) := by
    ext i j; simp
  { base := P.base.map (Rat.castHom K)
    coef := P.coef.map (Rat.castHom K)
    base_mul_add := by rw [← hG]; exact (P.map (Rat.castHom K)).base_mul_add
    mul_coef := by rw [← hG]; exact (P.map (Rat.castHom K)).mul_coef
    selMat_mul_coef := (P.map (Rat.castHom K)).selMat_mul_coef }

@[simp] theorem Recovery.ratCast_coef {k m d : ℕ} {G : Matrix (Fin k) (Fin m) ℤ}
    {sel : Fin d → Fin m} (P : Recovery (G.map (Int.cast : ℤ → ℚ)) sel) (K : Type*) [Field K]
    [CharZero K] : (P.ratCast K).coef = P.coef.map (Rat.castHom K) := rfl

@[simp] theorem Recovery.ratCast_base {k m d : ℕ} {G : Matrix (Fin k) (Fin m) ℤ}
    {sel : Fin d → Fin m} (P : Recovery (G.map (Int.cast : ℤ → ℚ)) sel) (K : Type*) [Field K]
    [CharZero K] : (P.ratCast K).base = P.base.map (Rat.castHom K) := rfl

/-! ## Coordinate functionals and the greedy scan -/

section Select

variable {K : Type*} [Field K] {k m : ℕ} (G : Matrix (Fin k) (Fin m) K)

/-- The kernel `V = ker G`. -/
abbrev kernel : Submodule K (Fin m → K) := LinearMap.ker G.mulVecLin

theorem mem_kernel {v : Fin m → K} : v ∈ kernel G ↔ G *ᵥ v = 0 := by
  simp [kernel]

/-- The coordinate functional `λᵢ` restricted to the kernel. -/
def coordFun (i : Fin m) : Dual K (kernel G) := (LinearMap.proj i).comp (kernel G).subtype

@[simp] theorem coordFun_apply (i : Fin m) (v : kernel G) : coordFun G i v = (v : Fin m → K) i :=
  rfl

open Classical in
/-- One step of the scan: append `i` if `λᵢ` is not in the span of the functionals kept so far. -/
noncomputable def step (acc : List (Fin m)) (i : Fin m) : List (Fin m) :=
  if coordFun G i ∈ span K (coordFun G '' {j | j ∈ acc}) then acc else acc ++ [i]

/-- The greedy selection along the list `l`. -/
noncomputable def select (l : List (Fin m)) : List (Fin m) := l.foldl (step G) []

variable {G}

theorem step_of_mem {acc : List (Fin m)} {i : Fin m}
    (h : coordFun G i ∈ span K (coordFun G '' {j | j ∈ acc})) : step G acc i = acc := by
  simp [step, h]

theorem step_of_notMem {acc : List (Fin m)} {i : Fin m}
    (h : coordFun G i ∉ span K (coordFun G '' {j | j ∈ acc})) : step G acc i = acc ++ [i] := by
  simp [step, h]

theorem mem_step {acc : List (Fin m)} {i j : Fin m} (h : j ∈ step G acc i) : j ∈ acc ∨ j = i := by
  by_cases hi : coordFun G i ∈ span K (coordFun G '' {j | j ∈ acc})
  · rw [step_of_mem hi] at h; exact Or.inl h
  · rw [step_of_notMem hi] at h; simpa using h

theorem mem_step_of_mem {acc : List (Fin m)} {i j : Fin m} (h : j ∈ acc) : j ∈ step G acc i := by
  by_cases hi : coordFun G i ∈ span K (coordFun G '' {j | j ∈ acc})
  · rw [step_of_mem hi]; exact h
  · rw [step_of_notMem hi]; simp [h]

theorem coordFun_mem_span_step (acc : List (Fin m)) (i : Fin m) :
    coordFun G i ∈ span K (coordFun G '' {j | j ∈ step G acc i}) := by
  by_cases hi : coordFun G i ∈ span K (coordFun G '' {j | j ∈ acc})
  · rwa [step_of_mem hi]
  · rw [step_of_notMem hi]
    exact subset_span ⟨i, by simp, rfl⟩

theorem nodup_step {acc : List (Fin m)} (h : acc.Nodup) (i : Fin m) : (step G acc i).Nodup := by
  by_cases hi : coordFun G i ∈ span K (coordFun G '' {j | j ∈ acc})
  · rwa [step_of_mem hi]
  · rw [step_of_notMem hi]
    have : i ∉ acc := fun hm => hi (subset_span ⟨i, hm, rfl⟩)
    simpa [List.nodup_append, h] using fun a ha (hai : a = i) => this (hai ▸ ha)

theorem linearIndepOn_step {acc : List (Fin m)} (h : LinearIndepOn K (coordFun G) {j | j ∈ acc})
    (i : Fin m) : LinearIndepOn K (coordFun G) {j | j ∈ step G acc i} := by
  by_cases hi : coordFun G i ∈ span K (coordFun G '' {j | j ∈ acc})
  · rwa [step_of_mem hi]
  · rw [step_of_notMem hi]
    have hs : {j | j ∈ acc ++ [i]} = insert i {j | j ∈ acc} := by
      ext j; simp [or_comm]
    rw [hs]
    exact h.insert hi

theorem span_image_mono {s t : Set (Fin m)} (h : ∀ j, j ∈ s → j ∈ t) {f : Dual K (kernel G)}
    (hf : f ∈ span K (coordFun G '' s)) : f ∈ span K (coordFun G '' t) :=
  span_mono (Set.image_mono h) hf

theorem mem_foldl_of_mem {l acc : List (Fin m)} {j : Fin m} (h : j ∈ acc) :
    j ∈ l.foldl (step G) acc := by
  induction l generalizing acc with
  | nil => exact h
  | cons a l ih => exact ih (mem_step_of_mem h)

theorem mem_foldl {l acc : List (Fin m)} {j : Fin m} (h : j ∈ l.foldl (step G) acc) :
    j ∈ acc ∨ j ∈ l := by
  induction l generalizing acc with
  | nil => exact Or.inl h
  | cons a l ih =>
    rcases ih h with h | h
    · rcases mem_step h with h | rfl
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem foldl_eq_append {l acc : List (Fin m)} : ∃ r, l.foldl (step G) acc = acc ++ r ∧ r.Sublist l := by
  induction l generalizing acc with
  | nil => exact ⟨[], by simp, List.Sublist.slnil⟩
  | cons a l ih =>
    obtain ⟨r, hr, hrl⟩ := ih (acc := step G acc a)
    simp only [List.foldl_cons, hr]
    by_cases hi : coordFun G a ∈ span K (coordFun G '' {j | j ∈ acc})
    · rw [step_of_mem hi]; exact ⟨r, rfl, hrl.cons a⟩
    · rw [step_of_notMem hi]; exact ⟨a :: r, by simp, hrl.cons_cons a⟩

theorem nodup_foldl {l acc : List (Fin m)} (h : acc.Nodup) : (l.foldl (step G) acc).Nodup := by
  induction l generalizing acc with
  | nil => exact h
  | cons a l ih => exact ih (nodup_step h a)

theorem linearIndepOn_foldl {l acc : List (Fin m)}
    (h : LinearIndepOn K (coordFun G) {j | j ∈ acc}) :
    LinearIndepOn K (coordFun G) {j | j ∈ l.foldl (step G) acc} := by
  induction l generalizing acc with
  | nil => exact h
  | cons a l ih => exact ih (linearIndepOn_step h a)

/-- Invariant of the scan: for `l` sorted by `r`, the functional of an index `i` of `l` is in the
span of the kept functionals whose index was already in `acc`, equals `i`, or is related to `i`
by `r`. -/
theorem coordFun_mem_span_foldl (r : Fin m → Fin m → Prop) {l : List (Fin m)}
    (hl : l.Pairwise r) (acc : List (Fin m)) {i : Fin m} (hi : i ∈ l) :
    coordFun G i ∈ span K (coordFun G ''
      {j | j ∈ l.foldl (step G) acc ∧ (j ∈ acc ∨ j = i ∨ r j i)}) := by
  induction l generalizing acc with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hi with rfl | hi'
    · refine span_image_mono (fun j hj => ?_) (coordFun_mem_span_step acc i)
      refine ⟨mem_foldl_of_mem hj, ?_⟩
      rcases mem_step hj with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · refine span_image_mono (fun j hj => ?_) (ih hl.2 (step G acc a) hi')
      simp only [Set.mem_ofPred_eq] at hj ⊢
      refine ⟨hj.1, ?_⟩
      rcases hj.2 with h | h
      · rcases mem_step h with h | rfl
        · exact Or.inl h
        · exact Or.inr (Or.inr (hl.1 i hi'))
      · exact Or.inr h

variable (G)

theorem mem_of_mem_select {l : List (Fin m)} {j : Fin m} (h : j ∈ select G l) : j ∈ l := by
  simpa using mem_foldl h

/-- The selected list is a sublist of the order. -/
theorem select_sublist (l : List (Fin m)) : (select G l).Sublist l := by
  obtain ⟨r, hr, hrl⟩ := foldl_eq_append (G := G) (l := l) (acc := [])
  simpa [select, hr] using hrl

theorem nodup_select (l : List (Fin m)) : (select G l).Nodup := nodup_foldl List.nodup_nil

theorem linearIndepOn_select (l : List (Fin m)) :
    LinearIndepOn K (coordFun G) {j | j ∈ select G l} :=
  linearIndepOn_foldl (by simp)

/-- The selected functionals are linearly independent. -/
theorem linearIndependent_select (l : List (Fin m)) :
    LinearIndependent K fun t => coordFun G ((select G l).get t) := by
  have h := (linearIndepOn_select G l).linearIndependent
  let f : Fin (select G l).length → {j | j ∈ select G l} :=
    fun t => ⟨(select G l).get t, List.get_mem _ _⟩
  have hinj : Function.Injective f := by
    intro t t' htt
    exact List.nodup_iff_injective_get.1 (nodup_select G l) (congrArg Subtype.val htt)
  exact h.comp f hinj

/-- Each functional is in the span of the selected functionals that are equal to it or come before
it in an order sorted by `r`. -/
theorem coordFun_mem_span_select (r : Fin m → Fin m → Prop) {l : List (Fin m)}
    (hl : l.Pairwise r) {i : Fin m} (hi : i ∈ l) :
    coordFun G i ∈ span K (coordFun G '' {j | j ∈ select G l ∧ (j = i ∨ r j i)}) := by
  refine span_image_mono (fun j hj => ?_) (coordFun_mem_span_foldl r hl [] hi)
  simp only [Set.mem_ofPred_eq] at hj ⊢
  refine ⟨hj.1, ?_⟩
  rcases hj.2 with h | h
  · simp at h
  · exact h

theorem coordFun_mem_span_select' {l : List (Fin m)} {i : Fin m} (hi : i ∈ l) :
    coordFun G i ∈ span K (coordFun G '' {j | j ∈ select G l}) :=
  span_image_mono (fun j (hj : j ∈ {j | j ∈ select G l ∧ (j = i ∨ True)}) => hj.1)
    (coordFun_mem_span_select G (fun _ _ => True) (List.pairwise_of_forall fun _ _ => trivial) hi)

/-- A functional in the span of functionals vanishing at `v` vanishes at `v`. -/
theorem apply_eq_zero_of_mem_span {V : Type*} [AddCommGroup V] [Module K V] {s : Set (Dual K V)}
    {f : Dual K V} (hf : f ∈ span K s) {v : V} (h : ∀ g ∈ s, g v = 0) : f v = 0 := by
  have hle : span K s ≤ LinearMap.ker (Dual.eval K V v) :=
    span_le.2 fun g hg => by simpa using h g hg
  simpa using hle hf

/-- The restriction `v ↦ v ∘ sel` from the kernel to the free coordinates. -/
noncomputable def restrict (l : List (Fin m)) : kernel G →ₗ[K] Fin (select G l).length → K :=
  LinearMap.pi fun t => coordFun G ((select G l).get t)

@[simp] theorem restrict_apply (l : List (Fin m)) (v : kernel G) (t : Fin (select G l).length) :
    restrict G l v t = (v : Fin m → K) ((select G l).get t) := rfl

variable {G}

/-- A vector of the kernel whose selected coordinates vanish is zero. -/
theorem restrict_injective {l : List (Fin m)} (hl : ∀ i, i ∈ l) :
    Function.Injective (restrict G l) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  ext i
  have := apply_eq_zero_of_mem_span (coordFun_mem_span_select' G (hl i)) (v := v) ?_
  · simpa using this
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨t, rfl⟩ := List.get_of_mem hj
  exact congrFun hv t

/-- The number of selected coordinates is the dimension of the kernel. -/
theorem length_select {l : List (Fin m)} (hl : ∀ i, i ∈ l) :
    (select G l).length = finrank K (kernel G) := by
  apply le_antisymm
  · have := (linearIndependent_select G l).fintype_card_le_finrank
    simpa [Subspace.dual_finrank_eq] using this
  · simpa using LinearMap.finrank_le_finrank_of_injective (restrict_injective (G := G) hl)

theorem restrict_surjective {l : List (Fin m)} (hl : ∀ i, i ∈ l) :
    Function.Surjective (restrict G l) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [length_select hl])).1
    (restrict_injective hl)

/-- The selected functionals form a basis of the dual of the kernel. -/
noncomputable def selectBasis {l : List (Fin m)} (hl : ∀ i, i ∈ l) :
    Basis (Fin (select G l).length) K (Dual K (kernel G)) :=
  basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_select G l)
    (by simp [length_select hl, Subspace.dual_finrank_eq])

@[simp] theorem selectBasis_apply {l : List (Fin m)} (hl : ∀ i, i ∈ l)
    (t : Fin (select G l).length) : selectBasis hl t = coordFun G ((select G l).get t) := by
  simp [selectBasis]

/-! ## The recovery of the selected list -/

variable (G) in
/-- `x ↦ (G x, x ∘ sel)`. -/
noncomputable def joint (l : List (Fin m)) :
    (Fin m → K) →ₗ[K] (Fin k → K) × (Fin (select G l).length → K) :=
  LinearMap.prod G.mulVecLin (LinearMap.pi fun t => LinearMap.proj ((select G l).get t))

theorem ker_joint {l : List (Fin m)} (hl : ∀ i, i ∈ l) : LinearMap.ker (joint G l) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have hG : G *ᵥ x = 0 := by simpa [joint] using congrArg Prod.fst hx
  have hS : ∀ t, x ((select G l).get t) = 0 := fun t => by
    simpa [joint] using congrFun (congrArg Prod.snd hx) t
  have := restrict_injective hl (a₁ := ⟨x, (mem_kernel G).2 hG⟩) (a₂ := 0)
    (by funext t; exact hS t)
  exact congrArg Subtype.val this

/-- A left inverse of `x ↦ (G x, x ∘ sel)`. -/
noncomputable def leftInv (G : Matrix (Fin k) (Fin m) K) {l : List (Fin m)} (hl : ∀ i, i ∈ l) :
    ((Fin k → K) × (Fin (select G l).length → K)) →ₗ[K] Fin m → K :=
  (LinearMap.exists_leftInverse_of_injective (joint G l) (ker_joint hl)).choose

theorem leftInv_joint {l : List (Fin m)} (hl : ∀ i, i ∈ l) (x : Fin m → K) :
    leftInv G hl (G *ᵥ x, fun t => x ((select G l).get t)) = x := by
  have := LinearMap.congr_fun
    (LinearMap.exists_leftInverse_of_injective (joint G l) (ker_joint hl)).choose_spec x
  exact this

/-- `L (0, y)` is the kernel vector with free coordinates `y`. -/
theorem leftInv_zero {l : List (Fin m)} (hl : ∀ i, i ∈ l) (y : Fin (select G l).length → K) :
    G *ᵥ leftInv G hl (0, y) = 0 ∧ (fun t => leftInv G hl (0, y) ((select G l).get t)) = y := by
  obtain ⟨v, rfl⟩ := restrict_surjective hl y
  have hv := (mem_kernel G).1 v.2
  have := leftInv_joint (G := G) hl (v : Fin m → K)
  rw [hv] at this
  rw [show (restrict G l v) = fun t => (v : Fin m → K) ((select G l).get t) from rfl, this]
  exact ⟨hv, rfl⟩

variable (G) in
/-- The recovery map of the selection along `l`, determined by `G` and `l`. -/
noncomputable def recovery {l : List (Fin m)} (hl : ∀ i, i ∈ l) :
    Recovery G (select G l).get where
  base := LinearMap.toMatrix' (leftInv G hl ∘ₗ LinearMap.inl K _ _)
  coef := LinearMap.toMatrix' (leftInv G hl ∘ₗ LinearMap.inr K _ _)
  base_mul_add := by
    refine matrix_ext_mulVec fun x => ?_
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, one_mulVec, selMat_mulVec,
      LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact leftInv_joint hl x
  mul_coef := by
    refine matrix_ext_mulVec fun y => ?_
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, zero_mulVec]
    exact (leftInv_zero hl y).1
  selMat_mul_coef := by
    refine matrix_ext_mulVec fun y => ?_
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec, selMat_mulVec]
    exact (leftInv_zero hl y).2

/-! ## Order of dependence -/

/-- Order of dependence: if the order `l` is sorted by increasing key `M`, a nonzero coefficient
`C_{ij}` of the recovery map forces `M_{sel j} ≤ Mᵢ`. Ties are allowed. -/
theorem coef_ne_zero_le {κ : Type*} [Preorder κ] (M : Fin m → κ) {l : List (Fin m)}
    (hl : ∀ i, i ∈ l) (hs : l.Pairwise fun a b => M a ≤ M b) (P : Recovery G (select G l).get)
    {i : Fin m} {t : Fin (select G l).length} (h : P.coef i t ≠ 0) :
    M ((select G l).get t) ≤ M i := by
  by_contra hlt
  let v : kernel G := ⟨fun i' => P.coef i' t, by
    rw [mem_kernel]
    have := P.mulVec_coef (Pi.single t 1)
    rw [mulVec_single_one] at this
    exact this⟩
  have hv := apply_eq_zero_of_mem_span (coordFun_mem_span_select G _ hs (hl i)) (v := v) ?_
  · exact h (by simpa [v] using hv)
  rintro _ ⟨j, ⟨hj, hji⟩, rfl⟩
  obtain ⟨t', rfl⟩ := List.get_of_mem hj
  have htt : t' ≠ t := by
    rintro rfl
    rcases hji with h' | h'
    · exact hlt (h' ▸ le_rfl)
    · exact hlt h'
  simp only [coordFun_apply, v]
  rw [P.coef_sel]
  simp [htt]

/-- The same statement for the recovery transported to another field of characteristic zero. -/
theorem ratCast_coef_ne_zero_le {κ : Type*} [Preorder κ] {G : Matrix (Fin k) (Fin m) ℤ}
    (M : Fin m → κ) {l : List (Fin m)} (hl : ∀ i, i ∈ l) (hs : l.Pairwise fun a b => M a ≤ M b)
    (P : Recovery (G.map (Int.cast : ℤ → ℚ)) (select (G.map (Int.cast : ℤ → ℚ)) l).get)
    (K' : Type*) [Field K'] [CharZero K'] {i : Fin m}
    {t : Fin (select (G.map (Int.cast : ℤ → ℚ)) l).length} (h : (P.ratCast K').coef i t ≠ 0) :
    M ((select (G.map (Int.cast : ℤ → ℚ)) l).get t) ≤ M i :=
  coef_ne_zero_le M hl hs P fun h0 => h (by simp [h0])

/-! ## Boundary cases of the selection -/

/-- If the kernel is trivial (every coordinate is fixed), nothing is selected. -/
theorem select_eq_nil {l : List (Fin m)} (hl : ∀ i, i ∈ l) (hG : kernel G = ⊥) :
    select G l = [] := by
  have := length_select (G := G) hl
  rw [hG, finrank_bot] at this
  exact List.eq_nil_of_length_eq_zero this

/-- If the kernel is everything (for instance, no equations), every index of a duplicate-free
order is selected, in order. -/
theorem select_eq_self {l : List (Fin m)} (hl : ∀ i, i ∈ l) (hnd : l.Nodup) (hG : kernel G = ⊤) :
    select G l = l := by
  refine (select_sublist G l).eq_of_length ?_
  rw [length_select hl, hG, finrank_top, finrank_fin_fun]
  have : l.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun i => by simpa using hl i
  rw [← List.toFinset_card_of_nodup hnd, this, Finset.card_univ, Fintype.card_fin]

end Select

/-! ## Sorting by the maxima -/

section Sorting

variable {κ : Type*} [LinearOrder κ] {m : ℕ}

/-- The order of Procedure 1: indices by increasing key `M`, ties broken by index. -/
def order (M : Fin m → κ) : List (Fin m) :=
  (List.finRange m).insertionSort fun i j => toLex (M i, i) ≤ toLex (M j, j)

theorem perm_order (M : Fin m → κ) : (order M).Perm (List.finRange m) :=
  List.perm_insertionSort _ _

theorem mem_order (M : Fin m → κ) (i : Fin m) : i ∈ order M :=
  (perm_order M).symm.subset (List.mem_finRange i)

theorem nodup_order (M : Fin m → κ) : (order M).Nodup :=
  (perm_order M).nodup_iff.2 (List.nodup_finRange m)

/-- The order is strictly increasing in `(Mᵢ, i)`, hence increasing in `Mᵢ`. -/
theorem pairwise_order (M : Fin m → κ) :
    (order M).Pairwise fun i j => toLex (M i, i) < toLex (M j, j) := by
  let r : Fin m → Fin m → Prop := fun i j => toLex (M i, i) ≤ toLex (M j, j)
  have : Std.Total r := ⟨fun a b => le_total _ _⟩
  have : IsTrans (Fin m) r := ⟨fun _ _ _ => le_trans⟩
  have h := List.pairwise_insertionSort r (List.finRange m)
  refine (h.and (nodup_order M)).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle fun heq => hne ?_
  simpa using congrArg (fun p => (ofLex p).2) heq

theorem pairwise_order_le (M : Fin m → κ) : (order M).Pairwise fun i j => M i ≤ M j :=
  (pairwise_order M).imp fun h => (Prod.Lex.toLex_le_toLex'.1 h.le).1

end Sorting

/-! ## Clearing denominators over `ℚ` -/

section Rational

variable {k m d : ℕ} {G : Matrix (Fin k) (Fin m) ℤ} {sel : Fin d → Fin m}

theorem cast_div_den_mul_num {q : ℚ} {n : ℕ} (h : q.den ∣ n) :
    ((((n / q.den : ℕ) : ℤ) * q.num : ℤ) : ℚ) = n * q := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.mul_div_cancel_left c q.den_pos]
  have := Rat.mul_den_eq_num q
  push_cast
  linear_combination (-(c : ℚ)) * this

theorem cast_mulVec (A : Matrix (Fin k) (Fin m) ℤ) (x : Fin m → ℤ) :
    (fun i => ((A *ᵥ x) i : ℚ)) = A.map (Int.cast : ℤ → ℚ) *ᵥ fun j => (x j : ℚ) := by
  funext i
  simp [mulVec, dotProduct]

namespace Recovery

variable (P : Recovery (G.map (Int.cast : ℤ → ℚ)) sel)

/-- A common denominator `D` of all entries of `U` and `C`. -/
def den : ℕ := (∏ i, ∏ j, (P.base i j).den) * ∏ i, ∏ t, (P.coef i t).den

theorem den_pos : 0 < P.den :=
  Nat.mul_pos (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (P.base i j).den_pos)
    (Finset.prod_pos fun i _ => Finset.prod_pos fun t _ => (P.coef i t).den_pos)

theorem base_den_dvd (i : Fin m) (j : Fin k) : (P.base i j).den ∣ P.den :=
  ((Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ j, (P.base i j).den) (Finset.mem_univ i))).trans
    (dvd_mul_right _ _)

theorem coef_den_dvd (i : Fin m) (t : Fin d) : (P.coef i t).den ∣ P.den :=
  ((Finset.dvd_prod_of_mem _ (Finset.mem_univ t)).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ t, (P.coef i t).den) (Finset.mem_univ i))).trans
    (dvd_mul_left _ _)

/-- The integer matrix `U' = D U`. -/
def baseNum : Matrix (Fin m) (Fin k) ℤ := fun i j =>
  ((P.den / (P.base i j).den : ℕ) : ℤ) * (P.base i j).num

/-- The integer matrix `C' = D C`. -/
def coefNum : Matrix (Fin m) (Fin d) ℤ := fun i t =>
  ((P.den / (P.coef i t).den : ℕ) : ℤ) * (P.coef i t).num

theorem map_baseNum : P.baseNum.map (Int.cast : ℤ → ℚ) = (P.den : ℚ) • P.base := by
  ext i j
  exact cast_div_den_mul_num (P.base_den_dvd i j)

theorem map_coefNum : P.coefNum.map (Int.cast : ℤ → ℚ) = (P.den : ℚ) • P.coef := by
  ext i t
  exact cast_div_den_mul_num (P.coef_den_dvd i t)

/-- The affine box with output `(U' g + C' y) / D` and side lengths `w`. -/
def affineBox (g : Fin k → ℤ) (w : Fin d → ℕ) (hw : ∀ t, 0 < w t) : AffineBox m where
  dim := d
  width := w
  width_pos := hw
  den := P.den
  den_pos := P.den_pos
  offset := P.baseNum *ᵥ g
  linear := P.coefNum

variable {P}

/-- The numerators of the affine box are `D (U g + C y)`. -/
theorem cast_numer_affineBox {g : Fin k → ℤ} {w : Fin d → ℕ} {hw : ∀ t, 0 < w t}
    (y : Fin d → ℕ) (i : Fin m) :
    ((P.affineBox g w hw).numer y i : ℚ) =
      P.den * P.point (fun j => (g j : ℚ)) (fun t => (y t : ℚ)) i := by
  have h1 := congrFun (cast_mulVec P.baseNum g) i
  have h2 := congrFun (cast_mulVec P.coefNum fun t => (y t : ℤ)) i
  change (((P.baseNum *ᵥ g + P.coefNum *ᵥ fun t => (y t : ℤ)) i : ℤ) : ℚ) = _
  rw [Pi.add_apply, Int.cast_add, h1, h2, map_baseNum, map_coefNum, smul_mulVec, smul_mulVec]
  simp only [point, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Int.cast_natCast]

/-- The recovered rational point of the affine box is `U g + C y`. -/
theorem recover_affineBox {g : Fin k → ℤ} {w : Fin d → ℕ} {hw : ∀ t, 0 < w t}
    (y : Fin d → ℕ) :
    (P.affineBox g w hw).recover y = P.point (fun j => (g j : ℚ)) (fun t => (y t : ℚ)) := by
  funext i
  have hD : (P.den : ℚ) ≠ 0 := by exact_mod_cast P.den_pos.ne'
  simp only [AffineBox.recover, cast_numer_affineBox]
  change (P.den : ℚ) * _ / (P.den : ℚ) = _
  field_simp

theorem cast_out_affineBox {g : Fin k → ℤ} {w : Fin d → ℕ} {hw : ∀ t, 0 < w t}
    {y : Fin d → ℕ} (hy : (P.affineBox g w hw).test y = true) (i : Fin m) :
    (((P.affineBox g w hw).out y i : ℕ) : ℚ) =
      P.point (fun j => (g j : ℚ)) (fun t => (y t : ℚ)) i := by
  rw [AffineBox.out_eq_recover _ hy, recover_affineBox]

/-- On tuples passing the test, the output determines the tuple: `out y ∘ sel = y`. -/
theorem out_affineBox_comp {g : Fin k → ℤ} {w : Fin d → ℕ} {hw : ∀ t, 0 < w t}
    (hg : ∃ x : Fin m → ℚ, G.map (Int.cast : ℤ → ℚ) *ᵥ x = fun j => (g j : ℚ))
    {y : Fin d → ℕ} (hy : (P.affineBox g w hw).test y = true) :
    (P.affineBox g w hw).out y ∘ sel = y := by
  funext t
  have h := cast_out_affineBox hy (sel t)
  have h2 := congrFun (P.point_comp hg fun t => (y t : ℚ)) t
  simp only [Function.comp_apply] at h2 ⊢
  exact_mod_cast h.trans h2

/-- Injectivity of the output map on valid tuples, needed by `Box.Represents`. -/
theorem injOn_affineBox {g : Fin k → ℤ} {w : Fin d → ℕ} {hw : ∀ t, 0 < w t} :
    Set.InjOn (P.affineBox g w hw).toBox.out ↑(P.affineBox g w hw).toBox.validTuples := by
  intro y hy y' hy' h
  have hy := ((Box.mem_validTuples).1 hy).2
  have hy' := ((Box.mem_validTuples).1 hy').2
  have hq : (fun t => (y t : ℚ)) = fun t => (y' t : ℚ) := by
    apply P.point_injective (fun j => (g j : ℚ))
    funext i
    have e := congrArg (fun x : Fin m → ℕ => (x i : ℚ)) h
    exact (cast_out_affineBox hy i).symm.trans (e.trans (cast_out_affineBox hy' i))
  funext t
  exact_mod_cast congrFun hq t

/-- The outputs of the valid tuples are exactly the nonnegative integer solutions of `G x = g`
whose free coordinates lie in the box. -/
theorem image_affineBox {g : Fin k → ℤ} {w : Fin d → ℕ} {hw : ∀ t, 0 < w t}
    (hg : ∃ x : Fin m → ℚ, G.map (Int.cast : ℤ → ℚ) *ᵥ x = fun j => (g j : ℚ)) :
    (P.affineBox g w hw).toBox.image =
      {x : Fin m → ℕ | G *ᵥ (fun i => (x i : ℤ)) = g ∧ ∀ t, x (sel t) < w t} := by
  ext x
  rw [Box.mem_image]
  constructor
  · rintro ⟨y, ⟨hyt, hy⟩, rfl⟩
    have hy : (P.affineBox g w hw).test y = true := hy
    have hyt : ∀ t, y t < w t := Box.mem_tuples.1 hyt
    show G *ᵥ (fun i => ((P.affineBox g w hw).out y i : ℤ)) = g ∧
      ∀ t, (P.affineBox g w hw).out y (sel t) < w t
    refine ⟨?_, fun t => ?_⟩
    · funext j
      have h1 := congrFun (cast_mulVec G fun i => ((P.affineBox g w hw).out y i : ℤ)) j
      have h2 : (fun i => (((P.affineBox g w hw).out y i : ℤ) : ℚ)) =
          P.point (fun j => (g j : ℚ)) (fun t => (y t : ℚ)) := by
        funext i; exact_mod_cast cast_out_affineBox hy i
      rw [h2, P.mulVec_point hg] at h1
      beta_reduce at h1
      exact_mod_cast h1
    · have := congrFun (out_affineBox_comp hg hy) t
      simp only [Function.comp_apply] at this
      rw [this]
      exact hyt t
  · rintro ⟨hx, hxw⟩
    have hxq : G.map (Int.cast : ℤ → ℚ) *ᵥ (fun i => (x i : ℚ)) = fun j => (g j : ℚ) := by
      have := cast_mulVec G fun i => (x i : ℤ)
      simp only [Int.cast_natCast] at this
      rw [← this, hx]
    have hpt := P.eq_point (fun i => (x i : ℚ))
    rw [hxq] at hpt
    have hnum : ∀ i, (P.affineBox g w hw).numer (x ∘ sel) i = P.den * x i := by
      intro i
      have := cast_numer_affineBox (P := P) (g := g) (w := w) (hw := hw) (x ∘ sel) i
      rw [show (fun t => ((x ∘ sel) t : ℚ)) = (fun i => (x i : ℚ)) ∘ sel from rfl,
        ← congrFun hpt i] at this
      exact_mod_cast this
    have htest : (P.affineBox g w hw).test (x ∘ sel) = true := by
      refine decide_eq_true fun i => ⟨⟨x i, hnum i⟩, ?_⟩
      rw [hnum i]
      positivity
    refine ⟨x ∘ sel, ⟨Box.mem_tuples.2 fun t => hxw t, htest⟩, ?_⟩
    funext i
    change ((P.affineBox g w hw).numer (x ∘ sel) i / P.den).toNat = x i
    rw [hnum i, Int.mul_ediv_cancel_left _ (by exact_mod_cast P.den_pos.ne'), Int.toNat_natCast]

end Recovery

end Rational

/-! ## One bound for all orders -/

section Bound

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {k m : ℕ}

open Classical in
/-- The coefficient matrix of the selection along `l`, `0` if `l` misses an index. -/
noncomputable def coefOf (G : Matrix (Fin k) (Fin m) K) (l : List (Fin m)) :
    Matrix (Fin m) (Fin (select G l).length) K :=
  if hl : ∀ i, i ∈ l then (recovery G hl).coef else 0

/-- The coefficients of the recovery maps of all orders of the indices are bounded by a constant
that depends on `G` only: there are finitely many orders and `C` is unique for each. -/
theorem exists_coef_bound (G : Matrix (Fin k) (Fin m) K) :
    ∃ B : K, ∀ l : List (Fin m), l.Perm (List.finRange m) →
      ∀ P : Recovery G (select G l).get, ∀ i t, |P.coef i t| ≤ B := by
  refine ⟨((List.finRange m).permutations.map fun l => ∑ i, ∑ t, |coefOf G l i t|).sum,
    fun l hl P i t => ?_⟩
  have hall : ∀ i, i ∈ l := fun i => hl.symm.subset (List.mem_finRange i)
  have hP : P.coef = coefOf G l := by
    rw [coefOf, dite_eq_left hall]; exact P.coef_eq _
  rw [hP]
  calc |coefOf G l i t| ≤ ∑ t, |coefOf G l i t| :=
        Finset.single_le_sum (f := fun t => |coefOf G l i t|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ t)
    _ ≤ ∑ i, ∑ t, |coefOf G l i t| :=
        Finset.single_le_sum (f := fun i => ∑ t, |coefOf G l i t|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    _ ≤ _ := List.single_le_sum
        (fun _ hx => by
          obtain ⟨l', _, rfl⟩ := List.mem_map.1 hx
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        _ (List.mem_map.2 ⟨l, List.mem_permutations.2 hl, rfl⟩)

end Bound

/-! ## Boundary examples -/

section Examples

/-- No coordinates: the order and the selection are empty. -/
example (G : Matrix (Fin 2) (Fin 0) ℚ) : select G (order (![] : Fin 0 → ℕ)) = [] := by
  rw [List.eq_nil_of_length_eq_zero (l := order (![] : Fin 0 → ℕ)) (by simp [order])]
  rfl

/-- Every coordinate fixed (`x = g`): the kernel is trivial and nothing is selected. -/
example : select (1 : Matrix (Fin 2) (Fin 2) ℚ) [0, 1] = [] :=
  select_eq_nil (by decide) (by ext v; simp)

/-- No equations: every coordinate is selected, in the given order. -/
example (G : Matrix (Fin 0) (Fin 3) ℚ) : select G [2, 0, 1] = [2, 0, 1] :=
  select_eq_self (by decide) (by decide) (by
    ext v
    simp only [Submodule.mem_top, iff_true, mem_kernel]
    exact Subsingleton.elim _ _)

/-- `x₀ = c` on two coordinates: `λ₀ = 0` is skipped although it comes first (empty sum). -/
example : select !![(1 : ℚ), 0] [0, 1] = [1] := by
  have h0 : coordFun !![(1 : ℚ), 0] 0 = 0 := by
    ext v
    have := congrFun ((mem_kernel _).1 v.2) 0
    simpa [mulVec, dotProduct] using this
  have h1 : coordFun !![(1 : ℚ), 0] 1 ∉ span ℚ (coordFun !![(1 : ℚ), 0] '' {j | j ∈ []}) := by
    have hv : (![0, 1] : Fin 2 → ℚ) ∈ kernel !![(1 : ℚ), 0] := by
      rw [mem_kernel]; ext i; fin_cases i; simp [mulVec, dotProduct]
    intro h
    have := apply_eq_zero_of_mem_span h (v := ⟨_, hv⟩) (by simp)
    simp at this
  have e0 : step !![(1 : ℚ), 0] [] 0 = [] := step_of_mem (by simp [h0])
  have e1 : step !![(1 : ℚ), 0] [] 1 = [1] := step_of_notMem h1
  simp only [select, List.foldl_cons, List.foldl_nil, e0, e1]

/-- The strip `x₁ + x₂ + x₃ = N`, `x₃ + x₄ = s` of the paper, coordinates numbered from `0`. -/
def stripG : Matrix (Fin 2) (Fin 4) ℚ := !![1, 1, 1, 0; 0, 0, 1, 1]

/-- Its maxima for `N = 5`, `s = 2`. -/
def stripM : Fin 4 → ℕ := ![5, 5, 2, 2]

theorem mem_kernel_stripG {v : Fin 4 → ℚ} :
    v ∈ kernel stripG ↔ v 0 + v 1 + v 2 = 0 ∧ v 2 + v 3 = 0 := by
  rw [mem_kernel]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [stripG, mulVec, dotProduct, Fin.sum_univ_four] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i <;> simp [stripG, mulVec, dotProduct, Fin.sum_univ_four] <;> linarith

/-- The scan considers the indices `3, 4, 1, 2` of the paper (`2, 3, 0, 1` here). -/
theorem order_stripM : order stripM = [2, 3, 0, 1] := by
  simp [order, stripM, List.finRange_succ, Prod.Lex.toLex_le_toLex]

/-- It keeps `x₃` and `x₁`, skips `x₄` (same direction as `x₃`) and `x₂` (determined). -/
theorem select_strip : select stripG (order stripM) = [2, 0] := by
  have va : (![0, -1, 1, -1] : Fin 4 → ℚ) ∈ kernel stripG := by
    rw [mem_kernel_stripG]; norm_num
  have vb : (![1, -1, 0, 0] : Fin 4 → ℚ) ∈ kernel stripG := by
    rw [mem_kernel_stripG]; norm_num
  have s2 : {j : Fin 4 | j ∈ [2]} = {2} := by ext; simp
  have e2 : step stripG [] 2 = [2] := by
    rw [step_of_notMem]
    · rfl
    intro h
    have := apply_eq_zero_of_mem_span h (v := ⟨_, va⟩) (by simp)
    simp at this
  have e3 : step stripG [2] 3 = [2] := by
    rw [step_of_mem]
    rw [s2, Set.image_singleton, mem_span_singleton]
    refine ⟨-1, LinearMap.ext fun v => ?_⟩
    have := (mem_kernel_stripG.1 v.2).2
    simp only [LinearMap.smul_apply, coordFun_apply, smul_eq_mul]
    linarith
  have e0 : step stripG [2] 0 = [2, 0] := by
    rw [step_of_notMem]
    · rfl
    rw [s2, Set.image_singleton, mem_span_singleton]
    rintro ⟨a, ha⟩
    have := LinearMap.congr_fun ha ⟨_, vb⟩
    simp at this
  have e1 : step stripG [2, 0] 1 = [2, 0] := by
    rw [step_of_mem]
    rw [show {j : Fin 4 | j ∈ [2, 0]} = {2, 0} by ext; simp, Set.image_insert_eq,
      Set.image_singleton, mem_span_pair]
    refine ⟨-1, -1, LinearMap.ext fun v => ?_⟩
    have := (mem_kernel_stripG.1 v.2).1
    simp only [LinearMap.add_apply, LinearMap.smul_apply, coordFun_apply, smul_eq_mul]
    linarith
  rw [order_stripM]
  simp only [select, List.foldl_cons, List.foldl_nil, e2, e3, e0, e1]

/-- In the recovery of the strip, the large variable `x₁` does not enter the formula for the small
variable `x₄`. -/
example (t : Fin (select stripG (order stripM)).length)
    (ht : (select stripG (order stripM)).get t = 0) :
    (recovery stripG (mem_order stripM)).coef 3 t = 0 := by
  by_contra h
  have := coef_ne_zero_le stripM (mem_order stripM) (pairwise_order_le stripM) _ h
  rw [ht] at this
  simp [stripM] at this

end Examples

end Order

end LinearFiber
