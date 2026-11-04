/-
# Classical control of quantum systems, and acceptance

A register for a finite classical type `X` is the quantum system with basis `X`.

* **Preparing** `x` is the channel `M ↦ M • |x⟩⟨x|` — conjugation by `|x⟩`.
* **Looking and branching** is the *pinching sum*: measure the register, and run the branch its
  value selects, `case f g = Σₓ gₓ ∘ Πₓ ∘ f`, where `Πₓ` keeps the block of the register at `x`.
  Each term is completely positive but not trace-preserving; the sum is both. It is not a
  coproduct — copairing through a measurement is not unique — and the core never asks for one.
* **Acceptance** is the diagonal entry at `true` of the verdict's state.
-/
import ACQuantum.Model

open CategoryTheory MonoidalCategory MatrixMap Matrix Kronecker
open scoped ComplexOrder

noncomputable section

namespace ACQuantum

namespace QSys

/-- The system whose basis is `X`: a register for `X`. -/
abbrev sys (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] : QSys :=
  of X inferInstance inferInstance inferInstance

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

/-! ## Preparing a value -/

/-- `|x⟩`, as a matrix from the one-point system. -/
def ket (x : X) : Matrix X PUnit ℂ := single x PUnit.unit 1

/-- Prepare the register holding `x`. -/
def prepare (x : X) : CPTPMap PUnit X where
  toLinearMap := MatrixMap.conj (ket x)
  cp := MatrixMap.conj_isCompletelyPositive _
  TP M := by
    simp [MatrixMap.conj, ket, Matrix.trace]

omit [Nonempty X] in
theorem prepare_map (x : X) (M : Matrix PUnit PUnit ℂ) :
    (prepare x).map M = single x x (M PUnit.unit PUnit.unit) := by
  show ket x * M * (ket x).conjTranspose = _
  ext i j
  simp only [ket, Matrix.mul_apply, single_apply]
  by_cases hi : x = i <;> by_cases hj : x = j
  · subst hi; subst hj; simp
  · subst hi; simp [hj]
  · simp [hi]
  · simp [hi]

/-! ## Looking and branching -/

/-- Keep the block of the register at `x`, between a left and a right context. -/
def select {L R : Type} (x : X) : MatrixMap (L × (X × R)) (L × R) ℂ :=
  MatrixMap.submatrix ℂ fun p => (p.1, (x, p.2))

omit [Fintype X] [Nonempty X] in
/-- Keeping the block at `x` of a matrix unit: the unit itself if its register entries are `x`. -/
theorem select_single {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (x : X) (a a' : L) (y y' : X) (b b' : R) :
    select (L := L) (R := R) x (single (a, (y, b)) (a', (y', b')) 1) =
      if y = x ∧ y' = x then single (a, b) (a', b') 1 else 0 := by
  ext ⟨a₀, b₀⟩ ⟨a₀', b₀'⟩
  simp only [select, submatrix_mm_apply, Matrix.submatrix_apply, single_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

omit [Nonempty X] in
/-- **`select` is natural** in the contexts. -/
theorem select_natural {L L' R R' : Type} [Fintype L] [Fintype R] [Fintype L'] [Fintype R']
    [DecidableEq L] [DecidableEq R] [DecidableEq L'] [DecidableEq R'] (x : X)
    (l : MatrixMap L L' ℂ) (r : MatrixMap R R' ℂ) :
    select x ∘ₗ (l ⊗ₖₘ (MatrixMap.id X ℂ ⊗ₖₘ r)) = (l ⊗ₖₘ r) ∘ₗ select x := by
  refine mm_ext fun i j => ?_
  obtain ⟨a, y, b⟩ := i
  obtain ⟨a', y', b'⟩ := j
  rw [LinearMap.comp_apply, LinearMap.comp_apply, select_single]
  rw [single_pair, single_pair, kron_map_of_kron_state, kron_map_of_kron_state]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [single_pair, kron_map_of_kron_state]
    ext ⟨a₀, b₀⟩ ⟨a₀', b₀'⟩
    simp [select, kroneckerMap_apply]
  · ext ⟨a₀, b₀⟩ ⟨a₀', b₀'⟩
    simp only [select, submatrix_mm_apply, Matrix.submatrix_apply, kroneckerMap_apply,
      MatrixMap.id, LinearMap.id_apply, single_apply, map_zero, Matrix.zero_apply]
    by_cases hy : y = x <;> simp_all

omit [Nonempty X] in
/-- A bystander on the left of `select` is a relabelling away. -/
theorem id_kron_select {E L R : Type} [Fintype E] [Fintype L] [Fintype R] [DecidableEq E]
    [DecidableEq L] [DecidableEq R] (x : X) :
    MatrixMap.id E ℂ ⊗ₖₘ select (L := L) (R := R) x =
      MatrixMap.submatrix ℂ (Equiv.prodAssoc E L R).symm ∘ₗ select (L := E × L) (R := R) x ∘ₗ
        MatrixMap.submatrix ℂ (Equiv.prodAssoc E L (X × R)) := by
  simp only [select, MatrixMap.id_kron_submatrix, MatrixMap.submatrix_comp]
  rfl

omit [Nonempty X] in
/-- A bystander on the right of `select` is a relabelling away. -/
theorem select_kron_id {E L R : Type} [Fintype E] [Fintype L] [Fintype R] [DecidableEq E]
    [DecidableEq L] [DecidableEq R] (x : X) :
    select (L := L) (R := R) x ⊗ₖₘ MatrixMap.id E ℂ =
      MatrixMap.submatrix ℂ (Equiv.prodAssoc L R E) ∘ₗ select (L := L) (R := R × E) x ∘ₗ
        (MatrixMap.id L ℂ ⊗ₖₘ MatrixMap.submatrix ℂ (Equiv.prodAssoc X R E).symm) ∘ₗ
          MatrixMap.submatrix ℂ (Equiv.prodAssoc L (X × R) E).symm := by
  simp only [select, MatrixMap.id_kron_submatrix, MatrixMap.submatrix_kron_id,
    MatrixMap.submatrix_comp]
  rfl

omit [Nonempty X] in
/-- A register just prepared holding `x` is found holding `x`. -/
theorem select_prepare {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (x y : X) :
    select (L := L) (R := R) y ∘ₗ (MatrixMap.id L ℂ ⊗ₖₘ
      (((prepare x).map ⊗ₖₘ MatrixMap.id R ℂ) ∘ₗ MatrixMap.submatrix ℂ (Equiv.punitProd R))) =
      if y = x then MatrixMap.id (L × R) ℂ else 0 := by
  refine mm_ext fun i j => ?_
  obtain ⟨a, b⟩ := i
  obtain ⟨a', b'⟩ := j
  rw [LinearMap.comp_apply, single_pair, kron_map_of_kron_state, LinearMap.comp_apply,
    submatrix_mm_apply, submatrix_single_equiv]
  erw [single_pair (PUnit.unit : PUnit) PUnit.unit b b']
  rw [kron_map_of_kron_state, prepare_map]
  ext ⟨a₀, b₀⟩ ⟨a₀', b₀'⟩
  by_cases h : y = x
  · subst h
    simp [select, kroneckerMap_apply, single_apply, MatrixMap.id]
  · simp only [select, submatrix_mm_apply, Matrix.submatrix_apply, kroneckerMap_apply,
      single_apply, MatrixMap.id, LinearMap.id_apply, h, ite_false]
    split_ifs <;> simp_all

variable {A L R D : QSys}

/-- The pinching sum, as a matrix map. -/
noncomputable def caseMap (f : A ⟶ L ⊗ (sys X ⊗ R)) (g : X → (L ⊗ R ⟶ D)) : MatrixMap A D ℂ :=
  ∑ x, mm (g x) ∘ₗ (select x ∘ₗ mm f)

omit [DecidableEq X] [Nonempty X] in
/-- Summing over the register's values recovers the whole trace. -/
theorem trace_sum_select (N : Matrix (L × (X × R)) (L × (X × R)) ℂ) :
    ∑ x : X, (select (L := L) (R := R) x N).trace = N.trace := by
  simp only [select, submatrix_mm_apply, Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]

/-- **The pinching sum is a channel.** -/
noncomputable def case (f : A ⟶ L ⊗ (sys X ⊗ R)) (g : X → (L ⊗ R ⟶ D)) : A ⟶ D where
  toLinearMap := caseMap f g
  cp := MatrixMap.IsCompletelyPositive.finset_sum fun x =>
    ((CPTPMap.cp (f : CPTPMap _ _)).comp (MatrixMap.IsCompletelyPositive.submatrix _)).comp
      (CPTPMap.cp (g x : CPTPMap _ _))
  TP M := by
    have hg : ∀ x (N : Matrix (L ⊗ R : QSys) (L ⊗ R : QSys) ℂ), (mm (g x) N).trace = N.trace :=
      fun x N => (CPTPMap.IsTracePreserving (g x : CPTPMap _ _)) N
    have hf : (mm f M).trace = M.trace := (CPTPMap.IsTracePreserving (f : CPTPMap _ _)) M
    show (caseMap f g M).trace = M.trace
    unfold caseMap
    rw [LinearMap.sum_apply, Matrix.trace_sum]
    simp only [LinearMap.comp_apply, hg]
    rw [← hf]
    exact trace_sum_select _

/-- A sum commutes with a tensor factor. -/
theorem kron_sum_right {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq C] {ι : Type} (s : Finset ι) (M : MatrixMap A B ℂ)
    (N : ι → MatrixMap C D ℂ) : M ⊗ₖₘ (∑ i ∈ s, N i) = ∑ i ∈ s, M ⊗ₖₘ N i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MatrixMap.kron_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, MatrixMap.kron_add, ih]

theorem kron_sum_left {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq C] {ι : Type} (s : Finset ι) (M : ι → MatrixMap A B ℂ)
    (N : MatrixMap C D ℂ) : (∑ i ∈ s, M i) ⊗ₖₘ N = ∑ i ∈ s, M i ⊗ₖₘ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MatrixMap.zero_kron]
  | insert a s ha ih => simp [Finset.sum_insert ha, MatrixMap.add_kron, ih]

@[simp] theorem mm_case (f : A ⟶ L ⊗ (sys X ⊗ R)) (g : X → (L ⊗ R ⟶ D)) :
    mm (case f g) = caseMap f g := rfl

set_option maxRecDepth 4000 in
/-- **Every finite nonempty type is a register**: prepare by `prepare`, look and branch by the
pinching sum. -/
theorem id_kron_comp {E P Q R : Type} [Fintype E] [Fintype P] [Fintype Q] [Fintype R]
    [DecidableEq E] [DecidableEq P] [DecidableEq Q] (a : MatrixMap P Q ℂ) (b : MatrixMap Q R ℂ) :
    MatrixMap.id E ℂ ⊗ₖₘ (b ∘ₗ a) = (MatrixMap.id E ℂ ⊗ₖₘ b) ∘ₗ (MatrixMap.id E ℂ ⊗ₖₘ a) := by
  rw [← MatrixMap.kron_comp_distrib]; rfl

theorem comp_kron_id {E P Q R : Type} [Fintype E] [Fintype P] [Fintype Q] [Fintype R]
    [DecidableEq E] [DecidableEq P] [DecidableEq Q] (a : MatrixMap P Q ℂ) (b : MatrixMap Q R ℂ) :
    (b ∘ₗ a) ⊗ₖₘ MatrixMap.id E ℂ = (b ⊗ₖₘ MatrixMap.id E ℂ) ∘ₗ (a ⊗ₖₘ MatrixMap.id E ℂ) := by
  rw [← MatrixMap.kron_comp_distrib]; rfl

set_option maxRecDepth 4000 in
/-- **Every finite nonempty type is a register**: prepare by `prepare`, look and branch by the
pinching sum. -/
@[instance_reducible] def regOf (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] : AC.Register QSys X where
  obj := sys X
  point x := prepare x
  case f g := case f g
  case_point x g := hom_ext (by
    show caseMap _ g = mm (g x)
    simp only [caseMap, mm_whiskerLeft, mm_comp, mm_whiskerRight, mm_leftUnitor_inv]
    erw [Finset.sum_congr rfl fun y _ => congrArg (mm (g y) ∘ₗ ·) (select_prepare x y)]
    rw [Finset.sum_eq_single x (fun y _ hy => by rw [ite_eq_right hy]; exact LinearMap.comp_zero _)
      (by simp), ite_eq_left rfl]
    rfl)
  comp_case k f g := hom_ext (by
    refine LinearMap.ext fun M => ?_
    simp [caseMap, LinearMap.sum_apply])
  case_comp f g h := hom_ext (by
    refine LinearMap.ext fun M => ?_
    simp only [mm_comp, mm_case, caseMap, LinearMap.comp_apply, LinearMap.coe_sum,
      Finset.sum_apply, map_sum])
  case_context f l r g := hom_ext (by
    show caseMap _ g = caseMap f _
    simp only [caseMap, mm_comp, mm_tensorHom, mm_whiskerLeft]
    refine Finset.sum_congr rfl fun x _ => LinearMap.ext fun M => ?_
    have := LinearMap.congr_fun (select_natural x (mm l) (mm r)) (mm f M)
    simp only [LinearMap.comp_apply] at this ⊢
    erw [LinearMap.comp_apply, this])
  whiskerLeft_case E f g := hom_ext (by
    show mm (E ◁ case f g) = caseMap _ _
    simp only [mm_whiskerLeft, mm_case, caseMap, kron_sum_right, mm_comp, mm_associator_hom,
      mm_associator_inv]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [id_kron_comp, id_kron_comp, id_kron_select]
    simp only [LinearMap.comp_assoc]
    rfl)
  case_whiskerRight E f g := hom_ext (by
    show mm (case f g ▷ E) = caseMap _ _
    simp only [mm_whiskerRight, mm_case, caseMap, kron_sum_left, mm_comp, mm_associator_hom,
      mm_associator_inv, mm_whiskerLeft]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [comp_kron_id, comp_kron_id, select_kron_id]
    simp only [LinearMap.comp_assoc]
    rfl)

/-- **Looking at a register on a matrix unit**: the branch for its value, and nothing if the two
sides of the unit disagree about it. -/
theorem mm_case_leftUnitor (g : X → (𝟙_ QSys ⊗ R ⟶ D)) (x x' : X)
    (a a' : R.carrier) :
    mm (case (X := X) (L := 𝟙_ QSys) (R := R) (λ_ (sys X ⊗ R)).inv g)
        (single (x, a) (x', a') (1 : ℂ)) =
      if x = x' then mm (g x) (single (PUnit.unit, a) (PUnit.unit, a') (1 : ℂ)) else 0 := by
  show caseMap _ g _ = _
  simp only [caseMap, LinearMap.sum_apply, LinearMap.comp_apply, mm_leftUnitor_inv,
    submatrix_mm_apply]
  have e : ∀ d, select (L := (𝟙_ QSys).carrier) (R := R.carrier) d
      ((single (x, a) (x', a') (1 : ℂ)).submatrix (Equiv.punitProd (sys X ⊗ R).carrier)
        (Equiv.punitProd (sys X ⊗ R).carrier)) =
      if x = d ∧ x' = d then single (PUnit.unit, a) (PUnit.unit, a') (1 : ℂ) else 0 := by
    intro d
    rw [submatrix_single_equiv]
    exact select_single (L := (𝟙_ QSys).carrier) d PUnit.unit PUnit.unit x x' a a'
  simp only [e]
  by_cases hxx : x = x'
  · subst hxx
    simp only [and_self, ↓reduceIte]
    rw [Finset.sum_eq_single x]
    · simp
    · intro d _ hd
      simp [Ne.symm hd]
    · simp
  · have : ∀ d, ¬(x = d ∧ x' = d) := fun d h => hxx (h.1.trans h.2.symm)
    simp [this, hxx]

/-- **The** register instance of the model, for every finite nonempty type. Its basis data comes from
`Finite`, so that the register `ACLang.Classical` names and the one generated code finds are the
same term. -/
noncomputable instance (X : Type) [Finite X] [Nonempty X] : AC.Register QSys X :=
  letI := Fintype.ofFinite X
  letI := Classical.decEq X
  regOf X

section reading

attribute [local instance] Fintype.ofFinite
open scoped Classical

/-- The model's register prepares as `prepare`: the reading `simp` uses to reach matrices. -/
@[simp] theorem register_point (X : Type) [Finite X] [Nonempty X] (x : X) :
    (AC.Register.point x : 𝟙_ QSys ⟶ AC.reg QSys X) = prepare x := rfl

/-- The model's register looks and branches as the pinching sum. -/
@[simp] theorem register_case (X : Type) [Finite X] [Nonempty X] {A L R D : QSys}
    (f : A ⟶ L ⊗ (AC.reg QSys X ⊗ R)) (g : X → (L ⊗ R ⟶ D)) :
    AC.Register.case f g = case f g := rfl

end reading

/-! ## Acceptance -/

/-- The state a verdict prepares. -/
def verdictState (p : 𝟙_ QSys ⟶ AC.reg QSys Bool) : MState (AC.reg QSys Bool) :=
  DFunLike.coe (F := CPTPMap (𝟙_ QSys) (AC.reg QSys Bool) ℂ) p default

/-- **Acceptance**: the diagonal entry at `true` of the verdict's state — the probability that
measuring the verdict gives `true`. -/
instance : AC.Accept QSys where
  prob p := ((verdictState p).m true true).re
  prob_nonneg p := (Complex.nonneg_iff.1 ((verdictState p).psd.diag_nonneg)).1
  prob_le_one p := by
    have ht := (verdictState p).tr'
    have hf := (Complex.nonneg_iff.1 ((verdictState p).psd.diag_nonneg (i := false))).1
    have e : (Finset.univ : Finset (AC.reg QSys Bool)) = {true, false} := by
      ext x; cases x <;> simp
    rw [Matrix.trace, e, Finset.sum_pair (by simp)] at ht
    have := congrArg Complex.re ht
    simp only [Matrix.diag_apply, Complex.add_re, Complex.one_re] at this
    linarith

/-- **The quantum model**: finite systems and channels, with classical control by pinching. -/
instance : AC.Model QSys where

end QSys

end ACQuantum

end
