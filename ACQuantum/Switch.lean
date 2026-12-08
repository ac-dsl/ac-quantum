/-
# Adaptive-to-single-shot reduction lemmas (`dist_le_of_bad_switch`, `dist_le_of_phase_switch`)

Two reusable bridges from adaptive quantum distinguishers (`AC.dist D W₁ W₂`) to single-step /
single-shot state bounds, for resources on `S = AC.reg QSys X ⊗ Q` whose classical register `X`
stays pinched (`pinX`):

1. **`dist_le_of_bad_switch`** (supermartingale bad-event bound): if `step₁` and `step₂` agree on
   `¬ Bad x` and `V : X → ℝ` is a nonnegative supermartingale with `Bad x → 1 ≤ V x` and initial
   expectation `≤ ε`, then `AC.dist D W₁ W₂ ≤ ε`. Immune to repeated calls after `Bad` holds.
2. **`dist_le_of_phase_switch`** (one-shot irreversible switch): if `step₁` and `step₂` agree on
   `Switched x` (which is irreversible) and on all `(i, x)` except a single switching port `i₀`
   when `Triggered x` (which always enters `Switched`), then ANY adaptive distinguisher's advantage
   reduces to a SINGLE sub-normalized pre-switch state `τ` on `(E ⊗ P.In i₀) ⊗ S` supported on
   `Triggered` (collected across all adaptive branches and call sites via direct sum `Σ`).
-/
import ACQuantum.ReleaseGap
import ACQuantum.Entropy

open CategoryTheory MonoidalCategory
open scoped Matrix Kronecker ComplexOrder

noncomputable section

namespace ACQuantum.QSys

/-! ## Classical register pinching and block injection on `S = reg X ⊗ Q` -/

/-- Pinch the classical register `X` of `AC.reg QSys X ⊗ Q`. -/
def pinX (X : Type) [Finite X] [Nonempty X] (Q : QSys) :
    AC.reg QSys X ⊗ Q ⟶ AC.reg QSys X ⊗ Q :=
  AC.Register.case (L := 𝟙_ QSys) (R := Q) (λ_ (AC.reg QSys X ⊗ Q)).inv
    (fun x => (λ_ Q).hom ≫ (λ_ Q).inv ≫ (AC.Register.point x ▷ Q))

/-- Prepare classical state `x : X` in front of `Q`: `Q ⟶ reg X ⊗ Q`. -/
abbrev atState {X : Type} [Finite X] [Nonempty X] (x : X) (Q : QSys) : Q ⟶ AC.reg QSys X ⊗ Q :=
  (λ_ Q).inv ≫ (AC.Register.point x ▷ Q)

/-- Extract the `(x, x)` block of a matrix on `A ⊗ (reg X ⊗ Q)`. -/
def blk {X : Type} [Finite X] [Nonempty X] {A Q : QSys} (x : X) :
    MatrixMap (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ Q : QSys) ℂ :=
  MatrixMap.submatrix ℂ fun p => (p.1, (x, p.2))

/-- Inject a block `M` on `A ⊗ Q` into the `(x, x)` diagonal block of `A ⊗ (reg X ⊗ Q)`. -/
def injectLM {X : Type} [Finite X] [Nonempty X] {A Q : QSys} (x : X) :
    MatrixMap (A ⊗ Q : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ where
  toFun M i j := if i.2.1 = x ∧ j.2.1 = x then M (i.1, i.2.2) (j.1, j.2.2) else 0
  map_add' M₁ M₂ := by
    ext ⟨a, y, q⟩ ⟨a', y', q'⟩
    show (if y = x ∧ y' = x then M₁ (a, q) (a', q') + M₂ (a, q) (a', q') else 0) =
      (if y = x ∧ y' = x then M₁ (a, q) (a', q') else 0) +
      (if y = x ∧ y' = x then M₂ (a, q) (a', q') else 0)
    split_ifs <;> simp
  map_smul' c M := by
    ext ⟨a, y, q⟩ ⟨a', y', q'⟩
    show (if y = x ∧ y' = x then c * M (a, q) (a', q') else 0) =
      c * (if y = x ∧ y' = x then M (a, q) (a', q') else 0)
    split_ifs <;> simp

/-- Inject a block `M` on `A ⊗ Q` into the `(x, x)` diagonal block of `A ⊗ (reg X ⊗ Q)`. -/
abbrev inject {X : Type} [Finite X] [Nonempty X] {A Q : QSys} (x : X)
    (M : Matrix (A ⊗ Q : QSys) (A ⊗ Q : QSys) ℂ) :
    Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ :=
  injectLM x M

theorem injectLM_apply {X : Type} [Finite X] [Nonempty X] {A Q : QSys} (x : X)
    (M : Matrix (A ⊗ Q : QSys) (A ⊗ Q : QSys) ℂ) (i j) :
    injectLM x M i j = if i.2.1 = x ∧ j.2.1 = x then M (i.1, i.2.2) (j.1, j.2.2) else 0 := rfl

variable {X : Type} [Finite X] [Nonempty X] {Q : QSys}

theorem kron_id_id (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    MatrixMap.kron (MatrixMap.id A ℂ) (MatrixMap.id B ℂ) = MatrixMap.id (A × B) ℂ := by
  refine mm_ext fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => ?_
  rw [single_pair, MatrixMap.kron_map_of_kron_state]
  simp [MatrixMap.id]

theorem kron_id_submatrix {L A B : Type} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (g : B → A) :
    MatrixMap.kron (MatrixMap.id L ℂ) (MatrixMap.submatrix ℂ g) =
      MatrixMap.submatrix ℂ (fun p : L × B => (p.1, g p.2)) := by
  refine mm_ext fun ⟨l₁, a₁⟩ ⟨l₂, a₂⟩ => ?_
  rw [single_pair, MatrixMap.kron_map_of_kron_state]
  ext ⟨l, b⟩ ⟨l', b'⟩
  simp only [MatrixMap.id, LinearMap.id_apply, MatrixMap.submatrix, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]

theorem inject_eq_mm_atState {A : QSys} (x : X) (M : Matrix (A ⊗ Q : QSys) (A ⊗ Q : QSys) ℂ) :
    inject x M = mm (A ◁ atState x Q) M := by
  have h1 : mm (atState x Q) =
      MatrixMap.kron (QSys.prepare (X := AC.reg QSys X) x).map (MatrixMap.id Q ℂ) ∘ₗ
        MatrixMap.submatrix ℂ (Equiv.punitProd Q) := by
    refine mm_ext fun i j => ?_
    simp only [atState, mm_comp, mm_whiskerRight, mm_leftUnitor_inv, LinearMap.comp_apply]
    rfl
  have hlin : mm (A ◁ atState x Q) = injectLM (X := X) (A := A) (Q := Q) x := by
    rw [mm_whiskerLeft, h1]
    refine mm_ext fun ⟨a₁, q₁⟩ ⟨a₂, q₂⟩ => ?_
    rw [single_pair, MatrixMap.kron_map_of_kron_state]
    simp only [MatrixMap.id, LinearMap.id_apply, LinearMap.comp_apply, MatrixMap.submatrix,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hsub : (Matrix.single q₁ q₂ (1 : ℂ)).submatrix (Equiv.punitProd Q) (Equiv.punitProd Q) =
        (Matrix.single PUnit.unit PUnit.unit (1 : ℂ) : Matrix PUnit PUnit ℂ) ⊗ₖ
          Matrix.single q₁ q₂ (1 : ℂ) := by
      ext ⟨⟨⟩, b⟩ ⟨⟨⟩, b'⟩; simp [Matrix.kroneckerMap_apply, Matrix.single_apply]
    rw [hsub, MatrixMap.kron_map_of_kron_state]
    erw [@prepare_map (AC.reg QSys X) (AC.reg QSys X).fintype (AC.reg QSys X).decEq x
      (Matrix.single PUnit.unit PUnit.unit (1 : ℂ))]
    ext ⟨a₀, y₀, q₀⟩ ⟨a₀', y₀', q₀'⟩
    rw [injectLM_apply]
    simp only [Matrix.kroneckerMap_apply, Matrix.single_apply]
    by_cases hy : y₀ = x ∧ y₀' = x
    · obtain ⟨rfl, rfl⟩ := hy
      by_cases ha : a₁ = a₀ ∧ a₂ = a₀' <;> by_cases hq : q₁ = q₀ ∧ q₂ = q₀' <;> simp [ha, hq]
    · simp only [hy, ite_false]
      by_cases h1 : x = y₀ ∧ x = y₀'
      · exact absurd ⟨h1.1.symm, h1.2.symm⟩ hy
      · simp [h1]
  exact (congrArg (fun f => f M) hlin).symm

theorem mm_pinX_eq {A : QSys} (σ : Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys)
    (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ) :
    mm (A ◁ pinX X Q) σ = ∑ x : AC.reg QSys X, inject x (blk (A := A) (Q := Q) x σ) := by
  let _ := (AC.reg QSys X).fintype
  let _ := (AC.reg QSys X).decEq
  have h1 : A ◁ pinX X Q = AC.Register.case (L := A) (R := Q) (𝟙 (A ⊗ (AC.reg QSys X ⊗ Q)))
      (fun x => A ◁ atState x Q) := by
    unfold pinX
    rw [AC.Register.whiskerLeft_case]
    have hcase : ∀ (f : A ⊗ (AC.reg QSys X ⊗ Q) ⟶ (A ⊗ 𝟙_ QSys) ⊗ (AC.reg QSys X ⊗ Q))
        (g : X → ((A ⊗ 𝟙_ QSys) ⊗ Q ⟶ A ⊗ (AC.reg QSys X ⊗ Q))),
        f = ((ρ_ A).inv ▷ (AC.reg QSys X ⊗ Q)) →
        (∀ x, g x = ((ρ_ A).hom ▷ Q) ≫ (A ◁ atState x Q)) →
        AC.Register.case f g = AC.Register.case (L := A) (R := Q)
          (𝟙 (A ⊗ (AC.reg QSys X ⊗ Q))) (fun x => A ◁ atState x Q) := by
      intro f g hf' hg'
      subst hf'
      have hge : g = fun x => ((ρ_ A).hom ▷ Q) ≫ (A ◁ atState x Q) := funext hg'
      rw [hge]
      have hctx := AC.Register.case_context (L := A) (R := Q) (L' := A ⊗ 𝟙_ QSys) (R' := Q)
        (𝟙 (A ⊗ (AC.reg QSys X ⊗ Q))) (ρ_ A).inv (𝟙 Q)
        (fun x => ((ρ_ A).hom ▷ Q) ≫ (A ◁ atState x Q))
      simp only [Category.id_comp, tensorHom_id, MonoidalCategory.whiskerLeft_id,
        ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight] at hctx
      exact hctx
    refine hcase _ _ (by monoidal) fun x => ?_
    simp only [Iso.hom_inv_id_assoc, atState, MonoidalCategory.whiskerLeft_comp]
    monoidal
  rw [h1, register_case]
  show caseMap (𝟙 (A ⊗ (AC.reg QSys X ⊗ Q))) (fun x => A ◁ atState x Q) σ = _
  simp only [caseMap, LinearMap.sum_apply, LinearMap.comp_apply, mm_id, MatrixMap.id,
    LinearMap.id_apply, inject_eq_mm_atState]
  have hsel : ∀ x : AC.reg QSys X, select x σ = blk (A := A) (Q := Q) x σ := fun x => by
    ext ⟨a, q⟩ ⟨a', q'⟩; rfl
  refine Finset.sum_congr rfl fun x _ => by rw [hsel x]

attribute [irreducible] pinX

theorem blk_inject_self {A : QSys} (x : X) (M : Matrix (A ⊗ Q : QSys) (A ⊗ Q : QSys) ℂ) :
    blk (A := A) (Q := Q) x (inject x M) = M := by
  ext ⟨a, q⟩ ⟨a', q'⟩
  simp [blk, MatrixMap.submatrix, injectLM_apply]

theorem blk_inject_ne {A : QSys} {x y : X} (h : y ≠ x) (M : Matrix (A ⊗ Q : QSys) (A ⊗ Q : QSys) ℂ) :
    blk (A := A) (Q := Q) y (inject x M) = 0 := by
  ext ⟨a, q⟩ ⟨a', q'⟩
  simp [blk, MatrixMap.submatrix, injectLM_apply, h]

theorem mm_posSemidef {A B : QSys} (f : A ⟶ B) {M : Matrix A A ℂ} (hM : M.PosSemidef) :
    (mm f M).PosSemidef := by
  let HM : HermitianMat A ℂ := ⟨M, hM.isHermitian⟩
  have h0 : (0 : HermitianMat A ℂ) ≤ HM := HermitianMat.zero_le_iff.mpr hM
  have hcp : (0 : HermitianMat B ℂ) ≤ (f : CPTPMap A B ℂ).toPTPMap.toPMap.toHPMap HM :=
    (f : CPTPMap A B ℂ).toPTPMap.pos_Hermitian h0
  exact HermitianMat.zero_le_iff.mp hcp

theorem inject_posSemidef {A : QSys} (x : X) {M : Matrix (A ⊗ Q : QSys) (A ⊗ Q : QSys) ℂ}
    (hM : M.PosSemidef) : (inject (X := X) (A := A) (Q := Q) x M).PosSemidef := by
  rw [inject_eq_mm_atState]
  exact mm_posSemidef _ hM

theorem blk_posSemidef {A : QSys} (x : X)
    {σ : Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ}
    (hσ : σ.PosSemidef) : (blk (A := A) (Q := Q) x σ).PosSemidef :=
  hσ.submatrix _

theorem trace_inject {A : QSys} (x : X) (M : Matrix (A ⊗ Q : QSys) (A ⊗ Q : QSys) ℂ) :
    (inject (X := X) (A := A) (Q := Q) x M).trace = M.trace := by
  rw [inject_eq_mm_atState]
  exact (A ◁ atState x Q : CPTPMap _ _ ℂ).TP M

theorem blk_mm_whiskerRight {A A' : QSys} (f : A ⟶ A') (x : X)
    (σ : Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ) :
    blk (A := A') (Q := Q) x (mm (f ▷ (AC.reg QSys X ⊗ Q)) σ) =
      mm (f ▷ Q) (blk (A := A) (Q := Q) x σ) := by
  let _ := (AC.reg QSys X).fintype
  let _ := (AC.reg QSys X).decEq
  have h1 : mm (f ▷ (AC.reg QSys X ⊗ Q)) =
      MatrixMap.kron (mm f) (MatrixMap.kron (MatrixMap.id (AC.reg QSys X) ℂ) (MatrixMap.id Q ℂ)) := by
    rw [mm_whiskerRight, kron_id_id]
  have hsel := select_natural (X := AC.reg QSys X) (L := A) (L' := A') (R := Q) (R' := Q)
    x (mm f) (MatrixMap.id Q ℂ)
  have h2 := congrArg (fun g => g σ) hsel
  simp only [LinearMap.comp_apply] at h2
  rw [h1]
  exact h2.trans (by rw [← mm_whiskerRight]; rfl)

theorem trace_blk_mm_whiskerRight {A A' : QSys} (f : A ⟶ A') (x : X)
    (σ : Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ) :
    (blk (A := A') (Q := Q) x (mm (f ▷ (AC.reg QSys X ⊗ Q)) σ)).trace =
      (blk (A := A) (Q := Q) x σ).trace := by
  rw [blk_mm_whiskerRight]
  exact (f ▷ Q : CPTPMap _ _ ℂ).TP _

theorem blk_branchMM_eq {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {A L R : QSys} (f : A ⟶ L ⊗ (sys Y ⊗ R)) (x : X) (y : Y)
    (σ : Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ) :
    blk (A := L ⊗ R) (Q := Q) x (branchMM (S := AC.reg QSys X ⊗ Q) f y σ) =
      mm (α_ L R Q).inv (select (L := L) (R := (R ⊗ Q : QSys)) y
        (mm ((α_ L (sys Y ⊗ R) Q).hom ≫ (L ◁ (α_ (sys Y) R Q).hom))
          (mm (f ▷ Q) (blk (A := A) (Q := Q) x σ)))) := by
  rw [← blk_mm_whiskerRight f x σ]
  simp only [branchMM, LinearMap.comp_apply, mm_comp, mm_whiskerLeft, mm_associator_hom,
    mm_associator_inv, kron_id_submatrix]
  ext ⟨⟨l, r⟩, q⟩ ⟨⟨l', r'⟩, q'⟩
  simp [blk, select, MatrixMap.submatrix]

theorem sum_trace_blk_branchMM {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {A L R : QSys} (f : A ⟶ L ⊗ (sys Y ⊗ R)) (x : X)
    (σ : Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ) :
    ∑ y : Y, (blk (A := L ⊗ R) (Q := Q) x (branchMM (S := AC.reg QSys X ⊗ Q) f y σ)).trace =
      (blk (A := A) (Q := Q) x σ).trace := by
  have hbr : ∀ y : Y,
      (blk (A := L ⊗ R) (Q := Q) x (branchMM (S := AC.reg QSys X ⊗ Q) f y σ)).trace =
        (select (L := L) (R := (R ⊗ Q : QSys)) y
          (mm ((α_ L (sys Y ⊗ R) Q).hom ≫ (L ◁ (α_ (sys Y) R Q).hom))
            (mm (f ▷ Q) (blk (A := A) (Q := Q) x σ)))).trace := fun y => by
    rw [blk_branchMM_eq]
    exact ((α_ L R Q).inv : CPTPMap _ _ ℂ).TP _
  simp_rw [hbr]
  have hsum : ∀ (N : Matrix ((L ⊗ (sys Y ⊗ R)) ⊗ Q : QSys) ((L ⊗ (sys Y ⊗ R)) ⊗ Q : QSys) ℂ),
      ∑ y : Y, (select (L := L) (R := (R ⊗ Q : QSys)) y
        (mm ((α_ L (sys Y ⊗ R) Q).hom ≫ (L ◁ (α_ (sys Y) R Q).hom)) N)).trace = N.trace := by
    intro N
    set M := mm ((α_ L (sys Y ⊗ R) Q).hom ≫ (L ◁ (α_ (sys Y) R Q).hom)) N
    have h1 : ∑ y : Y, (select (L := L) (R := (R ⊗ Q : QSys)) y M).trace = M.trace := by
      simp only [Matrix.trace, Matrix.diag, select, MatrixMap.submatrix, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.submatrix_apply]
      have hL : ∑ y : Y, ∑ p : L.carrier × (R ⊗ Q : QSys).carrier, M (p.1, y, p.2) (p.1, y, p.2) =
          ∑ l : L, ∑ y : Y, ∑ rq : (R ⊗ Q : QSys), M (l, y, rq) (l, y, rq) := by
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
      have hR : ∑ p : L.carrier × (Y × (R ⊗ Q : QSys).carrier), M p p =
          ∑ l : L, ∑ y : Y, ∑ rq : (R ⊗ Q : QSys), M (l, y, rq) (l, y, rq) := by
        simp_rw [Fintype.sum_prod_type]
      exact hL.trans hR.symm
    rw [h1]
    exact (((α_ L (sys Y ⊗ R) Q).hom ≫ (L ◁ (α_ (sys Y) R Q).hom)) : CPTPMap _ _ ℂ).TP N
  rw [hsum]
  exact (f ▷ Q : CPTPMap _ _ ℂ).TP _

theorem branchMM_posSemidef {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {A L R S : QSys} (f : A ⟶ L ⊗ (sys Y ⊗ R))
    {σ : Matrix (A ⊗ S : QSys) (A ⊗ S : QSys) ℂ} (hσ : σ.PosSemidef) (y : Y) :
    (branchMM (S := S) f y σ).PosSemidef := by
  simp only [branchMM, LinearMap.comp_apply]
  exact mm_posSemidef _ ((mm_posSemidef _ hσ).submatrix _)

theorem branchMM_pinX {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {A L R : QSys} (f : A ⟶ L ⊗ (sys Y ⊗ R))
    {σ : Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ}
    (hpin : mm (A ◁ pinX X Q) σ = σ) (y : Y) :
    mm ((L ⊗ R) ◁ pinX X Q) (branchMM (S := AC.reg QSys X ⊗ Q) f y σ) =
      branchMM (S := AC.reg QSys X ⊗ Q) f y σ := by
  rw [branchMM_whiskerLeft, hpin]

theorem stepMM_pinX {P : AC.Interface QSys}
    (step : ∀ i, P.In i ⊗ (AC.reg QSys X ⊗ Q) ⟶ P.Out i ⊗ (AC.reg QSys X ⊗ Q))
    (hpin_step : ∀ i, step i ≫ (P.Out i ◁ pinX X Q) = (P.In i ◁ pinX X Q) ≫ step i)
    (i : P.Port) (A : QSys)
    {σ : Matrix ((A ⊗ P.In i) ⊗ (AC.reg QSys X ⊗ Q) : QSys) ((A ⊗ P.In i) ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ}
    (hpin : mm ((A ⊗ P.In i) ◁ pinX X Q) σ = σ) :
    mm ((A ⊗ P.Out i) ◁ pinX X Q) (stepMM step i A σ) = stepMM step i A σ := by
  have e : ((α_ A (P.In i) _).hom ≫ (A ◁ step i) ≫ (α_ A (P.Out i) _).inv) ≫ ((A ⊗ P.Out i) ◁ pinX X Q) =
      ((A ⊗ P.In i) ◁ pinX X Q) ≫ (α_ A (P.In i) _).hom ≫ (A ◁ step i) ≫ (α_ A (P.Out i) _).inv := by
    simp only [Category.assoc, ← associator_inv_naturality_right]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hpin_step, MonoidalCategory.whiskerLeft_comp_assoc,
      associator_naturality_right_assoc]
  rw [stepMM, ← LinearMap.comp_apply, ← mm_comp, e, mm_comp, LinearMap.comp_apply, hpin]

theorem stepMM_inject_eq {P : AC.Interface QSys}
    (step : ∀ i, P.In i ⊗ (AC.reg QSys X ⊗ Q) ⟶ P.Out i ⊗ (AC.reg QSys X ⊗ Q))
    (i : P.Port) (A : QSys) (x : X)
    (M : Matrix ((A ⊗ P.In i) ⊗ Q : QSys) ((A ⊗ P.In i) ⊗ Q : QSys) ℂ) :
    stepMM step i A (inject x M) =
      mm ((α_ A (P.In i) Q).hom ≫ (A ◁ ((P.In i ◁ atState x Q) ≫ step i)) ≫
        (α_ A (P.Out i) (AC.reg QSys X ⊗ Q)).inv) M := by
  rw [inject_eq_mm_atState, stepMM, ← LinearMap.comp_apply, ← mm_comp]
  congr 1
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, associator_naturality_right_assoc]

theorem sum_trace_blk_eq_trace {A : QSys}
    (σ : Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ) :
    ∑ x : AC.reg QSys X, (blk (A := A) (Q := Q) x σ).trace = σ.trace := by
  simp only [Matrix.trace, Matrix.diag, blk, MatrixMap.submatrix, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.submatrix_apply]
  have hL : ∑ x : (AC.reg QSys X).carrier, ∑ p : A.carrier × Q.carrier, σ (p.1, x, p.2) (p.1, x, p.2) =
      ∑ a : A.carrier, ∑ x : (AC.reg QSys X).carrier, ∑ q : Q.carrier, σ (a, x, q) (a, x, q) := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have hR : ∑ p : A.carrier × ((AC.reg QSys X).carrier × Q.carrier), σ p p =
      ∑ a : A.carrier, ∑ x : (AC.reg QSys X).carrier, ∑ q : Q.carrier, σ (a, x, q) (a, x, q) := by
    simp_rw [Fintype.sum_prod_type]
  exact hL.trans hR.symm

theorem mm_run_case_branch {P : AC.Interface QSys} {S : QSys}
    (init : 𝟙_ QSys ⟶ S) (step : ∀ i, P.In i ⊗ S ⟶ P.Out i ⊗ S)
    {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {A L Rc D : QSys} (I : AC.Register QSys Y) (f : A ⟶ L ⊗ I.obj ⊗ Rc)
    (G : A ⟶ L ⊗ (sys Y ⊗ Rc)) (hG : G = f ≫ I.transfer (regOf Y) L Rc)
    (k : Y → AC.Prog P (L ⊗ Rc) D) (σ : Matrix (A ⊗ S : QSys) (A ⊗ S : QSys) ℂ) :
    mm (AC.run ⟨S, init, step⟩ (AC.Prog.case Y L Rc f k)) σ =
      ∑ y : Y, mm (AC.run ⟨S, init, step⟩ (k y))
        (branchMM (S := S) G y σ) := by
  subst hG
  rw [AC.run_case_eq_transfer ⟨S, init, step⟩ I (regOf Y), mm_regOf_case]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mm_comp, LinearMap.comp_apply]
  apply congrArg (mm (AC.run ⟨S, init, step⟩ (k y)))
  simp only [branchMM, LinearMap.comp_apply]
  apply congrArg (mm (α_ L Rc S).inv)
  apply congrArg (select y)
  apply congrArg (fun g => mm g σ)
  rfl

theorem mm_run_call_stepMM {P : AC.Interface QSys} {S : QSys}
    (init : 𝟙_ QSys ⟶ S) (step : ∀ i, P.In i ⊗ S ⟶ P.Out i ⊗ S)
    {A D W : QSys} (i : P.Port) (pre : A ⟶ W ⊗ P.In i)
    (k : AC.Prog P (W ⊗ P.Out i) D) (σ : Matrix (A ⊗ S : QSys) (A ⊗ S : QSys) ℂ) :
    mm (AC.run ⟨S, init, step⟩ (.call i W pre k)) σ =
      mm (AC.run ⟨S, init, step⟩ k) (stepMM step i W (mm (pre ▷ S) σ)) := by
  rw [mm_run_call]

/-! ## Theorem 1: Supermartingale bad-event bound (`dist_le_of_bad_switch`) -/

/-- Expected value of a real-valued potential `V : X → ℝ` on `A ⊗ (reg X ⊗ Q)`. -/
def expectV {A : QSys} (V : X → ℝ)
    (σ : Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ) : ℝ :=
  ∑ x : AC.reg QSys X, V x * (blk (A := A) (Q := Q) x σ).trace.re

theorem trace_re_nonneg {A : QSys} {M : Matrix A A ℂ} (hM : M.PosSemidef) : 0 ≤ M.trace.re := by
  let HM : HermitianMat A ℂ := ⟨M, hM.isHermitian⟩
  have h : 0 ≤ HM.trace := HermitianMat.trace_nonneg (HermitianMat.zero_le_iff.mpr hM)
  rwa [HermitianMat.trace_eq_re_trace] at h

theorem traceNorm_of_posSemidef {A : QSys} {M : Matrix A A ℂ} (hM : M.PosSemidef) :
    M.traceNorm = M.trace.re := by
  let HM : HermitianMat A ℂ := ⟨M, hM.isHermitian⟩
  have h := traceNorm_of_nonneg (A := HM) (HermitianMat.zero_le_iff.mpr hM)
  rwa [HermitianMat.trace_eq_re_trace] at h

theorem filter_inject_pinX {A : QSys} (P : X → Prop) [DecidablePred P]
    (σ : Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ) :
    mm (A ◁ pinX X Q)
        (∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter P, inject x (blk (A := A) (Q := Q) x σ)) =
      ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter P, inject x (blk (A := A) (Q := Q) x σ) := by
  rw [mm_pinX_eq]
  symm
  conv_lhs => rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  by_cases hx : P x
  · simp only [hx, ite_true]
    congr 1
    rw [Finset.sum_eq_single x (fun y _ hy => blk_inject_ne (Ne.symm hy) _) (by simp [hx]),
      blk_inject_self]
  · simp only [hx, ite_false]
    have h0 : (∑ y ∈ (Finset.univ : Finset (AC.reg QSys X)).filter P,
        blk (A := A) (Q := Q) x (inject y (blk (A := A) (Q := Q) y σ))) = 0 :=
      Finset.sum_eq_zero fun y hy =>
        blk_inject_ne (fun h : x = y => hx (h.symm ▸ (Finset.mem_filter.mp hy).2)) _
    rw [h0]
    exact (injectLM (A := A) (Q := Q) x).map_zero.symm

theorem filter_inject_posSemidef {A : QSys} (P : X → Prop) [DecidablePred P]
    {σ : Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ}
    (hσ : σ.PosSemidef) :
    (∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter P,
      inject x (blk (A := A) (Q := Q) x σ)).PosSemidef := by
  exact Finset.sum_induction _ (fun M : Matrix _ _ ℂ => M.PosSemidef) (fun _ _ ha hb => ha.add hb)
    Matrix.PosSemidef.zero fun x _ => inject_posSemidef x (blk_posSemidef x hσ)

/-- Induction step for `dist_le_of_bad_switch`. -/
theorem run_sub_traceNorm_le_bad_switch {P : AC.Interface QSys}
    (init : 𝟙_ QSys ⟶ AC.reg QSys X ⊗ Q)
    (step₁ step₂ : ∀ i, P.In i ⊗ (AC.reg QSys X ⊗ Q) ⟶ P.Out i ⊗ (AC.reg QSys X ⊗ Q))
    (Bad : X → Prop) [DecidablePred Bad] (V : X → ℝ)
    (hV_nn : ∀ x, 0 ≤ V x)
    (hV_bad : ∀ x, Bad x → 1 ≤ V x)
    (hpin_step₂ : ∀ i, step₂ i ≫ (P.Out i ◁ pinX X Q) = (P.In i ◁ pinX X Q) ≫ step₂ i)
    (hagree : ∀ i x, ¬ Bad x →
      (P.In i ◁ atState x Q) ≫ step₁ i = (P.In i ◁ atState x Q) ≫ step₂ i)
    (hV_step : ∀ i x (A : QSys) (M : Matrix ((A ⊗ P.In i) ⊗ Q : QSys) ((A ⊗ P.In i) ⊗ Q : QSys) ℂ),
      ¬ Bad x → M.PosSemidef →
      expectV V (stepMM step₂ i A (inject x M)) ≤ V x * M.trace.re)
    {A D : QSys} (p : AC.Prog P A D) :
    ∀ (σ : Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ),
      σ.PosSemidef → mm (A ◁ pinX X Q) σ = σ →
      (mm (AC.run ⟨_, init, step₁⟩ p) σ - mm (AC.run ⟨_, init, step₂⟩ p) σ).traceNorm ≤
        2 * expectV V σ := by
  let _ := (AC.reg QSys X).fintype
  induction p with
  | ret f =>
    intro σ hσ _
    simp only [AC.run, sub_self, Matrix.traceNorm_zero]
    have hnn : 0 ≤ expectV V σ :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hV_nn x) (trace_re_nonneg (blk_posSemidef x hσ))
    linarith
  | @case A D Y I L Rc f k ih =>
    intro σ hσ hpin
    rcases isEmpty_or_nonempty Y with hY | hY
    · have e : AC.run ⟨_, init, step₁⟩ (@AC.Prog.case _ _ _ _ _ _ Y I L Rc f k) =
          AC.run ⟨_, init, step₂⟩ (@AC.Prog.case _ _ _ _ _ _ Y I L Rc f k) := by
        rw [AC.run, AC.run]; congr 1; funext y; exact isEmptyElim y
      rw [e, sub_self, Matrix.traceNorm_zero]
      have hnn : 0 ≤ expectV V σ :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hV_nn x) (trace_re_nonneg (blk_posSemidef x hσ))
      linarith
    · have := finite_of_register I
      let _ := Fintype.ofFinite Y
      let _ := Classical.decEq Y
      let G : A ⟶ L ⊗ (sys Y ⊗ Rc) := f ≫ I.transfer (regOf Y) L Rc
      rw [mm_run_case_branch init step₁ I f G rfl k σ, mm_run_case_branch init step₂ I f G rfl k σ,
        ← Finset.sum_sub_distrib]
      refine (traceNorm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun y : Y => 2 * expectV V (branchMM (S := AC.reg QSys X ⊗ Q) G y σ))
          fun y _ => ?_).trans (le_of_eq ?_))
      · exact ih y (branchMM (S := AC.reg QSys X ⊗ Q) G y σ)
          (branchMM_posSemidef G hσ y) (by rw [branchMM_whiskerLeft, hpin])
      · rw [← Finset.mul_sum]
        congr 1
        unfold expectV
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, ← Complex.re_sum, sum_trace_blk_branchMM]
  | call i W pre k ih =>
    intro σ hσ hpin
    set σ' := mm (pre ▷ (AC.reg QSys X ⊗ Q)) σ
    have hσ' : σ'.PosSemidef := mm_posSemidef _ hσ
    have hpin' : mm ((W ⊗ P.In i) ◁ pinX X Q) σ' = σ' := by
      dsimp only [σ']
      rw [← LinearMap.comp_apply, ← mm_comp, ← whisker_exchange, mm_comp, LinearMap.comp_apply, hpin]
    have hexp' : expectV V σ' = expectV V σ := by
      unfold expectV
      refine Finset.sum_congr rfl fun x _ => by
        exact congrArg (fun z : ℂ => V x * z.re) (trace_blk_mm_whiskerRight (X := X) pre x σ)
    set σ_good := ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter (fun x => ¬ Bad x),
      inject x (blk (A := W ⊗ P.In i) (Q := Q) x σ')
    set σ_bad := ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter (fun x => Bad x),
      inject x (blk (A := W ⊗ P.In i) (Q := Q) x σ')
    have hsplit : σ' = σ_good + σ_bad := by
      conv_lhs => rw [← hpin', mm_pinX_eq]
      symm
      rw [add_comm]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ Bad _
    have hgood_psd : σ_good.PosSemidef := filter_inject_posSemidef _ hσ'
    have hbad_psd : σ_bad.PosSemidef := filter_inject_posSemidef _ hσ'
    have hgood_pin : mm ((W ⊗ P.In i) ◁ pinX X Q) σ_good = σ_good := filter_inject_pinX _ σ'
    have hgood_eq : stepMM step₁ i W σ_good = stepMM step₂ i W σ_good := by
      simp only [σ_good, map_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [stepMM_inject_eq, stepMM_inject_eq, hagree i x (Finset.mem_filter.mp hx).2]
    have hih_good := ih (stepMM step₂ i W σ_good) (mm_posSemidef _ hgood_psd)
      (stepMM_pinX step₂ hpin_step₂ i W hgood_pin)
    have hexp_good : expectV V (stepMM step₂ i W σ_good) ≤
        ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter (fun x => ¬ Bad x),
          V x * (blk (A := W ⊗ P.In i) (Q := Q) x σ').trace.re := by
      simp only [σ_good, map_sum, expectV, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x hx => ?_
      exact hV_step i x W _ (Finset.mem_filter.mp hx).2 (blk_posSemidef x hσ')
    have hbad_bound : (mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₁ i W σ_bad) -
        mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_bad)).traceNorm ≤
        2 * ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter (fun x => Bad x),
          V x * (blk (A := W ⊗ P.In i) (Q := Q) x σ').trace.re := by
      have h1_psd : (mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₁ i W σ_bad)).PosSemidef :=
        mm_posSemidef (AC.run ⟨_, init, step₁⟩ k) (mm_posSemidef _ hbad_psd)
      have h2_psd : (mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_bad)).PosSemidef :=
        mm_posSemidef (AC.run ⟨_, init, step₂⟩ k) (mm_posSemidef _ hbad_psd)
      have htr1 : (mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₁ i W σ_bad)).trace = σ_bad.trace := by
        rw [(AC.run ⟨_, init, step₁⟩ k : CPTPMap _ _ ℂ).TP _,
          (((α_ W (P.In i) _).hom ≫ (W ◁ step₁ i) ≫ (α_ W (P.Out i) _).inv) : CPTPMap _ _ ℂ).TP _]
      have htr2 : (mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_bad)).trace = σ_bad.trace := by
        rw [(AC.run ⟨_, init, step₂⟩ k : CPTPMap _ _ ℂ).TP _,
          (((α_ W (P.In i) _).hom ≫ (W ◁ step₂ i) ≫ (α_ W (P.Out i) _).inv) : CPTPMap _ _ ℂ).TP _]
      rw [sub_eq_add_neg]
      refine (Matrix.traceNorm_add_le _ _).trans ?_
      rw [Matrix.traceNorm_neg, traceNorm_of_posSemidef h1_psd, traceNorm_of_posSemidef h2_psd,
        htr1, htr2]
      have htr_bad : σ_bad.trace.re =
          ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter (fun x => Bad x),
            (blk (A := W ⊗ P.In i) (Q := Q) x σ').trace.re := by
        simp only [σ_bad, Matrix.trace_sum, Complex.re_sum, trace_inject]
      rw [htr_bad]
      have hle : ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter (fun x => Bad x),
            (blk (A := W ⊗ P.In i) (Q := Q) x σ').trace.re ≤
          ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter (fun x => Bad x),
            V x * (blk (A := W ⊗ P.In i) (Q := Q) x σ').trace.re := by
        refine Finset.sum_le_sum fun x hx => ?_
        have htr_nn := trace_re_nonneg (blk_posSemidef x hσ')
        nlinarith [hV_bad x (Finset.mem_filter.mp hx).2]
      linarith
    rw [mm_run_call_stepMM init step₁ i pre k σ, mm_run_call_stepMM init step₂ i pre k σ]
    rw [show mm (pre ▷ (AC.reg QSys X ⊗ Q)) σ = σ' from rfl]
    rw [hsplit, map_add, map_add, map_add, map_add, hgood_eq]
    have hrearr :
        (mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₂ i W σ_good) +
          mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₁ i W σ_bad)) -
        (mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_good) +
          mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_bad)) =
        (mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₂ i W σ_good) -
          mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_good)) +
        (mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₁ i W σ_bad) -
          mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_bad)) := by abel
    rw [hrearr]
    refine (Matrix.traceNorm_add_le _ _).trans ?_
    have hsum_all : (∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter (fun x => ¬ Bad x),
          V x * (blk (A := W ⊗ P.In i) (Q := Q) x σ').trace.re) +
        (∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter (fun x => Bad x),
          V x * (blk (A := W ⊗ P.In i) (Q := Q) x σ').trace.re) = expectV V σ := by
      rw [← hexp', add_comm, Finset.sum_filter_add_sum_filter_not]; rfl
    linarith

/-- **Supermartingale bad-event security bound**: if `step₁` and `step₂` agree on `¬ Bad`, and `V` is a
nonnegative supermartingale with `Bad x → 1 ≤ V x` and initial expectation `≤ ε`, then
`AC.dist D W₁ W₂ ≤ ε` for every adaptive quantum distinguisher `D`. -/
theorem dist_le_of_bad_switch {P : AC.Interface QSys}
    {init : 𝟙_ QSys ⟶ AC.reg QSys X ⊗ Q}
    {step₁ step₂ : ∀ i, P.In i ⊗ (AC.reg QSys X ⊗ Q) ⟶ P.Out i ⊗ (AC.reg QSys X ⊗ Q)}
    {ε : ℝ} (Bad : X → Prop) [DecidablePred Bad] (V : X → ℝ)
    (hV_nn : ∀ x, 0 ≤ V x)
    (hV_bad : ∀ x, Bad x → 1 ≤ V x)
    (hpin_init : init ≫ pinX X Q = init)
    (hpin_step₂ : ∀ i, step₂ i ≫ (P.Out i ◁ pinX X Q) = (P.In i ◁ pinX X Q) ≫ step₂ i)
    (hagree : ∀ i x, ¬ Bad x →
      (P.In i ◁ atState x Q) ≫ step₁ i = (P.In i ◁ atState x Q) ≫ step₂ i)
    (hV_init : expectV V (mm (λ_ (AC.reg QSys X ⊗ Q)).inv (stateOf init).m) ≤ ε)
    (hV_step : ∀ i x (A : QSys) (M : Matrix ((A ⊗ P.In i) ⊗ Q : QSys) ((A ⊗ P.In i) ⊗ Q : QSys) ℂ),
      ¬ Bad x → M.PosSemidef →
      expectV V (stepMM step₂ i A (inject x M)) ≤ V x * M.trace.re)
    {W₁ W₂ : AC.Converter AC.Interface.empty P}
    (h₁ : W₁.toRes = ⟨_, init, step₁⟩) (h₂ : W₂.toRes = ⟨_, init, step₂⟩)
    (D : AC.Converter P AC.Interface.verdict) : AC.dist D W₁ W₂ ≤ ε := by
  set τD : 𝟙_ QSys ⟶ 𝟙_ QSys ⊗ D.State := (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ D.init)
  set q : 𝟙_ QSys ⟶ (𝟙_ QSys ⊗ D.State) ⊗ (AC.reg QSys X ⊗ Q) :=
    (λ_ (𝟙_ QSys)).inv ≫ (τD ⊗ₘ init)
  have hq : (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ init) ≫ (D.init ▷ _))) ≫
      (α_ (𝟙_ QSys) D.State _).inv = q := by
    simp only [q, τD, tensorHom_def']; monoidal
  have hobs : ∀ step, (AC.attach D ⟨_, init, step⟩).obs = AC.Accept.prob
      ((q ≫ AC.run ⟨_, init, step⟩ (D.answer ())) ≫ (α_ (AC.reg QSys Bool) D.State _).hom ≫
        (AC.reg QSys Bool ◁ AC.Affine.discard _) ≫ (ρ_ _).hom) := by
    intro step
    rw [← hq]
    simp only [AC.Resource.obs, AC.attach, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [AC.dist, AC.obs_comp, AC.obs_comp, h₁, h₂, hobs, hobs]
  refine (abs_prob_comp_sub_le _ _ _).trans ?_
  rw [stateOf_comp q (AC.run ⟨_, init, step₁⟩ _), stateOf_comp q (AC.run ⟨_, init, step₂⟩ _),
    CPTPMap.mat_coe_eq_apply_mat, CPTPMap.mat_coe_eq_apply_mat]
  have hq_psd : (stateOf q).m.PosSemidef := HermitianMat.zero_le_iff.mp (stateOf q).nonneg
  have hq_pin : mm ((𝟙_ QSys ⊗ D.State) ◁ pinX X Q) (stateOf q).m = (stateOf q).m := by
    rw [← CPTPMap.mat_coe_eq_apply_mat, ← stateOf_comp]
    congr 2
    simp only [q, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, hpin_init]
  have hq_eq : (stateOf q).m = mm (τD ▷ (AC.reg QSys X ⊗ Q)) (mm (λ_ (AC.reg QSys X ⊗ Q)).inv (stateOf init).m) := by
    rw [← stateOf_m_comp, ← stateOf_m_comp]
    congr 2
    simp only [q, tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]
  have hq_exp : expectV V (stateOf q).m ≤ ε := by
    rw [hq_eq]
    have hsame : expectV V (mm (τD ▷ (AC.reg QSys X ⊗ Q)) (mm (λ_ (AC.reg QSys X ⊗ Q)).inv (stateOf init).m)) =
        expectV V (mm (λ_ (AC.reg QSys X ⊗ Q)).inv (stateOf init).m) := by
      unfold expectV
      refine Finset.sum_congr rfl fun x _ =>
        congrArg (fun z : ℂ => V x * z.re) (trace_blk_mm_whiskerRight (X := X) τD x _)
    rw [hsame]; exact hV_init
  have hrun := run_sub_traceNorm_le_bad_switch init step₁ step₂ Bad V hV_nn hV_bad hpin_step₂
    hagree hV_step (D.answer ()) (stateOf q).m hq_psd hq_pin
  change (1 / 2 : ℝ) * (mm (AC.run ⟨_, init, step₁⟩ (D.answer ())) (stateOf q).m -
      mm (AC.run ⟨_, init, step₂⟩ (D.answer ())) (stateOf q).m).traceNorm ≤ ε
  linarith

/-! ## Theorem 2: One-shot irreversible switch (`dist_le_of_phase_switch`) -/

section PhaseSwitch

/-- Direct-sum quantum system `Σ i : ι, E i`. -/
abbrev sigmaSys {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (E : ι → QSys) : QSys where
  carrier := Σ i : ι, (E i).carrier
  fintype := Sigma.instFintype
  decEq := instDecidableEqSigma
  nonempty := ⟨⟨Classical.choice inferInstance, Classical.choice (E _).nonempty⟩⟩

/-- Block-diagonal embedding of a family of matrices `τ i` on `(E i ⊗ W)` into `(sigmaSys E ⊗ W)`. -/
def sigmaBlock {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (E : ι → QSys) {W : QSys}
    (τ : ∀ i, Matrix ((E i ⊗ W : QSys)) ((E i ⊗ W : QSys)) ℂ) :
    Matrix ((sigmaSys E ⊗ W : QSys)) ((sigmaSys E ⊗ W : QSys)) ℂ :=
  fun ⟨⟨i, e⟩, w⟩ ⟨⟨j, e'⟩, w'⟩ =>
    if h : i = j then τ i (e, w) (h ▸ e', w') else 0

private theorem sigma_prod_sum {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (E : ι → QSys) {W : QSys} {M : Type*} [AddCommMonoid M]
    (f : (sigmaSys E ⊗ W : QSys) → M) :
    (∑ p : (sigmaSys E ⊗ W : QSys), f p) =
      ∑ i : ι, ∑ e : (E i).carrier, ∑ w : W.carrier, f (⟨i, e⟩, w) := by
  have h1 : (∑ p : (sigmaSys E ⊗ W : QSys), f p) =
      ∑ p : (sigmaSys E).carrier, ∑ w : W.carrier, f (p, w) :=
    @Fintype.sum_prod_type _ _ _ (sigmaSys E).fintype W.fintype _ f
  rw [h1]
  exact Fintype.sum_sigma (fun p : (sigmaSys E).carrier => ∑ w : W.carrier, f (p, w))

private theorem prod_sum {A B : QSys} {M : Type*} [AddCommMonoid M]
    (f : (A ⊗ B : QSys) → M) :
    (∑ p : (A ⊗ B : QSys), f p) = ∑ a : A.carrier, ∑ b : B.carrier, f (a, b) :=
  Fintype.sum_prod_type f

theorem sigmaBlock_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (E : ι → QSys) {W : QSys}
    (τ : ∀ i, Matrix ((E i ⊗ W : QSys)) ((E i ⊗ W : QSys)) ℂ)
    (hτ : ∀ i, (τ i).PosSemidef) :
    (sigmaBlock E τ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext ⟨⟨i, e⟩, w⟩ ⟨⟨j, e'⟩, w'⟩
    simp only [Matrix.conjTranspose_apply, sigmaBlock]
    by_cases h : i = j
    · subst h
      simp only [dite_true]
      have hh := congrFun (congrFun (hτ i).isHermitian (e, w)) (e', w')
      simpa [Matrix.conjTranspose_apply] using hh
    · have h' : j ≠ i := Ne.symm h
      simp only [h, h', dite_false, star_zero]
  · change (0 : ℂ) ≤ ∑ p : (sigmaSys E ⊗ W : QSys), star (v p) *
      ∑ q : (sigmaSys E ⊗ W : QSys), sigmaBlock E τ p q * v q
    rw [sigma_prod_sum E]
    refine Finset.sum_nonneg fun i _ => ?_
    have hinner : ∑ e : (E i).carrier, ∑ w : W.carrier, star (v (⟨i, e⟩, w)) *
        ∑ p : (sigmaSys E ⊗ W : QSys), sigmaBlock E τ (⟨i, e⟩, w) p * v p =
        star (fun ew : (E i ⊗ W : QSys) => v (⟨i, ew.1⟩, ew.2)) ⬝ᵥ
          (τ i).mulVec (fun ew : (E i ⊗ W : QSys) => v (⟨i, ew.1⟩, ew.2)) := by
      change _ = ∑ p : (E i ⊗ W : QSys), star (v (⟨i, p.1⟩, p.2)) *
        ∑ q : (E i ⊗ W : QSys), τ i p q * v (⟨i, q.1⟩, q.2)
      rw [prod_sum (A := E i) (B := W)]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun w _ => ?_
      congr 1
      rw [sigma_prod_sum E, prod_sum (A := E i) (B := W)]
      rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun e' _ =>
        Finset.sum_eq_zero fun w' _ => by simp [sigmaBlock, Ne.symm hj]) (by simp)]
      refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun w' _ => by
        simp only [sigmaBlock, dite_true]
    rw [hinner]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hτ i)).2 _

theorem trace_sigmaBlock {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (E : ι → QSys) {W : QSys}
    (τ : ∀ i, Matrix ((E i ⊗ W : QSys)) ((E i ⊗ W : QSys)) ℂ) :
    (sigmaBlock E τ).trace = ∑ i : ι, (τ i).trace := by
  simp only [Matrix.trace, Matrix.diag]
  rw [sigma_prod_sum E]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prod_sum (A := E i) (B := W)]
  refine Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun w _ => by simp [sigmaBlock]

/-- Whiskering on `sigmaSys E` acts blockwise on `sigmaBlock E`. -/
theorem mm_whiskerLeft_sigmaBlock {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (E : ι → QSys) {W₁ W₂ : QSys} (f : W₁ ⟶ W₂)
    (τ : ∀ i, Matrix ((E i ⊗ W₁ : QSys)) ((E i ⊗ W₁ : QSys)) ℂ) :
    mm (sigmaSys E ◁ f) (sigmaBlock E τ) = sigmaBlock E (fun i => mm (E i ◁ f) (τ i)) := by
  rw [mm_whiskerLeft]
  have hunit : ∀ (i : ι) (e e' : E i) (w₁ w₁' : W₁),
      MatrixMap.kron (MatrixMap.id (sigmaSys E) ℂ) (mm f)
        (Matrix.single (⟨i, e⟩, w₁) (⟨i, e'⟩, w₁') (1 : ℂ)) =
      sigmaBlock E (fun j => if h : j = i then
        h ▸ mm (E i ◁ f) (Matrix.single (e, w₁) (e', w₁') (1 : ℂ)) else 0) := by
    intro i e e' w₁ w₁'
    rw [single_pair, MatrixMap.kron_map_of_kron_state]
    simp only [MatrixMap.id, LinearMap.id_apply]
    ext ⟨⟨j₁, a₁⟩, b₁⟩ ⟨⟨j₂, a₂⟩, b₂⟩
    simp only [sigmaBlock, Matrix.kroneckerMap_apply, Matrix.single_apply]
    by_cases hj : j₁ = j₂
    · subst hj; simp only [dite_true]
      by_cases hji : j₁ = i
      · subst hji; simp only [dite_true, Sigma.mk.injEq, heq_eq_eq, true_and]
        rw [mm_whiskerLeft, single_pair, MatrixMap.kron_map_of_kron_state]
        simp [MatrixMap.id, Matrix.kroneckerMap_apply, Matrix.single_apply]
      · simp [hji, Ne.symm hji]
    · simp only [hj, dite_false, mul_eq_zero, ite_eq_right_iff, one_ne_zero, Sigma.mk.injEq]
      left
      rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
      exact hj (h1.symm.trans h2)
  have hexp : sigmaBlock E τ =
      ∑ i : ι, ∑ e : E i, ∑ e' : E i, ∑ w₁ : W₁, ∑ w₁' : W₁,
        τ i (e, w₁) (e', w₁') • Matrix.single (⟨i, e⟩, w₁) (⟨i, e'⟩, w₁') (1 : ℂ) := by
    ext ⟨⟨j₁, a₁⟩, b₁⟩ ⟨⟨j₂, a₂⟩, b₂⟩
    simp only [sigmaBlock, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      Prod.mk.injEq, Sigma.mk.injEq]
    by_cases hj : j₁ = j₂
    · subst hj; simp only [dite_true]
      rw [Finset.sum_eq_single j₁ (fun i _ hi => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [hi]) (by simp)]
      rw [Finset.sum_eq_single a₁ (fun e _ he => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [he]) (by simp)]
      rw [Finset.sum_eq_single a₂ (fun e' _ he' => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [he']) (by simp)]
      rw [Finset.sum_eq_single b₁ (fun w₁ _ hw₁ => Finset.sum_eq_zero fun _ _ => by simp [hw₁]) (by simp)]
      rw [Finset.sum_eq_single b₂ (fun w₁' _ hw₁' => by simp [hw₁']) (by simp)]
      simp
    · simp only [hj, dite_false]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases h1 : i = j₁
      · subst h1; simp [hj]
      · simp [h1]
  rw [hexp, map_sum]
  simp_rw [map_sum, map_smul, hunit]
  ext ⟨⟨j₁, a₁⟩, b₁⟩ ⟨⟨j₂, a₂⟩, b₂⟩
  simp only [sigmaBlock, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hj : j₁ = j₂
  · subst hj; simp only [dite_true]
    rw [Finset.sum_eq_single j₁ (fun i _ hi => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hi]) (by simp)]
    simp only [dite_true]
    have hτj : τ j₁ = ∑ e : E j₁, ∑ e' : E j₁, ∑ w₁ : W₁, ∑ w₁' : W₁,
        τ j₁ (e, w₁) (e', w₁') • Matrix.single (e, w₁) (e', w₁') (1 : ℂ) := by
      ext ⟨u, v⟩ ⟨u', v'⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single u (fun e _ he => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [he]) (by simp)]
      rw [Finset.sum_eq_single u' (fun e' _ he' => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [he']) (by simp)]
      rw [Finset.sum_eq_single v (fun w₁ _ hw₁ => Finset.sum_eq_zero fun _ _ => by simp [hw₁]) (by simp)]
      rw [Finset.sum_eq_single v' (fun w₁' _ hw₁' => by simp [hw₁']) (by simp)]
      simp
    conv_rhs => rw [hτj, map_sum]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · simp only [hj, dite_false]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp

/-- Projection-and-dispatch CPTP map `sigmaSys E ⊗ W ⟶ D` running `post i : E i ⊗ W ⟶ D` on block `i`. -/
def sigmaDispatch {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (E : ι → QSys) {W D : QSys} (post : ∀ i, E i ⊗ W ⟶ D) :
    sigmaSys E ⊗ W ⟶ D where
  toLinearMap :=
    ∑ i : ι, mm (post i) ∘ₗ MatrixMap.submatrix ℂ (fun p : (E i ⊗ W : QSys) => (⟨i, p.1⟩, p.2))
  cp :=
    MatrixMap.IsCompletelyPositive.finset_sum fun i =>
      (MatrixMap.IsCompletelyPositive.submatrix _).comp (post i : CPTPMap _ _ ℂ).cp
  TP M := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, Matrix.trace_sum]
    have htp : ∀ i : ι, (mm (post i)
        (MatrixMap.submatrix ℂ (fun p : (E i ⊗ W : QSys) => (⟨i, p.1⟩, p.2)) M)).trace =
        (MatrixMap.submatrix ℂ (fun p : (E i ⊗ W : QSys) => (⟨i, p.1⟩, p.2)) M).trace := fun i =>
      (post i : CPTPMap _ _ ℂ).TP _
    simp_rw [htp]
    simp only [Matrix.trace, Matrix.diag, MatrixMap.submatrix, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.submatrix_apply]
    rw [sigma_prod_sum E]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact @Fintype.sum_prod_type _ _ _ (E i).fintype W.fintype _ (fun p => M (⟨i, p.1⟩, p.2) (⟨i, p.1⟩, p.2))

theorem mm_sigmaDispatch_sigmaBlock {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (E : ι → QSys) {W₁ W₂ D : QSys} (f : W₁ ⟶ W₂) (post : ∀ i, E i ⊗ W₂ ⟶ D)
    (τ : ∀ i, Matrix ((E i ⊗ W₁ : QSys)) ((E i ⊗ W₁ : QSys)) ℂ) :
    mm (sigmaDispatch E post) (mm (sigmaSys E ◁ f) (sigmaBlock E τ)) =
      ∑ i : ι, mm (post i) (mm (E i ◁ f) (τ i)) := by
  rw [mm_whiskerLeft_sigmaBlock]
  have hdisp : mm (sigmaDispatch E post) (sigmaBlock E (fun j => mm (E j ◁ f) (τ j))) =
      ∑ i : ι, mm (post i)
        (MatrixMap.submatrix ℂ (fun p : (E i ⊗ W₂ : QSys) => (⟨i, p.1⟩, p.2))
          (sigmaBlock E (fun j => mm (E j ◁ f) (τ j)))) := by
    simp only [mm, sigmaDispatch, HPMap.map, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [hdisp]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ext ⟨e, w⟩ ⟨e', w'⟩
  simp [MatrixMap.submatrix, sigmaBlock]

/-- On `Switched` states, the two resources behave identically for every program `p`. -/
theorem run_eq_of_switched {P : AC.Interface QSys}
    (init : 𝟙_ QSys ⟶ AC.reg QSys X ⊗ Q)
    (step₁ step₂ : ∀ i, P.In i ⊗ (AC.reg QSys X ⊗ Q) ⟶ P.Out i ⊗ (AC.reg QSys X ⊗ Q))
    (Switched : X → Prop) [DecidablePred Switched]
    (hpin_step₂ : ∀ i, step₂ i ≫ (P.Out i ◁ pinX X Q) = (P.In i ◁ pinX X Q) ≫ step₂ i)
    (hagree_sw : ∀ i x, Switched x →
      (P.In i ◁ atState x Q) ≫ step₁ i = (P.In i ◁ atState x Q) ≫ step₂ i)
    (hstay_sw : ∀ i x x' (A : QSys)
      (M : Matrix ((A ⊗ P.In i) ⊗ Q : QSys) ((A ⊗ P.In i) ⊗ Q : QSys) ℂ),
      Switched x → ¬ Switched x' →
      blk (A := A ⊗ P.Out i) (Q := Q) x' (stepMM step₂ i A (inject x M)) = 0)
    {A D : QSys} (p : AC.Prog P A D) :
    ∀ (σ : Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ),
      mm (A ◁ pinX X Q) σ = σ →
      (∀ x, ¬ Switched x → blk (A := A) (Q := Q) x σ = 0) →
      mm (AC.run ⟨_, init, step₁⟩ p) σ = mm (AC.run ⟨_, init, step₂⟩ p) σ := by
  let _ := (AC.reg QSys X).fintype
  induction p with
  | ret f => intro _ _ _; rfl
  | @case A D Y I L Rc f k ih =>
    intro σ hpin hsupp
    rcases isEmpty_or_nonempty Y with hY | hY
    · have e : AC.run ⟨_, init, step₁⟩ (@AC.Prog.case _ _ _ _ _ _ Y I L Rc f k) =
          AC.run ⟨_, init, step₂⟩ (@AC.Prog.case _ _ _ _ _ _ Y I L Rc f k) := by
        rw [AC.run, AC.run]; congr 1; funext y; exact isEmptyElim y
      rw [e]
    · have := finite_of_register I
      let _ := Fintype.ofFinite Y
      let _ := Classical.decEq Y
      let G : A ⟶ L ⊗ (sys Y ⊗ Rc) := f ≫ I.transfer (regOf Y) L Rc
      rw [mm_run_case_branch init step₁ I f G rfl k σ, mm_run_case_branch init step₂ I f G rfl k σ]
      refine Finset.sum_congr rfl fun y _ => ?_
      refine ih y (branchMM (S := AC.reg QSys X ⊗ Q) G y σ) (by rw [branchMM_whiskerLeft, hpin]) fun x hx => ?_
      rw [blk_branchMM_eq, hsupp x hx, map_zero, map_zero, map_zero, map_zero]
  | call i W pre k ih =>
    intro σ hpin hsupp
    set σ' := mm (pre ▷ (AC.reg QSys X ⊗ Q)) σ
    have hpin' : mm ((W ⊗ P.In i) ◁ pinX X Q) σ' = σ' := by
      dsimp only [σ']
      rw [← LinearMap.comp_apply, ← mm_comp, ← whisker_exchange, mm_comp, LinearMap.comp_apply, hpin]
    have hsupp' : ∀ x, ¬ Switched x → blk (A := W ⊗ P.In i) (Q := Q) x σ' = 0 := fun x hx => by
      simp only [σ', blk_mm_whiskerRight, hsupp x hx, map_zero]
    have hdecomp : σ' = ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter Switched,
        inject x (blk (A := W ⊗ P.In i) (Q := Q) x σ') := by
      conv_lhs => rw [← hpin', mm_pinX_eq]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : Switched x
      · simp [hx]
      · simp only [hx, ite_false, hsupp' x hx, map_zero]
    have hstep_eq : stepMM step₁ i W σ' = stepMM step₂ i W σ' := by
      rw [hdecomp, map_sum, map_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [stepMM_inject_eq, stepMM_inject_eq, hagree_sw i x (Finset.mem_filter.mp hx).2]
    rw [mm_run_call_stepMM init step₁ i pre k σ, mm_run_call_stepMM init step₂ i pre k σ]
    rw [show mm (pre ▷ (AC.reg QSys X ⊗ Q)) σ = σ' from rfl]
    rw [hstep_eq]
    refine ih _ (stepMM_pinX step₂ hpin_step₂ i W hpin') fun x' hx' => ?_
    rw [hdecomp, map_sum, map_sum]
    exact Finset.sum_eq_zero fun x hx => hstay_sw i x x' W _ (Finset.mem_filter.mp hx).2 hx'

/-- Canonical CPTP morphism between any two `QSys` objects (discard input, prepare arbitrary basis state). -/
def dummyMorph (A B : QSys) : A ⟶ B :=
  AC.Affine.discard A ≫ (QSys.prepare (Classical.choice B.nonempty) : 𝟙_ QSys ⟶ B)

/-- **Adaptive-to-single-shot collection theorem**: every adaptive distinguisher program's
difference between `R₁` and `R₂` factors through ONE call to `step₁ i₀ - step₂ i₀` on a single
sub-normalized state `τ` supported on `Triggered`, with `τ.trace.re ≤ tr(σ_{¬Switched})`. -/
theorem run_sub_factor_phase_switch {P : AC.Interface QSys}
    (init : 𝟙_ QSys ⟶ AC.reg QSys X ⊗ Q)
    (step₁ step₂ : ∀ i, P.In i ⊗ (AC.reg QSys X ⊗ Q) ⟶ P.Out i ⊗ (AC.reg QSys X ⊗ Q))
    (i₀ : P.Port)
    (Switched Triggered : X → Prop) [DecidablePred Switched] [DecidablePred Triggered]
    (hdisj : ∀ x, Triggered x → ¬ Switched x)
    (hpin_step₂ : ∀ i, step₂ i ≫ (P.Out i ◁ pinX X Q) = (P.In i ◁ pinX X Q) ≫ step₂ i)
    (hagree_sw : ∀ i x, Switched x →
      (P.In i ◁ atState x Q) ≫ step₁ i = (P.In i ◁ atState x Q) ≫ step₂ i)
    (hstay_sw : ∀ i x x' (A : QSys)
      (M : Matrix ((A ⊗ P.In i) ⊗ Q : QSys) ((A ⊗ P.In i) ⊗ Q : QSys) ℂ),
      Switched x → ¬ Switched x' →
      blk (A := A ⊗ P.Out i) (Q := Q) x' (stepMM step₂ i A (inject x M)) = 0)
    (hagree_other : ∀ i x, (i ≠ i₀ ∨ ¬ Triggered x) →
      (P.In i ◁ atState x Q) ≫ step₁ i = (P.In i ◁ atState x Q) ≫ step₂ i)
    (henter₂ : ∀ x x' (A : QSys)
      (M : Matrix ((A ⊗ P.In i₀) ⊗ Q : QSys) ((A ⊗ P.In i₀) ⊗ Q : QSys) ℂ),
      Triggered x → ¬ Switched x' →
      blk (A := A ⊗ P.Out i₀) (Q := Q) x' (stepMM step₂ i₀ A (inject x M)) = 0)
    {A D : QSys} (p : AC.Prog P A D) :
    ∀ (σ : Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ),
      σ.PosSemidef → mm (A ◁ pinX X Q) σ = σ →
      ∃ (E : QSys)
        (τ : Matrix ((E ⊗ P.In i₀) ⊗ (AC.reg QSys X ⊗ Q) : QSys)
                    ((E ⊗ P.In i₀) ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ)
        (post : (E ⊗ P.Out i₀) ⊗ (AC.reg QSys X ⊗ Q) ⟶ D ⊗ (AC.reg QSys X ⊗ Q)),
        τ.PosSemidef ∧
        mm ((E ⊗ P.In i₀) ◁ pinX X Q) τ = τ ∧
        (∀ x, ¬ Triggered x → blk (A := E ⊗ P.In i₀) (Q := Q) x τ = 0) ∧
        τ.trace.re ≤ ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter (fun x => ¬ Switched x),
          (blk (A := A) (Q := Q) x σ).trace.re ∧
        mm (AC.run ⟨_, init, step₁⟩ p) σ - mm (AC.run ⟨_, init, step₂⟩ p) σ =
          mm post (stepMM step₁ i₀ E τ - stepMM step₂ i₀ E τ) := by
  induction p with
  | ret f =>
    intro σ hσ _
    refine ⟨𝟙_ QSys, 0, dummyMorph _ _, Matrix.PosSemidef.zero, map_zero _, fun _ _ => map_zero _, ?_, ?_⟩
    · simp only [Matrix.trace_zero, Complex.zero_re]
      exact Finset.sum_nonneg fun x _ => trace_re_nonneg (blk_posSemidef x hσ)
    · simp [AC.run]
  | @case A D Y I L Rc f k ih =>
    intro σ hσ hpin
    rcases isEmpty_or_nonempty Y with hY | hY
    · have e : AC.run ⟨_, init, step₁⟩ (@AC.Prog.case _ _ _ _ _ _ Y I L Rc f k) =
          AC.run ⟨_, init, step₂⟩ (@AC.Prog.case _ _ _ _ _ _ Y I L Rc f k) := by
        rw [AC.run, AC.run]; congr 1; funext y; exact isEmptyElim y
      refine ⟨𝟙_ QSys, 0, dummyMorph _ _, Matrix.PosSemidef.zero, map_zero _, fun _ _ => map_zero _, ?_, ?_⟩
      · simp only [Matrix.trace_zero, Complex.zero_re]
        exact Finset.sum_nonneg fun x _ => trace_re_nonneg (blk_posSemidef x hσ)
      · simp [e]
    · have := finite_of_register I
      let _ := Fintype.ofFinite Y
      let _ := Classical.decEq Y
      set G : A ⟶ L ⊗ (sys Y ⊗ Rc) := f ≫ AC.Register.transfer I (regOf Y) L Rc
      have hbr := fun y : Y => ih y (branchMM G y σ) (branchMM_posSemidef G hσ y)
        (by rw [branchMM_whiskerLeft, hpin])
      choose Ey τy posty hpsd hpin_y hsupp_y htr_y heq_y using hbr
      let τ_all : Matrix ((sigmaSys Ey ⊗ P.In i₀) ⊗ (AC.reg QSys X ⊗ Q) : QSys) _ ℂ :=
        mm (α_ (sigmaSys Ey) (P.In i₀) (AC.reg QSys X ⊗ Q)).inv
          (sigmaBlock Ey fun y => mm (α_ (Ey y) (P.In i₀) (AC.reg QSys X ⊗ Q)).hom (τy y))
      let post_all : (sigmaSys Ey ⊗ P.Out i₀) ⊗ (AC.reg QSys X ⊗ Q) ⟶ D ⊗ (AC.reg QSys X ⊗ Q) :=
        (α_ (sigmaSys Ey) (P.Out i₀) (AC.reg QSys X ⊗ Q)).hom ≫
          sigmaDispatch Ey (fun y => (α_ (Ey y) (P.Out i₀) (AC.reg QSys X ⊗ Q)).inv ≫ posty y)
      refine ⟨sigmaSys Ey, τ_all, post_all, ?_, ?_, ?_, ?_, ?_⟩
      · exact mm_posSemidef _ (sigmaBlock_posSemidef Ey _ fun y => mm_posSemidef _ (hpsd y))
      · have h1 : mm ((sigmaSys Ey ⊗ P.In i₀) ◁ pinX X Q) τ_all =
            mm (α_ (sigmaSys Ey) (P.In i₀) _).inv
              (mm (sigmaSys Ey ◁ (P.In i₀ ◁ pinX X Q))
                (sigmaBlock Ey fun y => mm (α_ (Ey y) (P.In i₀) _).hom (τy y))) := by
          simp only [τ_all, ← LinearMap.comp_apply, ← mm_comp, associator_inv_naturality_right]
        rw [h1, mm_whiskerLeft_sigmaBlock]
        congr 2; funext y
        rw [← LinearMap.comp_apply, ← mm_comp, ← associator_naturality_right, mm_comp,
          LinearMap.comp_apply, hpin_y y]
      · intro x hx
        ext ⟨⟨⟨j₁, a₁⟩, b₁⟩, q₁⟩ ⟨⟨⟨j₂, a₂⟩, b₂⟩, q₂⟩
        simp only [τ_all, blk, MatrixMap.submatrix, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.submatrix_apply, mm_associator_inv, Equiv.prodAssoc_apply]
        simp only [sigmaBlock, mm_associator_hom, Matrix.zero_apply]
        by_cases hj : j₁ = j₂
        · subst hj; simp only [dite_true]
          have h0 := congrFun (congrFun (hsupp_y j₁ x hx) ((a₁, b₁), q₁)) ((a₂, b₂), q₂)
          simpa [blk, MatrixMap.submatrix, Matrix.submatrix_apply] using h0
        · simp [hj]
      · have htr_all : τ_all.trace = ∑ y : Y, (τy y).trace := by
          simp only [τ_all]
          rw [((α_ (sigmaSys Ey) (P.In i₀) _).inv : CPTPMap _ _ ℂ).TP _, trace_sigmaBlock]
          refine Finset.sum_congr rfl fun y _ =>
            ((α_ (Ey y) (P.In i₀) _).hom : CPTPMap _ _ ℂ).TP _
        rw [htr_all, Complex.re_sum]
        calc ∑ y : Y, (τy y).trace.re
            ≤ ∑ y : Y, ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter (fun x => ¬ Switched x),
                (blk (A := L ⊗ Rc) (Q := Q) x (branchMM G y σ)).trace.re :=
              Finset.sum_le_sum fun y _ => htr_y y
          _ = ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter (fun x => ¬ Switched x),
                (blk (A := A) (Q := Q) x σ).trace.re := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => by
                rw [← Complex.re_sum, sum_trace_blk_branchMM]
      · rw [mm_run_case_branch init step₁ I f G rfl k σ, mm_run_case_branch init step₂ I f G rfl k σ,
          ← Finset.sum_sub_distrib]
        have hstep_post : ∀ step : ∀ i, P.In i ⊗ (AC.reg QSys X ⊗ Q) ⟶ P.Out i ⊗ (AC.reg QSys X ⊗ Q),
            mm post_all (stepMM step i₀ (sigmaSys Ey) τ_all) =
              ∑ y : Y, mm (posty y) (stepMM step i₀ (Ey y) (τy y)) := by
          intro step
          simp only [post_all, τ_all, stepMM, ← LinearMap.comp_apply, ← mm_comp, Category.assoc,
            Iso.inv_hom_id_assoc]
          rw [mm_comp (sigmaSys Ey ◁ step i₀) (sigmaDispatch Ey _), LinearMap.comp_apply,
            mm_sigmaDispatch_sigmaBlock Ey (step i₀)
              (fun y => (α_ (Ey y) (P.Out i₀) _).inv ≫ posty y)
              (fun y => mm (α_ (Ey y) (P.In i₀) _).hom (τy y))]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [← LinearMap.comp_apply, ← mm_comp, Category.assoc]
        rw [map_sub, hstep_post step₁, hstep_post step₂, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => by
          rw [heq_y y, map_sub]
  | @call A D i W pre k ih =>
    intro σ hσ hpin
    set σ' := mm (pre ▷ (AC.reg QSys X ⊗ Q)) σ
    have hσ' : σ'.PosSemidef := mm_posSemidef _ hσ
    have hpin' : mm ((W ⊗ P.In i) ◁ pinX X Q) σ' = σ' := by
      dsimp only [σ']
      rw [← LinearMap.comp_apply, ← mm_comp, ← whisker_exchange, mm_comp, LinearMap.comp_apply, hpin]
    have htr_eq : ∀ x, (blk (A := W ⊗ P.In i) (Q := Q) x σ').trace.re =
        (blk (A := A) (Q := Q) x σ).trace.re := fun x =>
      congrArg Complex.re (trace_blk_mm_whiskerRight (X := X) pre x σ)
    set σ_sw := ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter Switched,
      inject x (blk (A := W ⊗ P.In i) (Q := Q) x σ')
    set σ_un := ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter (fun x => ¬ Switched x),
      inject x (blk (A := W ⊗ P.In i) (Q := Q) x σ')
    have hsplit_sw : σ' = σ_sw + σ_un := by
      conv_lhs => rw [← hpin', mm_pinX_eq]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hsw_zero : mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₁ i W σ_sw) -
        mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_sw) = 0 := by
      have hpin_sw : mm ((W ⊗ P.In i) ◁ pinX X Q) σ_sw = σ_sw :=
        filter_inject_pinX (A := W ⊗ P.In i) (Q := Q) Switched σ'
      have hst_sw : stepMM step₁ i W σ_sw = stepMM step₂ i W σ_sw := by
        simp only [σ_sw, map_sum]
        refine Finset.sum_congr rfl fun x hx => by
          rw [stepMM_inject_eq, stepMM_inject_eq, hagree_sw i x (Finset.mem_filter.mp hx).2]
      rw [hst_sw, sub_eq_zero]
      refine run_eq_of_switched init step₁ step₂ Switched hpin_step₂ hagree_sw hstay_sw k _
        (stepMM_pinX step₂ hpin_step₂ i W hpin_sw) fun x' hx' => ?_
      simp only [σ_sw, map_sum]
      exact Finset.sum_eq_zero fun x hx => hstay_sw i x x' W _ (Finset.mem_filter.mp hx).2 hx'
    by_cases hi : i = i₀
    · subst hi
      set σ_trig := ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter Triggered,
        inject x (blk (A := W ⊗ P.In i) (Q := Q) x σ')
      set σ_wait := ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter (fun x => ¬ Switched x ∧ ¬ Triggered x),
        inject x (blk (A := W ⊗ P.In i) (Q := Q) x σ')
      have hsplit_un : σ_un = σ_trig + σ_wait := by
        simp only [σ_un, σ_trig, σ_wait, Finset.sum_filter]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hsw : Switched x
        · have ht : ¬ Triggered x := fun h => hdisj x h hsw
          simp [hsw, ht]
        · by_cases ht : Triggered x <;> simp [hsw, ht]
      have htrig_psd : σ_trig.PosSemidef := filter_inject_posSemidef _ hσ'
      have hwait_psd : σ_wait.PosSemidef := filter_inject_posSemidef _ hσ'
      have htrig_pin : mm ((W ⊗ P.In i) ◁ pinX X Q) σ_trig = σ_trig := filter_inject_pinX _ σ'
      have hwait_pin : mm ((W ⊗ P.In i) ◁ pinX X Q) σ_wait = σ_wait := filter_inject_pinX _ σ'
      have htrig_supp : ∀ x, ¬ Triggered x → blk (A := W ⊗ P.In i) (Q := Q) x σ_trig = 0 := by
        intro x hx
        simp only [σ_trig, map_sum]
        exact Finset.sum_eq_zero fun y hy =>
          blk_inject_ne (fun h : x = y => hx (h.symm ▸ (Finset.mem_filter.mp hy).2)) _
      have htrig_diff :
          mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₁ i W σ_trig) -
          mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_trig) =
          mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₁ i W σ_trig - stepMM step₂ i W σ_trig) := by
        rw [map_sub]
        congr 1
        symm
        refine run_eq_of_switched init step₁ step₂ Switched hpin_step₂ hagree_sw hstay_sw k _
          (stepMM_pinX step₂ hpin_step₂ i W htrig_pin) fun x' hx' => ?_
        simp only [σ_trig, map_sum]
        exact Finset.sum_eq_zero fun x hx => henter₂ x x' W _ (Finset.mem_filter.mp hx).2 hx'
      have hwait_eq : stepMM step₁ i W σ_wait = stepMM step₂ i W σ_wait := by
        simp only [σ_wait, map_sum]
        refine Finset.sum_congr rfl fun x hx => by
          rw [stepMM_inject_eq, stepMM_inject_eq, hagree_other i x (Or.inr (Finset.mem_filter.mp hx).2.2)]
      obtain ⟨E₂, τ₂, post₂, hpsd₂, hpin₂, hsupp₂, htr₂, heq₂⟩ :=
        ih (stepMM step₂ i W σ_wait) (mm_posSemidef _ hwait_psd)
          (stepMM_pinX step₂ hpin_step₂ i W hwait_pin)
      let Eb : Bool → QSys := fun b => match b with | true => W | false => E₂
      let τb : ∀ b, Matrix ((Eb b ⊗ P.In i) ⊗ (AC.reg QSys X ⊗ Q) : QSys)
                           ((Eb b ⊗ P.In i) ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ :=
        fun b => match b with | true => σ_trig | false => τ₂
      let postb : ∀ b, (Eb b ⊗ P.Out i) ⊗ (AC.reg QSys X ⊗ Q) ⟶ D ⊗ (AC.reg QSys X ⊗ Q) :=
        fun b => match b with | true => AC.run ⟨_, init, step₁⟩ k | false => post₂
      let τ_all : Matrix ((sigmaSys Eb ⊗ P.In i) ⊗ (AC.reg QSys X ⊗ Q) : QSys)
                         ((sigmaSys Eb ⊗ P.In i) ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ :=
        mm (α_ (sigmaSys Eb) (P.In i) _).inv
          (sigmaBlock Eb fun b => mm (α_ (Eb b) (P.In i) _).hom (τb b))
      let post_all : (sigmaSys Eb ⊗ P.Out i) ⊗ (AC.reg QSys X ⊗ Q) ⟶ D ⊗ (AC.reg QSys X ⊗ Q) :=
        (α_ (sigmaSys Eb) (P.Out i) _).hom ≫
          sigmaDispatch Eb (fun b => (α_ (Eb b) (P.Out i) _).inv ≫ postb b)
      have hpsd_b : ∀ b, (τb b).PosSemidef := fun b => match b with | true => htrig_psd | false => hpsd₂
      have hpin_b : ∀ b, mm ((Eb b ⊗ P.In i) ◁ pinX X Q) (τb b) = τb b :=
        fun b => match b with | true => htrig_pin | false => hpin₂
      have hsupp_b : ∀ b x, ¬ Triggered x → blk (A := Eb b ⊗ P.In i) (Q := Q) x (τb b) = 0 :=
        fun b => match b with | true => htrig_supp | false => hsupp₂
      refine ⟨sigmaSys Eb, τ_all, post_all, ?_, ?_, ?_, ?_, ?_⟩
      · exact mm_posSemidef _ (sigmaBlock_posSemidef Eb _ fun b => mm_posSemidef _ (hpsd_b b))
      · have h1 : mm ((sigmaSys Eb ⊗ P.In i) ◁ pinX X Q) τ_all =
            mm (α_ (sigmaSys Eb) (P.In i) _).inv
              (mm (sigmaSys Eb ◁ (P.In i ◁ pinX X Q))
                (sigmaBlock Eb fun b => mm (α_ (Eb b) (P.In i) _).hom (τb b))) := by
          simp only [τ_all, ← LinearMap.comp_apply, ← mm_comp, associator_inv_naturality_right]
        rw [h1, mm_whiskerLeft_sigmaBlock]
        congr 2; funext b
        rw [← LinearMap.comp_apply, ← mm_comp, ← associator_naturality_right, mm_comp,
          LinearMap.comp_apply, hpin_b b]
      · intro x hx
        ext ⟨⟨⟨j₁, a₁⟩, b₁⟩, q₁⟩ ⟨⟨⟨j₂, a₂⟩, b₂⟩, q₂⟩
        simp only [τ_all, blk, MatrixMap.submatrix, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.submatrix_apply, mm_associator_inv, Equiv.prodAssoc_apply]
        simp only [sigmaBlock, mm_associator_hom, Matrix.zero_apply]
        by_cases hj : j₁ = j₂
        · subst hj; simp only [dite_true]
          have h0 := congrFun (congrFun (hsupp_b j₁ x hx) ((a₁, b₁), q₁)) ((a₂, b₂), q₂)
          simpa [blk, MatrixMap.submatrix, Matrix.submatrix_apply] using h0
        · simp [hj]
      · have htr_all : τ_all.trace = σ_trig.trace + τ₂.trace := by
          simp only [τ_all]
          rw [((α_ (sigmaSys Eb) (P.In i) _).inv : CPTPMap _ _ ℂ).TP _, trace_sigmaBlock,
            Fintype.sum_bool]
          dsimp only [τb, Eb]
          rw [((α_ W (P.In i) _).hom : CPTPMap _ _ ℂ).TP _,
            ((α_ E₂ (P.In i) _).hom : CPTPMap _ _ ℂ).TP _]
        rw [htr_all, Complex.add_re]
        have htr_wait_le : ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter (fun x => ¬ Switched x),
            (blk (A := W ⊗ P.Out i) (Q := Q) x (stepMM step₂ i W σ_wait)).trace.re ≤
            σ_wait.trace.re := by
          have htot : (stepMM step₂ i W σ_wait).trace.re =
              ∑ x : AC.reg QSys X, (blk (A := W ⊗ P.Out i) (Q := Q) x (stepMM step₂ i W σ_wait)).trace.re := by
            rw [← Complex.re_sum, sum_trace_blk_eq_trace]
          have htp : (stepMM step₂ i W σ_wait).trace.re = σ_wait.trace.re :=
            congrArg Complex.re
              ((((α_ W (P.In i) _).hom ≫ (W ◁ step₂ i) ≫ (α_ W (P.Out i) _).inv) : CPTPMap _ _ ℂ).TP _)
          rw [← htp, htot]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
            trace_re_nonneg (blk_posSemidef x (mm_posSemidef _ hwait_psd))
        have hsum_un : σ_trig.trace.re + σ_wait.trace.re =
            ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter (fun x => ¬ Switched x),
              (blk (A := _) (Q := Q) x σ).trace.re := by
          rw [← Complex.add_re, ← Matrix.trace_add, ← hsplit_un]
          simp only [σ_un, Matrix.trace_sum, Complex.re_sum, trace_inject, htr_eq]
        linarith
      · have hstep_post : ∀ step : ∀ j, P.In j ⊗ (AC.reg QSys X ⊗ Q) ⟶ P.Out j ⊗ (AC.reg QSys X ⊗ Q),
            mm post_all (stepMM step i (sigmaSys Eb) τ_all) =
              mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step i W σ_trig) +
              mm post₂ (stepMM step i E₂ τ₂) := by
          intro step
          simp only [post_all, τ_all, stepMM, ← LinearMap.comp_apply, ← mm_comp, Category.assoc,
            Iso.inv_hom_id_assoc]
          rw [mm_comp (sigmaSys Eb ◁ step i) (sigmaDispatch Eb _), LinearMap.comp_apply,
            mm_sigmaDispatch_sigmaBlock Eb (step i)
              (fun b => (α_ (Eb b) (P.Out i) _).inv ≫ postb b)
              (fun b => mm (α_ (Eb b) (P.In i) _).hom (τb b)),
            Fintype.sum_bool]
          simp only [postb, τb, Eb, ← LinearMap.comp_apply, ← mm_comp, Category.assoc]
        rw [map_sub, hstep_post step₁, hstep_post step₂]
        rw [mm_run_call_stepMM init step₁ i pre k σ, mm_run_call_stepMM init step₂ i pre k σ]
        rw [show mm (pre ▷ (AC.reg QSys X ⊗ Q)) σ = σ' from rfl]
        rw [hsplit_sw, hsplit_un, map_add, map_add, map_add, map_add, map_add, map_add, map_add, map_add,
          hwait_eq]
        have hrearr :
            (mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₁ i W σ_sw) +
              (mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₁ i W σ_trig) +
               mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₂ i W σ_wait))) -
            (mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_sw) +
              (mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_trig) +
               mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_wait))) =
            (mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₁ i W σ_sw) -
              mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_sw)) +
            (mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₁ i W σ_trig) -
              mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_trig)) +
            (mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₂ i W σ_wait) -
              mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_wait)) := by abel
        rw [hrearr, hsw_zero, zero_add, htrig_diff, heq₂, map_sub, map_sub]
        abel
    · have hun_psd : σ_un.PosSemidef := filter_inject_posSemidef _ hσ'
      have hun_pin : mm ((W ⊗ P.In i) ◁ pinX X Q) σ_un = σ_un := filter_inject_pinX _ σ'
      have hun_eq : stepMM step₁ i W σ_un = stepMM step₂ i W σ_un := by
        simp only [σ_un, map_sum]
        refine Finset.sum_congr rfl fun x _ => by
          rw [stepMM_inject_eq, stepMM_inject_eq, hagree_other i x (Or.inl hi)]
      obtain ⟨E₂, τ₂, post₂, hpsd₂, hpin₂, hsupp₂, htr₂, heq₂⟩ :=
        ih (stepMM step₂ i W σ_un) (mm_posSemidef _ hun_psd)
          (stepMM_pinX step₂ hpin_step₂ i W hun_pin)
      refine ⟨E₂, τ₂, post₂, hpsd₂, hpin₂, hsupp₂, ?_, ?_⟩
      · have htr_un_le : ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter (fun x => ¬ Switched x),
            (blk (A := W ⊗ P.Out i) (Q := Q) x (stepMM step₂ i W σ_un)).trace.re ≤
            σ_un.trace.re := by
          have htot : (stepMM step₂ i W σ_un).trace.re =
              ∑ x : AC.reg QSys X, (blk (A := W ⊗ P.Out i) (Q := Q) x (stepMM step₂ i W σ_un)).trace.re := by
            rw [← Complex.re_sum, sum_trace_blk_eq_trace]
          have htp : (stepMM step₂ i W σ_un).trace.re = σ_un.trace.re :=
            congrArg Complex.re
              ((((α_ W (P.In i) _).hom ≫ (W ◁ step₂ i) ≫ (α_ W (P.Out i) _).inv) : CPTPMap _ _ ℂ).TP _)
          rw [← htp, htot]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
            trace_re_nonneg (blk_posSemidef x (mm_posSemidef _ hun_psd))
        have htr_un_eq : σ_un.trace.re =
            ∑ x ∈ (Finset.univ : Finset (AC.reg QSys X)).filter (fun x => ¬ Switched x),
              (blk (A := A) (Q := Q) x σ).trace.re := by
          simp only [σ_un, Matrix.trace_sum, Complex.re_sum, trace_inject, htr_eq]
        linarith
      · rw [mm_run_call_stepMM init step₁ i pre k σ, mm_run_call_stepMM init step₂ i pre k σ]
        rw [show mm (pre ▷ (AC.reg QSys X ⊗ Q)) σ = σ' from rfl]
        rw [hsplit_sw, map_add, map_add, map_add, map_add, hun_eq]
        have hrearr :
            (mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₁ i W σ_sw) +
              mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₂ i W σ_un)) -
            (mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_sw) +
              mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_un)) =
            (mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₁ i W σ_sw) -
              mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_sw)) +
            (mm (AC.run ⟨_, init, step₁⟩ k) (stepMM step₂ i W σ_un) -
              mm (AC.run ⟨_, init, step₂⟩ k) (stepMM step₂ i W σ_un)) := by abel
        rw [hrearr, hsw_zero, zero_add, heq₂]

/-- **One-shot irreversible switch security bound**: if `step₁` and `step₂` differ only on a single
port `i₀` when `Triggered` (which enters the irreversible `Switched` phase where `step₁ = step₂`),
then ANY adaptive quantum distinguisher's advantage is bounded by the single-shot trace distance
of `step₁ i₀ - step₂ i₀` on sub-normalized states supported on `Triggered`. -/
theorem dist_le_of_phase_switch {P : AC.Interface QSys}
    {init : 𝟙_ QSys ⟶ AC.reg QSys X ⊗ Q}
    {step₁ step₂ : ∀ i, P.In i ⊗ (AC.reg QSys X ⊗ Q) ⟶ P.Out i ⊗ (AC.reg QSys X ⊗ Q)}
    {ε : ℝ} (i₀ : P.Port)
    (Switched Triggered : X → Prop) [DecidablePred Switched] [DecidablePred Triggered]
    (hdisj : ∀ x, Triggered x → ¬ Switched x)
    (hpin_init : init ≫ pinX X Q = init)
    (hpin_step₂ : ∀ i, step₂ i ≫ (P.Out i ◁ pinX X Q) = (P.In i ◁ pinX X Q) ≫ step₂ i)
    (hagree_sw : ∀ i x, Switched x →
      (P.In i ◁ atState x Q) ≫ step₁ i = (P.In i ◁ atState x Q) ≫ step₂ i)
    (hstay_sw : ∀ i x x' (A : QSys)
      (M : Matrix ((A ⊗ P.In i) ⊗ Q : QSys) ((A ⊗ P.In i) ⊗ Q : QSys) ℂ),
      Switched x → ¬ Switched x' →
      blk (A := A ⊗ P.Out i) (Q := Q) x' (stepMM step₂ i A (inject x M)) = 0)
    (hagree_other : ∀ i x, (i ≠ i₀ ∨ ¬ Triggered x) →
      (P.In i ◁ atState x Q) ≫ step₁ i = (P.In i ◁ atState x Q) ≫ step₂ i)
    (henter₂ : ∀ x x' (A : QSys)
      (M : Matrix ((A ⊗ P.In i₀) ⊗ Q : QSys) ((A ⊗ P.In i₀) ⊗ Q : QSys) ℂ),
      Triggered x → ¬ Switched x' →
      blk (A := A ⊗ P.Out i₀) (Q := Q) x' (stepMM step₂ i₀ A (inject x M)) = 0)
    (hswitch : ∀ (E : QSys)
      (τ : HermitianMat ((E ⊗ P.In i₀) ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ),
      SubNormalized τ →
      mm ((E ⊗ P.In i₀) ◁ pinX X Q) τ.mat = τ.mat →
      (∀ x, ¬ Triggered x → blk (A := E ⊗ P.In i₀) (Q := Q) x τ.mat = 0) →
      (1 / 2 : ℝ) * (stepMM step₁ i₀ E τ.mat - stepMM step₂ i₀ E τ.mat).traceNorm ≤ ε)
    {W₁ W₂ : AC.Converter AC.Interface.empty P}
    (h₁ : W₁.toRes = ⟨_, init, step₁⟩) (h₂ : W₂.toRes = ⟨_, init, step₂⟩)
    (D : AC.Converter P AC.Interface.verdict) : AC.dist D W₁ W₂ ≤ ε := by
  let _ := (AC.reg QSys X).fintype
  set τD : 𝟙_ QSys ⟶ 𝟙_ QSys ⊗ D.State := (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ D.init)
  set q : 𝟙_ QSys ⟶ (𝟙_ QSys ⊗ D.State) ⊗ (AC.reg QSys X ⊗ Q) :=
    (λ_ (𝟙_ QSys)).inv ≫ (τD ⊗ₘ init)
  have hq : (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ init) ≫ (D.init ▷ _))) ≫
      (α_ (𝟙_ QSys) D.State _).inv = q := by
    simp only [q, τD, tensorHom_def']; monoidal
  have hobs : ∀ step, (AC.attach D ⟨_, init, step⟩).obs = AC.Accept.prob
      ((q ≫ AC.run ⟨_, init, step⟩ (D.answer ())) ≫ (α_ (AC.reg QSys Bool) D.State _).hom ≫
        (AC.reg QSys Bool ◁ AC.Affine.discard _) ≫ (ρ_ _).hom) := by
    intro step
    rw [← hq]
    simp only [AC.Resource.obs, AC.attach, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [AC.dist, AC.obs_comp, AC.obs_comp, h₁, h₂, hobs, hobs]
  refine (abs_prob_comp_sub_le _ _ _).trans ?_
  rw [stateOf_comp q (AC.run ⟨_, init, step₁⟩ _), stateOf_comp q (AC.run ⟨_, init, step₂⟩ _),
    CPTPMap.mat_coe_eq_apply_mat, CPTPMap.mat_coe_eq_apply_mat]
  have hq_psd : (stateOf q).m.PosSemidef := HermitianMat.zero_le_iff.mp (stateOf q).nonneg
  have hq_pin : mm ((𝟙_ QSys ⊗ D.State) ◁ pinX X Q) (stateOf q).m = (stateOf q).m := by
    rw [← CPTPMap.mat_coe_eq_apply_mat, ← stateOf_comp]
    congr 2
    simp only [q, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, hpin_init]
  obtain ⟨E, τ, post, hτ_psd, hτ_pin, hτ_supp, hτ_tr, hfact⟩ :=
    run_sub_factor_phase_switch init step₁ step₂ i₀ Switched Triggered hdisj hpin_step₂
      hagree_sw hstay_sw hagree_other henter₂ (D.answer ()) (stateOf q).m hq_psd hq_pin
  have hτ_tr1 : τ.trace.re ≤ 1 := by
    refine hτ_tr.trans ?_
    have htot : (stateOf q).m.trace.re =
        ∑ x : AC.reg QSys X, (blk (A := 𝟙_ QSys ⊗ D.State) (Q := Q) x (stateOf q).m).trace.re := by
      rw [← Complex.re_sum, sum_trace_blk_eq_trace]
    have h1 : (stateOf q).m.trace.re = 1 := by
      have := (stateOf q).tr
      rwa [HermitianMat.trace_eq_re_trace] at this
    rw [← h1, htot]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
      trace_re_nonneg (blk_posSemidef x hq_psd)
  let τH : HermitianMat ((E ⊗ P.In i₀) ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ := ⟨τ, hτ_psd.isHermitian⟩
  have hτH_sub : SubNormalized τH :=
    ⟨HermitianMat.zero_le_iff.mpr hτ_psd, by rw [HermitianMat.trace_eq_re_trace]; exact hτ_tr1⟩
  change (1 / 2 : ℝ) * (mm (AC.run ⟨_, init, step₁⟩ (D.answer ())) (stateOf q).m -
      mm (AC.run ⟨_, init, step₂⟩ (D.answer ())) (stateOf q).m).traceNorm ≤ ε
  rw [hfact]
  have hΔ_herm : (stepMM step₁ i₀ E τ - stepMM step₂ i₀ E τ).IsHermitian :=
    (isHermitian_mm _ hτ_psd.isHermitian).sub (isHermitian_mm _ hτ_psd.isHermitian)
  calc (1 / 2 : ℝ) * (mm post (stepMM step₁ i₀ E τ - stepMM step₂ i₀ E τ)).traceNorm
      ≤ (1 / 2 : ℝ) * (stepMM step₁ i₀ E τ - stepMM step₂ i₀ E τ).traceNorm := by
        gcongr; exact traceNorm_mm_le post hΔ_herm
    _ ≤ ε := hswitch E τH hτH_sub hτ_pin hτ_supp

end PhaseSwitch

end ACQuantum.QSys

end
