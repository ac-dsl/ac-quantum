/-
# Two worlds that differ at one step: the bridge from states to distinguishers

A security error bounds what *every* distinguisher can tell, and a distinguisher interleaves its questions
freely, branches on what it learns, and keeps a quantum memory. Information theory bounds a difference of
*states*. This file connects the two, once, for any two resources on the same state `S` that differ only in
their steps (`step₁`, `step₂`): a **budget** (`Budget`) gives, for every state a run can be in (the
distinguisher's memory beside the resource's state), how far the two runs can still drift apart. Then
(`Budget.dist_le`) no distinguisher tells the worlds apart by more than half the starting budget.

* A step spends at most what it consumes (`step`): the trace distance it opens, plus the budget left after.
* The distinguisher's own work spends nothing (`map`), and a branch splits the budget (`branch`).

The induction is on the distinguisher's program (`Budget.run_le`). Its branches may use any register
instance: the register laws read them all through the model's own (`AC.run_case_eq_transfer`), whose type is
then finite (`finite_of_register`).

The budget is where a protocol's argument goes: typically the trace distance a release would open if it
happened now, for the states a run can reach (`Reach`). That a distinguisher may branch on public data before
the release is why the budget is a function of the state, not a fixed `2ε` per branch.
-/
import ACQuantum.Distance
import AC.System.Transfer
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

open CategoryTheory MonoidalCategory

noncomputable section

namespace ACQuantum.QSys

/-! ## Registers of the model -/

/-- A register on `X` makes `X` finite: its points are linearly independent states, which a branch on the
register tells apart. -/
theorem finite_of_register {X : Type} (I : AC.Register QSys X) : Finite X := by
  classical
  let C : X → (I.obj ⟶ AC.reg QSys Bool) := fun y =>
    I.case ((λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
      (fun z => (λ_ _).hom ≫ AC.Register.point (decide (z = y)))
  have hC : ∀ x y, I.point x ≫ C y = AC.Register.point (decide (x = y)) := by
    intro x y
    have e : I.point x ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv) =
        (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ ((λ_ _).inv ≫ (I.point x ▷ 𝟙_ QSys))) := by
      monoidal
    simp only [C]
    rw [I.comp_case, e, ← I.comp_case, I.case_point]
    simp
  have hℓ : ∀ x y, (mm (C y) (mm (I.point x) 1)) true true = if x = y then 1 else 0 := by
    intro x y
    have := congrArg (fun f => mm f 1 true true) (hC x y)
    simp only [mm_comp, LinearMap.comp_apply] at this
    rw [this, register_point, prepare_map]
    by_cases h : x = y <;> simp [h]
  have hv : LinearIndependent ℂ fun x => mm (I.point x) (1 : Matrix PUnit PUnit ℂ) := by
    refine linearIndependent_iff'.2 fun s g hg i hi => ?_
    have := congrArg (fun M => mm (C i) M true true) hg
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, hℓ, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', hi, ite_true, map_zero, Matrix.zero_apply] at this
    exact this
  exact hv.finite_of_isNoetherian

/-- Channels keep matrices Hermitian. -/
theorem isHermitian_mm {X Y : QSys} (f : X ⟶ Y) {M : Matrix X X ℂ} (hM : M.IsHermitian) :
    (mm f M).IsHermitian :=
  (f : CPTPMap X Y ℂ).toHPMap.HP hM

/-- The trace norm of a sum is at most the sum of the trace norms. -/
theorem traceNorm_sum_le {X : QSys} {ι : Type*} (s : Finset ι) (M : ι → Matrix X X ℂ) :
    (∑ i ∈ s, M i).traceNorm ≤ ∑ i ∈ s, (M i).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.traceNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add_right ih _)

/-! ## Two resources that differ at one step -/

variable {P : AC.Interface QSys} {S : QSys}

/-- A step's matrix map, a context `X` beside the question. -/
abbrev stepMM (step : ∀ i, P.In i ⊗ S ⟶ P.Out i ⊗ S) (i : P.Port) (X : QSys) :
    MatrixMap ((X ⊗ P.In i) ⊗ S : QSys) ((X ⊗ P.Out i) ⊗ S : QSys) ℂ :=
  mm ((α_ X (P.In i) S).hom ≫ (X ◁ step i) ≫ (α_ X (P.Out i) S).inv)

/-- One branch of a look at a register of the model, the state `S` beside. -/
abbrev branchMM {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {A L R : QSys}
    (f : A ⟶ L ⊗ (sys X ⊗ R)) (x : X) : MatrixMap (A ⊗ S : QSys) ((L ⊗ R) ⊗ S : QSys) ℂ :=
  mm (α_ L R S).inv ∘ₗ (select x ∘ₗ mm ((f ▷ S) ≫ (α_ L (sys X ⊗ R) S).hom ≫ (L ◁ (α_ (sys X) R S).hom)))

/-- **A budget** for telling `step₁` from `step₂`, on the states `Reach` a run can be in. `μ σ` bounds how far
the two can still drift apart from `σ`: a step spends at most what it consumes, a branch splits it, the
distinguisher's own work cannot raise it, and at the start it is at most `2ε`. -/
structure Budget (init : 𝟙_ QSys ⟶ S) (step₁ step₂ : ∀ i, P.In i ⊗ S ⟶ P.Out i ⊗ S) (ε : ℝ) where
  /-- The states a run can be in, the distinguisher's beside the resource's. -/
  Reach : ∀ A : QSys, Matrix (A ⊗ S : QSys) (A ⊗ S : QSys) ℂ → Prop
  /-- What is left to spend. -/
  μ : ∀ A : QSys, Matrix (A ⊗ S : QSys) (A ⊗ S : QSys) ℂ → ℝ
  /-- Reachable states are Hermitian. -/
  herm : ∀ {A} σ, Reach A σ → σ.IsHermitian
  /-- The budget is never negative. -/
  nonneg : ∀ {A} σ, Reach A σ → 0 ≤ μ A σ
  /-- At the start, whatever the distinguisher prepared, the budget is at most `2ε`. -/
  start : ∀ {A} (τ : 𝟙_ QSys ⟶ A), Reach A (stateOf ((λ_ _).inv ≫ (τ ⊗ₘ init))).m ∧
    μ A (stateOf ((λ_ _).inv ≫ (τ ⊗ₘ init))).m ≤ 2 * ε
  /-- The distinguisher's own work spends nothing. -/
  map : ∀ {A A'} (f : A ⟶ A') σ, Reach A σ → Reach A' (mm (f ▷ S) σ) ∧ μ A' (mm (f ▷ S) σ) ≤ μ A σ
  /-- A branch on a register splits the budget. -/
  branch : ∀ {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {A L R : QSys}
    (f : A ⟶ L ⊗ (sys X ⊗ R)) σ, Reach A σ →
      (∀ x, Reach (L ⊗ R) (branchMM f x σ)) ∧ ∑ x, μ (L ⊗ R) (branchMM f x σ) ≤ μ A σ
  /-- A step spends at most what it consumes: the distance it opens, plus what is left after. -/
  step : ∀ i (X : QSys) σ, Reach (X ⊗ P.In i) σ → Reach (X ⊗ P.Out i) (stepMM step₂ i X σ) ∧
    (stepMM step₁ i X σ - stepMM step₂ i X σ).traceNorm + μ _ (stepMM step₂ i X σ) ≤ μ _ σ

variable {init : 𝟙_ QSys ⟶ S} {step₁ step₂ : ∀ i, P.In i ⊗ S ⟶ P.Out i ⊗ S} {ε : ℝ}

/-- A question, run, as a matrix map: the distinguisher's preparation, the step beside its context, the rest. -/
theorem mm_run_call (R : AC.Resource P) {A D X : QSys} (i : P.Port) (pre : A ⟶ X ⊗ P.In i)
    (k : AC.Prog P (X ⊗ P.Out i) D) (σ : Matrix (A ⊗ R.State : QSys) (A ⊗ R.State : QSys) ℂ) :
    mm (AC.run R (.call i X pre k)) σ = mm (AC.run R k) (mm ((α_ X (P.In i) R.State).hom ≫ (X ◁ R.step i) ≫
      (α_ X (P.Out i) R.State).inv) (mm (pre ▷ R.State) σ)) := by
  rw [AC.run]
  simp only [mm_comp, LinearMap.comp_apply]

/-- A look at a register of the model, as a matrix map: the branches summed. -/
theorem mm_regOf_case {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {A L R D : QSys}
    (G : A ⟶ L ⊗ (sys X ⊗ R)) (g : X → (L ⊗ R ⟶ D)) (σ : Matrix A A ℂ) :
    mm ((regOf X).case G g) σ = ∑ x, mm (g x) (select x (mm G σ)) := by
  show caseMap G g σ = _
  rw [caseMap, LinearMap.sum_apply]
  rfl

/-- **Runs drift apart within the budget.** -/
theorem Budget.run_le (B : Budget init step₁ step₂ ε) : ∀ {A D : QSys} (p : AC.Prog P A D)
    (σ : Matrix (A ⊗ S : QSys) (A ⊗ S : QSys) ℂ), B.Reach A σ →
    (mm (AC.run ⟨S, init, step₁⟩ p) σ - mm (AC.run ⟨S, init, step₂⟩ p) σ).traceNorm ≤ B.μ A σ
  | _, _, .ret f, σ, h => by
    simp only [AC.run, sub_self, Matrix.traceNorm_zero]
    exact B.nonneg σ h
  | _, _, .call i X pre k, σ, h => by
    have h1 := B.map pre σ h
    have h2 := B.step i X _ h1.1
    have ih := Budget.run_le B k _ h2.1
    have hσ' := B.herm _ h1.1
    have hτ := (isHermitian_mm ((α_ X (P.In i) S).hom ≫ (X ◁ step₁ i) ≫ (α_ X (P.Out i) S).inv) hσ').sub
      (isHermitian_mm ((α_ X (P.In i) S).hom ≫ (X ◁ step₂ i) ≫ (α_ X (P.Out i) S).inv) hσ')
    have hc := traceNorm_mm_le (AC.run ⟨S, init, step₁⟩ k) hτ
    rw [mm_run_call, mm_run_call]
    calc _ = (mm (AC.run ⟨S, init, step₁⟩ k) (stepMM step₁ i X (mm (pre ▷ S) σ) - stepMM step₂ i X (mm (pre ▷ S) σ)) +
          (mm (AC.run ⟨S, init, step₁⟩ k) (stepMM step₂ i X (mm (pre ▷ S) σ)) -
            mm (AC.run ⟨S, init, step₂⟩ k) (stepMM step₂ i X (mm (pre ▷ S) σ)))).traceNorm := by
          rw [map_sub]; abel_nf
      _ ≤ _ := (Matrix.traceNorm_add_le _ _).trans (add_le_add hc ih)
      _ ≤ B.μ _ σ := h2.2.trans h1.2
  | _, _, @AC.Prog.case _ _ _ _ _ _ X I L Rc f k, σ, h => by
    rcases isEmpty_or_nonempty X with hX | hX
    · have e : AC.run ⟨S, init, step₁⟩ (@AC.Prog.case _ _ _ _ _ _ X I L Rc f k) =
          AC.run ⟨S, init, step₂⟩ (@AC.Prog.case _ _ _ _ _ _ X I L Rc f k) := by
        rw [AC.run, AC.run]
        congr 1
        funext x
        exact isEmptyElim x
      rw [e, sub_self, Matrix.traceNorm_zero]
      exact B.nonneg σ h
    · have := finite_of_register I
      let _ := Fintype.ofFinite X
      let _ := Classical.decEq X
      rw [AC.run_case_eq_transfer _ I (regOf X), AC.run_case_eq_transfer _ I (regOf X), mm_regOf_case,
        mm_regOf_case, ← Finset.sum_sub_distrib]
      have hbr := B.branch (f ≫ AC.Register.transfer I (regOf X) L Rc) σ h
      refine (traceNorm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => ?_).trans hbr.2)
      rw [mm_comp (α_ L Rc S).inv (AC.run ⟨S, init, step₁⟩ (k x)), LinearMap.comp_apply,
        mm_comp (α_ L Rc S).inv (AC.run ⟨S, init, step₂⟩ (k x)), LinearMap.comp_apply]
      have harg : mm (α_ L Rc S).inv (select x (mm ((f ≫ AC.Register.transfer I (regOf X) L Rc) ▷ S ≫
          (α_ L ((regOf X).obj ⊗ Rc) S).hom ≫ L ◁ (α_ (regOf X).obj Rc S).hom) σ)) =
          branchMM (S := S) (f ≫ AC.Register.transfer I (regOf X) L Rc) x σ := by
        simp only [branchMM, LinearMap.comp_apply]
        apply congrArg (mm (α_ L Rc S).inv)
        apply congrArg (select x)
        apply congrArg (fun g => mm g σ)
        rfl
      rw [harg]
      exact Budget.run_le B (k x) _ (hbr.1 x)


/-- **Two resources that differ at one step are `ε`-close to every distinguisher**, if a budget of `2ε`
covers how far their runs can drift apart. -/
theorem Budget.dist_le (B : Budget init step₁ step₂ ε) {W₁ W₂ : AC.Converter AC.Interface.empty P}
    (h₁ : W₁.toRes = ⟨S, init, step₁⟩) (h₂ : W₂.toRes = ⟨S, init, step₂⟩)
    (D : AC.Converter P AC.Interface.verdict) : AC.dist D W₁ W₂ ≤ ε := by
  set q : 𝟙_ QSys ⟶ (𝟙_ QSys ⊗ D.State) ⊗ S :=
    (λ_ (𝟙_ QSys)).inv ≫ (((λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ D.init)) ⊗ₘ init)
  have hq : (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ init) ≫ (D.init ▷ S))) ≫
      (α_ (𝟙_ QSys) D.State S).inv = q := by
    simp only [q, tensorHom_def']
    monoidal
  have hobs : ∀ step, (AC.attach D ⟨S, init, step⟩).obs = AC.Accept.prob
      ((q ≫ AC.run ⟨S, init, step⟩ (D.answer ())) ≫ (α_ (AC.reg QSys Bool) D.State S).hom ≫
        (AC.reg QSys Bool ◁ AC.Affine.discard _) ≫ (ρ_ _).hom) := by
    intro step
    rw [← hq]
    simp only [AC.Resource.obs, AC.attach, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [AC.dist, AC.obs_comp, AC.obs_comp, h₁, h₂, hobs, hobs]
  refine (abs_prob_comp_sub_le _ _ _).trans ?_
  rw [stateOf_comp q (AC.run ⟨S, init, step₁⟩ _), stateOf_comp q (AC.run ⟨S, init, step₂⟩ _),
    CPTPMap.mat_coe_eq_apply_mat, CPTPMap.mat_coe_eq_apply_mat]
  have hs := B.start ((λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ D.init))
  calc _ ≤ (1 / 2 : ℝ) * B.μ _ (stateOf q).m := by
        gcongr
        exact B.run_le (D.answer ()) _ hs.1
    _ ≤ ε := by
        have : B.μ _ (stateOf q).m ≤ 2 * ε := hs.2
        linarith

end ACQuantum.QSys
