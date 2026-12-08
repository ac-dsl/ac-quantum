/-
# Budgets that a release spends

The budget of `ACQuantum.Release` that a protocol's secrecy usually needs: **the gap a release would open now**
(`releaseGap`), the trace distance between releasing the honest key (`r₁`) and the ideal one (`r₂`), the
distinguisher's memory beside. The distinguisher's own work cannot widen it (`releaseGap_map`), and a branch on a
register splits it (`releaseGap_branch`: splitting a matrix into a register's blocks does not raise its trace
norm, `sum_traceNorm_select_le`). So a protocol shows only two things (`Budget.ofRelease`):
- the gap starts within `2ε`;
- each of its steps spends at most what it closes. A step that commutes with the release spends nothing
  (`releaseGap_comm_le`).
-/
import ACQuantum.Release

open CategoryTheory MonoidalCategory

noncomputable section

namespace ACQuantum.QSys

variable {X L R : Type} [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- The block-diagonal matrix with the blocks `U x` along the register `X`, between `L` and `R`. -/
def blockAt (U : X → Matrix (L × R) (L × R) ℂ) : Matrix (L × (X × R)) (L × (X × R)) ℂ :=
  fun i j => if i.2.1 = j.2.1 then U i.2.1 (i.1, i.2.2) (j.1, j.2.2) else 0

theorem blockAt_mem_unitaryGroup (U : X → Matrix (L × R) (L × R) ℂ)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (L × R) ℂ) : blockAt U ∈ Matrix.unitaryGroup (L × (X × R)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨l, x, r⟩ ⟨l', x', r'⟩
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (hU x)) (l, r)) (l', r')
  simp only [Matrix.mul_apply, Matrix.star_apply, blockAt, Fintype.sum_prod_type] at h ⊢
  by_cases hx : x = x'
  · subst hx
    simp only [Matrix.one_apply, Prod.mk.injEq, true_and]
    rw [Finset.sum_comm, Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy])
      (by simp)]
    simp only [Matrix.one_apply, Prod.mk.injEq] at h
    rw [← h]
    simp only [ite_true]
  · simp only [Matrix.one_apply, Prod.mk.injEq, hx, false_and, and_false, ite_false]
    refine Finset.sum_eq_zero fun l'' _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun r'' _ => ?_
    by_cases h1 : x = y
    · subst h1
      have : ¬ x' = x := fun e => hx e.symm
      simp [this]
    · simp [h1]

/-- **Splitting a matrix into the blocks of a register does not raise its trace norm.** -/
theorem sum_traceNorm_select_le [Nonempty X] (N : Matrix (L × (X × R)) (L × (X × R)) ℂ) :
    ∑ x, (select (L := L) (R := R) x N).traceNorm ≤ N.traceNorm := by
  classical
  choose U hU using fun x => (Matrix.traceNorm_eq_max_re_tr_U (select (L := L) (R := R) x N)).1
  have hmem := blockAt_mem_unitaryGroup (fun x => (U x).val) fun x => by convert (U x).2
  have hle := (Matrix.traceNorm_eq_max_re_tr_U N).2 ⟨⟨blockAt fun x => (U x).val, by convert hmem⟩, rfl⟩
  refine le_trans (le_of_eq ?_) hle
  rw [← Finset.sum_congr rfl fun x _ => hU x, ← Complex.re_sum]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, blockAt, select, MatrixMap.submatrix,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply, Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  exact Finset.sum_comm


/-! ## Budgets a release spends -/

variable {P : AC.Interface QSys} {S T : QSys} (r₁ r₂ : S ⟶ T)

/-- **The gap a release would open now**: the trace distance between releasing by `r₁` and by `r₂`, the
distinguisher's memory beside. -/
def releaseGap (A : QSys) (σ : Matrix (A ⊗ S : QSys) (A ⊗ S : QSys) ℂ) : ℝ :=
  (mm (A ◁ r₁) σ - mm (A ◁ r₂) σ).traceNorm

/-- The distinguisher's own work does not widen the gap. -/
theorem releaseGap_map {A A' : QSys} (f : A ⟶ A') {σ : Matrix (A ⊗ S : QSys) (A ⊗ S : QSys) ℂ}
    (hσ : σ.IsHermitian) : releaseGap r₁ r₂ A' (mm (f ▷ S) σ) ≤ releaseGap r₁ r₂ A σ := by
  have e : ∀ r : S ⟶ T, mm (A' ◁ r) (mm (f ▷ S) σ) = mm (f ▷ T) (mm (A ◁ r) σ) := by
    intro r
    rw [← LinearMap.comp_apply, ← mm_comp, ← LinearMap.comp_apply, ← mm_comp, whisker_exchange]
  unfold releaseGap
  rw [e, e, ← map_sub]
  exact traceNorm_mm_le _ ((isHermitian_mm _ hσ).sub (isHermitian_mm _ hσ))


omit [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] in
/-- Work on the state commutes with a branch of the distinguisher's. -/
theorem branchMM_whiskerLeft {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {A L R : QSys}
    (f : A ⟶ L ⊗ (sys X ⊗ R)) (r : S ⟶ T) (x : X) (σ : Matrix (A ⊗ S : QSys) (A ⊗ S : QSys) ℂ) :
    mm ((L ⊗ R) ◁ r) (branchMM (S := S) f x σ) = branchMM (S := T) f x (mm (A ◁ r) σ) := by
  have hG : (f ▷ S) ≫ (α_ L (sys X ⊗ R) S).hom ≫ (L ◁ (α_ (sys X) R S).hom) ≫
      (L ◁ (sys X ◁ (R ◁ r))) =
      (A ◁ r) ≫ (f ▷ T) ≫ (α_ L (sys X ⊗ R) T).hom ≫ (L ◁ (α_ (sys X) R T).hom) := by
    rw [← Category.assoc (A ◁ r), whisker_exchange]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← associator_naturality_right]
    simp only [MonoidalCategory.whiskerLeft_comp, ← associator_naturality_right_assoc]
  simp only [branchMM, LinearMap.comp_apply]
  rw [← LinearMap.comp_apply (mm ((L ⊗ R) ◁ r)), ← mm_comp, ← associator_inv_naturality_right, mm_comp,
    LinearMap.comp_apply]
  congr 1
  rw [mm_whiskerLeft, ← LinearMap.comp_apply, ← select_natural]
  simp only [LinearMap.comp_apply]
  congr 1
  have hX : MatrixMap.kron (MatrixMap.id X ℂ) (mm (R ◁ r)) = mm (sys X ◁ (R ◁ r)) :=
    (mm_whiskerLeft (sys X) (R ◁ r)).symm
  have hL : MatrixMap.kron (MatrixMap.id L.carrier ℂ) (mm (sys X ◁ (R ◁ r))) =
      mm (L ◁ (sys X ◁ (R ◁ r))) := (mm_whiskerLeft L (sys X ◁ (R ◁ r))).symm
  rw [hX, hL, ← LinearMap.comp_apply, ← mm_comp, ← LinearMap.comp_apply, ← mm_comp]
  exact congrArg (fun g => mm g σ) (by simpa only [Category.assoc] using hG)

/-- A branch on a register splits the gap. -/
theorem releaseGap_branch {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {A L R : QSys}
    (f : A ⟶ L ⊗ (sys X ⊗ R)) {σ : Matrix (A ⊗ S : QSys) (A ⊗ S : QSys) ℂ} (hσ : σ.IsHermitian) :
    ∑ x, releaseGap r₁ r₂ (L ⊗ R) (branchMM (S := S) f x σ) ≤ releaseGap r₁ r₂ A σ := by
  have e : ∀ (r : S ⟶ T) (x : X), mm ((L ⊗ R) ◁ r) (branchMM (S := S) f x σ) =
      mm (α_ L R T).inv (select x (mm ((f ▷ T) ≫ (α_ L (sys X ⊗ R) T).hom ≫ (L ◁ (α_ (sys X) R T).hom))
        (mm (A ◁ r) σ))) := fun r x => branchMM_whiskerLeft f r x σ
  set Δ := mm (A ◁ r₁) σ - mm (A ◁ r₂) σ
  have hΔ : Δ.IsHermitian := (isHermitian_mm _ hσ).sub (isHermitian_mm _ hσ)
  set G := (f ▷ T) ≫ (α_ L (sys X ⊗ R) T).hom ≫ (L ◁ (α_ (sys X) R T).hom)
  have hGΔ : (mm G Δ).IsHermitian := isHermitian_mm _ hΔ
  unfold releaseGap
  simp only [e, ← map_sub]
  calc ∑ x, (mm (α_ L R T).inv (select x (mm G Δ))).traceNorm
      ≤ ∑ x, (select x (mm G Δ)).traceNorm := Finset.sum_le_sum fun x _ =>
        traceNorm_mm_le _ (hGΔ.submatrix _)
    _ ≤ (mm G Δ).traceNorm := sum_traceNorm_select_le _
    _ ≤ Δ.traceNorm := traceNorm_mm_le _ hΔ


/-- **A step that commutes with the release does not widen the gap**: `s'` is the step beside what the release
produced. -/
theorem releaseGap_comm_le {A A' : QSys} (s : A ⊗ S ⟶ A' ⊗ S) (s' : A ⊗ T ⟶ A' ⊗ T)
    (h₁ : s ≫ (A' ◁ r₁) = (A ◁ r₁) ≫ s') (h₂ : s ≫ (A' ◁ r₂) = (A ◁ r₂) ≫ s')
    {σ : Matrix (A ⊗ S : QSys) (A ⊗ S : QSys) ℂ} (hσ : σ.IsHermitian) :
    releaseGap r₁ r₂ A' (mm s σ) ≤ releaseGap r₁ r₂ A σ := by
  have e : ∀ r : S ⟶ T, s ≫ (A' ◁ r) = (A ◁ r) ≫ s' → mm (A' ◁ r) (mm s σ) = mm s' (mm (A ◁ r) σ) := by
    intro r h
    rw [← LinearMap.comp_apply, ← mm_comp, h, mm_comp, LinearMap.comp_apply]
  unfold releaseGap
  rw [e r₁ h₁, e r₂ h₂, ← map_sub]
  exact traceNorm_mm_le _ ((isHermitian_mm _ hσ).sub (isHermitian_mm _ hσ))

omit [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] in
/-- A branch of a Hermitian state is Hermitian. -/
theorem branchMM_isHermitian {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {A L R : QSys}
    (f : A ⟶ L ⊗ (sys X ⊗ R)) {σ : Matrix (A ⊗ S : QSys) (A ⊗ S : QSys) ℂ} (h : σ.IsHermitian) (x : X) :
    (branchMM (S := S) f x σ).IsHermitian := by
  simp only [branchMM, LinearMap.comp_apply]
  exact isHermitian_mm _ ((isHermitian_mm _ h).submatrix _)

variable {init : 𝟙_ QSys ⟶ S} {step₁ step₂ : ∀ i, P.In i ⊗ S ⟶ P.Out i ⊗ S} {ε : ℝ}

/-- **A budget from a release**: the gap a release would open now. It is the budget when it starts within `2ε` and
every step spends at most the gap it closes; the distinguisher's own work and its branches are covered once,
here. -/
def Budget.ofRelease
    (hstart : ∀ {A} (τ : 𝟙_ QSys ⟶ A), releaseGap r₁ r₂ A (stateOf ((λ_ _).inv ≫ (τ ⊗ₘ init))).m ≤ 2 * ε)
    (hstep : ∀ i (X : QSys) σ, σ.IsHermitian →
      (stepMM step₁ i X σ - stepMM step₂ i X σ).traceNorm + releaseGap r₁ r₂ _ (stepMM step₂ i X σ) ≤
        releaseGap r₁ r₂ _ σ) :
    Budget init step₁ step₂ ε where
  Reach _ σ := σ.IsHermitian
  μ := releaseGap r₁ r₂
  herm _ h := h
  nonneg _ _ := Matrix.traceNorm_nonneg _
  start τ := ⟨(stateOf _).M.H, hstart τ⟩
  map f _ h := ⟨isHermitian_mm _ h, releaseGap_map r₁ r₂ f h⟩
  branch f _ h := ⟨branchMM_isHermitian f h, releaseGap_branch r₁ r₂ f h⟩
  step i X _ h := ⟨isHermitian_mm _ h, hstep i X _ h⟩

/-- **A budget from a release, on the states a map fixes** (`pin`, typically a pinch of the classical fields no step
writes: they stay classical). As `ofRelease`, but a step need only spend within the gap on those states: the start
is among them, and the distinguisher's work, its branches and the ideal steps keep them there. -/
def Budget.ofReleaseFix (pin : S ⟶ S) (hinit : init ≫ pin = init)
    (hcomm : ∀ i, step₂ i ≫ (P.Out i ◁ pin) = (P.In i ◁ pin) ≫ step₂ i)
    (hstart : ∀ {A} (τ : 𝟙_ QSys ⟶ A), releaseGap r₁ r₂ A (stateOf ((λ_ _).inv ≫ (τ ⊗ₘ init))).m ≤ 2 * ε)
    (hstep : ∀ i (X : QSys) σ, σ.IsHermitian → mm ((X ⊗ P.In i) ◁ pin) σ = σ →
      (stepMM step₁ i X σ - stepMM step₂ i X σ).traceNorm + releaseGap r₁ r₂ _ (stepMM step₂ i X σ) ≤
        releaseGap r₁ r₂ _ σ) :
    Budget init step₁ step₂ ε where
  Reach A σ := σ.IsHermitian ∧ mm (A ◁ pin) σ = σ
  μ := releaseGap r₁ r₂
  herm _ h := h.1
  nonneg _ _ := Matrix.traceNorm_nonneg _
  start τ := by
    refine ⟨⟨(stateOf _).M.H, ?_⟩, hstart τ⟩
    rw [← CPTPMap.mat_coe_eq_apply_mat, ← stateOf_comp, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, hinit]
  map f _ h := by
    refine ⟨⟨isHermitian_mm _ h.1, ?_⟩, releaseGap_map r₁ r₂ f h.1⟩
    rw [← LinearMap.comp_apply, ← mm_comp, ← whisker_exchange, mm_comp, LinearMap.comp_apply, h.2]
  branch f _ h := ⟨fun x => ⟨branchMM_isHermitian f h.1 x, by rw [branchMM_whiskerLeft, h.2]⟩,
    releaseGap_branch r₁ r₂ f h.1⟩
  step i X σ h := by
    refine ⟨⟨isHermitian_mm _ h.1, ?_⟩, hstep i X σ h.1 h.2⟩
    have e : ((α_ X (P.In i) S).hom ≫ (X ◁ step₂ i) ≫ (α_ X (P.Out i) S).inv) ≫ ((X ⊗ P.Out i) ◁ pin) =
        ((X ⊗ P.In i) ◁ pin) ≫ (α_ X (P.In i) S).hom ≫ (X ◁ step₂ i) ≫ (α_ X (P.Out i) S).inv := by
      simp only [Category.assoc, ← associator_inv_naturality_right]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, hcomm, MonoidalCategory.whiskerLeft_comp_assoc,
        associator_naturality_right_assoc]
    rw [stepMM, ← LinearMap.comp_apply, ← mm_comp, e, mm_comp, LinearMap.comp_apply, h.2]

end ACQuantum.QSys
