/-
# Uniform sampling, quantumly

`ACLang.Uniform` at `QSys`. The register for `X` prepared uniformly at random is the maximally mixed
state of that register — the classical mixture `N⁻¹ Σₓ |x⟩⟨x|`, prepared as `N⁻¹ Σₓ` of the
preparations of each value. Looking at it and branching is then the average of the branches
(`mm_sampleWith`), and every law of `Uniform` is a statement about finite sums.
-/
import ACLang.Target.Sample
import ACQuantum.Register

open CategoryTheory MonoidalCategory MatrixMap Matrix Kronecker
open scoped ComplexOrder

noncomputable section

namespace ACQuantum.QSys

attribute [local instance] Fintype.ofFinite
open scoped Classical

variable {X : Type} [Finite X] [Nonempty X]
/-- `N⁻¹`, as a complex number. -/
abbrev invCard (X : Type) [Fintype X] : ℂ := ((Fintype.card X : ℝ)⁻¹ : ℝ)
theorem invCard_mul_card (X : Type) [Fintype X] [Nonempty X] :
    invCard X * (Fintype.card X : ℂ) = 1 := by
  have : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [invCard, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ this,
    Complex.ofReal_one]
/-- The maximally mixed register, as a matrix map out of the one-point system. -/
def unifMap (X : Type) [Fintype X] [DecidableEq X] : MatrixMap (PUnit : Type) X ℂ :=
  ∑ x : X, invCard X • MatrixMap.conj (ket x)
theorem unifMap_apply {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (M : Matrix (PUnit : Type) (PUnit : Type) ℂ) :
    unifMap X M = ∑ x : X, invCard X • single x x (M PUnit.unit PUnit.unit) := by
  rw [unifMap, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [LinearMap.smul_apply]
  congr 1
  exact prepare_map x M
/-- **The register for `X`, prepared uniformly at random**: the maximally mixed state. -/
def unif (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] : CPTPMap PUnit X where
  toLinearMap := unifMap X
  cp := MatrixMap.IsCompletelyPositive.finset_sum fun _ =>
    (MatrixMap.conj_isCompletelyPositive _).smul
      (Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _)))
  TP M := by
    show (unifMap X M).trace = M.trace
    rw [unifMap_apply, Matrix.trace_sum]
    simp only [Matrix.trace_smul, Matrix.trace_single_eq_same, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, smul_eq_mul]
    rw [← mul_assoc, mul_comm (Fintype.card X : ℂ), invCard_mul_card, one_mul]
    simp [Matrix.trace]

/-- Keeping the block at `x` of a freshly drawn register: the input, weighted by `N⁻¹`. -/
theorem select_unif {A : QSys} (x : X) :
    select (L := PUnit) (R := A) x ∘ₗ
        mm ((λ_ A).inv ≫ ((unif X : 𝟙_ QSys ⟶ sys X) ▷ A) ≫ (λ_ (sys X ⊗ A)).inv) =
      invCard X • mm (λ_ A).inv := by
  refine mm_ext fun i j => ?_
  simp only [mm_comp, mm_whiskerRight, mm_leftUnitor_inv, LinearMap.comp_apply,
    LinearMap.smul_apply, submatrix_mm_apply]
  ext ⟨u, a⟩ ⟨u', a'⟩
  simp only [select, submatrix_mm_apply, Matrix.submatrix_apply, Matrix.smul_apply]
  rw [submatrix_single_equiv]
  erw [single_pair (PUnit.unit : PUnit) PUnit.unit i j, kron_map_of_kron_state]
  show ((unifMap X (single PUnit.unit PUnit.unit 1)) ⊗ₖ (single i j 1 : Matrix A A ℂ)) (x, a) (x, a') = _
  rw [unifMap_apply]
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, single_apply, Equiv.punitProd]

/-- **Drawing, then branching, is the average of the branches.** -/
theorem mm_sampleWith {A D : QSys} (g : X → (A ⟶ D)) :
    mm (ACLang.sampleWith (unif X : 𝟙_ QSys ⟶ AC.reg QSys X) g) =
      invCard X • ∑ x, mm (g x) := by
  show caseMap _ _ = _
  unfold caseMap
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  erw [select_unif (A := A) x]
  rw [LinearMap.comp_smul, ← mm_comp, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The average of a constant is that constant. -/
theorem smul_sum_const {A D : QSys} (f : A ⟶ D) : invCard X • ∑ _x : X, mm f = mm f := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    invCard_mul_card, one_smul]

/-- Acceptance, read through the matrix map: the diagonal entry at `true` of the verdict's state. -/
theorem prob_eq (p : 𝟙_ QSys ⟶ AC.reg QSys Bool) :
    AC.Accept.prob p = ((mm p) (default : MState PUnit).m true true).re := by
  show ((verdictState p).m true true).re = _
  simp only [verdictState]
  rw [CPTPMap.mat_coe_eq_apply_mat]

@[instance_reducible] noncomputable def uniformOf (X : Type) [Finite X] [Nonempty X] : ACLang.Uniform QSys X where
  unif := unif X
  sample_perm e {_ _} g := hom_ext (by
    show mm _ = mm _
    rw [mm_sampleWith, mm_sampleWith]
    congr 1
    exact Equiv.sum_comp e (fun x => mm (g x)))
  whiskerLeft_sample E {_ _} g := hom_ext (by
    show mm _ = mm _
    rw [mm_whiskerLeft, mm_sampleWith, mm_sampleWith, MatrixMap.kron_smul, kron_sum_right]
    rfl)
  sample_const f := hom_ext (by show mm _ = mm _; rw [mm_sampleWith]; exact smul_sum_const f)
  prob_sample g := by
    rw [prob_eq, mm_sampleWith]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    rw [invCard, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inv_mul_eq_div, prob_eq]

/-- The uniform draw, for any `Fintype` instance on `X` (a subsingleton): the instance generated code
and the physlib bridge each bring their own. -/
noncomputable instance (X : Type) [inst : Fintype X] [Nonempty X] : ACLang.Uniform QSys X := by
  haveI := Finite.of_fintype X
  obtain rfl : inst = Fintype.ofFinite X := Subsingleton.elim _ _
  exact uniformOf X

/-- The maximally mixed register, as a map on matrices. -/
@[simp] theorem mm_unif (X : Type) [Finite X] [Nonempty X] (M : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) :
    mm (X := 𝟙_ QSys) (Y := AC.reg QSys X) (unif X) M =
      (∑ x : X, invCard X • single x x (M PUnit.unit PUnit.unit) : Matrix (AC.reg QSys X) (AC.reg QSys X) ℂ) :=
  unifMap_apply M

/-- The model's uniform register is the maximally mixed state, whatever `Fintype` instance the draw
is stated with. -/
@[simp] theorem unif_eq (X : Type) [inst : Fintype X] [Nonempty X] :
    (ACLang.Uniform.unif : 𝟙_ QSys ⟶ AC.reg QSys X) =
      @unif X (Fintype.ofFinite X) (Classical.decEq X) _ := by
  have := Finite.of_fintype X
  obtain rfl : inst = Fintype.ofFinite X := Subsingleton.elim _ _
  rfl

/-- **A draw is the average of its branches**, for whatever `Fintype` instance the draw is stated
with. -/
@[simp] theorem mm_sample (X : Type) [inst : Fintype X] [Nonempty X] {A D : QSys}
    (g : X → (A ⟶ D)) : mm (ACLang.sample X g) = invCard X • ∑ x, mm (g x) := by
  have := Finite.of_fintype X
  obtain rfl : inst = Fintype.ofFinite X := Subsingleton.elim _ _
  exact mm_sampleWith g

end ACQuantum.QSys

end
