/-
# The qubit

A qubit is the register for a bit. Its gates are unitary channels (`CPTPMap.ofUnitary`): the Hadamard,
the Paulis; measuring is pinching (`dephase`). The facts BB84 needs: the Hadamard is an involution, a
computational state through the Hadamard and measured is a fair coin, a uniformly random Pauli maps
any qubit to the maximally mixed state (the twirl), and the same for preparing and measuring in a basis.
-/
import ACQuantum.Uniform

set_option linter.unusedSimpArgs false

open CategoryTheory MonoidalCategory Matrix MatrixMap

noncomputable section

namespace ACQuantum.Qubit

open ACQuantum

/-- The qubit: the register for a bit. -/
abbrev Qb : QSys := AC.reg QSys Bool

/-- Sums over the qubit's basis, whatever `Fintype` instance it carries. -/
theorem sum_qb (f : Qb → ℂ) : ∑ x, f x = f true + f false := by
  rw [show (Finset.univ : Finset Qb) = {true, false} by ext x; cases x <;> simp,
    Finset.sum_pair (by simp)]

def hmat : Matrix Qb Qb ℂ := fun a b => ((Real.sqrt 2)⁻¹ : ℝ) * (if a && b then -1 else 1)

theorem hmat_conjTranspose : hmatᴴ = hmat := by
  ext a b; cases a <;> cases b <;> simp [hmat, Matrix.conjTranspose_apply]

theorem hmat_mul_self : hmat * hmat = 1 := by
  have h2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext a b
  simp only [hmat, Matrix.mul_apply, sum_qb, Matrix.one_apply]
  cases a <;> cases b <;> simp <;> linear_combination (2 : ℂ) * h2

def hU : 𝐔[Qb] := ⟨hmat, Matrix.mem_unitaryGroup_iff.mpr (by
  rw [Matrix.star_eq_conjTranspose, hmat_conjTranspose]; exact hmat_mul_self)⟩

/-- The Hadamard, as a channel on the qubit. -/
def had : Qb ⟶ Qb := CPTPMap.ofUnitary hU

/-- (b1) The Hadamard is an involution. -/
theorem had_had : had ≫ had = 𝟙 Qb := by
  apply QSys.hom_ext
  change QSys.mm (had ≫ had) = QSys.mm (𝟙 Qb)
  rw [QSys.mm_comp, QSys.mm_id]
  refine LinearMap.ext fun M => ?_
  show hmat * (hmat * M * hmatᴴ) * hmatᴴ = M
  rw [hmat_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmat_mul_self, Matrix.one_mul,
    Matrix.mul_assoc, hmat_mul_self, Matrix.mul_one]

/-- Measure the qubit in the computational basis, and leave the value in the register. -/
def dephase : Qb ⟶ Qb :=
  AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys) ((ρ_ Qb).inv ≫ (λ_ _).inv)
    (fun x => (λ_ _).hom ≫ AC.Register.point x)

/-- (b2) Prepare, Hadamard twice: the value prepared. -/
theorem prep_had_had (x : Bool) : (AC.Register.point x : 𝟙_ QSys ⟶ Qb) ≫ had ≫ had =
    AC.Register.point x := by
  rw [had_had, Category.comp_id]

theorem mm_point (x : Bool) (M : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) :
    QSys.mm (AC.Register.point x : 𝟙_ QSys ⟶ Qb) M =
      single (m := Qb) (n := Qb) x x (M PUnit.unit PUnit.unit) := by
  rw [QSys.register_point]
  exact @QSys.prepare_map Bool (Fintype.ofFinite Bool) (Classical.decEq Bool) x M

theorem card_qb : Fintype.card Qb = 2 :=
  (Fintype.card_congr (α := Qb) (β := Bool) (Equiv.refl Bool)).trans Fintype.card_bool

theorem sum_bool_any {M : Type*} [AddCommMonoid M] [Fintype Bool] (f : Bool → M) :
    ∑ x, f x = f true + f false := by convert Fintype.sum_bool f

theorem card_bool_any [Fintype Bool] : Fintype.card Bool = 2 := by convert Fintype.card_bool

theorem inv_sqrt_sq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem mm_unitary (U : 𝐔[Qb]) (M : Matrix Qb Qb ℂ) :
    QSys.mm (CPTPMap.ofUnitary U : Qb ⟶ Qb) M = U.val * M * U.valᴴ := rfl

theorem mm_had (M : Matrix Qb Qb ℂ) : QSys.mm had M = hmat * M * hmatᴴ := rfl

/-- (b3) A computational state, Hadamard, then measured: a fair coin. -/
theorem prep_had_dephase (x : Bool) : (AC.Register.point x : 𝟙_ QSys ⟶ Qb) ≫ had ≫ dephase =
    (ACLang.Uniform.unif (C := QSys) (X := Bool)) := by
  apply QSys.hom_ext
  change QSys.mm _ = QSys.mm _
  refine mm_ext fun i j => ?_
  obtain ⟨⟩ := i
  obtain ⟨⟩ := j
  simp only [QSys.mm_comp, LinearMap.comp_apply, dephase, QSys.register_case, QSys.mm_case,
    QSys.caseMap, mm_had, mm_point, LinearMap.sum_apply]
  ext a b
  cases x <;> cases a <;> cases b <;>
    simp [sum_qb, QSys.select, hmat, Matrix.mul_apply, Matrix.conjTranspose_apply, single_apply,
      QSys.mm_comp, QSys.mm_rightUnitor_inv, QSys.mm_leftUnitor_inv, QSys.mm_leftUnitor_hom,
      QSys.register_point, QSys.prepare_map, QSys.unif_eq, QSys.mm_unif,
      Matrix.sum_apply, QSys.invCard, card_qb, inv_sqrt_sq, sum_bool_any, card_bool_any,
      Complex.conj_ofReal, map_inv₀]

/-! ## (c) The Pauli twirl -/

def xmat : Matrix Qb Qb ℂ := fun a b => if a = !b then 1 else 0
def zmat : Matrix Qb Qb ℂ := fun a b => if a = b then (if a then -1 else 1) else 0

theorem xmat_unitary : xmat * star xmat = 1 := by
  ext a b; cases a <;> cases b <;> simp [xmat, Matrix.mul_apply, sum_qb, Matrix.star_apply]

theorem zmat_unitary : zmat * star zmat = 1 := by
  ext a b; cases a <;> cases b <;> simp [zmat, Matrix.mul_apply, sum_qb, Matrix.star_apply]

def xU : 𝐔[Qb] := ⟨xmat, Matrix.mem_unitaryGroup_iff.mpr xmat_unitary⟩
def zU : 𝐔[Qb] := ⟨zmat, Matrix.mem_unitaryGroup_iff.mpr zmat_unitary⟩

/-- The Pauli `X^a Z^b`, as a channel. -/
def pauli (ab : Bool × Bool) : Qb ⟶ Qb :=
  (if ab.2 then (CPTPMap.ofUnitary zU : Qb ⟶ Qb) else 𝟙 Qb) ≫
    (if ab.1 then (CPTPMap.ofUnitary xU : Qb ⟶ Qb) else 𝟙 Qb)

/-- (c) **The Pauli twirl**: a uniformly random Pauli, applied to a qubit, leaves the maximally mixed
state, whatever the qubit was. -/
theorem twirl : ACLang.sample (C := QSys) (Bool × Bool) pauli =
    AC.Affine.discard Qb ≫ (ACLang.Uniform.unif (C := QSys) (X := Bool)) := by
  apply QSys.hom_ext
  change QSys.mm _ = QSys.mm _
  rw [QSys.mm_sample, QSys.mm_comp]
  refine LinearMap.ext fun M => ?_
  ext a b
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, Matrix.smul_apply,
    Matrix.sum_apply, Fintype.sum_prod_type, sum_bool_any, QSys.invCard, card_bool_any]
  rw [show QSys.mm (ACLang.Uniform.unif (C := QSys) (X := Bool)) (QSys.mm (AC.Affine.discard Qb) M) a b =
    _ from by rw [QSys.unif_eq, QSys.mm_unif]]
  cases a <;> cases b <;>
    simp [pauli, xU, zU, xmat, zmat, QSys.mm_discard, Matrix.trace, Matrix.mul_apply, sum_qb,
      Matrix.conjTranspose_apply, mm_unitary, single_apply, sum_bool_any, card_bool_any]
  all_goals ring

/-! ## The Paulis are involutions: the pad decrypts -/

/-- The Pauli X, as a channel. -/
abbrev xC : Qb ⟶ Qb := CPTPMap.ofUnitary xU
/-- The Pauli Z, as a channel. -/
abbrev zC : Qb ⟶ Qb := CPTPMap.ofUnitary zU

theorem xmat_conjTranspose : xmatᴴ = xmat := by
  ext a b; cases a <;> cases b <;> simp [xmat, Matrix.conjTranspose_apply]

theorem zmat_conjTranspose : zmatᴴ = zmat := by
  ext a b; cases a <;> cases b <;> simp [zmat, Matrix.conjTranspose_apply]

theorem xmat_mul_self : xmat * xmat = 1 := by
  have := xmat_unitary; rwa [Matrix.star_eq_conjTranspose, xmat_conjTranspose] at this

theorem zmat_mul_self : zmat * zmat = 1 := by
  have := zmat_unitary; rwa [Matrix.star_eq_conjTranspose, zmat_conjTranspose] at this

theorem xC_xC : xC ≫ xC = 𝟙 Qb := by
  apply QSys.hom_ext
  change QSys.mm (xC ≫ xC) = QSys.mm (𝟙 Qb)
  rw [QSys.mm_comp, QSys.mm_id]
  refine LinearMap.ext fun M => ?_
  show xmat * (xmat * M * xmatᴴ) * xmatᴴ = M
  rw [xmat_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, xmat_mul_self, Matrix.one_mul,
    Matrix.mul_assoc, xmat_mul_self, Matrix.mul_one]

theorem zC_zC : zC ≫ zC = 𝟙 Qb := by
  apply QSys.hom_ext
  change QSys.mm (zC ≫ zC) = QSys.mm (𝟙 Qb)
  rw [QSys.mm_comp, QSys.mm_id]
  refine LinearMap.ext fun M => ?_
  show zmat * (zmat * M * zmatᴴ) * zmatᴴ = M
  rw [zmat_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, zmat_mul_self, Matrix.one_mul,
    Matrix.mul_assoc, zmat_mul_self, Matrix.mul_one]

/-- The inverse of `pauli ab`: the same gates, in the other order. -/
def unpauli (ab : Bool × Bool) : Qb ⟶ Qb :=
  (if ab.1 then xC else 𝟙 Qb) ≫ (if ab.2 then zC else 𝟙 Qb)

/-- **The quantum one-time pad decrypts**: with the same key, Bob undoes Alice. -/
theorem pauli_unpauli (ab : Bool × Bool) : pauli ab ≫ unpauli ab = 𝟙 Qb := by
  obtain ⟨a, b⟩ := ab
  cases a <;> cases b <;> simp [pauli, unpauli, xC_xC, zC_zC]
  change zC ≫ xC ≫ xC ≫ zC = 𝟙 Qb
  rw [← Category.assoc xC, xC_xC, Category.id_comp, zC_zC]

/-! ## BB84: preparing and measuring in a basis -/

/-- Change to the basis `θ`: the Hadamard if `θ`, nothing otherwise. -/
def basis (θ : Bool) : Qb ⟶ Qb := if θ then had else 𝟙 Qb

theorem basis_basis (θ : Bool) : basis θ ≫ basis θ = 𝟙 Qb := by
  cases θ <;> simp [basis, had_had]

/-- **Prepare** the bit `x` in the basis `θ`. -/
def prep (x θ : Bool) : 𝟙_ QSys ⟶ Qb := (AC.Register.point x : 𝟙_ QSys ⟶ Qb) ≫ basis θ

/-- **Measure** in the basis `θ`: change the basis back, then look. The outcome is left in the register. -/
def meas (θ : Bool) : Qb ⟶ Qb := basis θ ≫ dephase

/-- Looking at a register that holds a known value leaves it. -/
theorem point_dephase (x : Bool) : (AC.Register.point x : 𝟙_ QSys ⟶ Qb) ≫ dephase =
    AC.Register.point x := by
  unfold dephase
  rw [AC.Register.comp_case]
  have e : (AC.Register.point x : 𝟙_ QSys ⟶ Qb) ≫ (ρ_ Qb).inv ≫ (λ_ (Qb ⊗ 𝟙_ QSys)).inv =
      (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point x ▷ 𝟙_ QSys))) := by
    monoidal
  rw [e, ← AC.Register.comp_case, AC.Register.case_point]
  monoidal

/-- **Same basis: the bit comes back.** -/
theorem prep_meas_same (x θ : Bool) : prep x θ ≫ meas θ = AC.Register.point x := by
  unfold prep meas
  rw [Category.assoc, ← Category.assoc (basis θ), basis_basis, Category.id_comp, point_dephase]

/-- **Different basis: a fair coin.** -/
theorem prep_meas_diff (x θ θ' : Bool) (h : θ ≠ θ') :
    prep x θ ≫ meas θ' = (ACLang.Uniform.unif (C := QSys) (X := Bool)) := by
  unfold prep meas
  cases θ <;> cases θ' <;> first
    | exact absurd rfl h
    | (simp only [basis, ↓reduceIte, Bool.false_eq_true, Category.id_comp, Category.comp_id,
        Category.assoc]; exact prep_had_dephase x)

end ACQuantum.Qubit

end
