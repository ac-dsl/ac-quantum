/-
# Classical kernels as channels

A Markov kernel `κ : X → PMF Y` between finite systems is the channel that measures `X` in its basis,
draws `y` with probability `κ x y`, and prepares `|y⟩⟨y|`: its Kraus operators are `√κ(x)(y) · |y⟩⟨x|`.
It reads only the diagonal of its input and writes a diagonal, which is what classical code does to a
register; it preserves composition (`iota_comp`: `bind`), and sends the identity kernel to the pinching
of `X`, not to the identity channel, so `iota` is a functor onto the classical part of the model, not
into the model's identities.
-/
import ACQuantum.Register
import Mathlib.Probability.ProbabilityMassFunction.Basic

open CategoryTheory MonoidalCategory Matrix MatrixMap

noncomputable section

namespace ACQuantum.QSys

variable {X Y Z : QSys}

/-- The probability of `y` after `x`, as a real. -/
def wt (κ : X → PMF Y) (x : X) (y : Y) : ℝ := (κ x y).toReal

theorem wt_nonneg (κ : X → PMF Y) (x y) : 0 ≤ wt κ x y := ENNReal.toReal_nonneg

theorem sum_wt (κ : X → PMF Y) (x : X) : ∑ y, wt κ x y = 1 := by
  have h := (κ x).tsum_coe
  rw [tsum_fintype] at h
  simp only [wt]
  rw [← ENNReal.toReal_sum (fun y _ => PMF.apply_ne_top _ _), h]; simp

/-- Kraus operators of the kernel: `√κ(x)(y) · |y⟩⟨x|`. -/
def kraus (κ : X → PMF Y) : (X × Y) → Matrix Y X ℂ :=
  fun p => (Real.sqrt (wt κ p.1 p.2) : ℂ) • single p.2 p.1 1

theorem kraus_tp (κ : X → PMF Y) : ∑ p, (kraus κ p).conjTranspose * kraus κ p = 1 := by
  have h : ∀ p : X × Y, (kraus κ p).conjTranspose * kraus κ p =
      (wt κ p.1 p.2 : ℂ) • single p.1 p.1 (1 : ℂ) := by
    intro p
    simp only [kraus, Matrix.conjTranspose_smul, Matrix.conjTranspose_single, star_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.single_mul_single_same, mul_one, smul_smul]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (wt_nonneg κ _ _)]
  simp only [h, Fintype.sum_prod_type]
  simp_rw [← Finset.sum_smul]
  have h1 : ∀ x, ∑ y, (wt κ x y : ℂ) = 1 := fun x => by exact_mod_cast sum_wt κ x
  simp only [h1, one_smul]
  exact Matrix.sum_single_one

/-- **A kernel, as a channel.** -/
def iota (κ : X → PMF Y) : X ⟶ Y := CPTPMap.of_kraus_CPTPMap (kraus κ) (kraus_tp κ)

/-- **What ι does to a matrix**: the diagonal of the input, mixed by the kernel, written on a diagonal. -/
theorem mm_iota (κ : X → PMF Y) (M : Matrix X X ℂ) (a b : Y) :
    mm (iota κ) M a b = if a = b then ∑ x, (wt κ x a : ℂ) * M x x else 0 := by
  show (MatrixMap.of_kraus (kraus κ) (kraus κ)) M a b = _
  simp only [MatrixMap.of_kraus, LinearMap.coe_sum, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_apply, Matrix.sum_apply, kraus, Matrix.conjTranspose_smul, Matrix.conjTranspose_single,
    star_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  have e : ∀ x y, star (Real.sqrt (wt κ x y) : ℂ) * ((Real.sqrt (wt κ x y) : ℂ) *
      (single y x (1 : ℂ) * M * single x y (1 : ℂ)) a b) =
      (wt κ x y : ℂ) * (if y = a ∧ y = b then M x x else 0) := by
    intro x y
    rw [← mul_assoc, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (wt_nonneg κ _ _)]
    rw [Matrix.single_mul_mul_single]
    simp only [Matrix.single_apply, one_mul, mul_one]
  simp only [e]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    apply Finset.sum_congr rfl
    intro x _
    simp
  · have : ∀ y : Y, ¬(y = a ∧ y = b) := fun y h => hab (h.1.symm.trans h.2)
    simp [this, hab]

theorem wt_bind (κ : X → PMF Y) (ℓ : Y → PMF Z) (x : X) (z : Z) :
    wt (fun x => (κ x).bind ℓ) x z = ∑ y, wt κ x y * wt ℓ y z := by
  simp only [wt, PMF.bind_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun y _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp [ENNReal.toReal_mul]

/-- **ι is functorial**: composing channels is binding kernels. -/
theorem iota_comp (κ : X → PMF Y) (ℓ : Y → PMF Z) : iota κ ≫ iota ℓ = iota (fun x => (κ x).bind ℓ) := by
  apply hom_ext
  change mm (iota κ ≫ iota ℓ) = mm (iota _)
  refine LinearMap.ext fun M => ?_
  ext a b
  rw [mm_comp, LinearMap.comp_apply, mm_iota, mm_iota]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, mm_iota, wt_bind, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  · simp [hab]

end ACQuantum.QSys

end
