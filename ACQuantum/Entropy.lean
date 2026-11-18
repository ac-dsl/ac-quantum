/-
# Smooth min- and max-entropy

The entropies of Tomamichel and Leverrier's security proof of QKD (*A largely self-contained and complete
security proof for quantum key distribution*, Quantum 1, 14, 2017, arXiv:1506.08458 v3; *TL17* below), §2, on
physlib's matrices and states. In nats, physlib's convention: TL17 counts bits, and every statement used here
reads the same with `log` and `exp` for `log₂` and `2^·`.

* **Sub-normalized states** (TL17's `𝒮∙`), so that a state restricted to an event is one.
* **Generalized fidelity** and **purified distance** (TL17 Def. 1): smoothing uses the latter.
* **Min-entropy** (TL17 Def. 3), **max-entropy**, and their **smooth** versions (TL17 Def. 5).
* **Classical-quantum states** `∑ₓ |x⟩⟨x| ⊗ ρₓ`, given by their blocks `ρₓ`, and events on them.

Entropies take values in `EReal`, so none is junk: the min-entropy of the zero state is `⊤`, its max-entropy
`⊥`. TL17 smooths only with `ε < √(tr ρ)`, which keeps both finite; every statement about them assumes it.

TL17 defines the max-entropy through a purification, `H_max(A|B)_ρ := −H_min(A|C)_ρ` (Def. 4). Here it is
`log max_σ F(ρ_AB, 1_A ⊗ σ_B)`, with `F(ρ, τ) = (tr √(√ρ τ √ρ))²`: the same quantity, by the duality of König,
Renner and Schaffner (IEEE Trans. Inf. Theory 55, 2009), which scales to sub-normalized states. It chooses no
purification, and bounds on it come from bounds on a fidelity.
-/
import QuantumInfo.States.Mixed.MState
import QuantumInfo.ForMathlib.HermitianMat.Schatten
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

open HermitianMat
open scoped ComplexOrder

noncomputable section

namespace ACQuantum

variable {d A B X D : Type*} [Fintype d] [DecidableEq d] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

/-- **Sub-normalized** (TL17's `𝒮∙`): positive semi-definite, of trace at most one. -/
def SubNormalized (ρ : HermitianMat d ℂ) : Prop := 0 ≤ ρ ∧ ρ.trace ≤ (1 : ℝ)

/-- The **root fidelity** `tr √(√ρ σ √ρ)` (physlib's `MState.fidelity`, for any two matrices). -/
def rootFidelity (ρ σ : HermitianMat d ℂ) : ℝ := (σ.conj ρ.sqrt.mat).sqrt.trace

/-- The **generalized fidelity** of two sub-normalized states (TL17 eq. 2). -/
def genFidelity (ρ σ : HermitianMat d ℂ) : ℝ :=
  (rootFidelity ρ σ + √(1 - ρ.trace) * √(1 - σ.trace)) ^ 2

/-- The **purified distance** (TL17 Def. 1). -/
def purifiedDist (ρ σ : HermitianMat d ℂ) : ℝ := √(1 - genFidelity ρ σ)

/-- The sub-normalized states within purified distance `ε` of `ρ`: the ones smoothing ranges over. -/
def ball (ρ : HermitianMat d ℂ) (ε : ℝ) : Set (HermitianMat d ℂ) :=
  {ρ' | SubNormalized ρ' ∧ purifiedDist ρ' ρ ≤ ε}

/-- The **min-entropy** `H_min(A|B)_ρ` (TL17 Def. 3): the largest `λ` with `ρ_AB ≤ e^{-λ} 1_A ⊗ σ_B` for a
state `σ_B`. -/
def Hmin (ρ : HermitianMat (A × B) ℂ) : EReal :=
  ⨆ (l : ℝ) (_ : ∃ σ : MState B, ρ ≤ Real.exp (-l) • ((1 : HermitianMat A ℂ) ⊗ₖ σ.M)), (l : EReal)

/-- The **max-entropy** `H_max(A|B)_ρ = log max_σ F(ρ_AB, 1_A ⊗ σ_B)` (TL17 Def. 4, by duality: above). -/
def Hmax (ρ : HermitianMat (A × B) ℂ) : EReal :=
  ENNReal.log (⨆ σ : MState B, ENNReal.ofReal (rootFidelity ρ ((1 : HermitianMat A ℂ) ⊗ₖ σ.M) ^ 2))

/-- The **smooth min-entropy** `H^ε_min(A|B)_ρ` (TL17 Def. 5). -/
def HminSmooth (ε : ℝ) (ρ : HermitianMat (A × B) ℂ) : EReal := ⨆ ρ' ∈ ball ρ ε, Hmin ρ'

/-- The **smooth max-entropy** `H^ε_max(A|B)_ρ` (TL17 Def. 5). -/
def HmaxSmooth (ε : ℝ) (ρ : HermitianMat (A × B) ℂ) : EReal := ⨅ ρ' ∈ ball ρ ε, Hmax ρ'

/-! ## Classical-quantum states -/

/-- The **classical-quantum state** `∑ₓ |x⟩⟨x| ⊗ ρₓ`: classical on `X`, with blocks `ρ x`. Every state
classical on `X` is one. -/
def cq (ρ : X → HermitianMat D ℂ) : HermitianMat (X × D) ℂ :=
  ∑ x, HermitianMat.diagonal ℂ (Pi.single x 1) ⊗ₖ ρ x

/-- A cq state **restricted to an event** `Ω` (TL17's `ρ_{XD ∧ Ω}`, eq. 7): the blocks outside `Ω` removed. -/
def restrict (Ω : X → Prop) [DecidablePred Ω] (ρ : X → HermitianMat D ℂ) : X → HermitianMat D ℂ :=
  fun x => if Ω x then ρ x else 0

/-- The **probability of an event** in a cq state (TL17's `Pr[Ω]_ρ`, eq. 7). -/
def prob (Ω : X → Prop) [DecidablePred Ω] (ρ : X → HermitianMat D ℂ) : ℝ :=
  ∑ x, if Ω x then (ρ x).trace else 0

omit [Fintype D] in
/-- A cq state with diagonal blocks is diagonal: classical on both sides. -/
theorem cq_diagonal (p : X → D → ℝ) : (cq fun x => diagonal ℂ (p x)) = diagonal ℂ fun i => p i.1 i.2 := by
  ext1
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [cq, mat_finset_sum, Matrix.sum_apply, kronecker_mat, diagonal_mat, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy]

/-- The trace of a sum is the sum of the traces. -/
theorem trace_finset_sum {ι : Type*} (s : Finset ι) (f : ι → HermitianMat D ℂ) :
    (∑ i ∈ s, f i).trace = ∑ i ∈ s, (f i).trace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [trace_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, trace_add, ih]

/-- A cq state's trace is the sum of its blocks'. -/
theorem trace_cq (ρ : X → HermitianMat D ℂ) : (cq ρ).trace = ∑ x, (ρ x).trace := by
  simp only [cq, trace_finset_sum, trace_kronecker, trace_diagonal]
  simp [Pi.single_apply]

/-- Positive blocks make a positive cq state. -/
theorem cq_nonneg {ρ : X → HermitianMat D ℂ} (h : ∀ x, 0 ≤ ρ x) : 0 ≤ cq ρ :=
  Finset.sum_nonneg fun x _ => kronecker_nonneg (by
    rw [zero_le_iff, diagonal_mat]
    exact Matrix.PosSemidef.diagonal fun i => by simp only [Pi.single_apply]; split_ifs <;> simp) (h x)

/-! ## Max-entropy is at most the log of the support

TL17 bounds the max-entropy of the raw key given Bob's string by the log of the number of strings within the
tolerated distance of his (proof of Prop. 8, eqs. 83–86, by Rényi entropies). Here directly, from the fidelity
form: `F(ρ, τ) ≤ tr ρ · tr(Π τ)` for `Π` the support of `ρ` (Cauchy–Schwarz), and `tr(Π (1 ⊗ σ)) ≤ N`. -/

/-- **Cauchy–Schwarz for the root fidelity**: `tr √(√ρ τ √ρ) ≤ √(tr τ) √(tr ρ)`. -/
theorem rootFidelity_le {ρ τ : HermitianMat d ℂ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) :
    rootFidelity ρ τ ≤ √τ.trace * √ρ.trace := by
  have h2 : ρ.sqrt ^ (2 : ℝ) = ρ := by
    rw [sqrt_eq_cfc_rpow_half, ← rpow_eq_cfc, ← rpow_mul hρ, show (1 / 2 : ℝ) * 2 = 1 by norm_num, rpow_one]
  have := trace_rpow_conj_le hτ (sqrt_nonneg ρ) (α := 1 / 2) (p := 2) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) / 2 = 1 by norm_num, rpow_one, h2, show 2 * (1 / 2 : ℝ) = 1 by norm_num,
    Real.rpow_one, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at this
  unfold rootFidelity
  rwa [sqrt_eq_cfc_rpow_half, ← rpow_eq_cfc]

/-- The projector onto the support of a diagonal matrix. -/
abbrev suppD (p : d → ℝ) : HermitianMat d ℂ := diagonal ℂ fun i => if p i = 0 then 0 else 1

/-- The root fidelity sees only the support of a diagonal `ρ`. -/
theorem rootFidelity_diagonal_supp (p : d → ℝ) (τ : HermitianMat d ℂ) :
    rootFidelity (diagonal ℂ p) τ = rootFidelity (diagonal ℂ p) (τ.conj (suppD p).mat) := by
  have h : (diagonal ℂ p).sqrt.mat * (suppD p).mat = (diagonal ℂ p).sqrt.mat := by
    rw [sqrt, cfc_diagonal]
    simp only [diagonal_mat, Matrix.diagonal_mul_diagonal]
    refine congrArg (Matrix.diagonal (n := d) (α := ℂ)) (funext fun i => ?_)
    by_cases h : p i = 0 <;> simp [h]
  unfold rootFidelity
  rw [conj_conj, h]

/-- On a support with at most `N` values of `X` for each `y`, `1_X ⊗ σ` has trace at most `N`. -/
theorem trace_conj_supp_le (σ : MState D) (p : X × D → ℝ) {N : ℕ}
    (hN : ∀ y, (Finset.univ.filter fun x => p (x, y) ≠ 0).card ≤ N) :
    (((1 : HermitianMat X ℂ) ⊗ₖ σ.M).conj (suppD p).mat).trace ≤ N := by
  rw [trace_eq_re_trace, conj_apply_mat]
  simp [diagonal_mat, Matrix.trace, Matrix.diagonal_mul, Matrix.mul_diagonal, Fintype.sum_prod_type]
  have hr : ∀ y, 0 ≤ (σ.m y y).re := fun y =>
    (RCLike.nonneg_iff.mp ((HermitianMat.zero_le_iff.mp σ.nonneg).diag_nonneg (i := y))).1
  have h1 : ∑ y, (σ.m y y).re = 1 := by
    have := σ.tr
    rw [trace_eq_re_trace] at this
    simpa [Matrix.trace, Complex.re_sum] using this
  calc ∑ x, ∑ y, (if p (x, y) = 0 then 0 else if p (x, y) = 0 then 0 else σ.m y y).re
      = ∑ y, ((Finset.univ.filter fun x => p (x, y) ≠ 0).card : ℝ) * (σ.m y y).re := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
        exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all
    _ ≤ ∑ y, (N : ℝ) * (σ.m y y).re :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hN y) (hr y)
    _ = N := by rw [← Finset.mul_sum, h1, mul_one]

/-- **Max-entropy is at most the log of the support** (TL17 eq. 15, conditioned, the step of Prop. 8): for a
classical sub-normalized state `p` on `X × D`, if each `y` leaves at most `N` values of `x` possible, then
`H_max(X|D) ≤ log N`. -/
theorem Hmax_diagonal_le {p : X × D → ℝ} (hp : 0 ≤ p) (h1 : ∑ i, p i ≤ 1) {N : ℕ}
    (hN : ∀ y, (Finset.univ.filter fun x => p (x, y) ≠ 0).card ≤ N) :
    Hmax (diagonal ℂ p) ≤ ((Real.log N : ℝ) : EReal) := by
  have hρ : 0 ≤ diagonal ℂ p := HermitianMat.zero_le_iff.mpr <| by
    rw [diagonal_mat]
    exact Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (hp i)
  have hF : ∀ σ : MState D, rootFidelity (diagonal ℂ p) ((1 : HermitianMat X ℂ) ⊗ₖ σ.M) ^ 2 ≤ N := by
    intro σ
    rw [rootFidelity_diagonal_supp]
    have hτ := conj_nonneg (M := (suppD p).mat)
      (kronecker_nonneg (zero_le_one' (HermitianMat X ℂ)) σ.nonneg)
    calc _ ≤ (√(((1 : HermitianMat X ℂ) ⊗ₖ σ.M).conj (suppD p).mat).trace * √(diagonal ℂ p).trace) ^ 2 :=
          pow_le_pow_left₀ (trace_nonneg (sqrt_nonneg _)) (rootFidelity_le hρ hτ) 2
      _ = (((1 : HermitianMat X ℂ) ⊗ₖ σ.M).conj (suppD p).mat).trace * (diagonal ℂ p).trace := by
          rw [mul_pow, Real.sq_sqrt (trace_nonneg hτ), Real.sq_sqrt (trace_nonneg hρ)]
      _ ≤ N * 1 := mul_le_mul (trace_conj_supp_le σ p hN) (by rwa [trace_diagonal])
          (trace_nonneg hρ) (Nat.cast_nonneg _)
      _ = N := mul_one _
  unfold Hmax
  refine (ENNReal.log_monotone (iSup_le fun σ => ENNReal.ofReal_le_ofReal (hF σ))).trans ?_
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [h]
  · rw [ENNReal.log_ofReal_of_pos (by exact_mod_cast h)]

end ACQuantum
