import ACQuantum.Entropy

/-! Purified-distance symmetry for sub-normalized states (gap G0 of ac-bb84's former `plans/post_secure.md`, gate P3b). -/

open HermitianMat
open scoped ComplexOrder

namespace ACQuantum

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The root fidelity of two (sub-normalized) states equals the trace norm of the product of their
square roots. -/
theorem rootFidelity_eq_traceNorm {ρ σ : HermitianMat d ℂ} (_hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    rootFidelity ρ σ = (σ.sqrt.mat * ρ.sqrt.mat).traceNorm := by
  open MatrixOrder in
  rw [rootFidelity, HermitianMat.sqrt_eq_cfc_rpow_half, HermitianMat.trace_eq_re_trace,
    Matrix.traceNorm, CFC.sqrt_eq_rpow]
  change RCLike.re (((σ.conj ρ.sqrt.mat) ^ (1 / 2 : ℝ)).mat.trace) = _
  rw [show ((σ.conj ρ.sqrt.mat) ^ (1 / 2 : ℝ)).mat =
      ((σ.conj ρ.sqrt.mat).mat) ^ (1 / 2 : ℝ) by
    rw [HermitianMat.rpow_eq_cfc, HermitianMat.mat_cfc, CFC.rpow_eq_cfc_real (ha := by positivity)]]
  simp [HermitianMat.conj_apply_mat, Matrix.mul_assoc, (HermitianMat.sqrt_sq hσ).symm]

/-- Root fidelity is symmetric (for PSD matrices). -/
theorem rootFidelity_comm {ρ σ : HermitianMat d ℂ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    rootFidelity ρ σ = rootFidelity σ ρ := by
  rw [rootFidelity_eq_traceNorm hρ hσ, rootFidelity_eq_traceNorm hσ hρ]
  have h : σ.sqrt.mat * ρ.sqrt.mat = (ρ.sqrt.mat * σ.sqrt.mat).conjTranspose := by
    rw [Matrix.conjTranspose_mul]
    simp [HermitianMat.conjTranspose_mat]
  rw [h, Matrix.traceNorm_conjTranspose]

/-- The generalized fidelity of two PSD (sub-normalized) states is symmetric. -/
theorem genFidelity_comm {ρ σ : HermitianMat d ℂ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    genFidelity ρ σ = genFidelity σ ρ := by
  unfold genFidelity
  rw [rootFidelity_comm hρ hσ, mul_comm (√(1 - ρ.trace)) (√(1 - σ.trace))]

/-- The purified distance of two PSD (sub-normalized) states is symmetric. -/
theorem purifiedDist_comm {ρ σ : HermitianMat d ℂ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    purifiedDist ρ σ = purifiedDist σ ρ := by
  unfold purifiedDist
  rw [genFidelity_comm hρ hσ]

/-- Sub-normalized states (trace ≤ 1) in particular have symmetric generalized fidelity. -/
theorem genFidelity_comm_subnormal {ρ σ : HermitianMat d ℂ}
    (hρ : SubNormalized ρ) (hσ : SubNormalized σ) :
    genFidelity ρ σ = genFidelity σ ρ :=
  genFidelity_comm hρ.1 hσ.1

/-- Sub-normalized states in particular have symmetric purified distance. -/
theorem purifiedDist_comm_subnormal {ρ σ : HermitianMat d ℂ}
    (hρ : SubNormalized ρ) (hσ : SubNormalized σ) :
    purifiedDist ρ σ = purifiedDist σ ρ :=
  purifiedDist_comm hρ.1 hσ.1

end ACQuantum
