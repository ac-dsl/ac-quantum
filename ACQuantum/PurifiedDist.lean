/-
# Fidelity and purified-distance toolkit (`PurifiedDist.lean`)

Establishes the quantum-information foundation needed to discharge `LeftoverHash`, `DataProcessing`,
`ChainRule`, and `RestrictEvent` in `ACQuantum` (from Lean's standard axioms only, with zero
dependence on `physlib`'s sorryful `States/Mixed/Fidelity`):

1. **Trace-norm / Frobenius Cauchy–Schwarz** (`traceNorm_mul_le_frobenius`):
   `‖A * B‖₁ ≤ √(tr(Aᴴ A).re) · √(tr(Bᴴ B).re)` via `physlib`'s `schattenNorm_mul_le`.
2. **Uhlmann's theorem** (`norm_trace_conjTranspose_mul_le_rootFidelity`,
   `exists_unitary_trace_eq_rootFidelity`): for any PSD `ρ, σ`,
   `rootFidelity ρ σ = max { |tr(Aᴴ B)| : A Aᴴ = ρ, B Bᴴ = σ }`.
3. **Monotonicity under CPTP maps & contractions** (`rootFidelity_le_map`, `purifiedDist_map_le`,
   `purifiedDist_conj_proj_le`).
4. **Fuchs–van de Graaf for sub-normalized states** (`half_traceNorm_sub_le_purifiedDist`):
   `(1 / 2) * ‖ρ - σ‖₁ ≤ purifiedDist ρ σ`.
5. **Uhlmann's extension lemma** (`purifiedDist_exists_extension_traceRight`,
   `purifiedDist_exists_extension_traceLeft`): any sub-normalized state close to a marginal lifts to
   a sub-normalized extension at the same (or smaller) purified distance.
-/
import ACQuantum.Fidelity
import ACQuantum.Distance
import QuantumInfo.Channels.CPTP

open HermitianMat
open scoped Matrix ComplexOrder

noncomputable section

namespace ACQuantum

/-! ## 1. Trace-norm / Frobenius Cauchy–Schwarz -/

section FrobeniusCS

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem schattenNorm_one_eq_traceNorm (A : Matrix d d ℂ) :
    schattenNorm A 1 = A.traceNorm := by
  have h1 := schattenNorm_rpow_eq_sum_singularValues A (p := 1) zero_lt_one
  simp only [Real.rpow_one] at h1
  rw [h1, Matrix.traceNorm_eq_sum_singularValues]

theorem schattenNorm_two_sq_eq_trace (A : Matrix d d ℂ) :
    schattenNorm A 2 ^ 2 = (Aᴴ * A).trace.re := by
  have h2 := schattenNorm_rpow_eq_sum_singularValues A (p := 2) (by norm_num)
  have hH : (Aᴴ * A).IsHermitian := by
    simpa using Matrix.isHermitian_mul_conjTranspose_self A.conjTranspose
  have htr : (Aᴴ * A).trace.re = ∑ i : d, hH.eigenvalues i := by
    have hsum := hH.sum_eigenvalues_eq_trace
    have := congrArg Complex.re hsum
    simpa using this.symm
  rw [show schattenNorm A 2 ^ 2 = schattenNorm A 2 ^ (2 : ℝ) from (Real.rpow_two _).symm, h2, htr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.rpow_two]
  simpa [singularValues] using Real.sq_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A i)

theorem schattenNorm_two_eq_sqrt_trace (A : Matrix d d ℂ) :
    schattenNorm A 2 = √((Aᴴ * A).trace.re) := by
  rw [← schattenNorm_two_sq_eq_trace A, Real.sqrt_sq (schattenNorm_nonneg A 2)]

/-- **Cauchy–Schwarz for the trace norm**: `‖A * B‖₁ ≤ ‖A‖₂ · ‖B‖₂`. -/
theorem traceNorm_mul_le_frobenius (A B : Matrix d d ℂ) :
    (A * B).traceNorm ≤ √((Aᴴ * A).trace.re) * √((Bᴴ * B).trace.re) := by
  rw [← schattenNorm_one_eq_traceNorm, ← schattenNorm_two_eq_sqrt_trace A,
    ← schattenNorm_two_eq_sqrt_trace B]
  exact schattenNorm_mul_le A B zero_lt_one (by norm_num) (by norm_num) (by norm_num)

/-- Trace of `Aᴴ * A` has nonnegative real part. -/
theorem trace_conjTranspose_mul_self_re_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : 0 ≤ (Aᴴ * A).trace.re := by
  have h : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  exact (RCLike.nonneg_iff.mp h.trace_nonneg).1

/-- `A * Aᴴ = 0 → A = 0` for rectangular complex matrices. -/
theorem eq_zero_of_mul_conjTranspose_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} (h : A * Aᴴ = 0) : A = 0 := by
  have h' : (Aᴴ)ᴴ * Aᴴ = 0 := by simpa using h
  have h0 : Aᴴ = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp h'
  simpa using congrArg Matrix.conjTranspose h0

end FrobeniusCS

/-! ## 2. Support projector and pseudoinverse square root -/

section PinvSqrt

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Moore–Penrose pseudoinverse of `√ρ`. -/
def pinvSqrt (ρ : HermitianMat d ℂ) : HermitianMat d ℂ :=
  ρ.cfc fun x => if x = 0 then 0 else (Real.sqrt x)⁻¹

/-- Orthogonal projector onto the support (range) of `ρ`. -/
def suppProj (ρ : HermitianMat d ℂ) : HermitianMat d ℂ :=
  ρ.cfc fun x => if x = 0 then 0 else 1

theorem suppProj_nonneg (ρ : HermitianMat d ℂ) : 0 ≤ suppProj ρ := by
  rw [suppProj, HermitianMat.cfc_nonneg_iff]
  intro i
  split_ifs <;> norm_num

theorem suppProj_le_one (ρ : HermitianMat d ℂ) : suppProj ρ ≤ 1 := by
  rw [HermitianMat.le_iff, ← HermitianMat.zero_le_iff]
  have h1 : (1 : HermitianMat d ℂ) = ρ.cfc (fun _ => (1 : ℝ)) := by simp
  rw [h1, suppProj, ← HermitianMat.cfc_sub_apply, HermitianMat.cfc_nonneg_iff]
  intro i
  split_ifs <;> norm_num

theorem suppProj_sq (ρ : HermitianMat d ℂ) : (suppProj ρ).mat * (suppProj ρ).mat = (suppProj ρ).mat := by
  rw [suppProj, ← HermitianMat.mat_cfc_mul_apply]
  congr 1
  apply HermitianMat.cfc_congr
  intro x _
  dsimp only; split_ifs <;> simp

theorem sqrt_mul_pinvSqrt {ρ : HermitianMat d ℂ} (hρ : 0 ≤ ρ) :
    ρ.sqrt.mat * (pinvSqrt ρ).mat = (suppProj ρ).mat := by
  rw [HermitianMat.sqrt, pinvSqrt, suppProj, ← HermitianMat.mat_cfc_mul_apply]
  congr 1
  refine HermitianMat.cfc_congr_of_nonneg hρ fun x hx => ?_
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    simp [hx0, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne']

theorem pinvSqrt_mul_self_mul {ρ : HermitianMat d ℂ} (hρ : 0 ≤ ρ) :
    (pinvSqrt ρ).mat * ρ.mat * (pinvSqrt ρ).mat = (suppProj ρ).mat := by
  have h1 : (pinvSqrt ρ).mat * ρ.mat = ρ.sqrt.mat := by
    conv_lhs => rhs; rw [← HermitianMat.cfc_id ρ]
    rw [pinvSqrt, ← HermitianMat.mat_cfc_mul_apply, HermitianMat.sqrt]
    congr 1
    refine HermitianMat.cfc_congr_of_nonneg hρ fun x hx => ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      simp only [hx0, ite_false, id_eq]
      field_simp [(Real.sqrt_pos.mpr hpos).ne']
      exact (Real.sq_sqrt hx).symm
  rw [h1, sqrt_mul_pinvSqrt hρ]

theorem one_sub_suppProj_eq_cfc (ρ : HermitianMat d ℂ) :
    (1 : Matrix d d ℂ) - (suppProj ρ).mat = (ρ.cfc fun x => if x = 0 then 1 else 0).mat := by
  have h1 : (1 : HermitianMat d ℂ) = ρ.cfc (fun _ => (1 : ℝ)) := by simp
  change (1 - suppProj ρ).mat = _
  rw [h1, suppProj, ← HermitianMat.cfc_sub_apply]
  congr 1
  apply HermitianMat.cfc_congr
  intro x _; dsimp only; split_ifs <;> norm_num

theorem one_sub_suppProj_mul_self {ρ : HermitianMat d ℂ} :
    ((1 : Matrix d d ℂ) - (suppProj ρ).mat) * ρ.mat = 0 := by
  rw [one_sub_suppProj_eq_cfc]
  conv_lhs => rhs; rw [← HermitianMat.cfc_id ρ]
  rw [← HermitianMat.mat_cfc_mul_apply]
  have h0 : (ρ.cfc fun x => (if x = 0 then (1 : ℝ) else 0) * id x) = 0 := by
    have hzero : (0 : HermitianMat d ℂ) = ρ.cfc (fun _ => (0 : ℝ)) := by simp
    rw [hzero]
    apply HermitianMat.cfc_congr
    intro x _; dsimp only; split_ifs with h <;> simp [h]
  exact congrArg HermitianMat.mat h0

theorem sqrt_mul_one_sub_suppProj {ρ : HermitianMat d ℂ} :
    ρ.sqrt.mat * ((1 : Matrix d d ℂ) - (suppProj ρ).mat) = 0 := by
  rw [one_sub_suppProj_eq_cfc, HermitianMat.sqrt, ← HermitianMat.mat_cfc_mul_apply]
  have h0 : (ρ.cfc fun x => Real.sqrt x * if x = 0 then (1 : ℝ) else 0) = 0 := by
    have hzero : (0 : HermitianMat d ℂ) = ρ.cfc (fun _ => (0 : ℝ)) := by simp
    rw [hzero]
    apply HermitianMat.cfc_congr
    intro x _; dsimp only; split_ifs with h <;> simp [h]
  exact congrArg HermitianMat.mat h0

/-- Any rectangular purification `A` of `ρ` (`A * Aᴴ = ρ`) factors as `A = √ρ * V` with
`V = pinvSqrt ρ * A` and `V * Vᴴ = suppProj ρ`. -/
theorem purification_factor {R : Type*} [Fintype R] {ρ : HermitianMat d ℂ} (hρ : 0 ≤ ρ)
    {A : Matrix d R ℂ} (hA : A * Aᴴ = ρ.mat) :
    ρ.sqrt.mat * ((pinvSqrt ρ).mat * A) = A ∧
      ((pinvSqrt ρ).mat * A) * ((pinvSqrt ρ).mat * A)ᴴ = (suppProj ρ).mat := by
  constructor
  · rw [← Matrix.mul_assoc, sqrt_mul_pinvSqrt hρ]
    have hzero : ((1 : Matrix d d ℂ) - (suppProj ρ).mat) * A = 0 := by
      apply eq_zero_of_mul_conjTranspose_eq_zero
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A, hA,
        ← Matrix.mul_assoc, one_sub_suppProj_mul_self, Matrix.zero_mul]
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hzero
    exact hzero.symm
  · rw [Matrix.conjTranspose_mul, (pinvSqrt ρ).H.eq, Matrix.mul_assoc, ← Matrix.mul_assoc A,
      hA, ← Matrix.mul_assoc, pinvSqrt_mul_self_mul hρ]

end PinvSqrt

/-! ## 3. Uhlmann's theorem -/

section Uhlmann

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Uhlmann achievability**: there exists a unitary `U` on `d` such that
`tr(√ρ √σ U) = rootFidelity ρ σ` (as an exact complex number with zero imaginary part). -/
theorem exists_unitary_trace_eq_rootFidelity {ρ σ : HermitianMat d ℂ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    ∃ U : 𝐔[d], (ρ.sqrt.mat * σ.sqrt.mat * U.val).trace = (rootFidelity ρ σ : ℂ) := by
  set X : Matrix d d ℂ := ρ.sqrt.mat * σ.sqrt.mat
  let hH : (Xᴴ * X).IsHermitian := by
    simpa using Matrix.isHermitian_mul_conjTranspose_self X.conjTranspose
  obtain ⟨V, W, hSVD⟩ := Matrix.exists_svd_sqrt_eigenvalues X
  set D : Matrix d d ℂ := Matrix.diagonal fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)
  let U : 𝐔[d] := W * star V
  refine ⟨U, ?_⟩
  have hUval : U.val = W.val * V.valᴴ := rfl
  have hWW : W.valᴴ * W.val = 1 := (Matrix.mem_unitaryGroup_iff'.mp W.2)
  have hVV : V.valᴴ * V.val = 1 := (Matrix.mem_unitaryGroup_iff'.mp V.2)
  have htr : (X * U.val).trace = D.trace := by
    rw [hSVD, hUval]
    calc (V.val * D * W.valᴴ * (W.val * V.valᴴ)).trace
        = (V.val * D * (W.valᴴ * W.val) * V.valᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (V.val * D * V.valᴴ).trace := by rw [hWW, Matrix.mul_one]
      _ = (V.valᴴ * (V.val * D)).trace := Matrix.trace_mul_comm _ _
      _ = ((V.valᴴ * V.val) * D).trace := by rw [Matrix.mul_assoc]
      _ = D.trace := by rw [hVV, Matrix.one_mul]
  have hDtr : D.trace = (X.traceNorm : ℂ) := by
    rw [Matrix.traceNorm_eq_sum_singularValues X]
    simp only [D, Matrix.trace_diagonal, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [singularValues]
  have hrf : X.traceNorm = rootFidelity ρ σ := by
    rw [rootFidelity_comm hρ hσ, rootFidelity_eq_traceNorm hσ hρ]
  rw [htr, hDtr, hrf]

/-- Column contraction bound: if `V * Vᴴ ≤ 1` (as matrices on `d`) and `u` is a unit column of a
unitary matrix, then `∑ r, ‖(Vᴴ * u) r‖² ≤ 1`. -/
private lemma row_norm_sq_le_one_of_mul_conjTranspose_le_one {R : Type*} [Fintype R]
    {V : Matrix d R ℂ} {P : HermitianMat d ℂ} (hP : P ≤ 1) (hVV : V * Vᴴ = P.mat)
    (U : 𝐔[d]) (i : d) :
    ∑ r : R, ‖(U.valᴴ * V) i r‖ ^ 2 ≤ 1 := by
  set v : d → ℂ := fun a => U.val a i
  have hv_norm : ∑ a : d, ‖v a‖ ^ 2 = 1 := by
    have hUU' : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have hUU : (U.valᴴ * U.val) i i = 1 := by rw [hUU']; simp
    have hre := congrArg Complex.re hUU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.one_re, Complex.re_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hmul := Complex.conj_mul' (U.val a i)
    have hre2 := congrArg Complex.re hmul
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre2
    simpa [v, Complex.normSq_eq_norm_sq] using hre2.symm
  have hsum_eq : (∑ r : R, ((‖(U.valᴴ * V) i r‖ ^ 2 : ℝ) : ℂ)) =
      star v ⬝ᵥ (P.mat.mulVec v) := by
    have h1 : ∀ r : R, ((‖(U.valᴴ * V) i r‖ ^ 2 : ℝ) : ℂ) =
        star ((U.valᴴ * V) i r) * ((U.valᴴ * V) i r) := fun r => by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [h1]
    calc ∑ r : R, star ((U.valᴴ * V) i r) * ((U.valᴴ * V) i r)
        = ((U.valᴴ * V) * (U.valᴴ * V)ᴴ) i i := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      _ = (U.valᴴ * (V * Vᴴ) * U.val) i i := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (U.valᴴ * P.mat * U.val) i i := by rw [hVV]
      _ = star v ⬝ᵥ (P.mat.mulVec v) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, v,
            Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hle : (star v ⬝ᵥ (P.mat.mulVec v)).re ≤ (star v ⬝ᵥ ((1 : Matrix d d ℂ).mulVec v)).re := by
    have hpsd : ((1 : HermitianMat d ℂ) - P).mat.PosSemidef := HermitianMat.le_iff.mp hP
    have hnn := hpsd.dotProduct_mulVec_nonneg v
    have hre := (RCLike.nonneg_iff.mp hnn).1
    have hexp : star v ⬝ᵥ (((1 : HermitianMat d ℂ) - P).mat.mulVec v) =
        star v ⬝ᵥ ((1 : Matrix d d ℂ).mulVec v) - star v ⬝ᵥ (P.mat.mulVec v) := by
      simp [HermitianMat.mat_sub, Matrix.sub_mulVec, dotProduct_sub]
    rw [hexp, map_sub] at hre
    exact sub_nonneg.mp hre
  have hone : (star v ⬝ᵥ ((1 : Matrix d d ℂ).mulVec v)).re = 1 := by
    rw [Matrix.one_mulVec]
    have : star v ⬝ᵥ v = ∑ a : d, ((‖v a‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun a _ => by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [this, Complex.re_sum]
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using hv_norm
  have hlhs : (∑ r : R, ((‖(U.valᴴ * V) i r‖ ^ 2 : ℝ) : ℂ)).re =
      ∑ r : R, ‖(U.valᴴ * V) i r‖ ^ 2 := by
    rw [Complex.re_sum]
    simp only [Complex.ofReal_re]
  rw [← hlhs, hsum_eq]
  linarith

/-- **Uhlmann upper bound**: for any purification space `R` and matrices `A, B : Matrix d R ℂ`
satisfying `A * Aᴴ = ρ` and `B * Bᴴ = σ`, `‖tr(Aᴴ * B)‖ ≤ rootFidelity ρ σ`. -/
theorem norm_trace_conjTranspose_mul_le_rootFidelity {R : Type*} [Fintype R]
    {ρ σ : HermitianMat d ℂ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    {A B : Matrix d R ℂ} (hA : A * Aᴴ = ρ.mat) (hB : B * Bᴴ = σ.mat) :
    ‖(Aᴴ * B).trace‖ ≤ rootFidelity ρ σ := by
  set V : Matrix d R ℂ := (pinvSqrt ρ).mat * A
  set W : Matrix d R ℂ := (pinvSqrt σ).mat * B
  obtain ⟨hVA, hVV⟩ := purification_factor hρ hA
  obtain ⟨hWB, hWW⟩ := purification_factor hσ hB
  set X : Matrix d d ℂ := ρ.sqrt.mat * σ.sqrt.mat
  let hH : (Xᴴ * X).IsHermitian := by
    simpa using Matrix.isHermitian_mul_conjTranspose_self X.conjTranspose
  obtain ⟨U₁, U₂, hSVD⟩ := Matrix.exists_svd_sqrt_eigenvalues X
  set D : Matrix d d ℂ := Matrix.diagonal fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)
  -- Express `tr(Aᴴ * B)` as `∑ i, √λ_i * ∑ r, conj((U₁ᴴ V)_{i,r}) * (U₂ᴴ W)_{i,r}`.
  have htr : (Aᴴ * B).trace =
      ∑ i : d, (Real.sqrt (hH.eigenvalues i) : ℂ) *
        ∑ r : R, star ((U₁.valᴴ * V) i r) * (U₂.valᴴ * W) i r := by
    have hAB : Aᴴ * B = Vᴴ * X * W := by
      calc Aᴴ * B = (ρ.sqrt.mat * V)ᴴ * (σ.sqrt.mat * W) := by rw [hVA, hWB]
        _ = Vᴴ * (ρ.sqrt.mat * σ.sqrt.mat) * W := by
            simp only [Matrix.conjTranspose_mul, ρ.sqrt.H.eq, Matrix.mul_assoc]
    rw [hAB]
    conv_lhs => rw [hSVD]
    calc (Vᴴ * (U₁.val * D * U₂.valᴴ) * W).trace
        = ((U₁.valᴴ * V)ᴴ * D * (U₂.valᴴ * W)).trace := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (D * ((U₂.valᴴ * W) * (U₁.valᴴ * V)ᴴ)).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = ∑ i : d, (Real.sqrt (hH.eigenvalues i) : ℂ) *
            ((U₂.valᴴ * W) * (U₁.valᴴ * V)ᴴ) i i := by
          simp [Matrix.trace, Matrix.diag, D, Matrix.diagonal_mul]
      _ = ∑ i : d, (Real.sqrt (hH.eigenvalues i) : ℂ) *
            ∑ r : R, star ((U₁.valᴴ * V) i r) * (U₂.valᴴ * W) i r := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  -- Bound each inner product by 1 via Cauchy–Schwarz + `row_norm_sq_le_one_of_mul_conjTranspose_le_one`.
  have hinner : ∀ i : d,
      ‖∑ r : R, star ((U₁.valᴴ * V) i r) * (U₂.valᴴ * W) i r‖ ≤ 1 := fun i => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset R)
      (fun r => ‖(U₁.valᴴ * V) i r‖) (fun r => ‖(U₂.valᴴ * W) i r‖)
    have hV1 := row_norm_sq_le_one_of_mul_conjTranspose_le_one (suppProj_le_one ρ) hVV U₁ i
    have hW1 := row_norm_sq_le_one_of_mul_conjTranspose_le_one (suppProj_le_one σ) hWW U₂ i
    have hprod_le : (∑ r : R, ‖(U₁.valᴴ * V) i r‖ * ‖(U₂.valᴴ * W) i r‖) ^ 2 ≤ 1 := by
      refine hcs.trans ?_
      have hnn1 : 0 ≤ ∑ r : R, ‖(U₁.valᴴ * V) i r‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ ∑ r : R, ‖(U₂.valᴴ * W) i r‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have hsum_le : ∑ r : R, ‖(U₁.valᴴ * V) i r‖ * ‖(U₂.valᴴ * W) i r‖ ≤ 1 := by
      nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset R))
        fun r _ => mul_nonneg (norm_nonneg ((U₁.valᴴ * V) i r)) (norm_nonneg ((U₂.valᴴ * W) i r))]
    calc ‖∑ r : R, star ((U₁.valᴴ * V) i r) * (U₂.valᴴ * W) i r‖
        ≤ ∑ r : R, ‖star ((U₁.valᴴ * V) i r) * (U₂.valᴴ * W) i r‖ := norm_sum_le _ _
      _ = ∑ r : R, ‖(U₁.valᴴ * V) i r‖ * ‖(U₂.valᴴ * W) i r‖ := by
          refine Finset.sum_congr rfl fun r _ => by rw [norm_mul, norm_star]
      _ ≤ 1 := hsum_le
  -- Combine with triangle inequality.
  have hrf : rootFidelity ρ σ = ∑ i : d, Real.sqrt (hH.eigenvalues i) := by
    rw [rootFidelity_comm hρ hσ, rootFidelity_eq_traceNorm hσ hρ, Matrix.traceNorm_eq_sum_singularValues]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [singularValues]
    congr 2
    simp [X]
  rw [htr, hrf]
  calc ‖∑ i : d, (Real.sqrt (hH.eigenvalues i) : ℂ) *
          ∑ r : R, star ((U₁.valᴴ * V) i r) * (U₂.valᴴ * W) i r‖
      ≤ ∑ i : d, ‖(Real.sqrt (hH.eigenvalues i) : ℂ) *
          ∑ r : R, star ((U₁.valᴴ * V) i r) * (U₂.valᴴ * W) i r‖ := norm_sum_le _ _
    _ = ∑ i : d, Real.sqrt (hH.eigenvalues i) *
          ‖∑ r : R, star ((U₁.valᴴ * V) i r) * (U₂.valᴴ * W) i r‖ := by
        refine Finset.sum_congr rfl fun i _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ ∑ i : d, Real.sqrt (hH.eigenvalues i) * 1 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hinner i) (Real.sqrt_nonneg _)
    _ = ∑ i : d, Real.sqrt (hH.eigenvalues i) := by simp

end Uhlmann

/-! ## 4. Monotonicity under CPTP maps and projections -/

section Monotonicity

variable {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]

/-- **Root fidelity does not decrease under any CPTP map**. -/
theorem rootFidelity_le_map (Λ : CPTPMap d₁ d₂) {ρ σ : HermitianMat d₁ ℂ}
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    rootFidelity ρ σ ≤ rootFidelity (Λ.toHPMap ρ) (Λ.toHPMap σ) := by
  obtain ⟨K, hK⟩ := Λ.cp.exists_kraus _
  have hK' : Λ.map = MatrixMap.of_kraus K K := hK
  have hTP : ∑ k, (K k)ᴴ * K k = 1 := by
    ext i j
    have h1 := Λ.TP (Matrix.single j i 1)
    change (Λ.map (Matrix.single j i 1)).trace = (Matrix.single j i 1).trace at h1
    rw [hK'] at h1
    have hL : (MatrixMap.of_kraus K K (Matrix.single j i 1)).trace = (∑ k, (K k)ᴴ * K k) i j := by
      simp only [MatrixMap.of_kraus, LinearMap.coe_sum, LinearMap.coe_mk, AddHom.coe_mk,
        Finset.sum_apply, Matrix.trace_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.trace_mul_cycle]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_eq_single i (fun _ _ hi => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hi]) (by simp)]
      rw [Finset.sum_eq_single j (fun _ _ hj => by simp [Ne.symm hj]) (by simp)]
      simp
    have hR : (Matrix.single j i (1 : ℂ)).trace = (1 : Matrix d₁ d₁ ℂ) i j := by
      by_cases hij : i = j
      · subst hij; simp [Matrix.trace_single_eq_same]
      · rw [Matrix.one_apply_ne hij]; exact Matrix.trace_single_eq_of_ne j i 1 (Ne.symm hij)
    rw [← hL, h1, hR]
  obtain ⟨U, hU⟩ := exists_unitary_trace_eq_rootFidelity hρ hσ
  let A : Matrix d₂ ((d₂ × d₁) × d₁) ℂ := fun j ⟨k, r⟩ => (K k * ρ.sqrt.mat) j r
  let B : Matrix d₂ ((d₂ × d₁) × d₁) ℂ := fun j ⟨k, r⟩ => (K k * (σ.sqrt.mat * U.val)) j r
  have hAA : A * Aᴴ = (Λ.toHPMap ρ).mat := by
    change A * Aᴴ = Λ.map ρ.mat
    rw [hK']
    ext j₁ j₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [MatrixMap.of_kraus, LinearMap.coe_sum, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc ∑ r : d₁, A j₁ (k, r) * Aᴴ (k, r) j₂
        = ((K k * ρ.sqrt.mat) * (K k * ρ.sqrt.mat)ᴴ) j₁ j₂ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      _ = (K k * (ρ.sqrt.mat * ρ.sqrt.mat) * (K k)ᴴ) j₁ j₂ := by
          rw [Matrix.conjTranspose_mul, ρ.sqrt.H.eq]; simp only [Matrix.mul_assoc]
      _ = (K k * ρ.mat * (K k)ᴴ) j₁ j₂ := by rw [HermitianMat.sqrt_sq hρ]
  have hBB : B * Bᴴ = (Λ.toHPMap σ).mat := by
    change B * Bᴴ = Λ.map σ.mat
    rw [hK']
    ext j₁ j₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [MatrixMap.of_kraus, LinearMap.coe_sum, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hUU : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    calc ∑ r : d₁, B j₁ (k, r) * Bᴴ (k, r) j₂
        = ((K k * (σ.sqrt.mat * U.val)) * (K k * (σ.sqrt.mat * U.val))ᴴ) j₁ j₂ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      _ = (K k * (σ.sqrt.mat * (U.val * U.valᴴ) * σ.sqrt.mat) * (K k)ᴴ) j₁ j₂ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, σ.sqrt.H.eq]
          simp only [Matrix.mul_assoc]
      _ = (K k * σ.mat * (K k)ᴴ) j₁ j₂ := by
          rw [hUU, Matrix.mul_one, HermitianMat.sqrt_sq hσ]
  have hAB : (Aᴴ * B).trace = (rootFidelity ρ σ : ℂ) := by
    have h1 : (Aᴴ * B).trace = ∑ k : d₂ × d₁, ((K k * ρ.sqrt.mat)ᴴ * (K k * (σ.sqrt.mat * U.val))).trace := by
      rw [Matrix.trace, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    rw [h1]
    have h2 : ∀ k : d₂ × d₁,
        ((K k * ρ.sqrt.mat)ᴴ * (K k * (σ.sqrt.mat * U.val))).trace =
          (((K k)ᴴ * K k) * (σ.sqrt.mat * U.val * ρ.sqrt.mat)).trace := fun k => by
      rw [Matrix.conjTranspose_mul, ρ.sqrt.H.eq]
      calc (ρ.sqrt.mat * (K k)ᴴ * (K k * (σ.sqrt.mat * U.val))).trace
          = (ρ.sqrt.mat * ((K k)ᴴ * K k * (σ.sqrt.mat * U.val))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (((K k)ᴴ * K k * (σ.sqrt.mat * U.val)) * ρ.sqrt.mat).trace := Matrix.trace_mul_comm _ _
        _ = (((K k)ᴴ * K k) * (σ.sqrt.mat * U.val * ρ.sqrt.mat)).trace := by
            simp only [Matrix.mul_assoc]
    simp_rw [h2, ← Matrix.trace_sum, ← Finset.sum_mul, hTP, Matrix.one_mul]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    exact hU
  have hnn_rf : 0 ≤ rootFidelity ρ σ :=
    HermitianMat.trace_nonneg (HermitianMat.sqrt_nonneg _)
  have hbound := norm_trace_conjTranspose_mul_le_rootFidelity
    (Λ.toPTPMap.pos_Hermitian hρ) (Λ.toPTPMap.pos_Hermitian hσ) hAA hBB
  rw [hAB, Complex.norm_real, Real.norm_of_nonneg hnn_rf] at hbound
  exact hbound

omit [DecidableEq d₂] in
theorem trace_toHPMap (Λ : CPTPMap d₁ d₂) (ρ : HermitianMat d₁ ℂ) :
    (Λ.toHPMap ρ).trace = ρ.trace := by
  rw [HermitianMat.trace_eq_re_trace, HermitianMat.trace_eq_re_trace]
  exact congrArg Complex.re (Λ.TP ρ.mat)

omit [DecidableEq d₂] in
theorem SubNormalized.map (Λ : CPTPMap d₁ d₂) {ρ : HermitianMat d₁ ℂ} (hρ : SubNormalized ρ) :
    SubNormalized (Λ.toHPMap ρ) :=
  ⟨Λ.toPTPMap.pos_Hermitian hρ.1, by rw [trace_toHPMap]; exact hρ.2⟩

/-- **Generalized fidelity does not decrease under any CPTP map**. -/
theorem genFidelity_le_map (Λ : CPTPMap d₁ d₂) {ρ σ : HermitianMat d₁ ℂ}
    (hρ : SubNormalized ρ) (hσ : SubNormalized σ) :
    genFidelity ρ σ ≤ genFidelity (Λ.toHPMap ρ) (Λ.toHPMap σ) := by
  unfold genFidelity
  rw [trace_toHPMap, trace_toHPMap]
  have hrf := rootFidelity_le_map Λ hρ.1 hσ.1
  have hnn : 0 ≤ rootFidelity ρ σ + √(1 - ρ.trace) * √(1 - σ.trace) :=
    add_nonneg (HermitianMat.trace_nonneg (HermitianMat.sqrt_nonneg _)) (by positivity)
  exact pow_le_pow_left₀ hnn (by linarith) 2

/-- **Purified distance contracts under any CPTP map** (TL17 eq. 3). -/
theorem purifiedDist_map_le (Λ : CPTPMap d₁ d₂) {ρ σ : HermitianMat d₁ ℂ}
    (hρ : SubNormalized ρ) (hσ : SubNormalized σ) :
    purifiedDist (Λ.toHPMap ρ) (Λ.toHPMap σ) ≤ purifiedDist ρ σ := by
  unfold purifiedDist
  exact Real.sqrt_le_sqrt (by linarith [genFidelity_le_map Λ hρ hσ])

/-- **Purified distance contracts under any orthogonal projection `ρ ↦ P ρ P`**. -/
theorem purifiedDist_conj_proj_le {ρ σ : HermitianMat d₁ ℂ}
    (hρ : SubNormalized ρ) (hσ : SubNormalized σ)
    {P : Matrix d₁ d₁ ℂ} (hPh : Pᴴ = P) (hPsq : P * P = P) :
    purifiedDist (ρ.conj P) (σ.conj P) ≤ purifiedDist ρ σ := by
  set Q : Matrix d₁ d₁ ℂ := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQsq : Q * Q = Q := by
    simp [Q, Matrix.sub_mul, Matrix.mul_sub, hPsq]
  have hPQ : Pᴴ * P + Qᴴ * Q = 1 := by
    rw [hPh, hQh, hPsq, hQsq]; simp [Q]
  obtain ⟨U, hU⟩ := exists_unitary_trace_eq_rootFidelity hρ.1 hσ.1
  have hUU : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  -- Split `rootFidelity ρ σ = tr((P √ρ)ᴴ (P √σ U)) + tr((Q √ρ)ᴴ (Q √σ U))`.
  have hsplit : (rootFidelity ρ σ : ℂ) =
      ((P * ρ.sqrt.mat)ᴴ * (P * (σ.sqrt.mat * U.val))).trace +
      ((Q * ρ.sqrt.mat)ᴴ * (Q * (σ.sqrt.mat * U.val))).trace := by
    have hterm : ∀ M : Matrix d₁ d₁ ℂ,
        ((M * ρ.sqrt.mat)ᴴ * (M * (σ.sqrt.mat * U.val))).trace =
          ((Mᴴ * M) * (σ.sqrt.mat * U.val * ρ.sqrt.mat)).trace := fun M => by
      rw [Matrix.conjTranspose_mul, ρ.sqrt.H.eq]
      calc (ρ.sqrt.mat * Mᴴ * (M * (σ.sqrt.mat * U.val))).trace
          = (ρ.sqrt.mat * (Mᴴ * M * (σ.sqrt.mat * U.val))).trace := by simp only [Matrix.mul_assoc]
        _ = ((Mᴴ * M * (σ.sqrt.mat * U.val)) * ρ.sqrt.mat).trace := Matrix.trace_mul_comm _ _
        _ = ((Mᴴ * M) * (σ.sqrt.mat * U.val * ρ.sqrt.mat)).trace := by simp only [Matrix.mul_assoc]
    rw [hterm P, hterm Q, ← Matrix.trace_add, ← Matrix.add_mul, hPQ, Matrix.one_mul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU]
  have hAP : (P * ρ.sqrt.mat) * (P * ρ.sqrt.mat)ᴴ = (ρ.conj P).mat := by
    rw [Matrix.conjTranspose_mul, ρ.sqrt.H.eq, Matrix.mul_assoc, ← Matrix.mul_assoc ρ.sqrt.mat,
      HermitianMat.sqrt_sq hρ.1, ← Matrix.mul_assoc, HermitianMat.conj_apply_mat]
  have hBP : (P * (σ.sqrt.mat * U.val)) * (P * (σ.sqrt.mat * U.val))ᴴ = (σ.conj P).mat := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, σ.sqrt.H.eq, HermitianMat.conj_apply_mat]
    calc P * (σ.sqrt.mat * U.val) * (U.valᴴ * σ.sqrt.mat * Pᴴ)
        = P * (σ.sqrt.mat * (U.val * U.valᴴ) * σ.sqrt.mat) * Pᴴ := by simp only [Matrix.mul_assoc]
      _ = P * σ.mat * Pᴴ := by rw [hUU, Matrix.mul_one, HermitianMat.sqrt_sq hσ.1]
  have hAQ : (Q * ρ.sqrt.mat) * (Q * ρ.sqrt.mat)ᴴ = (ρ.conj Q).mat := by
    rw [Matrix.conjTranspose_mul, ρ.sqrt.H.eq, Matrix.mul_assoc, ← Matrix.mul_assoc ρ.sqrt.mat,
      HermitianMat.sqrt_sq hρ.1, ← Matrix.mul_assoc, HermitianMat.conj_apply_mat]
  have hBQ : (Q * (σ.sqrt.mat * U.val)) * (Q * (σ.sqrt.mat * U.val))ᴴ = (σ.conj Q).mat := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, σ.sqrt.H.eq, HermitianMat.conj_apply_mat]
    calc Q * (σ.sqrt.mat * U.val) * (U.valᴴ * σ.sqrt.mat * Qᴴ)
        = Q * (σ.sqrt.mat * (U.val * U.valᴴ) * σ.sqrt.mat) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * σ.mat * Qᴴ := by rw [hUU, Matrix.mul_one, HermitianMat.sqrt_sq hσ.1]
  have hPbound := norm_trace_conjTranspose_mul_le_rootFidelity
    (HermitianMat.conj_nonneg P hρ.1) (HermitianMat.conj_nonneg P hσ.1) hAP hBP
  have hQbound : ‖((Q * ρ.sqrt.mat)ᴴ * (Q * (σ.sqrt.mat * U.val))).trace‖ ≤
      √(ρ.conj Q).trace * √(σ.conj Q).trace := by
    have h1 := norm_trace_conjTranspose_mul_le_rootFidelity
      (HermitianMat.conj_nonneg Q hρ.1) (HermitianMat.conj_nonneg Q hσ.1) hAQ hBQ
    have h2 := rootFidelity_le (HermitianMat.conj_nonneg Q hρ.1) (HermitianMat.conj_nonneg Q hσ.1)
    linarith
  have hrf_le : rootFidelity ρ σ ≤
      rootFidelity (ρ.conj P) (σ.conj P) + √(ρ.conj Q).trace * √(σ.conj Q).trace := by
    have hnn : 0 ≤ rootFidelity ρ σ := HermitianMat.trace_nonneg (HermitianMat.sqrt_nonneg _)
    calc rootFidelity ρ σ = ‖(rootFidelity ρ σ : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ ≤ ‖((P * ρ.sqrt.mat)ᴴ * (P * (σ.sqrt.mat * U.val))).trace‖ +
          ‖((Q * ρ.sqrt.mat)ᴴ * (Q * (σ.sqrt.mat * U.val))).trace‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ rootFidelity (ρ.conj P) (σ.conj P) + √(ρ.conj Q).trace * √(σ.conj Q).trace :=
          add_le_add hPbound hQbound
  -- Trace conservation: `tr(ρ.conj P) + tr(ρ.conj Q) = tr(ρ)`.
  have htr_split : ∀ τ : HermitianMat d₁ ℂ, (τ.conj P).trace + (τ.conj Q).trace = τ.trace := fun τ => by
    rw [HermitianMat.trace_eq_re_trace, HermitianMat.trace_eq_re_trace, HermitianMat.trace_eq_re_trace,
      ← map_add, HermitianMat.conj_apply_mat, HermitianMat.conj_apply_mat,
      Matrix.trace_mul_cycle P τ.mat Pᴴ, Matrix.trace_mul_cycle Q τ.mat Qᴴ,
      ← Matrix.trace_add, ← Matrix.add_mul, hPQ, Matrix.one_mul]
  have ha0 : 0 ≤ (ρ.conj Q).trace := HermitianMat.trace_nonneg (HermitianMat.conj_nonneg Q hρ.1)
  have hb0 : 0 ≤ (σ.conj Q).trace := HermitianMat.trace_nonneg (HermitianMat.conj_nonneg Q hσ.1)
  have hc0 : 0 ≤ 1 - ρ.trace := by linarith [hρ.2]
  have hd0 : 0 ≤ 1 - σ.trace := by linarith [hσ.2]
  -- 2D Cauchy–Schwarz: `√a √b + √c √d ≤ √(a + c) √(b + d)`.
  have h2d : √(ρ.conj Q).trace * √(σ.conj Q).trace + √(1 - ρ.trace) * √(1 - σ.trace) ≤
      √(1 - (ρ.conj P).trace) * √(1 - (σ.conj P).trace) := by
    have hsq_le : (√(ρ.conj Q).trace * √(σ.conj Q).trace + √(1 - ρ.trace) * √(1 - σ.trace)) ^ 2 ≤
        (√(1 - (ρ.conj P).trace) * √(1 - (σ.conj P).trace)) ^ 2 := by
      have ha' : (ρ.conj Q).trace + (1 - ρ.trace) = 1 - (ρ.conj P).trace := by
        linarith [htr_split ρ]
      have hb' : (σ.conj Q).trace + (1 - σ.trace) = 1 - (σ.conj P).trace := by
        linarith [htr_split σ]
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), ← ha', ← hb']
      have hsq : (√(ρ.conj Q).trace * √(1 - σ.trace) - √(1 - ρ.trace) * √(σ.conj Q).trace) ^ 2 ≥ 0 :=
        sq_nonneg _
      nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hb0, Real.sq_sqrt hc0, Real.sq_sqrt hd0]
    exact le_of_sq_le_sq hsq_le (by positivity)
  unfold purifiedDist genFidelity
  refine Real.sqrt_le_sqrt (sub_le_sub_left ?_ 1)
  have hnn : 0 ≤ rootFidelity ρ σ + √(1 - ρ.trace) * √(1 - σ.trace) :=
    add_nonneg (HermitianMat.trace_nonneg (HermitianMat.sqrt_nonneg _)) (by positivity)
  exact pow_le_pow_left₀ hnn (by linarith) 2

end Monotonicity

/-! ## 5. Fuchs–van de Graaf for sub-normalized states -/

section FuchsVanDeGraaf

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Fuchs–van de Graaf inequality for sub-normalized states** (TL17 eq. 4):
`(1 / 2) * ‖ρ - σ‖₁ ≤ purifiedDist ρ σ`. -/
theorem half_traceNorm_sub_le_purifiedDist {ρ σ : HermitianMat d ℂ}
    (hρ : SubNormalized ρ) (hσ : SubNormalized σ) :
    (1 / 2 : ℝ) * (ρ - σ).mat.traceNorm ≤ purifiedDist ρ σ := by
  obtain ⟨U, hU⟩ := exists_unitary_trace_eq_rootFidelity hρ.1 hσ.1
  set A : Matrix d d ℂ := ρ.sqrt.mat
  set B : Matrix d d ℂ := σ.sqrt.mat * U.val
  have hUU : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hAA : A * Aᴴ = ρ.mat := by
    simp only [A, ρ.sqrt.H.eq, HermitianMat.sqrt_sq hρ.1]
  have hBB : B * Bᴴ = σ.mat := by
    simp only [B, Matrix.conjTranspose_mul, σ.sqrt.H.eq]
    calc σ.sqrt.mat * U.val * (U.valᴴ * σ.sqrt.mat)
        = σ.sqrt.mat * (U.val * U.valᴴ) * σ.sqrt.mat := by simp only [Matrix.mul_assoc]
      _ = σ.mat := by rw [hUU, Matrix.mul_one, HermitianMat.sqrt_sq hσ.1]
  have htrA : (Aᴴ * A).trace.re = ρ.trace := by
    rw [HermitianMat.trace_eq_re_trace, Matrix.trace_mul_comm, hAA]; rfl
  have htrB : (Bᴴ * B).trace.re = σ.trace := by
    rw [HermitianMat.trace_eq_re_trace, Matrix.trace_mul_comm, hBB]; rfl
  have htrAB : (Aᴴ * B).trace = (rootFidelity ρ σ : ℂ) := by
    simpa [A, B, ρ.sqrt.H.eq, Matrix.mul_assoc] using hU
  have htrBA : (Bᴴ * A).trace = (rootFidelity ρ σ : ℂ) := by
    have hconj : (Bᴴ * A) = (Aᴴ * B)ᴴ := by simp [Matrix.conjTranspose_mul]
    rw [hconj, Matrix.trace_conjTranspose, htrAB, Complex.star_def, Complex.conj_ofReal]
  -- Algebraic identity: `ρ - σ = (1/2) * ((A - B)(A + B)ᴴ + (A + B)(A - B)ᴴ)`.
  have hid : (ρ - σ).mat =
      ((1 / 2 : ℂ) • ((A - B) * (A + B)ᴴ)) + ((1 / 2 : ℂ) • ((A + B) * (A - B)ᴴ)) := by
    rw [HermitianMat.mat_sub, ← hAA, ← hBB]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_sub, ← smul_add]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  -- Bound `‖ρ - σ‖₁ ≤ √(tr((A-B)ᴴ(A-B)).re) * √(tr((A+B)ᴴ(A+B)).re)`.
  have hnorm_le : (ρ - σ).mat.traceNorm ≤
      √(((A - B)ᴴ * (A - B)).trace.re) * √(((A + B)ᴴ * (A + B)).trace.re) := by
    have h1 := Matrix.traceNorm_add_le
      ((1 / 2 : ℂ) • ((A - B) * (A + B)ᴴ)) ((1 / 2 : ℂ) • ((A + B) * (A - B)ᴴ))
    rw [← hid] at h1
    rw [Matrix.traceNorm_smul, Matrix.traceNorm_smul] at h1
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf] at h1
    have hcs1 := traceNorm_mul_le_frobenius (A - B) (A + B)ᴴ
    have hcs2 := traceNorm_mul_le_frobenius (A + B) (A - B)ᴴ
    have hsym1 : (((A + B)ᴴ)ᴴ * (A + B)ᴴ).trace.re = ((A + B)ᴴ * (A + B)).trace.re := by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
    have hsym2 : (((A - B)ᴴ)ᴴ * (A - B)ᴴ).trace.re = ((A - B)ᴴ * (A - B)).trace.re := by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
    rw [hsym1] at hcs1
    rw [hsym2] at hcs2
    linarith
  -- Evaluate the two Frobenius norms squared.
  set t₁ : ℝ := ρ.trace
  set t₂ : ℝ := σ.trace
  set r : ℝ := rootFidelity ρ σ
  set s : ℝ := √(1 - t₁) * √(1 - t₂)
  have hsub_tr : ((A - B)ᴴ * (A - B)).trace.re = t₁ + t₂ - 2 * r := by
    have hexp : (A - B)ᴴ * (A - B) = Aᴴ * A - Aᴴ * B - Bᴴ * A + Bᴴ * B := by
      simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Complex.add_re, Complex.sub_re,
      Complex.sub_re, htrA, htrB, htrAB, htrBA, Complex.ofReal_re]
    ring
  have hadd_tr : ((A + B)ᴴ * (A + B)).trace.re = t₁ + t₂ + 2 * r := by
    have hexp : (A + B)ᴴ * (A + B) = Aᴴ * A + Aᴴ * B + Bᴴ * A + Bᴴ * B := by
      simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
      abel
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re,
      Complex.add_re, htrA, htrB, htrAB, htrBA, Complex.ofReal_re]
    ring
  -- Final elementary inequality: `(t₁ + t₂)² - 4 r² ≤ 4 (1 - (r + s)²)`.
  have ht₁0 : 0 ≤ t₁ := HermitianMat.trace_nonneg hρ.1
  have ht₂0 : 0 ≤ t₂ := HermitianMat.trace_nonneg hσ.1
  have ht₁1 : t₁ ≤ 1 := hρ.2
  have ht₂1 : t₂ ≤ 1 := hσ.2
  have hr0 : 0 ≤ r := HermitianMat.trace_nonneg (HermitianMat.sqrt_nonneg _)
  have hs0 : 0 ≤ s := by positivity
  have hr_le : r ≤ √t₁ * √t₂ := by
    have := rootFidelity_le hρ.1 hσ.1
    linarith
  set u : ℝ := (t₁ + t₂) / 2 with hu_def
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 := by linarith
  have hru : r ≤ u := by
    have hgm : √t₁ * √t₂ ≤ u := by
      nlinarith [sq_nonneg (√t₁ - √t₂), Real.sq_sqrt ht₁0, Real.sq_sqrt ht₂0]
    linarith
  have hsu : s ≤ 1 - u := by
    have hgm : √(1 - t₁) * √(1 - t₂) ≤ 1 - u := by
      nlinarith [sq_nonneg (√(1 - t₁) - √(1 - t₂)), Real.sq_sqrt (show 0 ≤ 1 - t₁ by linarith),
        Real.sq_sqrt (show 0 ≤ 1 - t₂ by linarith)]
    exact hgm
  have halg : (t₁ + t₂ - 2 * r) * (t₁ + t₂ + 2 * r) ≤ 4 * (1 - (r + s) ^ 2) := by
    have h1 : (t₁ + t₂ - 2 * r) * (t₁ + t₂ + 2 * r) = 4 * u ^ 2 - 4 * r ^ 2 := by
      dsimp only [u]; ring
    rw [h1]
    nlinarith [mul_le_mul hru hsu hs0 hu0, sq_nonneg (1 - u - s),
      mul_le_mul_of_nonneg_left hsu hs0]
  have hsub_nn : 0 ≤ t₁ + t₂ - 2 * r := by
    rw [← hsub_tr]; exact trace_conjTranspose_mul_self_re_nonneg _
  have hadd_nn : 0 ≤ t₁ + t₂ + 2 * r := by linarith
  calc (1 / 2 : ℝ) * (ρ - σ).mat.traceNorm
      ≤ (1 / 2 : ℝ) * (√(t₁ + t₂ - 2 * r) * √(t₁ + t₂ + 2 * r)) := by
        rw [hsub_tr, hadd_tr] at hnorm_le; linarith
    _ = (1 / 2 : ℝ) * √((t₁ + t₂ - 2 * r) * (t₁ + t₂ + 2 * r)) := by
        rw [Real.sqrt_mul hsub_nn]
    _ ≤ (1 / 2 : ℝ) * √(4 * (1 - (r + s) ^ 2)) := by gcongr
    _ = √(1 - (r + s) ^ 2) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring
    _ = purifiedDist ρ σ := rfl

end FuchsVanDeGraaf

/-! ## 6. Uhlmann's extension lemma -/

section Extension

variable {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

/-- **Uhlmann's extension lemma (for `traceRight`)**: for any sub-normalized `ρ_AE` and any
sub-normalized `σ_A` on the left factor (with `E` nonempty), there exists a sub-normalized
extension `ρ'_AE` with `ρ'_AE.traceRight = σ_A` and
`purifiedDist ρ'_AE ρ_AE ≤ purifiedDist σ_A ρ_AE.traceRight`. -/
theorem purifiedDist_exists_extension_traceRight [Nonempty E]
    (ρ : HermitianMat (A × E) ℂ) (σ : HermitianMat A ℂ)
    (hρ : SubNormalized ρ) (hσ : SubNormalized σ) :
    ∃ ρ' : HermitianMat (A × E) ℂ,
      SubNormalized ρ' ∧ ρ'.traceRight = σ ∧
      purifiedDist ρ' ρ ≤ purifiedDist σ ρ.traceRight := by
  let e₀ : E := Classical.arbitrary E
  set ρA : HermitianMat A ℂ := ρ.traceRight
  have hρA_nn : 0 ≤ ρA := by
    rw [HermitianMat.zero_le_iff, HermitianMat.traceRight_mat]
    exact (HermitianMat.zero_le_iff.mp hρ.1).traceRight
  -- Reshaped purification `Mtilde : Matrix A (E × (A × E)) ℂ` of `ρA` from `M = √ρ`.
  let M : Matrix (A × E) (A × E) ℂ := ρ.sqrt.mat
  let Mtilde : Matrix A (E × (A × E)) ℂ := fun a ⟨e, r⟩ => M (a, e) r
  have hMM : Mtilde * Mtildeᴴ = ρA.mat := by
    ext a₁ a₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type, HermitianMat.traceRight_mat, Matrix.traceRight]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hsq := congrFun (congrFun (HermitianMat.sqrt_sq hρ.1) (a₁, e)) (a₂, e)
    rw [Matrix.mul_apply] at hsq
    calc ∑ r : A × E, Mtilde a₁ (e, r) * Mtildeᴴ (e, r) a₂
        = ∑ r : A × E, ρ.sqrt.mat (a₁, e) r * ρ.sqrt.mat r (a₂, e) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Matrix.conjTranspose_apply]
          change ρ.sqrt.mat (a₁, e) r * star (ρ.sqrt.mat (a₂, e) r) = _
          have hh := congrFun (congrFun ρ.sqrt.H.eq r) (a₂, e)
          rw [Matrix.conjTranspose_apply] at hh
          rw [hh]
      _ = ρ.mat (a₁, e) (a₂, e) := hsq
  -- Factor `Mtilde = √ρA * V`, and pad `V` into a co-isometry `W` on `E × ((A × E) ⊕ A)`.
  let V : Matrix A (E × (A × E)) ℂ := (pinvSqrt ρA).mat * Mtilde
  obtain ⟨hVM, hVV⟩ := purification_factor hρA_nn hMM
  let Q : Matrix A A ℂ := (1 : Matrix A A ℂ) - (suppProj ρA).mat
  have hQh : Qᴴ = Q := by simp [Q, (suppProj ρA).H.eq]
  have hQsq : Q * Q = Q := by
    simp [Q, Matrix.sub_mul, Matrix.mul_sub, suppProj_sq ρA]
  let W : Matrix A (E × ((A × E) ⊕ A)) ℂ := fun a ⟨e, r₁⟩ =>
    match r₁ with
    | Sum.inl r => V a (e, r)
    | Sum.inr a' => if e = e₀ then Q a a' else 0
  have hWW : W * Wᴴ = 1 := by
    ext a₁ a₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_sum_type]
    rw [Finset.sum_add_distrib]
    have hleft : (∑ e : E, ∑ r : A × E, W a₁ (e, Sum.inl r) * Wᴴ (e, Sum.inl r) a₂) =
        (suppProj ρA).mat a₁ a₂ := by
      have h1 := congrFun (congrFun hVV a₁) a₂
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
      refine (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun r _ => ?_).trans h1
      rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    have hright : (∑ e : E, ∑ a' : A, W a₁ (e, Sum.inr a') * Wᴴ (e, Sum.inr a') a₂) = Q a₁ a₂ := by
      have h1 : ∀ e : E, (∑ a' : A, W a₁ (e, Sum.inr a') * Wᴴ (e, Sum.inr a') a₂) =
          if e = e₀ then (Q * Qᴴ) a₁ a₂ else 0 := fun e => by
        by_cases he : e = e₀
        · subst he
          simp only [ite_true]
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
          change (if e₀ = e₀ then Q a₁ a' else 0) * star (if e₀ = e₀ then Q a₂ a' else 0) =
            Q a₁ a' * star (Q a₂ a')
          simp
        · simp only [he, ite_false]
          refine Finset.sum_eq_zero fun a' _ => ?_
          rw [Matrix.conjTranspose_apply]
          change (if e = e₀ then Q a₁ a' else 0) * star (if e = e₀ then Q a₂ a' else 0) = 0
          simp [he]
      simp_rw [h1]
      rw [Finset.sum_ite_eq' Finset.univ e₀ (fun _ => (Q * Qᴴ) a₁ a₂)]
      simp only [Finset.mem_univ, ite_true, hQh, hQsq]
    rw [hleft, hright]
    simp [Q]
  -- Padded purification `M'` of `ρ` on `(A × E) ⊕ A`: satisfies `M'tilde = √ρA * W`.
  let M' : Matrix (A × E) ((A × E) ⊕ A) ℂ := fun ae r₁ =>
    match r₁ with
    | Sum.inl r => M ae r
    | Sum.inr _ => 0
  have hM'M' : M' * M'ᴴ = ρ.mat := by
    ext ae₁ ae₂
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hzero : (∑ a' : A, M' ae₁ (Sum.inr a') * M'ᴴ (Sum.inr a') ae₂) = 0 :=
      Finset.sum_eq_zero fun _ _ => by simp [M']
    rw [hzero, add_zero]
    have hsq := congrFun (congrFun (HermitianMat.sqrt_sq hρ.1) ae₁) ae₂
    rw [Matrix.mul_apply] at hsq
    refine (Finset.sum_congr rfl fun r _ => ?_).trans hsq
    rw [Matrix.conjTranspose_apply]
    change ρ.sqrt.mat ae₁ r * star (ρ.sqrt.mat ae₂ r) = _
    have hh := congrFun (congrFun ρ.sqrt.H.eq r) ae₂
    rw [Matrix.conjTranspose_apply] at hh
    rw [hh]
  have hsqrtW : ∀ a e r₁, (ρA.sqrt.mat * W) a (e, r₁) = M' (a, e) r₁ := by
    intro a e r₁
    rw [Matrix.mul_apply]
    cases r₁ with
    | inl r =>
      have h1 := congrFun (congrFun hVM a) (e, r)
      rw [Matrix.mul_apply] at h1
      exact h1
    | inr a' =>
      by_cases he : e = e₀
      · subst he
        have h0 := congrFun (congrFun (sqrt_mul_one_sub_suppProj (ρ := ρA)) a) a'
        rw [Matrix.mul_apply] at h0
        change ∑ x : A, ρA.sqrt.mat a x * (if e₀ = e₀ then Q x a' else 0) = 0
        simpa [Q] using h0
      · change ∑ x : A, ρA.sqrt.mat a x * (if e = e₀ then Q x a' else 0) = 0
        simp [he]
  -- Pick Uhlmann unitary `U` for `(ρA, σ)` and define `Ntilde = √σ * U * W`, `ρ' = N * Nᴴ`.
  obtain ⟨U, hU⟩ := exists_unitary_trace_eq_rootFidelity hρA_nn hσ.1
  have hUU : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  let Ntilde : Matrix A (E × ((A × E) ⊕ A)) ℂ := σ.sqrt.mat * U.val * W
  let N : Matrix (A × E) ((A × E) ⊕ A) ℂ := fun ⟨a, e⟩ r₁ => Ntilde a (e, r₁)
  let ρ' : HermitianMat (A × E) ℂ := ⟨N * Nᴴ, Matrix.isHermitian_mul_conjTranspose_self N⟩
  have hρ'_nn : 0 ≤ ρ' := HermitianMat.zero_le_iff.mpr (by
    change (N * Nᴴ).PosSemidef
    rw [show N * Nᴴ = Nᴴᴴ * Nᴴ from by simp]
    exact Matrix.posSemidef_conjTranspose_mul_self Nᴴ)
  have hmarg : ρ'.traceRight = σ := by
    apply HermitianMat.ext
    ext a₁ a₂
    have hNN : Ntilde * Ntildeᴴ = σ.mat := by
      dsimp only [Ntilde]
      calc σ.sqrt.mat * U.val * W * (σ.sqrt.mat * U.val * W)ᴴ
          = σ.sqrt.mat * U.val * (W * Wᴴ) * U.valᴴ * σ.sqrt.mat := by
            simp only [Matrix.conjTranspose_mul, σ.sqrt.H.eq, Matrix.mul_assoc]
        _ = σ.sqrt.mat * (U.val * U.valᴴ) * σ.sqrt.mat := by
            rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = σ.mat := by rw [hUU, Matrix.mul_one, HermitianMat.sqrt_sq hσ.1]
    have h1 := congrFun (congrFun hNN a₁) a₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
    rw [HermitianMat.traceRight_mat, Matrix.traceRight]
    refine (Finset.sum_congr rfl fun e _ => ?_).trans h1
    change (N * Nᴴ) (a₁, e) (a₂, e) = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
  have hρ'_tr : ρ'.trace = σ.trace := by
    rw [← hmarg, HermitianMat.traceRight_trace]
  have hρ'_sub : SubNormalized ρ' := ⟨hρ'_nn, by rw [hρ'_tr]; exact hσ.2⟩
  -- Fidelity bound via Uhlmann on `(M', N)`.
  have htrMN : (M'ᴴ * N).trace = (rootFidelity ρA σ : ℂ) := by
    have h1 : (M'ᴴ * N).trace = ((ρA.sqrt.mat * W)ᴴ * Ntilde).trace := by
      rw [Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
      simp_rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      calc ∑ r₁, ∑ a, ∑ e, M'ᴴ r₁ (a, e) * N (a, e) r₁
          = ∑ r₁, ∑ e, ∑ a, M'ᴴ r₁ (a, e) * N (a, e) r₁ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ e, ∑ r₁, ∑ a, M'ᴴ r₁ (a, e) * N (a, e) r₁ := Finset.sum_comm
        _ = ∑ e, ∑ r₁, ∑ a, (ρA.sqrt.mat * W)ᴴ (e, r₁) a * Ntilde a (e, r₁) :=
            Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun r₁ _ =>
              Finset.sum_congr rfl fun a _ => by
                rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hsqrtW a e r₁]
    rw [h1]
    dsimp only [Ntilde]
    calc ((ρA.sqrt.mat * W)ᴴ * (σ.sqrt.mat * U.val * W)).trace
        = (Wᴴ * ((ρA.sqrt.mat * σ.sqrt.mat * U.val) * W)).trace := by
          rw [Matrix.conjTranspose_mul, ρA.sqrt.H.eq]; simp only [Matrix.mul_assoc]
      _ = ((ρA.sqrt.mat * σ.sqrt.mat * U.val) * (W * Wᴴ)).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (ρA.sqrt.mat * σ.sqrt.mat * U.val).trace := by rw [hWW, Matrix.mul_one]
      _ = (rootFidelity ρA σ : ℂ) := hU
  have hrf_le : rootFidelity ρA σ ≤ rootFidelity ρ ρ' := by
    have hbound := norm_trace_conjTranspose_mul_le_rootFidelity hρ.1 hρ'_nn hM'M' rfl
    have hnn : 0 ≤ rootFidelity ρA σ := HermitianMat.trace_nonneg (HermitianMat.sqrt_nonneg _)
    rw [htrMN, Complex.norm_real, Real.norm_of_nonneg hnn] at hbound
    exact hbound
  refine ⟨ρ', hρ'_sub, hmarg, ?_⟩
  rw [purifiedDist_comm hρ'_nn hρ.1, purifiedDist_comm hσ.1 hρA_nn]
  unfold purifiedDist genFidelity
  refine Real.sqrt_le_sqrt (sub_le_sub_left ?_ 1)
  have htrρ : ρ.trace = ρA.trace := (HermitianMat.traceRight_trace ρ).symm
  rw [htrρ, hρ'_tr]
  have hnn : 0 ≤ rootFidelity ρA σ + √(1 - ρA.trace) * √(1 - σ.trace) :=
    add_nonneg (HermitianMat.trace_nonneg (HermitianMat.sqrt_nonneg _)) (by positivity)
  exact pow_le_pow_left₀ hnn (by linarith) 2

end Extension

/-- info: 'ACQuantum.half_traceNorm_sub_le_purifiedDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms half_traceNorm_sub_le_purifiedDist

/-- info: 'ACQuantum.purifiedDist_map_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms purifiedDist_map_le

/-- info: 'ACQuantum.purifiedDist_conj_proj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms purifiedDist_conj_proj_le

/-- info: 'ACQuantum.purifiedDist_exists_extension_traceRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms purifiedDist_exists_extension_traceRight

end ACQuantum

end
