/-
# Smoothing away an unlikely event (`smoothingEvent_holds`)

Proves `ACQuantum.SmoothingEvent` (Tomamichel–Leverrier 2017, Lemma 7) from Lean's standard axioms.
In fact, the purified distance between `cq ρ` and its renormalized restriction outside `Ω` is
*exactly* `√(prob Ω ρ)`:

- `rootFidelity (cq ρ) σ = (tr(cq ρ) - ε) / √(1 - ε)`,
- `tr σ = (tr(cq ρ) - ε) / (1 - ε)`, so `√(1 - tr(cq ρ)) · √(1 - tr σ) = (1 - tr(cq ρ)) / √(1 - ε)`,
- hence `genFidelity (cq ρ) σ = ((1 - ε) / √(1 - ε))² = 1 - ε` and `purifiedDist = √ε`.
-/
import ACQuantum.Assumptions
import ACQuantum.Fidelity

open HermitianMat
open scoped Matrix ComplexOrder

noncomputable section

namespace ACQuantum

section CQHelpers

variable {d X A : Type*} [Fintype d] [DecidableEq d] [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A]

/-- Uniqueness of the PSD square root for `HermitianMat`. -/
theorem sqrt_eq_of_mul_self {M B : HermitianMat d ℂ} (hB : 0 ≤ B)
    (hsq : B.mat * B.mat = M.mat) : M.sqrt = B := by
  open MatrixOrder in
  apply HermitianMat.ext
  have hMsqrt : M.sqrt.mat = CFC.sqrt M.mat := by
    rw [HermitianMat.sqrt, HermitianMat.mat_cfc, ← cfcₙ_eq_cfc (by fun_prop) (by simp)]
    exact (CFC.sqrt_eq_real_sqrt M.mat (by
      rw [Matrix.nonneg_iff_posSemidef, ← hsq]
      simpa [B.H.eq] using Matrix.posSemidef_conjTranspose_mul_self B.mat)).symm
  rw [hMsqrt]
  exact CFC.sqrt_unique hsq (Matrix.nonneg_iff_posSemidef.mpr (HermitianMat.zero_le_iff.mp hB))

omit [Fintype A] in
/-- Entrywise formula for `cq ρ`. -/
theorem cq_mat_apply (ρ : X → HermitianMat A ℂ) (x x' : X) (a a' : A) :
    (cq ρ).mat (x, a) (x', a') = if x = x' then (ρ x).mat a a' else 0 := by
  simp only [cq, HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.kronecker_mat,
    HermitianMat.diagonal_mat, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Pi.single_apply]
  by_cases hx : x = x'
  · subst hx
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp
  · simp only [hx, ite_false]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hxy : y = x
    · subst hxy; simp
    · simp

omit [Fintype A] in
/-- Every block of a PSD `cq` state is PSD. -/
theorem nonneg_of_cq_nonneg {ρ : X → HermitianMat A ℂ} (h : 0 ≤ cq ρ) (x : X) : 0 ≤ ρ x := by
  rw [HermitianMat.zero_le_iff] at h ⊢
  have hsub := h.submatrix (fun a : A => (x, a))
  have heq : (ρ x).mat = (cq ρ).mat.submatrix (fun a : A => (x, a)) (fun a : A => (x, a)) := by
    ext a a'
    rw [Matrix.submatrix_apply]
    exact (by simpa using (cq_mat_apply ρ x x a a').symm)
  rwa [heq]

/-- Product of two `cq` matrices is block-wise product. -/
theorem cq_mat_mul_cq_mat (ρ σ : X → HermitianMat A ℂ) (x x' : X) (a a' : A) :
    ((cq ρ).mat * (cq σ).mat) (x, a) (x', a') =
      if x = x' then ((ρ x).mat * (σ x).mat) a a' else 0 := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, cq_mat_apply]
  by_cases hx : x = x'
  · subst hx
    rw [Finset.sum_eq_single x (fun y _ hy => Finset.sum_eq_zero fun _ _ => by simp [hy]) (by simp)]
    simp
  · simp only [hx, ite_false]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hxy : x = y
    · subst hxy; simp [hx]
    · simp [hxy]

/-- Square root of a PSD `cq` state is the `cq` state of block square roots. -/
theorem cq_sqrt {ρ : X → HermitianMat A ℂ} (h : ∀ x, 0 ≤ ρ x) :
    (cq ρ).sqrt = cq fun x => (ρ x).sqrt := by
  refine sqrt_eq_of_mul_self (cq_nonneg fun x => HermitianMat.sqrt_nonneg (ρ x)) ?_
  ext ⟨x, a⟩ ⟨x', a'⟩
  rw [cq_mat_mul_cq_mat, cq_mat_apply]
  split_ifs
  · exact congrFun (congrFun (HermitianMat.sqrt_sq (h x)) a) a'
  · rfl

/-- Conjugation of `cq σ` by `cq U` is block-wise conjugation. -/
theorem cq_conj_cq (σ U : X → HermitianMat A ℂ) :
    (cq σ).conj (cq U).mat = cq fun x => (σ x).conj (U x).mat := by
  apply HermitianMat.ext
  ext ⟨x, a⟩ ⟨x', a'⟩
  rw [HermitianMat.conj_apply_mat, (cq U).H.eq, Matrix.mul_apply, Fintype.sum_prod_type,
    cq_mat_apply]
  simp_rw [cq_mat_mul_cq_mat, cq_mat_apply]
  by_cases hx : x = x'
  · subst hx
    rw [Finset.sum_eq_single x (fun y _ hy => Finset.sum_eq_zero fun _ _ => by simp [hy]) (by simp)]
    simp only [ite_true]
    change (((U x).mat * (σ x).mat) * (U x).mat) a a' = ((σ x).conj (U x).mat).mat a a'
    rw [HermitianMat.conj_apply_mat, (U x).H.eq]
  · simp only [hx, ite_false]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hxy : x = y
    · subst hxy; simp [hx]
    · simp [hxy]

end CQHelpers

/-- **Exact purified distance when smoothing away an event** (TL17 Lemma 7). -/
theorem purifiedDist_restrict_eq {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (ρ : X → HermitianMat A ℂ) (Ω : X → Prop) [DecidablePred Ω]
    (hsub : SubNormalized (cq ρ)) (hprob : prob Ω ρ < (cq ρ).trace) :
    purifiedDist (cq ρ) (cq (restrict (¬Ω ·) ((1 - prob Ω ρ)⁻¹ • ρ))) = √(prob Ω ρ) := by
  have hρ : ∀ x, 0 ≤ ρ x := nonneg_of_cq_nonneg hsub.1
  set ε : ℝ := prob Ω ρ
  set T : ℝ := (cq ρ).trace
  set σ : X → HermitianMat A ℂ := restrict (¬Ω ·) ((1 - ε)⁻¹ • ρ)
  have hε0 : 0 ≤ ε :=
    Finset.sum_nonneg fun x _ => by split_ifs; exact HermitianMat.trace_nonneg (hρ x); exact le_rfl
  have hT1 : T ≤ 1 := hsub.2
  have h1ε : 0 < 1 - ε := by linarith
  have h1T : 0 ≤ 1 - T := by linarith
  have hinv_pos : 0 < (1 - ε)⁻¹ := inv_pos.mpr h1ε
  -- Sum of traces outside `Ω` equals `T - ε`.
  have hsum_not : (∑ x : X, if ¬Ω x then (ρ x).trace else 0) = T - ε := by
    have hsplit : T = ε + ∑ x : X, if ¬Ω x then (ρ x).trace else 0 := by
      dsimp only [T, ε, prob]
      rw [trace_cq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : Ω x <;> simp [hx]
    linarith
  -- Trace of `cq σ` equals `(T - ε) / (1 - ε)`.
  have htrσ : (cq σ).trace = (T - ε) / (1 - ε) := by
    rw [trace_cq]
    have hblk : ∀ x : X, (σ x).trace = (1 - ε)⁻¹ * (if ¬Ω x then (ρ x).trace else 0) := fun x => by
      dsimp only [σ, restrict]
      by_cases hx : Ω x
      · simp [hx, HermitianMat.trace_zero]
      · simp [hx, HermitianMat.trace_smul]
    simp_rw [hblk, ← Finset.mul_sum, hsum_not, div_eq_inv_mul]
  -- Compute `rootFidelity (cq ρ) (cq σ) = (T - ε) / √(1 - ε)`.
  have hsqrt_conj :
      ((cq σ).conj (cq ρ).sqrt.mat).sqrt =
        cq fun x => if ¬Ω x then √((1 - ε)⁻¹) • ρ x else 0 := by
    rw [cq_sqrt hρ, cq_conj_cq]
    refine sqrt_eq_of_mul_self (cq_nonneg fun x => by
      by_cases hx : Ω x
      · simp [hx]
      · simp [hx]; exact smul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hρ x)) ?_
    ext ⟨x, a⟩ ⟨x', a'⟩
    rw [cq_mat_mul_cq_mat, cq_mat_apply]
    by_cases hxx : x = x'
    · subst hxx
      simp only [ite_true]
      by_cases hx : Ω x
      · simp [hx, σ, restrict]
      · simp only [hx, not_false_eq_true, ite_true, σ, restrict, Pi.smul_apply,
          HermitianMat.mat_smul, HermitianMat.conj_apply_mat, (ρ x).sqrt.H.eq,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        have hmat : (ρ x).mat * (ρ x).mat =
            (ρ x).sqrt.mat * (ρ x).mat * (ρ x).sqrt.mat := by
          have hsq := HermitianMat.sqrt_sq (hρ x)
          calc (ρ x).mat * (ρ x).mat
              = ((ρ x).sqrt.mat * (ρ x).sqrt.mat) * ((ρ x).sqrt.mat * (ρ x).sqrt.mat) := by
                rw [hsq]
            _ = (ρ x).sqrt.mat * ((ρ x).sqrt.mat * (ρ x).sqrt.mat) * (ρ x).sqrt.mat := by
                simp only [Matrix.mul_assoc]
            _ = (ρ x).sqrt.mat * (ρ x).mat * (ρ x).sqrt.mat := by rw [hsq]
        rw [Real.mul_self_sqrt hinv_pos.le, hmat]
    · simp [hxx]
  have hrf : rootFidelity (cq ρ) (cq σ) = (T - ε) / √(1 - ε) := by
    unfold rootFidelity
    rw [hsqrt_conj, trace_cq]
    have hblk : ∀ x : X,
        (if ¬Ω x then √((1 - ε)⁻¹) • ρ x else (0 : HermitianMat A ℂ)).trace =
          √((1 - ε)⁻¹) * (if ¬Ω x then (ρ x).trace else 0) := fun x => by
      by_cases hx : Ω x
      · simp [hx, HermitianMat.trace_zero]
      · simp [hx, HermitianMat.trace_smul]
    simp_rw [hblk, ← Finset.mul_sum, hsum_not, Real.sqrt_inv, div_eq_inv_mul]
  -- Assemble `genFidelity` and `purifiedDist`.
  have hgen : genFidelity (cq ρ) (cq σ) = 1 - ε := by
    unfold genFidelity
    rw [hrf, htrσ]
    have h1sub : 1 - (T - ε) / (1 - ε) = (1 - T) / (1 - ε) := by
      field_simp [h1ε.ne']; ring
    rw [h1sub, Real.sqrt_div h1T, ← mul_div_assoc, Real.mul_self_sqrt h1T, ← add_div]
    have hnum : (T - ε) + (1 - T) = 1 - ε := by ring
    rw [hnum, div_pow, Real.sq_sqrt h1ε.le]
    field_simp [h1ε.ne']
  unfold purifiedDist
  rw [hgen]
  congr 1; ring

/-- **Smoothing away an unlikely event** (TL17 Lemma 7): proves `ACQuantum.SmoothingEvent`
unconditionally from Lean's standard axioms. -/
theorem smoothingEvent_holds : SmoothingEvent := by
  intro X _ _ A _ _ ρ Ω _ hsub hprob
  exact le_of_eq (purifiedDist_restrict_eq ρ Ω hsub hprob)

/-- info: 'ACQuantum.smoothingEvent_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms smoothingEvent_holds

end ACQuantum

end
