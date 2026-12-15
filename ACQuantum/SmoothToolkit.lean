/-
# Smooth-entropy toolkit (`dataProcessing_holds`, `chainRule_holds`, `restrictEvent_holds`)

Proves the remaining three smooth-entropy hypotheses in `ACQuantum.QIFacts` (Tomamichel–Leverrier
2017, eqs. 18–19 and Lemma 10) from `PurifiedDist.lean` and Lean's standard axioms only:

1. **Isometry & pinching primitives** (`rootFidelity_conj_isometry`, `rootFidelity_conj_proj_of_supp`,
   `pinchLeftCPTP`, `pinchRightCPTP`, `purifiedDist_reindex'`).
2. **`DataProcessing`** (`dataProcessing_holds`, TL17 eq. 18):
   - `HminSmooth` monotonicity directly from CPTP monotonicity of `purifiedDist` and positivity of
     `id ⊗ Λ`.
   - `HmaxSmooth` monotonicity via Stinespring isometry of `Λ`, Uhlmann's extension lemma
     (`purifiedDist_exists_extension_traceRight`), projector contraction (`purifiedDist_conj_proj_le`),
     and isometric invariance of `rootFidelity`.
3. **`ChainRule`** (`chainRule_holds`, TL17 eq. 19):
   - Lift any `τ ∈ ball (∑ x, ρ x) ε` via Uhlmann's extension lemma, pinch on `X`, and bound
     each block by `τ ≤ e^{-l} (1_A ⊗ σ_B)`, costing `log |X|` for the uniform state on `X`.
4. **`RestrictEvent`** (`restrictEvent_holds`, TL17 Lemma 10):
   - Both `(AX, BY)` and `(AX, B)` parts via pinching on `Y` / `X × Y`, Uhlmann's extension lemma,
     and projector contraction (`purifiedDist_conj_proj_le`) for `P_Ω`.
-/
import ACQuantum.Assumptions
import ACQuantum.PurifiedDist
import ACQuantum.Smoothing
import ACQuantum.LeftoverHash

open HermitianMat
open scoped Matrix ComplexOrder

noncomputable section

namespace ACQuantum

section ToolkitHelpers

/-! ## 1. Reindex invariance & isometric invariance of fidelity -/

section IsometryFidelity

variable {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]

omit [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] in
private lemma reindex_nonneg_iff' {ρ : HermitianMat d₁ ℂ} (e : d₁ ≃ d₂) :
    0 ≤ ρ.reindex e ↔ 0 ≤ ρ := by
  simp only [HermitianMat.zero_le_iff, HermitianMat.mat_reindex]
  constructor
  · intro h
    simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix] using h.submatrix e
  · intro h
    simpa [Matrix.reindex_apply] using h.submatrix e.symm

omit [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] in
private lemma reindex_le_iff' {ρ σ : HermitianMat d₁ ℂ} (e : d₁ ≃ d₂) :
    ρ.reindex e ≤ σ.reindex e ↔ ρ ≤ σ := by
  rw [HermitianMat.le_iff, HermitianMat.le_iff, ← HermitianMat.zero_le_iff,
    ← HermitianMat.zero_le_iff, HermitianMat.reindex_sub, reindex_nonneg_iff']

omit [DecidableEq d₁] [DecidableEq d₂] in
private lemma SubNormalized.reindex' {ρ : HermitianMat d₁ ℂ} (h : SubNormalized ρ) (e : d₁ ≃ d₂) :
    SubNormalized (ρ.reindex e) :=
  ⟨(reindex_nonneg_iff' e).mpr h.1, by rw [HermitianMat.trace_reindex]; exact h.2⟩

omit [DecidableEq d₁] [DecidableEq d₂] in
private lemma conj_reindex_apply' (σ : HermitianMat d₁ ℂ) (M : Matrix d₁ d₁ ℂ) (e : d₁ ≃ d₂) :
    (σ.reindex e).conj (M.reindex e e) = (σ.conj M).reindex e := by
  rw [HermitianMat.ext_iff]; ext i j
  simp only [HermitianMat.conj_apply_mat, HermitianMat.mat_reindex, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [← e.symm.sum_comp]

private lemma rootFidelity_reindex' (ρ σ : HermitianMat d₁ ℂ) (e : d₁ ≃ d₂) :
    rootFidelity (ρ.reindex e) (σ.reindex e) = rootFidelity ρ σ := by
  unfold rootFidelity
  have hsq : (ρ.reindex e).sqrt = ρ.sqrt.reindex e := by
    simp only [HermitianMat.sqrt, HermitianMat.cfc_reindex]
  rw [hsq, HermitianMat.mat_reindex, conj_reindex_apply',
    show ((σ.conj ρ.sqrt.mat).reindex e).sqrt = (σ.conj ρ.sqrt.mat).sqrt.reindex e from by
      simp only [HermitianMat.sqrt, HermitianMat.cfc_reindex],
    HermitianMat.trace_reindex]

private lemma purifiedDist_reindex' (ρ σ : HermitianMat d₁ ℂ) (e : d₁ ≃ d₂) :
    purifiedDist (ρ.reindex e) (σ.reindex e) = purifiedDist ρ σ := by
  unfold purifiedDist genFidelity
  rw [rootFidelity_reindex', HermitianMat.trace_reindex, HermitianMat.trace_reindex]

/-- An isometry `V` (`Vᴴ * V = 1`) fixes `(ρ.conj V).sqrt` via its range projector `P = V * Vᴴ`. -/
private lemma proj_mul_sqrt_conj_isometry {V : Matrix d₂ d₁ ℂ} (hV : Vᴴ * V = 1)
    {ρ : HermitianMat d₁ ℂ} (hρ : 0 ≤ ρ) :
    (V * Vᴴ) * (ρ.conj V).sqrt.mat = (ρ.conj V).sqrt.mat ∧
      (ρ.conj V).sqrt.mat * (V * Vᴴ) = (ρ.conj V).sqrt.mat := by
  set P : Matrix d₂ d₂ ℂ := V * Vᴴ
  have hPh : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
  have hQ0 : ((1 : Matrix d₂ d₂ ℂ) - P) * (ρ.conj V).sqrt.mat = 0 := by
    apply eq_zero_of_mul_conjTranspose_eq_zero
    rw [Matrix.conjTranspose_mul, (ρ.conj V).sqrt.H.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (ρ.conj V).sqrt.mat, HermitianMat.sqrt_sq (HermitianMat.conj_nonneg V hρ),
      HermitianMat.conj_apply_mat]
    have h1 : ((1 : Matrix d₂ d₂ ℂ) - P) * V = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul]
      dsimp only [P]
      rw [Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]
    calc ((1 : Matrix d₂ d₂ ℂ) - P) * (V * ρ.mat * Vᴴ * (1 - P)ᴴ)
        = (((1 : Matrix d₂ d₂ ℂ) - P) * V) * (ρ.mat * Vᴴ * (1 - P)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.zero_mul]
  have hL : P * (ρ.conj V).sqrt.mat = (ρ.conj V).sqrt.mat := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hQ0
    exact hQ0.symm
  have hR : (ρ.conj V).sqrt.mat * P = (ρ.conj V).sqrt.mat := by
    have := congrArg Matrix.conjTranspose hL
    simpa [Matrix.conjTranspose_mul, hPh, (ρ.conj V).sqrt.H.eq] using this
  exact ⟨hL, hR⟩

/-- **Isometric invariance of `rootFidelity`**: for any isometry `V : Matrix d₂ d₁ ℂ` (`Vᴴ * V = 1`)
and PSD `ρ, σ`, `rootFidelity (ρ.conj V) (σ.conj V) = rootFidelity ρ σ`. -/
theorem rootFidelity_conj_isometry {V : Matrix d₂ d₁ ℂ} (hV : Vᴴ * V = 1)
    {ρ σ : HermitianMat d₁ ℂ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    rootFidelity (ρ.conj V) (σ.conj V) = rootFidelity ρ σ := by
  apply le_antisymm
  · obtain ⟨W, hW⟩ := exists_unitary_trace_eq_rootFidelity
      (HermitianMat.conj_nonneg V hρ) (HermitianMat.conj_nonneg V hσ)
    have hWW : W.val * W.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp W.2
    let A : Matrix d₁ d₂ ℂ := Vᴴ * (ρ.conj V).sqrt.mat
    let B : Matrix d₁ d₂ ℂ := Vᴴ * ((σ.conj V).sqrt.mat * W.val)
    have hAA : A * Aᴴ = ρ.mat := by
      dsimp only [A]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (ρ.conj V).sqrt.H.eq]
      calc Vᴴ * (ρ.conj V).sqrt.mat * ((ρ.conj V).sqrt.mat * V)
          = Vᴴ * ((ρ.conj V).sqrt.mat * (ρ.conj V).sqrt.mat) * V := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * (V * ρ.mat * Vᴴ) * V := by
            rw [HermitianMat.sqrt_sq (HermitianMat.conj_nonneg V hρ), HermitianMat.conj_apply_mat]
        _ = (Vᴴ * V) * ρ.mat * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = ρ.mat := by rw [hV, Matrix.one_mul, Matrix.mul_one]
    have hBB : B * Bᴴ = σ.mat := by
      dsimp only [B]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (σ.conj V).sqrt.H.eq]
      calc Vᴴ * ((σ.conj V).sqrt.mat * W.val) * (W.valᴴ * (σ.conj V).sqrt.mat * V)
          = Vᴴ * ((σ.conj V).sqrt.mat * (W.val * W.valᴴ) * (σ.conj V).sqrt.mat) * V := by
            simp only [Matrix.mul_assoc]
        _ = Vᴴ * (V * σ.mat * Vᴴ) * V := by
            rw [hWW, Matrix.mul_one, HermitianMat.sqrt_sq (HermitianMat.conj_nonneg V hσ),
              HermitianMat.conj_apply_mat]
        _ = (Vᴴ * V) * σ.mat * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = σ.mat := by rw [hV, Matrix.one_mul, Matrix.mul_one]
    have hAB : (Aᴴ * B).trace = (rootFidelity (ρ.conj V) (σ.conj V) : ℂ) := by
      have hR := (proj_mul_sqrt_conj_isometry hV hρ).2
      dsimp only [A, B]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (ρ.conj V).sqrt.H.eq]
      calc ((ρ.conj V).sqrt.mat * V * (Vᴴ * ((σ.conj V).sqrt.mat * W.val))).trace
          = (((ρ.conj V).sqrt.mat * (V * Vᴴ)) * (σ.conj V).sqrt.mat * W.val).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((ρ.conj V).sqrt.mat * (σ.conj V).sqrt.mat * W.val).trace := by rw [hR]
        _ = (rootFidelity (ρ.conj V) (σ.conj V) : ℂ) := hW
    have hbound := norm_trace_conjTranspose_mul_le_rootFidelity hρ hσ hAA hBB
    have hnn : 0 ≤ rootFidelity (ρ.conj V) (σ.conj V) :=
      HermitianMat.trace_nonneg (HermitianMat.sqrt_nonneg _)
    rw [hAB, Complex.norm_real, Real.norm_of_nonneg hnn] at hbound
    exact hbound
  · obtain ⟨U, hU⟩ := exists_unitary_trace_eq_rootFidelity hρ hσ
    have hUU : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    let A : Matrix d₂ d₁ ℂ := V * ρ.sqrt.mat
    let B : Matrix d₂ d₁ ℂ := V * (σ.sqrt.mat * U.val)
    have hAA : A * Aᴴ = (ρ.conj V).mat := by
      dsimp only [A]
      rw [Matrix.conjTranspose_mul, ρ.sqrt.H.eq, HermitianMat.conj_apply_mat]
      calc V * ρ.sqrt.mat * (ρ.sqrt.mat * Vᴴ)
          = V * (ρ.sqrt.mat * ρ.sqrt.mat) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * ρ.mat * Vᴴ := by rw [HermitianMat.sqrt_sq hρ]
    have hBB : B * Bᴴ = (σ.conj V).mat := by
      dsimp only [B]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, σ.sqrt.H.eq, HermitianMat.conj_apply_mat]
      calc V * (σ.sqrt.mat * U.val) * (U.valᴴ * σ.sqrt.mat * Vᴴ)
          = V * (σ.sqrt.mat * (U.val * U.valᴴ) * σ.sqrt.mat) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * σ.mat * Vᴴ := by rw [hUU, Matrix.mul_one, HermitianMat.sqrt_sq hσ]
    have hAB : (Aᴴ * B).trace = (rootFidelity ρ σ : ℂ) := by
      dsimp only [A, B]
      rw [Matrix.conjTranspose_mul, ρ.sqrt.H.eq]
      calc (ρ.sqrt.mat * Vᴴ * (V * (σ.sqrt.mat * U.val))).trace
          = (ρ.sqrt.mat * (Vᴴ * V) * σ.sqrt.mat * U.val).trace := by simp only [Matrix.mul_assoc]
        _ = (ρ.sqrt.mat * σ.sqrt.mat * U.val).trace := by rw [hV, Matrix.mul_one]
        _ = (rootFidelity ρ σ : ℂ) := hU
    have hbound := norm_trace_conjTranspose_mul_le_rootFidelity
      (HermitianMat.conj_nonneg V hρ) (HermitianMat.conj_nonneg V hσ) hAA hBB
    have hnn : 0 ≤ rootFidelity ρ σ := HermitianMat.trace_nonneg (HermitianMat.sqrt_nonneg _)
    rw [hAB, Complex.norm_real, Real.norm_of_nonneg hnn] at hbound
    exact hbound

/-- Projecting `ω'` onto `P = V * Vᴴ` leaves `rootFidelity` with `τ.conj V` unchanged. -/
theorem rootFidelity_conj_proj_isometry {V : Matrix d₂ d₁ ℂ} (hV : Vᴴ * V = 1)
    {ω' : HermitianMat d₂ ℂ} {τ : HermitianMat d₁ ℂ} (hω' : 0 ≤ ω') (hτ : 0 ≤ τ) :
    rootFidelity (ω'.conj (V * Vᴴ)) (τ.conj V) = rootFidelity ω' (τ.conj V) := by
  have hP := proj_mul_sqrt_conj_isometry hV hτ
  have hPh : (V * Vᴴ)ᴴ = V * Vᴴ := by simp [Matrix.conjTranspose_mul]
  rw [rootFidelity_comm (HermitianMat.conj_nonneg _ hω') (HermitianMat.conj_nonneg _ hτ),
    rootFidelity_comm hω' (HermitianMat.conj_nonneg _ hτ)]
  unfold rootFidelity
  congr 2
  apply HermitianMat.ext
  rw [HermitianMat.conj_apply_mat, HermitianMat.conj_apply_mat, HermitianMat.conj_apply_mat,
    (τ.conj V).sqrt.H.eq, hPh]
  calc (τ.conj V).sqrt.mat * (V * Vᴴ * ω'.mat * (V * Vᴴ)) * (τ.conj V).sqrt.mat
      = ((τ.conj V).sqrt.mat * (V * Vᴴ)) * ω'.mat * ((V * Vᴴ) * (τ.conj V).sqrt.mat) := by
        simp only [Matrix.mul_assoc]
    _ = (τ.conj V).sqrt.mat * ω'.mat * (τ.conj V).sqrt.mat := by rw [hP.1, hP.2]

omit [DecidableEq d₂] in
theorem trace_conj_isometry {V : Matrix d₂ d₁ ℂ} (hV : Vᴴ * V = 1) (ρ : HermitianMat d₁ ℂ) :
    (ρ.conj V).trace = ρ.trace := by
  rw [HermitianMat.trace_eq_re_trace, HermitianMat.trace_eq_re_trace, HermitianMat.conj_apply_mat,
    Matrix.trace_mul_cycle, hV, Matrix.one_mul]

private lemma cptp_mono (Λ : CPTPMap d₁ d₂) {A B : HermitianMat d₁ ℂ} (h : A ≤ B) :
    Λ.toHPMap A ≤ Λ.toHPMap B := by
  rw [HermitianMat.le_iff] at h ⊢
  have hpos : (Λ.map (B - A).mat).PosSemidef := Λ.pos h
  have hsub : (Λ.toHPMap B - Λ.toHPMap A).mat = Λ.map (B - A).mat := by
    rw [← map_sub]; rfl
  rwa [hsub]

omit [Fintype d₂] [DecidableEq d₂] in
private lemma trace_conj_proj_le {ρ : HermitianMat d₁ ℂ} {P : Matrix d₁ d₁ ℂ}
    (hρ : 0 ≤ ρ) (hPh : Pᴴ = P) (hPsq : P * P = P) :
    (ρ.conj P).trace ≤ ρ.trace := by
  have hQ_nn : 0 ≤ (ρ.conj (1 - P)).trace :=
    HermitianMat.trace_nonneg (HermitianMat.conj_nonneg _ hρ)
  have h1 : Pᴴ * P + (1 - P)ᴴ * (1 - P) = 1 := by
    rw [hPh, hPsq, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPsq]
    abel
  have hsum : (ρ.conj P).trace + (ρ.conj (1 - P)).trace = ρ.trace := by
    rw [HermitianMat.trace_eq_re_trace, HermitianMat.trace_eq_re_trace,
      HermitianMat.trace_eq_re_trace, ← map_add, HermitianMat.conj_apply_mat,
      HermitianMat.conj_apply_mat, Matrix.trace_mul_comm (P * ρ.mat) Pᴴ, ← Matrix.mul_assoc Pᴴ,
      Matrix.trace_mul_comm ((1 - P) * ρ.mat) (1 - P)ᴴ, ← Matrix.mul_assoc (1 - P)ᴴ,
      ← Matrix.trace_add, ← Matrix.add_mul, h1, Matrix.one_mul]
  linarith

end IsometryFidelity

/-! ## 2. Pinching CPTP maps -/

section Pinching

/-- Pinching Kraus operator projecting onto the `x`-th diagonal block of `X × B`. -/
private def pinchKraus (X B : Type*) [DecidableEq X] [DecidableEq B] (x : X) :
    Matrix (X × B) (X × B) ℂ :=
  fun ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ => if x₁ = x ∧ x₂ = x ∧ b₁ = b₂ then 1 else 0

/-- Pinching CPTP map on the left factor of `X × B`: projects onto block-diagonal `cq` form. -/
def pinchLeftCPTP (X B : Type*) [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] :
    CPTPMap (X × B) (X × B) where
  toLinearMap := MatrixMap.of_kraus (pinchKraus X B) (pinchKraus X B)
  cp := MatrixMap.of_kraus_isCompletelyPositive _
  TP := MatrixMap.IsTracePreserving.of_kraus_isTracePreserving _ _ (by
    ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
    rw [Matrix.sum_apply]
    have hterm : ∀ x : X, ((pinchKraus X B x)ᴴ * pinchKraus X B x) (x₁, b₁) (x₂, b₂) =
        if x = x₁ ∧ x₁ = x₂ ∧ b₁ = b₂ then 1 else 0 := fun x => by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x (fun x' _ hx' => Finset.sum_eq_zero fun _ _ => by
        simp [pinchKraus, Matrix.conjTranspose_apply, hx']) (by simp)]
      rw [Finset.sum_eq_single b₁ (fun b' _ hb' => by
        simp [pinchKraus, Matrix.conjTranspose_apply, hb']) (by simp)]
      simp only [pinchKraus, Matrix.conjTranspose_apply, true_and,
        apply_ite star, star_one, star_zero]
      by_cases hx1 : x₁ = x <;> by_cases hx2 : x₂ = x <;> by_cases hb : b₁ = b₂
      · subst hx1 hx2 hb; simp
      · subst hx1 hx2; simp [hb]
      · subst hx1; simp [hx2, Ne.symm hx2]
      · subst hx1; simp [hx2, Ne.symm hx2]
      · simp [hx1, Ne.symm hx1]
      · simp [hx1, Ne.symm hx1]
      · simp [hx1, Ne.symm hx1]
      · simp [hx1, Ne.symm hx1]
    simp_rw [hterm]
    by_cases h : x₁ = x₂ ∧ b₁ = b₂
    · rcases h with ⟨rfl, rfl⟩
      rw [Matrix.one_apply_eq]
      simp only [and_self, and_true]
      rw [Finset.sum_eq_single x₁ (fun x _ hx => by simp [hx]) (by simp)]; simp
    · have hne : (x₁, b₁) ≠ (x₂, b₂) := fun heq => h (Prod.mk.inj heq)
      rw [Matrix.one_apply_ne hne]
      exact Finset.sum_eq_zero fun _ _ => by simp [h])

theorem pinchLeftCPTP_apply {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (ρ : HermitianMat (X × B) ℂ) :
    (pinchLeftCPTP X B).toHPMap ρ = cq (diagBlock ρ) := by
  apply HermitianMat.ext
  ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
  change (MatrixMap.of_kraus (pinchKraus X B) (pinchKraus X B) ρ.mat) (x₁, b₁) (x₂, b₂) = _
  simp only [MatrixMap.of_kraus, LinearMap.coe_sum, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_apply, Matrix.sum_apply]
  have hterm : ∀ x : X,
      (pinchKraus X B x * ρ.mat * (pinchKraus X B x)ᴴ) (x₁, b₁) (x₂, b₂) =
        if x = x₁ ∧ x₁ = x₂ then ρ.mat (x₁, b₁) (x₁, b₂) else 0 := fun x => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x (fun x' _ hx' => Finset.sum_eq_zero fun _ _ => by
      simp [pinchKraus, Matrix.conjTranspose_apply, hx']) (by simp)]
    rw [Finset.sum_eq_single b₂ (fun b' _ hb' => by
      simp [pinchKraus, Matrix.conjTranspose_apply, Ne.symm hb']) (by simp)]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x (fun x' _ hx' => Finset.sum_eq_zero fun _ _ => by
      simp [pinchKraus, hx']) (by simp)]
    rw [Finset.sum_eq_single b₁ (fun b' _ hb' => by
      simp [pinchKraus, Ne.symm hb']) (by simp)]
    simp only [pinchKraus, Matrix.conjTranspose_apply, and_true,
      apply_ite star, star_one, star_zero]
    by_cases hx1 : x₁ = x <;> by_cases hx2 : x₂ = x
    · subst hx1 hx2; simp
    · subst hx1; simp [hx2, Ne.symm hx2]
    · subst hx2; simp [hx1, Ne.symm hx1]
    · simp [hx1, Ne.symm hx1]
  simp_rw [hterm]
  rw [cq_mat_apply]
  by_cases hx : x₁ = x₂
  · subst hx
    simp only [ite_true, and_true, diagBlock_mat]
    rw [Finset.sum_eq_single x₁ (fun x _ hne => by simp [hne]) (by simp)]; simp
  · simp [hx]

theorem pinchLeftCPTP_cq {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (ρ : X → HermitianMat B ℂ) :
    (pinchLeftCPTP X B).toHPMap (cq ρ) = cq ρ := by
  rw [pinchLeftCPTP_apply]
  congr 1; funext x; exact diagBlock_cq ρ x

/-- Pinching a Hermitian matrix on any coordinate given by `e : d ≃ X × B`. -/
def pinchAlong {d X B : Type*} [Fintype d] [DecidableEq d] [Fintype X] [DecidableEq X]
    [Fintype B] [DecidableEq B] (e : d ≃ X × B) : CPTPMap d d :=
  (CPTPMap.ofEquiv e.symm).compose ((pinchLeftCPTP X B).compose (CPTPMap.ofEquiv e))

theorem pinchAlong_apply {d X B : Type*} [Fintype d] [DecidableEq d] [Fintype X] [DecidableEq X]
    [Fintype B] [DecidableEq B] (e : d ≃ X × B) (ρ : HermitianMat d ℂ) :
    (pinchAlong e).toHPMap ρ = (cq (diagBlock (ρ.reindex e))).reindex e.symm := by
  apply HermitianMat.ext
  change (CPTPMap.ofEquiv e.symm).map ((pinchLeftCPTP X B).map ((CPTPMap.ofEquiv e).map ρ.mat)) = _
  have h1 : ((CPTPMap.ofEquiv e).map ρ.mat) = (ρ.reindex e).mat := rfl
  have h2 : (pinchLeftCPTP X B).map (ρ.reindex e).mat = (cq (diagBlock (ρ.reindex e))).mat :=
    congrArg HermitianMat.mat (pinchLeftCPTP_apply (ρ.reindex e))
  rw [h1, h2]
  rfl

private lemma traceRight_mono {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] {A B : HermitianMat (d₁ × d₂) ℂ} (h : A ≤ B) :
    A.traceRight ≤ B.traceRight :=
  cptp_mono CPTPMap.traceRight h

/-- Trace of `cq ρ` is positive implies `X` is nonempty. -/
private lemma nonempty_of_cq_trace_pos {X B : Type*} [Fintype X] [DecidableEq X]
    [Fintype B] [DecidableEq B] {ρ : X → HermitianMat B ℂ} (h : 0 < (cq ρ).trace) :
    Nonempty X ∧ Nonempty B := by
  constructor
  · by_contra hempty
    rw [not_nonempty_iff] at hempty
    rw [trace_cq, Finset.univ_eq_empty, Finset.sum_empty] at h
    exact lt_irrefl 0 h
  · by_contra hempty
    rw [not_nonempty_iff] at hempty
    rw [trace_cq] at h
    have h0 : ∀ x : X, (ρ x).trace = 0 := fun x => by
      rw [HermitianMat.trace_eq_re_trace, Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty, map_zero]
    simp_rw [h0, Finset.sum_const_zero] at h
    exact lt_irrefl 0 h

end Pinching

end ToolkitHelpers

/-! ## 3. Data processing (TL17 eq. 18) -/

/-- **Data processing for smooth min- and max-entropy** (TL17 eq. 18): proves
`ACQuantum.DataProcessing` unconditionally from Lean's standard axioms. -/
theorem dataProcessing_holds : DataProcessing := by
  intro X B C _ _ _ _ _ _ ρ Λ ε hsub hε0 hεlt
  have htr_pos : 0 < (cq ρ).trace := by
    have hsqrt_pos : 0 < √(cq ρ).trace := lt_of_le_of_lt hε0 hεlt
    exact Real.sqrt_pos.mp hsqrt_pos
  obtain ⟨hXne, hBne⟩ := nonempty_of_cq_trace_pos htr_pos
  have hCne : Nonempty C := by
    by_contra hCempty
    rw [not_nonempty_iff] at hCempty
    have h1 := Λ.TP (1 : Matrix B B ℂ)
    rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty, Matrix.trace_one] at h1
    have hBpos : (0 : ℂ) ≠ (Fintype.card B : ℂ) := by
      exact_mod_cast (Fintype.card_pos (α := B)).ne
    exact hBpos h1
  let idΛ : CPTPMap (X × B) (X × C) := CPTPMap.id ⊗ᶜᵖ Λ
  have hidΛ_kron : ∀ (A : HermitianMat X ℂ) (M : HermitianMat B ℂ),
      idΛ.toHPMap (A ⊗ₖ M) = A ⊗ₖ Λ.toHPMap M := fun A M => by
    apply HermitianMat.ext
    change (MatrixMap.kron (MatrixMap.id X ℂ) Λ.map (Matrix.kroneckerMap (· * ·) A.mat M.mat)) =
      Matrix.kroneckerMap (· * ·) A.mat (Λ.map M.mat)
    rw [MatrixMap.kron_map_of_kron_state]
    rfl
  have hidΛ_cq : idΛ.toHPMap (cq ρ) = cq fun x => Λ.toHPMap (ρ x) := by
    unfold cq
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => hidΛ_kron _ _
  constructor
  -- Part 1: `HminSmooth ε (cq ρ) ≤ HminSmooth ε (cq (Λ ∘ ρ))`.
  · rw [← hidΛ_cq]
    unfold HminSmooth
    refine iSup₂_le fun ρ' hρ' => ?_
    have hmem : idΛ.toHPMap ρ' ∈ ball (idΛ.toHPMap (cq ρ)) ε :=
      ⟨hρ'.1.map idΛ, (purifiedDist_map_le idΛ hρ'.1 hsub).trans hρ'.2⟩
    refine le_iSup₂_of_le (idΛ.toHPMap ρ') hmem ?_
    unfold Hmin
    refine iSup₂_le fun l ⟨τ, hle⟩ => ?_
    refine le_iSup₂_of_le l ⟨Λ τ, ?_⟩ le_rfl
    have hmap_le := cptp_mono idΛ hle
    rw [map_smul, hidΛ_kron] at hmap_le
    exact hmap_le
  -- Part 2: `HmaxSmooth ε (cq ρ) ≤ HmaxSmooth ε (cq (Λ ∘ ρ))`.
  · rw [← hidΛ_cq]
    unfold HmaxSmooth
    refine le_iInf₂ fun σ' hσ' => ?_
    -- Stinespring isometry `V : Matrix (C × E) B ℂ` from Kraus operators of `Λ`, with `E = C × B`.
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
      have hR : (Matrix.single j i (1 : ℂ)).trace = (1 : Matrix B B ℂ) i j := by
        by_cases hij : i = j
        · subst hij; simp [Matrix.trace_single_eq_same]
        · rw [Matrix.one_apply_ne hij]; exact Matrix.trace_single_eq_of_ne j i 1 (Ne.symm hij)
      rw [← hL, h1, hR]
    let V : Matrix ((X × C) × (C × B)) (X × B) ℂ :=
      fun ⟨⟨x', c⟩, k⟩ ⟨x, b⟩ => if x' = x then K k c b else 0
    have hV_conj : ∀ (x : X) (b : B) (x' : X) (c : C) (k : C × B),
        Vᴴ (x, b) ((x', c), k) = if x' = x then star (K k c b) else 0 := fun x b x' c k => by
      rw [Matrix.conjTranspose_apply]
      dsimp only [V]
      split_ifs <;> simp
    have hV_iso : Vᴴ * V = 1 := by
      ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_congr rfl fun xc _ => rfl]
      have hsplit : (∑ xc : X × C, ∑ k : C × B, Vᴴ (x₁, b₁) (xc, k) * V (xc, k) (x₂, b₂)) =
          ∑ x' : X, ∑ c : C, ∑ k : C × B, Vᴴ (x₁, b₁) ((x', c), k) * V ((x', c), k) (x₂, b₂) :=
        Fintype.sum_prod_type _
      rw [hsplit]
      by_cases hx : x₁ = x₂
      · subst hx
        rw [Finset.sum_eq_single x₁ (fun x' _ hx' => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by
            rw [hV_conj, ite_eq_right_iff.mpr (fun h => absurd h hx'), zero_mul]) (by simp)]
        have hsum : (∑ c : C, ∑ k : C × B, Vᴴ (x₁, b₁) ((x₁, c), k) * V ((x₁, c), k) (x₁, b₂)) =
            (∑ k : C × B, (K k)ᴴ * K k) b₁ b₂ := by
          rw [Finset.sum_comm, Matrix.sum_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hV_conj, Matrix.conjTranspose_apply]
          simp [V]
        rw [hsum, hTP, Matrix.one_apply, Matrix.one_apply]
        simp
      · have hne : (x₁, b₁) ≠ (x₂, b₂) := fun h => hx (congrArg Prod.fst h)
        rw [Matrix.one_apply_ne hne]
        refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun c _ =>
          Finset.sum_eq_zero fun k _ => ?_
        rw [hV_conj]
        by_cases h1 : x' = x₁
        · subst h1; simp [V, hx]
        · simp [h1]
    have hV_traceRight : ∀ M : HermitianMat (X × B) ℂ,
        (M.conj V).traceRight = idΛ.toHPMap M := fun M => by
      apply HermitianMat.ext
      ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
      rw [HermitianMat.traceRight_mat, Matrix.traceRight, Matrix.of_apply]
      have hL : (∑ k : C × B, (M.conj V).mat ((x₁, c₁), k) ((x₂, c₂), k)) =
          ∑ k : C × B, ∑ b₂ : B, ∑ b₁ : B, K k c₁ b₁ * M.mat (x₁, b₁) (x₂, b₂) * star (K k c₂ b₂) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [HermitianMat.conj_apply_mat, Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x₂ (fun x' _ hx' => Finset.sum_eq_zero fun b' _ => by
          rw [hV_conj, ite_eq_right_iff.mpr (fun h => absurd h.symm hx'), mul_zero]) (by simp)]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [hV_conj]
        simp only [ite_true]
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x₁ (fun x' _ hx' => Finset.sum_eq_zero fun _ _ => by
          simp [V, Ne.symm hx']) (by simp)]
        simp only [V, ite_true, Finset.sum_mul]
      have hR : (idΛ.toHPMap M).mat (x₁, c₁) (x₂, c₂) =
          ∑ b₁ : B, ∑ b₂ : B, ∑ k : C × B, K k c₁ b₁ * M.mat (x₁, b₁) (x₂, b₂) * star (K k c₂ b₂) := by
        change (MatrixMap.kron (MatrixMap.id X ℂ) Λ.map M.mat) (x₁, c₁) (x₂, c₂) = _
        rw [MatrixMap.kron_def]
        simp only [MatrixMap.id, LinearMap.id_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single x₁ (fun a₁ _ ha₁ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha₁]) (by simp)]
        rw [Finset.sum_eq_single x₂ (fun a₂ _ ha₂ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [ha₂]) (by simp)]
        simp only [hK', MatrixMap.of_kraus, LinearMap.coe_sum, LinearMap.coe_mk,
          AddHom.coe_mk, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single b₂ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        rw [Finset.sum_eq_single b₁ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp only [and_self, ite_true, mul_one]
        ring
      rw [hL, hR]
      rw [Finset.sum_comm]
      trans (∑ b₂ : B, ∑ b₁ : B, ∑ k : C × B, K k c₁ b₁ * M.mat (x₁, b₁) (x₂, b₂) * star (K k c₂ b₂))
      · refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_comm
      · exact Finset.sum_comm
    -- Lift `σ'` to `ω'` on `(X × C) × (C × B)` via Uhlmann's extension lemma.
    set ω : HermitianMat ((X × C) × (C × B)) ℂ := (cq ρ).conj V
    have hω_sub : SubNormalized ω :=
      ⟨HermitianMat.conj_nonneg V hsub.1, by rw [trace_conj_isometry hV_iso]; exact hsub.2⟩
    have hω_marg : ω.traceRight = idΛ.toHPMap (cq ρ) := hV_traceRight (cq ρ)
    have : Nonempty (C × B) := ⟨(Classical.arbitrary C, Classical.arbitrary B)⟩
    obtain ⟨ω', hω'_sub, hω'_marg, hω'_pd⟩ :=
      purifiedDist_exists_extension_traceRight ω σ' hω_sub hσ'.1
    -- Pull `ω'` back to `ρ' = ω'.conj Vᴴ` on `X × B`.
    set ρ' : HermitianMat (X × B) ℂ := ω'.conj Vᴴ
    have hρ'_nn : 0 ≤ ρ' := HermitianMat.conj_nonneg Vᴴ hω'_sub.1
    have hρ'_conjV : ρ'.conj V = ω'.conj (V * Vᴴ) := by
      apply HermitianMat.ext
      simp only [ρ', HermitianMat.conj_apply_mat, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hρ'_tr : ρ'.trace ≤ ω'.trace := by
      rw [← trace_conj_isometry hV_iso ρ', hρ'_conjV]
      have hP : (V * Vᴴ)ᴴ = V * Vᴴ := by simp [Matrix.conjTranspose_mul]
      have hPsq : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
        calc (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = V * Vᴴ := by rw [hV_iso, Matrix.mul_one]
      exact trace_conj_proj_le hω'_sub.1 hP hPsq
    have hρ'_sub : SubNormalized ρ' := ⟨hρ'_nn, hρ'_tr.trans hω'_sub.2⟩
    have hρ'_ball : ρ' ∈ ball (cq ρ) ε := by
      refine ⟨hρ'_sub, ?_⟩
      have hP : (V * Vᴴ)ᴴ = V * Vᴴ := by simp [Matrix.conjTranspose_mul]
      have hPsq : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
        calc (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = V * Vᴴ := by rw [hV_iso, Matrix.mul_one]
      have hω_fix : ω.conj (V * Vᴴ) = ω := by
        apply HermitianMat.ext
        simp only [ω, HermitianMat.conj_apply_mat, hP]
        calc V * Vᴴ * (V * (cq ρ).mat * Vᴴ) * (V * Vᴴ)
            = V * (Vᴴ * V) * (cq ρ).mat * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = V * (cq ρ).mat * Vᴴ := by rw [hV_iso, Matrix.mul_one, Matrix.mul_one]
      have hpd_eq : purifiedDist ρ' (cq ρ) = purifiedDist (ω'.conj (V * Vᴴ)) ω := by
        unfold purifiedDist genFidelity
        rw [← hρ'_conjV, rootFidelity_conj_isometry hV_iso hρ'_nn hsub.1,
          trace_conj_isometry hV_iso ρ', trace_conj_isometry hV_iso (cq ρ)]
      rw [hpd_eq, ← hω_fix]
      exact (purifiedDist_conj_proj_le hω'_sub hω_sub hP hPsq).trans
        (hω'_pd.trans (hω_marg ▸ hσ'.2))
    -- Show `Hmax ρ' ≤ Hmax σ'`.
    refine iInf₂_le_of_le ρ' hρ'_ball ?_
    unfold Hmax
    apply ENNReal.log_monotone
    refine iSup_le fun τ => ?_
    refine le_iSup_of_le (Λ τ) ?_
    apply ENNReal.ofReal_le_ofReal
    have hrf_le : rootFidelity ρ' ((1 : HermitianMat X ℂ) ⊗ₖ τ.M) ≤
        rootFidelity σ' ((1 : HermitianMat X ℂ) ⊗ₖ (Λ τ).M) := by
      have h1τ_nn : 0 ≤ (1 : HermitianMat X ℂ) ⊗ₖ τ.M :=
        HermitianMat.kronecker_nonneg (zero_le_one' _) τ.nonneg
      have h1 : rootFidelity ρ' ((1 : HermitianMat X ℂ) ⊗ₖ τ.M) =
          rootFidelity ω' (((1 : HermitianMat X ℂ) ⊗ₖ τ.M).conj V) := by
        rw [← rootFidelity_conj_isometry hV_iso hρ'_nn h1τ_nn, hρ'_conjV,
          rootFidelity_conj_proj_isometry hV_iso hω'_sub.1 h1τ_nn]
      rw [h1]
      have htrMap := rootFidelity_le_map (CPTPMap.traceRight (d₁ := X × C) (d₂ := C × B))
        hω'_sub.1 (HermitianMat.conj_nonneg V h1τ_nn)
      have htrL : (CPTPMap.traceRight (d₁ := X × C) (d₂ := C × B)).toHPMap ω' = σ' := by
        rw [← hω'_marg]; rfl
      have htrR : (CPTPMap.traceRight (d₁ := X × C) (d₂ := C × B)).toHPMap
          (((1 : HermitianMat X ℂ) ⊗ₖ τ.M).conj V) = (1 : HermitianMat X ℂ) ⊗ₖ (Λ τ).M := by
        change (((1 : HermitianMat X ℂ) ⊗ₖ τ.M).conj V).traceRight = _
        rw [hV_traceRight, hidΛ_kron]
        rfl
      rwa [htrL, htrR] at htrMap
    exact pow_le_pow_left₀ (HermitianMat.trace_nonneg (HermitianMat.sqrt_nonneg _)) hrf_le 2

/-! ## 4. Chain rule (TL17 eq. 19) -/

/-- **Chain rule for smooth min-entropy** (TL17 eq. 19): proves `ACQuantum.ChainRule`
unconditionally from Lean's standard axioms. -/
theorem chainRule_holds : ChainRule := by
  intro X A B _ _ _ _ _ _ ρ ε hsub hε0 hεlt
  have htr_pos : 0 < (cq ρ).trace := Real.sqrt_pos.mp (lt_of_le_of_lt hε0 hεlt)
  obtain ⟨hXne, _⟩ := nonempty_of_cq_trace_pos htr_pos
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  -- Rewrite `EReal` subtraction goal into `HminSmooth ε (∑ x, ρ x) ≤ HminSmooth ε ω + log |X|`.
  rw [EReal.sub_le_iff_le_add (by simp) (by simp)]
  unfold HminSmooth
  refine iSup₂_le fun τ hτ => ?_
  unfold Hmin
  refine iSup₂_le fun l ⟨σ, hle⟩ => ?_
  -- Lift `τ ∈ ball (∑ x, ρ x) ε` to an extension on `(A × B) × X`, reindex to `X × (A × B)`, pinch `X`.
  let eComm : (A × B) × X ≃ X × (A × B) := Equiv.prodComm (A × B) X
  have hmarg : ((cq ρ).reindex eComm.symm).traceRight = ∑ x : X, ρ x := by
    apply HermitianMat.ext
    ext ab₁ ab₂
    rw [HermitianMat.traceRight_mat, Matrix.traceRight, Matrix.of_apply,
      HermitianMat.mat_finset_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [HermitianMat.mat_reindex, Matrix.reindex_apply, Matrix.submatrix_apply, eComm,
      Equiv.symm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, cq_mat_apply, ite_true]
  obtain ⟨ω_raw, hω_raw_sub, hω_raw_marg, hω_raw_pd⟩ :=
    purifiedDist_exists_extension_traceRight ((cq ρ).reindex eComm.symm) τ
      (hsub.reindex' eComm.symm) hτ.1
  set ω₁ : HermitianMat (X × (A × B)) ℂ := ω_raw.reindex eComm
  have hω₁_sub : SubNormalized ω₁ := hω_raw_sub.reindex' eComm
  have hω₁_pd : purifiedDist ω₁ (cq ρ) ≤ ε := by
    have heq : cq ρ = ((cq ρ).reindex eComm.symm).reindex eComm := by
      simp [HermitianMat.reindex_reindex]
    rw [heq, purifiedDist_reindex']
    exact hω_raw_pd.trans (hmarg ▸ hτ.2)
  set ω₂ : HermitianMat (X × (A × B)) ℂ := (pinchLeftCPTP X (A × B)).toHPMap ω₁
  have hω₂_eq : ω₂ = cq (diagBlock ω₁) := pinchLeftCPTP_apply ω₁
  have hω₂_sub : SubNormalized ω₂ := hω₁_sub.map _
  have hω₂_pd : purifiedDist ω₂ (cq ρ) ≤ ε := by
    rw [← pinchLeftCPTP_cq ρ]
    exact (purifiedDist_map_le (pinchLeftCPTP X (A × B)) hω₁_sub hsub).trans hω₁_pd
  -- Each block `diagBlock ω₁ x` is `≤ ∑ x', diagBlock ω₁ x' = τ ≤ e^{-l} (1_A ⊗ σ)`.
  have hsum_blk : ∑ x : X, diagBlock ω₁ x = τ := by
    rw [← hω_raw_marg]
    apply HermitianMat.ext
    ext ab₁ ab₂
    rw [HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.traceRight_mat,
      Matrix.traceRight, Matrix.of_apply]
    refine Finset.sum_congr rfl fun x _ => rfl
  have hblk_le : ∀ x : X, diagBlock ω₁ x ≤ Real.exp (-l) • ((1 : HermitianMat A ℂ) ⊗ₖ σ.M) := fun x => by
    have h1 : diagBlock ω₁ x ≤ ∑ x' : X, diagBlock ω₁ x' := by
      have hdiff : (∑ x' : X, diagBlock ω₁ x') - diagBlock ω₁ x =
          ∑ x' ∈ Finset.univ.erase x, diagBlock ω₁ x' := by
        rw [← Finset.add_sum_erase Finset.univ (fun x' => diagBlock ω₁ x') (Finset.mem_univ x),
          add_sub_cancel_left]
      rw [HermitianMat.le_iff, ← HermitianMat.zero_le_iff, hdiff]
      exact Finset.sum_nonneg fun x' _ => diagBlock_nonneg hω₁_sub.1 x'
    exact h1.trans (hsum_blk ▸ hle)
  -- Reindex `ω₂` along `Equiv.behind X A B` and build the witness `σ_XB = |X|⁻¹ (1_X ⊗ σ)`.
  set ω₃ : HermitianMat (A × (X × B)) ℂ := ω₂.reindex (Equiv.behind X A B)
  have hω₃_ball : ω₃ ∈ ball ((cq ρ).reindex (Equiv.behind X A B)) ε :=
    ⟨hω₂_sub.reindex' _, by rw [purifiedDist_reindex']; exact hω₂_pd⟩
  let σ_XB : MState (X × B) :=
    { M := (Fintype.card X : ℝ)⁻¹ • ((1 : HermitianMat X ℂ) ⊗ₖ σ.M)
      nonneg := smul_nonneg (inv_nonneg.mpr hXpos.le)
        (HermitianMat.kronecker_nonneg (zero_le_one' _) σ.nonneg)
      tr := by
        rw [HermitianMat.trace_smul, HermitianMat.trace_kronecker, HermitianMat.trace_one, σ.tr,
          mul_one, inv_mul_cancel₀ hXpos.ne'] }
  have hω₃_le : ω₃ ≤ Real.exp (-(l - Real.log (Fintype.card X))) •
      ((1 : HermitianMat A ℂ) ⊗ₖ σ_XB.M) := by
    have hexp : Real.exp (-(l - Real.log (Fintype.card X))) * (Fintype.card X : ℝ)⁻¹ = Real.exp (-l) := by
      rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hXpos, mul_comm (Fintype.card X : ℝ),
        mul_assoc, mul_inv_cancel₀ hXpos.ne', mul_one]
    have hrhs : Real.exp (-(l - Real.log (Fintype.card X))) • ((1 : HermitianMat A ℂ) ⊗ₖ σ_XB.M) =
        (cq fun _ : X => Real.exp (-l) • ((1 : HermitianMat A ℂ) ⊗ₖ σ.M)).reindex (Equiv.behind X A B) := by
      apply HermitianMat.ext
      ext ⟨a₁, x₁, b₁⟩ ⟨a₂, x₂, b₂⟩
      simp only [σ_XB, HermitianMat.mat_smul, HermitianMat.kronecker_mat, Matrix.smul_apply,
        Matrix.kroneckerMap_apply, HermitianMat.mat_one, Matrix.one_apply, HermitianMat.mat_reindex,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.behind, Equiv.coe_fn_symm_mk,
        cq_mat_apply, Complex.real_smul]
      by_cases hx : x₁ = x₂ <;> by_cases ha : a₁ = a₂
      · subst hx ha
        simp only [ite_true, one_mul, ← mul_assoc, ← Complex.ofReal_mul, hexp]
      · subst hx; simp [ha]
      · simp [hx]
      · simp [hx]
    rw [hrhs, reindex_le_iff', hω₂_eq]
    rw [HermitianMat.le_iff, ← HermitianMat.zero_le_iff]
    have hsub_cq : (cq fun _ : X => Real.exp (-l) • ((1 : HermitianMat A ℂ) ⊗ₖ σ.M)) -
        cq (diagBlock ω₁) =
        cq fun x : X => Real.exp (-l) • ((1 : HermitianMat A ℂ) ⊗ₖ σ.M) - diagBlock ω₁ x := by
      apply HermitianMat.ext; ext ⟨x₁, ab₁⟩ ⟨x₂, ab₂⟩
      simp only [HermitianMat.mat_sub, Matrix.sub_apply, cq_mat_apply]
      split_ifs <;> simp
    rw [hsub_cq]
    exact cq_nonneg fun x => HermitianMat.zero_le_iff.mpr (HermitianMat.le_iff.mp (hblk_le x))
  have hl_le : ((l - Real.log (Fintype.card X) : ℝ) : EReal) ≤
      HminSmooth ε ((cq ρ).reindex (Equiv.behind X A B)) :=
    le_iSup₂_of_le ω₃ hω₃_ball (le_iSup₂_of_le (l - Real.log (Fintype.card X)) ⟨σ_XB, hω₃_le⟩ le_rfl)
  rw [EReal.coe_sub] at hl_le
  exact (EReal.sub_le_iff_le_add (by simp) (by simp)).mp hl_le

/-! ## 5. Restricting to an event (TL17 Lemma 10) -/

/-- **Restricting to an event** (TL17 Lemma 10): proves `ACQuantum.RestrictEvent`
unconditionally from Lean's standard axioms. -/
theorem restrictEvent_holds : RestrictEvent := by
  intro X Y A B _ _ _ _ _ _ _ _ ρ Ω _ ε hsub hprob hε0 _
  have hYne : Nonempty Y := by
    by_contra hYempty
    rw [not_nonempty_iff] at hYempty
    unfold prob at hprob
    rw [Fintype.sum_prod_type] at hprob
    simp [Finset.univ_eq_empty] at hprob
  constructor
  -- Part 1: `(AX, BY)` with `Y` kept.
  · unfold HminSmooth
    refine iSup₂_le fun τ hτ => ?_
    unfold Hmin
    refine iSup₂_le fun l ⟨σ, hle⟩ => ?_
    -- Pinch `τ` on `Y` (fixing `(cq ρ).reindex joinBoth` and making `σ` diagonal in `Y`).
    let eY : (A × X) × (B × Y) ≃ Y × ((A × X) × B) :=
      { toFun := fun ⟨⟨a, x⟩, ⟨b, y⟩⟩ => (y, ((a, x), b))
        invFun := fun ⟨y, ⟨⟨a, x⟩, b⟩⟩ => ((a, x), (b, y))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eBY : B × Y ≃ Y × B := Equiv.prodComm B Y
    let pinchY : CPTPMap ((A × X) × (B × Y)) ((A × X) × (B × Y)) := pinchAlong eY
    let pinchBY : CPTPMap (B × Y) (B × Y) := pinchAlong eBY
    have hpinchY_mat : ∀ M : HermitianMat ((A × X) × (B × Y)) ℂ, ∀ p q,
        (pinchY.toHPMap M).mat p q = if p.2.2 = q.2.2 then M.mat p q else 0 := fun M ⟨⟨a₁, x₁⟩, ⟨b₁, y₁⟩⟩ ⟨⟨a₂, x₂⟩, ⟨b₂, y₂⟩⟩ => by
      rw [pinchAlong_apply]
      simp only [HermitianMat.mat_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, cq_mat_apply, diagBlock_mat, eY, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      by_cases hy : y₁ = y₂
      · subst hy; simp
      · simp [hy]
    have hpinchBY_mat : ∀ M : HermitianMat (B × Y) ℂ, ∀ p q,
        (pinchBY.toHPMap M).mat p q = if p.2 = q.2 then M.mat p q else 0 := fun M ⟨b₁, y₁⟩ ⟨b₂, y₂⟩ => by
      rw [pinchAlong_apply]
      simp only [HermitianMat.mat_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, cq_mat_apply, diagBlock_mat, eBY, Equiv.prodComm_apply, Prod.swap_prod_mk]
      by_cases hy : y₁ = y₂
      · subst hy; simp
      · simp [hy]
    have hpinchY_fix : pinchY.toHPMap ((cq ρ).reindex (Equiv.joinBoth X Y A B)) =
        (cq ρ).reindex (Equiv.joinBoth X Y A B) := by
      apply HermitianMat.ext; ext ⟨⟨a₁, x₁⟩, ⟨b₁, y₁⟩⟩ ⟨⟨a₂, x₂⟩, ⟨b₂, y₂⟩⟩
      rw [hpinchY_mat]
      simp only [HermitianMat.mat_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.joinBoth, Equiv.coe_fn_symm_mk, cq_mat_apply]
      by_cases hy : y₁ = y₂
      · simp [hy]
      · simp [hy]
    have hpinchY_kron : pinchY.toHPMap ((1 : HermitianMat (A × X) ℂ) ⊗ₖ σ.M) =
        (1 : HermitianMat (A × X) ℂ) ⊗ₖ (pinchBY σ).M := by
      apply HermitianMat.ext; ext ⟨ax₁, by₁⟩ ⟨ax₂, by₂⟩
      rw [hpinchY_mat]
      change (if by₁.2 = by₂.2 then _ else 0) =
        ((1 : HermitianMat (A × X) ℂ) ⊗ₖ pinchBY.toHPMap σ.M).mat (ax₁, by₁) (ax₂, by₂)
      simp only [HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply, hpinchBY_mat]
      split_ifs <;> simp
    set τ₁ : HermitianMat ((A × X) × (B × Y)) ℂ := pinchY.toHPMap τ
    have hτ₁_sub : SubNormalized τ₁ := hτ.1.map pinchY
    have hτ₁_pd : purifiedDist τ₁ ((cq ρ).reindex (Equiv.joinBoth X Y A B)) ≤ ε := by
      rw [← hpinchY_fix]
      exact (purifiedDist_map_le pinchY hτ.1 (hsub.reindex' _)).trans hτ.2
    have hτ₁_le : τ₁ ≤ Real.exp (-l) • ((1 : HermitianMat (A × X) ℂ) ⊗ₖ (pinchBY σ).M) := by
      rw [← hpinchY_kron, ← map_smul]
      exact cptp_mono pinchY hle
    -- Project `τ₁` by `P_Ω`.
    let PΩ : Matrix ((A × X) × (B × Y)) ((A × X) × (B × Y)) ℂ :=
      Matrix.diagonal fun ⟨⟨_, x⟩, ⟨_, y⟩⟩ => if Ω (x, y) then 1 else 0
    have hPΩh : PΩᴴ = PΩ := by
      ext p q
      simp only [PΩ, Matrix.diagonal_conjTranspose, Matrix.diagonal_apply, Pi.star_apply,
        apply_ite star, star_one, star_zero]
    have hPΩsq : PΩ * PΩ = PΩ := by
      ext p q; simp only [PΩ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs <;> simp
    have hρΩ : ((cq ρ).reindex (Equiv.joinBoth X Y A B)).conj PΩ =
        (cq (restrict Ω ρ)).reindex (Equiv.joinBoth X Y A B) := by
      apply HermitianMat.ext; ext ⟨⟨a₁, x₁⟩, ⟨b₁, y₁⟩⟩ ⟨⟨a₂, x₂⟩, ⟨b₂, y₂⟩⟩
      rw [HermitianMat.conj_apply_mat, hPΩh]
      simp only [PΩ, Matrix.diagonal_mul, Matrix.mul_diagonal, HermitianMat.mat_reindex,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.joinBoth, Equiv.coe_fn_symm_mk,
        cq_mat_apply, restrict]
      by_cases h1 : (x₁, y₁) = (x₂, y₂)
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        by_cases hΩ : Ω (x₁, y₁) <;> simp [hΩ]
      · simp [h1]
    set τ₂ : HermitianMat ((A × X) × (B × Y)) ℂ := τ₁.conj PΩ
    have hτ₂_sub : SubNormalized τ₂ :=
      ⟨HermitianMat.conj_nonneg PΩ hτ₁_sub.1, (trace_conj_proj_le hτ₁_sub.1 hPΩh hPΩsq).trans hτ₁_sub.2⟩
    have hτ₂_ball : τ₂ ∈ ball ((cq (restrict Ω ρ)).reindex (Equiv.joinBoth X Y A B)) ε :=
      ⟨hτ₂_sub, hρΩ ▸ (purifiedDist_conj_proj_le hτ₁_sub (hsub.reindex' _) hPΩh hPΩsq).trans hτ₁_pd⟩
    -- Since `(1_{AX} ⊗ pinchBY σ)` commutes with `P_Ω`, its projection is `≤` itself!
    have hτ₂_le : τ₂ ≤ Real.exp (-l) • ((1 : HermitianMat (A × X) ℂ) ⊗ₖ (pinchBY σ).M) := by
      have h1 : τ₂ ≤ (Real.exp (-l) • ((1 : HermitianMat (A × X) ℂ) ⊗ₖ (pinchBY σ).M)).conj PΩ := by
        rw [HermitianMat.le_iff] at hτ₁_le ⊢
        have hsub' : ((Real.exp (-l) • ((1 : HermitianMat (A × X) ℂ) ⊗ₖ (pinchBY σ).M)).conj PΩ -
            τ₂).mat =
            ((Real.exp (-l) • ((1 : HermitianMat (A × X) ℂ) ⊗ₖ (pinchBY σ).M) - τ₁).conj PΩ).mat := by
          simp only [τ₂, HermitianMat.conj_apply_mat, HermitianMat.mat_sub, Matrix.mul_sub, Matrix.sub_mul]
        rw [hsub']
        exact HermitianMat.zero_le_iff.mp (HermitianMat.conj_nonneg PΩ (HermitianMat.zero_le_iff.mpr hτ₁_le))
      have h2 : (Real.exp (-l) • ((1 : HermitianMat (A × X) ℂ) ⊗ₖ (pinchBY σ).M)).conj PΩ ≤
          Real.exp (-l) • ((1 : HermitianMat (A × X) ℂ) ⊗ₖ (pinchBY σ).M) := by
        rw [HermitianMat.le_iff, ← HermitianMat.zero_le_iff]
        set M : HermitianMat ((A × X) × (B × Y)) ℂ :=
          Real.exp (-l) • ((1 : HermitianMat (A × X) ℂ) ⊗ₖ (pinchBY σ).M)
        have hM_nn : 0 ≤ M := smul_nonneg (Real.exp_pos _).le
          (HermitianMat.kronecker_nonneg (zero_le_one' _) (pinchBY σ).nonneg)
        have hdiff : M - M.conj PΩ = M.conj (1 - PΩ) := by
          apply HermitianMat.ext; ext ⟨⟨a₁, x₁⟩, ⟨b₁, y₁⟩⟩ ⟨⟨a₂, x₂⟩, ⟨b₂, y₂⟩⟩
          have h1P : (1 : Matrix ((A × X) × (B × Y)) ((A × X) × (B × Y)) ℂ) - PΩ =
              Matrix.diagonal fun ⟨⟨_, x⟩, ⟨_, y⟩⟩ => if Ω (x, y) then 0 else 1 := by
            ext p q; simp only [PΩ, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
            by_cases hpq : p = q
            · subst hpq; split_ifs <;> simp
            · simp [hpq]
          have h1Ph : ((1 : Matrix ((A × X) × (B × Y)) ((A × X) × (B × Y)) ℂ) - PΩ)ᴴ = 1 - PΩ := by
            simp [hPΩh]
          rw [HermitianMat.mat_sub, Matrix.sub_apply, HermitianMat.conj_apply_mat,
            HermitianMat.conj_apply_mat, hPΩh, h1Ph, h1P]
          simp only [PΩ, Matrix.diagonal_mul, Matrix.mul_diagonal]
          change M.mat _ _ - _ = _
          have hM_diag : ∀ p q : (A × X) × (B × Y), p.1.2 ≠ q.1.2 ∨ p.2.2 ≠ q.2.2 → M.mat p q = 0 := by
            intro ⟨⟨a₁', x₁'⟩, ⟨b₁', y₁'⟩⟩ ⟨⟨a₂', x₂'⟩, ⟨b₂', y₂'⟩⟩ hne
            dsimp only [M]
            change (Real.exp (-l) • ((1 : HermitianMat (A × X) ℂ) ⊗ₖ pinchBY.toHPMap σ.M)).mat _ _ = 0
            simp only [HermitianMat.mat_smul, HermitianMat.kronecker_mat, Matrix.smul_apply,
              Matrix.kroneckerMap_apply, HermitianMat.mat_one, Matrix.one_apply, hpinchBY_mat]
            rcases hne with hx | hy
            · have : (a₁', x₁') ≠ (a₂', x₂') := fun h => hx (congrArg Prod.snd h)
              simp [this]
            · simp [hy]
          by_cases hxy : x₁ = x₂ ∧ y₁ = y₂
          · rcases hxy with ⟨rfl, rfl⟩
            by_cases hΩ : Ω (x₁, y₁) <;> simp [hΩ]
          · have hne : x₁ ≠ x₂ ∨ y₁ ≠ y₂ := by tauto
            have h0 := hM_diag ⟨⟨a₁, x₁⟩, ⟨b₁, y₁⟩⟩ ⟨⟨a₂, x₂⟩, ⟨b₂, y₂⟩⟩ hne
            rw [h0]; simp
        rw [hdiff]
        exact HermitianMat.conj_nonneg _ hM_nn
      exact h1.trans h2
    exact le_iSup₂_of_le τ₂ hτ₂_ball (le_iSup₂_of_le l ⟨pinchBY σ, hτ₂_le⟩ le_rfl)
  -- Part 2: `(AX, B)` with `Y` forgotten.
  · unfold HminSmooth
    refine iSup₂_le fun τ hτ => ?_
    unfold Hmin
    refine iSup₂_le fun l ⟨σ, hle⟩ => ?_
    -- Pinch `τ` on `X` first (fixes `(cq (∑_y ρ)).reindex joinLeft` and `1_{AX} ⊗ σ`).
    let eX : (A × X) × B ≃ X × (A × B) :=
      { toFun := fun ⟨⟨a, x⟩, b⟩ => (x, (a, b))
        invFun := fun ⟨x, ⟨a, b⟩⟩ => ((a, x), b)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let pinchX : CPTPMap ((A × X) × B) ((A × X) × B) := pinchAlong eX
    have hpinchX_mat : ∀ M : HermitianMat ((A × X) × B) ℂ, ∀ p q,
        (pinchX.toHPMap M).mat p q = if p.1.2 = q.1.2 then M.mat p q else 0 := fun M ⟨⟨a₁, x₁⟩, b₁⟩ ⟨⟨a₂, x₂⟩, b₂⟩ => by
      rw [pinchAlong_apply]
      simp only [HermitianMat.mat_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, cq_mat_apply, diagBlock_mat, eX, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      by_cases hx : x₁ = x₂
      · subst hx; simp
      · simp [hx]
    have hpinchX_fix : pinchX.toHPMap ((cq fun x => ∑ y, ρ (x, y)).reindex (Equiv.joinLeft X A B)) =
        (cq fun x => ∑ y, ρ (x, y)).reindex (Equiv.joinLeft X A B) := by
      apply HermitianMat.ext; ext ⟨⟨a₁, x₁⟩, b₁⟩ ⟨⟨a₂, x₂⟩, b₂⟩
      rw [hpinchX_mat]
      simp only [HermitianMat.mat_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.joinLeft, Equiv.coe_fn_symm_mk, cq_mat_apply]
      split_ifs <;> simp_all
    have hpinchX_kron : pinchX.toHPMap ((1 : HermitianMat (A × X) ℂ) ⊗ₖ σ.M) =
        (1 : HermitianMat (A × X) ℂ) ⊗ₖ σ.M := by
      apply HermitianMat.ext; ext ⟨⟨a₁, x₁⟩, b₁⟩ ⟨⟨a₂, x₂⟩, b₂⟩
      rw [hpinchX_mat]
      simp only [HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply, HermitianMat.mat_one,
        Matrix.one_apply]
      by_cases hx : x₁ = x₂
      · simp [hx]
      · have : (a₁, x₁) ≠ (a₂, x₂) := fun h => hx (congrArg Prod.snd h)
        simp [hx, this]
    set τ₁ : HermitianMat ((A × X) × B) ℂ := pinchX.toHPMap τ
    have hτ₁_sub : SubNormalized τ₁ := hτ.1.map pinchX
    have hτ₁_le : τ₁ ≤ Real.exp (-l) • ((1 : HermitianMat (A × X) ℂ) ⊗ₖ σ.M) := by
      rw [← hpinchX_kron, ← map_smul]
      exact cptp_mono pinchX hle
    -- Reindex `cq ρ` to `((A × X) × B) × Y` whose `traceRight` is `(cq (∑_y ρ)).reindex joinLeft`.
    let eFull : (X × Y) × (A × B) ≃ ((A × X) × B) × Y :=
      { toFun := fun ⟨⟨x, y⟩, ⟨a, b⟩⟩ => (((a, x), b), y)
        invFun := fun ⟨⟨⟨a, x⟩, b⟩, y⟩ => ((x, y), (a, b))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    set ρFull : HermitianMat (((A × X) × B) × Y) ℂ := (cq ρ).reindex eFull
    have hρFull_sub : SubNormalized ρFull := hsub.reindex' eFull
    have hρFull_marg : ρFull.traceRight = (cq fun x => ∑ y, ρ (x, y)).reindex (Equiv.joinLeft X A B) := by
      apply HermitianMat.ext; ext ⟨⟨a₁, x₁⟩, b₁⟩ ⟨⟨a₂, x₂⟩, b₂⟩
      rw [HermitianMat.traceRight_mat, Matrix.traceRight, Matrix.of_apply]
      simp only [ρFull, HermitianMat.mat_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        eFull, Equiv.joinLeft, Equiv.coe_fn_symm_mk, cq_mat_apply, HermitianMat.mat_finset_sum,
        Matrix.sum_apply]
      by_cases hx : x₁ = x₂
      · subst hx; simp
      · simp [hx]
    have hτ₁_pd : purifiedDist τ₁ ρFull.traceRight ≤ ε := by
      rw [hρFull_marg, ← hpinchX_fix]
      exact (purifiedDist_map_le pinchX hτ.1 (hρFull_marg ▸ hρFull_sub.map CPTPMap.traceRight)).trans hτ.2
    -- Lift `τ₁` to `ω₁` on `((A × X) × B) × Y`, then pinch on `X × Y`.
    obtain ⟨ω₁, hω₁_sub, hω₁_marg, hω₁_pd⟩ :=
      purifiedDist_exists_extension_traceRight ρFull τ₁ hρFull_sub hτ₁_sub
    let pinchXY : CPTPMap (((A × X) × B) × Y) (((A × X) × B) × Y) := pinchAlong eFull.symm
    have hpinchXY_mat : ∀ M : HermitianMat (((A × X) × B) × Y) ℂ, ∀ p q,
        (pinchXY.toHPMap M).mat p q =
          if p.1.1.2 = q.1.1.2 ∧ p.2 = q.2 then M.mat p q else 0 :=
      fun M ⟨⟨⟨a₁, x₁⟩, b₁⟩, y₁⟩ ⟨⟨⟨a₂, x₂⟩, b₂⟩, y₂⟩ => by
      rw [pinchAlong_apply]
      simp only [HermitianMat.mat_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, cq_mat_apply, diagBlock_mat, eFull, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        Prod.mk.injEq]
      by_cases hxy : x₁ = x₂ ∧ y₁ = y₂
      · rcases hxy with ⟨rfl, rfl⟩; simp
      · simp [hxy]
    have hpinchXY_fix : pinchXY.toHPMap ρFull = ρFull := by
      apply HermitianMat.ext; ext ⟨⟨⟨a₁, x₁⟩, b₁⟩, y₁⟩ ⟨⟨⟨a₂, x₂⟩, b₂⟩, y₂⟩
      rw [hpinchXY_mat]
      simp only [ρFull, HermitianMat.mat_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        eFull, Equiv.coe_fn_symm_mk, cq_mat_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
    set ω₂ : HermitianMat (((A × X) × B) × Y) ℂ := pinchXY.toHPMap ω₁
    have hω₂_sub : SubNormalized ω₂ := hω₁_sub.map pinchXY
    have hω₂_pd : purifiedDist ω₂ ρFull ≤ ε := by
      rw [← hpinchXY_fix]
      exact (purifiedDist_map_le pinchXY hω₁_sub hρFull_sub).trans (hω₁_pd.trans hτ₁_pd)
    have hω₂_marg : ω₂.traceRight = τ₁ := by
      apply HermitianMat.ext; ext ⟨⟨a₁, x₁⟩, b₁⟩ ⟨⟨a₂, x₂⟩, b₂⟩
      rw [HermitianMat.traceRight_mat, Matrix.traceRight, Matrix.of_apply]
      have h1 : (∑ y : Y, ω₂.mat (((a₁, x₁), b₁), y) (((a₂, x₂), b₂), y)) =
          if x₁ = x₂ then ω₁.traceRight.mat ((a₁, x₁), b₁) ((a₂, x₂), b₂) else 0 := by
        have h2 : ∀ y : Y, ω₂.mat (((a₁, x₁), b₁), y) (((a₂, x₂), b₂), y) =
            if x₁ = x₂ then ω₁.mat (((a₁, x₁), b₁), y) (((a₂, x₂), b₂), y) else 0 := fun y => by
          dsimp only [ω₂]
          rw [hpinchXY_mat]
          simp only [and_true]
        simp_rw [h2]
        by_cases hx : x₁ = x₂
        · subst hx
          simp only [ite_true]
          rfl
        · simp [hx]
      rw [h1, hω₁_marg]
      have hτ₁_diag : (if x₁ = x₂ then τ₁.mat ((a₁, x₁), b₁) ((a₂, x₂), b₂) else 0) =
          τ₁.mat ((a₁, x₁), b₁) ((a₂, x₂), b₂) := by
        dsimp only [τ₁]
        rw [hpinchX_mat]
        split_ifs <;> rfl
      exact hτ₁_diag
    -- Project `ω₂` by `P_Ω` and trace out `Y`.
    let PΩ : Matrix (((A × X) × B) × Y) (((A × X) × B) × Y) ℂ :=
      Matrix.diagonal fun ⟨⟨⟨_, x⟩, _⟩, y⟩ => if Ω (x, y) then 1 else 0
    have hPΩh : PΩᴴ = PΩ := by
      ext p q
      simp only [PΩ, Matrix.diagonal_conjTranspose, Matrix.diagonal_apply, Pi.star_apply,
        apply_ite star, star_one, star_zero]
    have hPΩsq : PΩ * PΩ = PΩ := by
      ext p q; simp only [PΩ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs <;> simp
    have hρΩ_marg : (ρFull.conj PΩ).traceRight =
        (cq fun x => ∑ y, restrict Ω ρ (x, y)).reindex (Equiv.joinLeft X A B) := by
      apply HermitianMat.ext; ext ⟨⟨a₁, x₁⟩, b₁⟩ ⟨⟨a₂, x₂⟩, b₂⟩
      rw [HermitianMat.traceRight_mat, Matrix.traceRight, Matrix.of_apply]
      simp only [ρFull, HermitianMat.conj_apply_mat, hPΩh, PΩ, Matrix.diagonal_mul,
        Matrix.mul_diagonal, HermitianMat.mat_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        eFull, Equiv.joinLeft, Equiv.coe_fn_symm_mk, cq_mat_apply, HermitianMat.mat_finset_sum,
        Matrix.sum_apply, restrict]
      by_cases hx : x₁ = x₂
      · subst hx
        simp only [ite_true]
        refine Finset.sum_congr rfl fun y _ => by by_cases hΩ : Ω (x₁, y) <;> simp [hΩ]
      · simp [hx]
    set τ₂ : HermitianMat ((A × X) × B) ℂ := (ω₂.conj PΩ).traceRight
    have hω₂_conj_sub : SubNormalized (ω₂.conj PΩ) :=
      ⟨HermitianMat.conj_nonneg PΩ hω₂_sub.1, (trace_conj_proj_le hω₂_sub.1 hPΩh hPΩsq).trans hω₂_sub.2⟩
    have hρFull_conj_sub : SubNormalized (ρFull.conj PΩ) :=
      ⟨HermitianMat.conj_nonneg PΩ hρFull_sub.1, (trace_conj_proj_le hρFull_sub.1 hPΩh hPΩsq).trans hρFull_sub.2⟩
    have hτ₂_ball : τ₂ ∈ ball ((cq fun x => ∑ y, restrict Ω ρ (x, y)).reindex (Equiv.joinLeft X A B)) ε := by
      refine ⟨hω₂_conj_sub.map CPTPMap.traceRight, ?_⟩
      rw [← hρΩ_marg]
      exact (purifiedDist_map_le CPTPMap.traceRight hω₂_conj_sub hρFull_conj_sub).trans
        ((purifiedDist_conj_proj_le hω₂_sub hρFull_sub hPΩh hPΩsq).trans hω₂_pd)
    -- Since `ω₂` is diagonal in `X × Y`, `ω₂.conj P_Ω ≤ ω₂`, so `τ₂ ≤ ω₂.traceRight = τ₁ ≤ e^{-l} (1 ⊗ σ)`.
    have hω₂_conj_le : ω₂.conj PΩ ≤ ω₂ := by
      rw [HermitianMat.le_iff, ← HermitianMat.zero_le_iff]
      have hdiff : ω₂ - ω₂.conj PΩ = ω₂.conj (1 - PΩ) := by
        apply HermitianMat.ext; ext ⟨⟨⟨a₁, x₁⟩, b₁⟩, y₁⟩ ⟨⟨⟨a₂, x₂⟩, b₂⟩, y₂⟩
        have h1P : (1 : Matrix (((A × X) × B) × Y) (((A × X) × B) × Y) ℂ) - PΩ =
            Matrix.diagonal fun ⟨⟨⟨_, x⟩, _⟩, y⟩ => if Ω (x, y) then 0 else 1 := by
          ext p q; simp only [PΩ, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
          by_cases hpq : p = q
          · subst hpq; split_ifs <;> simp
          · simp [hpq]
        have h1Ph : ((1 : Matrix (((A × X) × B) × Y) (((A × X) × B) × Y) ℂ) - PΩ)ᴴ = 1 - PΩ := by
          simp [hPΩh]
        rw [HermitianMat.mat_sub, Matrix.sub_apply, HermitianMat.conj_apply_mat,
          HermitianMat.conj_apply_mat, hPΩh, h1Ph, h1P]
        simp only [PΩ, Matrix.diagonal_mul, Matrix.mul_diagonal]
        dsimp only [ω₂]
        rw [hpinchXY_mat]
        by_cases hxy : x₁ = x₂ ∧ y₁ = y₂
        · rcases hxy with ⟨rfl, rfl⟩
          by_cases hΩ : Ω (x₁, y₁) <;> simp [hΩ]
        · simp [hxy]
      rw [hdiff]
      exact HermitianMat.conj_nonneg _ hω₂_sub.1
    have hτ₂_le : τ₂ ≤ Real.exp (-l) • ((1 : HermitianMat (A × X) ℂ) ⊗ₖ σ.M) := by
      have h1 : τ₂ ≤ ω₂.traceRight := traceRight_mono hω₂_conj_le
      exact h1.trans (hω₂_marg ▸ hτ₁_le)
    exact le_iSup₂_of_le τ₂ hτ₂_ball (le_iSup₂_of_le l ⟨σ, hτ₂_le⟩ le_rfl)

/-- Assemble `QIFacts` from the sole remaining hypothesis `UncertaintyRelation`, discharging
`LeftoverHash`, `DataProcessing`, `ChainRule`, `SmoothingEvent`, and `RestrictEvent`. -/
theorem QIFacts.ofUncertainty (hEUR : UncertaintyRelation) : QIFacts where
  uncertainty := hEUR
  leftoverHash := leftoverHash_holds
  dataProcessing := dataProcessing_holds
  chainRule := chainRule_holds
  smoothing := smoothingEvent_holds
  restriction := restrictEvent_holds

/-- info: 'ACQuantum.dataProcessing_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dataProcessing_holds

/-- info: 'ACQuantum.chainRule_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chainRule_holds

/-- info: 'ACQuantum.restrictEvent_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms restrictEvent_holds

/-- info: 'ACQuantum.QIFacts.ofUncertainty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QIFacts.ofUncertainty

end ACQuantum

end
