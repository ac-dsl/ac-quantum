/-
# Quantum Leftover Hash Lemma (`leftoverHash_holds`)

Proves `ACQuantum.LeftoverHash` (Tomamichel–Leverrier 2017, Prop. 9; Renner 2005, Lemma 5.5.1)
directly on `physlib`'s `HermitianMat` from Lean's standard axioms only:

1. **Diagonal blocks** (`diagBlock`): extracts the `x`-th block of an arbitrary Hermitian matrix
   on `X × D`, preserving positivity, order (`ρ ≤ e^{-l} (1_X ⊗ τ) → diagBlock ρ x ≤ e^{-l} τ`),
   and total trace.
2. **Hashing & uniform-key CPTP channels** (`hashCPTP`, `unifCPTP`): exact CPTP maps from
   `X × D` to `K × (S × D)` whose action on `cq σ` gives the two states inside `LeftoverHash`.
3. **Renner's weighted Frobenius bound** (`traceNorm_le_weighted_frobenius`): for any state
   `τ : MState D` and Hermitian `Δ` supported on `suppProj τ.M`,
   `‖Δ‖₁ ≤ √(tr(τ^{+/2} Δ τ^{+/2} Δ).re)` via two applications of `schattenNorm_mul_le`
   (`1 = 1/4 + 1/2 + 1/4`) and `‖τ^{1/4}‖₄ = (tr τ)^{1/4} = 1`.
4. **Non-smooth LHL** (`leftoverHash_nonsmooth`): Cauchy–Schwarz over `K × S` + `Universal₂`
   cancellation + `0 ≤ ρ'_x ≤ e^{-l} τ`.
5. **Smooth LHL** (`leftoverHash_holds`): triangle inequality + `traceNorm_map_le` +
   Fuchs–van de Graaf (`half_traceNorm_sub_le_purifiedDist`), taking `δ → 0⁺`.
-/
import ACQuantum.Assumptions
import ACQuantum.PurifiedDist
import ACQuantum.Smoothing

open HermitianMat
open scoped Matrix ComplexOrder

noncomputable section

namespace ACQuantum

section LeftoverHashProof

/-! ## 1. Diagonal blocks of bipartite Hermitian matrices -/

section DiagBlock

variable {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

/-- The `x`-th diagonal block of a Hermitian matrix on `X × D`. -/
def diagBlock (ρ : HermitianMat (X × D) ℂ) (x : X) : HermitianMat D ℂ :=
  ⟨ρ.mat.submatrix (fun d => (x, d)) (fun d => (x, d)),
    by
      ext d₁ d₂
      simp only [Matrix.submatrix_apply]
      have h := congrFun (congrFun ρ.H.eq (x, d₁)) (x, d₂)
      simpa [Matrix.conjTranspose_apply] using h⟩

omit [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] in
theorem diagBlock_mat (ρ : HermitianMat (X × D) ℂ) (x : X) (d₁ d₂ : D) :
    (diagBlock ρ x).mat d₁ d₂ = ρ.mat (x, d₁) (x, d₂) := rfl

omit [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] in
theorem diagBlock_nonneg {ρ : HermitianMat (X × D) ℂ} (hρ : 0 ≤ ρ) (x : X) :
    0 ≤ diagBlock ρ x := by
  rw [HermitianMat.zero_le_iff] at hρ ⊢
  exact hρ.submatrix (fun d : D => (x, d))

omit [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] in
theorem diagBlock_le {ρ σ : HermitianMat (X × D) ℂ} (h : ρ ≤ σ) (x : X) :
    diagBlock ρ x ≤ diagBlock σ x := by
  rw [HermitianMat.le_iff] at h ⊢
  exact h.submatrix (fun d : D => (x, d))

omit [Fintype D] in
theorem diagBlock_cq (σ : X → HermitianMat D ℂ) (x : X) :
    diagBlock (cq σ) x = σ x := by
  apply Subtype.ext
  ext d₁ d₂
  change (diagBlock (cq σ) x).mat d₁ d₂ = (σ x).mat d₁ d₂
  simp only [diagBlock_mat, cq_mat_apply, ite_true]

omit [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] in
theorem diagBlock_smul (c : ℝ) (ρ : HermitianMat (X × D) ℂ) (x : X) :
    diagBlock (c • ρ) x = c • diagBlock ρ x := by
  apply Subtype.ext
  ext d₁ d₂
  change (diagBlock (c • ρ) x).mat d₁ d₂ = (c • diagBlock ρ x).mat d₁ d₂
  simp only [diagBlock_mat, HermitianMat.mat_smul, Matrix.smul_apply]

omit [Fintype X] [Fintype D] [DecidableEq D] in
theorem diagBlock_one_kron (τ : HermitianMat D ℂ) (x : X) :
    diagBlock ((1 : HermitianMat X ℂ) ⊗ₖ τ) x = τ := by
  apply Subtype.ext
  ext d₁ d₂
  change (diagBlock ((1 : HermitianMat X ℂ) ⊗ₖ τ) x).mat d₁ d₂ = τ.mat d₁ d₂
  simp only [diagBlock_mat, HermitianMat.kronecker_mat, HermitianMat.mat_one, Matrix.kroneckerMap_apply,
    Matrix.one_apply_eq, one_mul]

omit [DecidableEq X] [DecidableEq D] in
theorem sum_trace_diagBlock (ρ : HermitianMat (X × D) ℂ) :
    ∑ x : X, (diagBlock ρ x).trace = ρ.trace := by
  simp only [HermitianMat.trace_eq_re_trace, Matrix.trace, Matrix.diag_apply, diagBlock_mat,
    Fintype.sum_prod_type, map_sum]

end DiagBlock

/-! ## 2. Hashing and uniform-key CPTP maps -/

section HashChannels

variable {X D K S : Type*} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]

/-- Kraus operator `M_{s,x}` mapping `(x, d)` to `|S|^{-1/2} (f s x, (s, d))`. -/
private def hashKraus (D : Type*) [DecidableEq D] (f : S → X → K) (s : S) (x : X) :
    Matrix (K × (S × D)) (X × D) ℂ :=
  fun ⟨k, s', d'⟩ ⟨x', d⟩ =>
    if k = f s x ∧ s' = s ∧ x' = x ∧ d' = d then
      (((Real.sqrt (Fintype.card S : ℝ))⁻¹ : ℝ) : ℂ)
    else 0

private lemma hashKraus_sum_eq_one [Nonempty S] (f : S → X → K) :
    ∑ p : S × X, (hashKraus D f p.1 p.2)ᴴ * hashKraus D f p.1 p.2 = 1 := by
  have hS_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : (((Real.sqrt (Fintype.card S : ℝ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (Fintype.card S : ℝ))⁻¹ : ℝ) : ℂ) = (((Fintype.card S : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hS_pos.le]
  ext ⟨x₁, d₁⟩ ⟨x₂, d₂⟩
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  have hterm : ∀ s : S, ∀ x : X,
      ((hashKraus D f s x)ᴴ * hashKraus D f s x) (x₁, d₁) (x₂, d₂) =
        if x = x₁ ∧ x₁ = x₂ ∧ d₁ = d₂ then (((Fintype.card S : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
    intro s x
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (f s x) (fun k _ hk => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [hashKraus, hk]) (by simp)]
    rw [Finset.sum_eq_single s (fun s' _ hs' => Finset.sum_eq_zero fun _ _ => by
      simp [hashKraus, hs']) (by simp)]
    rw [Finset.sum_eq_single d₁ (fun d' _ hd' => by
      simp [hashKraus, hd']) (by simp)]
    simp only [hashKraus, Matrix.conjTranspose_apply, true_and, and_true,
      Complex.star_def, apply_ite star, star_zero, Complex.conj_ofReal]
    by_cases hx1 : x₁ = x <;> by_cases hx2 : x₂ = x <;> by_cases hd : d₁ = d₂
    · subst hx1 hx2 hd
      simp only [and_self, ite_true]
      exact hsq
    · subst hx1 hx2; simp [hd]
    · subst hx1; simp [hx2, Ne.symm hx2]
    · subst hx1; simp [hx2, Ne.symm hx2]
    · simp [hx1, Ne.symm hx1]
    · simp [hx1, Ne.symm hx1]
    · simp [hx1, Ne.symm hx1]
    · simp [hx1, Ne.symm hx1]
  simp_rw [hterm]
  by_cases h : x₁ = x₂ ∧ d₁ = d₂
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, and_true]
    have hsum : ∑ _s : S, ∑ x : X, (if x = x₁ then (((Fintype.card S : ℝ)⁻¹ : ℝ) : ℂ) else 0) =
        ∑ _s : S, (((Fintype.card S : ℝ)⁻¹ : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun _ _ => by
        rw [Finset.sum_eq_single x₁ (fun x _ hx => by simp [hx]) (by simp)]; simp
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hS_pos.ne', Complex.ofReal_one, Matrix.one_apply_eq]
  · have hne : (x₁, d₁) ≠ (x₂, d₂) := fun heq => h (Prod.mk.inj heq)
    rw [Matrix.one_apply_ne hne]
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    have : ¬ (x₁ = x₂ ∧ d₁ = d₂) := h
    simp [this]

/-- CPTP map implementing universal₂ hashing with a fresh uniform seed `S`. -/
private def hashCPTP [Nonempty S] (f : S → X → K) : CPTPMap (X × D) (K × (S × D)) where
  toLinearMap := MatrixMap.of_kraus (fun p : S × X => hashKraus D f p.1 p.2)
    (fun p : S × X => hashKraus D f p.1 p.2)
  cp := MatrixMap.of_kraus_isCompletelyPositive _
  TP := MatrixMap.IsTracePreserving.of_kraus_isTracePreserving _ _ (hashKraus_sum_eq_one f)

private lemma hashCPTP_apply [Nonempty S] (f : S → X → K) (ρ : HermitianMat (X × D) ℂ) :
    (hashCPTP f).toHPMap ρ =
      cq fun k => cq fun s => (Fintype.card S : ℝ)⁻¹ •
        ∑ x ∈ Finset.univ.filter (fun x => f s x = k), diagBlock ρ x := by
  have hS_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : (((Real.sqrt (Fintype.card S : ℝ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (Fintype.card S : ℝ))⁻¹ : ℝ) : ℂ) = (((Fintype.card S : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hS_pos.le]
  apply HermitianMat.ext
  ext ⟨k₁, s₁, d₁⟩ ⟨k₂, s₂, d₂⟩
  change (MatrixMap.of_kraus (fun p : S × X => hashKraus D f p.1 p.2)
    (fun p : S × X => hashKraus D f p.1 p.2) ρ.mat) (k₁, s₁, d₁) (k₂, s₂, d₂) = _
  simp only [MatrixMap.of_kraus, LinearMap.coe_sum, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  have hterm : ∀ s : S, ∀ x : X,
      (hashKraus D f s x * ρ.mat * (hashKraus D f s x)ᴴ) (k₁, s₁, d₁) (k₂, s₂, d₂) =
        if k₁ = k₂ ∧ s₁ = s₂ ∧ s = s₁ ∧ f s₁ x = k₁ then
          (((Fintype.card S : ℝ)⁻¹ : ℝ) : ℂ) * ρ.mat (x, d₁) (x, d₂)
        else 0 := by
    intro s x
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x (fun x' _ hx' => Finset.sum_eq_zero fun _ _ => by
      simp [hashKraus, Matrix.conjTranspose_apply, hx']) (by simp)]
    rw [Finset.sum_eq_single d₂ (fun d' _ hd' => by
      simp [hashKraus, Matrix.conjTranspose_apply, Ne.symm hd']) (by simp)]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x (fun x' _ hx' => Finset.sum_eq_zero fun _ _ => by
      simp [hashKraus, hx']) (by simp)]
    rw [Finset.sum_eq_single d₁ (fun d' _ hd' => by
      simp [hashKraus, Ne.symm hd']) (by simp)]
    simp only [hashKraus, Matrix.conjTranspose_apply, and_true,
      Complex.star_def, apply_ite star, star_zero, Complex.conj_ofReal]
    by_cases h1 : k₁ = f s x ∧ s₁ = s <;> by_cases h2 : k₂ = f s x ∧ s₂ = s
    · rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩
      simp only [and_self, ite_true]
      rw [mul_right_comm, hsq]
    · have hfalse : ¬ (k₁ = k₂ ∧ s₁ = s₂ ∧ s = s₁ ∧ f s₁ x = k₁) := by
        rintro ⟨rfl, rfl, rfl, hk⟩; exact h2 ⟨hk.symm, rfl⟩
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hfalse),
        ite_eq_right_iff.mpr (fun hc => absurd hc h2), mul_zero]
    · have hfalse : ¬ (k₁ = k₂ ∧ s₁ = s₂ ∧ s = s₁ ∧ f s₁ x = k₁) := by
        rintro ⟨rfl, rfl, rfl, hk⟩; exact h1 ⟨hk.symm, rfl⟩
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hfalse),
        ite_eq_right_iff.mpr (fun hc => absurd hc h1), zero_mul, zero_mul]
    · have hfalse : ¬ (k₁ = k₂ ∧ s₁ = s₂ ∧ s = s₁ ∧ f s₁ x = k₁) := by
        rintro ⟨rfl, rfl, rfl, hk⟩; exact h1 ⟨hk.symm, rfl⟩
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hfalse),
        ite_eq_right_iff.mpr (fun hc => absurd hc h2), mul_zero]
  simp_rw [hterm]
  rw [cq_mat_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [ite_true, cq_mat_apply]
    by_cases hs : s₁ = s₂
    · subst hs
      simp only [ite_true, true_and]
      rw [Finset.sum_eq_single s₁ (fun s _ hne => Finset.sum_eq_zero fun _ _ => by simp [hne]) (by simp)]
      simp only [true_and, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
        Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> [rfl; simp]
    · simp only [hs, true_and, false_and, ite_false, Finset.sum_const_zero]
  · simp only [hk, false_and, ite_false, Finset.sum_const_zero]

/-- Kraus operator `N_{k,s,x}` mapping `(x, d)` to `(|K||S|)^{-1/2} (k, (s, d))`. -/
private def unifKraus (D : Type*) [DecidableEq D] (k : K) (s : S) (x : X) :
    Matrix (K × (S × D)) (X × D) ℂ :=
  fun ⟨k', s', d'⟩ ⟨x', d⟩ =>
    if k' = k ∧ s' = s ∧ x' = x ∧ d' = d then
      (((Real.sqrt ((Fintype.card K : ℝ) * Fintype.card S))⁻¹ : ℝ) : ℂ)
    else 0

private lemma unifKraus_sum_eq_one [Nonempty K] [Nonempty S] :
    ∑ p : (K × S) × X, (unifKraus D p.1.1 p.1.2 p.2)ᴴ * unifKraus D p.1.1 p.1.2 p.2 = 1 := by
  have hKS_pos : (0 : ℝ) < (Fintype.card K : ℝ) * Fintype.card S := by
    exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hsq : (((Real.sqrt ((Fintype.card K : ℝ) * Fintype.card S))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((Fintype.card K : ℝ) * Fintype.card S))⁻¹ : ℝ) : ℂ) =
      ((((Fintype.card K : ℝ) * Fintype.card S)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hKS_pos.le]
  ext ⟨x₁, d₁⟩ ⟨x₂, d₂⟩
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hterm : ∀ k : K, ∀ s : S, ∀ x : X,
      ((unifKraus D k s x)ᴴ * unifKraus D k s x) (x₁, d₁) (x₂, d₂) =
        if x = x₁ ∧ x₁ = x₂ ∧ d₁ = d₂ then
          ((((Fintype.card K : ℝ) * Fintype.card S)⁻¹ : ℝ) : ℂ)
        else 0 := by
    intro k s x
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k (fun k' _ hk' => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [unifKraus, hk']) (by simp)]
    rw [Finset.sum_eq_single s (fun s' _ hs' => Finset.sum_eq_zero fun _ _ => by
      simp [unifKraus, hs']) (by simp)]
    rw [Finset.sum_eq_single d₁ (fun d' _ hd' => by
      simp [unifKraus, hd']) (by simp)]
    simp only [unifKraus, Matrix.conjTranspose_apply, true_and, and_true,
      Complex.star_def, apply_ite star, star_zero, Complex.conj_ofReal]
    by_cases hx1 : x₁ = x <;> by_cases hx2 : x₂ = x <;> by_cases hd : d₁ = d₂
    · subst hx1 hx2 hd
      simp only [and_self, ite_true]
      exact hsq
    · subst hx1 hx2; simp [hd]
    · subst hx1; simp [hx2, Ne.symm hx2]
    · subst hx1; simp [hx2, Ne.symm hx2]
    · simp [hx1, Ne.symm hx1]
    · simp [hx1, Ne.symm hx1]
    · simp [hx1, Ne.symm hx1]
    · simp [hx1, Ne.symm hx1]
  simp_rw [hterm]
  by_cases h : x₁ = x₂ ∧ d₁ = d₂
  · rcases h with ⟨rfl, rfl⟩
    rw [Matrix.one_apply_eq]
    simp only [and_self, and_true]
    have hinner :
        (∑ x : X, if x = x₁ then ((((Fintype.card K : ℝ) * Fintype.card S)⁻¹ : ℝ) : ℂ) else 0) =
          ((((Fintype.card K : ℝ) * Fintype.card S)⁻¹ : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single x₁ (fun x _ hx => by simp [hx]) (by simp)]; simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ hKS_pos.ne', Complex.ofReal_one]
  · have hne : (x₁, d₁) ≠ (x₂, d₂) := fun heq => h (Prod.mk.inj heq)
    rw [Matrix.one_apply_ne hne]
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    simp [h]

/-- CPTP map discarding `X` and preparing an independent uniform `(K, S)` beside `D`. -/
private def unifCPTP [Nonempty K] [Nonempty S] : CPTPMap (X × D) (K × (S × D)) where
  toLinearMap := MatrixMap.of_kraus (fun p : (K × S) × X => unifKraus D p.1.1 p.1.2 p.2)
    (fun p : (K × S) × X => unifKraus D p.1.1 p.1.2 p.2)
  cp := MatrixMap.of_kraus_isCompletelyPositive _
  TP := MatrixMap.IsTracePreserving.of_kraus_isTracePreserving _ _ unifKraus_sum_eq_one

private lemma unifCPTP_apply [Nonempty K] [Nonempty S] (ρ : HermitianMat (X × D) ℂ) :
    (unifCPTP (X := X) (D := D) (K := K) (S := S)).toHPMap ρ =
      cq fun _ => cq fun _ => ((Fintype.card K : ℝ) * Fintype.card S)⁻¹ • ∑ x, diagBlock ρ x := by
  have hKS_pos : (0 : ℝ) < (Fintype.card K : ℝ) * Fintype.card S := by
    exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hsq : (((Real.sqrt ((Fintype.card K : ℝ) * Fintype.card S))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((Fintype.card K : ℝ) * Fintype.card S))⁻¹ : ℝ) : ℂ) =
      ((((Fintype.card K : ℝ) * Fintype.card S)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hKS_pos.le]
  apply HermitianMat.ext
  ext ⟨k₁, s₁, d₁⟩ ⟨k₂, s₂, d₂⟩
  change (MatrixMap.of_kraus (fun p : (K × S) × X => unifKraus D p.1.1 p.1.2 p.2)
    (fun p : (K × S) × X => unifKraus D p.1.1 p.1.2 p.2) ρ.mat) (k₁, s₁, d₁) (k₂, s₂, d₂) = _
  simp only [MatrixMap.of_kraus, LinearMap.coe_sum, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  have hterm : ∀ k : K, ∀ s : S, ∀ x : X,
      (unifKraus D k s x * ρ.mat * (unifKraus D k s x)ᴴ) (k₁, s₁, d₁) (k₂, s₂, d₂) =
        if k₁ = k₂ ∧ s₁ = s₂ ∧ k = k₁ ∧ s = s₁ then
          ((((Fintype.card K : ℝ) * Fintype.card S)⁻¹ : ℝ) : ℂ) * ρ.mat (x, d₁) (x, d₂)
        else 0 := by
    intro k s x
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x (fun x' _ hx' => Finset.sum_eq_zero fun _ _ => by
      simp [unifKraus, Matrix.conjTranspose_apply, hx']) (by simp)]
    rw [Finset.sum_eq_single d₂ (fun d' _ hd' => by
      simp [unifKraus, Matrix.conjTranspose_apply, Ne.symm hd']) (by simp)]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x (fun x' _ hx' => Finset.sum_eq_zero fun _ _ => by
      simp [unifKraus, hx']) (by simp)]
    rw [Finset.sum_eq_single d₁ (fun d' _ hd' => by
      simp [unifKraus, Ne.symm hd']) (by simp)]
    simp only [unifKraus, Matrix.conjTranspose_apply, and_true,
      Complex.star_def, apply_ite star, star_zero, Complex.conj_ofReal]
    by_cases h1 : k₁ = k ∧ s₁ = s <;> by_cases h2 : k₂ = k ∧ s₂ = s
    · rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩
      simp only [and_self, ite_true]
      rw [mul_right_comm, hsq]
    · have hfalse : ¬ (k₁ = k₂ ∧ s₁ = s₂ ∧ k = k₁ ∧ s = s₁) := by
        rintro ⟨rfl, rfl, rfl, rfl⟩; exact h2 ⟨rfl, rfl⟩
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hfalse),
        ite_eq_right_iff.mpr (fun hc => absurd hc h2), mul_zero]
    · have hfalse : ¬ (k₁ = k₂ ∧ s₁ = s₂ ∧ k = k₁ ∧ s = s₁) := by
        rintro ⟨rfl, rfl, rfl, rfl⟩; exact h1 ⟨rfl, rfl⟩
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hfalse),
        ite_eq_right_iff.mpr (fun hc => absurd hc h1), zero_mul, zero_mul]
    · have hfalse : ¬ (k₁ = k₂ ∧ s₁ = s₂ ∧ k = k₁ ∧ s = s₁) := by
        rintro ⟨rfl, rfl, rfl, rfl⟩; exact h1 ⟨rfl, rfl⟩
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hfalse),
        ite_eq_right_iff.mpr (fun hc => absurd hc h2), mul_zero]
  simp_rw [hterm]
  rw [cq_mat_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [ite_true, cq_mat_apply]
    by_cases hs : s₁ = s₂
    · subst hs
      simp only [ite_true, true_and]
      rw [Finset.sum_eq_single k₁ (fun k _ hne => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [hne]) (by simp)]
      simp only [true_and]
      rw [Finset.sum_eq_single s₁ (fun s _ hne => Finset.sum_eq_zero fun _ _ => by simp [hne]) (by simp)]
      simp only [ite_true, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
        Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, Finset.mul_sum, diagBlock_mat]
    · simp only [hs, true_and, false_and, ite_false, Finset.sum_const_zero]
  · simp only [hk, false_and, ite_false, Finset.sum_const_zero]

end HashChannels

/-! ## 3. Renner's weighted Frobenius bound & support lemmas -/

section WeightedFrobenius

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- If `0 ≤ A ≤ c • τ` (`0 ≤ c`, `0 ≤ τ`), then `A` is supported inside `suppProj τ`. -/
private lemma suppProj_sandwich_of_le {A τ : HermitianMat D ℂ} {c : ℝ}
    (hA : 0 ≤ A) (hle : A ≤ c • τ) :
    (suppProj τ).mat * A.mat * (suppProj τ).mat = A.mat := by
  set Q : Matrix D D ℂ := (1 : Matrix D D ℂ) - (suppProj τ).mat
  have hQh : Qᴴ = Q := by simp [Q, (suppProj τ).H.eq]
  have hQτ : Q * τ.mat * Qᴴ = 0 := by rw [one_sub_suppProj_mul_self, Matrix.zero_mul]
  have hQA0 : A.conj Q = 0 := by
    have h1 : 0 ≤ A.conj Q := HermitianMat.conj_nonneg Q hA
    have h2 : A.conj Q ≤ (c • τ).conj Q := by
      rw [HermitianMat.le_iff] at hle ⊢
      have hsub : ((c • τ).conj Q - A.conj Q).mat = ((c • τ - A).conj Q).mat := by
        simp only [HermitianMat.conj_apply_mat, HermitianMat.mat_sub, Matrix.mul_sub, Matrix.sub_mul]
      rw [hsub]
      exact HermitianMat.zero_le_iff.mp (HermitianMat.conj_nonneg Q (HermitianMat.zero_le_iff.mpr hle))
    have h3 : (c • τ).conj Q = 0 := by
      apply HermitianMat.ext
      rw [HermitianMat.conj_apply_mat, HermitianMat.mat_smul, Matrix.mul_smul, Matrix.smul_mul,
        hQτ, smul_zero]; rfl
    rw [h3] at h2
    exact le_antisymm h2 h1
  have hQA_sqrt : Q * A.sqrt.mat = 0 := by
    apply eq_zero_of_mul_conjTranspose_eq_zero
    rw [Matrix.conjTranspose_mul, A.sqrt.H.eq, Matrix.mul_assoc, ← Matrix.mul_assoc A.sqrt.mat,
      HermitianMat.sqrt_sq hA, ← Matrix.mul_assoc, ← HermitianMat.conj_apply_mat, hQA0]
    rfl
  have hQA : Q * A.mat = 0 := by
    rw [← HermitianMat.sqrt_sq hA, ← Matrix.mul_assoc, hQA_sqrt, Matrix.zero_mul]
  have hPA : (suppProj τ).mat * A.mat = A.mat := by
    have : (1 - (suppProj τ).mat) * A.mat = 0 := hQA
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
    exact this.symm
  have hAP : A.mat * (suppProj τ).mat = A.mat := by
    have := congrArg Matrix.conjTranspose hPA
    simpa [Matrix.conjTranspose_mul, A.H.eq, (suppProj τ).H.eq] using this
  rw [hPA, hAP]

/-- Monotonicity of `tr(C * ·).re` for PSD `C`. -/
private lemma trace_mul_re_le_of_le {C A B : HermitianMat D ℂ} (hC : 0 ≤ C) (hAB : A ≤ B) :
    (C.mat * A.mat).trace.re ≤ (C.mat * B.mat).trace.re := by
  have hnn : 0 ≤ ((B - A).conj C.sqrt.mat).trace :=
    HermitianMat.trace_nonneg (HermitianMat.conj_nonneg C.sqrt.mat (HermitianMat.zero_le_iff.mpr (HermitianMat.le_iff.mp hAB)))
  rw [HermitianMat.trace_eq_re_trace, HermitianMat.conj_apply_mat, C.sqrt.H.eq,
    Matrix.trace_mul_cycle, HermitianMat.sqrt_sq hC, HermitianMat.mat_sub, Matrix.mul_sub,
    Matrix.trace_sub] at hnn
  have : 0 ≤ (C.mat * B.mat).trace.re - (C.mat * A.mat).trace.re := by
    simpa using hnn
  linarith

/-- Schatten–Hölder sandwich bound: if `‖Q‖₄ = 1`, then `‖Q M Q‖₁ ≤ ‖M‖₂`. -/
private lemma traceNorm_sandwich_le_schattenTwo (Q M : Matrix D D ℂ) (hQ : schattenNorm Q 4 = 1) :
    (Q * (M * Q)).traceNorm ≤ schattenNorm M 2 := by
  rw [← schattenNorm_one_eq_traceNorm]
  have h1 := schattenNorm_mul_le Q (M * Q)
    (r := 1) (p := 4) (q := 4 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := schattenNorm_mul_le M Q
    (r := 4 / 3) (p := 2) (q := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hQ, one_mul] at h1
  rw [hQ, mul_one] at h2
  exact le_trans h1 h2

/-- **Renner's weighted Frobenius bound**: for any normalized state `τ : MState D` and any Hermitian
`Δ` supported on `suppProj τ.M`, `‖Δ‖₁ ≤ √(tr(pinvSqrt τ.M * Δ * pinvSqrt τ.M * Δ).re)`. -/
private lemma traceNorm_le_weighted_frobenius (τ : MState D) (Δ : HermitianMat D ℂ)
    (hsupp : (suppProj τ.M).mat * Δ.mat * (suppProj τ.M).mat = Δ.mat) :
    Δ.mat.traceNorm ≤ √(((pinvSqrt τ.M).mat * Δ.mat * (pinvSqrt τ.M).mat * Δ.mat).trace.re) := by
  set τQ : HermitianMat D ℂ := τ.M.cfc fun x => x ^ (1 / 4 : ℝ)
  set τP : HermitianMat D ℂ := τ.M.cfc fun x => if x = 0 then 0 else (x ^ (1 / 4 : ℝ))⁻¹
  have hτQ_nn : 0 ≤ τQ :=
    HermitianMat.cfc_nonneg_of_nonneg τ.nonneg fun x hx => Real.rpow_nonneg hx _
  have hQP : τQ.mat * τP.mat = (suppProj τ.M).mat := by
    dsimp only [τQ, τP]
    rw [suppProj, ← HermitianMat.mat_cfc_mul_apply]
    congr 1
    refine HermitianMat.cfc_congr_of_nonneg τ.nonneg fun x hx => ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      simp [hx0, mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos _).ne']
  have hPQ : τP.mat * τQ.mat = (suppProj τ.M).mat := by
    dsimp only [τQ, τP]
    rw [suppProj, ← HermitianMat.mat_cfc_mul_apply]
    congr 1
    refine HermitianMat.cfc_congr_of_nonneg τ.nonneg fun x hx => ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      simp [hx0, inv_mul_cancel₀ (Real.rpow_pos_of_pos hpos _).ne']
  have hPP : τP.mat * τP.mat = (pinvSqrt τ.M).mat := by
    dsimp only [τP]
    rw [pinvSqrt, ← HermitianMat.mat_cfc_mul_apply]
    congr 1
    refine HermitianMat.cfc_congr_of_nonneg τ.nonneg fun x hx => ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      simp only [hx0, ite_false]
      rw [← mul_inv, ← Real.rpow_add hpos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
        Real.sqrt_eq_rpow]
  have hτQ_norm4 : schattenNorm τQ.mat 4 = 1 := by
    rw [schattenNorm_hermitian_pow hτQ_nn (by norm_num : (0 : ℝ) < 4)]
    have hpow4 : τQ ^ (4 : ℝ) = τ.M := by
      dsimp only [τQ]
      rw [HermitianMat.rpow_eq_cfc, ← HermitianMat.cfc_comp]
      conv_rhs => rw [← HermitianMat.cfc_id τ.M]
      refine HermitianMat.cfc_congr_of_nonneg τ.nonneg fun x hx => ?_
      simp only [Function.comp_apply, id_eq]
      rw [← Real.rpow_mul hx, show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one]
    rw [hpow4, τ.tr, Real.one_rpow]
  have hfactor : Δ.mat = τQ.mat * ((τP.mat * Δ.mat * τP.mat) * τQ.mat) := by
    calc Δ.mat = (suppProj τ.M).mat * Δ.mat * (suppProj τ.M).mat := hsupp.symm
      _ = (τQ.mat * τP.mat) * Δ.mat * (τP.mat * τQ.mat) := by rw [hQP, hPQ]
      _ = τQ.mat * ((τP.mat * Δ.mat * τP.mat) * τQ.mat) := by simp only [Matrix.mul_assoc]
  have hS1 : Δ.mat.traceNorm ≤ schattenNorm (τP.mat * Δ.mat * τP.mat) 2 := by
    conv_lhs => rw [hfactor]
    exact traceNorm_sandwich_le_schattenTwo τQ.mat (τP.mat * Δ.mat * τP.mat) hτQ_norm4
  have htr_eq : ((τP.mat * Δ.mat * τP.mat)ᴴ * (τP.mat * Δ.mat * τP.mat)).trace =
      ((pinvSqrt τ.M).mat * Δ.mat * (pinvSqrt τ.M).mat * Δ.mat).trace := by
    have hH : (τP.mat * Δ.mat * τP.mat)ᴴ = τP.mat * Δ.mat * τP.mat := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, τP.H.eq, Δ.H.eq, Matrix.mul_assoc]
    rw [hH]
    calc (τP.mat * Δ.mat * τP.mat * (τP.mat * Δ.mat * τP.mat)).trace
        = (τP.mat * (Δ.mat * (τP.mat * τP.mat) * Δ.mat * τP.mat)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((Δ.mat * (τP.mat * τP.mat) * Δ.mat * τP.mat) * τP.mat).trace := Matrix.trace_mul_comm _ _
      _ = (Δ.mat * (pinvSqrt τ.M).mat * Δ.mat * (pinvSqrt τ.M).mat).trace := by
          simp only [Matrix.mul_assoc, hPP]
      _ = ((pinvSqrt τ.M).mat * (Δ.mat * (pinvSqrt τ.M).mat * Δ.mat)).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((pinvSqrt τ.M).mat * Δ.mat * (pinvSqrt τ.M).mat * Δ.mat).trace := by
          simp only [Matrix.mul_assoc]
  rw [schattenNorm_two_eq_sqrt_trace, htr_eq] at hS1
  exact hS1

end WeightedFrobenius

/-! ## 4. Non-smooth Leftover Hash Lemma -/

section NonSmoothLHL

variable {X D K S : Type*} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]

private lemma weighted_ip_sum_left {D ι : Type*} [Fintype D]
    (T : Matrix D D ℂ) (u : Finset ι) (M : ι → HermitianMat D ℂ) (N : HermitianMat D ℂ) :
    (T * (∑ i ∈ u, M i).mat * T * N.mat).trace.re =
      ∑ i ∈ u, (T * (M i).mat * T * N.mat).trace.re := by
  simp only [HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum,
    Complex.re_sum]

private lemma weighted_ip_sum_right {D ι : Type*} [Fintype D]
    (T : Matrix D D ℂ) (u : Finset ι) (M : HermitianMat D ℂ) (N : ι → HermitianMat D ℂ) :
    (T * M.mat * T * (∑ i ∈ u, N i).mat).trace.re =
      ∑ i ∈ u, (T * M.mat * T * (N i).mat).trace.re := by
  simp only [HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

/-- **Non-smooth Leftover Hash Lemma**: for any sub-normalized `ρ'` on `X × D`, any `universal₂`
family `f`, and any `τ : MState D` with `ρ' ≤ e^{-l} (1_X ⊗ τ)`,
`(1/2) ‖hashCPTP f ρ' - unifCPTP ρ'‖₁ ≤ (1/2) √(|K| · e^{-l})`. -/
private lemma leftoverHash_nonsmooth [Nonempty K] [Nonempty S]
    (ρ' : HermitianMat (X × D) ℂ) (f : S → X → K) (l : ℝ) (τ : MState D)
    (hsub : SubNormalized ρ') (hf : Universal₂ f)
    (hle : ρ' ≤ Real.exp (-l) • ((1 : HermitianMat X ℂ) ⊗ₖ τ.M)) :
    (1 / 2 : ℝ) * ((hashCPTP f).toHPMap ρ' - unifCPTP.toHPMap ρ').mat.traceNorm ≤
      (1 / 2 : ℝ) * √(Fintype.card K * Real.exp (-l)) := by
  have hS_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hK_pos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  set b : X → HermitianMat D ℂ := fun x => diagBlock ρ' x
  have hb_nn : ∀ x, 0 ≤ b x := fun x => diagBlock_nonneg hsub.1 x
  have hb_le : ∀ x, b x ≤ Real.exp (-l) • τ.M := fun x => by
    have := diagBlock_le hle x
    rwa [diagBlock_smul, diagBlock_one_kron] at this
  have hb_supp : ∀ x, (suppProj τ.M).mat * (b x).mat * (suppProj τ.M).mat = (b x).mat := fun x =>
    suppProj_sandwich_of_le (hb_nn x) (hb_le x)
  set Δ : K → S → HermitianMat D ℂ := fun k s =>
    (∑ x ∈ Finset.univ.filter (fun x => f s x = k), b x) -
      (Fintype.card K : ℝ)⁻¹ • ∑ x : X, b x
  have hΔ_supp : ∀ k s, (suppProj τ.M).mat * (Δ k s).mat * (suppProj τ.M).mat = (Δ k s).mat := by
    intro k s
    dsimp only [Δ]
    simp only [HermitianMat.mat_sub, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
      Matrix.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun x _ => hb_supp x
    · congr 1
      exact Finset.sum_congr rfl fun x _ => hb_supp x
  -- Block-diagonal trace norm bound: `‖hash - unif‖₁ ≤ |S|⁻¹ ∑_{k,s} ‖Δ k s‖₁`.
  have hdiff_eq :
      (hashCPTP f).toHPMap ρ' - unifCPTP.toHPMap ρ' =
        cq fun k => cq fun s => (Fintype.card S : ℝ)⁻¹ • Δ k s := by
    rw [hashCPTP_apply, unifCPTP_apply]
    apply HermitianMat.ext
    ext ⟨k₁, s₁, d₁⟩ ⟨k₂, s₂, d₂⟩
    simp only [HermitianMat.mat_sub, Matrix.sub_apply, cq_mat_apply]
    by_cases hk : k₁ = k₂
    · subst hk; simp only [ite_true]
      by_cases hs : s₁ = s₂
      · subst hs
        simp only [ite_true, Δ, HermitianMat.mat_smul, HermitianMat.mat_sub, Matrix.smul_apply,
          Matrix.sub_apply, Complex.real_smul, mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
        ring
      · simp [hs]
    · simp [hk]
  have htn_sum : ((hashCPTP f).toHPMap ρ' - unifCPTP.toHPMap ρ').mat.traceNorm ≤
      (Fintype.card S : ℝ)⁻¹ * ∑ k : K, ∑ s : S, (Δ k s).mat.traceNorm := by
    rw [hdiff_eq]
    have h1 : ∀ k : K, (cq fun s : S => (Fintype.card S : ℝ)⁻¹ • Δ k s).mat.traceNorm ≤
        ∑ s : S, (Fintype.card S : ℝ)⁻¹ * (Δ k s).mat.traceNorm := fun k => by
      -- Prove block-diagonal trace norm bound via pos/neg parts.
      have hsplit : (cq fun s : S => (Fintype.card S : ℝ)⁻¹ • Δ k s) =
          (cq fun s : S => ((Fintype.card S : ℝ)⁻¹ • Δ k s)⁺) -
          (cq fun s : S => ((Fintype.card S : ℝ)⁻¹ • Δ k s)⁻) := by
        apply HermitianMat.ext; ext ⟨s₁, d₁⟩ ⟨s₂, d₂⟩
        simp only [HermitianMat.mat_sub, Matrix.sub_apply, cq_mat_apply]
        split_ifs
        · exact congrFun (congrFun (congrArg HermitianMat.mat (HermitianMat.posPart_add_negPart _).symm) d₁) d₂
        · simp
      rw [hsplit, HermitianMat.mat_sub, sub_eq_add_neg]
      refine (Matrix.traceNorm_add_le _ _).trans ?_
      rw [Matrix.traceNorm_neg,
        traceNorm_of_nonneg (cq_nonneg fun s => HermitianMat.posPart_nonneg _),
        traceNorm_of_nonneg (cq_nonneg fun s => HermitianMat.negPart_nonneg _),
        trace_cq, trace_cq, ← Finset.sum_add_distrib]
      refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
      rw [← traceNorm_eq_posPart_add_negPart, HermitianMat.mat_smul,
        show ((Fintype.card S : ℝ)⁻¹ • (Δ k s).mat) = (((Fintype.card S : ℝ)⁻¹ : ℝ) : ℂ) • (Δ k s).mat from by
          ext i j; simp [Complex.real_smul],
        Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)]
    have h0 : (cq fun k : K => cq fun s : S => (Fintype.card S : ℝ)⁻¹ • Δ k s).mat.traceNorm ≤
        ∑ k : K, (cq fun s : S => (Fintype.card S : ℝ)⁻¹ • Δ k s).mat.traceNorm := by
      have hsplit : (cq fun k : K => cq fun s : S => (Fintype.card S : ℝ)⁻¹ • Δ k s) =
          (cq fun k : K => (cq fun s : S => (Fintype.card S : ℝ)⁻¹ • Δ k s)⁺) -
          (cq fun k : K => (cq fun s : S => (Fintype.card S : ℝ)⁻¹ • Δ k s)⁻) := by
        apply HermitianMat.ext; ext ⟨k₁, sd₁⟩ ⟨k₂, sd₂⟩
        simp only [HermitianMat.mat_sub, Matrix.sub_apply, cq_mat_apply]
        split_ifs
        · exact congrFun (congrFun (congrArg HermitianMat.mat (HermitianMat.posPart_add_negPart _).symm) sd₁) sd₂
        · simp
      rw [hsplit, HermitianMat.mat_sub, sub_eq_add_neg]
      refine (Matrix.traceNorm_add_le _ _).trans ?_
      rw [Matrix.traceNorm_neg,
        traceNorm_of_nonneg (cq_nonneg fun k => HermitianMat.posPart_nonneg _),
        traceNorm_of_nonneg (cq_nonneg fun k => HermitianMat.negPart_nonneg _),
        trace_cq, trace_cq, ← Finset.sum_add_distrib]
      exact le_of_eq (Finset.sum_congr rfl fun k _ => (traceNorm_eq_posPart_add_negPart _).symm)
    calc _ ≤ ∑ k : K, (cq fun s : S => (Fintype.card S : ℝ)⁻¹ • Δ k s).mat.traceNorm := h0
      _ ≤ ∑ k : K, ∑ s : S, (Fintype.card S : ℝ)⁻¹ * (Δ k s).mat.traceNorm :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = (Fintype.card S : ℝ)⁻¹ * ∑ k : K, ∑ s : S, (Δ k s).mat.traceNorm := by
          simp_rw [← Finset.mul_sum]
  -- Define weighted inner product `ip M N := tr(pinvSqrt τ.M * M * pinvSqrt τ.M * N).re`.
  let T : Matrix D D ℂ := (pinvSqrt τ.M).mat
  let ip : HermitianMat D ℂ → HermitianMat D ℂ → ℝ := fun M N => (T * M.mat * T * N.mat).trace.re
  have hip_add_left : ∀ M₁ M₂ N, ip (M₁ + M₂) N = ip M₁ N + ip M₂ N := fun M₁ M₂ N => by
    simp only [ip, HermitianMat.mat_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add,
      Complex.add_re]
  have hip_add_right : ∀ M N₁ N₂, ip M (N₁ + N₂) = ip M N₁ + ip M N₂ := fun M N₁ N₂ => by
    simp only [ip, HermitianMat.mat_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have hip_sub_left : ∀ M₁ M₂ N, ip (M₁ - M₂) N = ip M₁ N - ip M₂ N := fun M₁ M₂ N => by
    simp only [ip, HermitianMat.mat_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub,
      Complex.sub_re]
  have hip_sub_right : ∀ M N₁ N₂, ip M (N₁ - N₂) = ip M N₁ - ip M N₂ := fun M N₁ N₂ => by
    simp only [ip, HermitianMat.mat_sub, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have hip_smul_left : ∀ (c : ℝ) M N, ip (c • M) N = c * ip M N := fun c M N => by
    simp only [ip, HermitianMat.mat_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      Complex.smul_re, smul_eq_mul]
  have hip_smul_right : ∀ (c : ℝ) M N, ip M (c • N) = c * ip M N := fun c M N => by
    simp only [ip, HermitianMat.mat_smul, Matrix.mul_smul, Matrix.trace_smul,
      Complex.smul_re, smul_eq_mul]
  have hip_symm : ∀ M N, ip M N = ip N M := fun M N => by
    dsimp only [ip]
    congr 1
    calc (T * M.mat * T * N.mat).trace
        = ((T * M.mat) * (T * N.mat)).trace := by simp only [Matrix.mul_assoc]
      _ = ((T * N.mat) * (T * M.mat)).trace := Matrix.trace_mul_comm _ _
      _ = (T * N.mat * T * M.mat).trace := by simp only [Matrix.mul_assoc]
  have hip_nonneg : ∀ M, 0 ≤ ip M M := fun M => by
    dsimp only [ip]
    have hnn : 0 ≤ ((M.conj (τ.M.cfc fun x => if x = 0 then 0 else (x ^ (1 / 4 : ℝ))⁻¹).mat).matᴴ *
        (M.conj (τ.M.cfc fun x => if x = 0 then 0 else (x ^ (1 / 4 : ℝ))⁻¹).mat).mat).trace.re :=
      trace_conjTranspose_mul_self_re_nonneg _
    let τP : HermitianMat D ℂ := τ.M.cfc fun x => if x = 0 then 0 else (x ^ (1 / 4 : ℝ))⁻¹
    have hPP : τP.mat * τP.mat = T := by
      dsimp only [T, τP, pinvSqrt]
      rw [← HermitianMat.mat_cfc_mul_apply]
      congr 1
      refine HermitianMat.cfc_congr_of_nonneg τ.nonneg fun x hx => ?_
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        simp only [hx0, ite_false]
        rw [← mul_inv, ← Real.rpow_add hpos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
          Real.sqrt_eq_rpow]
    have heq : ((M.conj τP.mat).matᴴ * (M.conj τP.mat).mat).trace = (T * M.mat * T * M.mat).trace := by
      rw [(M.conj τP.mat).H.eq, HermitianMat.conj_apply_mat, τP.H.eq]
      calc (τP.mat * M.mat * τP.mat * (τP.mat * M.mat * τP.mat)).trace
          = (τP.mat * (M.mat * (τP.mat * τP.mat) * M.mat * τP.mat)).trace := by simp only [Matrix.mul_assoc]
        _ = ((M.mat * (τP.mat * τP.mat) * M.mat * τP.mat) * τP.mat).trace := Matrix.trace_mul_comm _ _
        _ = (M.mat * T * M.mat * T).trace := by simp only [Matrix.mul_assoc, hPP]
        _ = (T * (M.mat * T * M.mat)).trace := Matrix.trace_mul_comm _ _
        _ = (T * M.mat * T * M.mat).trace := by simp only [Matrix.mul_assoc]
    rwa [heq] at hnn
  -- Expand `∑_{k, s} ip (Δ k s) (Δ k s)` using `Universal₂ f`.
  set B : HermitianMat D ℂ := ∑ x : X, b x
  have hsum_k : ∀ s : S,
      (∑ k : K, ip (Δ k s) (Δ k s)) =
        (∑ x : X, ∑ x' : X, if f s x = f s x' then ip (b x) (b x') else 0) -
        (Fintype.card K : ℝ)⁻¹ * ip B B := fun s => by
    have hA_sum : (∑ k : K, ∑ x ∈ Finset.univ.filter (fun x => f s x = k), b x) = B := by
      dsimp only [B]
      rw [← Finset.sum_fiberwise_of_maps_to (g := f s) (fun _ _ => Finset.mem_univ _)]
    have hexp : ∀ k : K, ip (Δ k s) (Δ k s) =
        ip (∑ x ∈ Finset.univ.filter (fun x => f s x = k), b x)
           (∑ x ∈ Finset.univ.filter (fun x => f s x = k), b x) -
        2 * (Fintype.card K : ℝ)⁻¹ *
          ip (∑ x ∈ Finset.univ.filter (fun x => f s x = k), b x) B +
        ((Fintype.card K : ℝ)⁻¹) ^ 2 * ip B B := fun k => by
      dsimp only [Δ]
      rw [hip_sub_left, hip_sub_right, hip_sub_right, hip_smul_left, hip_smul_right,
        hip_smul_right, hip_smul_left, hip_symm B]
      ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsumK : ∑ k : K, ip (∑ x ∈ Finset.univ.filter (fun x => f s x = k), b x) B = ip B B :=
      calc ∑ k : K, ip (∑ x ∈ Finset.univ.filter (fun x => f s x = k), b x) B
          = ip (∑ k : K, ∑ x ∈ Finset.univ.filter (fun x => f s x = k), b x) B :=
            (weighted_ip_sum_left T Finset.univ _ B).symm
        _ = ip B B := by rw [hA_sum]
    rw [hsumK, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hdiag : (∑ k : K, ip (∑ x ∈ Finset.univ.filter (fun x => f s x = k), b x)
          (∑ x ∈ Finset.univ.filter (fun x => f s x = k), b x)) =
        ∑ x : X, ∑ x' : X, if f s x = f s x' then ip (b x) (b x') else 0 := by
      simp_rw [show ∀ k : K, ip (∑ x ∈ Finset.univ.filter (fun x => f s x = k), b x)
          (∑ x ∈ Finset.univ.filter (fun x => f s x = k), b x) =
          ∑ x ∈ Finset.univ.filter (fun x => f s x = k),
            ∑ x' ∈ Finset.univ.filter (fun x' => f s x' = k), ip (b x) (b x') from fun k => by
        dsimp only [ip]
        rw [weighted_ip_sum_left]
        exact Finset.sum_congr rfl fun x _ => weighted_ip_sum_right T _ _ _]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (f s x) (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
      simp only [ite_true]
      refine Finset.sum_congr rfl fun x' _ => ?_
      by_cases hfx : f s x = f s x' <;> simp [hfx, eq_comm]
    rw [hdiag]
    have hcancel : ((Fintype.card K : ℝ)⁻¹ ^ 2) * ((Fintype.card K : ℝ) * ip B B) =
        (Fintype.card K : ℝ)⁻¹ * ip B B := by
      field_simp [hK_pos.ne']
    rw [hcancel]; ring
  have havg_ip : (Fintype.card S : ℝ)⁻¹ * (∑ k : K, ∑ s : S, ip (Δ k s) (Δ k s)) ≤
      ∑ x : X, ip (b x) (b x) := by
    rw [Finset.sum_comm]
    simp_rw [hsum_k, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hBB : ip B B = ∑ x : X, ∑ x' : X, ip (b x) (b x') := by
      dsimp only [B, ip]
      rw [weighted_ip_sum_left]
      exact Finset.sum_congr rfl fun x _ => weighted_ip_sum_right T _ _ _
    have hcol : (∑ s : S, ∑ x : X, ∑ x' : X, if f s x = f s x' then ip (b x) (b x') else 0) =
        ∑ x : X, ∑ x' : X,
          ((Finset.univ.filter fun s : S => f s x = f s x').card : ℝ) * ip (b x) (b x') := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hcol, hBB, mul_sub]
    have hS_cancel : (Fintype.card S : ℝ)⁻¹ * ((Fintype.card S : ℝ) * ((Fintype.card K : ℝ)⁻¹ *
        ∑ x : X, ∑ x' : X, ip (b x) (b x'))) =
        ∑ x : X, ∑ x' : X, (Fintype.card K : ℝ)⁻¹ * ip (b x) (b x') := by
      rw [← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
    rw [hS_cancel, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ x : X, (∑ x' : X,
        ((Fintype.card S : ℝ)⁻¹ * (((Finset.univ.filter fun s : S => f s x = f s x').card : ℝ) *
          ip (b x) (b x')) - (Fintype.card K : ℝ)⁻¹ * ip (b x) (b x'))) =
        (1 - (Fintype.card K : ℝ)⁻¹) * ip (b x) (b x) := fun x => by
      rw [Finset.sum_eq_single x]
      · simp only [Finset.filter_true_of_mem, Finset.mem_univ, Finset.card_univ, implies_true]
        rw [← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]; ring
      · intro x' _ hne
        have hu := hf x x' (Ne.symm hne)
        have hfrac : (Fintype.card S : ℝ)⁻¹ * ((Finset.univ.filter fun s : S => f s x = f s x').card : ℝ) =
            (Fintype.card K : ℝ)⁻¹ := by
          field_simp [hS_pos.ne', hK_pos.ne']
          linarith
        rw [← mul_assoc, hfrac, sub_self]
      · simp
    simp_rw [hterm]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : 1 - (Fintype.card K : ℝ)⁻¹ ≤ 1 := by linarith [inv_pos.mpr hK_pos]
    nlinarith [hip_nonneg (b x)]
  -- Bound `∑ x, ip (b x) (b x) ≤ exp (-l)`.
  have hsum_ip_le : ∑ x : X, ip (b x) (b x) ≤ Real.exp (-l) := by
    have hterm : ∀ x : X, ip (b x) (b x) ≤ Real.exp (-l) * (b x).trace := fun x => by
      have hconj_le : (b x).conj T ≤ Real.exp (-l) • (1 : HermitianMat D ℂ) := by
        have h1 : (b x).conj T ≤ (Real.exp (-l) • τ.M).conj T := by
          rw [HermitianMat.le_iff]
          have hsub' : ((Real.exp (-l) • τ.M).conj T - (b x).conj T).mat =
              ((Real.exp (-l) • τ.M - b x).conj T).mat := by
            simp only [HermitianMat.conj_apply_mat, HermitianMat.mat_sub, Matrix.mul_sub, Matrix.sub_mul]
          rw [hsub']
          exact HermitianMat.zero_le_iff.mp (HermitianMat.conj_nonneg T
            (HermitianMat.zero_le_iff.mpr (HermitianMat.le_iff.mp (hb_le x))))
        have h2 : (Real.exp (-l) • τ.M).conj T = Real.exp (-l) • suppProj τ.M := by
          apply HermitianMat.ext
          rw [HermitianMat.conj_apply_mat, HermitianMat.mat_smul, HermitianMat.mat_smul,
            Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          dsimp only [T]
          rw [(pinvSqrt τ.M).H.eq]
          exact pinvSqrt_mul_self_mul τ.nonneg
        have h3 : Real.exp (-l) • suppProj τ.M ≤ Real.exp (-l) • (1 : HermitianMat D ℂ) :=
          smul_le_smul_of_nonneg_left (suppProj_le_one τ.M) (Real.exp_pos _).le
        exact h1.trans (h2 ▸ h3)
      have htr := trace_mul_re_le_of_le (hb_nn x) hconj_le
      have hL : ((b x).mat * ((b x).conj T).mat).trace.re = ip (b x) (b x) := by
        dsimp only [ip]
        congr 1
        rw [HermitianMat.conj_apply_mat, (pinvSqrt τ.M).H.eq, Matrix.trace_mul_comm]
      have hR : ((b x).mat * (Real.exp (-l) • (1 : HermitianMat D ℂ)).mat).trace.re =
          Real.exp (-l) * (b x).trace := by
        rw [HermitianMat.mat_smul, Matrix.mul_smul, HermitianMat.mat_one, Matrix.mul_one,
          Matrix.trace_smul, Complex.smul_re, smul_eq_mul, HermitianMat.trace_eq_re_trace]
        rfl
      rwa [hL, hR] at htr
    calc ∑ x : X, ip (b x) (b x)
        ≤ ∑ x : X, Real.exp (-l) * (b x).trace := Finset.sum_le_sum fun x _ => hterm x
      _ = Real.exp (-l) * ∑ x : X, (b x).trace := (Finset.mul_sum _ _ _).symm
      _ = Real.exp (-l) * ρ'.trace := by rw [sum_trace_diagBlock]
      _ ≤ Real.exp (-l) * 1 := mul_le_mul_of_nonneg_left hsub.2 (Real.exp_pos _).le
      _ = Real.exp (-l) := mul_one _
  -- Combine via Cauchy–Schwarz on `K × S` + `traceNorm_le_weighted_frobenius`.
  have hcs : ((Fintype.card S : ℝ)⁻¹ * ∑ k : K, ∑ s : S, (Δ k s).mat.traceNorm) ^ 2 ≤
      Fintype.card K * Real.exp (-l) := by
    have hstep1 : ∑ k : K, ∑ s : S, (Δ k s).mat.traceNorm ≤
        ∑ p : K × S, √(ip (Δ p.1 p.2) (Δ p.1 p.2)) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun s _ =>
        traceNorm_le_weighted_frobenius τ (Δ k s) (hΔ_supp k s)
    have hcs_sum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (K × S))
      (fun _ => (1 : ℝ)) (fun p => √(ip (Δ p.1 p.2) (Δ p.1 p.2)))
    have hsum_nn : 0 ≤ ∑ k : K, ∑ s : S, (Δ k s).mat.traceNorm :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Matrix.traceNorm_nonneg _
    have hsq_le : (∑ k : K, ∑ s : S, (Δ k s).mat.traceNorm) ^ 2 ≤
        ((Fintype.card K : ℝ) * Fintype.card S) * ∑ k : K, ∑ s : S, ip (Δ k s) (Δ k s) := by
      calc (∑ k : K, ∑ s : S, (Δ k s).mat.traceNorm) ^ 2
          ≤ (∑ p : K × S, (1 : ℝ) * √(ip (Δ p.1 p.2) (Δ p.1 p.2))) ^ 2 := by
            simp only [one_mul]; exact pow_le_pow_left₀ hsum_nn hstep1 2
        _ ≤ (∑ _p : K × S, (1 : ℝ) ^ 2) *
              (∑ p : K × S, (√(ip (Δ p.1 p.2) (Δ p.1 p.2))) ^ 2) := hcs_sum
        _ = ((Fintype.card K : ℝ) * Fintype.card S) * ∑ k : K, ∑ s : S, ip (Δ k s) (Δ k s) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, _root_.one_pow, mul_one,
              Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
            congr 1
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ =>
              Real.sq_sqrt (hip_nonneg (Δ k s))
    calc ((Fintype.card S : ℝ)⁻¹ * ∑ k : K, ∑ s : S, (Δ k s).mat.traceNorm) ^ 2
        = ((Fintype.card S : ℝ)⁻¹) ^ 2 * (∑ k : K, ∑ s : S, (Δ k s).mat.traceNorm) ^ 2 := by ring
      _ ≤ ((Fintype.card S : ℝ)⁻¹) ^ 2 *
            (((Fintype.card K : ℝ) * Fintype.card S) * ∑ k : K, ∑ s : S, ip (Δ k s) (Δ k s)) :=
          mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
      _ = (Fintype.card K : ℝ) *
            ((Fintype.card S : ℝ)⁻¹ * ∑ k : K, ∑ s : S, ip (Δ k s) (Δ k s)) := by
          field_simp [hS_pos.ne']
      _ ≤ (Fintype.card K : ℝ) * Real.exp (-l) :=
          mul_le_mul_of_nonneg_left (havg_ip.trans hsum_ip_le) hK_pos.le
  have hmain : ((hashCPTP f).toHPMap ρ' - unifCPTP.toHPMap ρ').mat.traceNorm ≤
      √(Fintype.card K * Real.exp (-l)) := by
    refine htn_sum.trans ?_
    exact Real.le_sqrt_of_sq_le hcs
  linarith

end NonSmoothLHL

end LeftoverHashProof

/-! ## 5. Main theorem: `ACQuantum.LeftoverHash` -/

/-- **Quantum Leftover Hash Lemma** (TL17 Prop. 9): proves `ACQuantum.LeftoverHash`
unconditionally from Lean's standard axioms. -/
theorem leftoverHash_holds : LeftoverHash := by
  intro X D K S _ _ _ _ _ _ _ _ _ σ f ε h hsub hε0 _ hf hh
  -- Handle empty `K` (trace norm is 0).
  rcases isEmpty_or_nonempty K with hKempty | hKnonempty
  · have h0 : ((cq fun k : K => cq fun s : S => (Fintype.card S : ℝ)⁻¹ •
        ∑ x ∈ Finset.univ.filter (fun x => f s x = k), σ x) -
      cq fun _ : K => cq fun _ : S => ((Fintype.card K : ℝ) * Fintype.card S)⁻¹ • ∑ x, σ x).mat = 0 := by
      ext ⟨k, _⟩; exact hKempty.elim k
    rw [h0, Matrix.traceNorm_zero, mul_zero]
    positivity
  -- Show LHS ≤ (1/2) * √(|K| * exp (-(h - δ))) + 2 * ε for every `δ > 0`, then let `δ → 0⁺`.
  have hfor_delta : ∀ δ : ℝ, 0 < δ →
      (1 / 2 : ℝ) * ((cq fun k => cq fun s => (Fintype.card S : ℝ)⁻¹ •
            ∑ x ∈ Finset.univ.filter (fun x => f s x = k), σ x) -
          cq fun _ => cq fun _ => ((Fintype.card K : ℝ) * Fintype.card S)⁻¹ • ∑ x, σ x).mat.traceNorm ≤
        (1 / 2 : ℝ) * √(Fintype.card K * Real.exp (-(h - δ))) + 2 * ε := by
    intro δ hδ
    have hlt : ((h - δ : ℝ) : EReal) < HminSmooth ε (cq σ) :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hh
    unfold HminSmooth at hlt
    rw [lt_iSup_iff] at hlt
    obtain ⟨ρ', hlt⟩ := hlt
    rw [lt_iSup_iff] at hlt
    obtain ⟨hρ'_ball, hlt⟩ := hlt
    unfold Hmin at hlt
    rw [lt_iSup_iff] at hlt
    obtain ⟨l, hlt⟩ := hlt
    rw [lt_iSup_iff] at hlt
    obtain ⟨⟨τ, hρ'_le⟩, hl_gt⟩ := hlt
    have hl : h - δ < l := EReal.coe_lt_coe_iff.mp hl_gt
    -- Rewrite the target states as `hashCPTP f (cq σ)` and `unifCPTP (cq σ)`.
    let U : CPTPMap (X × D) (K × (S × D)) := unifCPTP
    have hHσ : (hashCPTP f).toHPMap (cq σ) =
        cq fun k => cq fun s => (Fintype.card S : ℝ)⁻¹ •
          ∑ x ∈ Finset.univ.filter (fun x => f s x = k), σ x := by
      rw [hashCPTP_apply]
      congr 1; funext k; congr 1; funext s; congr 1
      exact Finset.sum_congr rfl fun x _ => diagBlock_cq σ x
    have hUσ : U.toHPMap (cq σ) =
        cq fun _ => cq fun _ => ((Fintype.card K : ℝ) * Fintype.card S)⁻¹ • ∑ x, σ x := by
      dsimp only [U]
      rw [unifCPTP_apply]
      congr 1; funext _; congr 1; funext _; congr 1
      exact Finset.sum_congr rfl fun x _ => diagBlock_cq σ x
    rw [← hHσ, ← hUσ]
    -- Triangle inequality through `ρ'`.
    have htri :
        ((hashCPTP f).toHPMap (cq σ) - U.toHPMap (cq σ)).mat.traceNorm ≤
          ((hashCPTP f).toHPMap (cq σ - ρ')).mat.traceNorm +
          ((hashCPTP f).toHPMap ρ' - U.toHPMap ρ').mat.traceNorm +
          (U.toHPMap (ρ' - cq σ)).mat.traceNorm := by
      have hid : ((hashCPTP f).toHPMap (cq σ) - U.toHPMap (cq σ)).mat =
          ((hashCPTP f).toHPMap (cq σ - ρ')).mat +
          (((hashCPTP f).toHPMap ρ' - U.toHPMap ρ').mat +
            (U.toHPMap (ρ' - cq σ)).mat) := by
        simp only [map_sub, HermitianMat.mat_sub]; abel
      rw [hid]
      have htri1 := Matrix.traceNorm_add_le
        ((hashCPTP f).toHPMap (cq σ - ρ')).mat
        (((hashCPTP f).toHPMap ρ' - U.toHPMap ρ').mat + (U.toHPMap (ρ' - cq σ)).mat)
      have htri2 := Matrix.traceNorm_add_le
        ((hashCPTP f).toHPMap ρ' - U.toHPMap ρ').mat
        (U.toHPMap (ρ' - cq σ)).mat
      linarith
    have h1 : (1 / 2 : ℝ) * ((hashCPTP f).toHPMap (cq σ - ρ')).mat.traceNorm ≤ ε := by
      have hmap := traceNorm_map_le (hashCPTP f) (cq σ - ρ')
      have hfvg := half_traceNorm_sub_le_purifiedDist hsub hρ'_ball.1
      rw [purifiedDist_comm hsub.1 hρ'_ball.1.1] at hfvg
      linarith [hρ'_ball.2]
    have h3 : (1 / 2 : ℝ) * (U.toHPMap (ρ' - cq σ)).mat.traceNorm ≤ ε := by
      have hmap := traceNorm_map_le U (ρ' - cq σ)
      have hfvg := half_traceNorm_sub_le_purifiedDist hρ'_ball.1 hsub
      linarith [hρ'_ball.2]
    have h2 : (1 / 2 : ℝ) * ((hashCPTP f).toHPMap ρ' - U.toHPMap ρ').mat.traceNorm ≤
        (1 / 2 : ℝ) * √(Fintype.card K * Real.exp (-(h - δ))) := by
      refine (leftoverHash_nonsmooth ρ' f l τ hρ'_ball.1 hf hρ'_le).trans ?_
      gcongr
    linarith
  -- Pass to the limit `δ → 0⁺` by continuity.
  set L : ℝ := (1 / 2 : ℝ) * ((cq fun k => cq fun s => (Fintype.card S : ℝ)⁻¹ •
        ∑ x ∈ Finset.univ.filter (fun x => f s x = k), σ x) -
      cq fun _ => cq fun _ => ((Fintype.card K : ℝ) * Fintype.card S)⁻¹ • ∑ x, σ x).mat.traceNorm
  have hcont : Continuous (fun δ : ℝ => (1 / 2 : ℝ) * √(Fintype.card K * Real.exp (-(h - δ))) + 2 * ε) := by
    fun_prop
  have htend : Filter.Tendsto
      (fun δ : ℝ => (1 / 2 : ℝ) * √(Fintype.card K * Real.exp (-(h - δ))) + 2 * ε)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℝ) * √(Fintype.card K * Real.exp (-h)) + 2 * ε)) := by
    have h0 := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [sub_zero] using h0
  exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ => hfor_delta δ hδ)

/-- info: 'ACQuantum.leftoverHash_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leftoverHash_holds

end ACQuantum

end
