/-
# Tomamichel–Leverrier single-shot secrecy for BB84 (`tl17_single_shot`)

Assembles the single-shot quantum key distribution secrecy bound (TL17, arXiv:1506.08458, Thm. 3 / §7
with error detection `δ = 0, r = 0`) from the explicit hypotheses `QIFacts` and `SamplingBound`
(`ACQuantum.Assumptions`), with zero custom axioms:

1. **Reindex invariance (G1)**: `SubNormalized`, `rootFidelity`, `genFidelity`, `purifiedDist`,
   `ball`, `Hmin`, `Hmax`, `HminSmooth`, `HmaxSmooth`, `traceNorm` are invariant under equivalences.
2. **Post-measurement & `cq` utilities (G2, G4)**: Kraus post-measurement maps, `behind_cq`,
   block-diagonal trace norms.
3. **Hamming-ball volume (G5)**: `sum_choose_le_exp_binEntropy` and `card_hamming_le_exp_binEntropy`.
4. **`tl17_single_shot`**: for ANY sub-normalized tripartite state `τ₀` on `Bits (m + k) × (Bits (m + k) × E)`,
   universal₂ `f : S_pa → Bits m → K`, and tag function `g : Bits m → T_tag`, bounds the trace distance
   between the real hashed key and a uniform ideal key (beside the public transcript and Eve's memory `E`,
   on the passing event) by `ε_pa + 2 * √(tr τ₀) * ε_pe`.
-/
import ACQuantum.Qubits
import ACQuantum.Assumptions
import ACQuantum.Fidelity
import ACQuantum.Distance
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open HermitianMat ACQuantum.BB84
open scoped Matrix Kronecker ComplexOrder

noncomputable section

namespace ACQuantum

/-! ## G1: Reindex invariance of entropies and distances -/

section Reindex

variable {d₁ d₂ A₁ A₂ B₁ B₂ : Type*}
  [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
  [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
  [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]

omit [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] in
theorem reindex_nonneg_iff {ρ : HermitianMat d₁ ℂ} (e : d₁ ≃ d₂) :
    0 ≤ ρ.reindex e ↔ 0 ≤ ρ := by
  simp only [HermitianMat.zero_le_iff, HermitianMat.mat_reindex]
  constructor
  · intro h
    have h' := h.submatrix e
    simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix] using h'
  · intro h
    simpa [Matrix.reindex_apply] using h.submatrix e.symm

omit [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] in
theorem reindex_le_iff {ρ σ : HermitianMat d₁ ℂ} (e : d₁ ≃ d₂) :
    ρ.reindex e ≤ σ.reindex e ↔ ρ ≤ σ := by
  rw [HermitianMat.le_iff, HermitianMat.le_iff, ← HermitianMat.zero_le_iff,
    ← HermitianMat.zero_le_iff, HermitianMat.reindex_sub, reindex_nonneg_iff]

omit [DecidableEq d₁] [DecidableEq d₂] in
theorem SubNormalized.reindex {ρ : HermitianMat d₁ ℂ} (h : SubNormalized ρ) (e : d₁ ≃ d₂) :
    SubNormalized (ρ.reindex e) :=
  ⟨(reindex_nonneg_iff e).mpr h.1, by rw [HermitianMat.trace_reindex]; exact h.2⟩

theorem sqrt_reindex (ρ : HermitianMat d₁ ℂ) (e : d₁ ≃ d₂) :
    (ρ.reindex e).sqrt = ρ.sqrt.reindex e := by
  simp only [HermitianMat.sqrt, HermitianMat.cfc_reindex]

omit [DecidableEq d₁] [DecidableEq d₂] in
theorem conj_reindex_apply (σ : HermitianMat d₁ ℂ) (M : Matrix d₁ d₁ ℂ) (e : d₁ ≃ d₂) :
    (σ.reindex e).conj (M.reindex e e) = (σ.conj M).reindex e := by
  rw [HermitianMat.ext_iff]; ext i j
  simp only [HermitianMat.conj_apply_mat, HermitianMat.mat_reindex, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [← e.symm.sum_comp]

theorem rootFidelity_reindex (ρ σ : HermitianMat d₁ ℂ) (e : d₁ ≃ d₂) :
    rootFidelity (ρ.reindex e) (σ.reindex e) = rootFidelity ρ σ := by
  unfold rootFidelity
  rw [sqrt_reindex, HermitianMat.mat_reindex, conj_reindex_apply, sqrt_reindex,
    HermitianMat.trace_reindex]

theorem genFidelity_reindex (ρ σ : HermitianMat d₁ ℂ) (e : d₁ ≃ d₂) :
    genFidelity (ρ.reindex e) (σ.reindex e) = genFidelity ρ σ := by
  unfold genFidelity
  rw [rootFidelity_reindex, HermitianMat.trace_reindex, HermitianMat.trace_reindex]

theorem purifiedDist_reindex (ρ σ : HermitianMat d₁ ℂ) (e : d₁ ≃ d₂) :
    purifiedDist (ρ.reindex e) (σ.reindex e) = purifiedDist ρ σ := by
  unfold purifiedDist
  rw [genFidelity_reindex]

theorem mem_ball_reindex {ρ ρ' : HermitianMat d₁ ℂ} {ε : ℝ} (e : d₁ ≃ d₂) :
    ρ'.reindex e ∈ ball (ρ.reindex e) ε ↔ ρ' ∈ ball ρ ε := by
  simp only [ball, Set.mem_ofPred_eq, purifiedDist_reindex]
  exact and_congr
    ⟨fun h => by simpa [HermitianMat.reindex_reindex, HermitianMat.reindex_refl] using h.reindex e.symm,
     fun h => h.reindex e⟩ Iff.rfl

/-- Reindex a mixed state `MState B₁` along `e : B₁ ≃ B₂`. -/
def MState.reindex' (σ : MState B₁) (e : B₁ ≃ B₂) : MState B₂ where
  M := σ.M.reindex e
  nonneg := (reindex_nonneg_iff e).mpr σ.nonneg
  tr := by rw [HermitianMat.trace_reindex]; exact σ.tr

omit [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
  [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂] in
theorem kronecker_reindex_prod (A : HermitianMat A₁ ℂ) (B : HermitianMat B₁ ℂ)
    (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂) :
    (A ⊗ₖ B).reindex (Equiv.prodCongr eA eB) = A.reindex eA ⊗ₖ B.reindex eB := by
  apply HermitianMat.ext
  rw [HermitianMat.mat_reindex, HermitianMat.kronecker_mat, HermitianMat.kronecker_mat,
    HermitianMat.mat_reindex, HermitianMat.mat_reindex]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

omit [Fintype A₁] [Fintype A₂] in
theorem Hmin_reindex_prod (ρ : HermitianMat (A₁ × B₁) ℂ) (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂) :
    Hmin (ρ.reindex (Equiv.prodCongr eA eB)) = Hmin ρ := by
  unfold Hmin
  refine iSup_congr fun l => ?_
  have hiff : (∃ σ : MState B₂, ρ.reindex (Equiv.prodCongr eA eB) ≤ Real.exp (-l) • ((1 : HermitianMat A₂ ℂ) ⊗ₖ σ.M)) ↔
      (∃ σ : MState B₁, ρ ≤ Real.exp (-l) • ((1 : HermitianMat A₁ ℂ) ⊗ₖ σ.M)) := by
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨MState.reindex' σ eB.symm, ?_⟩
      rw [← reindex_le_iff (Equiv.prodCongr eA eB)]
      simpa [HermitianMat.reindex_smul, kronecker_reindex_prod, HermitianMat.reindex_one,
        MState.reindex', HermitianMat.reindex_reindex, HermitianMat.reindex_refl] using hσ
    · rintro ⟨σ, hσ⟩
      refine ⟨MState.reindex' σ eB, ?_⟩
      have h' := (reindex_le_iff (Equiv.prodCongr eA eB)).mpr hσ
      simpa [HermitianMat.reindex_smul, kronecker_reindex_prod, HermitianMat.reindex_one,
        MState.reindex'] using h'
  simp [hiff]

theorem Hmax_reindex_prod (ρ : HermitianMat (A₁ × B₁) ℂ) (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂) :
    Hmax (ρ.reindex (Equiv.prodCongr eA eB)) = Hmax ρ := by
  unfold Hmax
  congr 1
  apply le_antisymm
  · refine iSup_le fun σ => ?_
    refine le_iSup_of_le (MState.reindex' σ eB.symm) ?_
    have h1 : (1 : HermitianMat A₂ ℂ) ⊗ₖ σ.M =
        ((1 : HermitianMat A₁ ℂ) ⊗ₖ (MState.reindex' σ eB.symm).M).reindex (Equiv.prodCongr eA eB) := by
      simp [kronecker_reindex_prod, HermitianMat.reindex_one, MState.reindex',
        HermitianMat.reindex_reindex, HermitianMat.reindex_refl]
    rw [h1, rootFidelity_reindex]
  · refine iSup_le fun σ => ?_
    refine le_iSup_of_le (MState.reindex' σ eB) ?_
    have h1 : (1 : HermitianMat A₂ ℂ) ⊗ₖ (MState.reindex' σ eB).M =
        ((1 : HermitianMat A₁ ℂ) ⊗ₖ σ.M).reindex (Equiv.prodCongr eA eB) := by
      simp [kronecker_reindex_prod, HermitianMat.reindex_one, MState.reindex']
    rw [h1, rootFidelity_reindex]

theorem HminSmooth_reindex_prod (ε : ℝ) (ρ : HermitianMat (A₁ × B₁) ℂ) (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂) :
    HminSmooth ε (ρ.reindex (Equiv.prodCongr eA eB)) = HminSmooth ε ρ := by
  unfold HminSmooth
  apply le_antisymm
  · refine iSup₂_le fun ρ' hρ' => ?_
    have hmem : ρ'.reindex (Equiv.prodCongr eA eB).symm ∈ ball ρ ε := by
      rw [← mem_ball_reindex (Equiv.prodCongr eA eB), HermitianMat.reindex_reindex,
        Equiv.symm_trans_self, HermitianMat.reindex_refl]
      exact hρ'
    refine le_iSup₂_of_le _ hmem ?_
    rw [← Hmin_reindex_prod _ eA eB, HermitianMat.reindex_reindex]
    have h1 : (Equiv.prodCongr eA eB).symm.trans (Equiv.prodCongr eA eB) = Equiv.refl _ :=
      Equiv.symm_trans_self _
    rw [h1, HermitianMat.reindex_refl]
  · refine iSup₂_le fun ρ' hρ' => ?_
    refine le_iSup₂_of_le (ρ'.reindex (Equiv.prodCongr eA eB)) ((mem_ball_reindex _).mpr hρ') ?_
    rw [Hmin_reindex_prod]

theorem HmaxSmooth_reindex_prod (ε : ℝ) (ρ : HermitianMat (A₁ × B₁) ℂ) (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂) :
    HmaxSmooth ε (ρ.reindex (Equiv.prodCongr eA eB)) = HmaxSmooth ε ρ := by
  unfold HmaxSmooth
  apply le_antisymm
  · refine le_iInf₂ fun ρ' hρ' => ?_
    refine iInf₂_le_of_le (ρ'.reindex (Equiv.prodCongr eA eB)) ((mem_ball_reindex _).mpr hρ') ?_
    rw [Hmax_reindex_prod]
  · refine le_iInf₂ fun ρ' hρ' => ?_
    have hmem : ρ'.reindex (Equiv.prodCongr eA eB).symm ∈ ball ρ ε := by
      rw [← mem_ball_reindex (Equiv.prodCongr eA eB), HermitianMat.reindex_reindex,
        Equiv.symm_trans_self, HermitianMat.reindex_refl]
      exact hρ'
    refine iInf₂_le_of_le _ hmem ?_
    rw [← Hmax_reindex_prod _ eA eB, HermitianMat.reindex_reindex]
    have h1 : (Equiv.prodCongr eA eB).symm.trans (Equiv.prodCongr eA eB) = Equiv.refl _ :=
      Equiv.symm_trans_self _
    rw [h1, HermitianMat.reindex_refl]

/-- Unitary permutation CPTP map implementing `reindex e`. -/
def reindexCPTP (e : d₁ ≃ d₂) : CPTPMap d₁ d₂ where
  toLinearMap := MatrixMap.submatrix ℂ e.symm
  cp := MatrixMap.IsCompletelyPositive.submatrix e.symm
  TP M := by
    simp only [MatrixMap.submatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag,
      Matrix.submatrix_apply]
    exact e.symm.sum_comp fun i => M i i

theorem traceNorm_reindex_herm (A : HermitianMat d₁ ℂ) (e : d₁ ≃ d₂) :
    (A.reindex e).mat.traceNorm = A.mat.traceNorm := by
  have h1 : (reindexCPTP e).toHPMap A = A.reindex e := by
    apply HermitianMat.ext; ext i j; rfl
  have h2 : (reindexCPTP e.symm).toHPMap (A.reindex e) = A := by
    apply HermitianMat.ext; ext i j
    change (A.reindex e).mat (e i) (e j) = A.mat i j
    rw [HermitianMat.mat_reindex]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  apply le_antisymm
  · rw [← h1]; exact traceNorm_map_le (reindexCPTP e) A
  · conv_lhs => rw [← h2]
    exact traceNorm_map_le (reindexCPTP e.symm) (A.reindex e)

end Reindex

/-! ## G2 & G4: Post-measurement states and `cq` algebra -/

section CQ

variable {X Y A B C D : Type*}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

omit [DecidableEq B] in
theorem traceLeft_nonneg {ρ : HermitianMat (A × B) ℂ} (hρ : 0 ≤ ρ) : 0 ≤ ρ.traceLeft := by
  rw [HermitianMat.zero_le_iff, HermitianMat.traceLeft_mat]
  exact (HermitianMat.zero_le_iff.mp hρ).traceLeft

omit [DecidableEq A] in
theorem traceRight_nonneg {ρ : HermitianMat (A × B) ℂ} (hρ : 0 ≤ ρ) : 0 ≤ ρ.traceRight := by
  rw [HermitianMat.zero_le_iff, HermitianMat.traceRight_mat]
  exact (HermitianMat.zero_le_iff.mp hρ).traceRight

omit [DecidableEq A] in
theorem conj_smul (c : ℝ) (ρ : HermitianMat A ℂ) (K : Matrix A A ℂ) :
    (c • ρ).conj K = c • ρ.conj K := by
  apply HermitianMat.ext
  rw [HermitianMat.conj_apply_mat, HermitianMat.mat_smul, HermitianMat.mat_smul,
    HermitianMat.conj_apply_mat, Matrix.mul_smul, Matrix.smul_mul]

/-- Post-measurement unnormalized state on `B` after applying Kraus operator `K` on `A` and tracing out `A`. -/
def postMeas (ρ : HermitianMat (A × B) ℂ) (K : Matrix A A ℂ) : HermitianMat B ℂ :=
  (ρ.conj (K ⊗ₖ (1 : Matrix B B ℂ))).traceLeft

theorem postMeas_nonneg {ρ : HermitianMat (A × B) ℂ} (hρ : 0 ≤ ρ) (K : Matrix A A ℂ) :
    0 ≤ postMeas ρ K :=
  traceLeft_nonneg (HermitianMat.conj_nonneg _ hρ)

omit [DecidableEq B] in
/-- Conjugating on the right tensor factor commutes with `traceLeft`. -/
theorem traceLeft_conj_one_kron (ρ : HermitianMat (A × B) ℂ) (K : Matrix B B ℂ) :
    (ρ.conj ((1 : Matrix A A ℂ) ⊗ₖ K)).traceLeft = ρ.traceLeft.conj K := by
  apply HermitianMat.ext
  rw [HermitianMat.traceLeft_mat, HermitianMat.conj_apply_mat, HermitianMat.conj_apply_mat,
    HermitianMat.traceLeft_mat]
  ext b b'
  simp only [Matrix.traceLeft, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hrow : ∀ a : A,
      ∑ a₂ : A, ∑ b₂ : B,
        (∑ a₁ : A, ∑ b₁ : B, ((if a = a₁ then (1 : ℂ) else 0) * K b b₁) * ρ.mat (a₁, b₁) (a₂, b₂)) *
          star ((if a = a₂ then (1 : ℂ) else 0) * K b' b₂) =
      ∑ b₂ : B, (∑ b₁ : B, K b b₁ * ρ.mat (a, b₁) (a, b₂)) * star (K b' b₂) := by
    intro a
    rw [Finset.sum_eq_single a (fun a₂ _ ha₂ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha₂]) (by simp)]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    simp only [ite_true, one_mul]
    congr 1
    rw [Finset.sum_eq_single a (fun a₁ _ ha₁ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha₁]) (by simp)]
    simp only [ite_true, one_mul]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => (Finset.mul_sum _ _ _).symm

/-- Conjugating the surviving system commutes with `postMeas`. -/
theorem postMeas_conj_right (ρ : HermitianMat (A × B) ℂ) (K₁ : Matrix A A ℂ) (K₂ : Matrix B B ℂ) :
    (postMeas ρ K₁).conj K₂ = postMeas (ρ.conj ((1 : Matrix A A ℂ) ⊗ₖ K₂)) K₁ := by
  rw [postMeas, postMeas, ← traceLeft_conj_one_kron, HermitianMat.conj_conj, HermitianMat.conj_conj]
  congr 2
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]

/-- Trace of two nested `postMeas` equals trace of the joint Kronecker conjugation. -/
theorem trace_postMeas_postMeas (ρ : HermitianMat (A × (B × C)) ℂ)
    (K₁ : Matrix A A ℂ) (K₂ : Matrix B B ℂ) :
    (postMeas (postMeas ρ K₁) K₂).trace =
      (ρ.conj (K₁ ⊗ₖ (K₂ ⊗ₖ (1 : Matrix C C ℂ)))).trace := by
  rw [postMeas, HermitianMat.traceLeft_trace, postMeas_conj_right, postMeas,
    HermitianMat.traceLeft_trace, HermitianMat.conj_conj, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- Trace of `postMeas` followed by `traceLeft` and conjugation on the remaining system. -/
theorem trace_conj_traceLeft_postMeas (ρ : HermitianMat (A × (B × C)) ℂ)
    (K₁ : Matrix A A ℂ) (K₂ : Matrix C C ℂ) :
    ((postMeas ρ K₁).traceLeft.conj K₂).trace =
      (ρ.conj (K₁ ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ K₂))).trace := by
  rw [← traceLeft_conj_one_kron, HermitianMat.traceLeft_trace, postMeas_conj_right, postMeas,
    HermitianMat.traceLeft_trace, HermitianMat.conj_conj, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]

private lemma traceLeft_apply {A B : Type*} [Fintype A] (M : Matrix (A × B) (A × B) ℂ) (b b' : B) :
    M.traceLeft b b' = ∑ a : A, M (a, b) (a, b') := rfl

/-- Two nested `postMeas` collapse to a single `postMeas` with the Kronecker product of Kraus operators. -/
theorem postMeas_postMeas (M : HermitianMat ((A × B) × C) ℂ) (Ka : Matrix A A ℂ) (Kb : Matrix B B ℂ) :
    postMeas (postMeas (M.reindex (Equiv.prodAssoc A B C)) Ka) Kb = postMeas M (Ka ⊗ₖ Kb) := by
  rw [postMeas, postMeas_conj_right, postMeas, HermitianMat.conj_conj, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  have hK : (Ka ⊗ₖ (Kb ⊗ₖ (1 : Matrix C C ℂ))) =
      ((Ka ⊗ₖ Kb) ⊗ₖ (1 : Matrix C C ℂ)).reindex (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    ring
  rw [hK, conj_reindex_apply]
  set N : HermitianMat ((A × B) × C) ℂ := M.conj ((Ka ⊗ₖ Kb) ⊗ₖ (1 : Matrix C C ℂ))
  apply HermitianMat.ext
  rw [postMeas, HermitianMat.traceLeft_mat, HermitianMat.traceLeft_mat, HermitianMat.traceLeft_mat,
    HermitianMat.mat_reindex]
  ext c c'
  rw [traceLeft_apply, traceLeft_apply]
  simp_rw [traceLeft_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem postMeas_reindex_left {X₁ X₂ : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    (ρ : HermitianMat (X₁ × C) ℂ) (e : X₁ ≃ X₂) (K : Matrix X₁ X₁ ℂ) :
    postMeas (ρ.reindex (Equiv.prodCongr e (Equiv.refl C))) (K.reindex e e) = postMeas ρ K := by
  have hK : (K.reindex e e) ⊗ₖ (1 : Matrix C C ℂ) =
      (K ⊗ₖ (1 : Matrix C C ℂ)).reindex (Equiv.prodCongr e (Equiv.refl C)) (Equiv.prodCongr e (Equiv.refl C)) := by
    ext ⟨x, a⟩ ⟨x', a'⟩; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [postMeas, hK, conj_reindex_apply]
  rw [HermitianMat.ext_iff]; ext a a'
  simp only [postMeas, HermitianMat.traceLeft_mat, Matrix.traceLeft, HermitianMat.mat_reindex,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.refl_symm]
  exact e.symm.sum_comp fun x => (ρ.conj (K ⊗ₖ 1)).mat (x, a) (x, a')

omit [DecidableEq A] in
theorem postMeas_reindex_right {B₁ B₂ : Type*} [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    (ρ : HermitianMat (A × B₁) ℂ) (e : B₁ ≃ B₂) (K : Matrix A A ℂ) :
    postMeas (ρ.reindex (Equiv.prodCongr (Equiv.refl A) e)) K = (postMeas ρ K).reindex e := by
  have hK : (K ⊗ₖ (1 : Matrix B₂ B₂ ℂ)) =
      (K ⊗ₖ (1 : Matrix B₁ B₁ ℂ)).reindex (Equiv.prodCongr (Equiv.refl A) e) (Equiv.prodCongr (Equiv.refl A) e) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      e.symm.injective.eq_iff]
  rw [postMeas, hK, conj_reindex_apply]
  apply HermitianMat.ext
  simp only [postMeas, HermitianMat.traceLeft_mat, HermitianMat.mat_reindex,
    HermitianMat.conj_apply_mat]
  ext b b'
  simp [Matrix.traceLeft, Matrix.reindex_apply, Matrix.submatrix_apply]

theorem sum_postMeas_eq_traceLeft {ι : Type*} [Fintype ι]
    (ρ : HermitianMat (A × B) ℂ) (K : ι → Matrix A A ℂ)
    (hK : ∑ x, (K x)ᴴ * K x = 1) :
    ∑ x, postMeas ρ (K x) = ρ.traceLeft := by
  apply HermitianMat.ext
  simp only [postMeas, HermitianMat.mat_finset_sum, HermitianMat.traceLeft_mat,
    HermitianMat.conj_apply_mat]
  ext b b'
  simp only [Matrix.sum_apply, Matrix.traceLeft, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hrow : ∀ (x : ι) (a : A),
      ∑ a₂ : A, ∑ b₂ : B,
        (∑ a₁ : A, ∑ b₁ : B, (K x a a₁ * if b = b₁ then 1 else 0) * ρ.mat (a₁, b₁) (a₂, b₂)) *
          star (K x a a₂ * if b' = b₂ then 1 else 0) =
      ∑ a₁ : A, ∑ a₂ : A, (star (K x a a₂) * K x a a₁) * ρ.mat (a₁, b) (a₂, b') := by
    intro x a
    have hinner : ∀ a₂ b₂,
        (∑ a₁ : A, ∑ b₁ : B, (K x a a₁ * if b = b₁ then 1 else 0) * ρ.mat (a₁, b₁) (a₂, b₂)) =
        ∑ a₁ : A, K x a a₁ * ρ.mat (a₁, b) (a₂, b₂) := by
      intro a₂ b₂
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_eq_single b (fun b₁ _ hb₁ => by simp [Ne.symm hb₁]) (by simp)]
      simp only [ite_true, mul_one]
    simp_rw [hinner]
    have houter : ∀ a₂,
        ∑ b₂ : B, (∑ a₁ : A, K x a a₁ * ρ.mat (a₁, b) (a₂, b₂)) *
          star (K x a a₂ * if b' = b₂ then 1 else 0) =
        ∑ a₁ : A, (star (K x a a₂) * K x a a₁) * ρ.mat (a₁, b) (a₂, b') := by
      intro a₂
      rw [Finset.sum_eq_single b' (fun b₂ _ hb₂ => by simp [Ne.symm hb₂]) (by simp)]
      simp only [ite_true, mul_one, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => by ring
    simp_rw [houter]
    exact Finset.sum_comm
  simp_rw [hrow]
  calc ∑ x : ι, ∑ a : A, ∑ a₁ : A, ∑ a₂ : A, (star (K x a a₂) * K x a a₁) * ρ.mat (a₁, b) (a₂, b')
      = ∑ a₁ : A, ∑ a₂ : A, (∑ x : ι, ∑ a : A, star (K x a a₂) * K x a a₁) * ρ.mat (a₁, b) (a₂, b') := by
        rw [Finset.sum_comm]
        trans (∑ a : A, ∑ a₁ : A, ∑ a₂ : A, ∑ x : ι, (star (K x a a₂) * K x a a₁) * ρ.mat (a₁, b) (a₂, b'))
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ a₁ : A, ∑ a₂ : A, ((∑ x : ι, (K x)ᴴ * K x) a₂ a₁) * ρ.mat (a₁, b) (a₂, b') := by
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
        congr 1
        simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = ∑ a₁ : A, ρ.mat (a₁, b) (a₁, b') := by
        rw [hK]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_eq_single a₁ (fun a₂ _ ha₂ => by simp [ha₂]) (by simp)]
        simp

theorem sum_trace_postMeas {ι : Type*} [Fintype ι]
    (ρ : HermitianMat (A × B) ℂ) (K : ι → Matrix A A ℂ)
    (hK : ∑ x, (K x)ᴴ * K x = 1) :
    ∑ x, (postMeas ρ (K x)).trace = ρ.trace := by
  rw [← trace_finset_sum, sum_postMeas_eq_traceLeft ρ K hK, HermitianMat.traceLeft_trace]

omit [Fintype B] in
/-- **G4**: moving a classical register behind another swaps the two `cq` layers. -/
theorem behind_cq (ρ : X → A → HermitianMat B ℂ) :
    (cq fun x => cq fun a => ρ x a).reindex (Equiv.behind X A B) =
      cq fun a => cq fun x => ρ x a := by
  rw [HermitianMat.ext_iff]; ext ⟨a, x, b⟩ ⟨a', x', b'⟩
  simp only [HermitianMat.mat_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.behind, Equiv.coe_fn_symm_mk, cq, HermitianMat.mat_finset_sum, Matrix.sum_apply,
    HermitianMat.kronecker_mat, HermitianMat.diagonal_mat, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, Pi.single_apply]
  by_cases ha : a = a' <;> by_cases hx : x = x'
  · subst ha hx
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp only [ite_true]
  · simp only [hx, ite_false, zero_mul, Finset.sum_const_zero, mul_zero]
  · simp only [ha, ite_false, zero_mul, Finset.sum_const_zero, mul_zero]
  · simp only [ha, hx, ite_false, zero_mul, Finset.sum_const_zero, mul_zero]

omit [Fintype D] in
theorem cq_sub (ρ σ : X → HermitianMat D ℂ) : cq ρ - cq σ = cq fun x => ρ x - σ x := by
  rw [HermitianMat.ext_iff]; ext ⟨x, d⟩ ⟨x', d'⟩
  simp only [HermitianMat.mat_sub, Matrix.sub_apply, cq, HermitianMat.mat_finset_sum,
    Matrix.sum_apply, HermitianMat.kronecker_mat, HermitianMat.diagonal_mat,
    Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Pi.single_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => by ring

omit [Fintype D] in
theorem cq_smul (c : ℝ) (ρ : X → HermitianMat D ℂ) : c • cq ρ = cq fun x => c • ρ x := by
  rw [HermitianMat.ext_iff]; ext ⟨x, d⟩ ⟨x', d'⟩
  simp only [HermitianMat.mat_smul, Matrix.smul_apply, cq, HermitianMat.mat_finset_sum,
    Matrix.sum_apply, HermitianMat.kronecker_mat, HermitianMat.diagonal_mat,
    Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Pi.single_apply, Finset.mul_sum,
    Complex.real_smul]
  refine Finset.sum_congr rfl fun y _ => by ring

omit [Fintype D] in
theorem cq_reindex_left (e : X ≃ Y) (ρ : X → HermitianMat D ℂ) :
    (cq ρ).reindex (Equiv.prodCongr e (Equiv.refl D)) = cq fun y => ρ (e.symm y) := by
  rw [HermitianMat.ext_iff]; ext ⟨y, d⟩ ⟨y', d'⟩
  simp only [HermitianMat.mat_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
    cq, HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.kronecker_mat,
    HermitianMat.diagonal_mat, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Pi.single_apply]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  simp [e.symm.injective.eq_iff]

omit [Fintype A] [Fintype B] in
theorem cq_reindex_right (e : A ≃ B) (ρ : X → HermitianMat A ℂ) :
    (cq ρ).reindex (Equiv.prodCongr (Equiv.refl X) e) = cq fun x => (ρ x).reindex e := by
  apply HermitianMat.ext
  simp only [HermitianMat.mat_reindex, cq, HermitianMat.mat_finset_sum,
    HermitianMat.kronecker_mat, HermitianMat.diagonal_mat]
  ext ⟨x, b⟩ ⟨x', b'⟩
  simp [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Pi.single_apply]

/-- The trace norm of a block-diagonal `cq` matrix is at most the sum of its blocks' trace norms. -/
theorem traceNorm_cq_le (Δ : X → HermitianMat D ℂ) :
    (cq Δ).mat.traceNorm ≤ ∑ x, (Δ x).mat.traceNorm := by
  have hsplit : cq Δ = cq (fun x => (Δ x)⁺) - cq (fun x => (Δ x)⁻) := by
    rw [cq_sub]
    congr 1; funext x
    exact (HermitianMat.posPart_add_negPart (Δ x)).symm
  rw [hsplit, HermitianMat.mat_sub, sub_eq_add_neg]
  refine (Matrix.traceNorm_add_le _ _).trans ?_
  rw [Matrix.traceNorm_neg,
    traceNorm_of_nonneg (cq_nonneg fun x => HermitianMat.posPart_nonneg (Δ x)),
    traceNorm_of_nonneg (cq_nonneg fun x => HermitianMat.negPart_nonneg (Δ x)),
    trace_cq, trace_cq, ← Finset.sum_add_distrib]
  refine le_of_eq (Finset.sum_congr rfl fun x _ => (traceNorm_eq_posPart_add_negPart (Δ x)).symm)

omit [DecidableEq D] in
/-- The trace distance of two PSD Hermitian matrices is at most the average of their traces. -/
theorem half_traceNorm_sub_le_of_nonneg {ρ σ : HermitianMat D ℂ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    (1 / 2 : ℝ) * (ρ - σ).mat.traceNorm ≤ (1 / 2 : ℝ) * (ρ.trace + σ.trace) := by
  gcongr
  rw [HermitianMat.mat_sub, sub_eq_add_neg]
  refine (Matrix.traceNorm_add_le _ _).trans ?_
  rw [Matrix.traceNorm_neg, traceNorm_of_nonneg hρ, traceNorm_of_nonneg hσ]

end CQ

/-! ## G5: Hamming-ball volume bound -/

section Hamming

/-- The number of `m`-bit strings with at most `mν` ones is at most `e^{m h(ν)}` (in nats),
for `0 < ν ≤ 1/2`. -/
theorem sum_choose_le_exp_binEntropy (m : ℕ) {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1 / 2) :
    (∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => (j : ℝ) ≤ (m : ℝ) * ν),
        (m.choose j : ℝ)) ≤ Real.exp (m * Real.binEntropy ν) := by
  have hq_pos : 0 < 1 - ν := by linarith
  have hνq : ν ≤ 1 - ν := by linarith
  have hlog : Real.log ν ≤ Real.log (1 - ν) := Real.log_le_log h0 hνq
  have hkey : ∀ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => (j : ℝ) ≤ (m : ℝ) * ν),
      (m.choose j : ℝ) * Real.exp (m * (ν * Real.log ν + (1 - ν) * Real.log (1 - ν)))
        ≤ (m.choose j : ℝ) * (ν ^ j * (1 - ν) ^ (m - j)) := by
    intro j hj
    have hjmem := Finset.mem_filter.mp hj
    have hjν := hjmem.2
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjmem.1)
    have hexp_eq : ν ^ j * (1 - ν) ^ (m - j)
        = Real.exp ((j : ℝ) * Real.log ν + ((m : ℝ) - j) * Real.log (1 - ν)) := by
      have h1' : ν ^ j = Real.exp ((j : ℝ) * Real.log ν) := by
        rw [← Real.rpow_natCast ν j, Real.rpow_def_of_pos h0]; congr 1; ring
      have h2' : (1 - ν) ^ (m - j) = Real.exp (((m : ℝ) - j) * Real.log (1 - ν)) := by
        have hcast : ((m - j : ℕ) : ℝ) = (m : ℝ) - j := Nat.cast_sub hjle
        rw [← Real.rpow_natCast (1 - ν) (m - j), hcast, Real.rpow_def_of_pos hq_pos]; congr 1; ring
      rw [h1', h2', ← Real.exp_add]
    have heq : (j : ℝ) * Real.log ν + ((m : ℝ) - j) * Real.log (1 - ν) -
        (m : ℝ) * (ν * Real.log ν + (1 - ν) * Real.log (1 - ν))
        = ((m : ℝ) * ν - j) * (Real.log (1 - ν) - Real.log ν) := by ring
    have hnonneg : 0 ≤ ((m : ℝ) * ν - j) * (Real.log (1 - ν) - Real.log ν) :=
      mul_nonneg (by linarith) (by linarith)
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _)
  have hcalc : (∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => (j : ℝ) ≤ (m : ℝ) * ν),
        (m.choose j : ℝ)) * Real.exp (m * (ν * Real.log ν + (1 - ν) * Real.log (1 - ν))) ≤ 1 := by
    calc _ = ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => (j : ℝ) ≤ (m : ℝ) * ν),
              (m.choose j : ℝ) * Real.exp (m * (ν * Real.log ν + (1 - ν) * Real.log (1 - ν))) := by
            rw [Finset.sum_mul]
      _ ≤ ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => (j : ℝ) ≤ (m : ℝ) * ν),
              (m.choose j : ℝ) * (ν ^ j * (1 - ν) ^ (m - j)) := Finset.sum_le_sum hkey
      _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (ν ^ j * (1 - ν) ^ (m - j)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
              mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg h0.le _) (pow_nonneg hq_pos.le _))
      _ = 1 := by
            have hadd := add_pow ν (1 - ν) m
            rw [add_sub_cancel, _root_.one_pow] at hadd
            calc _ = ∑ j ∈ Finset.range (m + 1), ν ^ j * (1 - ν) ^ (m - j) * (m.choose j : ℝ) :=
                  Finset.sum_congr rfl fun j _ => by ring
              _ = 1 := hadd.symm
  have hpos : 0 < Real.exp (m * (ν * Real.log ν + (1 - ν) * Real.log (1 - ν))) := Real.exp_pos _
  have hdiv : (∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => (j : ℝ) ≤ (m : ℝ) * ν),
      (m.choose j : ℝ)) ≤ (Real.exp (m * (ν * Real.log ν + (1 - ν) * Real.log (1 - ν))))⁻¹ := by
    rw [← one_div, le_div_iff₀ hpos]; exact hcalc
  rw [← Real.exp_neg] at hdiv
  have hnegS : -(m * (ν * Real.log ν + (1 - ν) * Real.log (1 - ν))) = m * Real.binEntropy ν := by
    change _ = m * (ν * Real.log ν⁻¹ + (1 - ν) * Real.log (1 - ν)⁻¹)
    rw [Real.log_inv, Real.log_inv]; ring
  rwa [hnegS] at hdiv

/-- Hamming distance between two `m`-bit strings. -/
def hamming {m : ℕ} (x y : Bits m) : ℕ :=
  (Finset.univ.filter fun i : Fin m => x i ≠ y i).card

/-- The number of `m`-bit strings within Hamming distance `mν` of `y` equals the sum of binomial coefficients. -/
theorem card_hamming_eq (m : ℕ) (y : Bits m) (ν : ℝ) :
    (Finset.univ.filter fun x : Bits m => (hamming x y : ℝ) ≤ (m : ℝ) * ν).card =
      ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => (j : ℝ) ≤ (m : ℝ) * ν), m.choose j := by
  let e : Bits m ≃ Finset (Fin m) :=
    { toFun := fun x => Finset.univ.filter fun i => x i ≠ y i
      invFun := fun s i => if i ∈ s then !(y i) else y i
      left_inv := fun x => funext fun i => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases hx : x i <;> cases hy : y i <;> simp
      right_inv := fun s => by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ s <;> simp [hi] }
  have hbij : (Finset.univ.filter fun x : Bits m => (hamming x y : ℝ) ≤ (m : ℝ) * ν).card =
      (Finset.univ.filter fun s : Finset (Fin m) => (s.card : ℝ) ≤ (m : ℝ) * ν).card := by
    refine Finset.card_bij (fun x _ => e x) (fun x hx => ?_) (fun a _ b _ h => e.injective h)
      (fun s hs => ⟨e.symm s, ?_, e.apply_symm_apply s⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      change ((e (e.symm s)).card : ℝ) ≤ _
      rw [e.apply_symm_apply]; exact hs
  rw [hbij]
  have hpart : (Finset.univ.filter fun s : Finset (Fin m) => (s.card : ℝ) ≤ (m : ℝ) * ν) =
      ((Finset.range (m + 1)).filter (fun j : ℕ => (j : ℝ) ≤ (m : ℝ) * ν)).biUnion
        (fun j => (Finset.univ : Finset (Fin m)).powersetCard j) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hs
      refine ⟨s.card, ⟨Nat.lt_succ_of_le (by simpa using s.card_le_univ), hs⟩, rfl⟩
    · rintro ⟨j, ⟨_, hj⟩, rfl⟩; exact hj
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun s hi hj =>
      hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)

/-- The number of `m`-bit strings within Hamming distance `mν` of `y` is at most `e^{m h(ν)}`. -/
theorem card_hamming_le_exp_binEntropy (m : ℕ) (y : Bits m) {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1 / 2) :
    ((Finset.univ.filter fun x : Bits m => (hamming x y : ℝ) ≤ (m : ℝ) * ν).card : ℝ) ≤
      Real.exp (m * Real.binEntropy ν) := by
  rw [card_hamming_eq, Nat.cast_sum]
  exact sum_choose_le_exp_binEntropy m h0 h1

end Hamming

/-! ## TL17 Single-Shot Secrecy Theorem -/

section SingleShot

local instance instDecidableEqBits (n : ℕ) : DecidableEq (Bits n) :=
  fun a b => Fintype.decidablePiFintype a b

/-- A choice of `k` test positions out of `m + k` sifted positions. -/
abbrev TestChoice (m k : ℕ) := {π : Finset (Fin (m + k)) // π.card = k}

local instance instDecidableEqTestChoice (m k : ℕ) : DecidableEq (TestChoice m k) :=
  Subtype.instDecidableEq

def testPos {m k : ℕ} (π : TestChoice m k) : Fin k → Fin (m + k) :=
  π.1.orderEmbOfFin π.2

def keyPos {m k : ℕ} (π : TestChoice m k) : Fin m → Fin (m + k) :=
  (π.1ᶜ).orderEmbOfFin (by rw [Finset.card_compl, π.2, Fintype.card_fin]; omega)

/-- Split an `(m + k)`-bit string into its `m` raw-key bits and `k` test bits according to `π`. -/
def splitBits {m k : ℕ} (π : TestChoice m k) : Bits (m + k) ≃ Bits m × Bits k where
  toFun z := (fun j => z (keyPos π j), fun j => z (testPos π j))
  invFun p i :=
    if h : i ∈ π.1 then
      p.2 ((π.1.orderIsoOfFin π.2).symm ⟨i, h⟩)
    else
      p.1 (((π.1ᶜ).orderIsoOfFin (by rw [Finset.card_compl, π.2, Fintype.card_fin]; omega)).symm
        ⟨i, Finset.mem_compl.mpr h⟩)
  left_inv z := funext fun i => by
    dsimp only
    by_cases h : i ∈ π.1
    · simp only [h, ↓reduceDIte]
      change z ((π.1.orderIsoOfFin π.2 ((π.1.orderIsoOfFin π.2).symm ⟨i, h⟩)).1) = z i
      rw [OrderIso.apply_symm_apply]
    · simp only [h, ↓reduceDIte]
      have hc : (π.1ᶜ).card = m := by rw [Finset.card_compl, π.2, Fintype.card_fin]; omega
      change z (((π.1ᶜ).orderIsoOfFin hc (((π.1ᶜ).orderIsoOfFin hc).symm ⟨i, Finset.mem_compl.mpr h⟩)).1) = z i
      rw [OrderIso.apply_symm_apply]
  right_inv p := by
    ext j
    · have hc : (π.1ᶜ).card = m := by rw [Finset.card_compl, π.2, Fintype.card_fin]; omega
      have hnot : keyPos π j ∉ π.1 := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem (π.1ᶜ) hc j)
      dsimp only
      simp only [hnot, ↓reduceDIte]
      change p.1 (((π.1ᶜ).orderIsoOfFin hc).symm ((π.1ᶜ).orderIsoOfFin hc j)) = p.1 j
      rw [OrderIso.symm_apply_apply]
    · have hmem : testPos π j ∈ π.1 := Finset.orderEmbOfFin_mem π.1 π.2 j
      dsimp only
      simp only [hmem, ↓reduceDIte]
      change p.2 ((π.1.orderIsoOfFin π.2).symm (π.1.orderIsoOfFin π.2 j)) = p.2 j
      rw [OrderIso.symm_apply_apply]

theorem bm_splitBits {m k : ℕ} (π : TestChoice m k) (θ x y : Bits (m + k)) :
    bm θ x y =
      bm (splitBits π θ).1 (splitBits π x).1 (splitBits π y).1 *
      bm (splitBits π θ).2 (splitBits π x).2 (splitBits π y).2 := by
  simp only [bm, splitBits, Equiv.coe_fn_mk]
  have hcompl : (∏ i : Fin (m + k), bmat (θ i) (x i) (y i)) =
      (∏ i ∈ π.1ᶜ, bmat (θ i) (x i) (y i)) * (∏ i ∈ π.1, bmat (θ i) (x i) (y i)) := by
    rw [mul_comm, Finset.prod_mul_prod_compl]
  rw [hcompl]
  congr 1
  · have hc : (π.1ᶜ).card = m := by rw [Finset.card_compl, π.2, Fintype.card_fin]; omega
    refine (Finset.prod_bij (fun j _ => keyPos π j)
      (fun j _ => Finset.orderEmbOfFin_mem (π.1ᶜ) hc j)
      (fun a _ b _ h => (π.1ᶜ.orderEmbOfFin hc).injective h)
      (fun i hi => ⟨(π.1ᶜ.orderIsoOfFin hc).symm ⟨i, hi⟩, Finset.mem_univ _, by
        change ((π.1ᶜ.orderIsoOfFin hc) ((π.1ᶜ.orderIsoOfFin hc).symm ⟨i, hi⟩)).1 = i
        rw [OrderIso.apply_symm_apply]⟩)
      (fun _ _ => rfl)).symm
  · refine (Finset.prod_bij (fun j _ => testPos π j)
      (fun j _ => Finset.orderEmbOfFin_mem π.1 π.2 j)
      (fun a _ b _ h => (π.1.orderEmbOfFin π.2).injective h)
      (fun i hi => ⟨(π.1.orderIsoOfFin π.2).symm ⟨i, hi⟩, Finset.mem_univ _, by
        change ((π.1.orderIsoOfFin π.2) ((π.1.orderIsoOfFin π.2).symm ⟨i, hi⟩)).1 = i
        rw [OrderIso.apply_symm_apply]⟩)
      (fun _ _ => rfl)).symm

theorem bb84Kraus_splitBits {m k : ℕ} (π : TestChoice m k) (θ x : Bits (m + k)) :
    (bb84Kraus θ x).reindex (splitBits π) (splitBits π) =
      bb84Kraus (splitBits π θ).1 (splitBits π x).1 ⊗ₖ bb84Kraus (splitBits π θ).2 (splitBits π x).2 := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    bb84Kraus, Matrix.diagonal_mul, Pi.single_apply]
  have hinj : (splitBits π).symm (a₁, a₂) = x ↔ a₁ = (splitBits π x).1 ∧ a₂ = (splitBits π x).2 := by
    rw [Equiv.symm_apply_eq, Prod.ext_iff]
  by_cases h1 : a₁ = (splitBits π x).1 <;> by_cases h2 : a₂ = (splitBits π x).2
  · subst h1 h2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply, ite_true, one_mul]
    have hb := bm_splitBits π θ x ((splitBits π).symm (b₁, b₂))
    simpa only [Equiv.apply_symm_apply] using hb
  · have hne : (splitBits π).symm (a₁, a₂) ≠ x := fun h => h2 (hinj.mp h).2
    simp [hne, h2]
  · have hne : (splitBits π).symm (a₁, a₂) ≠ x := fun h => h1 (hinj.mp h).1
    simp [hne, h1]
  · have hne : (splitBits π).symm (a₁, a₂) ≠ x := fun h => h1 (hinj.mp h).1
    simp [hne, h1]

/-- Post-measurement Eve state when Alice measures her `m + k` qubits in basis `θ` (outcome `x`)
and Bob measures his `m + k` qubits in basis `θ` (outcome `y`). -/
def measBlock {m k : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (τ₀ : HermitianMat (Bits (m + k) × (Bits (m + k) × E)) ℂ)
    (θ x y : Bits (m + k)) : HermitianMat E ℂ :=
  postMeas (postMeas τ₀ (bb84Kraus θ x)) (bb84Kraus θ y)

theorem measBlock_nonneg {m k : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {τ₀ : HermitianMat (Bits (m + k) × (Bits (m + k) × E)) ℂ} (hτ : 0 ≤ τ₀)
    (θ x y : Bits (m + k)) : 0 ≤ measBlock τ₀ θ x y :=
  postMeas_nonneg (postMeas_nonneg hτ _) _

/-- Equivalence moving `(A_key, A_test)` and `(B_key, B_test)` into `((A_test, B_test), (A_key, (E, B_key)))`. -/
def splitRearrange {m k : ℕ} (E : Type*) (π : TestChoice m k) :
    (Bits (m + k) × (Bits (m + k) × E)) ≃
      ((Bits k × Bits k) × (Bits m × (E × Bits m))) where
  toFun p :=
    let a := splitBits π p.1
    let b := splitBits π p.2.1
    ((a.2, b.2), (a.1, (p.2.2, b.1)))
  invFun q :=
    ((splitBits π).symm (q.2.1, q.1.1), ((splitBits π).symm (q.2.2.2, q.1.2), q.2.2.1))
  left_inv p := by simp
  right_inv q := by simp

/-- Classical-controlled BB84 measurement channel on `P × Bits m`, measuring `Bits m` in basis `basis p`. -/
def ctrlMeasBB84 {m : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (basis : P → Bits m) : CPTPMap (P × Bits m) (P × Bits m) where
  toLinearMap :=
    ∑ p : P, ∑ y : Bits m,
      MatrixMap.conj (Matrix.diagonal (Pi.single p (1 : ℂ)) ⊗ₖ bb84Kraus (basis p) y)
  cp :=
    MatrixMap.IsCompletelyPositive.finset_sum fun p =>
      MatrixMap.IsCompletelyPositive.finset_sum fun y =>
        MatrixMap.conj_isCompletelyPositive _
  TP M := by
    simp only [LinearMap.sum_apply, Matrix.trace_sum]
    have hterm : ∀ (p : P) (y : Bits m),
        (MatrixMap.conj (Matrix.diagonal (Pi.single p (1 : ℂ)) ⊗ₖ bb84Kraus (basis p) y) M).trace =
        (((Matrix.diagonal (Pi.single p (1 : ℂ)) ⊗ₖ bb84Kraus (basis p) y)ᴴ *
          (Matrix.diagonal (Pi.single p (1 : ℂ)) ⊗ₖ bb84Kraus (basis p) y)) * M).trace := by
      intro p y
      change (let L := Matrix.diagonal (Pi.single p (1 : ℂ)) ⊗ₖ bb84Kraus (basis p) y;
        (L * M * Lᴴ).trace = ((Lᴴ * L) * M).trace)
      dsimp only
      rw [Matrix.trace_mul_cycle]
    simp_rw [hterm, ← Matrix.trace_sum, ← Finset.sum_mul]
    have hsum : ∑ p : P, ∑ y : Bits m,
        (Matrix.diagonal (Pi.single p (1 : ℂ)) ⊗ₖ bb84Kraus (basis p) y)ᴴ *
          (Matrix.diagonal (Pi.single p (1 : ℂ)) ⊗ₖ bb84Kraus (basis p) y) = 1 := by
      have hmul : ∀ (p : P) (y : Bits m),
          (Matrix.diagonal (Pi.single p (1 : ℂ)) ⊗ₖ bb84Kraus (basis p) y)ᴴ *
            (Matrix.diagonal (Pi.single p (1 : ℂ)) ⊗ₖ bb84Kraus (basis p) y) =
          Matrix.diagonal (Pi.single p (1 : ℂ)) ⊗ₖ ((bb84Kraus (basis p) y)ᴴ * bb84Kraus (basis p) y) := by
        intro p y
        ext ⟨p₁, b₁⟩ ⟨p₂, b₂⟩
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          Matrix.diagonal_apply, Pi.single_apply, Fintype.sum_prod_type]
        by_cases hp1 : p₁ = p <;> by_cases hp2 : p₂ = p
        · subst hp1 hp2
          rw [Finset.sum_eq_single p₂ (fun q _ hq => Finset.sum_eq_zero fun _ _ => by simp [hq]) (by simp)]
          simp
        · have hne : p₁ ≠ p₂ := fun h => hp2 (h ▸ hp1)
          simp only [hne, ite_false, zero_mul]
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun _ _ => ?_
          by_cases hq : q = p₂
          · subst hq; simp [hp2]
          · simp [hq]
        · simp only [hp1, ite_false]
          have hr : (if p₁ = p₂ then (0 : ℂ) else 0) = 0 := by split_ifs <;> rfl
          rw [hr, zero_mul]
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun _ _ => ?_
          by_cases hq : q = p₁
          · subst hq; simp [hp1]
          · simp [hq]
        · simp only [hp1, ite_false]
          have hr : (if p₁ = p₂ then (0 : ℂ) else 0) = 0 := by split_ifs <;> rfl
          rw [hr, zero_mul]
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun _ _ => ?_
          by_cases hq : q = p₁
          · subst hq; simp [hp1]
          · simp [hq]
      simp_rw [hmul]
      ext ⟨p₁, b₁⟩ ⟨p₂, b₂⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
        Pi.single_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hp : p₁ = p₂
      · subst hp
        rw [Finset.sum_eq_single p₁ (fun q _ hq => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hq]) (by simp)]
        simp only [ite_true, one_mul, true_and]
        have h1 := congrFun (congrFun (bb84Kraus_sum_one (basis p₁)) b₁) b₂
        simpa [Matrix.sum_apply, Matrix.one_apply] using h1
      · simp only [hp, false_and, ite_false]
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun _ _ => by simp
    rw [hsum, Matrix.one_mul]

/-- Action of `ctrlMeasBB84` on a cq state: diagonal in `(p, y)` with entries `tr(K_{p,y} ρ_p K_{p,y}†)`. -/
theorem ctrlMeasBB84_cq {m : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (basis : P → Bits m) (ρ : P → HermitianMat (Bits m) ℂ) :
    (ctrlMeasBB84 basis).toHPMap (cq ρ) =
      HermitianMat.diagonal ℂ fun py : P × Bits m =>
        ((ρ py.1).conj (bb84Kraus (basis py.1) py.2)).trace := by
  rw [HermitianMat.ext_iff]; ext ⟨p₁, y₁⟩ ⟨p₂, y₂⟩
  have hmap : ((ctrlMeasBB84 basis).toHPMap (cq ρ)).mat =
      ∑ p : P, ∑ y : Bits m,
        (Matrix.diagonal (Pi.single p (1 : ℂ)) ⊗ₖ bb84Kraus (basis p) y) * (cq ρ).mat *
          (Matrix.diagonal (Pi.single p (1 : ℂ)) ⊗ₖ bb84Kraus (basis p) y)ᴴ := by
    change (ctrlMeasBB84 basis).toLinearMap (cq ρ).mat = _
    simp only [ctrlMeasBB84, LinearMap.sum_apply, MatrixMap.conj, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hmap]
  simp only [Matrix.sum_apply, HermitianMat.diagonal_mat, Matrix.diagonal_apply, Prod.mk.injEq]
  have hsingle : ∀ (p : P) (y : Bits m),
      ((Matrix.diagonal (Pi.single p (1 : ℂ)) ⊗ₖ bb84Kraus (basis p) y) * (cq ρ).mat *
        (Matrix.diagonal (Pi.single p (1 : ℂ)) ⊗ₖ bb84Kraus (basis p) y)ᴴ) (p₁, y₁) (p₂, y₂) =
      if p₁ = p ∧ p₂ = p ∧ y₁ = y ∧ y₂ = y then
        (((ρ p).conj (bb84Kraus (basis p) y)).mat y y)
      else 0 := by
    intro p y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply, Pi.single_apply, cq, HermitianMat.mat_finset_sum, Matrix.sum_apply,
      HermitianMat.kronecker_mat, HermitianMat.diagonal_mat, Fintype.sum_prod_type, bb84Kraus,
      HermitianMat.conj_apply_mat]
    by_cases h : p₁ = p ∧ p₂ = p ∧ y₁ = y ∧ y₂ = y
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      simp only [ite_true, and_self]
      rw [Finset.sum_eq_single p₂ (fun q _ hq => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hq]) (by simp)]
      simp only [ite_true, one_mul]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      congr 1
      rw [Finset.sum_eq_single p₂ (fun q _ hq => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hq]) (by simp)]
      simp only [ite_true, one_mul]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      congr 1
      rw [Finset.sum_eq_single p₂ (fun q _ hq => by simp [Ne.symm hq]) (by simp)]
      simp
    · simp only [h, ite_false]
      refine Finset.sum_eq_zero fun q₂ _ => Finset.sum_eq_zero fun b₂ _ => ?_
      by_cases hp2 : p₂ = p
      · by_cases hy2 : y₂ = y
        · have hnot : ¬ (p₁ = p ∧ y₁ = y) := fun ⟨hp1, hy1⟩ => h ⟨hp1, hp2, hy1, hy2⟩
          refine mul_eq_zero_of_left (Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun b₁ _ => ?_) _
          by_cases hp1 : p₁ = p
          · have hy1 : y₁ ≠ y := fun hy => hnot ⟨hp1, hy⟩
            simp [hy1]
          · by_cases hq1 : p₁ = q₁
            · subst hq1; simp [hp1]
            · simp [hq1]
        · simp [hy2]
      · by_cases hq2 : p₂ = q₂
        · subst hq2; simp [hp2]
        · simp [hq2]
  simp_rw [hsingle]
  by_cases hp : p₁ = p₂ <;> by_cases hy : y₁ = y₂
  · subst hp hy
    rw [Finset.sum_eq_single p₁ (fun q _ hq => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hq]) (by simp)]
    rw [Finset.sum_eq_single y₁ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true, and_self]
    have htr : (((ρ p₁).conj (bb84Kraus (basis p₁) y₁)).trace : ℂ) =
        ((ρ p₁).conj (bb84Kraus (basis p₁) y₁)).mat y₁ y₁ := by
      have hrc : (((ρ p₁).conj (bb84Kraus (basis p₁) y₁)).trace : ℂ) =
          (((ρ p₁).conj (bb84Kraus (basis p₁) y₁)).mat).trace :=
        HermitianMat.trace_eq_trace_rc (𝕜 := ℂ) ((ρ p₁).conj (bb84Kraus (basis p₁) y₁))
      rw [hrc, HermitianMat.conj_apply_mat, Matrix.trace]
      rw [Finset.sum_eq_single y₁]
      · rfl
      · intro b _ hb
        simp [Matrix.diag, bb84Kraus, Matrix.diagonal_apply, Matrix.mul_apply, Pi.single_apply, hb]
      · simp
    exact htr.symm
  all_goals
    simp only [hp, hy, and_false, false_and, ite_false]
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs with h
    · exfalso; first | exact hp (h.1.trans h.2.1.symm) | exact hy (h.2.2.1.trans h.2.2.2.symm)
    · rfl

/-- The diagonal trace entry `((ρ_p).conj (bb84Kraus θ_key y_key)).trace` equals the trace of `measBlock`. -/
theorem trace_conj_bb84Kraus_eq_measBlock {m k : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (τ₀ : HermitianMat (Bits (m + k) × (Bits (m + k) × E)) ℂ)
    (π : TestChoice m k) (θ_key : Bits m) (θ_test : Bits k) (x_key y_key : Bits m) (x_test : Bits k) :
    let θ := (splitBits π).symm (θ_key, θ_test)
    let x := (splitBits π).symm (x_key, x_test)
    let y := (splitBits π).symm (y_key, x_test)
    let τ_test : HermitianMat (Bits m × (E × Bits m)) ℂ :=
      postMeas (τ₀.reindex (splitRearrange E π))
        (bb84Kraus θ_test x_test ⊗ₖ bb84Kraus θ_test x_test)
    ((postMeas τ_test (bb84Kraus θ_key x_key)).traceLeft.conj (bb84Kraus θ_key y_key)).trace =
      (measBlock τ₀ θ x y).trace := by
  intro θ x y τ_test
  rw [trace_conj_traceLeft_postMeas, measBlock, trace_postMeas_postMeas]
  rw [postMeas_conj_right, postMeas, HermitianMat.traceLeft_trace, HermitianMat.conj_conj,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [← HermitianMat.trace_reindex _ (splitRearrange E π), ← conj_reindex_apply]
  have hM : ((bb84Kraus θ_test x_test ⊗ₖ bb84Kraus θ_test x_test) ⊗ₖ
        (bb84Kraus θ_key x_key ⊗ₖ ((1 : Matrix E E ℂ) ⊗ₖ bb84Kraus θ_key y_key))) =
      (bb84Kraus θ x ⊗ₖ (bb84Kraus θ y ⊗ₖ (1 : Matrix E E ℂ))).reindex
        (splitRearrange E π) (splitRearrange E π) := by
    ext ⟨⟨a₂, b₂⟩, ⟨a₁, e, b₁⟩⟩ ⟨⟨a₂', b₂'⟩, ⟨a₁', e', b₁'⟩⟩
    have hx1 : (splitBits π θ).1 = θ_key := by simp [θ]
    have hx2 : (splitBits π θ).2 = θ_test := by simp [θ]
    have ha1 : (splitBits π x).1 = x_key := by simp [x]
    have ha2 : (splitBits π x).2 = x_test := by simp [x]
    have hb1 : (splitBits π y).1 = y_key := by simp [y]
    have hb2 : (splitBits π y).2 = x_test := by simp [y]
    have hkx := congrFun (congrFun (bb84Kraus_splitBits π θ x) (a₁, a₂)) (a₁', a₂')
    have hky := congrFun (congrFun (bb84Kraus_splitBits π θ y) (b₁, b₂)) (b₁', b₂')
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      hx1, hx2, ha1, ha2, hb1, hb2] at hkx hky
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, splitRearrange, Equiv.coe_fn_symm_mk,
      Matrix.kroneckerMap_apply, hkx, hky]
    ring
  rw [hM]

/-- Tracing out Bob's `B_key` from `postMeas τ_test (bb84Kraus θ_key x_key)` equals summing `measBlock` over `y_key`. -/
theorem traceRight_postMeas_eq_sum_measBlock {m k : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (τ₀ : HermitianMat (Bits (m + k) × (Bits (m + k) × E)) ℂ)
    (π : TestChoice m k) (θ_key : Bits m) (θ_test : Bits k) (x_key : Bits m) (x_test : Bits k) :
    let θ := (splitBits π).symm (θ_key, θ_test)
    let x := (splitBits π).symm (x_key, x_test)
    let τ_test : HermitianMat (Bits m × (E × Bits m)) ℂ :=
      postMeas (τ₀.reindex (splitRearrange E π))
        (bb84Kraus θ_test x_test ⊗ₖ bb84Kraus θ_test x_test)
    (postMeas τ_test (bb84Kraus θ_key x_key)).traceRight =
      ∑ y_key : Bits m, measBlock τ₀ θ x ((splitBits π).symm (y_key, x_test)) := by
  intro θ x τ_test
  have hcomm_tr : ∀ σ : HermitianMat (E × Bits m) ℂ,
      σ.traceRight = (σ.reindex (Equiv.prodComm E (Bits m))).traceLeft := fun σ => by
    apply HermitianMat.ext
    rw [HermitianMat.traceRight_mat, HermitianMat.traceLeft_mat, HermitianMat.mat_reindex]
    ext e e'
    simp [Matrix.traceRight, Matrix.traceLeft, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hcomm_tr, ← sum_postMeas_eq_traceLeft _ (bb84Kraus θ_key) (bb84Kraus_sum_one θ_key)]
  refine Finset.sum_congr rfl fun y_key _ => ?_
  set y := (splitBits π).symm (y_key, x_test)
  let eAll : (Bits (m + k) × Bits (m + k)) ≃ ((Bits k × Bits k) × (Bits m × Bits m)) :=
    { toFun := fun ⟨a, b⟩ => (((splitBits π a).2, (splitBits π b).2), ((splitBits π a).1, (splitBits π b).1))
      invFun := fun ⟨⟨at', bt'⟩, ⟨ak, bk⟩⟩ => ((splitBits π).symm (ak, at'), (splitBits π).symm (bk, bt'))
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨⟨at', bt'⟩, ⟨ak, bk⟩⟩ => by simp }
  let M : HermitianMat (((Bits k × Bits k) × (Bits m × Bits m)) × E) ℂ :=
    (τ₀.reindex (Equiv.prodAssoc _ _ _).symm).reindex (Equiv.prodCongr eAll (Equiv.refl E))
  have hrhs : measBlock τ₀ θ x y =
      postMeas M ((bb84Kraus θ_test x_test ⊗ₖ bb84Kraus θ_test x_test) ⊗ₖ
        (bb84Kraus θ_key x_key ⊗ₖ bb84Kraus θ_key y_key)) := by
    have hK_eq : (bb84Kraus θ x ⊗ₖ bb84Kraus θ y).reindex eAll eAll =
        (bb84Kraus θ_test x_test ⊗ₖ bb84Kraus θ_test x_test) ⊗ₖ
          (bb84Kraus θ_key x_key ⊗ₖ bb84Kraus θ_key y_key) := by
      ext ⟨⟨a₂, b₂⟩, ⟨a₁, b₁⟩⟩ ⟨⟨a₂', b₂'⟩, ⟨a₁', b₁'⟩⟩
      have hx1 : (splitBits π θ).1 = θ_key := by simp [θ]
      have hx2 : (splitBits π θ).2 = θ_test := by simp [θ]
      have ha1 : (splitBits π x).1 = x_key := by simp [x]
      have ha2 : (splitBits π x).2 = x_test := by simp [x]
      have hb1 : (splitBits π y).1 = y_key := by simp [y]
      have hb2 : (splitBits π y).2 = x_test := by simp [y]
      have hkx := congrFun (congrFun (bb84Kraus_splitBits π θ x) (a₁, a₂)) (a₁', a₂')
      have hky := congrFun (congrFun (bb84Kraus_splitBits π θ y) (b₁, b₂)) (b₁', b₂')
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        hx1, hx2, ha1, ha2, hb1, hb2] at hkx hky
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eAll, Equiv.coe_fn_symm_mk,
        Matrix.kroneckerMap_apply, hkx, hky]
      ring
    rw [← hK_eq, postMeas_reindex_left, ← postMeas_postMeas]
    have h1 : (τ₀.reindex (Equiv.prodAssoc _ _ _).symm).reindex (Equiv.prodAssoc _ _ _) = τ₀ := by
      rw [HermitianMat.reindex_reindex, Equiv.symm_trans_self, HermitianMat.reindex_refl]
    rw [h1]; rfl
  rw [hrhs, ← postMeas_postMeas M]
  let eB : ((Bits m × Bits m) × E) ≃ (Bits m × (E × Bits m)) :=
    { toFun := fun ⟨⟨a, b⟩, e⟩ => (a, e, b)
      invFun := fun ⟨a, e, b⟩ => ((a, b), e)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : τ_test = (postMeas (M.reindex (Equiv.prodAssoc _ _ _))
      (bb84Kraus θ_test x_test ⊗ₖ bb84Kraus θ_test x_test)).reindex eB := by
    have hmatch : τ₀.reindex (splitRearrange E π) =
        (M.reindex (Equiv.prodAssoc _ _ _)).reindex
          (Equiv.prodCongr (Equiv.refl (Bits k × Bits k)) eB) := by
      rw [HermitianMat.ext_iff]; ext ⟨⟨a₂, b₂⟩, ⟨a₁, e, b₁⟩⟩ ⟨⟨a₂', b₂'⟩, ⟨a₁', e', b₁'⟩⟩
      rfl
    rw [show τ_test = postMeas (τ₀.reindex (splitRearrange E π))
        (bb84Kraus θ_test x_test ⊗ₖ bb84Kraus θ_test x_test) from rfl, hmatch, postMeas_reindex_right]
  rw [h1]
  set N := postMeas (M.reindex (Equiv.prodAssoc _ _ _))
      (bb84Kraus θ_test x_test ⊗ₖ bb84Kraus θ_test x_test)
  rw [← postMeas_postMeas N]
  congr 1
  rw [HermitianMat.ext_iff]; ext ⟨b, e⟩ ⟨b', e'⟩
  simp only [postMeas, HermitianMat.traceLeft_mat, Matrix.traceLeft, HermitianMat.conj_apply_mat,
    HermitianMat.mat_reindex, Matrix.reindex_apply, Matrix.submatrix_apply, eB,
    Equiv.prodComm_symm, Equiv.prodComm_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun e₂ _ => ?_
  congr 1
  · refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun e₁ _ => by
      by_cases h1 : e = e₁ <;> by_cases h2 : b = b₁ <;> simp [h1, h2]
  · by_cases h1 : e' = e₂ <;> by_cases h2 : b' = b₂ <;> simp [h1, h2]

/-- Public transcript type for `tl17_single_shot`. -/
abbrev TL17Pub (m k : ℕ) (T_tag E : Type) :=
  T_tag × (Bits (m + k) × (TestChoice m k × (Bits k × E)))

/-- Internal parameter type for `UncertaintyRelation`: `(θ_key, θ_test, π, x_test)`. -/
abbrev TL17Param (m k : ℕ) := Bits m × (Bits k × (TestChoice m k × Bits k))

local instance instDecidableEqTL17Param (m k : ℕ) : DecidableEq (TL17Param m k) := inferInstance

/-- Bijection between `TL17Param m k` and `Bits (m + k) × (TestChoice m k × Bits k)`. -/
def equivTL17Param (m k : ℕ) : TL17Param m k ≃ Bits (m + k) × (TestChoice m k × Bits k) where
  toFun := fun ⟨θk, θt, π, xt⟩ => ((splitBits π).symm (θk, θt), π, xt)
  invFun := fun ⟨θ, π, xt⟩ => ((splitBits π θ).1, (splitBits π θ).2, π, xt)
  left_inv := fun ⟨θk, θt, π, xt⟩ => by simp
  right_inv := fun ⟨θ, π, xt⟩ => by simp

private theorem measBlock_total_trace {m k : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (τ₀ : HermitianMat (Bits (m + k) × (Bits (m + k) × E)) ℂ) (θ : Bits (m + k)) :
    ∑ x : Bits (m + k), ∑ y : Bits (m + k), (measBlock τ₀ θ x y).trace = τ₀.trace := by
  have h1 : ∀ x, ∑ y : Bits (m + k), (measBlock τ₀ θ x y).trace = (postMeas τ₀ (bb84Kraus θ x)).trace :=
    fun x => sum_trace_postMeas _ _ (bb84Kraus_sum_one θ)
  simp_rw [h1]
  exact sum_trace_postMeas τ₀ _ (bb84Kraus_sum_one θ)

private theorem sum_splitBits_le {m k : ℕ} (π : TestChoice m k)
    (f : Bits (m + k) → Bits (m + k) → ℝ) (hf : ∀ x y, 0 ≤ f x y) :
    ∑ x_key : Bits m, ∑ x_test : Bits k, ∑ y_key : Bits m,
      f ((splitBits π).symm (x_key, x_test)) ((splitBits π).symm (y_key, x_test)) ≤
    ∑ x : Bits (m + k), ∑ y : Bits (m + k), f x y := by
  have hx := (splitBits π).symm.sum_comp (fun x => ∑ y : Bits (m + k), f x y)
  rw [← hx, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x_key _ => Finset.sum_le_sum fun x_test _ => ?_
  have hy := (splitBits π).symm.sum_comp (fun y => f ((splitBits π).symm (x_key, x_test)) y)
  rw [← hy, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun y_key _ =>
    Finset.single_le_sum
      (f := fun y_test => f ((splitBits π).symm (x_key, x_test)) ((splitBits π).symm (y_key, y_test)))
      (fun y_test _ => hf _ _) (Finset.mem_univ x_test)

private theorem measBlock_test_sum_le {m k : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (τ₀ : HermitianMat (Bits (m + k) × (Bits (m + k) × E)) ℂ) (hτ₀ : 0 ≤ τ₀)
    (θ : Bits (m + k)) (π : TestChoice m k) :
    ∑ x_key : Bits m, ∑ x_test : Bits k, ∑ y_key : Bits m,
      (measBlock τ₀ θ ((splitBits π).symm (x_key, x_test)) ((splitBits π).symm (y_key, x_test))).trace ≤
    τ₀.trace := by
  rw [← measBlock_total_trace τ₀ θ]
  exact sum_splitBits_le π (fun x y => (measBlock τ₀ θ x y).trace)
    (fun x y => HermitianMat.trace_nonneg (measBlock_nonneg hτ₀ θ x y))

private theorem measBlock_avg_test_le {m k : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (τ₀ : HermitianMat (Bits (m + k) × (Bits (m + k) × E)) ℂ) (hτ₀ : 0 ≤ τ₀) :
    ∑ θ : Bits (m + k), ∑ π : TestChoice m k,
      ((Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹ *
        ∑ x_key : Bits m, ∑ x_test : Bits k, ∑ y_key : Bits m,
          (measBlock τ₀ θ ((splitBits π).symm (x_key, x_test)) ((splitBits π).symm (y_key, x_test))).trace ≤
    τ₀.trace := by
  have hTC_nonempty : Nonempty (TestChoice m k) := ⟨⟨Finset.univ.map (Fin.natAddEmb m), by simp⟩⟩
  set invC : ℝ := ((Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹
  calc _ ≤ ∑ θ : Bits (m + k), ∑ π : TestChoice m k, invC * τ₀.trace := by
        refine Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun π _ =>
          mul_le_mul_of_nonneg_left (measBlock_test_sum_le τ₀ hτ₀ θ π) (by positivity)
    _ = τ₀.trace := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, invC]
        have hne1 : (Fintype.card (Bits (m + k)) : ℝ) ≠ 0 := by positivity
        have hne2 : (Fintype.card (TestChoice m k) : ℝ) ≠ 0 := by positivity
        field_simp

private theorem tl17_prob_high_le {m k : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (hSamp : SamplingBound)
    (τ₀ : HermitianMat (Bits (m + k) × (Bits (m + k) × E)) ℂ) (hτ₀ : 0 ≤ τ₀)
    {ν : ℝ} (hν0 : 0 < ν) :
    let invC : ℝ := ((Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹
    let p_cl : Bits m × (TL17Param m k × Bits m) → ℝ := fun ⟨x_key, p, y_key⟩ =>
      invC * (measBlock τ₀ ((splitBits p.2.2.1).symm (p.1, p.2.1))
        ((splitBits p.2.2.1).symm (x_key, p.2.2.2))
        ((splitBits p.2.2.1).symm (y_key, p.2.2.2))).trace
    (∑ x_key : Bits m, ∑ p : TL17Param m k, ∑ y_key : Bits m,
      if (m : ℝ) * ν ≤ (hamming x_key y_key : ℝ) then p_cl (x_key, p, y_key) else 0) ≤
    τ₀.trace * Real.exp (-2 * ν ^ 2 * m * k ^ 2 / ((m + k) * (k + 1))) := by
  intro invC p_cl
  have hTC_card : Fintype.card (TestChoice m k) = (m + k).choose k := by
    have hbij : Fintype.card (TestChoice m k) =
        ((Finset.univ : Finset (Fin (m + k))).powersetCard k).card := by
      rw [Fintype.card_subtype]; congr 1; ext π; simp [Finset.mem_powersetCard]
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hstep1 : (∑ x_key : Bits m, ∑ p : TL17Param m k, ∑ y_key : Bits m,
      if (m : ℝ) * ν ≤ (hamming x_key y_key : ℝ) then p_cl (x_key, p, y_key) else 0) =
      ∑ θ : Bits (m + k), ∑ π : TestChoice m k, invC *
        ∑ x_key : Bits m, ∑ x_test : Bits k, ∑ y_key : Bits m,
          if (m : ℝ) * ν ≤ (hamming x_key y_key : ℝ) then
            (measBlock τ₀ θ ((splitBits π).symm (x_key, x_test)) ((splitBits π).symm (y_key, x_test))).trace
          else 0 := by
    rw [Finset.sum_comm, ← (equivTL17Param m k).symm.sum_comp]
    simp only [Fintype.sum_prod_type, equivTL17Param, Equiv.coe_fn_symm_mk]
    refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x_key _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x_test _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y_key _ => ?_
    dsimp only [p_cl]
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
    split_ifs <;> ring
  have hprob_eq : (∑ x_key : Bits m, ∑ p : TL17Param m k, ∑ y_key : Bits m,
      if (m : ℝ) * ν ≤ (hamming x_key y_key : ℝ) then p_cl (x_key, p, y_key) else 0) =
      ∑ θ : Bits (m + k), ∑ x : Bits (m + k), ∑ y : Bits (m + k),
        ((Fintype.card (Bits (m + k)) : ℝ)⁻¹ *
          (((((Finset.univ : Finset (Fin (m + k))).powersetCard k).filter fun π =>
              ((π.filter fun j => decide (x j ≠ y j)).card : ℝ) ≤ (k : ℝ) * 0 ∧
              (m : ℝ) * (0 + ν) ≤ (πᶜ.filter fun j => decide (x j ≠ y j)).card).card : ℝ) /
            ((m + k).choose k : ℝ))) * (measBlock τ₀ θ x y).trace := by
    rw [hstep1]
    refine Finset.sum_congr rfl fun θ _ => ?_
    have hper_pi : ∀ π : TestChoice m k,
        (∑ x_key : Bits m, ∑ x_test : Bits k, ∑ y_key : Bits m,
          if (m : ℝ) * ν ≤ (hamming x_key y_key : ℝ) then
            (measBlock τ₀ θ ((splitBits π).symm (x_key, x_test)) ((splitBits π).symm (y_key, x_test))).trace
          else 0) =
        ∑ x : Bits (m + k), ∑ y : Bits (m + k),
          if ((π.1.filter fun j => decide (x j ≠ y j)).card : ℝ) ≤ (k : ℝ) * 0 ∧
              (m : ℝ) * (0 + ν) ≤ (π.1ᶜ.filter fun j => decide (x j ≠ y j)).card then
            (measBlock τ₀ θ x y).trace
          else 0 := fun π => by
      rw [← (splitBits π).symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x_key _ => Finset.sum_congr rfl fun x_test _ => ?_
      rw [← (splitBits π).symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y_key _ => ?_
      have htest_iff : ∀ y_test : Bits k,
          (((π.1.filter fun j => decide (((splitBits π).symm (x_key, x_test)) j ≠
            ((splitBits π).symm (y_key, y_test)) j)).card : ℝ) ≤ (k : ℝ) * 0) ↔ y_test = x_test := by
        intro y_test
        rw [mul_zero, Nat.cast_nonpos, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        constructor
        · intro h
          funext j
          have hj := h (Finset.orderEmbOfFin_mem π.1 π.2 j)
          simp only [decide_eq_true_eq, not_not] at hj
          have h1 : (splitBits π ((splitBits π).symm (x_key, x_test))).2 j =
              (splitBits π ((splitBits π).symm (y_key, y_test))).2 j := hj
          simpa using h1.symm
        · rintro rfl j hj
          simp only [decide_eq_true_eq, not_not]
          simp [splitBits, hj]
      have hkey_eq : (π.1ᶜ.filter fun j => decide (((splitBits π).symm (x_key, x_test)) j ≠
          ((splitBits π).symm (y_key, x_test)) j)).card = hamming x_key y_key := by
        unfold hamming
        have hc : (π.1ᶜ).card = m := by rw [Finset.card_compl, π.2, Fintype.card_fin]; omega
        refine (Finset.card_bij (fun j _ => keyPos π j)
          (fun j hj => ?_)
          (fun a _ b _ h => (π.1ᶜ.orderEmbOfFin hc).injective h)
          (fun i hi => ?_)).symm
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj ⊢
          refine ⟨Finset.orderEmbOfFin_mem (π.1ᶜ) hc j, ?_⟩
          have h1 : ((splitBits π).symm (x_key, x_test)) (keyPos π j) = x_key j := by
            have := congrFun (congrArg Prod.fst ((splitBits π).apply_symm_apply (x_key, x_test))) j
            exact this
          have h2 : ((splitBits π).symm (y_key, x_test)) (keyPos π j) = y_key j := by
            have := congrFun (congrArg Prod.fst ((splitBits π).apply_symm_apply (y_key, x_test))) j
            exact this
          rw [h1, h2]; exact hj
        · simp only [Finset.mem_filter, decide_eq_true_eq] at hi
          refine ⟨(π.1ᶜ.orderIsoOfFin hc).symm ⟨i, hi.1⟩, ?_, by
            change ((π.1ᶜ.orderIsoOfFin hc) ((π.1ᶜ.orderIsoOfFin hc).symm ⟨i, hi.1⟩)).1 = i
            rw [OrderIso.apply_symm_apply]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hni : i ∉ π.1 := Finset.mem_compl.mp hi.1
          simpa [splitBits, hni] using hi.2
      rw [Finset.sum_eq_single x_test (fun y_test _ hy => by
        have hnot : ¬ (((π.1.filter fun j => decide (((splitBits π).symm (x_key, x_test)) j ≠
            ((splitBits π).symm (y_key, y_test)) j)).card : ℝ) ≤ (k : ℝ) * 0) :=
          fun h => hy ((htest_iff y_test).mp h)
        exact ite_eq_right_iff.mpr fun h => absurd h.1 hnot) (by simp)]
      simp only [(htest_iff x_test).mpr rfl, true_and, zero_add, hkey_eq]
    simp_rw [hper_pi, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsum_pi : (∑ π : TestChoice m k, invC *
        if ((π.1.filter fun j => decide (x j ≠ y j)).card : ℝ) ≤ (k : ℝ) * 0 ∧
            (m : ℝ) * (0 + ν) ≤ (π.1ᶜ.filter fun j => decide (x j ≠ y j)).card then
          (measBlock τ₀ θ x y).trace else 0) =
        invC * ((((Finset.univ : Finset (Fin (m + k))).powersetCard k).filter fun π =>
          ((π.filter fun j => decide (x j ≠ y j)).card : ℝ) ≤ (k : ℝ) * 0 ∧
          (m : ℝ) * (0 + ν) ≤ (πᶜ.filter fun j => decide (x j ≠ y j)).card).card : ℝ) *
          (measBlock τ₀ θ x y).trace := by
      rw [← Finset.mul_sum, mul_assoc]
      congr 1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      norm_cast
      refine Finset.card_bij (fun π _ => π.1)
        (fun π hπ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
            Finset.subset_univ] at hπ ⊢
          exact ⟨π.2, hπ⟩)
        (fun a _ b _ h => Subtype.ext h)
        (fun s hs => by
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
          exact ⟨⟨s, hs.1⟩, by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hs.2, rfl⟩)
    rw [hsum_pi]
    dsimp only [invC]
    rw [hTC_card, mul_inv]; ring
  rw [hprob_eq]
  calc _ ≤ ∑ θ : Bits (m + k), ∑ x : Bits (m + k), ∑ y : Bits (m + k),
            ((Fintype.card (Bits (m + k)) : ℝ)⁻¹ *
              Real.exp (-2 * ν ^ 2 * m * k ^ 2 / ((m + k) * (k + 1)))) * (measBlock τ₀ θ x y).trace := by
        refine Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hSamp m k (fun j => decide (x j ≠ y j)) 0 ν hν0) (by positivity))
            (HermitianMat.trace_nonneg (measBlock_nonneg hτ₀ _ _ _))
    _ = τ₀.trace * Real.exp (-2 * ν ^ 2 * m * k ^ 2 / ((m + k) * (k + 1))) := by
        simp_rw [← Finset.mul_sum, measBlock_total_trace]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hne : (Fintype.card (Bits (m + k)) : ℝ) ≠ 0 := by positivity
        field_simp

/-- Step 2+3 helper: smooth max-entropy bound `H^ε_max(X_key | P, B_key) ≤ m * binEntropy ν`. -/
theorem tl17_hmax_le {m k : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (hQI : QIFacts) (hSamp : SamplingBound)
    (τ₀ : HermitianMat (Bits (m + k) × (Bits (m + k) × E)) ℂ) (hτ₀ : SubNormalized τ₀)
    {ν ε : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2) (hε0 : 0 ≤ ε)
    (hε_sq : ε ^ 2 = τ₀.trace * Real.exp (-2 * ν ^ 2 * m * k ^ 2 / ((m + k) * (k + 1)))) :
    let invC : ℝ := ((Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹
    let τ_ur : TL17Param m k → HermitianMat (Bits m × (E × Bits m)) ℂ := fun p =>
      invC • postMeas (τ₀.reindex (splitRearrange E p.2.2.1))
        (bb84Kraus p.2.1 p.2.2.2 ⊗ₖ bb84Kraus p.2.1 p.2.2.2)
    let σ_ur : TL17Param m k → Bits m → HermitianMat (E × Bits m) ℂ := fun p x_key =>
      ((τ_ur p).conj (bb84Kraus p.1 x_key ⊗ₖ (1 : Matrix (E × Bits m) (E × Bits m) ℂ))).traceLeft
    ε < √(cq τ_ur).trace →
    HmaxSmooth ε (cq fun x => cq fun p => (σ_ur p x).traceLeft) ≤
      ((m * Real.binEntropy ν : ℝ) : EReal) := by
  intro invC τ_ur σ_ur hε_lt_test
  have hTC_nonempty : Nonempty (TestChoice m k) := ⟨⟨Finset.univ.map (Fin.natAddEmb m), by simp⟩⟩
  have hTC_card : Fintype.card (TestChoice m k) = (m + k).choose k := by
    have hbij : Fintype.card (TestChoice m k) =
        ((Finset.univ : Finset (Fin (m + k))).powersetCard k).card := by
      rw [Fintype.card_subtype]; congr 1; ext π; simp [Finset.mem_powersetCard]
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hinvC_nn : 0 ≤ invC := by positivity
  have hτ_ur_nn : ∀ p, 0 ≤ τ_ur p := fun p =>
    smul_nonneg hinvC_nn (postMeas_nonneg ((reindex_nonneg_iff _).mpr hτ₀.1) _)
  have hσ_ur_nn : ∀ p x, 0 ≤ σ_ur p x := fun p x => postMeas_nonneg (hτ_ur_nn p) _
  have hσ_ur_y_tr : ∀ p x_key y_key,
      (((σ_ur p x_key).traceLeft).conj (bb84Kraus p.1 y_key)).trace =
        invC * (measBlock τ₀ ((splitBits p.2.2.1).symm (p.1, p.2.1))
          ((splitBits p.2.2.1).symm (x_key, p.2.2.2))
          ((splitBits p.2.2.1).symm (y_key, p.2.2.2))).trace := fun p x_key y_key => by
    have hs : σ_ur p x_key = invC • postMeas (postMeas (τ₀.reindex (splitRearrange E p.2.2.1))
        (bb84Kraus p.2.1 p.2.2.2 ⊗ₖ bb84Kraus p.2.1 p.2.2.2)) (bb84Kraus p.1 x_key) := by
      simp only [σ_ur, τ_ur, postMeas, conj_smul, HermitianMat.traceLeft_smul]
    rw [hs, HermitianMat.traceLeft_smul, conj_smul, HermitianMat.trace_smul]
    congr 1
    exact trace_conj_bb84Kraus_eq_measBlock τ₀ p.2.2.1 p.1 p.2.1 x_key y_key p.2.2.2
  have htr_total : ∀ (θ : Bits (m + k)),
      ∑ x : Bits (m + k), ∑ y : Bits (m + k), (measBlock τ₀ θ x y).trace = τ₀.trace := fun θ => by
    have h1 : ∀ x, ∑ y : Bits (m + k), (measBlock τ₀ θ x y).trace = (postMeas τ₀ (bb84Kraus θ x)).trace :=
      fun x => sum_trace_postMeas _ _ (bb84Kraus_sum_one θ)
    simp_rw [h1]
    exact sum_trace_postMeas τ₀ _ (bb84Kraus_sum_one θ)
  let ρ_B : Bits m → HermitianMat (TL17Param m k × Bits m) ℂ := fun x_key =>
    cq fun p => (σ_ur p x_key).traceLeft
  have hρ_B_tr : (cq ρ_B).trace = (cq τ_ur).trace := by
    have h1 : (cq τ_ur).trace = ∑ p : TL17Param m k, ∑ x_key : Bits m, (σ_ur p x_key).trace := by
      rw [trace_cq]
      refine Finset.sum_congr rfl fun p _ => (sum_trace_postMeas (τ_ur p) (bb84Kraus p.1) (bb84Kraus_sum_one p.1)).symm
    rw [h1, Finset.sum_comm]
    simp only [ρ_B, trace_cq, HermitianMat.traceLeft_trace]
  -- Show `(cq τ_ur).trace ≤ τ₀.trace ≤ 1`.
  have htest_le : (cq τ_ur).trace ≤ τ₀.trace := by
    have h1 : (cq τ_ur).trace =
        ∑ θ : Bits (m + k), ∑ π : TestChoice m k, invC *
          ∑ x_key : Bits m, ∑ x_test : Bits k, ∑ y_key : Bits m,
            (measBlock τ₀ θ ((splitBits π).symm (x_key, x_test)) ((splitBits π).symm (y_key, x_test))).trace := by
      have ha : (cq τ_ur).trace = ∑ p : TL17Param m k, ∑ x_key : Bits m, (σ_ur p x_key).trace := by
        rw [trace_cq]
        refine Finset.sum_congr rfl fun p _ => (sum_trace_postMeas (τ_ur p) (bb84Kraus p.1) (bb84Kraus_sum_one p.1)).symm
      have hst : ∀ p x_key, (σ_ur p x_key).trace =
          invC * ∑ y_key : Bits m,
            (measBlock τ₀ ((splitBits p.2.2.1).symm (p.1, p.2.1))
              ((splitBits p.2.2.1).symm (x_key, p.2.2.2))
              ((splitBits p.2.2.1).symm (y_key, p.2.2.2))).trace := fun p x_key => by
        rw [← HermitianMat.traceLeft_trace (σ_ur p x_key)]
        have hsum_k : ∀ M : HermitianMat (Bits m) ℂ,
            ∑ y_key : Bits m, (M.conj (bb84Kraus p.1 y_key)).trace = M.trace := fun M => by
          rw [← trace_finset_sum, HermitianMat.trace_eq_re_trace, HermitianMat.trace_eq_re_trace]
          congr 1
          rw [HermitianMat.mat_finset_sum, Matrix.trace_sum]
          have hc : ∀ y_key, ((M.conj (bb84Kraus p.1 y_key)).mat).trace =
              (((bb84Kraus p.1 y_key)ᴴ * bb84Kraus p.1 y_key) * M.mat).trace := fun y_key => by
            rw [HermitianMat.conj_apply_mat, Matrix.trace_mul_cycle]
          simp_rw [hc, ← Matrix.trace_sum, ← Finset.sum_mul, bb84Kraus_sum_one, Matrix.one_mul]
        rw [← hsum_k, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y_key _ => hσ_ur_y_tr p x_key y_key
      rw [ha, ← (equivTL17Param m k).symm.sum_comp]
      simp only [Fintype.sum_prod_type, equivTL17Param, Equiv.coe_fn_symm_mk]
      refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun π _ => ?_
      simp_rw [hst, Prod.mk.eta, Equiv.symm_apply_apply, ← Finset.mul_sum]
      congr 1; exact Finset.sum_comm
    rw [h1]
    exact measBlock_avg_test_le τ₀ hτ₀.1
  have hρ_B_sub : SubNormalized (cq ρ_B) :=
    ⟨cq_nonneg fun x => cq_nonneg fun p => traceLeft_nonneg (hσ_ur_nn p x),
      by rw [hρ_B_tr]; exact htest_le.trans hτ₀.2⟩
  have hDP := (hQI.dataProcessing ρ_B (ctrlMeasBB84 Prod.fst) ε hρ_B_sub hε0 (by rwa [hρ_B_tr])).2
  let p_cl : Bits m × (TL17Param m k × Bits m) → ℝ := fun ⟨x_key, p, y_key⟩ =>
    (((σ_ur p x_key).traceLeft).conj (bb84Kraus p.1 y_key)).trace
  have hp_cl_nn : ∀ i, 0 ≤ p_cl i := fun ⟨x_key, p, y_key⟩ =>
    HermitianMat.trace_nonneg (HermitianMat.conj_nonneg _ (traceLeft_nonneg (hσ_ur_nn p x_key)))
  have hDP_diag : (cq fun x_key => (ctrlMeasBB84 Prod.fst).toHPMap (ρ_B x_key)) =
      HermitianMat.diagonal ℂ p_cl := by
    have h1 : ∀ x_key, (ctrlMeasBB84 Prod.fst).toHPMap (ρ_B x_key) =
        HermitianMat.diagonal ℂ fun py : TL17Param m k × Bits m => p_cl (x_key, py) :=
      fun x_key => ctrlMeasBB84_cq Prod.fst (fun p => (σ_ur p x_key).traceLeft)
    simp_rw [h1]
    exact cq_diagonal _
  rw [hDP_diag] at hDP
  refine hDP.trans ?_
  -- Smooth away `Ω_high` using `SamplingBound` + `SmoothingEvent`.
  let Ω_high : Bits m × (TL17Param m k × Bits m) → Prop := fun ⟨x_key, _, y_key⟩ =>
    (m : ℝ) * ν ≤ (hamming x_key y_key : ℝ)
  let ρ_u : Bits m × (TL17Param m k × Bits m) → HermitianMat Unit ℂ := fun i => p_cl i • 1
  have hρ_u_re : (cq ρ_u).reindex (Equiv.prodPUnit _) = HermitianMat.diagonal ℂ p_cl := by
    rw [HermitianMat.ext_iff]; ext i j
    simp only [HermitianMat.mat_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodPUnit_symm_apply, cq, HermitianMat.mat_finset_sum, Matrix.sum_apply,
      HermitianMat.kronecker_mat, HermitianMat.diagonal_mat, Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply, Pi.single_apply, ρ_u, HermitianMat.mat_smul, HermitianMat.mat_one,
      Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one]
    by_cases hij : i = j
    · subst hij; rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]; simp
    · simp only [hij, ite_false]
      refine Finset.sum_eq_zero fun k _ => by
        by_cases hk : i = k
        · subst hk; simp
        · simp
  have hρ_u_tr : (cq ρ_u).trace = (cq τ_ur).trace := by
    rw [← HermitianMat.trace_reindex _ (Equiv.prodPUnit _), hρ_u_re, ← hDP_diag, trace_cq]
    have htp : ∀ x_key, ((ctrlMeasBB84 Prod.fst).toHPMap (ρ_B x_key)).trace = (ρ_B x_key).trace := by
      intro x_key
      rw [HermitianMat.trace_eq_re_trace, HermitianMat.trace_eq_re_trace]
      exact congrArg Complex.re ((ctrlMeasBB84 Prod.fst).TP (ρ_B x_key).mat)
    simp_rw [htp, ← trace_cq, hρ_B_tr]
  have hcl_nn : 0 ≤ HermitianMat.diagonal ℂ p_cl :=
    HermitianMat.zero_le_iff.mpr (by
      rw [HermitianMat.diagonal_mat]
      exact Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (hp_cl_nn i))
  have hρ_u_sub : SubNormalized (cq ρ_u) := by
    have hsub : SubNormalized (HermitianMat.diagonal ℂ p_cl) :=
      ⟨hcl_nn, by rw [← hρ_u_re, HermitianMat.trace_reindex, hρ_u_tr]; exact htest_le.trans hτ₀.2⟩
    have hre := hsub.reindex (Equiv.prodPUnit _).symm
    rw [← hρ_u_re, HermitianMat.reindex_reindex, Equiv.self_trans_symm, HermitianMat.reindex_refl] at hre
    exact hre
  have hprob_high_le : prob Ω_high ρ_u ≤ ε ^ 2 := by
    rw [hε_sq]
    have htr1 : ∀ i, (ρ_u i).trace = p_cl i := fun i => by
      simp [ρ_u, HermitianMat.trace_smul, HermitianMat.trace_one]
    have hsum_eq : prob Ω_high ρ_u =
        ∑ x_key : Bits m, ∑ p : TL17Param m k, ∑ y_key : Bits m,
          if (m : ℝ) * ν ≤ (hamming x_key y_key : ℝ) then
            invC * (measBlock τ₀ ((splitBits p.2.2.1).symm (p.1, p.2.1))
              ((splitBits p.2.2.1).symm (x_key, p.2.2.2))
              ((splitBits p.2.2.1).symm (y_key, p.2.2.2))).trace
          else 0 := by
      simp only [prob, htr1]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x_key _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y_key _ => ?_
      dsimp only [Ω_high, p_cl]
      rw [hσ_ur_y_tr]
    rw [hsum_eq]
    exact tl17_prob_high_le hSamp τ₀ hτ₀.1 hν0
  have hε_sq_lt : ε ^ 2 < (cq τ_ur).trace := by
    have h1 := Real.lt_sqrt (by positivity : 0 ≤ ε) |>.mp hε_lt_test
    exact h1
  have hprob_lt_tr : prob Ω_high ρ_u < (cq ρ_u).trace := by
    rw [hρ_u_tr]; exact lt_of_le_of_lt hprob_high_le hε_sq_lt
  have hSmooth := hQI.smoothing ρ_u Ω_high hρ_u_sub hprob_lt_tr
  let p_sm : Bits m × (TL17Param m k × Bits m) → ℝ := fun i =>
    if ¬ Ω_high i then (1 - prob Ω_high ρ_u)⁻¹ * p_cl i else 0
  have hsm_re : (cq (restrict (¬ Ω_high ·) ((1 - prob Ω_high ρ_u)⁻¹ • ρ_u))).reindex (Equiv.prodPUnit _) =
      HermitianMat.diagonal ℂ p_sm := by
    apply HermitianMat.ext
    simp only [HermitianMat.mat_reindex, cq, HermitianMat.mat_finset_sum,
      HermitianMat.kronecker_mat, HermitianMat.diagonal_mat]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodPUnit_symm_apply,
      Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Pi.single_apply,
      restrict, Pi.smul_apply, ρ_u, p_sm]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
      by_cases h : Ω_high i <;> simp [h, Complex.real_smul]
    · simp only [hij, ite_false]
      refine Finset.sum_eq_zero fun k _ => by
        by_cases hk : i = k
        · subst hk; simp
        · simp
  have hprob_lt1 : prob Ω_high ρ_u < 1 := lt_of_lt_of_le hprob_lt_tr hρ_u_sub.2
  have hsm_nn : ∀ i, 0 ≤ p_sm i := fun i => by
    dsimp only [p_sm]
    by_cases h : Ω_high i
    · simp only [h, not_true_eq_false, ite_false]; exact le_rfl
    · simp only [h, not_false_eq_true, ite_true]
      exact mul_nonneg (inv_nonneg.mpr (by linarith)) (hp_cl_nn i)
  have hsm_tr_le1 : ∑ i, p_sm i ≤ 1 := by
    have h1 : ∑ i, p_sm i = (1 - prob Ω_high ρ_u)⁻¹ * ((cq ρ_u).trace - prob Ω_high ρ_u) := by
      have htr1 : ∀ i, (ρ_u i).trace = p_cl i := fun i => by
        simp [ρ_u, HermitianMat.trace_smul, HermitianMat.trace_one]
      have hsum_all : (cq ρ_u).trace = ∑ i, p_cl i := by rw [trace_cq]; simp_rw [htr1]
      have hprob_sum : prob Ω_high ρ_u = ∑ i, if Ω_high i then p_cl i else 0 := by
        simp only [prob, htr1]
      rw [hsum_all]
      conv_rhs => arg 2; rw [hprob_sum]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [p_sm]
      by_cases h : Ω_high i
      · simp only [h, not_true_eq_false, ite_false, ite_true, sub_self, mul_zero]
      · simp only [h, not_false_eq_true, ite_true, ite_false, sub_zero]
    rw [h1]
    have hpos : 0 < 1 - prob Ω_high ρ_u := by linarith
    rw [inv_mul_le_iff₀ hpos, mul_one]
    linarith [hρ_u_sub.2]
  have hsm_sub : SubNormalized (HermitianMat.diagonal ℂ p_sm) :=
    ⟨HermitianMat.zero_le_iff.mpr (by
      rw [HermitianMat.diagonal_mat]
      exact Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (hsm_nn i)),
     by rw [HermitianMat.trace_diagonal]; exact hsm_tr_le1⟩
  have hsm_ball : HermitianMat.diagonal ℂ p_sm ∈ ball (HermitianMat.diagonal ℂ p_cl) ε := by
    refine ⟨hsm_sub, ?_⟩
    rw [purifiedDist_comm hsm_sub.1 hcl_nn, ← hρ_u_re, ← hsm_re, purifiedDist_reindex]
    refine hSmooth.trans ?_
    rw [← Real.sqrt_sq hε0]
    exact Real.sqrt_le_sqrt hprob_high_le
  set N_ball : ℕ := ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => (j : ℝ) ≤ (m : ℝ) * ν), m.choose j
  have hN_supp : ∀ py : TL17Param m k × Bits m, (Finset.univ.filter fun x : Bits m => p_sm (x, py) ≠ 0).card ≤ N_ball := by
    intro ⟨p, y_key⟩
    dsimp only [N_ball]
    rw [← card_hamming_eq m y_key ν]
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p_sm, Ω_high] at hx ⊢
    by_contra hnot; push Not at hnot
    have hΩ : (m : ℝ) * ν ≤ (hamming x y_key : ℝ) := hnot.le
    simp [hΩ] at hx
  refine (iInf₂_le (HermitianMat.diagonal ℂ p_sm) hsm_ball).trans ?_
  refine (Hmax_diagonal_le hsm_nn hsm_tr_le1 hN_supp).trans ?_
  norm_cast
  have hN_pos : 0 < (N_ball : ℝ) := by
    have h0mem : 0 ∈ (Finset.range (m + 1)).filter (fun j : ℕ => (j : ℝ) ≤ (m : ℝ) * ν) := by
      simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, Nat.cast_zero, true_and]
      positivity
    have h1 : 1 ≤ N_ball := by
      calc 1 = m.choose 0 := (Nat.choose_zero_right m).symm
        _ ≤ N_ball := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0mem
    exact_mod_cast h1
  have hN_le : (N_ball : ℝ) ≤ Real.exp (m * Real.binEntropy ν) := by
    rw [Nat.cast_sum]
    exact sum_choose_le_exp_binEntropy m hν0 hν1
  rw [← Real.log_exp (m * Real.binEntropy ν)]
  exact Real.log_le_log hN_pos hN_le

/-- **Tomamichel–Leverrier single-shot secrecy for BB84** (TL17 Thm. 3 / §7, `δ = 0, r = 0`). -/
theorem tl17_single_shot
    {m k : ℕ} {K S_pa T_tag E : Type}
    [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype S_pa] [DecidableEq S_pa] [Nonempty S_pa]
    [Fintype T_tag] [DecidableEq T_tag] [Nonempty T_tag]
    [Fintype E] [DecidableEq E]
    (hQI : QIFacts) (hSamp : SamplingBound)
    (τ₀ : HermitianMat (Bits (m + k) × (Bits (m + k) × E)) ℂ) (hτ₀ : SubNormalized τ₀)
    (f : S_pa → Bits m → K) (hf : Universal₂ f) (g : Bits m → T_tag)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2) :
    let σ_pass : Bits m → HermitianMat (TL17Pub m k T_tag E) ℂ := fun x_key =>
      cq fun tag => cq fun θ => cq fun π => cq fun x_test =>
        ((Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹ •
          ∑ y_key : Bits m,
            if g x_key = tag ∧ g y_key = tag then
              measBlock τ₀ θ ((splitBits π).symm (x_key, x_test)) ((splitBits π).symm (y_key, x_test))
            else 0
    let ρ_real := cq fun k_out : K => cq fun s : S_pa =>
      (Fintype.card S_pa : ℝ)⁻¹ • ∑ x ∈ Finset.univ.filter (fun x => f s x = k_out), σ_pass x
    let ρ_ideal := cq fun _ : K => cq fun _ : S_pa =>
      ((Fintype.card K : ℝ) * Fintype.card S_pa)⁻¹ • ∑ x : Bits m, σ_pass x
    (1 / 2 : ℝ) * (ρ_real - ρ_ideal).mat.traceNorm ≤
      (1 / 2 : ℝ) * √((Fintype.card K : ℝ) * Fintype.card T_tag *
        Real.exp (-(m * Real.log 2 - m * Real.binEntropy ν))) +
      2 * √τ₀.trace * Real.exp (-ν ^ 2 * m * k ^ 2 / ((m + k) * (k + 1))) := by
  intro σ_pass ρ_real ρ_ideal
  set w : ℝ := τ₀.trace
  have hw0 : 0 ≤ w := HermitianMat.trace_nonneg hτ₀.1
  have hw1 : w ≤ 1 := hτ₀.2
  have hTC_nonempty : Nonempty (TestChoice m k) := ⟨⟨Finset.univ.map (Fin.natAddEmb m), by simp⟩⟩
  set invC : ℝ := ((Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹
  have hinvC_nn : 0 ≤ invC := by positivity
  set ε_pe : ℝ := Real.exp (-ν ^ 2 * m * k ^ 2 / ((m + k) * (k + 1)))
  have hεpe_pos : 0 < ε_pe := Real.exp_pos _
  have hεpe_le1 : ε_pe ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hnum : 0 ≤ ν ^ 2 * m * k ^ 2 := by positivity
    have hden : 0 ≤ ((m : ℝ) + k) * (k + 1) := by positivity
    rw [neg_mul, neg_mul, neg_div]
    exact neg_nonpos.mpr (div_nonneg hnum hden)
  have hεpe_sq : ε_pe ^ 2 = Real.exp (-2 * ν ^ 2 * m * k ^ 2 / ((m + k) * (k + 1))) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  set ε : ℝ := √w * ε_pe
  have hε0 : 0 ≤ ε := by positivity
  have hε_sq : ε ^ 2 = w * ε_pe ^ 2 := by rw [mul_pow, Real.sq_sqrt hw0]
  have hσ_nonneg : ∀ x_key, 0 ≤ σ_pass x_key := fun x_key =>
    cq_nonneg fun tag => cq_nonneg fun θ => cq_nonneg fun π => cq_nonneg fun x_test =>
      smul_nonneg hinvC_nn (Finset.sum_nonneg fun y_key _ => by
        split_ifs
        · exact measBlock_nonneg hτ₀.1 _ _ _
        · exact le_rfl)
  have htr_total : ∀ (θ : Bits (m + k)),
      ∑ x : Bits (m + k), ∑ y : Bits (m + k), (measBlock τ₀ θ x y).trace = w := fun θ => by
    have h1 : ∀ x, ∑ y : Bits (m + k), (measBlock τ₀ θ x y).trace = (postMeas τ₀ (bb84Kraus θ x)).trace :=
      fun x => sum_trace_postMeas _ _ (bb84Kraus_sum_one θ)
    simp_rw [h1]
    exact sum_trace_postMeas τ₀ _ (bb84Kraus_sum_one θ)
  have htr_σpass_eq : (cq σ_pass).trace =
      ∑ θ : Bits (m + k), ∑ π : TestChoice m k, invC *
        ∑ x_key : Bits m, ∑ x_test : Bits k, ∑ y_key : Bits m,
          if g x_key = g y_key then
            (measBlock τ₀ θ ((splitBits π).symm (x_key, x_test)) ((splitBits π).symm (y_key, x_test))).trace
          else 0 := by
    have hstep : ∀ x_key : Bits m, (σ_pass x_key).trace =
        ∑ θ : Bits (m + k), ∑ π : TestChoice m k, invC *
          ∑ x_test : Bits k, ∑ y_key : Bits m,
            if g x_key = g y_key then
              (measBlock τ₀ θ ((splitBits π).symm (x_key, x_test)) ((splitBits π).symm (y_key, x_test))).trace
            else 0 := by
      intro x_key
      simp only [σ_pass, trace_cq, HermitianMat.trace_smul, trace_finset_sum]
      rw [Finset.sum_eq_single (g x_key) (fun tag _ htag => by
        refine Finset.sum_eq_zero fun θ _ => Finset.sum_eq_zero fun π _ => Finset.sum_eq_zero fun xt _ => ?_
        have hzero : ∑ y_key : Bits m, (if g x_key = tag ∧ g y_key = tag then
            measBlock τ₀ θ ((splitBits π).symm (x_key, xt)) ((splitBits π).symm (y_key, xt)) else 0).trace = 0 :=
          Finset.sum_eq_zero fun _ _ => by simp [Ne.symm htag, HermitianMat.trace_zero]
        rw [hzero, mul_zero]) (by simp)]
      refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x_test _ => ?_
      congr 1; refine Finset.sum_congr rfl fun y_key _ => ?_
      by_cases h : g x_key = g y_key
      · simp [h]
      · have hne : g y_key ≠ g x_key := Ne.symm h
        simp [h, hne, HermitianMat.trace_zero]
    rw [trace_cq]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.mul_sum]
  have htr_σpass_le : (cq σ_pass).trace ≤ w := by
    rw [htr_σpass_eq]
    calc _ ≤ ∑ θ : Bits (m + k), ∑ π : TestChoice m k, invC *
              ∑ x : Bits (m + k), ∑ y : Bits (m + k), (measBlock τ₀ θ x y).trace := by
          refine Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun π _ =>
            mul_le_mul_of_nonneg_left ?_ hinvC_nn
          rw [← (splitBits π).symm.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun x_key _ => Finset.sum_le_sum fun x_test _ => ?_
          rw [← (splitBits π).symm.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun y_key _ => ?_
          refine le_trans ?_ (Finset.single_le_sum (fun y_test _ =>
            HermitianMat.trace_nonneg (measBlock_nonneg hτ₀.1 _ _ _)) (Finset.mem_univ x_test))
          split_ifs
          · exact le_rfl
          · exact HermitianMat.trace_nonneg (measBlock_nonneg hτ₀.1 _ _ _)
      _ = w := by
          simp_rw [htr_total]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, invC]
          have hne1 : (Fintype.card (Bits (m + k)) : ℝ) ≠ 0 := by positivity
          have hne2 : (Fintype.card (TestChoice m k) : ℝ) ≠ 0 := by positivity
          field_simp
  have hσ_sub : SubNormalized (cq σ_pass) := ⟨cq_nonneg hσ_nonneg, htr_σpass_le.trans hw1⟩
  by_cases hlow : (cq σ_pass).trace ≤ w * ε_pe ^ 2
  · have hreal_nn : 0 ≤ ρ_real := cq_nonneg fun k_out => cq_nonneg fun s =>
      smul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hσ_nonneg x)
    have hideal_nn : 0 ≤ ρ_ideal := cq_nonneg fun _ => cq_nonneg fun _ =>
      smul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hσ_nonneg x)
    have htr_real : ρ_real.trace = (cq σ_pass).trace := by
      simp only [ρ_real, trace_cq, HermitianMat.trace_smul, trace_finset_sum]
      rw [Finset.sum_comm]
      have hs : ∀ s : S_pa,
          ∑ k_out : K, (Fintype.card S_pa : ℝ)⁻¹ *
            ∑ x ∈ Finset.univ.filter (fun x => f s x = k_out), (σ_pass x).trace =
          (Fintype.card S_pa : ℝ)⁻¹ * ∑ x : Bits m, (σ_pass x).trace := fun s => by
        rw [← Finset.mul_sum]; congr 1
        rw [← Finset.sum_fiberwise_of_maps_to (g := f s) (fun _ _ => Finset.mem_univ _)]
      simp_rw [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hne : (Fintype.card S_pa : ℝ) ≠ 0 := by positivity
      field_simp
    have htr_ideal : ρ_ideal.trace = (cq σ_pass).trace := by
      simp only [ρ_ideal, trace_cq, HermitianMat.trace_smul, trace_finset_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hne1 : (Fintype.card K : ℝ) ≠ 0 := by positivity
      have hne2 : (Fintype.card S_pa : ℝ) ≠ 0 := by positivity
      field_simp
    have hle1 : (1 / 2 : ℝ) * (ρ_real - ρ_ideal).mat.traceNorm ≤ (cq σ_pass).trace := by
      refine (half_traceNorm_sub_le_of_nonneg hreal_nn hideal_nn).trans ?_
      rw [htr_real, htr_ideal]; linarith
    have hw_le_sqrt : w ≤ √w := by
      calc w = √w * √w := (Real.mul_self_sqrt hw0).symm
        _ ≤ √w * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hw1) (Real.sqrt_nonneg w)
        _ = √w := mul_one _
    have hεpe_sq_le : ε_pe ^ 2 ≤ ε_pe := by
      calc ε_pe ^ 2 = ε_pe * ε_pe := sq ε_pe
        _ ≤ ε_pe * 1 := mul_le_mul_of_nonneg_left hεpe_le1 hεpe_pos.le
        _ = ε_pe := mul_one _
    have hpa_nn : 0 ≤ (1 / 2 : ℝ) * √((Fintype.card K : ℝ) * Fintype.card T_tag *
        Real.exp (-(m * Real.log 2 - m * Real.binEntropy ν))) := by positivity
    have hmul : w * ε_pe ^ 2 ≤ √w * ε_pe :=
      mul_le_mul hw_le_sqrt hεpe_sq_le (sq_nonneg _) (Real.sqrt_nonneg w)
    linarith
  · push Not at hlow
    have hε_lt_pass : ε < √(cq σ_pass).trace := by
      rw [← Real.sqrt_sq hε0, hε_sq]
      exact Real.sqrt_lt_sqrt (by positivity) hlow
    have hpass_pos : 0 < (cq σ_pass).trace := lt_of_le_of_lt (by positivity) hlow
    -- Step 1: Entropic Uncertainty Relation on `τ_ur`.
    let q : TL17Param m k ≃ TL17Param m k :=
      { toFun := fun p => (fun i => !p.1 i, p.2)
        invFun := fun p => (fun i => !p.1 i, p.2)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }
    let τ_ur : TL17Param m k → HermitianMat (Bits m × (E × Bits m)) ℂ := fun p =>
      invC • postMeas (τ₀.reindex (splitRearrange E p.2.2.1))
          (bb84Kraus p.2.1 p.2.2.2 ⊗ₖ bb84Kraus p.2.1 p.2.2.2)
    let F_ur : TL17Param m k → Bits m → Matrix (Bits m) (Bits m) ℂ := fun p x => bb84Kraus p.1 x
    let σ_ur : TL17Param m k → Bits m → HermitianMat (E × Bits m) ℂ := fun p x_key =>
      ((τ_ur p).conj (F_ur p x_key ⊗ₖ (1 : Matrix (E × Bits m) (E × Bits m) ℂ))).traceLeft
    have hτ_ur_nn : ∀ p, 0 ≤ τ_ur p := fun p =>
      smul_nonneg hinvC_nn (postMeas_nonneg ((reindex_nonneg_iff _).mpr hτ₀.1) _)
    have hσ_ur_tr_eq : ∀ p x_key,
        (σ_ur p x_key).trace =
          invC * ∑ y_key : Bits m,
            (measBlock τ₀ ((splitBits p.2.2.1).symm (p.1, p.2.1))
              ((splitBits p.2.2.1).symm (x_key, p.2.2.2))
              ((splitBits p.2.2.1).symm (y_key, p.2.2.2))).trace := fun p x_key => by
      have hblock : (σ_ur p x_key).traceRight =
          ∑ y_key : Bits m, invC • measBlock τ₀ ((splitBits p.2.2.1).symm (p.1, p.2.1))
            ((splitBits p.2.2.1).symm (x_key, p.2.2.2)) ((splitBits p.2.2.1).symm (y_key, p.2.2.2)) := by
        have hs : σ_ur p x_key = invC • postMeas (postMeas (τ₀.reindex (splitRearrange E p.2.2.1))
            (bb84Kraus p.2.1 p.2.2.2 ⊗ₖ bb84Kraus p.2.1 p.2.2.2)) (bb84Kraus p.1 x_key) := by
          simp only [σ_ur, τ_ur, F_ur, postMeas, conj_smul, HermitianMat.traceLeft_smul]
        rw [hs, HermitianMat.traceRight_smul, ← Finset.smul_sum]
        congr 1
        exact traceRight_postMeas_eq_sum_measBlock τ₀ p.2.2.1 p.1 p.2.1 x_key p.2.2.2
      rw [← HermitianMat.traceRight_trace (σ_ur p x_key), hblock, trace_finset_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => HermitianMat.trace_smul _ _
    have hτ_ur_tr_eq : (cq τ_ur).trace =
        ∑ θ : Bits (m + k), ∑ π : TestChoice m k, invC *
          ∑ x_key : Bits m, ∑ x_test : Bits k, ∑ y_key : Bits m,
            (measBlock τ₀ θ ((splitBits π).symm (x_key, x_test)) ((splitBits π).symm (y_key, x_test))).trace := by
      have h1 : (cq τ_ur).trace = ∑ p : TL17Param m k, ∑ x_key : Bits m, (σ_ur p x_key).trace := by
        rw [trace_cq]
        refine Finset.sum_congr rfl fun p _ => (sum_trace_postMeas (τ_ur p) (F_ur p) (bb84Kraus_sum_one p.1)).symm
      rw [h1, ← (equivTL17Param m k).symm.sum_comp]
      simp only [Fintype.sum_prod_type, equivTL17Param, Equiv.coe_fn_symm_mk]
      refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun π _ => ?_
      simp_rw [hσ_ur_tr_eq, Prod.mk.eta, Equiv.symm_apply_apply, ← Finset.mul_sum]
      congr 1; exact Finset.sum_comm
    have hpass_le_test : (cq σ_pass).trace ≤ (cq τ_ur).trace := by
      rw [htr_σpass_eq, hτ_ur_tr_eq]
      refine Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun π _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x_key _ => Finset.sum_le_sum fun x_test _ =>
          Finset.sum_le_sum fun y_key _ => ?_) hinvC_nn
      split_ifs
      · exact le_rfl
      · exact HermitianMat.trace_nonneg (measBlock_nonneg hτ₀.1 _ _ _)
    have htest_le_w : (cq τ_ur).trace ≤ w := by
      rw [hτ_ur_tr_eq]
      exact measBlock_avg_test_le τ₀ hτ₀.1
    have hτ_ur_sub : SubNormalized (cq τ_ur) := ⟨cq_nonneg hτ_ur_nn, htest_le_w.trans hw1⟩
    have hε_lt_test : ε < √(cq τ_ur).trace :=
      lt_of_lt_of_le hε_lt_pass (Real.sqrt_le_sqrt hpass_le_test)
    have hUR := hQI.uncertainty τ_ur q F_ur ((2 : ℝ) ^ m)⁻¹ ε hτ_ur_sub hε0 hε_lt_test
      (fun _ => rfl) (fun p => bb84Kraus_sum_one p.1) (by positivity)
      (fun p x z => bb84_overlap_le p.1 x z)
    rw [one_div, inv_inv, Real.log_pow] at hUR
    -- Steps 2+3: Max-entropy upper bound from `tl17_hmax_le`.
    have hHmax_ur : HmaxSmooth ε (cq fun x => cq fun p => (σ_ur p x).traceLeft) ≤
        ((m * Real.binEntropy ν : ℝ) : EReal) :=
      tl17_hmax_le hQI hSamp τ₀ hτ₀ hν0 hν1 hε0 (by rw [hε_sq, hεpe_sq]) hε_lt_test
    -- Step 4: Lower bound on `HminSmooth ε` of `σ_ur`.
    have hHmin_ur : ((m * Real.log 2 - m * Real.binEntropy ν : ℝ) : EReal) ≤
        HminSmooth ε (cq fun x => cq fun p => (σ_ur p x).traceRight) := by
      have hcomb := hUR.trans (add_le_add le_rfl hHmax_ur)
      have hsub := add_le_add hcomb (le_refl ((-(m * Real.binEntropy ν) : ℝ) : EReal))
      rw [← EReal.coe_add, add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at hsub
      simpa [sub_eq_add_neg] using hsub
    -- Step 5: Restrict to `g x_key = g y_key` and apply `ChainRule` for `tag`.
    let ρ_xy : Bits m × Bits m → HermitianMat (Unit × (TL17Param m k × E)) ℂ := fun ⟨x_key, y_key⟩ =>
      (1 : HermitianMat Unit ℂ) ⊗ₖ cq fun p =>
        invC • measBlock τ₀ ((splitBits p.2.2.1).symm (p.1, p.2.1))
          ((splitBits p.2.2.1).symm (x_key, p.2.2.2)) ((splitBits p.2.2.1).symm (y_key, p.2.2.2))
    let Ω_tag : Bits m × Bits m → Prop := fun ⟨x_key, y_key⟩ => g x_key = g y_key
    have hρ_xy_sum : ∀ x_key,
        (∑ y_key : Bits m, ρ_xy (x_key, y_key)) =
          (1 : HermitianMat Unit ℂ) ⊗ₖ cq fun p => (σ_ur p x_key).traceRight := fun x_key => by
      have hblock : ∀ p : TL17Param m k, (σ_ur p x_key).traceRight =
          ∑ y_key : Bits m, invC • measBlock τ₀ ((splitBits p.2.2.1).symm (p.1, p.2.1))
            ((splitBits p.2.2.1).symm (x_key, p.2.2.2)) ((splitBits p.2.2.1).symm (y_key, p.2.2.2)) := fun p => by
        have hs : σ_ur p x_key = invC • postMeas (postMeas (τ₀.reindex (splitRearrange E p.2.2.1))
            (bb84Kraus p.2.1 p.2.2.2 ⊗ₖ bb84Kraus p.2.1 p.2.2.2)) (bb84Kraus p.1 x_key) := by
          simp only [σ_ur, τ_ur, F_ur, postMeas, conj_smul, HermitianMat.traceLeft_smul]
        rw [hs, HermitianMat.traceRight_smul, ← Finset.smul_sum]
        congr 1
        exact traceRight_postMeas_eq_sum_measBlock τ₀ p.2.2.1 p.1 p.2.1 x_key p.2.2.2
      rw [HermitianMat.ext_iff]; ext ⟨⟨⟩, p, e⟩ ⟨⟨⟩, p', e'⟩
      simp only [ρ_xy, hblock, HermitianMat.mat_finset_sum, Matrix.sum_apply,
        HermitianMat.kronecker_mat, HermitianMat.mat_one, Matrix.kroneckerMap_apply,
        Matrix.one_apply_eq, one_mul, cq, HermitianMat.diagonal_mat, Matrix.diagonal_apply,
        Pi.single_apply, Finset.mul_sum]
      exact Finset.sum_comm
    have hρ_xy_tr : (cq ρ_xy).trace = (cq τ_ur).trace := by
      have h1 : (cq ρ_xy).trace = ∑ x_key : Bits m, (∑ y_key : Bits m, ρ_xy (x_key, y_key)).trace := by
        rw [trace_cq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x_key _ => (trace_finset_sum _ _).symm
      rw [h1]
      simp_rw [hρ_xy_sum]
      simp only [HermitianMat.trace_kronecker, HermitianMat.trace_one, Fintype.card_unique,
        Nat.cast_one, one_mul, trace_cq, HermitianMat.traceRight_trace]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => sum_trace_postMeas (τ_ur p) (F_ur p) (bb84Kraus_sum_one p.1)
    have hρ_xy_sub : SubNormalized (cq ρ_xy) :=
      ⟨cq_nonneg fun ⟨x, y⟩ => kronecker_nonneg zero_le_one
        (cq_nonneg fun p => smul_nonneg hinvC_nn (measBlock_nonneg hτ₀.1 _ _ _)),
       by rw [hρ_xy_tr]; exact hτ_ur_sub.2⟩
    have hprob_tag : prob Ω_tag ρ_xy = (cq σ_pass).trace := by
      rw [htr_σpass_eq]
      simp only [prob]
      rw [Fintype.sum_prod_type]
      simp only [ρ_xy, Ω_tag, HermitianMat.trace_kronecker, HermitianMat.trace_one,
        Fintype.card_unique, Nat.cast_one, one_mul, trace_cq, HermitianMat.trace_smul]
      have hstep : ∀ x_key : Bits m,
          (∑ y_key : Bits m, if g x_key = g y_key then
            ∑ p : TL17Param m k, invC * (measBlock τ₀ ((splitBits p.2.2.1).symm (p.1, p.2.1))
              ((splitBits p.2.2.1).symm (x_key, p.2.2.2)) ((splitBits p.2.2.1).symm (y_key, p.2.2.2))).trace
          else 0) =
          ∑ p : TL17Param m k, invC * ∑ y_key : Bits m,
            if g x_key = g y_key then
              (measBlock τ₀ ((splitBits p.2.2.1).symm (p.1, p.2.1))
                ((splitBits p.2.2.1).symm (x_key, p.2.2.2)) ((splitBits p.2.2.1).symm (y_key, p.2.2.2))).trace
            else 0 := fun x_key => by
        have hi : ∀ y_key, (if g x_key = g y_key then
            ∑ p : TL17Param m k, invC * (measBlock τ₀ ((splitBits p.2.2.1).symm (p.1, p.2.1))
              ((splitBits p.2.2.1).symm (x_key, p.2.2.2)) ((splitBits p.2.2.1).symm (y_key, p.2.2.2))).trace
          else 0) =
            ∑ p : TL17Param m k, if g x_key = g y_key then
              invC * (measBlock τ₀ ((splitBits p.2.2.1).symm (p.1, p.2.1))
                ((splitBits p.2.2.1).symm (x_key, p.2.2.2)) ((splitBits p.2.2.1).symm (y_key, p.2.2.2))).trace
            else 0 := fun y_key => by split_ifs <;> simp
        simp_rw [hi]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y_key _ => by split_ifs <;> ring
      simp_rw [hstep]
      rw [Finset.sum_comm, ← (equivTL17Param m k).symm.sum_comp]
      simp only [Fintype.sum_prod_type, equivTL17Param, Equiv.coe_fn_symm_mk]
      refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x_key _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x_test _ => by simp only [Prod.mk.eta, Equiv.symm_apply_apply]
    have hRestr := (hQI.restriction ρ_xy Ω_tag ε hρ_xy_sub
      (by rwa [hprob_tag]) hε0 (by rwa [hprob_tag])).2
    let σ_untag : Bits m → HermitianMat (TL17Param m k × E) ℂ := fun x_key =>
      cq fun p => invC • ∑ y_key : Bits m,
        if g x_key = g y_key then
          measBlock τ₀ ((splitBits p.2.2.1).symm (p.1, p.2.1))
            ((splitBits p.2.2.1).symm (x_key, p.2.2.2)) ((splitBits p.2.2.1).symm (y_key, p.2.2.2))
        else 0
    have hRestr_lhs : ((cq fun x => ∑ y, ρ_xy (x, y)).reindex (Equiv.joinLeft (Bits m) Unit (TL17Param m k × E))).reindex
        (Equiv.prodCongr (Equiv.punitProd (Bits m)) (Equiv.refl (TL17Param m k × E))) =
        cq fun x => cq fun p => (σ_ur p x).traceRight := by
      simp_rw [hρ_xy_sum]
      apply HermitianMat.ext
      simp only [HermitianMat.mat_reindex, cq, HermitianMat.mat_finset_sum,
        HermitianMat.kronecker_mat, HermitianMat.diagonal_mat, HermitianMat.mat_one]
      ext ⟨x, p, e⟩ ⟨x', p', e'⟩
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.joinLeft, Matrix.sum_apply,
        Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Pi.single_apply]
    have hRestr_rhs : ((cq fun x => ∑ y, restrict Ω_tag ρ_xy (x, y)).reindex
        (Equiv.joinLeft (Bits m) Unit (TL17Param m k × E))).reindex
        (Equiv.prodCongr (Equiv.punitProd (Bits m)) (Equiv.refl (TL17Param m k × E))) =
        cq σ_untag := by
      apply HermitianMat.ext
      simp only [HermitianMat.mat_reindex, cq, HermitianMat.mat_finset_sum,
        HermitianMat.kronecker_mat, HermitianMat.diagonal_mat]
      ext ⟨x, p, e⟩ ⟨x', p', e'⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.joinLeft,
        Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.punitProd_symm_apply,
        Equiv.refl_symm, Equiv.refl_apply, Equiv.coe_fn_symm_mk, Matrix.sum_apply,
        Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Pi.single_apply, restrict, ρ_xy,
        σ_untag, Ω_tag]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      by_cases hx : x = x' ∧ x' = x₁
      · obtain ⟨rfl, rfl⟩ := hx
        simp only [ite_true, map_one, one_mul]
        have h1 : ∀ y : Bits m,
            ((if g x = g y then (1 : HermitianMat Unit ℂ) ⊗ₖ cq fun p₁ =>
                invC • measBlock τ₀ ((splitBits p₁.2.2.1).symm (p₁.1, p₁.2.1))
                  ((splitBits p₁.2.2.1).symm (x, p₁.2.2.2)) ((splitBits p₁.2.2.1).symm (y, p₁.2.2.2))
              else 0).mat ((), p, e) ((), p', e')) =
            ∑ p₁ : TL17Param m k, (if p = p' then (if p' = p₁ then (1 : ℂ) else 0) else 0) *
              ((invC : ℂ) * (if g x = g y then
                (measBlock τ₀ ((splitBits p₁.2.2.1).symm (p₁.1, p₁.2.1))
                  ((splitBits p₁.2.2.1).symm (x, p₁.2.2.2)) ((splitBits p₁.2.2.1).symm (y, p₁.2.2.2))).mat e e'
              else 0)) := fun y => by
          by_cases hgy : g x = g y
          · simp only [hgy, ite_true, cq, HermitianMat.kronecker_mat, HermitianMat.mat_one,
              HermitianMat.mat_finset_sum, HermitianMat.diagonal_mat, HermitianMat.mat_smul,
              Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.sum_apply,
              Matrix.diagonal_apply, Pi.single_apply, Matrix.smul_apply, Complex.real_smul]
            refine Finset.sum_congr rfl fun p₁ _ => ?_
            by_cases hp : p = p'
            · subst hp; by_cases hp1 : p = p₁ <;> simp [hp1]
            · simp [hp]
          · simp only [hgy, ite_false, HermitianMat.mat_zero, Matrix.zero_apply, mul_zero,
              Finset.sum_const_zero]
        simp_rw [h1]
        rw [Finset.sum_comm]
        simp only [cq, HermitianMat.mat_finset_sum, HermitianMat.kronecker_mat,
          HermitianMat.diagonal_mat, HermitianMat.mat_smul, Matrix.sum_apply,
          Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Pi.single_apply, Matrix.smul_apply,
          Complex.real_smul]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        by_cases hp : p = p'
        · subst hp
          by_cases hp1 : p = p₁
          · subst hp1
            simp only [ite_true, map_one, one_mul]
            congr 1
            refine Finset.sum_congr rfl fun y _ => by
              by_cases hgy : g x = g y <;> simp [hgy]
          · simp [hp1]
        · simp [hp]
      · have h0 : (if x = x' then (RCLike.ofReal (K := ℂ) (if x = x₁ then (1 : ℝ) else 0)) else 0) = 0 := by
          by_cases h1 : x = x'
          · subst h1; have : x ≠ x₁ := fun h => hx ⟨rfl, h⟩; simp [this]
          · simp [h1]
        rw [h0, zero_mul, zero_mul]
    have hHmin_untag : ((m * Real.log 2 - m * Real.binEntropy ν : ℝ) : EReal) ≤
        HminSmooth ε (cq σ_untag) := by
      refine hHmin_ur.trans ?_
      rw [← hRestr_lhs, ← hRestr_rhs, HminSmooth_reindex_prod, HminSmooth_reindex_prod]
      exact hRestr
    let ρ_tag : T_tag → HermitianMat (Bits m × (TL17Param m k × E)) ℂ := fun tag =>
      cq fun x_key => if g x_key = tag then σ_untag x_key else 0
    have hρ_tag_sum : ∑ tag : T_tag, ρ_tag tag = cq σ_untag := by
      rw [HermitianMat.ext_iff]; ext ⟨x, pe⟩ ⟨x', pe'⟩
      simp only [ρ_tag, cq, HermitianMat.mat_finset_sum, Matrix.sum_apply,
        HermitianMat.kronecker_mat, HermitianMat.diagonal_mat, Matrix.kroneckerMap_apply,
        Matrix.diagonal_apply, Pi.single_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_eq_single (g x₁) (fun tag _ htag => by
        simp [Ne.symm htag]) (by simp)]
      simp
    have hρ_tag_tr : (cq ρ_tag).trace = (cq σ_pass).trace := by
      rw [trace_cq, ← trace_finset_sum, hρ_tag_sum, ← hRestr_rhs, HermitianMat.trace_reindex,
        HermitianMat.trace_reindex, trace_cq]
      simp only [trace_finset_sum]
      rw [← hprob_tag]
      simp only [prob, restrict, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        split_ifs <;> simp [HermitianMat.trace_zero]
    have hρ_tag_sub : SubNormalized (cq ρ_tag) :=
      ⟨cq_nonneg fun tag => cq_nonneg fun x => by
        split_ifs
        · exact cq_nonneg fun p => smul_nonneg hinvC_nn (Finset.sum_nonneg fun y _ => by
            split_ifs
            · exact measBlock_nonneg hτ₀.1 _ _ _
            · exact le_rfl)
        · exact le_rfl,
       by rw [hρ_tag_tr]; exact hσ_sub.2⟩
    have hChain := hQI.chainRule ρ_tag ε hρ_tag_sub hε0 (by rwa [hρ_tag_tr])
    rw [hρ_tag_sum] at hChain
    let ePE : (TL17Param m k × E) ≃ (Bits (m + k) × (TestChoice m k × (Bits k × E))) :=
      (Equiv.prodCongr (equivTL17Param m k) (Equiv.refl E)).trans
        ((Equiv.prodAssoc _ _ _).trans
          (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _)))
    let eD : (T_tag × (TL17Param m k × E)) ≃ TL17Pub m k T_tag E :=
      Equiv.prodCongr (Equiv.refl T_tag) ePE
    have htag_eq_pass : ((cq ρ_tag).reindex (Equiv.behind T_tag (Bits m) (TL17Param m k × E))).reindex
        (Equiv.prodCongr (Equiv.refl (Bits m)) eD) = cq σ_pass := by
      rw [behind_cq, cq_reindex_right]
      congr 1; funext x_key
      rw [cq_reindex_right]
      congr 1; funext tag
      apply HermitianMat.ext
      rw [HermitianMat.mat_reindex]
      ext ⟨θ, π, xt, e⟩ ⟨θ', π', xt', e'⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, ePE, Equiv.symm_trans,
        Equiv.trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
        Equiv.prodAssoc_symm_apply, Equiv.refl_symm, Equiv.refl_apply, equivTL17Param,
        Equiv.coe_fn_symm_mk]
      by_cases hgx : g x_key = tag
      · simp only [hgx, ite_true, σ_untag, cq, HermitianMat.mat_finset_sum, Matrix.sum_apply,
          HermitianMat.kronecker_mat, HermitianMat.diagonal_mat, Matrix.kroneckerMap_apply,
          Matrix.diagonal_apply, Pi.single_apply, HermitianMat.mat_smul, Matrix.smul_apply,
          Complex.real_smul]
        by_cases hθ : θ = θ' <;> by_cases hπ : π = π' <;> by_cases hxt : xt = xt'
        · subst hθ hπ hxt
          rw [Finset.sum_eq_single ((splitBits π θ).1, (splitBits π θ).2, π, xt)
            (fun p _ hp => by simp [Ne.symm hp]) (by simp)]
          rw [Finset.sum_eq_single θ (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
          rw [Finset.sum_eq_single π (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
          rw [Finset.sum_eq_single xt (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
          simp only [ite_true, map_one, one_mul, true_and, Prod.mk.eta,
            Equiv.symm_apply_apply]
          congr 1
          refine Finset.sum_congr rfl fun y_key _ => ?_
          by_cases hgy : g y_key = tag
          · simp [hgy]
          · simp [hgy, Ne.symm hgy]
        all_goals
          have hneP : ((splitBits π θ).1, (splitBits π θ).2, π, xt) ≠
              ((splitBits π' θ').1, (splitBits π' θ').2, π', xt') := by
            intro h
            have h0 : (splitBits π θ).1 = (splitBits π' θ').1 := congrArg (fun p : TL17Param m k => p.1) h
            have h1 : (splitBits π θ).2 = (splitBits π' θ').2 := congrArg (fun p : TL17Param m k => p.2.1) h
            have hπeq : π = π' := congrArg (fun p : TL17Param m k => p.2.2.1) h
            have hxteq : xt = xt' := congrArg (fun p : TL17Param m k => p.2.2.2) h
            subst hπeq
            have hθeq : θ = θ' := by
              apply (splitBits π).injective
              exact Prod.ext h0 h1
            first | exact hθ hθeq | exact hπ rfl | exact hxt hxteq
          simp only [hneP, ite_false, zero_mul, Finset.sum_const_zero]
          symm
          refine Finset.sum_eq_zero fun a _ => ?_
          by_cases ha : θ = θ'
          · subst ha
            by_cases hb : π = π'
            · subst hb
              have hxt' : xt ≠ xt' := fun h => by subst h; exact hneP rfl
              refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ =>
                mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ => by simp [hxt']))
            · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => by simp [hb])
          · simp [ha]
      · simp only [hgx, ite_false, false_and, HermitianMat.mat_zero, Matrix.zero_apply,
          Finset.sum_const_zero, smul_zero, cq, HermitianMat.mat_finset_sum, Matrix.sum_apply,
          HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply, mul_zero]
    -- Step 6: Apply `LeftoverHash`.
    set h_ent : ℝ := m * Real.log 2 - m * Real.binEntropy ν - Real.log (Fintype.card T_tag)
    have hh_le : (h_ent : EReal) ≤ HminSmooth ε (cq σ_pass) := by
      rw [← htag_eq_pass, HminSmooth_reindex_prod]
      refine le_trans ?_ hChain
      rw [EReal.coe_sub]
      exact EReal.sub_le_sub hHmin_untag le_rfl
    have hLHL := hQI.leftoverHash σ_pass f ε h_ent hσ_sub hε0 hε_lt_pass hf hh_le
    refine hLHL.trans (le_of_eq ?_)
    congr 1
    · congr 2
      have hcard_pos : (0 : ℝ) < Fintype.card T_tag := by positivity
      have hexp : Real.exp (-h_ent) =
          Fintype.card T_tag * Real.exp (-(m * Real.log 2 - m * Real.binEntropy ν)) := by
        have : -h_ent = Real.log (Fintype.card T_tag) + -(m * Real.log 2 - m * Real.binEntropy ν) := by
          dsimp only [h_ent]; ring
        rw [this, Real.exp_add, Real.exp_log hcard_pos]
      rw [hexp]; ring
    · ring

end SingleShot

end ACQuantum
