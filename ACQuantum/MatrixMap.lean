/-
# Matrix maps: what the coherence of channels comes down to

Every structural channel of QuantumInfo — associator, unitors, swap — is a relabelling of
indices (`MatrixMap.submatrix`), and the tensor of two channels is `MatrixMap.kron`. So every law
of the monoidal structure is an equation between linear maps on matrices, and a linear map on
matrices is fixed by what it does to the matrix units `single i j 1`. On a matrix unit of a product
index, which is a Kronecker product of matrix units, `kron` acts factorwise
(`kron_map_of_kron_state`), and a relabelling permutes the factors. The lemmas here are those
factorwise computations, done once.
-/
import QuantumInfo.Channels.CPTP

open Matrix Kronecker MatrixMap

namespace ACQuantum

variable {A B C D E F : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
  [Fintype F] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]
  [DecidableEq F]

omit [Fintype B] [DecidableEq B] in
/-- A matrix map is determined by the matrix units. -/
theorem mm_ext {f g : MatrixMap A B ℂ} (h : ∀ i j, f (single i j 1) = g (single i j 1)) :
    f = g :=
  (Matrix.stdBasis ℂ A A).ext fun ij => by
    rw [Matrix.stdBasis_eq_single]; exact h ij.1 ij.2

omit [Fintype A] [Fintype C] in
/-- A matrix unit of a product index is a Kronecker product of matrix units. -/
theorem single_pair (a a' : A) (c c' : C) :
    single (a, c) (a', c') (1 : ℂ) = single a a' 1 ⊗ₖ single c c' 1 := by
  rw [single_kronecker_single, one_mul]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
@[simp] theorem submatrix_mm_apply (f : B → A) (X : Matrix A A ℂ) :
    MatrixMap.submatrix ℂ f X = X.submatrix f f := rfl

omit [DecidableEq D] [DecidableEq E] [DecidableEq F] in
/-- **Associator naturality**, for matrix maps. -/
theorem kron_assoc_natural (M₁ : MatrixMap A D ℂ) (M₂ : MatrixMap B E ℂ) (M₃ : MatrixMap C F ℂ) :
    MatrixMap.submatrix ℂ (Equiv.prodAssoc D E F).symm ∘ₗ ((M₁ ⊗ₖₘ M₂) ⊗ₖₘ M₃) =
      (M₁ ⊗ₖₘ (M₂ ⊗ₖₘ M₃)) ∘ₗ MatrixMap.submatrix ℂ (Equiv.prodAssoc A B C).symm := by
  refine mm_ext fun i j => ?_
  obtain ⟨⟨a, b⟩, c⟩ := i
  obtain ⟨⟨a', b'⟩, c'⟩ := j
  simp only [LinearMap.comp_apply, single_pair, kron_map_of_kron_state, submatrix_mm_apply,
    kronecker_assoc']

omit [DecidableEq B] in
/-- **Left unitor naturality**, for matrix maps. -/
theorem kron_leftUnitor_natural (M : MatrixMap A B ℂ) :
    MatrixMap.submatrix ℂ (Equiv.punitProd B).symm ∘ₗ (MatrixMap.id PUnit ℂ ⊗ₖₘ M) =
      M ∘ₗ MatrixMap.submatrix ℂ (Equiv.punitProd A).symm := by
  refine mm_ext fun i j => ?_
  obtain ⟨u, a⟩ := i
  obtain ⟨u', a'⟩ := j
  simp only [LinearMap.comp_apply, submatrix_mm_apply, submatrix_single_equiv]
  rw [single_pair, kron_map_of_kron_state]
  ext x y
  simp [kroneckerMap_apply]

omit [DecidableEq B] in
/-- **Right unitor naturality**, for matrix maps. -/
theorem kron_rightUnitor_natural (M : MatrixMap A B ℂ) :
    MatrixMap.submatrix ℂ (Equiv.prodPUnit B).symm ∘ₗ (M ⊗ₖₘ MatrixMap.id PUnit ℂ) =
      M ∘ₗ MatrixMap.submatrix ℂ (Equiv.prodPUnit A).symm := by
  refine mm_ext fun i j => ?_
  obtain ⟨a, u⟩ := i
  obtain ⟨a', u'⟩ := j
  simp only [LinearMap.comp_apply, submatrix_mm_apply, submatrix_single_equiv]
  rw [single_pair, kron_map_of_kron_state]
  ext x y
  simp [kroneckerMap_apply]

omit [DecidableEq C] [DecidableEq D] in
/-- **Swap naturality**, for matrix maps. -/
theorem kron_swap_natural (M₁ : MatrixMap A C ℂ) (M₂ : MatrixMap B D ℂ) :
    MatrixMap.submatrix ℂ (Equiv.prodComm C D).symm ∘ₗ (M₁ ⊗ₖₘ M₂) =
      (M₂ ⊗ₖₘ M₁) ∘ₗ MatrixMap.submatrix ℂ (Equiv.prodComm A B).symm := by
  refine mm_ext fun i j => ?_
  obtain ⟨a, b⟩ := i
  obtain ⟨a', b'⟩ := j
  simp only [LinearMap.comp_apply, submatrix_mm_apply, submatrix_single_equiv]
  rw [single_pair, kron_map_of_kron_state]
  ext x y
  simp [kroneckerMap_apply, mul_comm, single_pair, kron_map_of_kron_state]

end ACQuantum
