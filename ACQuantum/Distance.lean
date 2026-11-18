/-
# What a distinguisher can see of a difference of states

A security error is a distance between worlds that no distinguisher can exceed; quantumly, the tool is the trace
norm. Its two facts used here:

* **channels contract it** (`traceNorm_map_le`): whatever is done to two states after they differ, they differ
  no more;
* **a verdict sees at most half of it** (`abs_re_sub_le`, Helstrom for one outcome; `QSys.abs_prob_comp_sub_le`
  in the model).

physlib has the trace norm (`Matrix.traceNorm`) but neither fact.
-/
import ACQuantum.Uniform
import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

open HermitianMat
open scoped ComplexOrder

noncomputable section

namespace ACQuantum

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The trace norm of a Hermitian matrix: the trace of its positive part plus that of its negative part. -/
theorem traceNorm_eq_posPart_add_negPart (A : HermitianMat X ℂ) :
    A.mat.traceNorm = A⁺.trace + A⁻.trace := by
  rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues A.H, posPart_eq_cfc_max, negPart_eq_cfc_min,
    trace_cfc_eq, trace_cfc_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total 0 (A.H.eigenvalues i) with h | h
  · simp only [h, sup_of_le_left, neg_nonpos, sup_of_le_right, add_zero]
    exact abs_of_nonneg h
  · simp only [h, sup_of_le_right, Left.nonneg_neg_iff, sup_of_le_left, zero_add]
    exact abs_of_nonpos h

omit [DecidableEq X] in
/-- A positive matrix's trace norm is its trace. -/
theorem traceNorm_of_nonneg {A : HermitianMat X ℂ} (hA : 0 ≤ A) : A.mat.traceNorm = A.trace := by
  have := Matrix.PosSemidef.traceNorm_eq_trace (zero_le_iff.mp hA)
  rw [trace_eq_re_trace, ← this, RCLike.ofReal_re]

/-- **Channels contract the trace norm** of a Hermitian matrix. -/
theorem traceNorm_map_le (Λ : CPTPMap X Y) (A : HermitianMat X ℂ) :
    (Λ.toHPMap A).mat.traceNorm ≤ A.mat.traceNorm := by
  have hpos : ∀ B : HermitianMat X ℂ, 0 ≤ B → (Λ.toHPMap B).mat.traceNorm = B.trace := by
    intro B hB
    have h0 : 0 ≤ Λ.toHPMap B := Λ.toPTPMap.pos_Hermitian hB
    rw [traceNorm_of_nonneg h0, trace_eq_re_trace, trace_eq_re_trace]
    exact congrArg Complex.re (Λ.TP B.mat)
  calc (Λ.toHPMap A).mat.traceNorm
      = ((Λ.toHPMap A⁺).mat + -(Λ.toHPMap A⁻).mat).traceNorm := by
        rw [← sub_eq_add_neg, ← mat_sub, ← map_sub, HermitianMat.posPart_add_negPart]
    _ ≤ (Λ.toHPMap A⁺).mat.traceNorm + (Λ.toHPMap A⁻).mat.traceNorm := by
        refine (Matrix.traceNorm_add_le _ _).trans ?_
        rw [Matrix.traceNorm_neg]
    _ = A.mat.traceNorm := by
        rw [hpos _ (HermitianMat.posPart_nonneg A), hpos _ (HermitianMat.negPart_nonneg A),
          traceNorm_eq_posPart_add_negPart]

/-- **Helstrom, for one outcome**: two states' probabilities of an outcome `y` differ by at most half the trace
norm of their difference. -/
theorem abs_re_sub_le (ρ σ : MState X) (y : X) :
    |(ρ.m y y).re - (σ.m y y).re| ≤ (1 / 2) * (ρ.m - σ.m).traceNorm := by
  set Δ := ρ.m - σ.m
  have htr : ∑ z, Δ z z = 0 := by
    have h : (ρ.m - σ.m).trace = 0 := by rw [Matrix.trace_sub, ρ.tr', σ.tr', sub_self]
    simpa [Δ, Matrix.trace] using h
  have key : ∀ s : ℝ, s = 1 ∨ s = -1 → s * (2 * (Δ y y).re) ≤ Δ.traceNorm := by
    rintro s hs
    let d : X → ℂ := fun z => if z = y then s else -s
    have hu : Matrix.diagonal d ∈ Matrix.unitaryGroup X ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with z
      rcases hs with rfl | rfl <;> by_cases hz : z = y <;> simp [d, hz]
    have hle := (Matrix.traceNorm_eq_max_re_tr_U Δ).2 ⟨⟨Matrix.diagonal d, by convert hu⟩, rfl⟩
    refine le_trans (le_of_eq ?_) hle
    have : ∑ z, d z * Δ z z = s * (2 * Δ y y) - s * ∑ z, Δ z z := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ y),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ y), Finset.sum_congr rfl
          (g := fun z => -(s * Δ z z)) fun z hz => by simp [d, Finset.ne_of_mem_erase hz]]
      simp [d, Finset.sum_neg_distrib]; ring
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, this, htr, mul_zero, sub_zero]
    simp [Complex.mul_re]
  have h1 := key 1 (Or.inl rfl)
  have h2 := key (-1) (Or.inr rfl)
  have : (ρ.m y y).re - (σ.m y y).re = (Δ y y).re := by simp [Δ]
  rw [this, abs_le]
  constructor <;> linarith

/-! ## In the quantum model -/

namespace QSys

open CategoryTheory MonoidalCategory

/-- The state a preparation `𝟙 ⟶ X` makes. -/
abbrev stateOf {X : QSys} (p : 𝟙_ QSys ⟶ X) : MState X :=
  DFunLike.coe (F := CPTPMap (𝟙_ QSys) X ℂ) p default

theorem stateOf_comp {X Y : QSys} (p : 𝟙_ QSys ⟶ X) (f : X ⟶ Y) :
    stateOf (p ≫ f) = DFunLike.coe (F := CPTPMap X Y ℂ) f (stateOf p) :=
  CPTPMap.compose_eq _

/-- A preparation followed by a map, read on matrices. -/
theorem stateOf_m_comp {X Y : QSys} (p : 𝟙_ QSys ⟶ X) (f : X ⟶ Y) : (stateOf (p ≫ f)).m = mm f (stateOf p).m := by
  rw [stateOf_comp, CPTPMap.mat_coe_eq_apply_mat]

/-- A preparation's state is its map applied to the trivial state. -/
theorem stateOf_m_eq {X : QSys} (p : 𝟙_ QSys ⟶ X) : (stateOf p).m = mm p (stateOf (𝟙 (𝟙_ QSys))).m := by
  rw [← stateOf_m_comp, Category.id_comp]

open scoped Kronecker in
/-- **A register prepared in front**, on matrices: `|v⟩⟨v| ⊗ M`. -/
theorem mm_point_whiskerRight {V : Type} [Finite V] [Nonempty V] (v : V) {R : QSys} (M : Matrix R R ℂ) :
    mm (AC.Register.point v ▷ R) (mm (λ_ R).inv M) =
      (Matrix.single v v 1 : Matrix (AC.reg QSys V) (AC.reg QSys V) ℂ) ⊗ₖ M := by
  have e : MatrixMap.submatrix ℂ (Equiv.punitProd R) M = (1 : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) ⊗ₖ M := by
    ext ⟨u, i⟩ ⟨u', j⟩
    simp [Matrix.kroneckerMap_apply]
  simp only [mm_leftUnitor_inv, mm_whiskerRight, e, register_point]
  rw [MatrixMap.kron_map_of_kron_state]
  erw [prepare_map]
  rfl

/-- **A verdict tells two preparations apart at most by half their trace distance**, whatever channel it
applies first. -/
theorem abs_prob_comp_sub_le {X : QSys} (p q : 𝟙_ QSys ⟶ X) (f : X ⟶ AC.reg QSys Bool) :
    |AC.Accept.prob (p ≫ f) - AC.Accept.prob (q ≫ f)| ≤
      (1 / 2) * ((stateOf p).m - (stateOf q).m).traceNorm := by
  refine (abs_re_sub_le (stateOf (p ≫ f)) (stateOf (q ≫ f)) true).trans ?_
  gcongr
  rw [stateOf_comp, stateOf_comp]
  set g : CPTPMap X (AC.reg QSys Bool) ℂ := f
  have e : (g (stateOf p)).m - (g (stateOf q)).m = (g.toHPMap ((stateOf p).M - (stateOf q).M)).mat := by
    rw [map_sub, mat_sub]; rfl
  rw [e, show (stateOf p).m - (stateOf q).m = ((stateOf p).M - (stateOf q).M).mat from (mat_sub _ _).symm]
  exact traceNorm_map_le g _

/-- Channels contract the trace norm, read through the matrix map. -/
theorem traceNorm_mm_le {X Y : QSys} (f : X ⟶ Y) {M : Matrix X X ℂ} (hM : M.IsHermitian) :
    (mm f M).traceNorm ≤ M.traceNorm :=
  traceNorm_map_le (f : CPTPMap X Y ℂ) ⟨M, hM⟩

end QSys

end ACQuantum
