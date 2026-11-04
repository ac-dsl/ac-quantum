/-
# n qubits: BB84's bricks

`Qubits n` is the register for `n` bits; `hads θ` is a Hadamard on each qubit `i` with `θ i`; a
qubit string is prepared in the bases `θ` with `prepBB84` and measured in them with `measBB84`. The
outcome of a measurement is left in the register (a map into a register is a measurement for ac-lang).
-/
import ACQuantum.Qubit

open CategoryTheory MonoidalCategory Matrix

noncomputable section

namespace ACQuantum.BB84

open ACQuantum

/-- `n` bits. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- `n` qubits: the register for `n` bits. -/
abbrev Qubits (n : ℕ) : QSys := AC.reg QSys (Bits n)

/-- `n` qubits, all `|0⟩`: what an empty wire holds. -/
def vacuum (n : ℕ) : 𝟙_ QSys ⟶ Qubits n := AC.Register.point (fun _ => false)

/-! ## The basis change, as a matrix -/

/-- The Hadamard on a qubit labelled by `Bool`: `(1/√2) [[1, 1], [1, -1]]`. -/
def hm : Matrix Bool Bool ℂ := fun a b => ((Real.sqrt 2)⁻¹ : ℝ) * (if a && b then -1 else 1)

/-- The basis change of one qubit: the Hadamard in the diagonal basis, nothing in the computational. -/
def bmat (θ : Bool) : Matrix Bool Bool ℂ := if θ then hm else 1

theorem hm_mul_conjTranspose : hm * hmᴴ = 1 := by
  have h2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext a b
  simp only [hm, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool, Matrix.one_apply,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  cases a <;> cases b <;> simp <;> linear_combination (2 : ℂ) * h2

theorem bmat_mul_conjTranspose (θ : Bool) : bmat θ * (bmat θ)ᴴ = 1 := by
  cases θ
  · simp [bmat]
  · exact hm_mul_conjTranspose

/-- The basis change of `n` qubits: qubit by qubit. -/
def bm {n : ℕ} (θ : Bits n) : Matrix (Bits n) (Bits n) ℂ := fun y x => ∏ i, bmat (θ i) (y i) (x i)

theorem bm_mul_conjTranspose_canon {n : ℕ} (θ : Bits n) : bm θ * (bm θ)ᴴ = 1 := by
  ext y y'
  have h : ∀ i, (∑ b, bmat (θ i) (y i) b * star (bmat (θ i) (y' i) b)) =
      (1 : Matrix Bool Bool ℂ) (y i) (y' i) := fun i => by
    rw [← bmat_mul_conjTranspose (θ i)]; simp [Matrix.mul_apply]
  have e : (bm θ * (bm θ)ᴴ) y y' = ∏ i, ∑ b, bmat (θ i) (y i) b * star (bmat (θ i) (y' i) b) := by
    rw [Finset.prod_univ_sum]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bm, star_prod, ← Finset.prod_mul_distrib]
    rfl
  rw [e]
  simp_rw [h, Matrix.one_apply]
  by_cases hy : y = y'
  · subst hy; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    rw [ite_eq_right_iff.mpr (fun h => absurd h hy)]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr (fun h => absurd h hi))

/-- The same, whatever the basis data of the register (a subsingleton). -/
theorem bm_mul_conjTranspose {n : ℕ} (θ : Bits n) [Fintype (Bits n)] [DecidableEq (Bits n)] :
    bm θ * (bm θ)ᴴ = 1 := by
  convert bm_mul_conjTranspose_canon θ using 2 <;> congr!

/-- The basis change, as a unitary on `n` qubits. -/
def bu {n : ℕ} (θ : Bits n) : 𝐔[Qubits n] :=
  ⟨bm θ, Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose]; exact @bm_mul_conjTranspose n θ (Qubits n).fintype (Qubits n).decEq)⟩

/-- **`hads θ`**: a Hadamard on each qubit `i` with `θ i`. -/
def hads {n : ℕ} (θ : Bits n) : Qubits n ⟶ Qubits n := CPTPMap.ofUnitary (bu θ)

/-! ## Preparing and measuring in a basis -/

/-- **Prepare** bit `x i` in basis `θ i`. -/
def prepBB84 {n : ℕ} (x θ : Bits n) : 𝟙_ QSys ⟶ Qubits n := AC.Register.point x ≫ hads θ

/-- **Measure** qubit `i` in basis `θ i`: change the basis back, then look. The outcome is a classical
value — the morphism lands in a register. -/
def measBB84 {n : ℕ} (θ : Bits n) : Qubits n ⟶ AC.reg QSys (Bits n) := hads θ

end ACQuantum.BB84

end
