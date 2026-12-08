/-
# n qubits: BB84's bricks

`Qubits n` is the register for `n` bits; `hads θ` is a Hadamard on each qubit `i` with `θ i`; a
qubit string is prepared in the bases `θ` with `prepBB84` and measured in them with `measBB84`. The
outcome of a measurement is left in the register (a map into a register is a measurement for ac-lang).
-/
import ACQuantum.Qubit

open CategoryTheory MonoidalCategory Matrix MatrixMap
open scoped Kronecker ComplexOrder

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

/-! ## Involution and honest measurement -/

theorem hm_conjTranspose : hmᴴ = hm := by
  ext a b; cases a <;> cases b <;> simp [hm, Matrix.conjTranspose_apply]

theorem bmat_conjTranspose (θ : Bool) : (bmat θ)ᴴ = bmat θ := by
  cases θ
  · simp [bmat]
  · exact hm_conjTranspose

theorem bm_conjTranspose {n : ℕ} (θ : Bits n) : (bm θ)ᴴ = bm θ := by
  ext a b
  simp only [Matrix.conjTranspose_apply, bm, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := congrFun (congrFun (bmat_conjTranspose (θ i)) (a i)) (b i)
  simpa [Matrix.conjTranspose_apply] using h

theorem bm_mul_self {n : ℕ} (θ : Bits n) [Fintype (Bits n)] [DecidableEq (Bits n)] :
    bm θ * bm θ = 1 := by
  conv_lhs => rhs; rw [← bm_conjTranspose θ]
  exact bm_mul_conjTranspose θ

theorem mm_hads {n : ℕ} (θ : Bits n) (M : Matrix (Qubits n) (Qubits n) ℂ) :
    QSys.mm (hads θ) M = (bu θ).val * M * (bu θ).valᴴ := rfl

/-- Applying `hads θ` twice is the identity. -/
theorem hads_comp_hads {n : ℕ} (θ : Bits n) : hads θ ≫ hads θ = 𝟙 (Qubits n) := by
  apply QSys.hom_ext
  change QSys.mm (hads θ ≫ hads θ) = QSys.mm (𝟙 (Qubits n))
  rw [QSys.mm_comp, QSys.mm_id]
  have hu : (bu θ).val * (bu θ).valᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (bu θ).2
  have hh : (bu θ).valᴴ = (bu θ).val := bm_conjTranspose θ
  have hmul : (bu θ).val * (bu θ).val = 1 :=
    calc (bu θ).val * (bu θ).val = (bu θ).val * (bu θ).valᴴ := by rw [hh]
    _ = 1 := hu
  refine LinearMap.ext fun M => ?_
  simp only [LinearMap.comp_apply, mm_hads, MatrixMap.id, LinearMap.id_apply]
  rw [hh, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul, Matrix.one_mul,
    Matrix.mul_assoc, hmul, Matrix.mul_one]

/-- **Honest measurement**: preparing `x` in basis `θ` and measuring in the same basis `θ` yields `x`
with probability 1. -/
theorem prepBB84_measBB84_honest {n : ℕ} (x θ : Bits n) :
    prepBB84 x θ ≫ measBB84 θ = AC.Register.point x := by
  rw [prepBB84, measBB84, Category.assoc, hads_comp_hads, Category.comp_id]

/-! ## `n`-qubit EPR state and measurement equivalence -/

/-- `|Φ⁺⟩^⊗n = 2^{-n/2} ∑_x |x⟩|x⟩`, as a column vector from `PUnit`. -/
def eprKet (n : ℕ) : Matrix (Qubits n ⊗ Qubits n : QSys) PUnit ℂ :=
  fun p _ => if p.1 = p.2 then (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) else 0

theorem card_bits_any (n : ℕ) [inst : Fintype (Bits n)] : @Fintype.card (Bits n) inst = 2 ^ n := by
  have h := Fintype.card_fun (α := Fin n) (β := Bool)
  simp only [Fintype.card_bool, Fintype.card_fin] at h
  exact (@Fintype.card_congr (Bits n) (Bits n) inst Pi.instFintype (Equiv.refl _)).trans h

/-- **The `n`-qubit EPR state** `|Φ⁺⟩⟨Φ⁺|^⊗n : 𝟙 ⟶ Qubits n ⊗ Qubits n`. -/
def eprN (n : ℕ) : 𝟙_ QSys ⟶ Qubits n ⊗ Qubits n where
  toLinearMap := MatrixMap.conj (eprKet n)
  cp := MatrixMap.conj_isCompletelyPositive _
  TP M := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hsq : (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) =
        (((2 : ℝ) ^ n)⁻¹ : ℝ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le]
    have hcard : (Fintype.card (Qubits n) : ℂ) = ((2 : ℝ) ^ n : ℝ) := by
      have hc : Fintype.card (Qubits n) = 2 ^ n := @card_bits_any n (Qubits n).fintype
      rw [hc]; push_cast; rfl
    change (eprKet n * M * (eprKet n)ᴴ).trace = M.trace
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, eprKet,
      Fintype.sum_unique, Complex.star_def, apply_ite star, star_zero, Complex.conj_ofReal]
    have hdef : (default : (𝟙_ QSys).carrier) = PUnit.unit := rfl
    simp only [hdef]
    have hprod : ∑ p : (Qubits n ⊗ Qubits n : QSys),
        (if p.1 = p.2 then (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) else 0) * M PUnit.unit PUnit.unit *
          (if p.1 = p.2 then (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) else 0) =
        ∑ a : Qubits n, ∑ b : Qubits n,
          (if a = b then (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) else 0) * M PUnit.unit PUnit.unit *
            (if a = b then (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) else 0) :=
      Fintype.sum_prod_type _
    rw [hprod]
    have hsum : ∑ a : Qubits n, ∑ b : Qubits n,
        (if a = b then (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) else 0) * M PUnit.unit PUnit.unit *
          (if a = b then (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) else 0) =
        ∑ _a : Qubits n, (((2 : ℝ) ^ n)⁻¹ : ℝ) * M PUnit.unit PUnit.unit := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba]) (by simp)]
      simp only [ite_true]
      rw [mul_right_comm, hsq]
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]

/-- Entrywise formula for the `n`-qubit EPR state. -/
theorem mm_eprN (n : ℕ) (M : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) (a b a' b' : Bits n) :
    QSys.mm (eprN n) M (a, b) (a', b') =
      if a = b ∧ a' = b' then (((2 : ℝ) ^ n)⁻¹ : ℝ) * M PUnit.unit PUnit.unit else 0 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsq : ((Real.sqrt ((2 : ℝ) ^ n) : ℂ))⁻¹ * ((Real.sqrt ((2 : ℝ) ^ n) : ℂ))⁻¹ =
      (((2 : ℝ) ^ n)⁻¹ : ℝ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, Complex.ofReal_inv]
  change (eprKet n * M * (eprKet n)ᴴ) (a, b) (a', b') = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, eprKet, Fintype.sum_unique,
    Complex.star_def, apply_ite star, star_zero, Complex.conj_ofReal]
  have hdef : (default : (𝟙_ QSys).carrier) = PUnit.unit := rfl
  simp only [hdef]
  by_cases h1 : a = b <;> by_cases h2 : a' = b' <;> simp [h1, h2]
  rw [mul_right_comm, hsq]
  push_cast; rfl

/-- Entrywise formula for `prepBB84 x θ`. -/
theorem mm_prepBB84 {n : ℕ} (x θ : Bits n) (M : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) (b b' : Bits n) :
    QSys.mm (prepBB84 x θ) M b b' = bm θ b x * M PUnit.unit PUnit.unit * star (bm θ b' x) := by
  rw [prepBB84, QSys.mm_comp, LinearMap.comp_apply, mm_hads]
  have hp : QSys.mm (AC.Register.point (C := QSys) x) M =
      @Matrix.single (Bits n) (Bits n) ℂ (Qubits n).decEq (Qubits n).decEq _ x x (M PUnit.unit PUnit.unit) :=
    @QSys.prepare_map (Bits n) (Qubits n).fintype (Qubits n).decEq x M
  rw [hp]
  simp only [bu, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
  let _ := (Qubits n).fintype
  have h1 : ∑ j : Bits n, (∑ j₁ : Bits n, bm θ b j₁ * if x = j₁ ∧ x = j then M PUnit.unit PUnit.unit else 0) *
      star (bm θ b' j) = bm θ b x * M PUnit.unit PUnit.unit * star (bm θ b' x) := by
    rw [Finset.sum_eq_single x (fun j _ hj => by simp [hj.symm]) (by simp)]
    simp only [and_true]
    rw [Finset.sum_eq_single x (fun j₁ _ hj₁ => by simp [hj₁.symm]) (by simp)]
    simp only [ite_true]
  convert h1

/-- **EPR measurement equivalence**: preparing `n` EPR pairs and measuring the first half in basis `θ`
produces a uniformly random outcome `x` together with `prepBB84 x θ` on the second half. -/
theorem eprN_meas_case {n : ℕ} (θ : Bits n) {D : QSys} (k : Bits n → (Qubits n ⟶ D)) :
    eprN n ≫ AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
      ((measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv) (fun x => (λ_ (Qubits n)).hom ≫ k x) =
    ACLang.sample (C := QSys) (Bits n) (fun x => prepBB84 x θ ≫ k x) := by
  apply QSys.hom_ext
  change QSys.mm _ = QSys.mm _
  refine mm_ext fun u v => ?_
  obtain ⟨⟩ := u
  obtain ⟨⟩ := v
  let M : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ := single PUnit.unit PUnit.unit 1
  have hM : M PUnit.unit PUnit.unit = 1 := by simp [M]
  have hlhs : QSys.mm (eprN n ≫ AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
      ((measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv) (fun x => (λ_ (Qubits n)).hom ≫ k x)) M =
      ∑ x : Qubits n, QSys.mm (k x) (QSys.mm (λ_ (Qubits n)).hom
        (QSys.select (L := 𝟙_ QSys) (R := Qubits n) x
          (QSys.mm (λ_ _).inv (QSys.mm (measBB84 θ ▷ Qubits n) (QSys.mm (eprN n) M))))) := by
    simp only [QSys.mm_comp, LinearMap.comp_apply, QSys.register_case, QSys.mm_case, QSys.caseMap,
      LinearMap.sum_apply]
    rfl
  have hrhs : QSys.mm (ACLang.sample (C := QSys) (Bits n) (fun x => prepBB84 x θ ≫ k x)) M =
      ∑ x : Qubits n, ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) • QSys.mm (k x) (QSys.mm (prepBB84 x θ) M) := by
    simp only [ACLang.sample, ACLang.sampleWith, QSys.mm_comp, LinearMap.comp_apply,
      QSys.register_case, QSys.mm_case, QSys.caseMap, LinearMap.sum_apply]
    refine Finset.sum_congr (by ext; simp) fun x _ => ?_
    have hpt : QSys.mm (λ_ (𝟙_ QSys)).hom
        (QSys.select (L := 𝟙_ QSys) (R := 𝟙_ QSys) x
          (QSys.mm (λ_ (AC.reg QSys (Bits n) ⊗ 𝟙_ QSys)).inv
            (QSys.mm ((ACLang.Uniform.unif (C := QSys) (X := Bits n)) ▷ 𝟙_ QSys)
              (QSys.mm (λ_ (𝟙_ QSys)).inv M)))) = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) • M := by
      have h1 : QSys.mm (λ_ (𝟙_ QSys)).inv M = (1 : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) ⊗ₖ M := by
        ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩; simp [M, kroneckerMap_apply]
      rw [QSys.mm_whiskerRight, h1, kron_map_of_kron_state]
      ext ⟨⟩ ⟨⟩
      simp only [QSys.mm_leftUnitor_hom, QSys.mm_leftUnitor_inv, QSys.select,
        MatrixMap.submatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply,
        Equiv.punitProd_apply, Equiv.punitProd_symm_apply, Matrix.smul_apply, smul_eq_mul,
        QSys.unif_eq, QSys.mm_unif, QSys.invCard, kroneckerMap_apply, MatrixMap.id,
        LinearMap.id_apply, M, Matrix.single_apply, Matrix.sum_apply]
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
      have h11 : (1 : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) PUnit.unit PUnit.unit = 1 := rfl
      simp only [ite_true, and_self, h11, mul_one]
      have hc : @Fintype.card (Bits n) (AC.reg QSys (Bits n)).fintype = 2 ^ n :=
        @card_bits_any n (AC.reg QSys (Bits n)).fintype
      exact (congrArg (fun k : ℕ => (((k : ℝ)⁻¹ : ℝ) : ℂ)) hc).trans (by push_cast; rfl)
    rw [hpt, map_smul, map_smul]
  rw [hlhs, hrhs]
  have hepr : QSys.mm (eprN n) M =
      ∑ a : Qubits n, ∑ a' : Qubits n,
        ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) •
          ((single a a' (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ
           (single a a' (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    rw [mm_eprN, hM, mul_one]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
      Matrix.single_apply]
    by_cases h1 : a = b
    · by_cases h2 : a' = b'
      · rw [h1, h2]
        rw [Finset.sum_eq_single b (fun c _ hc => by
          refine Finset.sum_eq_zero fun d _ => by simp [hc]) (by simp)]
        rw [Finset.sum_eq_single b' (fun d _ hd => by simp [hd]) (by simp)]
        simp
      · simp only [h1, h2, and_false, ite_false]
        refine (Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_).symm
        by_cases hda : d = a'
        · subst hda; simp [h2]
        · simp [hda]
    · simp only [h1, false_and, ite_false]
      refine (Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_).symm
      by_cases hca : c = a
      · subst hca; simp [h1]
      · simp [hca]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← map_smul]
  congr 1
  rw [hepr, QSys.mm_whiskerRight, map_sum]
  have hmap : ∀ a : Qubits n,
      (QSys.mm (measBB84 θ) ⊗ₖₘ MatrixMap.id (Qubits n) ℂ)
        (∑ a' : Qubits n, ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) •
          ((single a a' (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ
           (single a a' (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ))) =
      ∑ a' : Qubits n, ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) •
        (QSys.mm (measBB84 θ) (single a a' (1 : ℂ)) ⊗ₖ
         (single a a' (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)) := fun a => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [map_smul, kron_map_of_kron_state]
    rfl
  simp_rw [hmap]
  ext b b'
  have hbm_sym : ∀ u v, bm θ u v = bm θ v u := fun u v => by
    have h := congrFun (congrFun (bm_conjTranspose θ) u) v
    simp only [Matrix.conjTranspose_apply] at h
    have hreal : ∀ a c, star (bm θ a c) = bm θ a c := fun a c => by
      simp only [bm, star_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases θ i <;> cases a i <;> cases c i <;> simp [bmat, hm]
    rw [hreal] at h
    exact h.symm
  simp only [QSys.mm_leftUnitor_hom, QSys.mm_leftUnitor_inv, QSys.select, MatrixMap.submatrix,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply, Equiv.punitProd_apply,
    Equiv.punitProd_symm_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    kroneckerMap_apply, Matrix.single_apply, mm_prepBB84, hM, mul_one]
  rw [Finset.sum_eq_single b (fun c _ hc => by
    refine Finset.sum_eq_zero fun d _ => by simp [hc]) (by simp)]
  rw [Finset.sum_eq_single b' (fun d _ hd => by simp [hd]) (by simp)]
  simp only [ite_true, and_self, mul_one]
  congr 1
  rw [measBB84, mm_hads]
  simp only [bu, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single b' (fun c _ hc => by simp [hc.symm]) (by simp)]
  simp only [and_true, mul_ite, mul_one, mul_zero]
  have hsum_b : (∑ j : Qubits n, if b = j then bm θ x j else 0) = bm θ x b := by
    rw [Finset.sum_eq_single b (fun j _ hj => by simp [hj.symm]) (by simp)]
    simp
  exact congrArg₂ (· * star ·) (hsum_b.trans (hbm_sym x b)) (hbm_sym x b')

/-! ## BB84 POVM overlap bound (`c = 2^{-m}` for `UncertaintyRelation`) -/

/-- BB84 projective measurement operator for basis `θ` and outcome `x`: `|x⟩⟨x| · bm θ`. -/
def bb84Kraus {m : ℕ} (θ x : Bits m) : Matrix (Bits m) (Bits m) ℂ :=
  Matrix.diagonal (Pi.single x (1 : ℂ)) * bm θ

theorem bb84Kraus_sum_one {m : ℕ} (θ : Bits m) :
    ∑ x : Bits m, (bb84Kraus θ x)ᴴ * bb84Kraus θ x = 1 := by
  have h1 : ∀ x : Bits m, (bb84Kraus θ x)ᴴ * bb84Kraus θ x =
      (bm θ)ᴴ * Matrix.diagonal (Pi.single x (1 : ℂ)) * bm θ := fun x => by
    simp only [bb84Kraus, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc]; congr 1
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext y
    by_cases hy : y = x <;> simp [hy]
  simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsum : (∑ x : Bits m, Matrix.diagonal (Pi.single x (1 : ℂ))) = 1 := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply, Pi.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hsum, Matrix.mul_one, bm_conjTranspose, bm_mul_self]

/-- **BB84 overlap bound**: flipping all `m` bases (`q θ i = !(θ i)`) gives maximum overlap
`‖F (q θ) x (F θ z)ᴴ‖²_∞ ≤ 2^{-m}`, stated as the operator inequality `UncertaintyRelation` takes. -/
theorem bb84_overlap_le {m : ℕ} (θ x z : Bits m) :
    (1 : HermitianMat (Bits m) ℂ).conj (bb84Kraus (fun i => !(θ i)) x * (bb84Kraus θ z)ᴴ) ≤
      (((2 : ℝ) ^ m)⁻¹ : ℝ) • (1 : HermitianMat (Bits m) ℂ) := by
  set cval : ℂ := (bm (fun i => !(θ i)) * (bm θ)ᴴ) x z
  have hprod : bb84Kraus (fun i => !(θ i)) x * (bb84Kraus θ z)ᴴ = Matrix.single x z cval := by
    ext a b
    simp only [bb84Kraus, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
      Matrix.mul_apply, Matrix.diagonal_apply, Pi.single_apply, Matrix.single_apply, cval]
    by_cases ha : a = x
    · by_cases hb : b = z
      · rw [ha, hb]
        simp only [ite_true, true_and]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single x (fun d _ hd => by simp [hd.symm]) (by simp)]
        rw [Finset.sum_eq_single z (fun d _ hd => by simp [hd.symm]) (by simp)]
        simp
      · simp only [ha, Ne.symm hb, and_false, ite_false]
        refine Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d _ => ?_)
        by_cases hdb : d = b <;> simp [hdb, hb]
    · simp only [Ne.symm ha, false_and, ite_false]
      refine Finset.sum_eq_zero fun u _ => mul_eq_zero_of_left (Finset.sum_eq_zero fun d _ => ?_) _
      by_cases hda : a = d
      · subst hda; simp [ha]
      · simp [hda]
  have hnorm : ‖cval‖ ^ 2 = ((2 : ℝ) ^ m)⁻¹ := by
    have hfactor : cval = ∏ i : Fin m, (bmat (!(θ i)) * (bmat (θ i))ᴴ) (x i) (z i) := by
      simp only [cval, Matrix.mul_apply, Matrix.conjTranspose_apply, bm, star_prod]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.prod_mul_distrib]
    rw [hfactor, norm_prod, ← Finset.prod_pow]
    have hbit : ∀ i : Fin m, ‖(bmat (!(θ i)) * (bmat (θ i))ᴴ) (x i) (z i)‖ ^ 2 = (2 : ℝ)⁻¹ := by
      intro i
      have hmul : bmat (!(θ i)) * (bmat (θ i))ᴴ = hm := by
        cases θ i <;> simp [bmat, hm_conjTranspose]
      rw [hmul, hm]
      cases x i <;> cases z i <;>
        simp [Complex.norm_real, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp_rw [hbit, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [hprod, HermitianMat.le_iff]
  have hconj : ((1 : HermitianMat (Bits m) ℂ).conj (Matrix.single x z cval)).mat =
      Matrix.diagonal (Pi.single x (((2 : ℝ) ^ m)⁻¹ : ℂ)) := by
    ext a b
    simp only [HermitianMat.conj_apply_mat, HermitianMat.mat_one, Matrix.mul_one,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
      Matrix.diagonal_apply, Pi.single_apply]
    by_cases ha : a = x
    · by_cases hb : b = x
      · rw [ha, hb]
        simp only [ite_true, true_and]
        rw [Finset.sum_eq_single z (fun d _ hd => by simp [hd.symm]) (by simp)]
        simp only [ite_true]
        have hcast : ((‖cval‖ : ℂ) ^ 2) = ((‖cval‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [Complex.star_def, Complex.mul_conj', hcast, hnorm]
        push_cast; rfl
      · rw [ha]
        simp only [Ne.symm hb, ite_false]
        refine Finset.sum_eq_zero fun d _ => by simp
    · simp only [ha, ite_false]
      have hne : x ≠ a := Ne.symm ha
      have hsub : (if a = b then (0 : ℂ) else 0) = 0 := by split_ifs <;> rfl
      rw [hsub]
      refine Finset.sum_eq_zero fun d _ => by simp [hne]
  rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one, hconj]
  have hdiag : ((((2 : ℝ) ^ m)⁻¹ : ℝ) • (1 : Matrix (Bits m) (Bits m) ℂ) -
      Matrix.diagonal (Pi.single x (((2 : ℝ) ^ m)⁻¹ : ℂ))) =
      Matrix.diagonal fun y => if y = x then (0 : ℂ) else ((((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Pi.single_apply, Complex.real_smul]
    by_cases hab : a = b
    · subst hab; by_cases ha : a = x <;> simp [ha]
    · simp [hab]
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal fun y => by
    split_ifs
    · exact le_rfl
    · exact Complex.zero_le_real.mpr (by positivity)

end ACQuantum.BB84

end
