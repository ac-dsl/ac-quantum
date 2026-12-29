/-
# Shared `QSys` routing, unit-register, `HSystem` fusion, and `expectV` proof helpers

Protocol-agnostic proof tools for hybrid quantum protocols in `ACQuantum.QSys` (used by BB84,
quantum OTP, privacy amplification, and future protocols such as E91):

* **`qkron` + `qroute_simp`**: direct Kronecker-factor normalisation for `mm` of every `QSys`
  monoidal combinator (`≫`, `𝟙`, `⊗ₘ`, `◁`, `▷`, `α_`, `λ_`, `ρ_`, `β_`, `discard`, `writeP`, `writeQ`).
* **`hom_ext_unit` / `hom_ext_pair` / `hom_ext_triple` / `hom_ext_triple_l`**: extensionality on
  `qkron` products of matrix units.
* **Unit-register collapse (`regUnitIso`, `writePUnitIso`, `case_unit`)**: collapses `AC.reg QSys Unit`
  to `𝟙_ QSys`.
* **Generic `HSystem` & `pair` fusion (`unsumIso`, `qMid`, `sumFlatRel`, `parRestrictIso`,
  `pairFusedHom`)**: fuses parallel resources into flat `HSystem`s.
* **`pinX` / `expectV` helpers**: bridges `HSystem` steps with `ACQuantum.Switch`.
-/
import ACQuantum.Classical
import ACQuantum.Switch
import ACQuantum.SimpAttr
import ACLang.Quantum.Fusion

open ACLang ACQuantum ACQuantum.QSys CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap
open scoped ComplexOrder

namespace ACQuantum.Route

noncomputable section

/-! ## `qkron` and direct Kronecker normalisation (`qroute_simp`) -/

/-- The unique matrix unit `|()⟩⟨()|` of `𝟙_ QSys`. -/
def unitMat : Matrix (𝟙_ QSys).carrier (𝟙_ QSys).carrier ℂ :=
  Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ)

/-- Kronecker product typed directly on `(X ⊗ Y).carrier` so `simp` matches nested tensors
syntactically without unfolding `MonoidalCategoryStruct.tensorObj`. -/
def qkron {X Y : QSys} (M : Matrix X X ℂ) (N : Matrix Y Y ℂ) : Matrix (X ⊗ Y) (X ⊗ Y) ℂ :=
  M ⊗ₖ N

theorem single_unit_eq_unitMat :
    Matrix.single (m := (𝟙_ QSys).carrier) (n := (𝟙_ QSys).carrier)
      PUnit.unit PUnit.unit (1 : ℂ) = unitMat := rfl

@[simp] theorem single_pair_qkron (X Y : QSys) (x x' : X) (y y' : Y) :
    Matrix.single (m := (X ⊗ Y).carrier) (n := (X ⊗ Y).carrier) (x, y) (x', y') (1 : ℂ) =
      qkron (Matrix.single (m := X.carrier) (n := X.carrier) x x' (1 : ℂ))
        (Matrix.single (m := Y.carrier) (n := Y.carrier) y y' (1 : ℂ)) := by
  rw [qkron, Subsingleton.elim (X ⊗ Y).decEq instDecidableEqProd]
  exact single_pair x x' y y'

@[simp] theorem smul_qkron {X Y : QSys} (c : ℂ) (M : Matrix X X ℂ) (N : Matrix Y Y ℂ) :
    qkron (c • M) N = c • qkron M N := smul_kronecker c M N

@[simp] theorem qkron_smul {X Y : QSys} (c : ℂ) (M : Matrix X X ℂ) (N : Matrix Y Y ℂ) :
    qkron M (c • N) = c • qkron M N := kronecker_smul c M N

@[simp] theorem mm_comp_apply {X Y Z : QSys} (f : X ⟶ Y) (g : Y ⟶ Z) (M : Matrix X X ℂ) :
    mm (f ≫ g) M = mm g (mm f M) := rfl

@[simp] theorem mm_id_apply' (X : QSys) (M : Matrix X X ℂ) :
    mm (𝟙 X) M = M := rfl

@[simp] theorem mm_tensorHom_apply {X X' Y Y' : QSys} (f : X ⟶ X') (g : Y ⟶ Y')
    (MX : Matrix X X ℂ) (MY : Matrix Y Y ℂ) :
    mm (f ⊗ₘ g) (qkron MX MY) = qkron (mm f MX) (mm g MY) :=
  kron_map_of_kron_state (mm f) (mm g) MX MY

@[simp] theorem mm_whiskerLeft_apply (X : QSys) {Y Y' : QSys} (g : Y ⟶ Y')
    (MX : Matrix X X ℂ) (MY : Matrix Y Y ℂ) :
    mm (X ◁ g) (qkron MX MY) = qkron MX (mm g MY) :=
  kron_map_of_kron_state (MatrixMap.id X ℂ) (mm g) MX MY

@[simp] theorem mm_whiskerRight_apply {X X' : QSys} (f : X ⟶ X') (Y : QSys)
    (MX : Matrix X X ℂ) (MY : Matrix Y Y ℂ) :
    mm (f ▷ Y) (qkron MX MY) = qkron (mm f MX) MY :=
  kron_map_of_kron_state (mm f) (MatrixMap.id Y ℂ) MX MY

@[simp] theorem mm_associator_hom_apply (X Y Z : QSys)
    (M : Matrix X X ℂ) (N : Matrix Y Y ℂ) (P : Matrix Z Z ℂ) :
    mm (α_ X Y Z).hom (qkron (qkron M N) P) = qkron M (qkron N P) :=
  kronecker_assoc' M N P

@[simp] theorem mm_associator_inv_apply (X Y Z : QSys)
    (M : Matrix X X ℂ) (N : Matrix Y Y ℂ) (P : Matrix Z Z ℂ) :
    mm (α_ X Y Z).inv (qkron M (qkron N P)) = qkron (qkron M N) P := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp [mm_associator_inv, qkron, kroneckerMap_apply, mul_assoc]

@[simp] theorem mm_leftUnitor_hom_apply (X : QSys) (M : Matrix X X ℂ) :
    mm (λ_ X).hom (qkron unitMat M) = M := by
  ext a a'
  simp [mm_leftUnitor_hom, qkron, unitMat, kroneckerMap_apply]

@[simp] theorem mm_leftUnitor_inv_apply (X : QSys) (M : Matrix X X ℂ) :
    mm (λ_ X).inv M = qkron unitMat M := by
  ext ⟨u, a⟩ ⟨u', a'⟩
  cases u; cases u'
  simp [mm_leftUnitor_inv, qkron, unitMat, kroneckerMap_apply]

@[simp] theorem mm_rightUnitor_hom_apply (X : QSys) (M : Matrix X X ℂ) :
    mm (ρ_ X).hom (qkron M unitMat) = M := by
  ext a a'
  simp [mm_rightUnitor_hom, qkron, unitMat, kroneckerMap_apply]

@[simp] theorem mm_rightUnitor_inv_apply (X : QSys) (M : Matrix X X ℂ) :
    mm (ρ_ X).inv M = qkron M unitMat := by
  ext ⟨a, u⟩ ⟨a', u'⟩
  cases u; cases u'
  simp [mm_rightUnitor_inv, qkron, unitMat, kroneckerMap_apply]

@[simp] theorem mm_braiding_hom_apply (X Y : QSys) (M : Matrix X X ℂ) (N : Matrix Y Y ℂ) :
    mm (β_ X Y).hom (qkron M N) = qkron N M := by
  ext ⟨b, a⟩ ⟨b', a'⟩
  change ((M ⊗ₖ N).submatrix (Equiv.prodComm X Y).symm (Equiv.prodComm X Y).symm) (b, a) (b', a') = _
  simp [qkron, kroneckerMap_apply, mul_comm]

@[simp] theorem mm_braiding_inv_apply (X Y : QSys) (M : Matrix Y Y ℂ) (N : Matrix X X ℂ) :
    mm (β_ X Y).inv (qkron M N) = qkron N M := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  change ((M ⊗ₖ N).submatrix (Equiv.prodComm X Y) (Equiv.prodComm X Y)) (a, b) (a', b') = _
  simp [qkron, kroneckerMap_apply, mul_comm]

@[simp] theorem mm_discard_comp {X Y : QSys} (c : X ⟶ Y) (M : Matrix X X ℂ) :
    mm (AC.Affine.discard Y) (mm c M) = mm (AC.Affine.discard X) M := by
  have h : c ≫ AC.Affine.discard Y = AC.Affine.discard X := AC.Affine.discard_unique _
  rw [← mm_comp_apply, h]

@[simp] theorem mm_discard_unit (M : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) :
    mm (AC.Affine.discard (𝟙_ QSys)) M = M := by
  have h : AC.Affine.discard (𝟙_ QSys) = 𝟙 (𝟙_ QSys) :=
    (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm
  rw [h, mm_id_apply']

@[simp] theorem mm_discard_single (X : QSys) (a b : X) :
    mm (AC.Affine.discard X) (Matrix.single a b (1 : ℂ)) =
      (if a = b then (1 : ℂ) else 0) • unitMat := by
  ext ⟨⟩ ⟨⟩
  rw [mm_discard, Matrix.trace]
  by_cases h : a = b
  · subst h; simp [unitMat, Matrix.single]
  · simp [unitMat, Matrix.single, h, Ne.symm h]

@[simp] theorem mm_discard_qkron (X Y : QSys) (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) :
    mm (AC.Affine.discard (X ⊗ Y)) (qkron A B) = (A.trace * B.trace) • unitMat := by
  ext ⟨⟩ ⟨⟩
  rw [mm_discard, qkron, Matrix.trace_kronecker]
  simp [unitMat]

@[simp] theorem mm_writeP_apply {X : Type} [CanHold QSys X] (x : X) (Q : QSys) (M : Matrix Q Q ℂ) :
    mm (writeP x Q) M = qkron (mm (AC.Register.point x) unitMat) M := by
  simp only [writeP, mm_comp_apply, mm_leftUnitor_inv_apply, mm_whiskerRight_apply]

@[simp] theorem mm_writeQ_none_apply {X : Type} [CanHold QSys X] (x : X) :
    mm (writeQ (C := QSys) x none) unitMat = mm (AC.Register.point x) unitMat := by
  simp only [writeQ_none]

@[simp] theorem mm_writeQ_some_apply {X : Type} [CanHold QSys X] (x : X) (Q : QSys)
    (M : Matrix Q Q ℂ) :
    mm (writeQ (C := QSys) x (some Q)) M = qkron (mm (AC.Register.point x) unitMat) M := by
  simp only [writeQ_some, mm_writeP_apply]

/-- Normalise a `QSys` structural/routing equality on a `qkron` of matrix units. -/
macro "qroute_simp" : tactic =>
  `(tactic| simp only [
      ACQuantum.Route.single_unit_eq_unitMat,
      ACQuantum.Route.mm_comp_apply, ACQuantum.Route.mm_id_apply',
      ACQuantum.Route.mm_tensorHom_apply, ACQuantum.Route.mm_whiskerLeft_apply,
      ACQuantum.Route.mm_whiskerRight_apply,
      ACQuantum.Route.mm_associator_hom_apply, ACQuantum.Route.mm_associator_inv_apply,
      ACQuantum.Route.mm_leftUnitor_hom_apply, ACQuantum.Route.mm_leftUnitor_inv_apply,
      ACQuantum.Route.mm_rightUnitor_hom_apply, ACQuantum.Route.mm_rightUnitor_inv_apply,
      ACQuantum.Route.mm_braiding_hom_apply, ACQuantum.Route.mm_braiding_inv_apply,
      ACQuantum.Route.mm_writeP_apply, ACQuantum.Route.mm_writeQ_none_apply,
      ACQuantum.Route.mm_writeQ_some_apply,
      ACQuantum.Route.mm_discard_comp, ACQuantum.Route.mm_discard_unit,
      ACQuantum.Route.mm_discard_single, ACQuantum.Route.mm_discard_qkron,
      ACQuantum.Route.smul_qkron, ACQuantum.Route.qkron_smul, map_smul,
      mul_smul, one_smul, zero_smul, eqToHom_refl])

/-! ## Extensionality on `qkron` products of matrix units -/

theorem hom_ext_unit {Z : QSys} {f g : 𝟙_ QSys ⟶ Z}
    (h : mm f unitMat = mm g unitMat) : f = g :=
  QSys.hom_ext <| mm_ext fun ⟨⟩ ⟨⟩ => h

theorem hom_ext_pair {X Y Z : QSys} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ (x x' : X) (y y' : Y),
      mm f (qkron (Matrix.single x x' (1 : ℂ)) (Matrix.single y y' (1 : ℂ))) =
        mm g (qkron (Matrix.single x x' (1 : ℂ)) (Matrix.single y y' (1 : ℂ)))) : f = g :=
  QSys.hom_ext <| mm_ext fun ⟨x, y⟩ ⟨x', y'⟩ => by
    rw [single_pair_qkron]; exact h x x' y y'

theorem hom_ext_triple {X Y Z W : QSys} {f g : X ⊗ (Y ⊗ Z) ⟶ W}
    (h : ∀ (x x' : X) (y y' : Y) (z z' : Z),
      mm f (qkron (Matrix.single x x' (1 : ℂ))
          (qkron (Matrix.single y y' (1 : ℂ)) (Matrix.single z z' (1 : ℂ)))) =
        mm g (qkron (Matrix.single x x' (1 : ℂ))
          (qkron (Matrix.single y y' (1 : ℂ)) (Matrix.single z z' (1 : ℂ))))) : f = g :=
  hom_ext_pair fun x x' ⟨y, z⟩ ⟨y', z'⟩ => by
    rw [single_pair_qkron]; exact h x x' y y' z z'

theorem hom_ext_triple_l {X Y Z W : QSys} {f g : (X ⊗ Y) ⊗ Z ⟶ W}
    (h : ∀ (x x' : X) (y y' : Y) (z z' : Z),
      mm f (qkron (qkron (Matrix.single x x' (1 : ℂ)) (Matrix.single y y' (1 : ℂ)))
          (Matrix.single z z' (1 : ℂ))) =
        mm g (qkron (qkron (Matrix.single x x' (1 : ℂ)) (Matrix.single y y' (1 : ℂ)))
          (Matrix.single z z' (1 : ℂ)))) : f = g :=
  hom_ext_pair fun ⟨x, y⟩ ⟨x', y'⟩ z z' => by
    rw [single_pair_qkron]; exact h x x' y y' z z'

/-! ## Register, sampling, and `Unit`-register collapse helpers -/

theorem comp_case_move {A B L₁ L₂ R₁ R₂ : QSys} {X : Type} [CanHold QSys X] {D : QSys}
    (g : A ⟶ B) (f₁ : A ⟶ L₁ ⊗ (AC.reg QSys X ⊗ R₁)) (f₂ : B ⟶ L₂ ⊗ (AC.reg QSys X ⊗ R₂))
    (p : L₁ ⟶ L₂) (q : R₁ ⟶ R₂)
    (hf : g ≫ f₂ = f₁ ≫ (p ⊗ₘ (AC.reg QSys X ◁ q)))
    (k₁ : X → (L₁ ⊗ R₁ ⟶ D)) (k₂ : X → (L₂ ⊗ R₂ ⟶ D))
    (hk : ∀ x, (p ⊗ₘ q) ≫ k₂ x = k₁ x) :
    AC.Register.case f₁ k₁ = g ≫ AC.Register.case f₂ k₂ := by
  rw [AC.Register.comp_case, hf, AC.Register.case_context]
  exact congrArg (AC.Register.case f₁) (funext fun x => (hk x).symm)

theorem case_eq_of_factor {A L₁ L₂ R₁ R₂ D : QSys} {X : Type} [CanHold QSys X]
    {f₁ : A ⟶ L₁ ⊗ (AC.reg QSys X ⊗ R₁)} {f₂ : A ⟶ L₂ ⊗ (AC.reg QSys X ⊗ R₂)}
    {k₁ : X → (L₁ ⊗ R₁ ⟶ D)} {k₂ : X → (L₂ ⊗ R₂ ⟶ D)}
    (p : L₁ ⟶ L₂) (q : R₁ ⟶ R₂)
    (hf : f₂ = f₁ ≫ (p ⊗ₘ (AC.reg QSys X ◁ q)))
    (hk : ∀ x, (p ⊗ₘ q) ≫ k₂ x = k₁ x) :
    AC.Register.case f₁ k₁ = AC.Register.case f₂ k₂ := by
  rw [hf, AC.Register.case_context]
  exact congrArg (AC.Register.case f₁) (funext fun x => (hk x).symm)

theorem discard_state_of {Q : QSys} (f : 𝟙_ QSys ⟶ Q) :
    f ≫ AC.Affine.discard Q = 𝟙 (𝟙_ QSys) :=
  (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm

theorem comp_sample_hom {X : Type} [Fintype X] [Nonempty X] [CanHold QSys X] {A B D : QSys}
    (f : A ⟶ B) (g : X → (B ⟶ D)) :
    f ≫ ACLang.sample X g = ACLang.sample X (fun x => f ≫ g x) := by
  apply QSys.hom_ext
  refine mm_ext fun i j => ?_
  change mm (f ≫ ACLang.sample X g) (Matrix.single i j 1) =
    mm (ACLang.sample X (fun x => f ≫ g x)) (Matrix.single i j 1)
  simp only [mm_comp_apply, mm_sample, LinearMap.smul_apply, LinearMap.sum_apply]

theorem sample_const {X : Type} [Fintype X] [Nonempty X] [CanHold QSys X] {A D : QSys}
    (f : A ⟶ D) :
    ACLang.sample X (fun _ => f) = f := by
  apply QSys.hom_ext
  refine mm_ext fun i j => ?_
  change mm (ACLang.sample X (fun _ => f)) (Matrix.single i j 1) = mm f (Matrix.single i j 1)
  rw [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have h1 : invCard X * (Fintype.card X : ℂ) = 1 := by
    simp [invCard, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  rw [h1, one_smul]

theorem sample_comm {X Y : Type} [Fintype X] [Nonempty X] [CanHold QSys X]
    [Fintype Y] [Nonempty Y] [CanHold QSys Y] {A D : QSys}
    (g : X → Y → (A ⟶ D)) :
    ACLang.sample X (fun x => ACLang.sample Y (fun y => g x y)) =
      ACLang.sample Y (fun y => ACLang.sample X (fun x => g x y)) := by
  apply QSys.hom_ext
  refine mm_ext fun i j => ?_
  change mm (ACLang.sample X (fun x => ACLang.sample Y (fun y => g x y))) (Matrix.single i j 1) =
    mm (ACLang.sample Y (fun y => ACLang.sample X (fun x => g x y))) (Matrix.single i j 1)
  simp only [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, ← Finset.smul_sum]
  rw [smul_comm, Finset.sum_comm]

theorem eval_draw_eq {X : Type} [Fintype X] [Nonempty X] [CanHold QSys X] {Q₁ Q₂ D : QSys}
    {α : Type} (k : X → HProg (QIface.empty (C := QSys)) Q₁ Q₂ α) (g : α → (Q₂ ⟶ D)) :
    (HProg.draw X inferInstance inferInstance inferInstance k).eval g =
      ACLang.sample X (fun x => (k x).eval g) := rfl

/-- `AC.reg QSys Unit` is isomorphic to `𝟙_ QSys` via discard and `point ()`. -/
def regUnitIso : AC.reg QSys Unit ≅ 𝟙_ QSys where
  hom := AC.Affine.discard (AC.reg QSys Unit)
  inv := AC.Register.point (C := QSys) ()
  hom_inv_id := by
    apply QSys.hom_ext
    change mm _ = mm _
    refine mm_ext fun i j => ?_
    cases i; cases j
    rw [mm_id, mm_comp, LinearMap.comp_apply]
    ext ⟨⟩ ⟨⟩
    have htp := (AC.Affine.discard (AC.reg QSys Unit) : CPTPMap (AC.reg QSys Unit) (𝟙_ QSys) ℂ).TP
      (Matrix.single () () (1 : ℂ))
    have htr1 : (mm (AC.Affine.discard (AC.reg QSys Unit)) (Matrix.single () () (1 : ℂ)))
        PUnit.unit PUnit.unit = 1 := by
      have h1 : (mm (AC.Affine.discard (AC.reg QSys Unit)) (Matrix.single () () (1 : ℂ))).trace =
          mm (AC.Affine.discard (AC.reg QSys Unit)) (Matrix.single () () (1 : ℂ)) PUnit.unit PUnit.unit := by
        simp [Matrix.trace, Matrix.diag]; rfl
      rw [← h1, htp, Matrix.trace_single_eq_same]
    have hmat : mm (AC.Affine.discard (AC.reg QSys Unit)) (Matrix.single () () (1 : ℂ)) =
        Matrix.single PUnit.unit PUnit.unit (1 : ℂ) := by
      ext ⟨⟩ ⟨⟩; simpa [Matrix.single_apply] using htr1
    rw [hmat]
    erw [@QSys.prepare_map Unit (AC.reg QSys Unit).fintype (AC.reg QSys Unit).decEq ()
      (Matrix.single PUnit.unit PUnit.unit (1 : ℂ))]
    simp [MatrixMap.id]
  inv_hom_id := (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm

/-- `AC.Register.case` on `Unit` collapses to its unique branch `()`. -/
theorem case_unit {A L R D : QSys}
    (f : A ⟶ L ⊗ (AC.reg QSys Unit ⊗ R)) (k : Unit → (L ⊗ R ⟶ D)) :
    AC.Register.case f k = f ≫ (L ◁ ((regUnitIso.hom ▷ R) ≫ (λ_ R).hom)) ≫ k () := by
  apply QSys.hom_ext
  change mm _ = mm _
  rw [register_case]
  refine LinearMap.ext fun M => ?_
  simp only [mm_case, caseMap, LinearMap.comp_apply, mm_comp, Fintype.sum_unique]
  congr 1
  have hsel : select (L := L) (R := R) () =
      mm (L ◁ ((regUnitIso.hom ▷ R) ≫ (λ_ R).hom)) := by
    refine mm_ext fun ⟨l₁, ⟨⟩, r₁⟩ ⟨l₂, ⟨⟩, r₂⟩ => ?_
    have h1 : Matrix.single (l₁, ((), r₁)) (l₂, ((), r₂)) (1 : ℂ) =
        (Matrix.single l₁ l₂ (1 : ℂ) : Matrix L L ℂ) ⊗ₖ
          ((Matrix.single () () (1 : ℂ) : Matrix (AC.reg QSys Unit) (AC.reg QSys Unit) ℂ) ⊗ₖ
           (Matrix.single r₁ r₂ (1 : ℂ) : Matrix R R ℂ)) := by
      ext ⟨a, ⟨⟩, b⟩ ⟨a', ⟨⟩, b'⟩
      by_cases h1 : l₁ = a <;> by_cases h2 : l₂ = a' <;> by_cases h3 : r₁ = b <;> by_cases h4 : r₂ = b' <;>
        simp [Matrix.kroneckerMap_apply, h1, h2, h3, h4]
    rw [h1, mm_whiskerLeft, mm_comp, MatrixMap.kron_map_of_kron_state, LinearMap.comp_apply,
      mm_whiskerRight, MatrixMap.kron_map_of_kron_state]
    have hdisc : mm regUnitIso.hom (Matrix.single () () (1 : ℂ)) =
        Matrix.single PUnit.unit PUnit.unit (1 : ℂ) := by
      ext ⟨⟩ ⟨⟩
      have htp := (regUnitIso.hom : CPTPMap (AC.reg QSys Unit) (𝟙_ QSys) ℂ).TP
        (Matrix.single () () (1 : ℂ))
      have htr : (mm regUnitIso.hom (Matrix.single () () (1 : ℂ))).trace =
          mm regUnitIso.hom (Matrix.single () () (1 : ℂ)) PUnit.unit PUnit.unit := by
        simp [Matrix.trace, Matrix.diag]; rfl
      rw [← htr, htp, Matrix.trace_single_eq_same]; rfl
    rw [hdisc]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [select, mm_leftUnitor_hom, MatrixMap.submatrix, MatrixMap.id, Matrix.kroneckerMap_apply,
      Matrix.single_apply]
  exact congrArg (fun g => g (mm f M)) hsel

/-- `writeP () Q : Q ⟶ reg Unit ⊗ Q` is an isomorphism. -/
def writePUnitIso (Q : QSys) : Q ≅ AC.reg QSys Unit ⊗ Q where
  hom := writeP (C := QSys) () Q
  inv := (regUnitIso.hom ▷ Q) ≫ (λ_ Q).hom
  hom_inv_id := by
    simp only [writeP, Category.assoc, ← comp_whiskerRight_assoc]
    change (λ_ Q).inv ≫ ((regUnitIso.inv ≫ regUnitIso.hom) ▷ Q) ≫ (λ_ Q).hom = 𝟙 Q
    rw [regUnitIso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  inv_hom_id := by
    simp only [writeP, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight]
    change (regUnitIso.hom ≫ regUnitIso.inv) ▷ Q = 𝟙 (AC.reg QSys Unit ⊗ Q)
    rw [regUnitIso.hom_inv_id, id_whiskerRight]

/-! ## Generic `HSystem` and parallel-pair fusion helpers -/

/-- Relates `(R.restrict sumRelabel)` to `QIface.unsum R`. -/
def unsumIso {H E : QIface QSys} (R : AC.Resource (H.sum E).iface) :
    AC.Resource.Iso (R.restrict (QIface.sumRelabel H E)) (QIface.unsum R) where
  e := Iso.refl _
  init := by simp [AC.Resource.restrict, QIface.unsum]
  step j := by
    rcases j with h | e <;>
      simp [AC.Resource.restrict, QIface.unsum, QIface.sumRelabel]

/-- Hybrid `mid` relabelling: puts honest ports left and adversarial ports right. -/
def qMid (H₁ E₁ H₂ E₂ : QIface QSys) :
    QRelabel ((H₁.sum E₁).sum (H₂.sum E₂)) ((H₁.sum H₂).sum (E₁.sum E₂)) where
  f | .inl (.inl h) => .inl (.inl h)
    | .inl (.inr h) => .inr (.inl h)
    | .inr (.inl e) => .inl (.inr e)
    | .inr (.inr e) => .inr (.inr e)
  hQ j := by rcases j with (h | h) | (e | e) <;> rfl
  hqIn j := by rcases j with (h | h) | (e | e) <;> rfl
  hA j := by rcases j with (h | h) | (e | e) <;> rfl
  hqOut j := by rcases j with (h | h) | (e | e) <;> rfl

/-- Flatten `(I₁.sum I₂).iface` into `J₁ ⊕ᵢ J₂` given relabellings on each summand. -/
def sumFlatRel {I₁ I₂ : QIface QSys} {J₁ J₂ : AC.Interface QSys}
    (m₁ : AC.Relabel I₁.iface J₁) (m₂ : AC.Relabel I₂.iface J₂) :
    AC.Relabel (I₁.sum I₂).iface (J₁ ⊕ᵢ J₂) :=
  (QIface.sumRelabel I₁ I₂).comp (AC.Relabel.sum m₁ m₂)

/-- Restricting a `Resource.par` along `m₁ ⊕ m₂` commutes with `par`. -/
def parRestrictIso {P₁ P₂ Q₁ Q₂ : AC.Interface QSys}
    (R₁ : AC.Resource P₁) (R₂ : AC.Resource P₂)
    (m₁ : AC.Relabel P₁ Q₁) (m₂ : AC.Relabel P₂ Q₂) :
    AC.Resource.Iso
      ((AC.Resource.par R₁ R₂).restrict (AC.Relabel.sum m₁ m₂))
      (AC.Resource.par (R₁.restrict m₁) (R₂.restrict m₂)) where
  e := Iso.refl _
  init := by simp [AC.Resource.restrict, AC.Resource.par]
  step j := by
    rcases j with i | j
    · simp only [AC.Resource.par, AC.Resource.restrict_step, AC.Resource.restrict_State,
        AC.Relabel.sum, Sum.map_inl, Iso.refl_hom, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, Category.comp_id, Category.assoc]
      rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
        BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
        associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← associator_naturality_left, ← comp_whiskerRight_assoc,
        ← BraidedCategory.braiding_inv_naturality_right, comp_whiskerRight_assoc,
        ← associator_inv_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        Category.assoc]
    · simp only [AC.Resource.par, AC.Resource.restrict_step, AC.Resource.restrict_State,
        AC.Relabel.sum, Sum.map_inr, Iso.refl_hom, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, Category.comp_id, Category.assoc]
      rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
        ← associator_naturality_left, ← comp_whiskerRight_assoc, Category.assoc]

/-- Fuse two `HSystem`s side by side to simulate `W₁.pair W₂`. -/
def pairFusedHom {H₁ E₁ H₂ E₂ : QIface QSys}
    {R₁ : HSystem (QIface.empty (C := QSys)) (H₁.sum E₁)}
    {R₂ : HSystem (QIface.empty (C := QSys)) (H₂.sum E₂)}
    {H₁' E₁' H₂' E₂' : AC.Interface QSys}
    {mH₁ : AC.Relabel H₁.iface H₁'} {mE₁ : AC.Relabel E₁.iface E₁'}
    {mH₂ : AC.Relabel H₂.iface H₂'} {mE₂ : AC.Relabel E₂.iface E₂'}
    {W₁ : AC.Converter (AC.Interface.empty (C := QSys)) (H₁' ⊕ᵢ E₁')}
    {W₂ : AC.Converter (AC.Interface.empty (C := QSys)) (H₂' ⊕ᵢ E₂')}
    (h₁ : AC.Resource.Hom (R₁.res.restrict (sumFlatRel mH₁ mE₁)) W₁.toRes)
    (h₂ : AC.Resource.Hom (R₂.res.restrict (sumFlatRel mH₂ mE₂)) W₂.toRes) :
    AC.Resource.Hom
      (((HSystem.par R₁ R₂).relabel (qMid H₁ E₁ H₂ E₂)).res.restrict
        (sumFlatRel (sumFlatRel mH₁ mH₂) (sumFlatRel mE₁ mE₂)))
      (W₁.pair W₂).toRes := by
  let mTarget : AC.Relabel ((H₁.sum E₁).sum (H₂.sum E₂)).iface ((H₁' ⊕ᵢ H₂') ⊕ᵢ (E₁' ⊕ᵢ E₂')) :=
    (QIface.sumRelabel (H₁.sum E₁) (H₂.sum E₂)).comp
      ((AC.Relabel.sum (sumFlatRel mH₁ mE₁) (sumFlatRel mH₂ mE₂)).comp
        (AC.Relabel.mid H₁' E₁' H₂' E₂'))
  let hRe := ((HSystem.relabelIso (HSystem.par R₁ R₂) (qMid H₁ E₁ H₂ E₂)).restrict
      (sumFlatRel (sumFlatRel mH₁ mH₂) (sumFlatRel mE₁ mE₂))).trans
    ((AC.restrictRestrictIso (qMid H₁ E₁ H₂ E₂).toRelabel
        (sumFlatRel (sumFlatRel mH₁ mH₂) (sumFlatRel mE₁ mE₂)) (HSystem.par R₁ R₂).res).trans
      (AC.restrictCongrIso _ mTarget (fun j => by rcases j with (h | h) | (e | e) <;> rfl)
        (HSystem.par R₁ R₂).res))
  let hSplit := (AC.restrictRestrictIso (QIface.sumRelabel (H₁.sum E₁) (H₂.sum E₂)) _
      (HSystem.par R₁ R₂).res).symm.trans
    ((AC.restrictRestrictIso (AC.Relabel.sum (sumFlatRel mH₁ mE₁) (sumFlatRel mH₂ mE₂))
      (AC.Relabel.mid H₁' E₁' H₂' E₂') _).symm)
  let hPar : AC.Resource.Hom
      (((HSystem.par R₁ R₂).res.restrict (QIface.sumRelabel (H₁.sum E₁) (H₂.sum E₂))).restrict
        (AC.Relabel.sum (sumFlatRel mH₁ mE₁) (sumFlatRel mH₂ mE₂)))
      (AC.Resource.par W₁.toRes W₂.toRes) :=
    ((HSystem.parHom R₁ R₂).restrict _).comp
      ((parRestrictIso R₁.res R₂.res (sumFlatRel mH₁ mE₁) (sumFlatRel mH₂ mE₂)).toHom.comp
        ((AC.Resource.Hom.parL h₁ _).comp (AC.Resource.Hom.parR _ h₂)))
  exact (hRe.trans hSplit).toHom.comp ((hPar.restrict _).comp (AC.pairIso W₁ W₂).symm.toHom)

/-! ## Generic `pinX` / `expectV` helpers for `HSystem` -/

theorem pinX_eq_pinReg {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X] (Q : QSys) :
    pinX X Q = pinReg (C := QSys) X Q := by
  unfold pinX pinReg
  refine congrArg (AC.Register.case (L := 𝟙_ QSys) (R := Q) (λ_ (AC.reg QSys X ⊗ Q)).inv) ?_
  funext x
  simp only [writeP]

theorem hsys_pinX_init {I : QIface QSys} (R : HSystem (QIface.empty (C := QSys)) I)
    [Fintype R.S] [DecidableEq R.S] [Nonempty R.S] :
    letI := R.canS
    R.initM ≫ pinX R.S R.Q = R.initM := by
  let _ := R.canS
  rw [pinX_eq_pinReg, R.initM_pin]

theorem hsys_pinX_step {I : QIface QSys} (R : HSystem (QIface.empty (C := QSys)) I)
    [Fintype R.S] [DecidableEq R.S] [Nonempty R.S] (j : I.Port) :
    letI := R.canS
    R.stepM j ≫ (I.iface.Out j ◁ pinX R.S R.Q) = (I.iface.In j ◁ pinX R.S R.Q) ≫ R.stepM j := by
  let _ := R.canS
  rw [pinX_eq_pinReg]
  rw [R.pin_step j]
  refine step_written_ext (C := QSys) (I.qIn j) R.Q _ _ _ ?_ ?_ ?_ ?_ fun q s => ?_
  · rw [← Category.assoc, R.pin_in_step j]
  · exact R.pin_in_step j
  · rw [← Category.assoc, R.pin_step j]
  · exact R.pin_step j
  · rw [← Category.assoc, R.step_written j q s, HProg.eval_comp]
    congr 1; funext r
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      writeP_pinReg, ← MonoidalCategory.tensorHom_def]

theorem writeP_eq_atState {X : Type} [Finite X] [Nonempty X] [CanHold QSys X] (x : X) (Q : QSys) :
    writeP (C := QSys) x Q = atState x Q := rfl

theorem trace_blk_mm_writeP {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X]
    {A B Q Q' : QSys} (f : A ⊗ Q ⟶ B ⊗ Q') (x y : X)
    (M : Matrix (A ⊗ Q : QSys) (A ⊗ Q : QSys) ℂ) :
    blk (A := B) (Q := Q') y (mm (f ≫ (B ◁ writeP x Q')) M) =
      if y = x then mm f M else 0 := by
  rw [mm_comp_apply, writeP_eq_atState, ← inject_eq_mm_atState]
  by_cases h : y = x
  · subst h; simp [blk_inject_self]
  · simp [h, blk_inject_ne h]

theorem expectV_mm_writeP {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X]
    {A B Q Q' : QSys} (V : X → ℝ) (f : A ⊗ Q ⟶ B ⊗ Q') (x : X)
    (M : Matrix (A ⊗ Q : QSys) (A ⊗ Q : QSys) ℂ) :
    expectV V (mm (f ≫ (B ◁ writeP x Q')) M) = V x * M.trace.re := by
  unfold expectV
  have h1 : ∀ y : X,
      V y * (blk (A := B) (Q := Q') y (mm (f ≫ (B ◁ writeP x Q')) M)).trace.re =
        if y = x then V x * (mm f M).trace.re else 0 := fun y => by
    rw [trace_blk_mm_writeP]
    split_ifs with h
    · subst h; rfl
    · simp
  simp_rw [h1]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, (f : CPTPMap _ _ ℂ).TP M]

theorem expectV_sample {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [CanHold QSys Y]
    {A B Q Q' : QSys} (V : X → ℝ) (g : Y → (A ⊗ Q ⟶ B ⊗ (AC.reg QSys X ⊗ Q')))
    (M : Matrix (A ⊗ Q : QSys) (A ⊗ Q : QSys) ℂ) :
    expectV V (mm (ACLang.sample Y g) M) =
      (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, expectV V (mm (g y) M) := by
  unfold expectV
  simp only [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  have hinv : (invCard Y : ℂ) = (((Fintype.card Y : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp [invCard]
  simp only [hinv, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hring : ∀ x : X,
      V x * ((Fintype.card Y : ℝ)⁻¹ * (blk (A := B) (Q := Q') x (mm (g y) M)).trace.re) =
        (Fintype.card Y : ℝ)⁻¹ * (V x * (blk (A := B) (Q := Q') x (mm (g y) M)).trace.re) :=
    fun x => by ring
  simp_rw [hring]

theorem expectV_add {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {A Q : QSys}
    (V : X → ℝ) (M₁ M₂ : Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ) :
    expectV V (M₁ + M₂) = expectV V M₁ + expectV V M₂ := by
  unfold expectV
  simp only [map_add, Matrix.trace_add, Complex.add_re, mul_add, Finset.sum_add_distrib]

theorem expectV_sum {X ι : Type} [Fintype X] [DecidableEq X] [Nonempty X] {A Q : QSys}
    (V : X → ℝ) (s : Finset ι) (f : ι → Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ) :
    expectV V (∑ i ∈ s, f i) = ∑ i ∈ s, expectV V (f i) := by
  unfold expectV
  simp only [map_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-! ## Generic `qkron` / `sample` / `Fintype` sum helpers -/

theorem qkron_sum_right {A B : QSys} {ι : Type*} (s : Finset ι)
    (M : Matrix A A ℂ) (N : ι → Matrix B B ℂ) :
    qkron M (∑ i ∈ s, N i) = ∑ i ∈ s, qkron M (N i) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [qkron, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

theorem qkron_sum_left {A B : QSys} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix A A ℂ) (N : Matrix B B ℂ) :
    qkron (∑ i ∈ s, M i) N = ∑ i ∈ s, qkron (M i) N := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [qkron, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

theorem sample_whiskerLeft {X : Type} [Fintype X] [Nonempty X] [CanHold QSys X] {L A B : QSys}
    (f : X → (A ⟶ B)) :
    L ◁ ACLang.sample X f = ACLang.sample X (fun x => L ◁ f x) := by
  refine hom_ext_pair fun l₁ l₂ a₁ a₂ => ?_
  rw [mm_whiskerLeft_apply, mm_sample, mm_sample, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, qkron_smul, qkron_sum_right]
  congr 1; refine Finset.sum_congr rfl fun x _ => (mm_whiskerLeft_apply _ _ _ _).symm

theorem sample_whiskerRight {X : Type} [Fintype X] [Nonempty X] [CanHold QSys X] {A B R : QSys}
    (f : X → (A ⟶ B)) :
    ACLang.sample X f ▷ R = ACLang.sample X (fun x => f x ▷ R) := by
  refine hom_ext_pair fun a₁ a₂ r₁ r₂ => ?_
  rw [mm_whiskerRight_apply, mm_sample, mm_sample, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, smul_qkron, qkron_sum_left]
  congr 1; refine Finset.sum_congr rfl fun x _ => (mm_whiskerRight_apply _ _ _ _).symm

theorem tensorHom_sample_right {A B C D : QSys} {Y : Type}
    [Fintype Y] [Nonempty Y] [CanHold QSys Y]
    (f : A ⟶ B) (g : Y → (C ⟶ D)) :
    f ⊗ₘ ACLang.sample Y g = ACLang.sample Y (fun y => f ⊗ₘ g y) := by
  rw [tensorHom_def', sample_whiskerLeft, ACLang.sample_comp_hom]
  refine congrArg (ACLang.sample Y) (funext fun y => ?_)
  rw [← tensorHom_def']

theorem sum_qsys_tensor {A B : QSys} {M : Type*} [AddCommMonoid M]
    (f : (A ⊗ B : QSys).carrier → M) :
    @Finset.sum (A ⊗ B : QSys).carrier M _ (@Finset.univ _ (A ⊗ B).fintype) f =
      @Finset.sum A.carrier M _ (@Finset.univ _ A.fintype) fun a =>
        @Finset.sum B.carrier M _ (@Finset.univ _ B.fintype) fun b => f (a, b) := by
  let _ := A.fintype
  let _ := B.fintype
  have h : (A ⊗ B).fintype = @instFintypeProd A.carrier B.carrier A.fintype B.fintype :=
    Subsingleton.elim _ _
  rw [h]
  exact Fintype.sum_prod_type f

theorem sum_qsys_fintype {Q : QSys} {α M : Type*} [Fintype α] [AddCommMonoid M]
    (e : Q.carrier ≃ α) (f : Q.carrier → M) :
    @Finset.sum Q.carrier M _ (@Finset.univ _ Q.fintype) f = ∑ a : α, f (e.symm a) := by
  let _ := Q.fintype
  exact Fintype.sum_equiv e f (fun a => f (e.symm a)) (fun x => by simp)

theorem sum_qsys_id {Q : QSys} {M : Type*} [inst : Fintype Q.carrier] [AddCommMonoid M]
    (f : Q.carrier → M) :
    @Finset.sum Q.carrier M _ (@Finset.univ _ Q.fintype) f = ∑ a : Q.carrier, f a := by
  have h : Q.fintype = inst := Subsingleton.elim _ _
  rw [h]

theorem kron_submatrix_id {A B R : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] (g : B → A) :
    MatrixMap.kron (MatrixMap.submatrix ℂ g) (MatrixMap.id R ℂ) =
      MatrixMap.submatrix ℂ (fun p : B × R => (g p.1, p.2)) := by
  refine mm_ext fun ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ => ?_
  rw [single_pair, MatrixMap.kron_map_of_kron_state]
  ext ⟨b, r⟩ ⟨b', r'⟩
  simp only [MatrixMap.id, LinearMap.id_apply, MatrixMap.submatrix, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]

/-! ## Generic `convOn` fusion and classical `HSystem` lifting -/

private theorem embedL_precomp {P K : AC.Interface QSys} {A A' B : QSys}
    (f : A' ⟶ A) (p : AC.Prog P A B) :
    (p.precomp f).embedL (P' := K) = p.embedL.precomp f := by
  cases p <;> rfl

private theorem embedR_precomp {P K : AC.Interface QSys} {A A' B : QSys}
    (f : A' ⟶ A) (p : AC.Prog P A B) :
    (p.precomp f).embedR (P := K) = p.embedR.precomp f := by
  cases p <;> rfl

private theorem embedL_comp {P K : AC.Interface QSys} {A B D : QSys}
    (p : AC.Prog P A B) (q : AC.Prog P B D) :
    (p.comp q).embedL (P' := K) = p.embedL.comp q.embedL := by
  induction p with
  | ret f => exact embedL_precomp f q
  | call i X pre k ih => simp only [AC.Prog.comp, AC.Prog.embedL, ih]
  | case X L Rc f k ih => simp only [AC.Prog.comp, AC.Prog.embedL]; congr 1; funext x; exact ih x q

private theorem embedR_comp {P K : AC.Interface QSys} {A B D : QSys}
    (p : AC.Prog P A B) (q : AC.Prog P B D) :
    (p.comp q).embedR (P := K) = p.embedR.comp q.embedR := by
  induction p with
  | ret f => exact embedR_precomp f q
  | call i X pre k ih => simp only [AC.Prog.comp, AC.Prog.embedR, ih]
  | case X L Rc f k ih => simp only [AC.Prog.comp, AC.Prog.embedR]; congr 1; funext x; exact ih x q

private theorem run_embedL_rename {I I₀ K : AC.Interface QSys} (mI : AC.Relabel I₀ I)
    (R : AC.Resource (I₀ ⊕ᵢ K)) {A B : QSys} (p : AC.Prog I A B) :
    AC.run R (p.rename mI).embedL =
      AC.run (R.restrict (AC.Relabel.sum mI (AC.Relabel.id K))) p.embedL := by
  induction p with
  | ret f => rfl
  | call i X pre k ih =>
    simp only [AC.Prog.rename, AC.Prog.embedL, embedL_precomp, AC.run, AC.run_precomp, ih,
      AC.Resource.restrict_step, AC.Resource.restrict_State, AC.Relabel.sum, Sum.map_inl]
    monoidal
  | case X L Rc f k ih =>
    simp only [AC.Prog.rename, AC.Prog.embedL, AC.run, ih, AC.Resource.restrict_State]

private theorem run_embedR_rename {I I₀ K : AC.Interface QSys} (mI : AC.Relabel I₀ I)
    (R : AC.Resource (K ⊕ᵢ I₀)) {A B : QSys} (p : AC.Prog I A B) :
    AC.run R (p.rename mI).embedR =
      AC.run (R.restrict (AC.Relabel.sum (AC.Relabel.id K) mI)) p.embedR := by
  induction p with
  | ret f => rfl
  | call i X pre k ih =>
    simp only [AC.Prog.rename, AC.Prog.embedR, embedR_precomp, AC.run, AC.run_precomp, ih,
      AC.Resource.restrict_step, AC.Resource.restrict_State, AC.Relabel.sum, Sum.map_inr]
    monoidal
  | case X L Rc f k ih =>
    simp only [AC.Prog.rename, AC.Prog.embedR, AC.run, ih, AC.Resource.restrict_State]

private theorem restrict_sum_id_inr {P Q K : AC.Interface QSys} (m : AC.Relabel P Q)
    (R : AC.Resource (P ⊕ᵢ K)) (k : K.Port) :
    (R.restrict (AC.Relabel.sum m (AC.Relabel.id K))).step (.inr k) =
      (eqToHom (rfl : K.In k = K.In k) ▷ R.State) ≫ R.step (.inr k) ≫
        (eqToHom (rfl : K.Out k = K.Out k) ▷ R.State) := rfl

private theorem restrict_sum_id_inl {P Q K : AC.Interface QSys} (m : AC.Relabel P Q)
    (R : AC.Resource (K ⊕ᵢ P)) (k : K.Port) :
    (R.restrict (AC.Relabel.sum (AC.Relabel.id K) m)).step (.inl k) =
      (eqToHom (rfl : K.In k = K.In k) ▷ R.State) ≫ R.step (.inl k) ≫
        (eqToHom (rfl : K.Out k = K.Out k) ▷ R.State) := rfl

/-- Attaching `(sys.convOn mI mJ).parL K` to `R` equals attaching `sys.conv.parL K` to
`R.restrict (mI ⊕ id)` and restricting the outside by `mJ ⊕ id`. -/
def convOn_parL_iso {I J : QIface QSys} {I₀ J₀ K : AC.Interface QSys}
    (sys : HSystem I J) (mI : AC.Relabel I₀ I.iface) (mJ : AC.Relabel J.iface J₀)
    (R : AC.Resource (I₀ ⊕ᵢ K)) :
    AC.Resource.Iso
      (AC.attach ((sys.convOn mI mJ).parL K) R)
      ((AC.attach (sys.conv.parL K) (R.restrict (AC.Relabel.sum mI (AC.Relabel.id K)))).restrict
        (AC.Relabel.sum mJ (AC.Relabel.id K))) where
  e := Iso.refl _
  init := by simp [AC.attach, HSystem.convOn, HSystem.conv, AC.Converter.parL, AC.Resource.restrict]
  step j := by
    rcases j with j | k
    · simp only [AC.attach, HSystem.convOn, HSystem.conv, AC.Converter.parL, AC.Resource.restrict,
        AC.Relabel.sum, Sum.map_inl, Iso.refl_hom, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, Category.comp_id, embedL_comp, embedL_precomp, AC.run_comp,
        AC.run_precomp, AC.Prog.embedL, AC.run, run_embedL_rename, Category.assoc]
      rw [associator_inv_naturality_left_assoc, associator_naturality_left]
    · rw [restrict_sum_id_inr]
      simp only [AC.attach, HSystem.convOn, HSystem.conv, AC.Converter.parL,
        AC.Resource.restrict_State, AC.run_pass, eqToHom_refl, id_whiskerRight, Iso.refl_hom,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc]
      rw [restrict_sum_id_inr]
      simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id]

/-- Attaching `AC.Converter.parR K (sys.convOn mI mJ)` to `R` equals attaching `parR K sys.conv`
to `R.restrict (id ⊕ mI)` and restricting the outside by `id ⊕ mJ`. -/
def convOn_parR_iso {I J : QIface QSys} {I₀ J₀ K : AC.Interface QSys}
    (sys : HSystem I J) (mI : AC.Relabel I₀ I.iface) (mJ : AC.Relabel J.iface J₀)
    (R : AC.Resource (K ⊕ᵢ I₀)) :
    AC.Resource.Iso
      (AC.attach (AC.Converter.parR K (sys.convOn mI mJ)) R)
      ((AC.attach (AC.Converter.parR K sys.conv) (R.restrict (AC.Relabel.sum (AC.Relabel.id K) mI))).restrict
        (AC.Relabel.sum (AC.Relabel.id K) mJ)) where
  e := Iso.refl _
  init := by simp [AC.attach, HSystem.convOn, HSystem.conv, AC.Converter.parR, AC.Resource.restrict]
  step j := by
    rcases j with k | j
    · rw [restrict_sum_id_inl]
      simp only [AC.attach, HSystem.convOn, HSystem.conv, AC.Converter.parR,
        AC.Resource.restrict_State, AC.run_pass, eqToHom_refl, id_whiskerRight, Iso.refl_hom,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc]
      rw [restrict_sum_id_inl]
      simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id]
    · simp only [AC.attach, HSystem.convOn, HSystem.conv, AC.Converter.parR, AC.Resource.restrict,
        AC.Relabel.sum, Sum.map_inr, Iso.refl_hom, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, Category.comp_id, embedR_comp, embedR_precomp, AC.run_comp,
        AC.run_precomp, AC.Prog.embedR, AC.run, run_embedR_rename, Category.assoc]
      rw [associator_inv_naturality_left_assoc, associator_naturality_left]

/-- `QIface.ofCIface (H.sum E)` has the same ports and payloads as
`(QIface.ofCIface H).sum (QIface.ofCIface E)`. -/
abbrev qRelabelOfCIfaceSum (H E : CIface QSys) :
    QRelabel (QIface.ofCIface (H.sum E)) ((QIface.ofCIface H).sum (QIface.ofCIface E)) where
  f | .inl h => .inl h
    | .inr e => .inr e
  hQ j := by rcases j with h | e <;> rfl
  hqIn j := by rcases j with h | e <;> rfl
  hA j := by rcases j with h | e <;> rfl
  hqOut j := by rcases j with h | e <;> rfl

/-- `CIface.unsum` iso for classical resources (analogous to `unsumIso`). -/
def cUnsumIso {H E : CIface QSys} (R : AC.Resource (H.sum E).iface) :
    AC.Resource.Iso (R.restrict (CIface.sumRelabel H E)) (CIface.unsum R) where
  e := Iso.refl _
  init := by simp [AC.Resource.restrict, CIface.unsum]
  step j := by
    rcases j with h | e <;>
      simp [AC.Resource.restrict, CIface.unsum, CIface.sumRelabel]

/-- Exact simulation from `(HSystem.ofClassical init h).relabel (qRelabelOfCIfaceSum H E)` to
`CIface.unsum (h.res init)`. -/
def ofClassicalHEHom {H E : CIface QSys} {Ts : List (RegTy QSys)}
    (init : Eff (CIface.empty (C := QSys)) (Vals Ts))
    (h : CIface.Handler (CIface.empty (C := QSys)) (H.sum E) Ts) :
    AC.Resource.Hom
      (((HSystem.ofClassical init h).relabel (qRelabelOfCIfaceSum H E)).res.restrict
        (sumFlatRel (AC.Relabel.id H.iface) (AC.Relabel.id E.iface)))
      (CIface.unsum (h.res init)) :=
  (((HSystem.relabelIso (HSystem.ofClassical init h) (qRelabelOfCIfaceSum H E)).restrict _).trans
    ((AC.restrictRestrictIso _ _ _).trans
      (AC.restrictCongrIso _ (CIface.sumRelabel H E)
        (fun j => by rcases j with h | e <;> rfl) _))).toHom.comp
    (((HSystem.ofClassicalHom init h).restrict _).comp (cUnsumIso (h.res init)).toHom)

/-! ## `HSystem` bridges for `ACQuantum.Switch` and single-port `Unit` blockers -/

/-- Wrap a raw `AC.Resource P` as an `AC.Converter AC.Interface.empty P`. -/
def resToConv {P : AC.Interface QSys} (R : AC.Resource P) :
    AC.Converter (AC.Interface.empty (C := QSys)) P where
  State := R.State
  init := R.init
  answer j := .ret (R.step j)

/-- Evaluating a closed `HSystem`'s `stepM` at a fixed classical state `s` pushes `writeP s` inside
the input `AC.Register.case`. -/
theorem hsys_atState_stepM {I : QIface QSys} (R : HSystem (QIface.empty (C := QSys)) I)
    (j : I.Port) (s : R.S) :
    letI := R.canS
    (I.iface.In j ◁ writeP s R.Q) ≫ R.stepM j =
      AC.Register.case (L := 𝟙_ QSys) (R := I.qInObj j ⊗ R.Q)
        (((packQIso (I.Q j) (I.qIn j)).hom ▷ R.Q) ≫
          (α_ (AC.reg QSys (I.Q j)) (I.qInObj j) R.Q).hom ≫ (λ_ _).inv)
        (fun q => (λ_ (I.qInObj j ⊗ R.Q)).hom ≫
          (R.handle j q s).eval fun r => writeQ r.1 (I.qOut j) ⊗ₘ writeP r.2 R.Q) := by
  let _ := R.canS
  unfold HSystem.stepM
  rw [AC.Register.comp_case]
  have e1 : (I.iface.In j ◁ writeP s R.Q) ≫
      ((packQIso (I.Q j) (I.qIn j)).hom ▷ (AC.reg QSys R.S ⊗ R.Q)) ≫
      (α_ (AC.reg QSys (I.Q j)) (I.qInObj j) (AC.reg QSys R.S ⊗ R.Q)).hom ≫ (λ_ _).inv =
      (((packQIso (I.Q j) (I.qIn j)).hom ▷ R.Q) ≫
        (α_ (AC.reg QSys (I.Q j)) (I.qInObj j) R.Q).hom ≫ (λ_ _).inv) ≫
      (𝟙 (𝟙_ QSys) ⊗ₘ (AC.reg QSys (I.Q j) ◁ (I.qInObj j ◁ writeP s R.Q))) := by
    simp only [id_tensorHom, Category.assoc]
    rw [whisker_exchange_assoc, ← leftUnitor_inv_naturality, ← associator_naturality_right_assoc]
  rw [e1, AC.Register.case_context]
  congr 1; funext q
  simp only [id_tensorHom]
  rw [AC.Register.comp_case]
  have e2 : (𝟙_ QSys ◁ (I.qInObj j ◁ writeP s R.Q)) ≫ (λ_ _).hom =
      (λ_ (I.qInObj j ⊗ R.Q)).hom ≫
      (I.qInObj j ◁ ((λ_ R.Q).inv ≫ (AC.Register.point s ▷ R.Q))) := by
    rw [leftUnitor_naturality]; rfl
  rw [e2, ← AC.Register.comp_case, AC.Register.case_point]

/-- Supermartingale bound for a single `AC.Register.case` branch sum from a per-query bound. -/
theorem expectV_case_hsys_le {I : QIface QSys} {S : Type} [Finite S] [Nonempty S] {Q : QSys}
    (V : S → ℝ) (j : I.Port) (s : S) (A : QSys)
    (M : Matrix ((A ⊗ I.iface.In j) ⊗ Q : QSys) ((A ⊗ I.iface.In j) ⊗ Q : QSys) ℂ)
    (hM : M.PosSemidef)
    (branch : I.Q j → (I.qInObj j ⊗ Q ⟶ I.iface.Out j ⊗ (AC.reg QSys S ⊗ Q)))
    (hq : ∀ (q : I.Q j)
      (N : Matrix ((A ⊗ 𝟙_ QSys) ⊗ (I.qInObj j ⊗ Q) : QSys) ((A ⊗ 𝟙_ QSys) ⊗ (I.qInObj j ⊗ Q) : QSys) ℂ),
      N.PosSemidef →
      expectV V (mm (((ρ_ A).hom ▷ (I.qInObj j ⊗ Q)) ≫
          (A ◁ branch q) ≫
          (α_ A (I.iface.Out j) (AC.reg QSys S ⊗ Q)).inv) N) ≤ V s * N.trace.re) :
    letI := I.canQ j
    expectV V (mm ((α_ A (I.iface.In j) Q).hom ≫
        (A ◁ AC.Register.case (L := 𝟙_ QSys) (R := I.qInObj j ⊗ Q)
          (((packQIso (I.Q j) (I.qIn j)).hom ▷ Q) ≫
            (α_ (AC.reg QSys (I.Q j)) (I.qInObj j) Q).hom ≫ (λ_ _).inv)
          (fun q => (λ_ (I.qInObj j ⊗ Q)).hom ≫ branch q)) ≫
        (α_ A (I.iface.Out j) (AC.reg QSys S ⊗ Q)).inv) M) ≤
      V s * M.trace.re := by
  let _ := Fintype.ofFinite S
  let _ := Classical.decEq S
  let _ := I.canQ j
  set f0 : I.iface.In j ⊗ Q ⟶ 𝟙_ QSys ⊗ (AC.reg QSys (I.Q j) ⊗ (I.qInObj j ⊗ Q)) :=
    ((packQIso (I.Q j) (I.qIn j)).hom ▷ Q) ≫
      (α_ (AC.reg QSys (I.Q j)) (I.qInObj j) Q).hom ≫ (λ_ _).inv
  rw [AC.Register.whiskerLeft_case, ← Category.assoc, AC.Register.comp_case, AC.Register.case_comp]
  set f1 : (A ⊗ I.iface.In j) ⊗ Q ⟶ (A ⊗ 𝟙_ QSys) ⊗ (AC.reg QSys (I.Q j) ⊗ (I.qInObj j ⊗ Q)) :=
    (α_ A (I.iface.In j) Q).hom ≫ (A ◁ f0) ≫ (α_ A (𝟙_ QSys) _).inv
  have hcase :
      mm (AC.Register.case (L := A ⊗ 𝟙_ QSys) (R := I.qInObj j ⊗ Q) f1
        (fun q => ((α_ A (𝟙_ QSys) (I.qInObj j ⊗ Q)).hom ≫
          (A ◁ ((λ_ (I.qInObj j ⊗ Q)).hom ≫ branch q))) ≫
          (α_ A (I.iface.Out j) (AC.reg QSys S ⊗ Q)).inv)) M =
      ∑ q : AC.reg QSys (I.Q j),
        mm (((ρ_ A).hom ▷ (I.qInObj j ⊗ Q)) ≫
          (A ◁ branch q) ≫
          (α_ A (I.iface.Out j) (AC.reg QSys S ⊗ Q)).inv)
          (select (L := A ⊗ 𝟙_ QSys) (R := I.qInObj j ⊗ Q) q (mm f1 M)) := by
    rw [register_case]
    simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 2
    have hr : (α_ A (𝟙_ QSys) (I.qInObj j ⊗ Q)).hom ≫ (A ◁ (λ_ (I.qInObj j ⊗ Q)).hom) =
        (ρ_ A).hom ▷ (I.qInObj j ⊗ Q) := by monoidal
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% hr]
  rw [hcase, expectV_sum]
  let _ := (A ⊗ 𝟙_ QSys : QSys).fintype
  let _ := (I.qInObj j ⊗ Q : QSys).fintype
  calc ∑ q : AC.reg QSys (I.Q j), expectV V _
      ≤ ∑ q : AC.reg QSys (I.Q j),
          V s * (select (L := A ⊗ 𝟙_ QSys) (R := I.qInObj j ⊗ Q) q (mm f1 M)).trace.re := by
        refine Finset.sum_le_sum fun q _ => hq q _ ((mm_posSemidef f1 hM).submatrix _)
    _ = V s * (∑ q : AC.reg QSys (I.Q j),
          (select (L := A ⊗ 𝟙_ QSys) (R := I.qInObj j ⊗ Q) q (mm f1 M)).trace).re := by
        rw [← Finset.mul_sum, Complex.re_sum]
    _ = V s * (mm f1 M).trace.re := by
        congr 2
        simp only [Matrix.trace, Matrix.diag, select, MatrixMap.submatrix, LinearMap.coe_mk]
        have hL : ∑ q : AC.reg QSys (I.Q j),
              ∑ p : (A ⊗ 𝟙_ QSys : QSys).carrier × (I.qInObj j ⊗ Q : QSys).carrier,
                mm f1 M (p.1, q, p.2) (p.1, q, p.2) =
            ∑ l : (A ⊗ 𝟙_ QSys : QSys), ∑ q : AC.reg QSys (I.Q j), ∑ rq : (I.qInObj j ⊗ Q : QSys),
              mm f1 M (l, q, rq) (l, q, rq) := by
          simp_rw [Fintype.sum_prod_type]; exact Finset.sum_comm
        have hR : ∑ p : (A ⊗ 𝟙_ QSys : QSys).carrier × ((AC.reg QSys (I.Q j)).carrier × (I.qInObj j ⊗ Q : QSys).carrier),
              mm f1 M p p =
            ∑ l : (A ⊗ 𝟙_ QSys : QSys), ∑ q : AC.reg QSys (I.Q j), ∑ rq : (I.qInObj j ⊗ Q : QSys),
              mm f1 M (l, q, rq) (l, q, rq) := by
          simp_rw [Fintype.sum_prod_type]
        exact hL.trans hR.symm
    _ = V s * M.trace.re := by rw [(f1 : CPTPMap _ _ ℂ).TP M]

/-- Helper: `expectV` of a single pure/map `HProg` output `(a, s')` equals `V s' * N.trace.re`. -/
theorem expectV_branch_pure {I : QIface QSys} (R : HSystem (QIface.empty (C := QSys)) I)
    [Fintype R.S] [DecidableEq R.S] [Nonempty R.S]
    (V : R.S → ℝ) (j : I.Port) (A : QSys)
    (f : I.qInObj j ⊗ R.Q ⟶ I.qOutObj j ⊗ R.Q) (a : I.A j) (s' : R.S)
    (N : Matrix ((A ⊗ 𝟙_ QSys) ⊗ (I.qInObj j ⊗ R.Q) : QSys) ((A ⊗ 𝟙_ QSys) ⊗ (I.qInObj j ⊗ R.Q) : QSys) ℂ) :
    letI := R.canS
    letI := I.canA j
    expectV V (mm (((ρ_ A).hom ▷ (I.qInObj j ⊗ R.Q)) ≫
        (A ◁ (f ≫ (writeQ a (I.qOut j) ⊗ₘ writeP s' R.Q))) ≫
        (α_ A (I.iface.Out j) (AC.reg QSys R.S ⊗ R.Q)).inv) N) =
      V s' * N.trace.re := by
  let _ := R.canS
  let _ := I.canA j
  have hfac :
      ((ρ_ A).hom ▷ (I.qInObj j ⊗ R.Q)) ≫
      (A ◁ (f ≫ (writeQ a (I.qOut j) ⊗ₘ writeP s' R.Q))) ≫
      (α_ A (I.iface.Out j) (AC.reg QSys R.S ⊗ R.Q)).inv =
      (((ρ_ A).hom ▷ (I.qInObj j ⊗ R.Q)) ≫
        (A ◁ (f ≫ (writeQ a (I.qOut j) ▷ R.Q))) ≫ (α_ A (I.iface.Out j) R.Q).inv) ≫
      ((A ⊗ I.iface.Out j) ◁ writeP s' R.Q) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      associator_inv_naturality_right]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hfac, expectV_mm_writeP]

/-- Every leaf value returned by a closed `HProg` satisfies predicate `P`. -/
def HProgAll {α : Type} (P : α → Prop) :
    {A B : QSys} → HProg (QIface.empty (C := QSys)) A B α → Prop
  | _, _, .pure r => P r
  | _, _, .map _ k => HProgAll P k
  | _, _, .draw _ _ _ _ k => ∀ y, HProgAll P (k y)
  | _, _, .meas _ _ _ k => ∀ y, HProgAll P (k y)
  | _, _, .ask j _ _ _ => j.elim

private theorem blk_hprog_eval_eq_zero_aux {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [CanHold QSys X] {A_out Q_out : QSys}
    (s' : X) (A_ext : QSys) :
    ∀ {Q_in Q_mid : QSys} {α : Type}
      (p : HProg (QIface.empty (C := QSys)) Q_in Q_mid α)
      (P : α → Prop)
      (K : α → (Q_mid ⟶ A_out ⊗ (AC.reg QSys X ⊗ Q_out)))
      (_hK : ∀ r, P r → ∀ {A_src : QSys} (f : A_src ⟶ A_ext ⊗ Q_mid) (M : Matrix A_src A_src ℂ),
        blk (A := A_ext ⊗ A_out) (Q := Q_out) s'
          (mm (f ≫ (A_ext ◁ K r) ≫ (α_ A_ext A_out (AC.reg QSys X ⊗ Q_out)).inv) M) = 0)
      {A_src : QSys} (f : A_src ⟶ A_ext ⊗ Q_in),
      HProgAll P p →
      ∀ (M : Matrix A_src A_src ℂ),
        blk (A := A_ext ⊗ A_out) (Q := Q_out) s'
          (mm (f ≫ (A_ext ◁ p.eval K) ≫ (α_ A_ext A_out (AC.reg QSys X ⊗ Q_out)).inv) M) = 0 := by
  intro Q_in Q_mid α p
  induction p with
  | pure r =>
    intro P K hK A_src f hP M
    simp only [HProg.eval_pure]
    exact hK r hP f M
  | map m k ih =>
    intro P K hK A_src f hP M
    simp only [HProg.eval_map, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have h := ih P K hK (f ≫ (A_ext ◁ m)) hP M
    simpa only [Category.assoc] using h
  | draw Z fZ nZ hZ k ih =>
    intro P K hK A_src f hP M
    let _ := fZ; let _ := nZ; let _ := hZ
    simp only [HProg.eval_draw]
    rw [sample_whiskerLeft, sample_comp_hom, comp_sample_hom, mm_sample, LinearMap.smul_apply,
      LinearMap.sum_apply, map_smul, map_sum]
    suffices h0 : ∑ z : Z, blk (A := A_ext ⊗ A_out) (Q := Q_out) s'
        (mm (f ≫ (A_ext ◁ (k z).eval K) ≫
          (α_ A_ext A_out (AC.reg QSys X ⊗ Q_out)).inv) M) = 0 by
      rw [h0, smul_zero]
    refine Finset.sum_eq_zero fun z _ => ih z P K hK f (hP z) M
  | meas Z hZ g k ih =>
    intro P K hK A_src f hP M
    let _ := hZ
    simp only [HProg.eval_meas]
    rw [AC.Register.whiskerLeft_case, AC.Register.case_comp, AC.Register.comp_case, register_case]
    simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [Category.assoc]
    exact ih z P K hK (α_ A_ext _ _).hom (hP z) _
  | ask j _ _ _ => exact j.elim

theorem blk_hprog_eval_eq_zero {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [CanHold QSys X] [CanHold QSys Y] {Q_out : QSys} (qOut : Option QSys)
    (P : X → Prop) (s' : X) (hs' : ¬ P s') (A_ext : QSys)
    {Q_in : QSys}
    (p : HProg (QIface.empty (C := QSys)) Q_in (qObj qOut ⊗ Q_out) (Y × X))
    {A_src : QSys} (f : A_src ⟶ A_ext ⊗ Q_in) (hP : HProgAll (fun r : Y × X => P r.2) p)
    (M : Matrix A_src A_src ℂ) :
    blk (A := A_ext ⊗ packQ Y qOut) (Q := Q_out) s'
      (mm (f ≫ (A_ext ◁ p.eval fun r => writeQ r.1 qOut ⊗ₘ writeP r.2 Q_out) ≫
        (α_ A_ext (packQ Y qOut) (AC.reg QSys X ⊗ Q_out)).inv) M) = 0 := by
  refine blk_hprog_eval_eq_zero_aux s' A_ext p (fun r : Y × X => P r.2)
    (fun r => writeQ r.1 qOut ⊗ₘ writeP r.2 Q_out) (fun r hr A_src' f' M' => ?_) f hP M
  have hne : s' ≠ r.2 := fun h => hs' (h ▸ hr)
  have hfact : f' ≫ (A_ext ◁ (writeQ r.1 qOut ⊗ₘ writeP r.2 Q_out)) ≫
      (α_ A_ext (packQ Y qOut) (AC.reg QSys X ⊗ Q_out)).inv =
      (f' ≫ (A_ext ◁ (writeQ r.1 qOut ▷ Q_out)) ≫ (α_ A_ext (packQ Y qOut) Q_out).inv) ≫
        ((A_ext ⊗ packQ Y qOut) ◁ writeP r.2 Q_out) := by
    simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right]
  rw [hfact, mm_comp_apply, writeP_eq_atState, ← inject_eq_mm_atState, blk_inject_ne hne]

theorem blk_stepMM_hsys_eq_zero {I : QIface QSys}
    (R : HSystem (QIface.empty (C := QSys)) I)
    [Fintype R.S] [DecidableEq R.S] [Nonempty R.S]
    (step : ∀ j, I.iface.In j ⊗ (AC.reg QSys R.S ⊗ R.Q) ⟶ I.iface.Out j ⊗ (AC.reg QSys R.S ⊗ R.Q))
    (hstep : ∀ j, step j = R.stepM j)
    (P : R.S → Prop) (j : I.Port) (s s' : R.S) (hs' : ¬ P s')
    (hP : ∀ q : I.Q j, HProgAll (fun r => P r.2) (R.handle j q s))
    (A : QSys)
    (M : Matrix ((A ⊗ I.iface.In j) ⊗ R.Q : QSys) ((A ⊗ I.iface.In j) ⊗ R.Q : QSys) ℂ) :
    blk (A := A ⊗ I.iface.Out j) (Q := R.Q) s'
      (stepMM step j A (inject (X := R.S) (A := A ⊗ I.iface.In j) (Q := R.Q) s M)) = 0 := by
  let _ := R.canS
  let _ := I.canQ j
  let _ := I.canA j
  rw [stepMM_inject_eq step j A s M, hstep j, ← writeP_eq_atState, hsys_atState_stepM R j s]
  rw [AC.Register.whiskerLeft_case, ← Category.assoc, AC.Register.comp_case, AC.Register.case_comp,
    register_case]
  simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hreassoc :
      ((α_ A (𝟙_ QSys) (I.qInObj j ⊗ R.Q)).hom ≫
          (A ◁ ((λ_ (I.qInObj j ⊗ R.Q)).hom ≫
            (R.handle j q s).eval fun r => writeQ r.1 (I.qOut j) ⊗ₘ writeP r.2 R.Q))) ≫
        (α_ A (I.iface.Out j) (AC.reg QSys R.S ⊗ R.Q)).inv =
      ((α_ A (𝟙_ QSys) (I.qInObj j ⊗ R.Q)).hom ≫ (A ◁ (λ_ (I.qInObj j ⊗ R.Q)).hom)) ≫
        (A ◁ ((R.handle j q s).eval fun r => writeQ r.1 (I.qOut j) ⊗ₘ writeP r.2 R.Q)) ≫
        (α_ A (I.iface.Out j) (AC.reg QSys R.S ⊗ R.Q)).inv := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hreassoc]
  set f_src := (α_ A (𝟙_ QSys) (I.qInObj j ⊗ R.Q)).hom ≫ (A ◁ (λ_ (I.qInObj j ⊗ R.Q)).hom)
  exact blk_hprog_eval_eq_zero (X := R.S) (Y := I.A j) (Q_out := R.Q) (I.qOut j) P s' hs' A
    (R.handle j q s) f_src (hP q) _

/-! ## Single-ask `Unit ↦ Unit` blocker relay collapse -/

theorem reg_eq_of_eq {X Y : Type} [CanHold QSys X] [CanHold QSys Y] (h : X = Y) :
    AC.reg QSys X = AC.reg QSys Y := by
  subst h; rfl

theorem packQ_eq_reg_unit {X : Type} [CanHold QSys X] {q : Option QSys}
    (hX : X = Unit) (hq : q = none) :
    AC.reg QSys Unit = packQ (C := QSys) X q := by
  subst hX; subst hq; rfl

theorem case_eq_unit {X : Type} [CanHold QSys X] (hX : X = Unit)
    {A L Rc D : QSys} (f : A ⟶ L ⊗ (AC.reg QSys X ⊗ Rc)) (k : X → (L ⊗ Rc ⟶ D)) :
    AC.Register.case f k =
      f ≫ (L ◁ (((eqToHom (reg_eq_of_eq hX) ≫ regUnitIso.hom) ▷ Rc) ≫ (λ_ Rc).hom)) ≫
        k (cast hX.symm ()) := by
  subst hX
  simpa only [eqToHom_refl, Category.id_comp, cast_eq] using case_unit f k

/-- Collapse of a single-ask `Unit ↦ Unit` `HProg` body run against any resource `R`. -/
theorem run_unit_single_ask {I : QIface QSys}
    (i₀ : I.Port) (hIQ : I.Q i₀ = Unit) (hIqIn : I.qIn i₀ = none)
    (hIA : I.A i₀ = Unit) (hIqOut : I.qOut i₀ = none)
    (pre₀ : 𝟙_ QSys ⊗ 𝟙_ QSys ⟶ 𝟙_ QSys)
    (pre : 𝟙_ QSys ⟶ 𝟙_ QSys ⊗ I.qInObj i₀)
    (post₁ : 𝟙_ QSys ⊗ I.qOutObj i₀ ⟶ 𝟙_ QSys)
    (post₂ : 𝟙_ QSys ⟶ 𝟙_ QSys ⊗ 𝟙_ QSys)
    (R : AC.Resource I.iface) :
    letI := I.canQ i₀
    letI := I.canA i₀
    let hIn : AC.reg QSys Unit = I.iface.In i₀ := packQ_eq_reg_unit hIQ hIqIn
    let hOut : AC.reg QSys Unit = I.iface.Out i₀ := packQ_eq_reg_unit hIA hIqOut
    let p : HProg I (𝟙_ QSys ⊗ 𝟙_ QSys) (𝟙_ QSys ⊗ 𝟙_ QSys) (Unit × Unit) :=
      HProg.map pre₀ <|
        HProg.ask (Q₂ := 𝟙_ QSys) i₀ (cast hIQ.symm ()) pre
          (fun _ => HProg.map post₁ (HProg.map post₂ (HProg.pure ((), ()))))
    (AC.reg QSys Unit ◁ writeP (C := QSys) () (𝟙_ QSys)) ▷ R.State ≫
      AC.run R (AC.Prog.case Unit (𝟙_ QSys) (𝟙_ QSys ⊗ (AC.reg QSys Unit ⊗ 𝟙_ QSys))
        (((packQIso Unit none).hom ▷ (AC.reg QSys Unit ⊗ 𝟙_ QSys)) ≫
          (α_ (AC.reg QSys Unit) (𝟙_ QSys) (AC.reg QSys Unit ⊗ 𝟙_ QSys)).hom ≫ (λ_ _).inv)
        (fun _ => AC.Prog.case Unit (𝟙_ QSys) (𝟙_ QSys) (λ_ _).hom
          (fun _ => p.toProg (fun r => writeQ r.1 none ⊗ₘ writeP r.2 (𝟙_ QSys))))) =
    AC.run R (.call i₀ (𝟙_ QSys) ((ρ_ (AC.reg QSys Unit)).hom ≫ eqToHom hIn ≫ (λ_ _).inv)
      (.ret ((λ_ _).hom ≫ eqToHom hOut.symm ≫ (ρ_ (AC.reg QSys Unit)).inv))) ≫
      (AC.reg QSys Unit ◁ writeP (C := QSys) () (𝟙_ QSys)) ▷ R.State := by
  let _ := I.canQ i₀
  let _ := I.canA i₀
  intro hIn hOut p
  simp only [AC.run, HProg.toProg, HProg.toProgK, AC.Prog.precomp, p, writeQ_none, writeP,
    case_unit, Category.assoc]
  have hpre :
      ((AC.reg QSys Unit ◁ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys))) ▷ R.State) ≫
        ((((packQIso Unit none).hom ▷ (AC.reg QSys Unit ⊗ 𝟙_ QSys)) ≫
          (α_ (AC.reg QSys Unit) (𝟙_ QSys) (AC.reg QSys Unit ⊗ 𝟙_ QSys)).hom ≫ (λ_ _).inv) ▷ R.State) ≫
        (α_ (𝟙_ QSys) _ R.State).hom ≫ (𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) _ R.State).hom) ≫
        (𝟙_ QSys ◁ ((regUnitIso.hom ▷ _) ≫ (λ_ _).hom)) ≫
        (α_ (𝟙_ QSys) _ R.State).inv ≫ ((λ_ _).hom ▷ R.State) ≫
        (α_ (𝟙_ QSys) _ R.State).hom ≫ (𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) _ R.State).hom) ≫
        (𝟙_ QSys ◁ ((regUnitIso.hom ▷ _) ≫ (λ_ _).hom)) ≫
        (α_ (𝟙_ QSys) _ R.State).inv ≫
        ((pre₀ ≫ pre ≫ (𝟙_ QSys ◁ writeQ (cast hIQ.symm ()) (I.qIn i₀))) ▷ R.State) ≫
        (α_ (𝟙_ QSys) (I.iface.In i₀) R.State).hom =
      (((ρ_ (AC.reg QSys Unit)).hom ≫ eqToHom hIn ≫ (λ_ (I.iface.In i₀)).inv) ▷ R.State) ≫
        (α_ (𝟙_ QSys) (I.iface.In i₀) R.State).hom := by
    have hunit : ∀ (f g : AC.reg QSys Unit ⊗ 𝟙_ QSys ⟶ 𝟙_ QSys ⊗ I.iface.In i₀),
        f ▷ R.State ≫ (α_ (𝟙_ QSys) (I.iface.In i₀) R.State).hom =
          g ▷ R.State ≫ (α_ (𝟙_ QSys) (I.iface.In i₀) R.State).hom := by
      intro f g
      have hfg : f = g := by
        let eCod : 𝟙_ QSys ⊗ I.iface.In i₀ ≅ 𝟙_ QSys :=
          (λ_ (I.iface.In i₀)).trans ((eqToIso hIn.symm).trans regUnitIso)
        have h1 : f ≫ eCod.hom = g ≫ eCod.hom :=
          (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm
        exact (cancel_mono eCod.hom).mp h1
      rw [hfg]
    have hL :
        ((AC.reg QSys Unit ◁ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys))) ▷ R.State) ≫
          ((((packQIso Unit none).hom ▷ (AC.reg QSys Unit ⊗ 𝟙_ QSys)) ≫
            (α_ (AC.reg QSys Unit) (𝟙_ QSys) (AC.reg QSys Unit ⊗ 𝟙_ QSys)).hom ≫ (λ_ _).inv) ▷ R.State) ≫
          (α_ (𝟙_ QSys) _ R.State).hom ≫ (𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) _ R.State).hom) ≫
          (𝟙_ QSys ◁ ((regUnitIso.hom ▷ _) ≫ (λ_ _).hom)) ≫
          (α_ (𝟙_ QSys) _ R.State).inv ≫ ((λ_ _).hom ▷ R.State) ≫
          (α_ (𝟙_ QSys) _ R.State).hom ≫ (𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) _ R.State).hom) ≫
          (𝟙_ QSys ◁ ((regUnitIso.hom ▷ _) ≫ (λ_ _).hom)) ≫
          (α_ (𝟙_ QSys) _ R.State).inv ≫
          ((pre₀ ≫ pre ≫ (𝟙_ QSys ◁ writeQ (cast hIQ.symm ()) (I.qIn i₀))) ▷ R.State) =
        (((AC.reg QSys Unit ◁ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys))) ≫
          ((packQIso Unit none).hom ▷ (AC.reg QSys Unit ⊗ 𝟙_ QSys)) ≫
          (α_ (AC.reg QSys Unit) (𝟙_ QSys) (AC.reg QSys Unit ⊗ 𝟙_ QSys)).hom ≫ (λ_ _).inv ≫
          (𝟙_ QSys ◁ ((regUnitIso.hom ▷ _) ≫ (λ_ _).hom)) ≫ (λ_ _).hom ≫
          (𝟙_ QSys ◁ ((regUnitIso.hom ▷ _) ≫ (λ_ _).hom)) ≫
          pre₀ ≫ pre ≫ (𝟙_ QSys ◁ writeQ (cast hIQ.symm ()) (I.qIn i₀))) ▷ R.State) := by
      have hmid : ∀ (X : QSys),
          (α_ (𝟙_ QSys) (AC.reg QSys Unit ⊗ X) R.State).hom ≫
            (𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) X R.State).hom) ≫
            (𝟙_ QSys ◁ ((regUnitIso.hom ▷ (X ⊗ R.State)) ≫ (λ_ (X ⊗ R.State)).hom)) ≫
            (α_ (𝟙_ QSys) X R.State).inv =
          (𝟙_ QSys ◁ ((regUnitIso.hom ▷ X) ≫ (λ_ X).hom)) ▷ R.State := by
        intro X
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc (𝟙_ QSys) (α_ (AC.reg QSys Unit) X R.State).hom,
          ← associator_naturality_left, MonoidalCategory.whiskerLeft_comp_assoc]
        have h1 : (α_ (𝟙_ QSys) (AC.reg QSys Unit ⊗ X) R.State).hom ≫
            (𝟙_ QSys ◁ (regUnitIso.hom ▷ X ▷ R.State)) =
            ((𝟙_ QSys ◁ (regUnitIso.hom ▷ X)) ▷ R.State) ≫ (α_ (𝟙_ QSys) (𝟙_ QSys ⊗ X) R.State).hom := by
          rw [associator_naturality_middle]
        rw [reassoc_of% h1]
        congr 1; monoidal
      rw [reassoc_of% (hmid _), reassoc_of% (hmid _)]
      simp only [comp_whiskerRight, Category.assoc]
    rw [reassoc_of% hL]
    exact hunit _ _
  have hpost :
      (α_ (𝟙_ QSys) (I.iface.Out i₀) R.State).inv ≫
        (((𝟙_ QSys ◁ (packQIso (I.A i₀) (I.qOut i₀)).hom) ▷ R.State) ≫
          (α_ (𝟙_ QSys) (AC.reg QSys (I.A i₀) ⊗ I.qOutObj i₀) R.State).hom ≫
          (𝟙_ QSys ◁ (α_ (AC.reg QSys (I.A i₀)) (I.qOutObj i₀) R.State).hom)) ≫
        (𝟙_ QSys ◁ ((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ (I.qOutObj i₀ ⊗ R.State) ≫
          (λ_ (I.qOutObj i₀ ⊗ R.State)).hom)) ≫
        (α_ (𝟙_ QSys) (I.qOutObj i₀) R.State).inv ≫
        ((post₁ ≫ post₂ ≫
          (AC.Register.point () ⊗ₘ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys)))) ▷ R.State) =
      (α_ (𝟙_ QSys) (I.iface.Out i₀) R.State).inv ≫
        (((λ_ (I.iface.Out i₀)).hom ≫ eqToHom hOut.symm ≫ (ρ_ (AC.reg QSys Unit)).inv ≫
          (AC.reg QSys Unit ◁ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys)))) ▷ R.State) := by
    have hR :
        (((𝟙_ QSys ◁ (packQIso (I.A i₀) (I.qOut i₀)).hom) ▷ R.State) ≫
          (α_ (𝟙_ QSys) (AC.reg QSys (I.A i₀) ⊗ I.qOutObj i₀) R.State).hom ≫
          (𝟙_ QSys ◁ (α_ (AC.reg QSys (I.A i₀)) (I.qOutObj i₀) R.State).hom)) ≫
        (𝟙_ QSys ◁ ((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ (I.qOutObj i₀ ⊗ R.State) ≫
          (λ_ (I.qOutObj i₀ ⊗ R.State)).hom)) ≫
        (α_ (𝟙_ QSys) (I.qOutObj i₀) R.State).inv ≫
        ((post₁ ≫ post₂ ≫
          (AC.Register.point () ⊗ₘ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys)))) ▷ R.State) =
        (((𝟙_ QSys ◁ (packQIso (I.A i₀) (I.qOut i₀)).hom) ≫
          (𝟙_ QSys ◁ (((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ I.qOutObj i₀) ≫ (λ_ (I.qOutObj i₀)).hom)) ≫
          post₁ ≫ post₂ ≫
          (AC.Register.point () ⊗ₘ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys)))) ▷ R.State) := by
      have hmid :
          (α_ (𝟙_ QSys) (AC.reg QSys (I.A i₀) ⊗ I.qOutObj i₀) R.State).hom ≫
            (𝟙_ QSys ◁ (α_ (AC.reg QSys (I.A i₀)) (I.qOutObj i₀) R.State).hom) ≫
            (𝟙_ QSys ◁ (((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ (I.qOutObj i₀ ⊗ R.State)) ≫
              (λ_ (I.qOutObj i₀ ⊗ R.State)).hom)) ≫
            (α_ (𝟙_ QSys) (I.qOutObj i₀) R.State).inv =
          (𝟙_ QSys ◁ (((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ I.qOutObj i₀) ≫
            (λ_ (I.qOutObj i₀)).hom)) ▷ R.State := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc (𝟙_ QSys) (α_ (AC.reg QSys (I.A i₀)) (I.qOutObj i₀) R.State).hom,
          ← associator_naturality_left, MonoidalCategory.whiskerLeft_comp_assoc]
        have h1 : (α_ (𝟙_ QSys) (AC.reg QSys (I.A i₀) ⊗ I.qOutObj i₀) R.State).hom ≫
            (𝟙_ QSys ◁ ((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ I.qOutObj i₀ ▷ R.State)) =
            ((𝟙_ QSys ◁ ((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ I.qOutObj i₀)) ▷ R.State) ≫
            (α_ (𝟙_ QSys) (𝟙_ QSys ⊗ I.qOutObj i₀) R.State).hom := by
          rw [associator_naturality_middle]
        rw [reassoc_of% h1, comp_whiskerRight]
        monoidal
      simp only [Category.assoc]
      rw [reassoc_of% hmid]
      simp only [comp_whiskerRight, Category.assoc]
    have hunit2 : ∀ (f g : 𝟙_ QSys ⊗ I.iface.Out i₀ ⟶ AC.reg QSys Unit ⊗ (AC.reg QSys Unit ⊗ 𝟙_ QSys)),
        f = g := by
      intro f g
      let eCod : AC.reg QSys Unit ⊗ (AC.reg QSys Unit ⊗ 𝟙_ QSys) ≅ 𝟙_ QSys :=
        (AC.reg QSys Unit ◁ᵢ ((ρ_ (AC.reg QSys Unit)).trans regUnitIso)).trans
          ((ρ_ (AC.reg QSys Unit)).trans regUnitIso)
      exact (cancel_mono eCod.hom).mp
        ((AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm)
    simp only [Category.assoc] at hR ⊢
    rw [hR]
    exact congrArg ((α_ (𝟙_ QSys) (I.iface.Out i₀) R.State).inv ≫ ·)
      (congrArg (· ▷ R.State) (hunit2 _ _))
  rw [case_eq_unit hIA]
  simp only [Category.assoc]
  rw [reassoc_of% hpre]
  simp only [comp_whiskerRight, Category.assoc] at hpost ⊢
  rw [hpost]

/-! ## Recursive `QBasis` extensionality (`qroute`) and hybrid step evaluation (`hprog_simp`) -/

private theorem matrix_linearMap_ext {I : Type} [Fintype I] [DecidableEq I]
    {V : Type} [AddCommMonoid V] [Module ℂ V] (L₁ L₂ : Matrix I I ℂ →ₗ[ℂ] V)
    (h : ∀ i j : I, L₁ (Matrix.single i j (1 : ℂ)) = L₂ (Matrix.single i j (1 : ℂ))) :
    L₁ = L₂ := by
  refine LinearMap.ext fun M => ?_
  rw [Matrix.matrix_eq_sum_single M, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) := by
    ext a b; simp [Matrix.single_apply]
  rw [hs, map_smul, map_smul, h i j]

/-- Typeclass decomposing any `QSys` object (arbitrary combinations of `𝟙_ QSys`, `X ⊗ Y`,
`AC.reg QSys Unit`, and atomic `QSys` objects) into `qkron` products of `unitMat` and matrix units. -/
class QBasis (A : QSys) where
  /-- Index type for basis elements of `A`. -/
  Idx : Type
  /-- Basis matrix `(i, j) ↦ |i⟩⟨j|` expressed as a `qkron` tree of `unitMat` and `Matrix.single`. -/
  mat : Idx → Idx → Matrix A A ℂ
  /-- Linear maps out of `Matrix A A ℂ` are determined by their values on `mat i j`. -/
  lin_ext : ∀ {V : Type} [AddCommMonoid V] [Module ℂ V] (L₁ L₂ : Matrix A A ℂ →ₗ[ℂ] V),
    (∀ i j : Idx, L₁ (mat i j) = L₂ (mat i j)) → L₁ = L₂

private def compQkronLeft {X Y : QSys} {V : Type} [AddCommMonoid V] [Module ℂ V]
    (L : Matrix (X ⊗ Y) (X ⊗ Y) ℂ →ₗ[ℂ] V) (N : Matrix Y Y ℂ) : Matrix X X ℂ →ₗ[ℂ] V where
  toFun M := L (qkron M N)
  map_add' M₁ M₂ := by simp [qkron, Matrix.add_kronecker]
  map_smul' c M := by simp [qkron, Matrix.smul_kronecker]

private def compQkronRight {X Y : QSys} {V : Type} [AddCommMonoid V] [Module ℂ V]
    (L : Matrix (X ⊗ Y) (X ⊗ Y) ℂ →ₗ[ℂ] V) (M : Matrix X X ℂ) : Matrix Y Y ℂ →ₗ[ℂ] V where
  toFun N := L (qkron M N)
  map_add' N₁ N₂ := by simp [qkron, Matrix.kronecker_add]
  map_smul' c N := by simp [qkron, Matrix.kronecker_smul]

instance qbasisUnit : QBasis (𝟙_ QSys) where
  Idx := Unit
  mat _ _ := unitMat
  lin_ext L₁ L₂ h := by
    let _ := (𝟙_ QSys).fintype; let _ := (𝟙_ QSys).decEq
    exact matrix_linearMap_ext L₁ L₂ fun ⟨⟩ ⟨⟩ => h () ()

instance qbasisRegUnit : QBasis (AC.reg QSys Unit) where
  Idx := Unit
  mat _ _ := Matrix.single () () (1 : ℂ)
  lin_ext L₁ L₂ h := by
    let _ := (AC.reg QSys Unit).fintype; let _ := (AC.reg QSys Unit).decEq
    exact matrix_linearMap_ext L₁ L₂ fun ⟨⟩ ⟨⟩ => h () ()

instance qbasisTensor (X Y : QSys) [bx : QBasis X] [by_ : QBasis Y] : QBasis (X ⊗ Y) where
  Idx := bx.Idx × by_.Idx
  mat p p' := qkron (bx.mat p.1 p'.1) (by_.mat p.2 p'.2)
  lin_ext L₁ L₂ h := by
    let _ := (X ⊗ Y).fintype; let _ := (X ⊗ Y).decEq
    have hY : ∀ (i i' : bx.Idx) (MY : Matrix Y Y ℂ),
        L₁ (qkron (bx.mat i i') MY) = L₂ (qkron (bx.mat i i') MY) := fun i i' =>
      DFunLike.congr_fun
        (by_.lin_ext (compQkronRight L₁ (bx.mat i i')) (compQkronRight L₂ (bx.mat i i'))
          fun j j' => h (i, j) (i', j'))
    have hXY : ∀ (MX : Matrix X X ℂ) (MY : Matrix Y Y ℂ),
        L₁ (qkron MX MY) = L₂ (qkron MX MY) := fun MX MY =>
      DFunLike.congr_fun
        (bx.lin_ext (compQkronLeft L₁ MY) (compQkronLeft L₂ MY) fun i i' => hY i i' MY) MX
    exact matrix_linearMap_ext L₁ L₂ fun ⟨x, y⟩ ⟨x', y'⟩ => by
      rw [single_pair_qkron]; exact hXY _ _

instance (priority := low) qbasisAtom (A : QSys) : QBasis A where
  Idx := A.carrier
  mat a a' := Matrix.single a a' (1 : ℂ)
  lin_ext L₁ L₂ h := by
    let _ := A.fintype; let _ := A.decEq
    exact matrix_linearMap_ext L₁ L₂ h

/-- Arbitrary-shape `QSys` morphism extensionality on `qkron` trees of `unitMat` and `Matrix.single`. -/
theorem hom_ext_qbasis {A Z : QSys} [b : QBasis A] {f g : A ⟶ Z}
    (h : ∀ i j : b.Idx, mm f (b.mat i j) = mm g (b.mat i j)) : f = g :=
  QSys.hom_ext <| b.lin_ext (mm f) (mm g) h

theorem hom_ext_single {X Z : QSys} {f g : X ⟶ Z}
    (h : ∀ (x x' : X), mm f (Matrix.single x x' (1 : ℂ)) = mm g (Matrix.single x x' (1 : ℂ))) :
    f = g :=
  QSys.hom_ext <| mm_ext h

@[simp] theorem trace_unitMat : (unitMat : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ).trace = 1 := by
  simp [unitMat, Matrix.trace, Matrix.diag]; rfl

@[simp] theorem trace_single (X : QSys) (a b : X) :
    (Matrix.single a b (1 : ℂ) : Matrix X X ℂ).trace = if a = b then (1 : ℂ) else 0 := by
  have := X.fintype; have := X.decEq
  by_cases h : a = b
  · subst h; simp [Matrix.trace_single_eq_same]
  · simp only [h, ↓reduceIte, Matrix.trace, Matrix.diag, Matrix.single_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    · exact (h (hi.1.trans hi.2.symm)).elim
    · rfl

@[simp] theorem trace_qkron (X Y : QSys) (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) :
    @Matrix.trace (X ⊗ Y : QSys).carrier ℂ (X ⊗ Y : QSys).fintype _ (qkron A B) =
      A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, qkron, Matrix.kroneckerMap_apply, sum_qsys_tensor,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

@[simp] theorem trace_mm_tp {X Y : QSys} (f : X ⟶ Y) (M : Matrix X X ℂ) :
    (mm f M).trace = M.trace :=
  (f : CPTPMap X Y ℂ).TP M

@[simp] theorem mm_eqToHom_self {X : QSys} (h : X = X) (M : Matrix X X ℂ) :
    mm (eqToHom h) M = M := by
  simp [eqToHom_refl]

@[simp] theorem select_qkron {L R : QSys} {X : Type} [CanHold QSys X] (x : X)
    (A : Matrix L L ℂ) (B : Matrix (AC.reg QSys X) (AC.reg QSys X) ℂ) (C : Matrix R R ℂ) :
    QSys.select (L := L) (R := R) x
      (qkron (X := L) (Y := (AC.reg QSys X ⊗ R : QSys)) A (qkron (X := AC.reg QSys X) (Y := R) B C)) =
      B x x • qkron A C := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  simp [QSys.select, qkron, Matrix.kroneckerMap_apply, mul_left_comm]

theorem writeQ_tensor_comp {Q : Option QSys} {Q₁ Q₂ D : QSys} {A : Type}
    [CanHold QSys A] (a : A) (f : Q₁ ⟶ Q₂) (g : Q₂ ⟶ D) :
    writeQ (C := QSys) a Q ⊗ₘ (f ≫ g) = (qObj Q ◁ f) ≫ (writeQ (C := QSys) a Q ⊗ₘ g) := by
  cases Q <;> rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp]

theorem step_written_comp {J : QIface QSys} (R : HSystem (QIface.empty (C := QSys)) J)
    (j : J.Port) (q : J.Q j) {Q₀ : QSys} (f : Q₀ ⟶ R.Q) (s : R.S) :
    letI := R.canS
    (writeQ (C := QSys) q (J.qIn j) ⊗ₘ (f ≫ writeP (C := QSys) s R.Q)) ≫ R.stepM j =
      (J.qInObj j ◁ f) ≫
        (R.handle j q s).eval fun r => writeQ r.1 (J.qOut j) ⊗ₘ writeP r.2 R.Q := by
  let _ := R.canS
  rw [writeQ_tensor_comp, Category.assoc, R.step_written]

theorem sample_congr {A B : QSys} {K : Type} [Fintype K] [Nonempty K] [CanHold QSys K]
    {f g : K → (A ⟶ B)} (h : ∀ k, f k = g k) :
    ACLang.sample (C := QSys) K f = ACLang.sample (C := QSys) K g :=
  congrArg (ACLang.sample K) (funext h)

theorem mm_eqToHom_trans {X Y Z : QSys} (h₁ : X = Y) (h₂ : Y = Z) (M : Matrix X X ℂ) :
    mm (eqToHom h₂) (mm (eqToHom h₁) M) = mm (eqToHom (h₁.trans h₂)) M := by
  subst h₁; subst h₂; simp [eqToHom_refl, QSys.mm_id]

attribute [qroute_simps]
  ACQuantum.Route.single_unit_eq_unitMat
  ACQuantum.Route.mm_comp_apply ACQuantum.Route.mm_id_apply'
  ACQuantum.Route.mm_tensorHom_apply ACQuantum.Route.mm_whiskerLeft_apply
  ACQuantum.Route.mm_whiskerRight_apply
  ACQuantum.Route.mm_associator_hom_apply ACQuantum.Route.mm_associator_inv_apply
  ACQuantum.Route.mm_leftUnitor_hom_apply ACQuantum.Route.mm_leftUnitor_inv_apply
  ACQuantum.Route.mm_rightUnitor_hom_apply ACQuantum.Route.mm_rightUnitor_inv_apply
  ACQuantum.Route.mm_braiding_hom_apply ACQuantum.Route.mm_braiding_inv_apply
  ACQuantum.Route.mm_writeP_apply ACQuantum.Route.mm_writeQ_none_apply
  ACQuantum.Route.mm_writeQ_some_apply
  ACQuantum.Route.mm_discard_comp ACQuantum.Route.mm_discard_unit
  ACQuantum.Route.mm_discard_single ACQuantum.Route.mm_discard_qkron
  ACQuantum.Route.mm_eqToHom_self ACQuantum.Route.mm_eqToHom_trans
  ACLang.QIface.qInObj ACLang.QIface.qOutObj ACLang.QIface.sum
  ACLang.QIface.ofCIface ACLang.qObj
  ACQuantum.Route.trace_unitMat ACQuantum.Route.trace_single
  ACQuantum.Route.trace_qkron ACQuantum.Route.trace_mm_tp
  ACQuantum.Route.select_qkron
  ACQuantum.Route.smul_qkron ACQuantum.Route.qkron_smul map_smul
  smul_smul one_smul zero_smul mul_one one_mul mul_zero zero_mul
  ite_true ite_false eqToHom_refl

/-- O(1)-per-node `simproc` that collapses any `eqToHom (h : X = Y)` where `X` and `Y` are
definitionally equal (e.g., `qInObj ... = 𝟙_ QSys`) to `𝟙 X` without ever calling `erw`/`kabstract`. -/
simproc [qroute_simps] eqToHom_defeq_refl (CategoryTheory.eqToHom _) := fun e => do
  let args := e.getAppArgs
  if args.size != 5 then return .continue
  let X := args[2]!
  let Y := args[3]!
  if ← Lean.Meta.isDefEq X Y then
    let idX ← Lean.Meta.mkAppM ``CategoryTheory.CategoryStruct.id #[X]
    let pf ← Lean.Meta.mkAppM ``CategoryTheory.eqToHom_refl #[X, args[4]!]
    return .done { expr := idX, proof? := some pf }
  return .continue

/-- **`qroute`**: decompose any `QSys` morphism equality `f = g` into its `QBasis` `qkron` components,
normalise all monoidal/discard/write/trace operations, and close commutative scalar factors. -/
syntax (name := qrouteTac) "qroute" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| qroute $[[$ls,*]]?) => do
    let extra := ls.map (·.getElems) |>.getD #[]
    `(tactic| (
      try dsimp only [ACLang.QIface.qInObj, ACLang.QIface.qOutObj, ACLang.QIface.sum,
        ACLang.QIface.ofCIface, ACLang.qObj, ACLang.cod, ACLang.codL, ACLang.codR]
      refine ACQuantum.Route.hom_ext_qbasis fun _qbi _qbj => ?_
      dsimp only [ACQuantum.Route.QBasis.mat]
      simp only [qroute_simps, $extra,*]
      try (congr 1; ring)))

/-! ## Targeted projection lemmas for `HSystem` combinators and `HProg` constructors -/

section HProgSimpLemmas

variable {I J K : QIface QSys}

theorem hsys_besideL_init (Y : HSystem I J) (R : HSystem (QIface.empty (C := QSys)) (I.sum K)) :
    (Y.besideL R).init =
      .map (λ_ (𝟙_ QSys)).inv ((Y.init.whiskerR (𝟙_ QSys)).bind fun sy =>
        (R.init.whiskerL Y.Q).bind fun sr => .pure (sy, sr)) := rfl

theorem hsys_besideL_handle_inl (Y : HSystem I J) (R : HSystem (QIface.empty (C := QSys)) (I.sum K))
    (j : J.Port) (q : J.Q j) (sy : Y.S) (sr : R.S) :
    (Y.besideL R).handle (.inl j) q (sy, sr) =
      .map (α_ (J.qInObj j) Y.Q R.Q).inv
        (((Y.handle j q sy).interp (R.relabel ⟨Sum.inl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩) sr).bind fun r =>
          .map (α_ (J.qOutObj j) Y.Q R.Q).hom (.pure (r.1.1, (r.1.2, r.2)))) := rfl

theorem hsys_besideL_handle_inr (Y : HSystem I J) (R : HSystem (QIface.empty (C := QSys)) (I.sum K))
    (k : K.Port) (q : K.Q k) (sy : Y.S) (sr : R.S) :
    (Y.besideL R).handle (.inr k) q (sy, sr) =
      .map ((α_ (K.qInObj k) Y.Q R.Q).inv ≫ ((β_ (K.qInObj k) Y.Q).hom ▷ R.Q) ≫
            (α_ Y.Q (K.qInObj k) R.Q).hom)
        (((R.handle (.inr k) q sr).whiskerL Y.Q).bind fun r =>
          .map ((α_ Y.Q (K.qOutObj k) R.Q).inv ≫ ((β_ (K.qOutObj k) Y.Q).inv ▷ R.Q) ≫
                (α_ (K.qOutObj k) Y.Q R.Q).hom)
            (.pure (r.1, (sy, r.2)))) := rfl

theorem hsys_besideR_init (Y : HSystem I J) (R : HSystem (QIface.empty (C := QSys)) (K.sum I)) :
    (Y.besideR R).init =
      .map (λ_ (𝟙_ QSys)).inv ((Y.init.whiskerR (𝟙_ QSys)).bind fun sy =>
        (R.init.whiskerL Y.Q).bind fun sr => .pure (sy, sr)) := rfl

theorem hsys_besideR_handle_inl (Y : HSystem I J) (R : HSystem (QIface.empty (C := QSys)) (K.sum I))
    (k : K.Port) (q : K.Q k) (sy : Y.S) (sr : R.S) :
    (Y.besideR R).handle (.inl k) q (sy, sr) =
      .map ((α_ (K.qInObj k) Y.Q R.Q).inv ≫ ((β_ (K.qInObj k) Y.Q).hom ▷ R.Q) ≫
            (α_ Y.Q (K.qInObj k) R.Q).hom)
        (((R.handle (.inl k) q sr).whiskerL Y.Q).bind fun r =>
          .map ((α_ Y.Q (K.qOutObj k) R.Q).inv ≫ ((β_ (K.qOutObj k) Y.Q).inv ▷ R.Q) ≫
                (α_ (K.qOutObj k) Y.Q R.Q).hom)
            (.pure (r.1, (sy, r.2)))) := rfl

theorem hsys_besideR_handle_inr (Y : HSystem I J) (R : HSystem (QIface.empty (C := QSys)) (K.sum I))
    (j : J.Port) (q : J.Q j) (sy : Y.S) (sr : R.S) :
    (Y.besideR R).handle (.inr j) q (sy, sr) =
      .map (α_ (J.qInObj j) Y.Q R.Q).inv
        (((Y.handle j q sy).interp (R.relabel ⟨Sum.inr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩) sr).bind fun r =>
          .map (α_ (J.qOutObj j) Y.Q R.Q).hom (.pure (r.1.1, (r.1.2, r.2)))) := rfl

theorem hsys_stack_init (Y : HSystem I J) (R : HSystem (QIface.empty (C := QSys)) I) :
    (Y.stack R).init =
      .map (λ_ (𝟙_ QSys)).inv ((Y.init.whiskerR (𝟙_ QSys)).bind fun sy =>
        (R.init.whiskerL Y.Q).bind fun sr => .pure (sy, sr)) := rfl

theorem hsys_stack_handle (Y : HSystem I J) (R : HSystem (QIface.empty (C := QSys)) I)
    (j : J.Port) (q : J.Q j) (sy : Y.S) (sr : R.S) :
    (Y.stack R).handle j q (sy, sr) =
      .map (α_ (J.qInObj j) Y.Q R.Q).inv
        (((Y.handle j q sy).interp R sr).bind fun r =>
          .map (α_ (J.qOutObj j) Y.Q R.Q).hom (.pure (r.1.1, (r.1.2, r.2)))) := rfl

theorem hsys_relabel_init (R : HSystem (QIface.empty (C := QSys)) I) (m : QRelabel I J) :
    (R.relabel m).init = R.init := rfl

theorem hsys_relabel_handle (R : HSystem (QIface.empty (C := QSys)) I) (m : QRelabel I J)
    (j : J.Port) (q : J.Q j) (s : R.S) :
    (R.relabel m).handle j q s =
      .map (eqToHom (congrArg qObj (m.hqIn j).symm) ▷ R.Q)
        ((R.handle (m.f j) (cast (m.hQ j).symm q) s).bind fun r =>
          .map (eqToHom (congrArg qObj (m.hqOut j)) ▷ R.Q) (.pure (cast (m.hA j) r.1, r.2))) := rfl

theorem hsys_par_init (R₁ : HSystem (QIface.empty (C := QSys)) I)
    (R₂ : HSystem (QIface.empty (C := QSys)) J) :
    (HSystem.par R₁ R₂).init =
      .map (λ_ (𝟙_ QSys)).inv ((R₂.init.whiskerR (𝟙_ QSys)).bind fun s₂ =>
        (R₁.init.whiskerL R₂.Q).bind fun s₁ => .pure (s₂, s₁)) := rfl

theorem hsys_par_handle_inl (R₁ : HSystem (QIface.empty (C := QSys)) I)
    (R₂ : HSystem (QIface.empty (C := QSys)) J)
    (i : I.Port) (q : I.Q i) (s₂ : R₂.S) (s₁ : R₁.S) :
    (HSystem.par R₁ R₂).handle (.inl i) q (s₂, s₁) =
      .map ((α_ (I.qInObj i) R₂.Q R₁.Q).inv ≫ ((β_ (I.qInObj i) R₂.Q).hom ▷ R₁.Q) ≫
            (α_ R₂.Q (I.qInObj i) R₁.Q).hom)
        (((R₁.handle i q s₁).whiskerL R₂.Q).bind fun r =>
          .map ((α_ R₂.Q (I.qOutObj i) R₁.Q).inv ≫ ((β_ (I.qOutObj i) R₂.Q).inv ▷ R₁.Q) ≫
                (α_ (I.qOutObj i) R₂.Q R₁.Q).hom)
            (.pure (r.1, (s₂, r.2)))) := rfl

theorem hsys_par_handle_inr (R₁ : HSystem (QIface.empty (C := QSys)) I)
    (R₂ : HSystem (QIface.empty (C := QSys)) J)
    (j : J.Port) (q : J.Q j) (s₂ : R₂.S) (s₁ : R₁.S) :
    (HSystem.par R₁ R₂).handle (.inr j) q (s₂, s₁) =
      .map (α_ (J.qInObj j) R₂.Q R₁.Q).inv
        (((R₂.handle j q s₂).whiskerR R₁.Q).bind fun r =>
          .map (α_ (J.qOutObj j) R₂.Q R₁.Q).hom (.pure (r.1, (r.2, s₁)))) := rfl

theorem hsys_mapS_init (R : HSystem (QIface.empty (C := QSys)) J) {S' : Type} [CanHold QSys S']
    (e : R.S ≃ S') :
    (R.mapS e).init = R.init.bind fun s => .pure (e s) := rfl

theorem hsys_mapS_handle (R : HSystem (QIface.empty (C := QSys)) J) {S' : Type} [CanHold QSys S']
    (e : R.S ≃ S') (j : J.Port) (q : J.Q j) (s' : S') :
    (R.mapS e).handle j q s' = (R.handle j q (e.symm s')).bind fun r => .pure (r.1, e r.2) := rfl

theorem hsys_mapQ_init (R : HSystem (QIface.empty (C := QSys)) J) {Q' : QSys} (e : R.Q ≅ Q') :
    (R.mapQ e).init = R.init.bind fun s => .map e.hom (.pure s) := rfl

theorem hsys_mapQ_handle (R : HSystem (QIface.empty (C := QSys)) J) {Q' : QSys} (e : R.Q ≅ Q')
    (j : J.Port) (q : J.Q j) (s : R.S) :
    (R.mapQ e).handle j q s =
      .map (J.qInObj j ◁ e.inv)
        ((R.handle j q s).bind fun r => .map (J.qOutObj j ◁ e.hom) (.pure r)) := rfl

theorem hsys_ofClassical_init {O : CIface QSys} {Ts : List (RegTy QSys)}
    (init : Eff (CIface.empty (C := QSys)) (Vals Ts))
    (h : CIface.Handler (CIface.empty (C := QSys)) O Ts) :
    (HSystem.ofClassical init h).init = HProg.ofEffEmpty init := rfl

theorem hsys_ofClassical_handle {O : CIface QSys} {Ts : List (RegTy QSys)}
    (init : Eff (CIface.empty (C := QSys)) (Vals Ts))
    (h : CIface.Handler (CIface.empty (C := QSys)) O Ts)
    (j : O.Port) (q : O.Q j) (s : Vals Ts) :
    (HSystem.ofClassical init h).handle j q s =
      .map (λ_ (𝟙_ QSys)).hom
        ((HProg.ofEffEmpty (h j q s)).bind fun r => .map (λ_ (𝟙_ QSys)).inv (.pure r)) := rfl

theorem hsys_ofClassicalFlat_init {O : CIface QSys} {Ts : List (RegTy QSys)}
    (init : Eff (CIface.empty (C := QSys)) (Vals Ts))
    (h : CIface.Handler (CIface.empty (C := QSys)) O Ts) :
    (HSystem.ofClassicalFlat init h).init =
      (HProg.ofEffEmpty init).bind fun v => .pure (flatValsEquiv Ts v) := rfl

theorem hsys_ofClassicalFlat_handle {O : CIface QSys} {Ts : List (RegTy QSys)}
    (init : Eff (CIface.empty (C := QSys)) (Vals Ts))
    (h : CIface.Handler (CIface.empty (C := QSys)) O Ts)
    (j : O.Port) (q : O.Q j) (s : FlatVals Ts) :
    (HSystem.ofClassicalFlat init h).handle j q s =
      (HProg.map (λ_ (𝟙_ QSys)).hom
        ((HProg.ofEffEmpty (h j q ((flatValsEquiv Ts).symm s))).bind fun r =>
          HProg.map (λ_ (𝟙_ QSys)).inv (HProg.pure r))).bind fun r =>
        HProg.pure (r.1, flatValsEquiv Ts r.2) := rfl

theorem hsys_ofClassicalConv_init {I O : CIface QSys} {Ts : List (RegTy QSys)}
    (init : Eff (CIface.empty (C := QSys)) (Vals Ts)) (h : CIface.Handler I O Ts) :
    (HSystem.ofClassicalConv init h).init =
      (HProg.ofEffEmpty init).bind fun v => .pure (flatValsEquiv Ts v) := rfl

theorem hsys_ofClassicalConv_handle {I O : CIface QSys} {Ts : List (RegTy QSys)}
    (init : Eff (CIface.empty (C := QSys)) (Vals Ts)) (h : CIface.Handler I O Ts)
    (j : O.Port) (q : O.Q j) (s : FlatVals Ts) :
    (HSystem.ofClassicalConv init h).handle j q s =
      .map (λ_ (𝟙_ QSys)).hom
        ((HProg.ofEff (h j q ((flatValsEquiv Ts).symm s))).bind fun r =>
          .map (λ_ (𝟙_ QSys)).inv (.pure (r.1, flatValsEquiv Ts r.2))) := rfl

theorem hsys_empty_init : (HSystem.empty (C := QSys)).init = .pure () := rfl

theorem hprog_interp_pure {Q₁ : QSys} {α : Type} (R : HSystem (QIface.empty (C := QSys)) I)
    (sr : R.S) (a : α) :
    (HProg.pure (I := I) (Q := Q₁) a).interp R sr = .pure (a, sr) := rfl

theorem hprog_interp_map {Q₁ Q₂ Q₃ : QSys} {α : Type} (R : HSystem (QIface.empty (C := QSys)) I)
    (sr : R.S) (f : Q₁ ⟶ Q₂) (p : HProg I Q₂ Q₃ α) :
    (HProg.map f p).interp R sr = .map (f ▷ R.Q) (p.interp R sr) := rfl

theorem hprog_interp_meas {Q₁ L R' Q₃ : QSys} {X α : Type} [CanHold QSys X]
    (R : HSystem (QIface.empty (C := QSys)) I) (sr : R.S)
    (f : Q₁ ⟶ L ⊗ (AC.reg QSys X ⊗ R')) (k : X → HProg I (L ⊗ R') Q₃ α) :
    (HProg.meas X inferInstance f k).interp R sr =
      HProg.meas X inferInstance
        ((f ▷ R.Q) ≫ (α_ L (AC.reg QSys X ⊗ R') R.Q).hom ≫ (L ◁ (α_ (AC.reg QSys X) R' R.Q).hom))
        fun x => HProg.map (α_ L R' R.Q).inv ((k x).interp R sr) := rfl

theorem hprog_interp_draw {Q₁ Q₂ : QSys} {X α : Type} [Fintype X] [Nonempty X] [CanHold QSys X]
    (R : HSystem (QIface.empty (C := QSys)) I) (sr : R.S) (k : X → HProg I Q₁ Q₂ α) :
    (HProg.draw X inferInstance inferInstance inferInstance k).interp R sr =
      .draw X inferInstance inferInstance inferInstance fun x => (k x).interp R sr := rfl

theorem hprog_interp_ask {Q₁ Q₂ Q₃ : QSys} {α : Type}
    (R : HSystem (QIface.empty (C := QSys)) I) (sr : R.S)
    (i : I.Port) (q : I.Q i) (pre : Q₁ ⟶ Q₂ ⊗ I.qInObj i) (k : I.A i → HProg I (Q₂ ⊗ I.qOutObj i) Q₃ α) :
    (HProg.ask i q pre k).interp R sr =
      .map ((pre ▷ R.Q) ≫ (α_ Q₂ (I.qInObj i) R.Q).hom)
        (((R.handle i q sr).whiskerL Q₂).bind fun r =>
          .map (α_ Q₂ (I.qOutObj i) R.Q).inv ((k r.1).interp R r.2)) := rfl

end HProgSimpLemmas

attribute [hprog_simps]
  ACQuantum.Route.writeQ_tensor_comp
  ACLang.HSystem.initM ACLang.HSystem.step_written ACQuantum.Route.step_written_comp
  ACQuantum.Route.hsys_besideL_init ACQuantum.Route.hsys_besideL_handle_inl
  ACQuantum.Route.hsys_besideL_handle_inr
  ACQuantum.Route.hsys_besideR_init ACQuantum.Route.hsys_besideR_handle_inl
  ACQuantum.Route.hsys_besideR_handle_inr
  ACQuantum.Route.hsys_stack_init ACQuantum.Route.hsys_stack_handle
  ACQuantum.Route.hsys_relabel_init ACQuantum.Route.hsys_relabel_handle
  ACQuantum.Route.hsys_par_init ACQuantum.Route.hsys_par_handle_inl
  ACQuantum.Route.hsys_par_handle_inr
  ACQuantum.Route.hsys_mapS_init ACQuantum.Route.hsys_mapS_handle
  ACQuantum.Route.hsys_mapQ_init ACQuantum.Route.hsys_mapQ_handle
  ACQuantum.Route.hsys_ofClassical_init ACQuantum.Route.hsys_ofClassical_handle
  ACQuantum.Route.hsys_ofClassicalFlat_init ACQuantum.Route.hsys_ofClassicalFlat_handle
  ACQuantum.Route.hsys_ofClassicalConv_init ACQuantum.Route.hsys_ofClassicalConv_handle
  ACQuantum.Route.hsys_empty_init
  ACQuantum.Route.hprog_interp_pure ACQuantum.Route.hprog_interp_map
  ACQuantum.Route.hprog_interp_meas ACQuantum.Route.hprog_interp_draw
  ACQuantum.Route.hprog_interp_ask
  ACLang.HProg.whiskerL ACLang.HProg.whiskerR ACLang.HProg.rename
  ACLang.HProg.ofEffEmpty ACLang.HProg.ofEff ACLang.HProg.bind
  ACLang.HProg.eval_map ACLang.HProg.eval_bind ACLang.HProg.eval_pure
  ACLang.HProg.eval_draw ACLang.HProg.eval_meas
  ACLang.HProg.All_pure ACLang.HProg.All_map ACLang.HProg.All_bind
  ACLang.HProg.All_draw ACLang.HProg.All_meas
  ACLang.HProg.All_whiskerL ACLang.HProg.All_whiskerR
  ACLang.Eff.uniform ACLang.Eff.query ACLang.Eff.lift ACLang.Eff.left
  Bind.bind ACLang.Eff.bind Pure.pure
  ACLang.flatValsEquiv_nil ACLang.flatValsEquiv_nil_symm
  ACLang.flatValsEquiv_singleton ACLang.flatValsEquiv_singleton_symm
  ACLang.flatValsEquiv_cons ACLang.flatValsEquiv_cons_symm
  id_eq Function.comp_apply Sum.map_inl Sum.map_inr cast_eq
  Equiv.cast_apply Equiv.cast_refl Equiv.refl_symm Equiv.refl_apply
  Equiv.trans_apply Equiv.symm_trans_apply
  Equiv.punitProd_apply Equiv.punitProd_symm_apply
  Equiv.prodPUnit_apply Equiv.prodPUnit_symm_apply
  eqToIso_refl Iso.refl_trans Iso.trans_refl Iso.trans_hom Iso.trans_inv
  Iso.refl_hom Iso.refl_inv eqToHom_refl eqToHom_trans
  ACQuantum.Route.tensorHom_sample_right ACQuantum.Route.sample_whiskerLeft
  ACQuantum.Route.sample_whiskerRight ACQuantum.Route.comp_sample_hom
  ACLang.sample_comp_hom ACQuantum.Route.sample_const
  MonoidalCategory.whiskerLeft_id MonoidalCategory.id_whiskerRight
  MonoidalCategory.whiskerLeft_comp comp_whiskerRight
  Category.id_comp Category.comp_id Category.assoc
  Bool.not_false Bool.not_true Bool.and_false Bool.and_true
  Bool.false_and Bool.true_and Bool.or_false Bool.or_true
  Bool.false_or Bool.true_or Bool.false_eq_true
  ite_true ite_false dite_true dite_false
  Option.isSome_none Option.isSome_some Option.isNone_none Option.isNone_some
  Option.or_none Option.none_or Option.some_or

/-- **`hprog_simp`**: unfold generated `@[hsys_simps]` bodies, evaluate `HSystem` combinators via
targeted projection lemmas (never unfolding dead ports inside `HProg.interp`), fire `step_written`,
and push `sample` outward. -/
syntax (name := hprogSimpTac) "hprog_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

syntax (name := hprogSimpPassTac) "hprog_simp_pass" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| hprog_simp_pass $[[$ls,*]]?) => do
    let extra := ls.map (·.getElems) |>.getD #[]
    `(tactic| simp only [hsys_simps, hprog_simps, $extra,*])

/-- Fast structural single-subterm replacement along `Eq` / `comp` / `sample` spines
(zero `kabstract`, zero `isDefEq` on non-matching nodes, O(depth) on DAGs). -/
private partial def replaceSubtermEq (e sub sub' pf : Lean.Expr) :
    Lean.Meta.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  if e == sub then
    return some (sub', pf)
  if let some (_, lhs, rhs) := e.eq? then
    if let some (rhs', hr) ← replaceSubtermEq rhs sub sub' pf then
      return some (← Lean.Meta.mkEq lhs rhs', ← Lean.Meta.mkCongrArg (e.appFn!) hr)
    if let some (lhs', hl) ← replaceSubtermEq lhs sub sub' pf then
      let f := e.appFn!.appFn!
      return some (← Lean.Meta.mkEq lhs' rhs, ← Lean.Meta.mkCongrFun (← Lean.Meta.mkCongrArg f hl) rhs)
    return none
  if e.isAppOf ``CategoryTheory.CategoryStruct.comp then
    let f := e.appFn!
    let a := e.appArg!
    if let some (a', ha) ← replaceSubtermEq a sub sub' pf then
      return some (.app f a', ← Lean.Meta.mkCongrArg f ha)
    let ff := f.appFn!
    let fa := f.appArg!
    if let some (fa', hfa) ← replaceSubtermEq fa sub sub' pf then
      return some (.app (.app ff fa') a, ← Lean.Meta.mkCongrFun (← Lean.Meta.mkCongrArg ff hfa) a)
    return none
  if e.isAppOf ``ACLang.sample then
    let f := e.appFn!
    let a := e.appArg!
    if let some (a', ha) ← replaceSubtermEq a sub sub' pf then
      return some (.app f a', ← Lean.Meta.mkCongrArg f ha)
    return none
  match e with
  | .lam n ty body bi =>
    Lean.Meta.withLocalDecl n bi ty fun x => do
      if let some (body', hb) ← replaceSubtermEq (body.instantiate1 x) sub sub' pf then
        let bodyLam ← Lean.Meta.mkLambdaFVars #[x] body'
        let pfFun ← Lean.Meta.mkLambdaFVars #[x] hb
        let eqFun ← Lean.Meta.mkAppM ``funext #[pfFun]
        return some (bodyLam, eqFun)
      return none
  | _ => return none

/-- Find any `(writeQ q _ ⊗ₘ writeP s _) ≫ HSystem.stepM R j` in the goal and rewrite with
`HSystem.step_written R j q s` directly at the `MetaM` level (zero `exprToSyntax`, zero `kabstract`). -/
elab "rw_step_written" : tactic => Lean.Elab.Tactic.withMainContext do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let target ← Lean.instantiateMVars (← mvarId.getType)
  let some sub := target.find? fun t =>
      if !t.hasLooseBVars && t.isAppOf ``CategoryTheory.CategoryStruct.comp then
        let cargs := t.getAppArgs
        if cargs.size ≥ 2 then
          let lhs := cargs[cargs.size - 2]!
          let rhs := cargs[cargs.size - 1]!
          rhs.isAppOf ``ACLang.HSystem.stepM &&
          (lhs.isAppOf ``CategoryTheory.MonoidalCategoryStruct.tensorHom ||
           lhs.isAppOf ``CategoryTheory.MonoidalCategory.tensorHom)
        else false
      else false
    | Lean.Meta.throwTacticEx `rw_step_written mvarId "no `(writeQ _ _ ⊗ₘ writeP _ _) ≫ HSystem.stepM` found in goal"
  let cargs := sub.getAppArgs
  let lhs := cargs[cargs.size - 2]!
  let stepMApp := cargs[cargs.size - 1]!
  let largs := lhs.getAppArgs
  let writeQApp := largs[largs.size - 2]!
  let writePApp := largs[largs.size - 1]!
  unless writeQApp.isAppOf ``ACLang.writeQ && writePApp.isAppOf ``ACLang.writeP do
    Lean.Meta.throwTacticEx `rw_step_written mvarId "LHS of `stepM` is not `writeQ q _ ⊗ₘ writeP s _`"
  let qargs := writeQApp.getAppArgs
  let pargs := writePApp.getAppArgs
  let q := qargs[qargs.size - 2]!
  let s := pargs[pargs.size - 2]!
  let stepArgs := stepMApp.getAppArgs
  let pf := Lean.mkAppN
    (Lean.mkConst ``ACLang.HSystem.step_written stepMApp.getAppFn.constLevels!)
    (stepArgs.push q |>.push s)
  let pfTy ← Lean.Meta.inferType pf
  let some (_, _, pfRhs) := pfTy.eq?
    | Lean.Meta.throwTacticEx `rw_step_written mvarId "unexpected type for `HSystem.step_written`"
  let some (eNew, eqProof) ← replaceSubtermEq target sub pfRhs pf
    | Lean.Meta.throwTacticEx `rw_step_written mvarId "failed to replace `stepM` subterm"
  let mvarId' ← mvarId.replaceTargetEq eNew eqProof
  Lean.Elab.Tactic.replaceMainGoal [mvarId']

macro_rules
  | `(tactic| hprog_simp $[[$ls,*]]?) =>
    `(tactic| (
      try hprog_simp_pass $[[$ls,*]]?
      try (rw_step_written; try hprog_simp_pass $[[$ls,*]]?)))

end

end ACQuantum.Route
