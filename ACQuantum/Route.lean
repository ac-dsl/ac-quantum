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
import ACLang.Quantum.Fusion

open ACLang ACQuantum ACQuantum.QSys CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap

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

end

end ACQuantum.Route
