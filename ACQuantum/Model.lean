/-
# The quantum model: finite systems and channels

Objects are finite, nonempty types of basis labels (a finite-dimensional Hilbert
space, by its basis); morphisms are QuantumInfo's channels (physlib), `CPTPMap`. This file makes it a
symmetric monoidal category in which the unit is terminal — the structure the core needs apart
from classical control, which is in `ACQuantum/Control.lean`.

| Structure | Here |
|---|---|
| composition, identity | `CPTPMap.compose`, `CPTPMap.id` |
| tensor | `⊗ᶜᵖ` (`MatrixMap.kron`) |
| associator, unitors, swap | relabelling channels, `CPTPMap.ofEquiv` |
| `Affine` | `CPTPMap.destroy`, the partial trace onto the one-point system; it is unique |

Every coherence law is an equation between matrix maps, settled on matrix units
(`ACQuantum/MatrixMap.lean`).
-/
import AC
import ACQuantum.MatrixMap

open CategoryTheory MonoidalCategory MatrixMap

noncomputable section

namespace ACQuantum

/-- A finite quantum system, given by a finite nonempty set of basis labels. -/
structure QSys : Type 1 where of ::
  /-- The underlying type of basis labels. -/
  carrier : Type
  /-- Finitely many labels. -/
  fintype : Fintype carrier
  /-- Labels can be compared. -/
  decEq : DecidableEq carrier
  /-- At least one label. -/
  nonempty : Nonempty carrier

attribute [instance] QSys.fintype QSys.decEq QSys.nonempty

namespace QSys

instance : CoeSort QSys Type := ⟨QSys.carrier⟩

instance : Category QSys where
  Hom X Y := CPTPMap X Y
  id _ := CPTPMap.id
  comp f g := g ∘ₘ f
  id_comp f := CPTPMap.compose_id f
  comp_id f := CPTPMap.id_compose f
  assoc f g h := (CPTPMap.compose_assoc h g f).symm

/-- Two channels are equal when their matrix maps are. -/
theorem hom_ext {X Y : QSys} {f g : X ⟶ Y}
    (h : (f : CPTPMap X Y).map = (g : CPTPMap X Y).map) : f = g :=
  CPTPMap.ext h

/-- The matrix map of a morphism. -/
abbrev mm {X Y : QSys} (f : X ⟶ Y) : MatrixMap X Y ℂ := (f : CPTPMap X Y).map

@[simp] theorem mm_id (X : QSys) : mm (𝟙 X) = MatrixMap.id X ℂ := rfl

@[simp] theorem mm_comp {X Y Z : QSys} (f : X ⟶ Y) (g : Y ⟶ Z) : mm (f ≫ g) = mm g ∘ₗ mm f :=
  rfl

/-- The relabelling channel of an equivalence of basis labels. -/
def relabel {X Y : QSys} (e : X ≃ Y) : X ⟶ Y := CPTPMap.ofEquiv e

@[simp] theorem mm_relabel {X Y : QSys} (e : X ≃ Y) :
    mm (relabel e) = MatrixMap.submatrix ℂ e.symm := rfl

/-- The isomorphism of an equivalence of basis labels. -/
def relabelIso {X Y : QSys} (e : X ≃ Y) : X ≅ Y where
  hom := relabel e
  inv := relabel e.symm
  hom_inv_id := hom_ext (by simp)
  inv_hom_id := hom_ext (by simp)

@[simp] theorem mm_relabelIso_hom {X Y : QSys} (e : X ≃ Y) :
    mm (relabelIso e).hom = MatrixMap.submatrix ℂ e.symm := rfl

@[simp] theorem mm_relabelIso_inv {X Y : QSys} (e : X ≃ Y) :
    mm (relabelIso e).inv = MatrixMap.submatrix ℂ e := rfl

instance : MonoidalCategoryStruct QSys where
  tensorObj X Y := of (X × Y) inferInstance inferInstance inferInstance
  whiskerLeft X _ _ f := (CPTPMap.id : CPTPMap X X) ⊗ᶜᵖ f
  whiskerRight f Y := f ⊗ᶜᵖ (CPTPMap.id : CPTPMap Y Y)
  tensorHom f g := f ⊗ᶜᵖ g
  tensorUnit := of PUnit inferInstance inferInstance inferInstance
  associator X Y Z := relabelIso (Equiv.prodAssoc X Y Z)
  leftUnitor X := relabelIso (Equiv.punitProd X)
  rightUnitor X := relabelIso (Equiv.prodPUnit X)

@[simp] theorem mm_tensorHom {X X' Y Y' : QSys} (f : X ⟶ X') (g : Y ⟶ Y') :
    mm (f ⊗ₘ g) = mm f ⊗ₖₘ mm g := rfl

@[simp] theorem mm_whiskerLeft (X : QSys) {Y Y' : QSys} (f : Y ⟶ Y') :
    mm (X ◁ f) = MatrixMap.id X ℂ ⊗ₖₘ mm f := rfl

@[simp] theorem mm_whiskerRight {X X' : QSys} (f : X ⟶ X') (Y : QSys) :
    mm (f ▷ Y) = mm f ⊗ₖₘ MatrixMap.id Y ℂ := rfl

@[simp] theorem mm_associator_hom (X Y Z : QSys) :
    mm (α_ X Y Z).hom = MatrixMap.submatrix ℂ (Equiv.prodAssoc X Y Z).symm := rfl

@[simp] theorem mm_associator_inv (X Y Z : QSys) :
    mm (α_ X Y Z).inv = MatrixMap.submatrix ℂ (Equiv.prodAssoc X Y Z) := rfl

@[simp] theorem mm_leftUnitor_hom (X : QSys) :
    mm (λ_ X).hom = MatrixMap.submatrix ℂ (Equiv.punitProd X).symm := rfl

@[simp] theorem mm_leftUnitor_inv (X : QSys) :
    mm (λ_ X).inv = MatrixMap.submatrix ℂ (Equiv.punitProd X) := rfl

@[simp] theorem mm_rightUnitor_hom (X : QSys) :
    mm (ρ_ X).hom = MatrixMap.submatrix ℂ (Equiv.prodPUnit X).symm := rfl

@[simp] theorem mm_rightUnitor_inv (X : QSys) :
    mm (ρ_ X).inv = MatrixMap.submatrix ℂ (Equiv.prodPUnit X) := rfl

/-- Settle a structural law: everything is a relabelling, so compare the relabellings. -/
macro "relabel_tac" : tactic =>
  `(tactic| (apply hom_ext; simp [MatrixMap.submatrix_kron_id, MatrixMap.id_kron_submatrix,
    MatrixMap.submatrix_kron_submatrix, MatrixMap.kron_id_id]; try rfl))

instance : MonoidalCategory QSys where
  tensorHom_def f g := hom_ext (by
    simp only [mm_tensorHom, mm_comp, mm_whiskerLeft, mm_whiskerRight]
    rw [← MatrixMap.kron_comp_distrib]; rfl)
  id_tensorHom_id X Y := hom_ext (by simp [MatrixMap.kron_id_id])
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hom_ext (by
    simp only [mm_tensorHom, mm_comp]
    rw [← MatrixMap.kron_comp_distrib])
  whiskerLeft_id X Y := hom_ext (by simp [MatrixMap.kron_id_id])
  id_whiskerRight X Y := hom_ext (by simp [MatrixMap.kron_id_id])
  associator_naturality f₁ f₂ f₃ := hom_ext (by
    simp only [mm_comp, mm_tensorHom, mm_associator_hom]
    exact kron_assoc_natural _ _ _)
  leftUnitor_naturality f := hom_ext (by
    simp only [mm_comp, mm_whiskerLeft, mm_leftUnitor_hom]
    exact kron_leftUnitor_natural _)
  rightUnitor_naturality f := hom_ext (by
    simp only [mm_comp, mm_whiskerRight, mm_rightUnitor_hom]
    exact kron_rightUnitor_natural _)
  pentagon W X Y Z := by relabel_tac
  triangle X Y := by relabel_tac

instance : SymmetricCategory QSys where
  braiding X Y := relabelIso (Equiv.prodComm X Y)
  braiding_naturality_right X Y Z f := hom_ext (by
    simp only [mm_comp, mm_whiskerLeft, mm_whiskerRight, mm_relabelIso_hom]
    exact kron_swap_natural _ _)
  braiding_naturality_left f Z := hom_ext (by
    simp only [mm_comp, mm_whiskerLeft, mm_whiskerRight, mm_relabelIso_hom]
    exact kron_swap_natural _ _)
  hexagon_forward X Y Z := by relabel_tac
  hexagon_reverse X Y Z := by relabel_tac
  symmetry X Y := by relabel_tac

instance : Unique (𝟙_ QSys).carrier := inferInstanceAs (Unique PUnit)

/-- The unit is terminal: discarding is tracing out, and it is the only channel to one point. -/
instance : AC.Affine QSys where
  discard X := (CPTPMap.destroy : CPTPMap X PUnit)
  discard_unique _ := CPTPMap.eq_if_output_unique _ _

/-- Discarding a system leaves the trace of its state. -/
theorem mm_discard (X : QSys) (M : Matrix X X ℂ) (u v : (𝟙_ QSys).carrier) :
    mm (AC.Affine.discard X) M u v = M.trace := by
  have h : (mm (AC.Affine.discard X) M).trace = M.trace :=
    CPTPMap.IsTracePreserving (AC.Affine.discard X : CPTPMap X (𝟙_ QSys).carrier ℂ) M
  rw [Subsingleton.elim u default, Subsingleton.elim v default]
  simpa [Matrix.trace] using h

end QSys

end ACQuantum

end
