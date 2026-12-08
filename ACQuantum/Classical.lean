/-
# The classical data of the quantum model

The quantum model holds the finite, nonempty types: a register for `X` is the system whose basis is
`X`, and drawing from it is the maximally mixed state. Infinite types cannot be held.
-/
import ACLang.Target.Classical
import ACQuantum.Uniform

open CategoryTheory MonoidalCategory

noncomputable section

namespace ACQuantum.QSys

/-- A type the quantum model holds: finite and nonempty. -/
def Can (X : Type) : Prop := Finite X ∧ Nonempty X

/-- Basis data from finiteness, so that a proposition is enough to name the register. -/
abbrev canRegister (X : Type) (h : Can X) : AC.Register QSys X :=
  haveI := h.1; haveI := h.2
  inferInstance

/-- The quantum model holds finite nonempty types, in their registers, and draws each uniformly. -/
instance : ACLang.Classical QSys where
  Can := Can
  register := canRegister
  uniform X _ _ h := by
    haveI := h.1; haveI := h.2
    exact inferInstance
  canUnit := ⟨inferInstance, inferInstance⟩
  canBool := ⟨inferInstance, inferInstance⟩
  canOption _ h := ⟨haveI := h.1; inferInstance, inferInstance⟩
  canProd _ _ h h' := ⟨haveI := h.1; haveI := h'.1; inferInstance, haveI := h.2; haveI := h'.2; inferInstance⟩
  canEquiv e h := ⟨haveI := h.1; Finite.of_equiv _ e, h.2.map e⟩

instance (X : Type) [Finite X] [Nonempty X] : ACLang.CanHold QSys X := ⟨⟨inferInstance, inferInstance⟩⟩

end ACQuantum.QSys

end
