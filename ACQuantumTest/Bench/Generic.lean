/-
# Bench scaffolding: the model-generic known-state step theorem (candidate for ac-helpers)
-/
import ACLang
import ACHelpers

open ACLang CategoryTheory MonoidalCategory AC

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
  [Classical C]

/-- **β for a closed program**: a state just written is read back. -/
theorem ACLang.writeVals_close_readVals {P : Interface C} [IsEmpty P.Port] {B : C} :
    (Ts : List (RegTy C)) → (v : Vals Ts) → (k : Vals Ts → Prog P (𝟙_ C) B) →
      writeVals Ts v ≫ (readVals Ts k).close = (k v).close
  | [], ⟨⟩, k => by simp [writeVals, readVals]
  | T :: Ts, (x, vs), k => by
    simp only [readVals, Prog.close_case, close_precomp, writeVals, Category.assoc,
      Register.comp_case]
    calc _ = Register.case (((λ_ _).inv ≫ (Register.point x ⊗ₘ writeVals Ts vs)) ≫ (λ_ _).inv)
            (fun y => (λ_ _).hom ≫ (readVals Ts fun vs => k (y, vs)).close) := by
          simp only [Category.assoc]
      _ = Register.case ((writeVals Ts vs) ≫ (λ_ _).inv ≫
            (𝟙_ C ◁ ((λ_ _).inv ≫ (Register.point x ▷ ctx (regs Ts)))))
            (fun y => (λ_ _).hom ≫ (readVals Ts fun vs => k (y, vs)).close) := by
          congr 1
          simp only [tensorHom_def']
          monoidal
      _ = _ := by
          rw [← Register.comp_case, ← Register.comp_case, Register.case_point]
          rw [Iso.inv_hom_id_assoc]
          exact ACLang.writeVals_close_readVals Ts vs fun vs => k (x, vs)

/-- **A classical resource's step from a known state**, when its code is pure there: the model's
register β-law and nothing else. -/
theorem ACLang.res_step_pure {O : CIface C} {Ts : List (RegTy C)}
    (init : Eff (CIface.empty (C := C)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts)
    (j : O.Port) (q : O.Q j) (v : Vals Ts) (a : O.A j) (v' : Vals Ts)
    (hh : h j q v = Pure.pure (a, v')) :
    writeVals (RegTy.of (O.Q j) :: Ts) (q, v) ≫ (CIface.Handler.res init h).step j =
      writeVals (RegTy.of (O.A j) :: Ts) (a, v') := by
  show _ ≫ (h.answer j).close = _
  unfold CIface.Handler.answer
  rw [ACLang.writeVals_close_readVals (P := CIface.empty.iface) (RegTy.of (O.Q j) :: Ts) (q, v)]
  dsimp only
  rw [hh]
  simp
