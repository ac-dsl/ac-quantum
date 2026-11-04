/-
# The quantum model's instances rest on the standard axioms only (physlib's `sorry`s are not reached).
-/
import ACQuantum

open ACQuantum

noncomputable section

theorem modelInst : Nonempty (AC.Model QSys) := ⟨inferInstance⟩
theorem uniformInst : Nonempty (ACLang.Uniform QSys Bool) := ⟨inferInstance⟩
theorem classicalInst : Nonempty (ACLang.Classical QSys) := ⟨inferInstance⟩

#print axioms modelInst
#print axioms uniformInst
#print axioms classicalInst


#print axioms ACQuantum.QSys.iota_comp
#print axioms ACQuantum.QSys.res_step_eq
#print axioms ACQuantum.QSys.res_init_eq
#print axioms ACQuantum.QSys.coupling

end
