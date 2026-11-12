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

-- What is proved about smooth entropies; the assumptions (`ACQuantum.Assumptions`) are definitions.
#print axioms ACQuantum.Hmax_diagonal_le
#print axioms ACQuantum.cq_diagonal
#print axioms ACQuantum.traceNorm_map_le
#print axioms ACQuantum.QSys.abs_prob_comp_sub_le
#print axioms ACQuantum.QSys.Budget.dist_le
#print axioms ACQuantum.QSys.finite_of_register
#print axioms ACQuantum.QSys.Budget.ofRelease
#print axioms ACQuantum.QSys.releaseGap_branch

end
