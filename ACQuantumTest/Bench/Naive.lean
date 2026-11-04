/-
# Bench (d) baselines for k = 1: the routes without the generic theorem (temporary)
-/
import ACQuantumTest.Bench.Fields

open AcSpec ACLang ACQuantum CategoryTheory MonoidalCategory

noncomputable section

namespace ACQuantumTest.Bench

model ACQuantum.QSys

-- (iv-b) per-instance `simp` with the run equations and the register laws
unseal F1.res F1.handler in
#count_heartbeats in
example : writeVals (C := QSys) (RegTy.of Unit :: [RegTy.of Bool]) ((), (false, ())) ≫ F1.res.step (.inl .Go) =
    writeVals (C := QSys) (RegTy.of Bool :: [RegTy.of Bool]) (true, (true, ())) := by
  change _ ≫ (CIface.Handler.answer F1.handler (.inl .Go)).close = _
  simp [F1.handler, CIface.Handler.answer, readVals, writeVals, AC.Prog.close_case, close_precomp,
    AC.Register.comp_case, AC.Register.case_point, Eff.toProg]
  trace_state
  sorry

-- (i) down to matrices: compare the channels on matrix units
unseal F1.res F1.handler in
#count_heartbeats in
example : writeVals (C := QSys) (RegTy.of Unit :: [RegTy.of Bool]) ((), (false, ())) ≫ F1.res.step (.inl .Go) =
    writeVals (C := QSys) (RegTy.of Bool :: [RegTy.of Bool]) (true, (true, ())) := by
  apply QSys.hom_ext
  refine mm_ext fun i j => ?_
  simp [F1.res, F1.handler, CIface.Handler.res, CIface.Handler.answer, readVals, writeVals,
    AC.Prog.close_case, close_precomp, Eff.toProg, QSys.case, QSys.caseMap]
  trace_state
  sorry

end ACQuantumTest.Bench

end
