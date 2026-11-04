/-
# Bench (d): a classical step with k state fields, in QSys (temporary)
-/
import ACLang
import ACHelpers
import ACQuantum.Classical
import ACQuantumTest.Bench.Generic

open AcSpec ACLang ACQuantum CategoryTheory MonoidalCategory

noncomputable section

namespace ACQuantumTest.Bench

model ACQuantum.QSys

resource F1 where
  interface A : Go => Done Bool
  state f0 : Bool := false
  rule go: on A.Go do
    f0 := !f0
    reply A.Done f0


resource F2 where
  interface A : Go => Done Bool
  state f0 : Bool := false
  state f1 : Bool := false
  rule go: on A.Go do
    f0 := !f0
    f1 := !f1
    reply A.Done f0


resource F4 where
  interface A : Go => Done Bool
  state f0 : Bool := false
  state f1 : Bool := false
  state f2 : Bool := false
  state f3 : Bool := false
  rule go: on A.Go do
    f0 := !f0
    f1 := !f1
    f2 := !f2
    f3 := !f3
    reply A.Done f0


resource F8 where
  interface A : Go => Done Bool
  state f0 : Bool := false
  state f1 : Bool := false
  state f2 : Bool := false
  state f3 : Bool := false
  state f4 : Bool := false
  state f5 : Bool := false
  state f6 : Bool := false
  state f7 : Bool := false
  rule go: on A.Go do
    f0 := !f0
    f1 := !f1
    f2 := !f2
    f3 := !f3
    f4 := !f4
    f5 := !f5
    f6 := !f6
    f7 := !f7
    reply A.Done f0


unseal F1.res F1.handler in
#count_heartbeats in
/-- Bench (d), k = 1: the step from the all-false state, by the generic theorem. -/
theorem step1 : writeVals (C := QSys) (RegTy.of Unit :: [RegTy.of Bool]) ((), (false, ())) ≫ F1.res.step (.inl .Go) =
    writeVals (C := QSys) (RegTy.of Bool :: [RegTy.of Bool]) (true, (true, ())) :=
  res_step_pure F1.init F1.handler (.inl .Go) () _ true _ (by simp [F1.handler])


unseal F2.res F2.handler in
#count_heartbeats in
/-- Bench (d), k = 2: the step from the all-false state, by the generic theorem. -/
theorem step2 : writeVals (C := QSys) (RegTy.of Unit :: [RegTy.of Bool, RegTy.of Bool]) ((), (false, false, ())) ≫ F2.res.step (.inl .Go) =
    writeVals (C := QSys) (RegTy.of Bool :: [RegTy.of Bool, RegTy.of Bool]) (true, (true, true, ())) :=
  res_step_pure F2.init F2.handler (.inl .Go) () _ true _ (by simp [F2.handler])


unseal F4.res F4.handler in
#count_heartbeats in
/-- Bench (d), k = 4: the step from the all-false state, by the generic theorem. -/
theorem step4 : writeVals (C := QSys) (RegTy.of Unit :: [RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool]) ((), (false, false, false, false, ())) ≫ F4.res.step (.inl .Go) =
    writeVals (C := QSys) (RegTy.of Bool :: [RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool]) (true, (true, true, true, true, ())) :=
  res_step_pure F4.init F4.handler (.inl .Go) () _ true _ (by simp [F4.handler])


unseal F8.res F8.handler in
#count_heartbeats in
/-- Bench (d), k = 8: the step from the all-false state, by the generic theorem. -/
theorem step8 : writeVals (C := QSys) (RegTy.of Unit :: [RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool]) ((), (false, false, false, false, false, false, false, false, ())) ≫ F8.res.step (.inl .Go) =
    writeVals (C := QSys) (RegTy.of Bool :: [RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool]) (true, (true, true, true, true, true, true, true, true, ())) :=
  res_step_pure F8.init F8.handler (.inl .Go) () _ true _ (by simp [F8.handler])


end ACQuantumTest.Bench

end
