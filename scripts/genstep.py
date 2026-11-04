import sys
k=int(sys.argv[1])
ts=", ".join(["RegTy.of Bool"]*k)
def tup(vals): return "("+", ".join(vals)+", ())" if vals else "()"
v0=tup(["false"]*k)
v1=tup(["true"]*k)
print(f"""
unseal F{k}.res F{k}.handler in
#count_heartbeats in
/-- Bench (d), k = {k}: the step from the all-false state, by the generic theorem. -/
theorem step{k} : writeVals (C := QSys) (RegTy.of Unit :: [{ts}]) ((), {v0}) ≫ F{k}.res.step (.inl .Go) =
    writeVals (C := QSys) (RegTy.of Bool :: [{ts}]) (true, {v1}) :=
  res_step_pure F{k}.init F{k}.handler (.inl .Go) () _ true _ (by simp [F{k}.handler])
""")
