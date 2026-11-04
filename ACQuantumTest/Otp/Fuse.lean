/-
# Probe: does fusion run on the pad claim in QSys? (temporary)
-/
import ACQuantumTest.Otp.Spec
import ACClassical.Coupling

open AcSpec ACLang ACQuantum ACQuantumTest.Otp Lean Meta Elab Tactic ACLang.Fuse

noncomputable section

namespace ACQuantumTest.Otp

model ACQuantum.QSys

variable (G : Type) [AddCommGroup G] [Fintype G] [Nonempty G]

elab "probe_fuse " "[" ids:ident,* "]" : tactic => do
  ACClassical.KlPMF.fuseBoth (← generatedOf ids.getElems #[``AC.Converter, ``AC.Resource].toList)

#count_heartbeats in
theorem otp_fused : otp_secure.statement G := by
  refine AC.Secure.available_of_equiv (AC.secure_of_equiv _ ?_) ?_
  · probe_fuse [SEC, otp_secure, KEY, AUT, otp, deliverA, deliverS]
    sorry
  · sorry

end ACQuantumTest.Otp

end
