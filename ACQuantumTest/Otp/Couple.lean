/-
# The one-time pad on the quantum model, by ac-classical's `by_coupling`

The same coupling, the same closing lines as `ac-otp/ACOtp/Lang.lean`; the model is `QSys`.
-/
import ACQuantumTest.Otp.Spec
import ACQuantum
import ACClassical.Coupling

open AcSpec ACLang ACQuantum

noncomputable section

namespace ACQuantumTest.Otp

model ACQuantum.QSys

variable (G : Type) [AddCommGroup G] [Fintype G] [Nonempty G]

/-- The normaliser: the simulator's draw is forgotten while nothing was sent. -/
def νG : Option G × Option G × Bool × PUnit → PMF (Option G × Option G × Bool × PUnit)
  | (c, s, r, u) => PMF.pure (if s.isSome then c else none, s, r, u)

/-- The coupling: from the simulator's draw and `SEC`'s message, `AUT`'s ciphertext and `KEY`'s key. -/
def κG : Option G × Option G × Bool × PUnit → PMF (Option G × Bool × G × PUnit)
  | (_, none, r, _) => (PMF.uniformOfFintype G).map fun k => (none, r, k, ⟨⟩)
  | (none, some m, r, _) => (PMF.uniformOfFintype G).map fun k => (some (m + k), r, k, ⟨⟩)
  | (some c, some m, r, _) => PMF.pure (some c, r, c - m, ⟨⟩)

#count_heartbeats in
/-- **The pad's security and availability, on the quantum model.** -/
theorem otp_secure_Q : otp_secure.statement G := by
  by_coupling (κG G) up to (νG G) [SEC, otp_secure, KEY, AUT, otp, deliverA, deliverS] with c s r
  all_goals first
    | simp [sub_sub_cancel]
    | (rw [← ACClassical.KlPMF.bind_uniform_equiv (Equiv.addLeft s)]; simp)

#print axioms otp_secure_Q

end ACQuantumTest.Otp

end
