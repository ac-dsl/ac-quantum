/-
# Classical couplings on the quantum model (`ClassicalKernels QSys`)

Smoke test that `ac-classical`'s `by_coupling` tactic proves classical claims directly in `QSys`
through the `ClassicalKernels QSys` instance (`ACQuantum.Embed.Coupling`).
The full one-time pad (`ac-otp`) is model-generic (`model C`, `[ClassicalKernels C]`) and is
instantiated directly on `QSys` without copying its specification.
-/
import ACLang
import ACQuantum
import ACClassical.Coupling

open AcSpec ACLang ACQuantum ACClassical.KlPMF

noncomputable section

namespace ACQuantumTest.Coupling

model ACQuantum.QSys

variable (G : Type) [Fintype G] [Nonempty G]

resource PAIR (K : Type) where
  interface A : Read => Value K
  interface B : Read => Value K
  state k : K <-$ uniform K
  rule read (i in {A, B}): on i.Read do reply i.Value k

protocol fstHalf where
  assumes p : PAIR (G × G)
  builds  h : PAIR G
  converter keepA at A :=
    on out.Read =>
      k <- p.Read
      reply out.Value k.1
  converter keepB at B :=
    on out.Read =>
      k <- p.Read
      reply out.Value k.1

claim fstHalf_secure : [ p : PAIR (G × G) ] -[ fstHalf, 0 ]-> h : PAIR G
where
  simulator sim := skip

def κ : G × PUnit → PMF ((G × G) × PUnit)
  | (k, _) => (PMF.uniformOfFintype G).map fun k' => ((k, k'), ⟨⟩)

/-- **Classical coupling on `QSys`**, standard axioms only. -/
theorem fstHalf_holds : fstHalf_secure.statement G := by
  by_coupling (κ G) [PAIR, fstHalf, fstHalf_secure] with k
  simp [κ, PMF.map, bind_uniform_prod, Function.comp_def]

/-- info: 'ACQuantumTest.Coupling.fstHalf_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fstHalf_holds

end ACQuantumTest.Coupling

end
