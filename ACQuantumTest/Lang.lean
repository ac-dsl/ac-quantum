/-
# ac-lang's quantum specifications, on the real quantum model

The test of `ac-lang/ACLangTest/Lang/Quantum.lean`, with the fake quantum object of the KlPMF fixture
replaced by a qubit of `QSys`: bodies that hold quantum data, hybrid faces, a claim, and the refusal
to leak quantum data from a corrupted party.
-/
import ACLang
import ACQuantum.Register
import ACQuantum.Classical

open AcSpec ACLang ACQuantum CategoryTheory MonoidalCategory

noncomputable section

namespace ACQuantumTest.Lang

model ACQuantum.QSys

/-- Quantum data: a qubit, the register object of a bit (the model holds finite types only). -/
abbrev Q : QSys := AC.reg QSys Bool
/-- Prepare |0⟩. -/
def prep : 𝟙_ QSys ⟶ Q := AC.Register.point (C := QSys) (X := Bool) false
/-- The Pauli X: swap the basis labels. -/
def flipQ : Q ⟶ Q := QSys.relabel (Equiv.boolNot)
/-- Read the qubit in the computational basis (for now the identity; measurement is phase 4). -/
def meas : Q ⟶ AC.reg QSys Bool := 𝟙 _

-- #region qbox
resource QBOX where
  -- Holds a qubit: Alice swaps one in, Bob takes it, Eve measures what is held.
  interface A : Put Q => Done
  interface B : Take => Got (Bool × Q)
  interface E : Peek => Saw Bool
  state q : Q := prep
  state n : Fin 4 := 0
  rule put: on A.Put x do
    drop q
    q := x
    n := n + 1
    reply A.Done
  rule take: on B.Take do
    y <- prep
    let z := q
    q := y
    reply B.Got (n = 0, z)
  rule peek: on E.Peek do
    b <- meas q
    r <- prep
    q := r
    reply E.Saw b
-- #endregion

/-- A system of the core, its faces hybrid. -/
example : AC.Converter AC.Interface.empty ((QBOX.H).iface ⊕ᵢ (QBOX.E).iface) := QBOX

resource QCHAN where
  -- Sends a qubit, flipped, to Bob; Eve sees whether one is waiting.
  interface A : Send Q => Sent
  interface B : Recv => Got Q
  interface E : Waiting => Is Bool
  state q : Q := prep
  state full : Bool := false
  rule send: on A.Send x do
    drop q
    y <- flipQ x
    q := y
    full := true
    reply A.Sent
  rule recv: on B.Recv do
    r <- prep
    let z := q
    q := r
    full := false
    reply B.Got z
  rule waiting: on E.Waiting do reply E.Is full

-- Nobody attacking: nobody peeks.
blocking quiet for E of QBOX := skip
blocking quietC for E of QCHAN := skip

protocol send where
  assumes box : QBOX
  builds  ch  : QCHAN

  converter alice at A :=
    on out.Send x =>
      y <- flipQ x
      box.Put y
      reply out.Sent

  converter bob at B :=
    state got : Fin 4 := 0
    on out.Recv =>
      (_, z) <- box.Take
      got := got + 1
      reply out.Got z

/-- The protocol is a converter of the core, between hybrid faces. -/
example : AC.Converter (C := QSys) (QBOX.H).iface (QCHAN.H).iface := send

claim send_secure : [ box : QBOX ] -[ send, 0 ]-> ch : QCHAN
where
  simulator sim :=
    on out.box.Peek =>
      w <- ch.Waiting
      reply out.box.Saw w

example : Prop := send_secure.statement

/-- error: `A` holds quantum data, which a corrupted party cannot leak: its record would copy it -/
#guard_msgs (error) in
protocol sendC where
  assumes box : QBOX
  builds  ch  : QCHAN
  converter alice at A :=
    on out.Send x =>
      box.Put x
      reply out.Sent
    corrupted: passive
  converter bob at B :=
    on out.Recv =>
      (_, z) <- box.Take
      reply out.Got z

end ACQuantumTest.Lang

end
