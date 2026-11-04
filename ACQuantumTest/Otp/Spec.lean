/-
# The one-time pad, on the quantum model: the specification (probe, temporary)

The specification of `ac-otp/ACOtp/Lang.lean`, unchanged, read in `QSys`: every register is a classical
register of the quantum model, every draw the maximally mixed state.
-/
import ACLang
import ACHelpers
import ACQuantum.Classical

open AcSpec ACLang ACQuantum

noncomputable section

namespace ACQuantumTest.Otp

model ACQuantum.QSys

variable (G : Type) [AddCommGroup G] [Fintype G] [Nonempty G]

resource KEY (K : Type) where
  -- A uniform key, drawn when the resource is prepared; Alice and Bob read it.
  interface A : Read => Value K
  interface B : Read => Value K
  state k : K <-$ uniform K
  rule read (i in {A, B}): on i.Read do reply i.Value k

resource AUT (M : Type) where
  -- A one-shot authenticated channel: Eve sees the message and says when to deliver it.
  interface A : Send M => Sent
  interface B : Recv => Got (Option M)
  interface E
    Tap     => Seen (Option M)
    Deliver => Done
  state msg      : Option M := none
  state released : Bool     := false
  rule send:    on A.Send m do msg := msg.or (some m)
                               reply A.Sent
  rule recv:    on B.Recv do reply B.Got (if released then msg else none)
  rule tap:     on E.Tap do reply E.Seen msg
  rule deliver: on E.Deliver do released := released || msg.isSome
                                reply E.Done

resource SEC (M : Type) where
  -- A one-shot secure channel: Eve sees only whether something was sent.
  interface A : Send M => Sent
  interface B : Recv => Got (Option M)
  interface E
    Tap     => Seen Bool
    Deliver => Done
  state msg      : Option M := none
  state released : Bool     := false
  rule send:    on A.Send m do msg := msg.or (some m)
                               reply A.Sent
  rule recv:    on B.Recv do reply B.Got (if released then msg else none)
  rule tap:     on E.Tap do reply E.Seen msg.isSome
  rule deliver: on E.Deliver do released := released || msg.isSome
                                reply E.Done

protocol otp where
  assumes key  : KEY G
  assumes chan : AUT G
  builds  sec  : SEC G

  converter enc at A :=
    on out.Send m =>
      k <- key.Read
      chan.Send (m + k)
      reply out.Sent

  converter dec at B :=
    on out.Recv =>
      x <- chan.Recv
      k <- key.Read
      reply out.Got (x.map (· - k))

-- Nobody attacking: a flush delivers.
blocking deliverA (M : Type) for E of AUT M :=
  interface out : Flush => Done
  on out.Flush =>
    E.Deliver
    reply out.Done

blocking deliverS (M : Type) for E of SEC M :=
  interface out : Flush => Done
  on out.Flush =>
    E.Deliver
    reply out.Done

claim otp_secure : [ key : KEY G, chan : AUT G ] -[ otp, 0 ]-> sec : SEC G
where
  simulator sim :=
    state c : Option G := none
    on out.chan.Tap =>
      sent <- sec.Tap
      when not sent: reply out.chan.Seen none
      when c is none: c <-$ uniform G
      reply out.chan.Seen (some (c value))
    on out.chan.Deliver =>
      sec.Deliver
      reply out.chan.Done



end ACQuantumTest.Otp

end
