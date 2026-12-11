# ac-quantum

The quantum model of the AC DSL: specifications written in [`ac-lang`](../ac-lang) read as quantum
channels (`model ACQuantum.QSys`), on [physlib](https://github.com/leanprover-community/physlib)'s
`CPTPMap`. Objects are finite nonempty types of basis labels; morphisms are channels; classical
registers are pinched (dephased) systems.

**Status: v0.1.0, experimental.** Standard axioms in this package. physlib itself has `sorry` in
five files (`States/Mixed/Fidelity`, `ClassicalInfo/Capacity`, `Capacity/Capacity`,
`ForMathlib/Misc`, `ForMathlib/HermitianMat/CFC`): imports are narrow, and headline theorems are
checked with `#print axioms`. Static corruption only; quantum adaptive corruption is open.

## An example

Classical code is a kernel, so a classical specification means the same in both models, and is
proved by the same tactic. The one-time pad of [`ac-otp`](../ac-otp), unchanged, on `QSys`
(`ACQuantumTest/Otp/`):

```lean
model ACQuantum.QSys
-- KEY, AUT, SEC, otp, otp_secure: the text of ac-otp/ACOtp/Lang.lean

theorem otp_secure_Q : otp_secure.statement G := by
  by_coupling (κG G) up to (νG G) [SEC, otp_secure, KEY, AUT, otp, deliverA, deliverS] with c s r
  all_goals first
    | simp [sub_sub_cancel]
    | (rw [← bind_uniform_equiv (Equiv.addLeft s)]; simp)
```

A quantum specification uses the bricks of `Qubit.lean` and `Qubits.lean` (`prepBB84`, `measBB84`,
`vacuum`, Paulis); see [`ac-bb84`](../ac-bb84), the example this package was built for.

## What is here

| Module | Contents |
|---|---|
| `Model`, `MatrixMap`, `Register`, `Uniform`, `Classical` | `QSys` as an `AC.Model`: tensor of channels, `destroy` as the affine structure, registers by pinching, uniform draws as the maximally mixed state |
| `Embed.*` | classical code as a channel (`iota`); a classical resource's steps *are* `iota` of its `PMF` code; `res_equiv_of_coupling`: ac-classical's couplings hold on `QSys` with the same hypotheses |
| `Qubit`, `Qubits` | gates, twirl, preparation and measurement in a basis; `n` qubits, BB84's `prepBB84`/`measBB84` |
| `Distance`, `Release`, `ReleaseGap`, `Switch` | from states to distinguishers: trace norm and its contraction; a budget on how far two runs drift bounds every distinguisher; adaptive distinguishers reduced to one single-shot state |
| `Entropy`, `Fidelity` | Tomamichel–Leverrier's smooth min/max-entropies, sub-normalized states, generalized fidelity, purified distance |
| **`Assumptions`** | `QIFacts`, `SamplingBound`: the facts BB84's secrecy rests on, as definitions (never axioms) |
| `TL17` | Tomamichel–Leverrier's single-shot secrecy bound from those facts (`tl17_single_shot`) |

`ACQuantum.lean` has the map; module headers carry the prose.

## Building

```
./build.sh        # diagnostics only
./build.sh test   # the tests (ACQuantumTest)
```

Clean build: physlib's `QuantumInfo` slice about 5 min, this package about 25 s. Requires `ac-lang`,
`ac-classical` and physlib `v4.34.0`.

## Where it sits

```
ac-core  ←  ac-lang  ←  ac-classical  ←  ac-quantum
                          ↑       ↑           ↑
                       ac-otp  ac-schnorr   ac-bb84
```
`ac-core` fixes the security model; `ac-lang` is the language; a model package gives the language its
meaning (`ac-classical`: probability, `PMF`; `ac-quantum`: quantum channels, physlib); `ac-otp`,
`ac-schnorr` and `ac-bb84` are worked examples. Each is its own repository; clone them side by side
(the `path`s in `lakefile.toml`, and the shared `../ac-core/.lake/packages`).

## Licence

Apache-2.0, see [`LICENSE`](LICENSE).
