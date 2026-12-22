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

Classical code is a kernel (`ACClassical.ClassicalKernels QSys`), so a model-generic classical
specification written in [`ac-otp`](../ac-otp) (`model C`) instantiates directly on `QSys` without
copying a single line (e.g. `ACOtp.Lang.otp_secure_holds (C := QSys)` and
`ACOtp.Lang.otp_abort_secure_holds (C := QSys)`). See `ACQuantumTest/Coupling.lean` for a small
self-contained `by_coupling` regression test on `QSys`.

A quantum specification uses the bricks of `Qubit.lean` and `Qubits.lean` (`prepBB84`, `measBB84`,
`vacuum`, Paulis); see [`ac-qkd`](../ac-qkd) and [`ac-bb84`](../ac-bb84).

## What is here

| Module | Contents |
|---|---|
| `Model`, `MatrixMap`, `Register`, `Uniform`, `Classical` | `QSys` as an `AC.Model`: tensor of channels, `destroy` as the affine structure, registers by pinching, uniform draws as the maximally mixed state |
| `Embed.*` | classical code as a channel (`iota`); a classical resource's steps *are* `iota` of its `PMF` code; `res_equiv_of_coupling`: ac-classical's couplings hold on `QSys` with the same hypotheses |
| `Route` | generic `QSys` matrix-map routing, `Unit`-register collapse (`regUnitIso`, `case_unit`, `writePUnitIso`), `HSystem` parallel/fusion/switch proof helpers (`qMid`, `sumFlatRel`, `parRestrictIso`, `pairFusedHom`, `pinX`, `expectV`) |
| `Qubit`, `Qubits` | gates, twirl, preparation and measurement in a basis; `n` qubits, BB84's `prepBB84`/`measBB84` |
| `Distance`, `Release`, `ReleaseGap`, `Switch` | from states to distinguishers: trace norm and its contraction; a budget on how far two runs drift bounds every distinguisher; adaptive distinguishers reduced to one single-shot state |
| `Entropy`, `Fidelity` | Tomamichel–Leverrier's smooth min/max-entropies, sub-normalized states, generalized fidelity, purified distance |
| **`Assumptions`** | `QIFacts`, `SamplingBound`: the facts BB84's secrecy rests on, as definitions (never axioms) |
| `TL17` | Tomamichel–Leverrier's single-shot secrecy bound from those facts (`tl17_single_shot`) |

`ACQuantum.lean` has the map; module headers carry the prose.

## Building

```
./build.sh        # fetches Mathlib & Physlib caches on first run, shows only diagnostics
./build.sh test   # the tests (ACQuantumTest)
```

If you run `lake build` directly or open the repository in an editor before building, run
`lake exe cache get` first — `physlib` imports `Mathlib` in full, so without the cache Lake will
compile all of Mathlib from source. Clean build of this package (with caches): about 25 s (without
Physlib's cache, `QuantumInfo` adds about 5 min). Requires `ac-lang`, `ac-classical` and physlib
`v4.34.0`.

## Where it sits

```
Core & language:   ac-core  ←  ac-lang
Shared resources:  ac-lang  ←  ac-std
Models:            ac-lang  ←  ac-classical  ←  ac-quantum
QKD library:       {ac-std, ac-quantum}      ←  ac-qkd
Protocols:         {ac-std, ac-classical}    ←  ac-otp (model C),  ac-schnorr
                   {ac-qkd, ac-otp}          ←  ac-bb84
```
`ac-core` fixes the security model; `ac-lang` is the language; `ac-std` holds shared model-generic
resources; a model package gives the language its meaning (`ac-classical`: probability, `PMF`;
`ac-quantum`: quantum channels, physlib); `ac-qkd` holds reusable QKD building blocks; `ac-otp`,
`ac-schnorr` and `ac-bb84` are worked examples (`ac-bb84` also composes with `ac-otp` to build
`ACStd.SEC_ABORT`). Each is its own repository; clone them side by side (the `path`s in
`lakefile.toml`, and the shared `../ac-core/.lake/packages`).

## Licence

Apache-2.0 + Open-Weight AI Training License (`LicenseRef-A2OW-1.0`), see [`LICENSE`](LICENSE).
