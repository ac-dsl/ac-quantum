# Report: ac-quantum and ac-bb84 (autonomous run, 2026-11-05)

Everything below is **uncommitted** (nothing was committed in any repository). `ac-core` is untouched.
All checks green at the end: `ac-core/scripts/stack.sh` (ac-core … ac-schnorr), `ac-quantum/build.sh test`,
`ac-bb84/build.sh`. No `sorry`, no `maxHeartbeats` override, standard axioms only (checked on the
headline theorems).

## 1. What you asked for, and what came of it

**1. `toPMF` once and for all — done.** `ac-classical/ACClassical/ToPMF.lean` defines `toPMF` for any
model with classical data, its simp lemmas, and a class `ClassicalKernels C` whose single field is the
coupling theorem. `KlPMF` re-exports the names (`export` in `Eff.lean`, so no downstream file changed)
and is an instance; `QSys` is the second instance. `couple`, `couple_map`, `by_coupling` use the generic
theorems. **The pad's proof from ac-otp, text unchanged, is accepted on the quantum model** by the stock
`by_coupling` (44k heartbeats; KlPMF: 45k). ac-otp and ac-schnorr rebuild untouched.

**2. Phase 4 and the rest** — partly. Table:

| Phase | Status | Where |
|---|---|---|
| 0 scaffolding | done | `ac-quantum` (lakefile, physlib `v4.34.0`, `build.sh`) |
| 1 model | done | `ACQuantum/{MatrixMap,Model,Register,Uniform,Classical}.lean`; ac-lang's quantum spec test runs on a real qubit |
| 2 benchmarks | done | `plans/benchmarks.md`; `ACQuantumTest/Bench/{Fields,Generic}.lean` (temporary) |
| 3 classical kernels in `QSys` | done | `ACQuantum/Embed/{Iota,Reading,Whisker,Coupling}.lean` |
| 4 qubit toolkit | done; POVM/trace-distance bridge deferred | `ACQuantum/{Qubit,Qubits}.lean` |
| 5 toys | T2, T3 proved; T1 spec + its two facts proved, claim unproved; T4 classical part proved; T5 hash lemma only | `ac-bb84/ACBB84/Toys/`, `Algorithms.lean` |
| 6 full BB84 | **not done**: spec of the quantum layer and `post` elaborates, claims blocked | `ac-bb84/ACBB84/Specs.lean` |
| Q prove the QI assumptions | not started (out of reach of one session) | — |
| 7 cleanup | for tomorrow (§5) | — |

## 2. What is proved (all in Lean, no assumptions)

- The quantum model `QSys` is an `AC.Model` with registers, `Accept`, uniform draws, and holds the finite
  types. Standard axioms (`ACQuantumTest/Model.lean`).
- **Classical code is a kernel in `QSys`** (`Embed/`): `iota` (Kraus operators `√κ(x)(y)|y⟩⟨x|`) is a
  channel; a classical resource's step and preparation are `iota` of the `PMF` computation of its handler
  (`res_step_eq`, `res_init_eq`); `iota` commutes with composition and with a state map beside a port; hence
  `ClassicalKernels QSys`, i.e. coupling proofs work as in the classical model.
- Qubit facts: `had_had`, `xC_xC`, `zC_zC`, `pauli_unpauli` (the pad decrypts), `twirl` (a uniform Pauli
  maps any qubit to the maximally mixed state), `prep_meas_same`, `prep_meas_diff` (same basis: the bit;
  other basis: a fair coin), `prep_had_dephase`.
- T3: Eve guesses the basis → Bob holds the bit (`guessed`); misses → a fair coin (`missed`): error ¼.
- BB84's classical post-processing, honest run: the test passes, Bob's raw key equals Alice's, both
  finish with the same key (`honest_keys_agree`), it aborts only when too few positions are sifted
  (`honest_abort_iff`). This proves for the honest case what the old repository left as hypothesis "G1".
- A hash with uniform offset is uniform whatever it hashes (`hash_offset_injective`).

## 3. What is not done, and why

- **BB84's security claim.** Three obstacles, in order:
  1. *Elaborator limitation* (ac-lang finding Q2, `ac-lang/AGENTS.md`): a call after a classical call result,
     in a handler that holds qubits, generates ill-typed code. The old repository's simulator for
     the post-processing claim is built from exactly that shape (`ac-bb84/plans/post_secure.repro.lean.txt`).
  2. *No proof tool for hybrid worlds.* A claim whose resources hold qubits is not covered by fusion
     (the manual says "prove on the core"). I set up T1's simulation (`equiv_of_hom`): the state map alone is
     between two deeply nested `toRes.State`, and every port's equation runs through the whole composite;
     the proof also needs a normaliser (the key must be forgotten once the ciphertext is taken). This is the
     old repository's pain again, now with the stack's tools but without a tool for it. Estimated: a tool
     for "resources with one quantum cell" is a project of its own.
  3. *The assumptions are undesigned.* A min-entropy bound is about a state, not a resource; physlib has no
     min-entropy. Options (a)–(c) are in `ac-bb84/AGENTS.md`; this needs your input before any code.
- T1's claim `qotp_secure` is stated (elaborates) but unproved, for reason 2. Its content is proved as
  `qotp_correct`/`qotp_secret`.
- T5 (privacy amplification as a construction) needs the assumption design (3).
- Phase Q, and the physlib bridge for POVMs and the trace-distance bound: not needed until Q.

## 4. Findings worth knowing (details in the AGENTS files)

- **ac-lang Q1 (fixed)**: a classical variable as the argument of a quantum operation failed. One-line fix
  in `ACLang/Quantum/Elab/Stmt.lean` (`genOp` falls back to the function alone), with a test. Without
  it no protocol can choose a gate or a basis from a classical value.
- **ac-lang Q2 (open)**, **Q3 (syntax traps)**, **Q4 (faces are matched by party, so a reverse channel
  needs a mirrored resource)**: `ac-lang/AGENTS.md`.
- **Classical steps are cheap and model-independent**: the register β-law, proved once for closed programs
  (`writeVals_close_readVals`, `res_step_pure`, `ACQuantumTest/Bench/Generic.lean`): 589–1103 heartbeats
  at 1–8 state fields. Candidate for ac-helpers (noted in its `AGENTS.md`).
- **Quantum steps in matrices** cost 17–22k heartbeats for one qubit; they are reached only through folded
  lemmas (`mm_unitary`, `mm_point`, `mm_unif`, `mm_discard`, `mm_case_leftUnitor`, `mm_iota`).
- **Instance data** (`Fintype.ofFinite` for the register against physlib's own instances) is the recurring
  friction; the model has exactly one `Register` instance for that reason (F1).
- **Elaboration hang**: lemmas about `ctx`/`regs`/`Vals`/`ev` with the list left as `_` loop forever and are
  not bounded by heartbeats (F2). Pass the list.

## 5. For tomorrow: what to keep, stash, decide

Proposed final layout (to discuss):
- **Keep as is**: `ac-quantum` library (`ACQuantum/*`), its tests (`Model`, `Lang`, `Otp/*`); the ac-classical
  refactor (`ToPMF.lean`, class, generic tactics); the ac-lang Q1 fix; `ac-bb84/Algorithms.lean`, `T2`, `T3`.
- **Move**: `Bench/Generic.lean`'s two theorems to ac-helpers (`ACHelpers.Target.Eff`).
- **Remove at cleanup** (temporary by your rule): `ACQuantumTest/Bench/Fields.lean` (numbers are in
  `plans/benchmarks.md`), `Bench/Generic.lean` after the move; `ac-bb84/plans/post_secure.repro.lean.txt` once Q2 is fixed.
- **Decide**: (i) commit policy: three repos changed (`ac-lang`, `ac-classical`, `ac-helpers` notes) and two
  are new (`ac-quantum`, `ac-bb84`, both `git init`ed, nothing committed); (ii) add ac-quantum/ac-bb84 to
  `ac-core/scripts/stack.sh` (an ac-core change); (iii) the assumption design for BB84; (iv) whether to
  invest in a hybrid-world simulation tool (T1, `qlayer_secure`) or fix ac-lang Q2 first; (v) whether T1's
  channel model (Eve can only take the ciphertext away) is the right toy.

## 6. Files touched outside the new packages (all uncommitted; `git diff` in each)

- `ac-classical`: new `ACClassical/ToPMF.lean`; edited `ACClassical.lean`, `ACClassical/Eff.lean`,
  `ACClassical/Coupling.lean`, `AGENTS.md`.
- `ac-lang`: `ACLang/Quantum/Elab/Stmt.lean` (Q1), `ACLangTest/Lang/Quantum.lean` (test), `doc/lang.md`
  (regenerated line number), `AGENTS.md` (findings).
- `ac-helpers`: `AGENTS.md` (pending item: the generic step theorem).
- Shared `ac-core/.lake/packages` gained physlib and `doc-gen4` with its dependencies (clones, no pin moved).

## 7. Reproduce

`cd ac-quantum && ./build.sh test`; `cd ac-bb84 && ./build.sh`; `ac-core/scripts/stack.sh`.
Timings: ac-quantum clean ≈ 25 s plus ≈ 5 min once for physlib; the pad on `QSys` 44k heartbeats.


## 8. Update (later the same day): ac-lang Q2 fixed, BB84 specification complete

- **Q2 fixed** (`ac-lang`, commit `1ea689f`): cause was an empty context list `[]` whose element type was left to
  unification (`listOf` now types it). Regression test `twoCalls`. The old repository's post-processing simulator,
  unchanged apart from syntax, now elaborates.
- **BB84 is fully specified** (`ac-bb84/ACBB84/Specs.lean`): `KEY`, `QCHAN`, `AUTH`, `AUTHR`, `QMEAS`, blockers, protocols
  `qlayer`, `post`, claims `qlayer_secure`, `post_secure` (error a parameter `ε`), the pipeline `bb84`, and
  `bb84_secure_of : qlayer_secure.statement → post_secure.statement → bb84_secure.statement`, **proved** (standard
  axioms). So what remains of BB84 is exactly the two step claims.
- **Nesting question**: answered with probes in `plans/hybrid-proofs.md`: the worlds are shallow; the missing piece is a
  `cc`-normal-form theorem for hybrid leaves. No refactor of the worlds needed.
- Commits: `ac-lang` `1ea689f`, `ac-classical` `4c16c78`, `ac-helpers` (notes), `ac-quantum` `eefdea5`, `ac-bb84` `7da3f05`.


## 9. Update (2026-11-09): hybrid bodies are generated as data

As decided: the DSL now generates quantum bodies as `QCode` (a deep embedding, the analogue of `Eff`), compiled once.
Details and what the proofs need next: `plans/hybrid-proofs.md` (§ Status). Commits (`ac-lang`): `9043818`, `767568e`,
`90b342e`. All tests, the stack, `ac-quantum` and `ac-bb84` pass. Not yet started: the proof library (items 1–5 there) and the
`qlayer_secure`/`qotp_secure` proofs.
