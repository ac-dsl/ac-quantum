# ac-quantum and ac-bb84: plan

## Context

`old/AC_BB84` (6.4k lines, plus `old/AC_DSL/models/quantum`, 3.2k) specified BB84 completely but proved
little that is quantum:
- **Wrong assumption.** The protocol's own security bound was assumed (`bb84_tl : REALKEYS ~[eps_tl] IDEALKEYS`,
  `Specs.lean:407`). The availability goal G1 (honest abort) was left as a hypothesis.
- **Cost.** About 5.8k lines of simulation bookkeeping were proved with a matrix-unit evaluator (`Eval.lean`,
  `Run.lean`), with `maxHeartbeats 0` nearly everywhere and 2–40 min per module.
- **Dephasing.** Classical handlers that only forward were not ≈ a pass, so `dephI`/`normS` workarounds were needed.
- **physlib barely used.** Only `CPTPMap` and the kron lemmas. No `MState`, POVM, partial trace or trace distance.

The stack is now ready for a real quantum model: ac-core (model-generic, quantum-safe), ac-lang (one elaborator,
`ACLang/Quantum/*` tested only on a fake quantum object), ac-helpers (`fuse_q`, `split_port`) and ac-classical
(KlPMF, `by_coupling`, the VCVio bridge as the pattern for a bridge).

Goal:
- **ac-quantum** gives ac-lang's quantum meaning on top of physlib.
- **ac-bb84** holds a toy ladder that is benchmarked at every rung and ends in full BB84.

Decisions (user, 2026-11-04):
- **QI theorems.** First *assume* the two theorems as named, primitive-level assumptions: the entropic
  uncertainty relation / sampling bound, and the quantum leftover hash lemma. Neither is ever about BB84. Prove
  them later, as a separate phase.
- **Classical part.** ac-quantum requires ac-classical's model root (not `ACClassical.VCVio`). Classical
  post-processing is proved in KlPMF with `by_coupling` and moved into the quantum model by one general transfer
  theorem.
- **Toys.** They live in `ac-bb84/ACBB84/Toys/` and are deleted, or kept as examples, once BB84 is done.

Stack rules apply throughout (`ac-core/AGENTS.md` § Working on the stack):
- `build.sh` only, and `maxHeartbeats 0` is banned.
- Commit at green steps when allowed.
- Findings go to the `AGENTS.md` of the package they concern.
- ac-core changes need approval. None are expected.
- Benches are temporary.

## Toolchain facts (verified)

- **physlib pin.** `v4.34.0` (`58d73eb`) is on Mathlib `5ed2965` and Lean v4.34.0: the stack's pin, the same as VCVio.
- **Source copy.** One is at `old/AC_DSL/.lake/packages/physlib`.
- **Size.** The quantum part is `QuantumInfo/` (80 files, about 40k lines). The API we need (States, Channels,
  Measurements) is about 7k lines. Entropy is not needed until phase Q.
- **sorry.** Five physlib files contain `sorry`, including `States/Mixed/Fidelity.lean` and `ForMathlib/Misc.lean`.
  Import narrowly and check `#print axioms` (no `sorryAx`) on every headline theorem.
- **`c[` token clash** with physlib (old `dsl.md` §16.8). Check ac-lang's syntax against it in phase 0.

## API we use from physlib (`QuantumInfo/…`)

| Need | physlib |
|---|---|
| Morphisms | `CPTPMap dIn dOut`, `∘ₘ`, `⊗ᶜᵖ`, `ofEquiv`, `id`, `destroy`, `ofUnitary` (`Channels/CPTP.lean`, `Bundled.lean`) |
| Maps and Kraus | `MatrixMap.kron`, `submatrix`, `of_kraus`, `of_kraus_CPTPMap` (`Channels/MatrixMap.lean`) |
| States | `MState`, `⊗ᴹ`, `traceLeft`/`traceRight`, `ofClassical`, `uniform`, `pure` (`States/Mixed/MState.lean`) |
| Measurement | `POVM`, `measure`, `measurementMap : CPTPMap d (d × X)`, `measureDiscard` (`Measurements/POVM.lean`) |
| Distance | `TrDistance` (`States/Mixed/TraceDistance.lean`) |
| Qubits | `Qubit`, `H`, `X`, `Z` (`States/Pure/Qubit.lean`), `Ket` (`Braket.lean`) |

## Layout

```
ac-quantum/                     requires ACLang, ACHelpers, ACClassical (model root), physlib v4.34.0
  ACQuantum/Model.lean          QSys: finite nonempty decidable types, CPTPMap morphisms, SMC, Affine
  ACQuantum/Register.lean       registers (pinching case), Accept (diagonal entry), AC.Model
  ACQuantum/Classical.lean      ACLang.Uniform (maximally mixed), ACLang.Classical (finite types)
  ACQuantum/Embed.lean          ι : finite KlPMF ⥤ QSys, and the transfer theorem
  ACQuantum/Physlib.lean        bridge: states = 𝟙 ⟶ X ≃ MState, POVMs as morphisms, trace-distance bound
  ACQuantum/Qubit.lean          qubit registers, H/Paulis, BB84 preparation and measurement
  ACQuantumTest/…               model tests, ac-lang's quantum specs on the real model; Bench/ (temporary)
ac-bb84/                        requires ACQuantum (and ACClassical for the classical proofs)
  ACBB84/Toys/…                 the ladder
  ACBB84/{Algorithms,Specs,Assumptions,Proofs/…}
```

Port from `old/AC_DSL/models/quantum/AcQuantum`, cleaned, not copied wholesale:
- `CPTP.lean` (SMC from `ofEquiv`, coherence on matrix units),
- `MatrixMap.lean` (kron naturality),
- `Control.lean` (pinching `case` and its CPTP proof, `Register` instance, `Accept`),
- `Uniform.lean`.

The `Eval.lean`/`Run.lean` matrix-unit evaluators are **not** ported up front. They come in only if the phase-2
bench shows they beat the alternatives.

## Phases

Each phase has a *done when*. Each is recorded in `ac-quantum/plans/` or `ac-bb84/plans/` with `[~]`/`[x]` marks,
as stack rule 5 requires. Benchmarks and findings are recorded at every rung.

### 0. Scaffolding  [x] (Claude, 2026-11-04)
- **Work.** Create `ac-quantum` with `lakefile.toml` (sibling `path` requires, `packagesDir =
  "../ac-core/.lake/packages"`), plus physlib from git at `v4.34.0`. Copy `build.sh` from ac-classical and adjust
  its warning filter to drop physlib's warnings. Add `AGENTS.md` and `CLAUDE.md`. Fetch physlib's artifact cache
  if one is available.
- **Done when.** A file importing the API modules above and `ACLang` builds. Its time is recorded, and `stack.sh`
  is still green.

### 1. The model  [x] (Claude, 2026-11-04, uncommitted)
- **Work.**
  - QSys with `Category`, `MonoidalCategory`, `SymmetricCategory` and `AC.Affine` (`destroy`).
  - `AC.Register QSys X` for `[Fintype X] [DecidableEq X] [Nonempty X]`, with all six laws.
  - `AC.Accept` and `AC.Model`.
  - `ACLang.Uniform` (maximally mixed) and `ACLang.Classical QSys` (`Can X` = finite, nonempty, decidable;
    closed under `Unit`, `Bool`, `Option` and pairs), plus `CanHold`.
- **Tests.** Port ac-lang's `ACLangTest/Lang/Quantum.lean` specs to the real model.
- **Done when.** `./build.sh test` is green, and the headline instances' `#print axioms` shows the standard three.
  Anything ac-lang's quantum syntax gets wrong on a real model goes to ac-lang's `AGENTS.md`.

### 2. Bench suite and strategy gate (temporary, `ACQuantumTest/Bench`)  [x] benches done (Claude, 2026-11-04); gate: `benchmarks.md`
- **Micro-benchmarks**, each isolating one factor:
  - (a) A classical relay resource in QSys: its step equation.
  - (b) Prepare in basis θ, then measure in θ, is the identity on the bit.
  - (c) A one-qubit quantum one-time pad step (Pauli twirl).
  - (d) A classical step with k state fields (k = 1, 4, 8), the analogue of ac-lang's old 8-field failure.
- **Strategies to compare** (heartbeats per proof):
  - (i) Matrix units: a minimal port of the old evaluator.
  - (ii) physlib-level `simp` on `CPTPMap`/`MState`, with action on states.
  - (iii) Classical benchmarks only: proof in KlPMF plus transfer (phase 3 prototype).
- **Gate.** Show the user the table, then choose the default proof route for each kind of step
  ([[measure-before-recasting]]).

### 3. Classical transfer: one general theorem (`Embed.lean`)  [x] (Claude, 2026-11-04, uncommitted): ι built; coupling theorem and the whole pad claim on QSys (`benchmarks.md`). Abstraction over a class in ac-classical pending the user
- **ι.** A functor ι from KlPMF on finite types into QSys. It maps a stochastic kernel to the channel "dephase, then
  apply the kernel". It is strong monoidal on the nose (same carrier `X × Y`) and symmetric. It preserves `point`,
  `case`, `unif`, `discard` and `Accept`.
- **Theorems, proved once.**
  - `toProg_map`: generated `Eff` code interpreted in QSys is ι applied to its KlPMF interpretation. The proof is
    induction on `Eff`/`Body`, as `kernel_res_step` is proved.
  - `ι` maps a `Resource.Hom` (and `HomOn`) to one in QSys.
  - So a classical resource's coupling in KlPMF (`res_equiv_of_coupling`) gives `≈` in QSys against *quantum*
    distinguishers. This is sound because equality of morphisms in QSys holds on every input, including
    superposed questions.
- **Dephasing.** `case` followed by `point` is dephasing, which is idempotent and the identity on ι-images. This
  replaces the old `dephI`/`normS` with lemmas.
- **Done when.** The phase-2 benchmark (d) is proved in KlPMF by `by_coupling` and transferred, under the default
  heartbeat budget.
- If abstracting `res_equiv_of_coupling` turns out cheaper, record that in ac-classical's `AGENTS.md`. That file
  lists "for ac-quantum: abstract the theorem" as pending.

### 4. physlib bridge  [x] trimmed (Claude, 2026-11-05): qubit toolkit done, POVM/trace-distance bridge deferred to phase Q (`Physlib.lean`, `Qubit.lean`), the analogue of ac-classical's VCVio bridge
- **States.** `𝟙_ QSys ⟶ X ≃ MState X`, with `@[simp]` equations: composition acts on states, and tensor is `⊗ᴹ`.
- **Measurement.** A POVM `P : POVM Y d` gives a morphism `d ⟶ reg Y` (`measureDiscard`), with
  `Accept.prob (ρ ≫ meas) = (P.measure ρ) true`.
- **Trace-distance bound.** For a distinguisher whose run closes on prepared states,
  `|Accept D R − Accept D S| ≤ TrDistance ρ_R ρ_S`. This is the direction of Helstrom's theorem needed for
  ε-security, from `0 ≤ E ≤ 1`.
  - Stated as an ac-core `Secure` ε-2-cell for one-shot resources.
  - This is the only way trace distance enters. Security stays in ac-core's terms only.
- **Qubits.** Qubit registers `Fin n → Bool`, `hads θ`, BB84 preparation and measurement as `Ket`s and
  `ofUnitary`, with the bases' lemmas (H²=1, overlap ½).
- **Cost model.** Trivial cost model only; the work is information-theoretic. `@[overhead]` facts are added only if
  `#strength` asks for them.
- **Done when.** Benchmarks (b) and (c) close by bridge lemmas under the default budget.

### 5. Toy ladder  [~] T1 spec+lemmas, T2, T3 done; T4 classical part done; T5 hash lemma only. See ../ac-bb84/AGENTS.md (`ac-bb84/ACBB84/Toys/`)
Each toy is an ac-lang spec plus a proof. Measure it, record its findings, and fix the cause in the package
responsible before climbing.
- **T1 Quantum one-time pad.** Two key bits, one qubit, perfect security against the leak-nothing ideal (Pauli
  twirl). This is the first end-to-end quantum claim, the quantum ac-otp.
- **T2 Conjugate coding, honest.** Alice prepares (x, θ) and Bob measures in θ′. Availability: on θ = θ′ Bob holds
  x. Exercises measurement, `case` on a qubit register, and sifting through the transfer theorem.
- **T3 One-qubit BB84 against intercept-resend Eve.** An exact error rate of ¼ on sifted rounds. It tests explicit
  computation with the bridge, and is stated as a lemma rather than an AC claim if that is more natural.
- **T4 n rounds, sifting plus parameter estimation (error detection).** The honest abort bound is
  `honestAbort` (the old G1, now proved). It is classical-heavy: KlPMF, `by_coupling`, transfer, and n-fold `pow`.
- **T5 Privacy amplification as a construction.** A cq-state with min-entropy ≥ k, hashed with a two-universal
  family, gives a key resource ε-close to ideal. It holds by the *assumed* quantum leftover hash lemma (below).
- **Done when.** Each toy is green under the default heartbeat budget with no per-file overrides, and its
  heartbeats are in the plan's table.

### 6. Full BB84  [~] spec of the quantum layer and the post-processing protocol; claims blocked (ac-lang Q2), assumptions undesigned. See ../ac-bb84/AGENTS.md (`ac-bb84/ACBB84/{Specs,Proofs}`)
- **Construction.** Quantum layer, then sifting and estimation, then (error correction, if the variant needs it),
  then privacy amplification, composed with ac-lang's `;` from per-step claims, as ac-otp and ac-schnorr do.
- **Assumptions** (`Assumptions.lean`), each a named ac-lang `assumption` between *primitive* resource pairs on
  cq-states, with a literature reference:
  - the uncertainty relation / sampling bound (Tomamichel–Lim–Gisin–Renner 2012 / Tomamichel–Leverrier 2017);
  - the quantum LHL (Renner 2005; Tomamichel et al. 2011).
  - A review check: no assumption mentions a BB84 converter.
- **Corruption.** Static only (`ac-core`: quantum adaptive corruption is open research). Alice and Bob are honest
  and Eve is the adversary. Justify the ideal family `F X` in the module header, which ac-core requires of quantum.
- **Done when.**
  - `bb84_secure` is proved from the assumptions alone, availability included.
  - `#print axioms` shows the standard three, and `#leakage`/`#budget` are sensible.
  - The whole proof runs under the default budget.

### Q. Prove the assumptions (separate, after 6)
- **Work.** Prove the quantum LHL and the uncertainty / sampling bound over physlib. This needs physlib's
  `Entropy/` (min-entropy may have to be added, which would go upstream to physlib), and possibly a smooth
  min-entropy development. Plan it separately when phase 6 lands; it is mathematics, not stack ergonomics.

### 7. Cleanup
- **Remove the temporary material.** Delete `ACQuantumTest/Bench` and any old-evaluator scaffolding. Decide with
  the user whether the toys stay as examples.
- **Docs.** Module headers state the model's meaning only; the manual stays in ac-lang. Update the pending lists
  in ac-quantum's and ac-bb84's `AGENTS.md`, and add ac-quantum to `stack.sh` and `release.sh`.

## Risks (where it will hurt)

- **Register laws for the pinching `case`** (phase 1). They were proved before (`Control.lean`), so porting should
  be mechanical, but the coherence proofs on matrix units were slow ("categorical evaluation of coherence is still
  slow", AC_DSL `cc3ee40`). Measure it and keep it out of downstream proofs with `@[simp]` equations.
- **Transfer theorem** (phase 3). It depends on `res_equiv_of_coupling` going through a `Resource.Hom` whose map
  is a KlPMF morphism. If instead it goes through `≈` in KlPMF, transfer needs the hom-level statement. That would
  be a refactor of ac-classical, with the user's approval.
- **Mixed classical/quantum worlds** (T2–T5). `fuse_q` and `split_state` were never run on quantum components
  (ac-helpers B4). Findings go to ac-helpers.
- **physlib API gaps.** Probably min-entropy, cq-state conveniences, and the trace-distance/POVM inequality. Add
  them in `ACQuantum/Physlib.lean`, and mark them as upstream candidates.

## Verification

- **Checks after every phase.**
  - `./build.sh test` in ac-quantum or ac-bb84, then `../ac-core/scripts/stack.sh` (everything green, times
    printed).
  - `#count_heartbeats in` on each benchmark and toy, recorded in the plan.
  - `#print axioms` on headline theorems, with no `sorryAx` coming from physlib.
- **Phase 2 is a user gate:** show the strategy table before any default route is fixed.
- **End to end.**
  - `bb84_secure` holds under the default heartbeat limit and depends only on the two named primitive assumptions.
  - A grep confirms that no `maxHeartbeats` or `maxRecDepth` overrides exist in ac-quantum or ac-bb84.
