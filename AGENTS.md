# ac-quantum: state, pending work, and what it owes

For agents picking up work on the AC stack. The working rules for every package are in
`../ac-core/AGENTS.md` (§ Working on the stack); read them first. What a model package owes is in
`../ac-core/AGENTS.md` and `../ac-lang/AGENTS.md` (§ Requirements). `plans/` was dropped in `2cd9a54`: a `plans/X.md` named below is read with `git show 2cd9a54~1:plans/X.md`.

## State

All committed. The model, the qubit bricks and the kernel embedding landed 2026-11-04 (`b69b333`); smooth
entropies and the bridge to distinguishers 2026-11-11/18; `Fidelity` 2026-11-26 (`7e19010`); `Switch`, `TL17` and
the EPR and measurement lemmas of `Qubits` 2026-12-08 (`2cd9a54`, which also dropped ac-helpers, `plans/` and the
benchmarks). With them **BB84 is proved end to end from `QIFacts` and `SamplingBound`** (`../ac-bb84`,
`bb84_secure_from_assumptions`, standard axioms). The run report and benchmark numbers are
`plans/REPORT.md` and `plans/benchmarks.md` in history.
`ACQuantum.QSys` is an `AC.Model`: finite nonempty types and physlib's `CPTPMap`, `AC.Affine` by
`destroy`, registers by the pinching sum (`Register`), `Accept` as the diagonal entry, `ACLang.Uniform`
as the maximally mixed state, `ACLang.Classical` holding the finite nonempty types (`Classical`).
**Classical code is a kernel** (`Embed/`): `iota` turns a finite kernel into a channel (`Iota`), a
classical resource's step and preparation *are* `iota` of the `PMF` computation of its handler
(`Reading`: `res_step_eq`, `res_init_eq`), `iota` commutes with composition and with a state map beside a
port (`Whisker`), and so **`res_equiv_of_coupling` holds on `QSys` with the same `PMF` hypotheses as in
ac-classical** (`Coupling`). The whole one-time pad claim (security and availability) is proved on
`QSys` in 44k heartbeats by ac-classical's own `by_coupling` (`ACQuantumTest/Otp/Couple.lean`), standard axioms only. `toPMF` is
ac-classical's, defined once for any model; `QSys` is an instance of its class `ClassicalKernels`.
`Qubit.lean` (gates, twirl, `prep`/`meas` in a basis with the match/mismatch facts) and `Qubits.lean`
(`n` qubits, `hads`, `prepBB84`, `measBB84`) are BB84's quantum bricks.
**Smooth entropies** (`Entropy.lean`, 2026-11-11) are Tomamichel–Leverrier's (arXiv:1506.08458 §2) on physlib's
`HermitianMat`, in nats, `EReal`-valued:
- sub-normalized states, the generalized fidelity and purified distance;
- `Hmin` and `Hmax` (fidelity form), and their smooth versions;
- cq states by blocks (`cq`), with `restrict` and `prob`.

Proved there: the support bound `Hmax_diagonal_le`; a cq state's trace and positivity (`trace_cq`, `cq_nonneg`).
**The bridge from states to distinguishers** (2026-11-12, `Distance.lean`, `Release.lean`, `ReleaseGap.lean`):
- the trace norm, its contraction under channels, and a verdict seeing at most half of it;
- `Budget.dist_le`: two resources that differ at one step are ε-close to every distinguisher if a budget (a function
  of the joint state) covers how far their runs drift. Branches on any register instance are read through the model's
  (`finite_of_register`, ac-core `AC.System.Transfer`).
- `Budget.ofRelease`: the budget is the gap a release would open now; a protocol shows only a start bound and per-step
  facts.
- `Budget.ofReleaseFix` (2026-11-18): the same, on the states a map `pin` fixes (typically a pinch of the classical
  fields no step writes): the start must be fixed by it and the ideal steps commute with it. Needed when the two worlds'
  steps read different fields: over arbitrary states a read (a dephasing) on one side only keeps the gap open, so
  `ofRelease`'s step obligation is false (T4: the honest `Get` reads the seed, the ideal one does not).
- Measured: `run_le` 21.8k heartbeats, `dist_le` 4.0k. Standard axioms.
- Reading preparations on matrices (`Distance.lean`): `stateOf_m_comp`, `stateOf_m_eq`, and a register prepared in
  front is `|v⟩⟨v| ⊗ M` (`mm_point_whiskerRight`).

**From adaptive distinguishers to one state** (2026-12-08, `Switch.lean`): `dist_le_of_bad_switch` (two worlds that
agree until a bad event, bounded by a nonnegative supermartingale) and `dist_le_of_phase_switch` (an irreversible
switch at one port: any adaptive distinguisher's advantage is a single sub-normalized pre-switch state's), for
resources whose classical register stays pinched.
**TL17's secrecy bound** (2026-12-08, `TL17.lean`): `tl17_single_shot`, the single-shot bound of
Tomamichel–Leverrier (Thm. 3, §7, `δ = 0`, `r = 0`) for any sub-normalized state, from `QIFacts` and
`SamplingBound`; with `tl17_hmax_le`, reindexing invariance of the entropies, post-measurement and `cq` lemmas,
and Hamming-ball volume. `Qubits` gained the EPR state `eprN`, honest measurement (`prepBB84_measBB84_honest`),
`eprN_meas_case`, and the BB84 measurement operators (`bb84Kraus`) for the overlap `c = 2^{-m}`.
**Fidelity** (2026-11-26, `Fidelity.lean`): root and generalized fidelity and the purified distance are symmetric,
also for sub-normalized states (`purifiedDist_comm_subnormal`).

**The facts BB84's secrecy assumes** are in `Assumptions.lean`, as definitions (`QIFacts`, `SamplingBound`), never
axioms. Design and checks are in `plans/assumptions.md`. Ported from `../old/AC_DSL/models/quantum` (`MatrixMap`, `Model`, `Register`,
`Uniform`); the old matrix-unit evaluators are not ported (matrices are reached only through the
folded lemmas `mm_unitary`, `mm_point`, `mm_unif`, `mm_discard`, `mm_case_leftUnitor`, `mm_iota`).

- **Dependencies.** ACLang, ACClassical (the model root: VCVio is in the manifest, because
  ACClassical requires it, but is built only by modules importing `ACClassical.VCVio.*`), and physlib
  `v4.34.0` (`58d73eb`) from git, on the stack's Mathlib `5ed2965`. physlib brings `doc-gen4` and its
  dependencies into the shared `packagesDir` (`../ac-core/.lake/packages`).
- **Clean build:** physlib's `QuantumInfo` slice about 5 min; the package itself about 25 s.
- **physlib facts.** `CPTPMap dIn dOut ℂ` (the scalar is explicit); five physlib files contain `sorry`
  (`States/Mixed/Fidelity`, `ClassicalInfo/Capacity`, `Capacity/Capacity`, `ForMathlib/Misc`,
  `ForMathlib/HermitianMat/CFC`): import narrowly and check `#print axioms` on headline theorems.
- `lake update physlib` ends with "mathlib: failed to fetch cache" (its post-update hook wants a `cache`
  binary this stack never builds). Harmless: the manifest is written and the pins are unchanged.

## Pending

- Discharging the sole remaining hypothesis `UncertaintyRelation` (TL17 Prop. 4, stage 5 in `../ac-bb84/AGENTS.md`).
  The other six hypotheses in `Assumptions.lean` are now discharged unconditionally from Lean's standard axioms:
  `Sampling.lean` (`samplingBound_holds`), `Smoothing.lean` (`smoothingEvent_holds`), `PurifiedDist.lean` (Uhlmann,
  CPTP/projection monotonicity, Fuchs–van de Graaf, Uhlmann extension), `LeftoverHash.lean` (`leftoverHash_holds`),
  and `SmoothToolkit.lean` (`dataProcessing_holds`, `chainRule_holds`, `restrictEvent_holds`, `QIFacts.ofUncertainty`).

## Findings

- **One register instance (F1, 2026-11-04).** `ACLang.Classical.register` takes only `Can X : Prop`, so
  the basis data (`Fintype`, `DecidableEq`) must come from `Finite` by choice (`Fintype.ofFinite`,
  `Classical.decEq`). If `Register QSys X` also had a direct instance on `[Fintype X] [DecidableEq X]`,
  generated code and `CanHold.register` would disagree on that data, and elaboration of a spec failed
  (type mismatch) after a 600 s timeout. So the only instance is on `[Finite X] [Nonempty X]`
  (`Register.lean`, over the generic `regOf`), and `Uniform.lean` states everything with the same local
  instances. Consequence for phase 4: physlib lemmas about `Bool` see `Fintype.ofFinite Bool`, not
  `instFintypeBool`; bridge lemmas must transport along `Subsingleton.elim`.
- **Pass lists explicitly (F2, 2026-11-04).** `ctx`, `regs`, `Vals`, `ev` recurse on the list, so
  `mm_writeVals _ av` (list as `_`) made the elaborator hang for good (not heartbeat-bounded: the
  unifier loops on `ctx (regs ?Ts)`). Write the list.
- **`iota` is a functor onto the classical part, not into identities (F3).** `iota (pure) ` is the
  *pinching* of `X`, not `𝟙 X`; `iota_comp` is `bind`. Harmless for couplings (every step starts by
  reading, i.e. pinching, its state), but never state `iota κ = 𝟙`.
- **Coupling theorem needs no new tactics (F4).** `toPMF` is now ac-classical's generic one and `QSys` is an
  instance of its class `ClassicalKernels` (`Embed/Coupling.lean`), so ac-classical's `by_coupling` proves
  claims on `QSys` as it does on `KlPMF` (`ACQuantumTest/Otp/Couple.lean`: the pad, same text, 44k).
- **Finite types only.** `CanHold QSys ℕ` fails, as designed: a spec that keeps a counter uses `Fin n`.

## Constraints (do not relitigate)

- **Security in ac-core's terms only.** A trace-distance bound is a lemma that yields an ε-2-cell, never a
  notion of security of its own.
- **No `maxHeartbeats 0`** (`build.sh` refuses it); benchmarks are temporary (the last ones, `ACQuantumTest/Bench`, were removed in `2cd9a54`).
- **Classical code is proved in `KlPMF` and transferred** by one general theorem (`Embed`), not re-proved
  per protocol.
- **Static corruption only.** Quantum adaptive corruption is open research (`../ac-core/AGENTS.md`).

## Checking work

`./build.sh test`, then `../ac-core/scripts/stack.sh`. Build only through `build.sh`; a one-file check
(`lake env lean F.lean`) goes through `2>&1 | head -40`.
