# Phase 2: benchmarks and the strategy gate

Heartbeats, deterministic, default limit 200k, `#count_heartbeats in` (files: `ACQuantumTest/Bench/`,
temporary). All on the real model `QSys`, 2026-11-04.

## Results

| Bench | What | Route | Heartbeats |
|---|---|---|---|
| (d) k=1,2,4,8 | classical step of a generated resource with k Bool state fields, from a known state | **register β-law, generic theorem** (`res_step_pure`) | 589 / 572 / 747 / 1103 |
| (d) k=1 | the same | per-instance `simp` with run equations and `case_point` | stuck at 1.8k: `case_point` does not fire under `simp` (shape lost); not closed |
| (d) k=1 | the same | matrix units (`mm_ext`, `simp` on `caseMap`/`select`) | not closed after 2.7k: nested `Register.case` on `kron`s of prepared states remain |
| (a) | classical relay | = (d) at k=1 | 589 |
| (b1) | `had ≫ had = 𝟙` | matrices of the unitary (`hmat * hmat = 1`) | 615 |
| (b2) | prepare, `had`, `had` = prepare | rewrite with (b1) | 115 |
| (b3) | prepare in Z, `had`, measure = fair coin (wrong basis) | matrix units, entry by entry | 17,071 |
| (c) | Pauli twirl: `sample (Bool × Bool) pauli = discard ≫ unif` | matrix units, entry by entry | 22,386 |

Spec elaboration (resources with 1, 2, 4, 8 fields, together): 5 s. ac-lang's quantum spec test: 19 s.
KlPMF reference for (d), k=8: 974 (ac-lang's earlier experiment; `kernel_res_step`).

## Findings

1. **Classical steps are cheap and model-independent** once the register β-law is proved by induction
   (`writeVals_close_readVals`, a `close` version of ac-lang's `writeVals_eval_readVals`, which did not
   exist). Cost is nearly flat in k. Without it, `simp` cannot do the job (`case_point` needs a shape that
   `simp` normalises away), and the matrix route is the old evaluator.
2. **The quantum content costs 15–25k per small step**, in matrices, and grows with the dimension
   (entry count): a qubit is 2×2, BB84's n-qubit register `Bits n` is 2ⁿ × 2ⁿ. Lemmas that keep `mm` folded
   (`mm_unitary`, `mm_point`, `mm_unif`, `mm_discard`, `register_point/case`) are what made (b3) and (c)
   close; they are the miniature of the old 2.3k-line evaluator.
3. **Instance data is the recurring friction.** Every statement mixing physlib (`Fintype Bool`) and the
   register (`Fintype.ofFinite Bool`) needs a transport lemma: `sum_bool_any`, `card_bool_any`, `unif_eq`,
   `mm_sample`, `uniform` instances for any `Fintype`. Done once in the model for uniform draws; each
   physlib-facing lemma repeats it.
4. **All randomness in BB84's classical part is uniform draws** (bases, test subset, hash choice) and
   deterministic tests, so the model laws `sample_perm`/`sample_const` plus the β-law may cover more
   than expected without any kernel-level coupling.

## Decisions for the gate

- **Classical steps:** adopt the generic theorem (move it to ac-helpers) as the default route; no
  per-model reading needed.
- **Quantum steps:** matrices with folded `mm` lemmas (not a ported evaluator); build the lemma set in
  `ACQuantum` as benches require it. Revisit for n-qubit registers in T3/T4.
- **Open (phase 3):** is the embedding ι from `KlPMF` still worth it, given 4. above? ι is what lets
  `by_coupling` (arbitrary kernels) carry over; uniform-draw couplings might need only the model laws.
  Not prototyped: phase 3 starts with a probe of this, on the pad.

## Phase 3 probe: the one-time pad on `QSys` (2026-11-04)

Files: `ACQuantumTest/Otp/Spec.lean` (in the tests), `ACQuantumTest/Otp/Fuse.lean` (probe, `sorry`, not built).

| Step | Result |
|---|---|
| Elaborate ac-otp's specification unchanged (KEY, AUT, SEC, protocol, both blockers, claim, truncation, pipeline claim) with `model ACQuantum.QSys` | works, 10 s, no changes to the text |
| Fuse both worlds of `otp_secure` (`fuse_q` via ac-classical's `fuseBoth`) | works unchanged: each side is one `CIface.Handler.res … .toConv.q`; 13,357 heartbeats |
| Coupling theorem and the equations | **not model-generic yet**, see below |

What is left of `by_coupling` is KlPMF-specific in exactly two places:
`res_equiv_of_coupling` (the state maps `stateK κ`, `stateK ν` are kernels `Vals Ts → PMF …`) and the
equation computation (`fused_simp` / `kernel_answer_close`: a fused step is read as the `PMF` computation
`toPMF (h j q v)`). Everything else is shared: the spec, fusion, `equiv_of_homOn`, `split_port`,
`split_state`, the simp set on `toPMF` terms and the pad's own mathematics.

Two ways to close the gap, for the gate:
1. **Embedding ι** (the general route): a finite-type kernel `κ : X → PMF Y` is the channel with Kraus
   operators `√κ(x)(y) · |y⟩⟨x|`. Prove once: ι is a functor (composition is `bind`), commutes with
   whiskering, and `kernel_res_step` for `QSys` (`writeVals v ≫ step = ι (toPMF (handler …))`, by
   induction on `Eff`, using the β-law and the sample laws). Then `res_equiv_of_coupling`, `couple`,
   `by_coupling` and the whole tactic set carry over, stated for a class `ClassicalKernels C`.
   Estimated 300–500 lines in `ACQuantum/Embed.lean` plus abstracting ac-classical's `Coupling.lean`.
2. **Model laws only** (`sample_perm`, `sample_const`, β-law, no kernels): the pad's mathematics is
   exactly `sample_perm`, but the state maps must be programs (`readVals` then `sample`), and the
   equation computation has to be rebuilt as a denotation of `Eff` into morphisms. No reuse of
   `fused_simp`, and every new protocol has to be computed in that denotation.

Recommendation: 1.

## Phase 3 result: the embedding ι works (2026-11-04)

`ACQuantum/Embed/{Iota,Reading,Whisker,Coupling}.lean` (about 900 lines, no `sorry`, standard axioms).

| Piece | Statement |
|---|---|
| `iota κ` | the channel with Kraus operators `√κ(x)(y)·\|y⟩⟨x\|`; `mm_iota`: diagonal in, diagonal out |
| `iota_comp` | `iota κ ≫ iota ℓ = iota (bind)` |
| `res_step_eq` / `res_init_eq` | a classical resource's step / preparation in `QSys` is `iota` of the `PMF` computation of its handler (`mm_readVals`, `mm_toProg`, `close_sampleAt`) |
| `whiskerLeft_iota_comp`, `iota_comp_whiskerLeft` | a state map beside a port, before / after a kernel, is one kernel |
| `res_equiv_of_coupling` | ac-classical's theorem, same `PMF` hypotheses, by `equiv_of_homOn` with `ι ν`, `ι κ` |
| `otp_secure_Q` (security **and** availability) | ac-otp's claim, `qcouple` + ac-classical's three closing lines: **44,430 heartbeats** (KlPMF: 45.4k) |

Costs of the pieces: spec 10 s, fusion 13k, coupling equations the rest. The matrix route is needed only
for the lemma set of `Embed`; no protocol proof touches matrices.

What remains for the general route (not done): abstract ac-classical's `toPMF`, its simp lemmas, and
`couple`/`by_coupling` over a class of models whose classical part reads as kernels (`QSys.toPMF` and
`KlPMF.toPMF` are two copies of one definition); a `ClassicalKernels C` class with fields `toPMF`-reading,
`res_equiv_of_coupling`, would let one `by_coupling` serve both. Needs the user's decision (touches
ac-classical).

## Gate A': alice's leaf of `qlayer_secure` (2026-11-09)

Probe: `../ac-bb84/plans/qlayer_alice_leaf.probe.lean.txt`. No `erw`, no `unseal`, default heartbeat limit.

| Piece | Heartbeats |
|---|---|
| peel of the claim to the leaves (`ofLeaves`, `ofWrap`, `ofPar`) | ~720 |
| `leafA`: init and the `Prepare` port, every valuation (`hom_attach_of_ports`, `QNorm` laws) | 16,339 |
| of which the port (all valuations) | ~13.7k |
| ideal side as `HRes` data (`isoIdeal`) | 1,008 |
| the claim with alice's leaf plugged in (other leaves `sorry`) | 1,676 |

Old route, for comparison: one `Register.case` equation 10–15k without closing it; pushing frames with
`repeat erw` 1.5M.

## Gate B, security half of `qlayer_secure` (2026-11-10)

Probe: `../ac-bb84/plans/qlayer_secure.probe.lean.txt` (every leaf, both coherence equations; availability `sorry`).
No `erw`, no `unseal`, no `unfold`; default heartbeat limit.

| Piece | Heartbeats |
|---|---|
| alice's leaf (`hom_attach_of_ports`, Prepare) | 16,473 |
| bob's leaf (`hom_attach_of_ports`, Measure, with init) | 24,079 |
| adversary leaf (`attach_hom_of_ports`, Take/Put/Pass, with init) | 41,582 |
| ideal side as `HRes` data (`isoIdeal`) | 1,008 |
| leaf maps through the one map of states `M` (alice, bob, adversary) | 3,487 + 3,486 + 3,380 |
| the claim: skeleton, isomorphisms, both coherence equations (`hhP`, `hh`) | 18,438 |
| **total, security** | **≈112k** |

The adversary leaf splits every port on all three fields it could read (14 cases, ~2.5k each); splitting on the
guards instead would roughly halve it. Availability (`σ.comp βR ≈ βF`) is open: see `hybrid-proofs.md`.

## Probe (b), 2026-11-10: one-to-one adapters as relays

Patch: `../ac-lang/plans/adapter_relay.probe.patch` (15 lines in `genAdapter`: a relay when every outside question has
exactly one component question of the same tag and types). Reverted after measuring.

| Measurement | Eff adapter (now) | relay adapter (b) |
|---|---|---|
| claims whose adapter changes | — | `otp_secure` (ac-otp, ac-quantum), `wfwd_secure` (ac-classical test), `qlayer_secure` |
| pad `otp_secure_holds` (KlPMF, ac-otp) | 42,125 | 41,451 |
| `trunc_holds` (ac-otp) | 11,505 | 11,506 |
| pad `otp_secure_Q` (QSys, ac-quantum) | 43,786 | 43,544 |
| `qlayer_secure` availability | not closed: β for two reads through call frames | **16,104**, no new lemma |

Every package builds and tests green under (b). `post_secure`'s adapter fans one `Flush` out to three components, so (b)
does not apply to it.

## Gate B met (2026-11-10): `qlayer_secure` (`../ac-bb84/ACBB84/Proofs/QLayer.lean`)

Standard axioms; no `erw`, `unseal`, `unfold`, `maxHeartbeats`; default heartbeat limit. The claim's adapter is now a
relay (ac-lang `genAdapter`).

| Piece | Heartbeats |
|---|---|
| alice's leaf | 16,501 |
| bob's leaf | 24,121 |
| adversary leaf | 41,869 |
| ideal side as `HRes` data (`isoIdeal`) | 1,011 |
| leaf maps through `M` (alice, bob, adversary) | 3,517 + 3,516 + 3,401 |
| availability (`qlayer_available`) | 19,069 |
| the claim: skeleton, isomorphisms, both coherence equations | 18,389 |
| **total** | **131,394** |

## The bridge (2026-11-12)

| Piece | Heartbeats |
|---|---|
| `finite_of_register` | 2,421 |
| `Budget.run_le` (induction on programs) | 21,825 |
| `Budget.dist_le` | 4,021 |

Sizes: `Distance.lean` 128 lines, `Release.lean` 209, `ReleaseGap.lean` ~190, ac-helpers `Core/Transfer.lean` 55.
