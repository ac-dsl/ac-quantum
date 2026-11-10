# Proving claims about hybrid worlds (resources that hold qubits)

Written 2026-11-05 after the Q2 fix, from probes on `qlayer_secure` (`ac-bb84`). Question from the user:
is the nesting of such proofs "unbelievable", and can the stack be refactored now to avoid it?

## What the probes showed

1. **The worlds themselves are shallow.** `qlayer_secure`'s two worlds are `QMEAS.comp (parR … (sim.comp relay))`
   and `QCHAN.comp ((qlayer).parL …)`. One port's step, unfolded by the existing `ac_unfold` (after
   `unseal QMEAS QCHAN qlayer qlayer_secure.sim`), is about 3 KB: associators and braidings around **two
   leaves**, the resource's own answer (`(QMEAS n).answer j`.eval) and the protocol's answer run against `QCHAN`
   (`AC.run QCHAN.restrictL (qlayer.answer j)`). No unbounded nesting appears. The ugliness of the old repository
   was the leaves, not the composition.
2. **A hybrid leaf has the same normal form as classical code.** `QMEAS.res`: `State := ctx (regs [classical
   fields] ++ [quantum fields])` (flat), and each step is `precomp (join …) (caseAt question (readAll [] [Q]
   Ts (fun vals => match vals … Lean `if` … Prog.ret (writeAll … ≫ intro … / mapAt …))))`: read the question,
   read every classical register, branch in Lean, write back, apply quantum operations.
3. **ac-helpers already has the matching algebra**: `cc Γ₀ Γ Γ₀' Γ' Ts Ts' F Φ` ("classically controlled map":
   read the registers `Ts`, do the quantum morphism `Φ v` to the rest, write `F v`), `cc_comp`, `cc_congr`,
   `writeAll_eval_readAll` (the β-law: a state just written is read back), `eval_readAll_comp`, `readAll_congr`.
   Only the classical model's `fuse_q` + `fused_step` (which compute a step as a `PMF`) have no hybrid analogue.

## Conclusion

The nesting is not the obstacle and no refactor of the worlds is needed. What is missing is the analogue of
`kernel_res_step` for hybrid leaves: **a hybrid step is a `cc`**. With it, a claim about hybrid worlds is proved as the
classical ones are: a state map `h` that is itself a `cc`; each port's equation reduces, by `cc_comp` and the β-law, to
*one quantum morphism equation per classical valuation* (`cc_congr`), and those are `monoidal` + the qubit lemmas
(`twirl`, `had_had`, `prep_meas_diff`, …) of `ACQuantum.Qubit`.

## Plan (not started; size estimates are guesses)

1. **`hybrid_step_cc`** (ac-helpers, ~100 lines): for a generated hybrid resource, `step j = cc … (fun v => Φ_j v)`
   with `Φ_j` read off the body. Possibly by a small deep embedding of bodies, `HBody` with `toProg`, so that the
   generated code is one constructor application and the lemma is proved once by induction (as `Eff` is for
   classical code). This is the "one general theorem" of the efficiency notes.
2. **`run_cc`**: running a hybrid converter against a hybrid resource, when the converter's answer is a `cc` that
   calls (`callAt`) the resource: the composite step as one `cc`.
3. **A `hybrid_hom` tactic** (ac-helpers): after `ac_unfold`, normalise both sides to `cc`, apply `cc_comp`,
   `cc_congr`, intro the valuation, close the quantum equation. First target: `qlayer_secure`'s five ports
   (state map `h` from `QMEAS`'s fields to `QCHAN`'s: wire := prepBB84 x θ unless taken).
4. Then `qotp_secure` (T1) needs a normaliser (`Resource.HomOn`): the key is forgotten once the ciphertext is taken.

## Honest estimate

Steps 1–2 are the research part: a day or two if bodies keep their current shape, with real risk in the `?m`-heavy
elaboration of `precomp` chains (see ac-lang Q2). Step 3 is mechanical once they exist. I did not start: the user's
question was whether to refactor first; the evidence says no, and that this tool is the next project.


## Status, 2026-11-09: the DSL side is done

Decision (user): generate hybrid bodies in a proof-friendly format, not normalise afterwards. Implemented in
`ac-lang` (commits `9043818`, `767568e`, `90b342e`):

- `QCode P Γ Δ α` (`ACLang/Target/Code.lean`): bodies as data, indexed by the quantum values held before and after;
  `QCode.toProg`, `toProg_bind`, `finish`/`finishH`, `out`/`outH`, `answerC`/`answerH`.
- The generator emits constructors only. A port's step is now
  `answerH Q qin qf Ts (fun q v => outH qa qf Ts (code q v))`: **one symbol applied to a function from classical
  values to `QCode`** (printed, `QMEAS.step_A_Prepare`: about 20 lines, all of it the body).
- Per-port equation lemmas are generated: `N.step_<face>_<tag>` for resources, `N.answer_<…>` for converters, by `rfl`.
- Effects: Q2 gone (types are fixed by the constructors' indices); every existing test passes; ac-quantum and ac-bb84
  (T1, BB84's specification with the old simulator) unchanged.
- The `qlayer_secure` port goal, with the resource folded, is **1.7 KB** (`ac_unfold`): structure maps around
  `(QMEAS n).answer j`.eval and `run QCHAN.restrictL (qlayer.answer j)`, with the state map whiskered.

## What the proofs need next (ac-helpers, in order)

1. `eval_answerH` / `answerH_congr`: the step's morphism as `Register.case` over the question and the fields, so that
   two steps are equal when their bodies are, per value (`readAll_congr` exists; `cc`, `cc_comp`, `cc_congr` exist,
   proved, unused so far).
2. `answerH_comp`: post-composing a step with a morphism goes into the body (`eval_readAll_comp` for `ret` bodies;
   a general version through `Prog.comp`, `precomp_comp`, `caseAt_comp`).
3. `run_answerH_askQ`: a converter's step run against a hybrid resource, the call replaced by the resource's step
   (`run_callAt` exists); with the per-port lemma it is the composite of two bodies.
4. β for steps: a state written holding `v`, then a step = the body at `v` (`writeAll_eval_readAll` exists).
5. A state map as a `cc`; then each port is `cc_comp` + `cc_congr` + one quantum equation per valuation
   (`monoidal` and the lemmas of `ACQuantum.Qubit`).

Ideal state of `qlayer_secure`: `(PUnit × PUnit) × QMEAS fields`; the map is the identity on the unit pair and a `cc`
on the fields (`prepared ↦ sent`, `taken`, `ready`, `measured ↦ received`; `wire := prepBB84 x θ` unless taken).


## Benchmarks and decision point, 2026-11-09 (after handlers are emitted)

Measured on `qlayer_secure`'s `Prepare` port (`ac-bb84`), `ac_unfold` after `unseal`, heartbeats:

| What | Result |
|---|---|
| unfold one port's equation, both worlds | **1.1k–1.7k heartbeats** (cheap: unfolding is not the problem) |
| ideal side of the goal (resource folded, `QMEAS.step_A_Prepare`) | 1.7 KB, readable: structure maps around one leaf |
| real side | **8–9.5 KB**: three stateless layers (`relay ∘ (alice ∥ bob) ∘ relay`, then `comp`, `parL`) each add associators and unit states, plus `eqToHom`/`match id (Sum.inl …)` relay casts |
| a port's step lemma | `answerH Q qin qf Ts (fun q v => outH qa qf Ts (N.handle_A_Prepare n q v))`; the handler is typed `Q → Vals Ts → QCode ∅ …` |

Reading: the cost of a hybrid claim is **coherence plumbing through the world's layers**, repeated per port and per claim,
not the leaf bodies. That is the case the classical stack solved once, by `fuse_q` (a whole world collapsed to one flat
resource by generic lemmas) and `Simulation` (a converter is a stack, from an equation between handler bodies).
Per the project rule (fix the DSL, not patch around it) the DSL side is done: bodies are `QCode`, every port has a
named handler. What is missing is the **generic theory over handlers**, once:

- **Option A (recommended): `QSimulation`**, the hybrid `ACLang.Simulation`/`SimulationBeside`
  (`Target/Simulate/{Defs,Basic}.lean`, 535 lines). A hybrid converter handler is equivalent to a stack of two, from a state
  map `f` (classical) and, per port and valuation, one *morphism* equation between denotations
  (`(h j q v).toProg … .eval` against the interpreted stack), not an equation between codes (hybrid code of different
  shape denotes the same morphism). Needs `QCode.interp` (substitute the inner handler's code for `askQ`/`askC`).
  Then `fuse_q`'s hybrid analogue (ac-helpers `Fuse`, ~800 lines for the classical one) so that claims see flat resources.
  Estimate: 1–1.5k lines, in this order: `interp` and its run theorem; `QSimulation`; the fusion lemmas for
  `relay/par/parL/comp`; then `qlayer_secure` becomes one `Resource.Hom` between two flat handler resources, with a
  per-valuation equation per port.
- **Option B: per claim**, `ac_unfold` plus `monoidal` for the coherence and lemmas for `answerH`/`finishH`/`cc`
  (`whiskerLeft_cc`, β for `finishH`, `answerH_comp`, `run_answerH`). Smaller start, but the real-side plumbing is paid
  again by every port of every claim; it is the old repository's route with better tools.

Security stays in ac-core's terms in both: a claim's proof is `AC.secure_of_equiv` / `AC.Secure.available_of_equiv`
(ac-helpers `equiv_of_hom`, `equiv_of_homOn`) on the worlds the DSL generates; nothing here defines a security notion.

## Probe, 2026-11-09: how much of the real side is plumbing?

On `qlayer_secure`'s `Prepare` port (state map left as `sorry` so `simp` can act): after `ac_unfold`, `simp only [id_eq, AC.run_pass]`
(1.9k heartbeats in all) the 8–9.5 KB real side is **pure coherence** (associators, braidings, unitors: what `monoidal`
closes) around **one leaf**, `run (attach relay QCHAN.restrictL) ((qlayer.alice n).answer Prepare).embedL`. The `match id (inl …)`
casts vanish with `id_eq`. So the plumbing is not a reason for a new theory: the existing ac-core lemmas
(`run_pass`, `run_embedL`, `run_iso'` with `attachRelayIso`, `run_comp_answer`) reach the leaf. Not yet done: `run_embedL`
and `run_iso' (attachRelayIso …)` did not fire on the leaf as written (a `restrictL`/`unsum` shape to match by hand).

Consequence for the options: the leaf, `run QCHAN (alice.answerH … askQ …)`, is the same obligation in both
(`run_answerH_askQ`, item 3 above); interp-style fusion would only remove coherence that `monoidal` already removes.
Compositional route (B) is the cheaper start; reopen fusion (A) if the leaf lemma shows the per-port cost is dominated by the coherence frame.

## Probe 2, 2026-11-09: the leaf, and what the port equation will be

- **Reaching the leaf** (all existing lemmas, 3.0k heartbeats on `Prepare`): after `ac_unfold`, `simp only [id_eq, AC.run_pass, AC.run_embedL]`,
  then `rw [AC.run_iso' (restrictLIso (AC.attachRelayIso _ _))]` (`restrictLIso`: an `Iso` restricted to the left half; 5 lines,
  belongs in ac-core's `Relabel`/`Par`, needs approval, or in ac-helpers), then `unseal` the alice handler and unfold `answerH/outH/toProg`.
  The leaf is `run R (precomp join (caseAt Q … fun q => readAll … (precomp (intro prepBB84 …) (callAt Send …))))`.
- **`rw`/`simp` do not match `run R (precomp …)` here** ("not type-correct under implicit transparency"): list indices such as
  `[reg Q] ++ (regs [] ++ [])` against `[reg Q]` are defeq, not syntactic. `erw [AC.run_precomp, ACLang.run_caseAt]` works. The fix upstream is
  a generic `run_answerH` stated for the generated shapes (or `QCode.toProg` normalising `regs [] ++ []`), once, so no proof needs `erw`.
- **The state map is a `cc`.** Ideal `QMEAS` fields `(prepared, taken, ready, measured | inbox)` against real `QCHAN` fields
  `(sent, taken, ready, received | wire, inbox)`: `sent := prepared.isSome`, `received := measured`, `taken`, `ready`
  copied, `inbox` kept, and `wire := prepBB84 x θ` if `prepared = some (x,θ)` and not `taken`, else `vacuum`. Each port's equation then
  is, per classical valuation, one equation of quantum morphisms (prepare/drop/discard facts of `ACQuantum.Qubit`).
  The parties' own states are `ctx []`, i.e. unit objects: the map is the `cc` between unit-padding isomorphisms that `monoidal` supplies.
- **Missing lemmas** (small): `run_readAll` (a run of `readAll` is `case` per field), `cc ≫ readAll = readAll` (the β-law
  `writeAll_eval_readAll` fused: `cc_comp`'s proof with a non-`cc` tail), and a `run_askQ` for `QCode.toProg` of `askQ`.
- **Open risk**: the map has to commute from *every* state. If it fails on an unreachable one (a state `QMEAS` can never be in), the
  claim needs `HomOn` and a normaliser; not yet known, only a full port will tell.

## Probe 3, 2026-11-09: the `Prepare` port to one `Register.case` equation (9.8k heartbeats)

Working probe: `../ac-bb84/plans/qlayer_prepare.probe.lean.txt` (a scratch file: `import ACBB84.Specs`, no sorry-free goal yet).
It defines `TsI`, `TsR`, `wireOf`, the state map `hcc` (a `cc`) and its unit padding `padL`/`padR` (explicit, so the goal's
`(qlayer.bob n).State` etc. unify by defeq under `unseal`: needs `QMEAS QCHAN qlayer qlayer.alice qlayer.bob qlayer_secure.sim QMEAS.res QCHAN.res`
and the handler), then reduces the port equation of `Resource.Hom` to `A ≫ case f g … = case f' g'` with `erw [QMEAS.step_A_Prepare]`,
`erw [AC.run_precomp, ACLang.run_caseAt]` and the `Register` laws. Findings:
- Everything that is a **generated shape** needs `erw` (list indices not syntactic): `run_precomp`, `run_caseAt`, the step lemma,
  `Register.whiskerLeft_case` (it did not fire under `(𝟙_ ⊗ sim.State) ◁`). One generic lemma per shape, stated at the shapes' types, removes this.
- The ideal side is `case f (fun x => join ≫ (readAll …).eval)` and the map `hcc` is `(readAll … (ret …)).eval`: the β-law
  `writeAll_eval_readAll` plus a *shifted* version (the question's qubit sits before the fields: `writeAll` commuting with a left
  whisker, i.e. `Γ₀ ≠ []`) are what closes the port. That shifted lemma, and `cc ≫ readAll = readAll`, are the next to write.
- Cost so far: 3k to reach the leaf, 5k with the ideal side, 9.8k with the `Register` pushes. No per-valuation quantum equation yet.

## Gate A result, 2026-11-09: frames are cheap to close, pushing cases through them is not

Probe file `../ac-bb84/plans/qlayer_prepare.probe.lean.txt` (reaches the per-branch goal, ~28k heartbeats, no error).
- **Works (cheap).** `case_eq_of_maps` (ac-helpers `Target/Hybrid.lean`) matches the two worlds' question-`case`s along unit-padding maps;
  its coherence side goal closes by `simp only [Iso.trans_inv, …, MonoidalCategory.tensorHom_def, braiding unit lemmas]; monoidal`
  once the parties' states are rewritten to units with `dsimp only [bobS, aliceS, simS, qmeasS, qchanS, ctx_nil, …]` (state lemmas by `rfl`;
  the DSL should emit `N.State_eq`). `monoidal` fails with "not implemented" on `Iso.trans`/`whiskerLeftIso`/`⊗ₘ` until they are simp'd away.
- **Does not work.** Pushing every morphism into the field `case` trees (`repeat erw [whiskerLeft_case …]`) costs 1.5M heartbeats: `erw` retries
  against a goal that is mostly frame. The step lemma `run_answerH` cannot be used by `rw` either: the goal's `run` carries
  `In j ⊗ State`, the lemma's `ctx … ⊗ ctx …` (defeq only), so `erw` is needed everywhere.
- **The wrong state map was also found by the probe**: `sent := prepared.isSome` fails from the unreachable state `(none, taken)`; the map
  `sent := prepared.isSome || taken` makes `Prepare` commute from every state (no `HomOn` needed for it).

**Decision (recommended architecture, replaces "close each port in the world's frame"): leaf Homs plus one generic assembly theorem.**
ac-core already has the pieces (`Resource.Iso`, `Iso.trans`, `Hom.comp`, `Iso.toHom`, `Hom.under`, `parLRestrictL/R`, `parRRestrictL/R`, `attachCompIso`,
`attachRelayIso`). A claim `[R] -[π]-> S` with a simulator for `E` is a `Hom` of the two generated worlds that is, port-class by port-class,
(a) a leaf `Hom S.restrictL (attach π R.restrictL)` for the protocol's ports (further split per party: alice, bob), and (b) a leaf
`Hom (attach σ S.restrictR) R.restrictR` for `E`, both with the *same* state map up to unit padding (one `monoidal` check). The theorem
assembling them (`Resource.Hom.ofSum` + the isos) is proved once, in ac-helpers; each leaf port equation then has only unit-sized frames
(an `attach` of a stateless converter), where the probe above closes the coherence cheaply. The per-leaf-port content is the `case` trees on the
fields and the quantum equations. If the DSL could print the leaf obligations of a claim (as it prints `N.step_*`), proofs would start from them.

## Leaves, 2026-11-09: `Resource.Hom.ofLeaves` (ac-helpers `Core/Leaves.lean`, 45 lines, compiled first time)

`Hom (attach (parR HF σ) F) (attach (π.parL ER) R)` is `Hom.ofRestrict` of two `Hom`s between small resources, through ac-core's
`parRRestrictL/R` and `parLRestrictL/R` (their maps of states are the identity, so the same `h` serves both):
- honest half: `Hom (attach (carry HF σ.State σ.init) F.restrictL) (attach π R.restrictL)`;
- adversary half: `Hom (attach σ F.restrictR) (attach (carry ER π.State π.init) R.restrictR)`;
- `hh`: the two maps of states agree (a coherence check).
In `ql` (ACBB84): `rw [AC.toRes_comp, AC.toRes_comp]; refine AC.Resource.Hom.ofLeaves ?HL ?HE ?hh` elaborates (no explicit arguments: giving
`F := QMEAS.res n` fails, `QMEAS.O` vs `H ⊕ E` is not unifiable at default transparency; let the goal determine them), and the honest leaf's ideal side
is now `(attach carry (QMEAS n).toRes.restrictL).step j` (1.7 KB before, a `run … (pass …)` now). **The real side is unchanged**: `π = relay ∘ ((alice ∥ bob) ∘ relay)`
is still unpeeled inside `attach π R.restrictL`, so the case-pushing cost remains until the same split is done one level down.

Next (in this order, each ~one lemma, then qlayer's ports):
1. `Hom.ofPar`: `Hom G (attach (α.par β) X)` from a leaf for `α` with `β` a bystander and a leaf for `β` with `α` a bystander (`par = (α.parL).comp (parR β)`,
   `attachCompIso`, `parLRestrictL/R`), and a relay lemma (`attach (relay m) Y ≅ Y.restrict m`, with `(Y.restrict m).restrictL = Y.restrictL` up to `eqToHom_refl` when `m` is the
   identity on constructors). Better: **the DSL emits `qlayer` without the two identity relays** (`f := fun x => match x with | inl a => inl a | inr b => inr b`), so only `par` is left.
2. Leaves per party: alice `Hom (QMEAS|A) (attach alice (QCHAN|A))`, bob likewise, adversary `Hom (attach sim (QMEAS|E)) (QCHAN|E)`; each a `Hom` with *unit* bystander states.
3. In a leaf, the per-port equation is `case_eq_of_maps` on the question, then the field reads. The reads still have to meet `hcc`: `rd`-style lemmas
   (`rd f := (readAll … (ret ∘ f)).eval`, `rd f ≫ g = rd (f · ≫ g)`, `writeAll v ≫ rd f = f v`) and one `whiskerLeft`/`join` lemma so that `A ◁ rd f` is `rd` at a longer context.
   `repeat erw [whiskerLeft_case]` on a whole world is the 1.5M-heartbeat trap; do not use it.

## Leaves peeled to one per party, 2026-11-09 (ac-helpers `Core/Leaves.lean`, commit after `ca0ce8d`)

New in ac-helpers (all compile): `Resource.Hom.ofRestrict`, `ofLeaves` (honest half / adversary half), `ofPar` (`α ‖ β`: a leaf for each,
the other a bystander), `ofWrap` (a converter between two relays, the second relabelling having an inverse on ports), `ofRound`,
`Hom.restrict`, `Iso.restrict/restrictL/restrictR`, `restrictRoundIso`, `parLeftIso`, `parRightIso`, `relayWrapIso`.
Probe `../ac-bb84/plans/qlayer_leaves.probe.lean.txt`: for `qlayer_secure` one gets, in ~2k heartbeats,
the honest leaf of alice as `Hom ((G.restrict m').restrictL) (attach (carry bob) (attach alice X'.restrictL))` with *unit* bystanders,
and the port goal for `Prepare` reduces (`restrictL_step, restrict_step, attach_step, run_pass, id_eq`) to a goal in which the ideal side is
`((QMEAS n).answer …).eval` and the real side `run X'' (alice.answer Prepare)`, both inside coherence only (1.8k heartbeats, 9 KB, all frames).
Why the relays cannot be dropped: `(QIface.sum I J).iface` and `I.iface ⊕ᵢ J.iface` are equal port by port but not definitionally (no eta for `Sum`).

What is left, in order: (1) bystanders with state `≅ 𝟙` (here `bob`, `sim`, `relay`): one lemma `Iso (attach (carry Q T e) R) R` from `t : T ≅ 𝟙_`
(uses `Affine`: any `𝟙 ⟶ 𝟙` is `𝟙`), so that a leaf is `Hom (QMEAS|A) (attach alice (QCHAN|A))` with no padding; (2) the content lemma per port
(`ideal.eval ≫ (U ◁ hcc) = (V ◁ hcc) ≫ run Xc (alice.answer j)`, stated clean, proved with `eval_answerH`, `case_eq_of_maps`, `rd`-lemmas and the quantum
facts) and the generic step "goal = frames ∘ content" by `dsimp only [bobS, …]` then `⊗≫`/`monoidal` with the atoms; (3) the adversary leaf with `sim`;
(4) init; (5) the DSL emits, per claim, the `ofLeaves/ofWrap/ofPar` skeleton and the state lemmas (`N.State_eq`), so a user states only the leaves' maps and per-port content.

## A1/A2 progress, 2026-11-09 (later)

- ac-lang: hybrid `N.res`, the system `N` and hybrid converters are now `@[reducible]` (bodies `N.handle_*`, `N.init` stay sealed);
  `N.State_eq` emitted. Effect: no `unseal` anywhere, and `rw [eval_answerH, run_answerH, eval_caseAt, run_caseAt]` work by plain `rw`.
- ac-helpers: `carryUnitIso` (a bystander whose state is ≅ 𝟙 is nothing; uses `Affine`).
- Probe `../ac-bb84/plans/qlayer_leaf_clean.probe.lean.txt`: alice's clean leaf `Hom ((restrict mH F).restrictL) (attach alice X')`
  in < 1k heartbeats; its `Prepare` port unfolded to two `Register.case` on the question in ~3k. Next blocker: the LHS `case` is
  `case f g ≫ …` already absorbed, but the RHS has the `case` behind `(V ◁ h) ≫ α.inv ≫ …` not yet pushed in
  (`Register.comp_case` after `Category.assoc` should do it); then `case_eq_of_maps (X := Bits n × Bits n)` with `l := 𝟙`,
  `r := hcc n ≫ λ.inv`. After that, per field: the plan's A3 lemmas (finishH β, `answerH` at written fields, writes past front ops).

## Gate A', 2026-11-09 (evening): not met — what is done, what blocks

Probe: `../ac-bb84/plans/qlayer_prepare_leaf.probe.lean.txt` (no `unseal`, no `erw`; plain `rw`/`simp` throughout).

| Step (alice's `Prepare` leaf of `qlayer_secure`) | cumulative heartbeats |
|---|---|
| peel the claim to the clean leaf `Hom (QMEAS|A) (attachUnit alice (QCHAN|A))`, map = `hcc` (no padding) | 1.6k |
| match the question cases (`case_eq_of_maps`, frame by `monoidal`) | ~5k |
| split per classical valuation (`eval_readAll_comp'`, `readAll_congr`) | 8.4k |
| carry the map through alice's code to QCHAN's step, β of QCHAN's field reads (`whiskerLeft_writeAll_eval_answerH`) | 15.9k |
| unfold both handlers for one valuation (`prepared = none`, `taken = false`) | 18.9k |

DSL / Target fixes made on the way (all stack-green, pad on `QSys` unchanged at 43,786):
1. hybrid `N.res`, systems and converters are reducible (bodies sealed): states are visible as types without unsealing;
2. contexts are joined by a reducible append `++ᶜ` (`List.append` is not reducible: `[] ++ Γ` and `Γ` did not match);
3. `N.Fields`/`N.QFields` named, so a proof's state map uses the generated terms (instances included).

**What blocks closing the port** (the last per-valuation equation): what is left is a composite of *preparations*
(points of registers, `prepBB84`, `vacuum`), *discards* and coherence, on both sides, with the atoms in different orders.
- `monoidal` does not use the interchange law, so equal composites with independent atoms in another order do not close.
- `Unit` questions and answers still go through a register: a `point ()`, frames, then a `case` on `Unit` — a β through frames,
  same problem. Every `reply Done`/`Sent` and every `Unit` question pays it.

Options (next decision):
(a) **DSL: no register for `Unit`** — a port whose question (answer) is `Unit` has `In = ctx qin` (`Out = ctx qa`): no point, no case.
    Removes the second item outright, for every protocol. ac-lang change (QIface.iface, answerH/finishH variants).
(b) **ac-helpers: a normaliser for preparation/discard composites** — pull every preparation to the front by `whisker_exchange`,
    cancel `prep ≫ discard`, then `monoidal`. Generic, needed anyway for the per-valuation quantum equations.
(c) Semantic evaluation in physlib (states as `MState`): heavier, not needed if (a)+(b) work.

## Step 1 done (2026-11-09): no register for `Unit`; classical parts as register lists

`QIface.Q j : List (RegTy C)` (none for `Unit`, one otherwise); questions and answers are read/written by
`readAll`/`writeAll` like the fields. ac-helpers: a calculus of maps behind a context (`backMap`, `writeAll_backMap`,
`backMap_eval_readAll`, `whiskerLeft_assocJoin`), the step β (`whiskerLeft_writeAll_eval_answerH`) and finish β
(`finishH_whiskerLeft_readAll`) for the new form. Stack green; pad on QSys 43,786.

## Step 2 design: the general theorem (one per leaf shape, proved once)

- **Hybrid resources as data** (ac-lang Target): `HRes I` = field registers `Ts`, quantum fields `qf`, init code, and a
  handler per port `handle j : Vals (I.Q j) → Vals Ts → QCode ∅ (I.QIn j ++ᶜ qf) (I.QOut j ++ᶜ qf) (Vals (I.A j) × Vals Ts)`;
  `HRes.res` (reducible) is the resource (`answerH`/`outH` of the handlers). The DSL emits `N.hres` and `N.res := N.hres.res`.
  Generic statements then quantify over `HRes` with the state `ctx (regs Ts ++ᶜ qf)` by reduction.
- **Calling a hybrid resource from written state** (ac-helpers): `askQ` run against `X.res` with `X`'s fields just written =
  the question written, `X.handle i q vX` evaluated in place, its answer read back, and the run continuing with `X`'s new
  fields written. The probe's frame steps (callAt, join, β) become this one lemma.
- **The leaf theorem**: `Hom R₁.res (attachUnit α t X.res)` from a classical map `F` and quantum map `Φ v` (`cc`), given, per
  port, question and classical value, one equation whose two sides are QCode evaluations (the ideal handler, then `Φ`; `Φ`,
  then the party's code with the call replaced by `X`'s handler). Registers never appear in it.
- **Quantum laws** (step 3): positional laws for `intro`/`dropAt`/`mapAt` (prepare-then-drop at a position is nothing;
  instructions at different positions commute), proved once, applied by `simp` to the per-valuation equations.

## Step 2(A) done (2026-11-09): `QCode.interp` and its run theorem

ac-helpers `Target/Interp.lean`, `Target/InterpRun.lean` (about 600 lines), standard axioms only.
- `QCode.interp X c v`: the party's code `c` with every question answered by `X : HRes I`'s handler; `X`'s classical
  fields travel as the Lean value `v`, its quantum fields as a suffix `++ᶜ X.qf` of the context. Questions and answers
  go through registers (`writeC`/`readC`, preparations of points and looks), the handler runs `extend`ed by the asking
  code's other values, and `iso` nodes move values and reindex contexts.
- **`run_toProg_interp`**: from `X`'s fields written holding `v`, running `c` against `X.res` equals evaluating
  `c.interp X v`, with the fields joined behind and the new fields written at the end. Proved by induction on `c`:
  - Structural nodes (`prep`/`op`/`drop`/`pair`/`front`/`iso`/`look`/`sample`): one frame lemma each (`backMap_frame`
    plus `extendHom_*`, `toFront_frame`, `whiskerLeft_run_caseAt`). No braided coherence is needed anywhere.
  - Questions (`run_askI`, `run_askI_answer`): `askInIso`/`askOutIso` are defined as exactly the arrangement that
    `callAt` produces (the braid to the front, the associator, the port isos), so that proof is framing (`eval_extend`,
    `writeAll_whiskerRight`, `whiskerLeft_run_readAll`) plus the step β and the induction hypothesis.
  - `askC` is `askQ` with no quantum parts (`toProg_askC_eq`).
- Supporting results: `eval_toProg_comp` (what follows code that asks nothing goes in every branch) and `eval_extend` (code
  with a context `S` beside is the code extended by `S`).
- Consequence for normal forms (D): the iso nodes contain braids, so the normaliser must handle wire permutations
  (`β_`), not only associators and unitors.

## Gate A' met (2026-11-09): alice's leaf by general theorems

- **Converters as data** (ac-lang): `HConv I J` and `N := N.hconv.conv` for converters between hybrid faces;
  `HRes.restrictL/R` for a resource's face.
- **The leaf theorem** (ac-helpers `Target/Leaf.lean`, `hom_attach_of_ports`): `Hom R₁.res (attach Y.conv X.res)` by
  `leafMap` (read `R₁`'s fields; map its quantum fields by `Φ u`; write `Y`'s and `X`'s fields `F u`), from one
  equation per port, question and value `u`: `R₁`'s handler, then `Φ` and the finisher = `Φ`, then `Y`'s handler
  with its questions answered by `X` (`QCode.interp`), then the finisher. No register commutation is needed:
  `case_eq_of_maps` on the question takes the state map as a map of the right context.
- **Normal form (D) as positional laws** (`Target/QNorm.lean`): steps at a position are whiskered steps in front
  (`intro_cons`, `dropAt_cons`, `mapAt_cons`); a value prepared in front commutes with what happens behind it
  (`intro_whiskerLeft`), a value dropped in front with what happened behind it (`whiskerLeft_dropAt`); prepare then
  drop is nothing (`intro_dropAt`); the question's and answer's arrangements are reindexings when nothing is held
  aside and the port isomorphisms are identities (`askInIso_nil`, `askOutIso_nil`); the two finishers agree
  (`leafFinR_eq`). Every valuation of `Prepare` closes by one `simp only` with these, then `rw [askInIso_nil,
  askOutIso_nil]` (`simp` does not unify the port's lists there; `rw` does).
- **Pitfalls found**: elaborate `attachUnitIso` with the converter and `Iso.refl α.State` explicit, and build an
  isomorphism's fields after its target is known (`refine … ?iso`, then the fields): with metavariables left
  there, unification hit 150 s or the recursion limit. Never close `R.init ≫ 𝟙 = S.init` by `rfl` on `QSys`
  (it unfolds the model's composition): `Category.comp_id _`.
- Open for the other leaves: bob (`Measure`: an operation then a look; ideal and real reads of the outcome), the
  adversary leaf (the simulator's asks may hold values aside, `Γr ≠ []`: real braids in `askInIso`), the `hh`
  checks, availability.

## Gate B, 2026-11-10: security proved, availability open

Built (all general, proved once):
- ac-lang: bodies open by equations (`N.init_eq`, `N.handle_*_eq`); rearrangements use the fewest `front`s (the
  longest end of the target held in order stays).
- ac-helpers `Target/LeafE`: the adversary's leaf, `attach_hom_of_ports` (converter on the simulated side). The
  simulated side does not read the resource's fields first, so they are **pinched** (read and written back; a
  measurement in QSys, where registers are quantum systems and η fails): a hybrid step absorbs a pinch at both
  ends, a pinch commutes with every run (`run_pinch`, from ac-core's `run_hom` via `run_comm`), and maps equal
  after every value written are equal after a pinch. For simulators **without fields** (`hT`, `hq`); the port
  equations are stated as they will be for one with fields (next: pinch the simulator's fields too, or match its
  reads by position).
- ac-helpers `Target/QNorm`: looks (`whiskerLeft_eval_caseAt`) and rearrangements (`intro_toFront`,
  `intro_toFront_behind`, `toFront_swap`, whiskered forms); `Target/Context`: a unification hint
  `ctx ?Γ =?= A ⊗ ctx L ↦ ?Γ := A :: L`, without which every law about maps between contexts misses a whiskered
  instance (Lean unifies explicit arguments first and cannot invert `ctx`).
- ac-bb84 spec: QMEAS's `Pass` with nothing prepared now does nothing, as QCHAN's (it dropped and re-prepared the
  inbox: equal on reachable states, not on all, so no simulation existed).

Every leaf's map of states factors through one map `M` (QMEAS's state to QCHAN's), so both coherence equations are
coherence around `M` (`monoidal`, after reducing the parties' empty contexts to `𝟙_`).

**Availability** (`(sim ∘ relay) ∘ (forward ∘ zeta) ≈ forwardM`): unfolded to morphisms (no `run` left, probe
`../ac-bb84/plans/qlayer_avail.probe.lean.txt`), it needs β for two reads through the call frames: the claim's
`adapter` (between the two blockers' outsides, `Flush => Done` both) is generated as classical `Eff` code that
reads the question register and writes it again for the component. Options: (a) prove it as is (β through frames,
then match the outer read); (b) generate a one-to-one adapter as a `relay` (ac-lang `genAdapter`; touches every
claim's `zeta`, classical ones included), after which availability is one converter simulation with no β.

**Gate B met (2026-11-10).** Relay adapters adopted after the probe (option (b)); availability is one converter
simulation: both sides read the same benign question register once (`case_eq_of_maps`), the rest coherence, with the
state map a coherence isomorphism (every stack state is a unit; a discard would put two atoms in opposite orders,
which `monoidal` cannot exchange). `qlayer_secure` proved in ≈131k. Probes deleted.
