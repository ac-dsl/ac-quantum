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
