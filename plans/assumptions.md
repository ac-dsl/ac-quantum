# The quantum-information assumptions (D1, design 2026-11-11)

Decision (user, 2026-11-11): do not prove them now; state them in physlib's own terms, in the form easiest to prove
there, so that they can be pushed upstream. They are statements about primitives, never about BB84's converters.

Source: Tomamichel & Leverrier, *A largely self-contained and complete security proof for QKD*, arXiv:1506.08458
(Quantum 1, 14, 2017), the paper `Specs.lean` cites. Numbers below are arXiv v3's.

## What the proof of `post_secure` uses (TL17, proof of Prop. 11 and Thm. 3)

| Fact | Kind | Statement |
|---|---|---|
| Prop. 4 | **quantum, deep** | entropic uncertainty relation: `H^ε_min(X|PR) + H^ε_max(X|PS) ≥ log(1/c_q)` |
| Prop. 9 | **quantum, deep** | leftover hash lemma, smooth form: `‖ω_{KSD} − χ_K ⊗ ω_{SD}‖ ≤ ½·2^{−(H^ε_min(X|D) − ℓ)/2} + 2ε` |
| Lemma 6 | classical | Serfling-type sampling bound without replacement |
| Lemma 7 | quantum, easy | an unlikely event can be smoothed away (purified distance `≤ √ε`) |
| Prop. 8 (step) | quantum, easy | `H_max ≤ log` of the support size |
| eq. (18) | quantum, standard | data processing for smooth min/max-entropy |
| eq. (19) | quantum, standard | chain rule: `H^ε_min(A|BX) ≥ H^ε_min(A|B) − log|X|` (X classical) |
| Lemma 10 | quantum, easy | restricting to an event does not decrease smooth min-entropy |

So "two assumptions" means the two deep theorems; the proof also needs five smaller properties of smooth entropies
and one classical sampling bound.

## Definitions (TL17 §2), in physlib's vocabulary

All entropies are over **sub-normalized** states (`0 ≤ ρ`, `tr ρ ≤ 1`), so that restrictions to events (`ρ ∧ Ω`) are
states; smoothing uses the **purified distance** (`P = √(1 − F_gen)`, generalized fidelity), not the trace distance.
physlib has `HermitianMat` with the Loewner order, `MState` (normalized), `fidelity` (normalized), purifications,
`POVM`, `TrDistance`: sub-normalized states and the generalized fidelity are a thin layer on these.
- `H_min(A|B)_ρ := sup{λ | ∃ σ_B ∈ S(B), ρ_AB ≤ 2^{−λ} 1_A ⊗ σ_B}` (Def. 3): the Loewner order, physlib's.
- `H_max(A|B)_ρ := −H_min(A|C)` for a purification (Def. 4), or the equivalent fidelity form.
- smooth versions over the purified-distance ball (Def. 5).
- For cq states, `H_min = −log pGuess` (eq. 12): equivalent by SDP duality, itself a theorem (König–Renner–Schaffner).
  The earlier draft (`assumptions.draft.lean.txt`) stated the leftover hash lemma unsmoothed, with `pGuess`; the
  proof needs the smooth form (Prop. 9), so the draft is to be redone on `H^ε_min`.

**Faithfulness matters more than convenience**: the assumptions are hypotheses of `bb84_secure`, so a misstated one
makes the theorem vacuous. Simplified variants (trace-distance smoothing, normalized states) change constants and
can be false; the definitions follow TL17 exactly.
