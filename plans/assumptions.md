# The quantum-information assumptions (D1)

Decision (user, 2026-11-11): do not prove them now; state them in physlib's own terms, in the form easiest to prove
there, so that they can be pushed upstream. They are statements about primitives, never about BB84's converters.
Implemented 2026-11-11: definitions in `ACQuantum/Entropy.lean`, statements in `ACQuantum/Assumptions.lean`.

Source: Tomamichel & Leverrier, *A largely self-contained and complete security proof for QKD*, arXiv:1506.08458
(Quantum 1, 14, 2017), the paper `Specs.lean` cites. Numbers below are arXiv v3's.

## What the proof of `post_secure` uses (TL17, proof of Prop. 11 and Thm. 3)

| Fact | Kind | Statement | Here |
|---|---|---|---|
| Prop. 4 | quantum, deep | entropic uncertainty relation | assumed, `UncertaintyRelation` |
| Prop. 9 | quantum, deep | leftover hash lemma, smooth | assumed, `LeftoverHash` |
| eq. (18) | quantum, standard | data processing | assumed, `DataProcessing` |
| eq. (19) | quantum, standard | chain rule, `X` classical | assumed, `ChainRule` |
| Lemma 7 | quantum, easy | smoothing an unlikely event | assumed, `SmoothingEvent` |
| Lemma 10 | quantum | restricting to an event | assumed, `RestrictEvent` (see below) |
| Lemma 6 | classical | sampling without replacement | assumed apart, `SamplingBound` |
| Prop. 8 (step) | quantum, easy | `H_max` at most the log of the support | **proved**, `Hmax_diagonal_le` |

The six quantum ones are bundled as `QIFacts`; `SamplingBound` stays apart.

## Choices made in stating them

- **Nats**, physlib's convention: every statement is homogeneous in the base, so TL17's `log₂`/`2^·` become
  `log`/`exp`. The leftover hash bound `½·2^{-(H−ℓ)/2}` becomes `½·√(|K| e^{-H})`.
- **`EReal` values**, so that nothing is junk: `H_min` of the zero state is `⊤`, `H_max` of it `⊥` (by
  `ENNReal.log`). Every statement assumes TL17's range `0 ≤ ε < √(tr ρ)`, which keeps the values finite.
- **Sub-normalized states as a predicate** on `HermitianMat` (`SubNormalized`), not a structure: the images of
  channels and restrictions need no proof to be written.
- **`H_max` in its fidelity form**, `log max_σ F(ρ_AB, 1_A ⊗ σ_B)`: equal to TL17's purification form by the
  König–Renner–Schaffner duality. It chooses no purification, and the support bound follows from a fidelity bound.
- **Classical registers by blocks**: `cq ρ = ∑ₓ |x⟩⟨x| ⊗ ρ x` (every state classical on `X` is one), with events
  `restrict`/`prob`; registers elsewhere than in front are reached by `reindex` (`Equiv.behind`, `joinLeft`,
  `joinBoth`).
- **Narrower where it is safe.** Narrower means the hypothesis asks less, so it is still true if TL17's is:
  - the uncertainty relation's symmetry equates the blocks themselves;
  - its measurements are square;
  - `c_q` is any upper bound, written as `G G† ≤ c·1`;
  - Lemma 7 names the state its proof constructs;
  - `Universal₂` is TL17's equality.

  The leftover hash lemma is stated for any finite `X`, `K`, which is Renner's general form. TL17 states it for
  bit strings.
- **`SamplingBound` adds `0 < ν`.** TL17 leaves it implicit, and the bound is false without it: for `n = k = 1`,
  `ν = −1`, `δ = 1` the event is certain.

## Finding: Lemma 10 is not elementary

The 2026-11-11 decision was to prove Lemma 10. Its proof needs:
- the monotonicity of the purified distance under trace non-increasing maps (TL17 eq. 3);
- for the form with `Y` forgotten, the extension property of the purified distance (Uhlmann; TL17 §2.1, [22,
  Cor. 3.1]).

Both are fidelity theory physlib lacks, plan stage 3. So Lemma 10 is assumed for now. Once stage 3 has those two
facts, it is a short proof: pinch onto `Ω`'s blocks, then `Φ(1 ⊗ σ) ≤ 1 ⊗ diag σ`.

## Checks on the statements (they are hypotheses: a false one makes `bb84_secure` vacuous)

- `SamplingBound`: brute force over every `z` for `n, k ≤ 6`, at every threshold that matters. No violation.
- `LeftoverHash` at `ε = 0`, classical side information (`e^{-H_min} = Σ_d max_x p(x,d)`), the family of all
  functions: 3000 random sub-normalized instances, no violation (least slack 0.16).
- The quantum statements are checked by reading against TL17's text. The definitions were transcribed from the
  arXiv v3 HTML.
