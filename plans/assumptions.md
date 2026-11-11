# The two quantum-information assumptions (D1, draft 2026-11-11)

Decision (user, 2026-11-11): do not prove them now; state them **in physlib's own terms, in the form easiest to
prove there**, so that they can be pushed upstream. They are statements about primitives (states, measurements,
hash families), never about BB84's converters; `post_secure` uses them through a bridge (trace distance bounds the
advantage of any distinguisher), with their ε as claim parameters.

## 1. Quantum leftover hash lemma — drafted, typechecks (`assumptions.draft.lean.txt`)

- Classical-quantum states as physlib ensembles (`MEnsemble E X`: a distribution on `X` and a state of `E` for each
  value), so no cq-state constructor is needed.
- Min-entropy through the **guessing probability** (`pGuess e := ⨆ Λ : POVM X E, ∑ x, p x · Λ.measure (ρ x) x`,
  König–Renner–Schaffner: `H_min(X|E) = -log₂ pGuess`). physlib has POVMs and `measure`, not min-entropy; the
  guessing form needs nothing new and is the form the classical-quantum proofs use.
- Two-universal families as a counting property (`IsTwoUniversal f`).
- The distance as the sum of block trace norms (`Matrix.traceNorm`): the cq states are block-diagonal, so this is
  their trace distance, without constructing them. Bound `½·√(|Y|·pGuess)` (Renner; Tomamichel–Schaffner–Smith–Renner).
- Upstreaming: physlib would likely want `MState`-level cq states and `H_min`; the draft's forms are the ones its
  current API proves things about, and convert to those.

## 2. The sampling / uncertainty bound — to design

What `post_secure` needs: after sifting, testing a random subset in the conjugate basis and seeing at most `δ`
errors, Eve's guessing probability for the remaining raw key is at most `2^{-(n-k)(1-h(δ+μ))}`, up to a smoothing
`ε_sm` (without smoothing the statement is false). Candidate forms, most primitive first:
- (a) **Quantum sampling** (Bouman–Fehr 2010): for any state of `n` qubits and `E`, the post-sampling state is
  `ε`-close to a superposition of strings within `δ+μ` of the observed error rate; the min-entropy bound follows.
- (b) **Entropic uncertainty with smoothing** (Tomamichel–Renner 2011) plus a Serfling bound for the max-entropy
  estimate: needs smooth min/max entropies, absent from physlib.
- (c) A **BB84-shaped parameter-estimation lemma** on states and measurements only: random bases, random test subset,
  observed error rate; conclusion in guessing-probability form with smoothing as trace-distance closeness.

(c) matches QMEAS's interface most directly and stays on states/measurements; (a) is the most reusable upstream.
To decide after reading the finite-key papers against QMEAS.
