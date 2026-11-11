/-
# The facts about states that BB84's secrecy rests on

What Tomamichel and Leverrier's proof of BB84's secrecy uses about quantum states (TL17, see `ACQuantum.Entropy`),
stated as they state it, in physlib's terms: the entropic uncertainty relation and the leftover hash lemma, the two
deep ones; data processing, the chain rule and two lemmas about events, the toolkit of smooth entropies; and a
sampling bound, classical. Each is a statement about states (or strings), never about a protocol.

**They are hypotheses, never axioms**: a theorem resting on them takes them as arguments (`QIFacts`, and
`SamplingBound` apart), so a false one would make it vacuous, not Lean inconsistent. They are stated as TL17 states
them, not simplified, since a simplified variant (another distance, normalized states) can be false. Where TL17
leaves a condition implicit, it is written out (`0 < ν` in `SamplingBound`), and where a statement here is narrower
than TL17's it is said; narrower is safe, a hypothesis that asks less.

The plan to prove them, upstream in physlib and Mathlib first, is in `../ac-bb84/AGENTS.md`.
-/
import ACQuantum.Entropy
import QuantumInfo.Channels.CPTP
import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

open HermitianMat
open scoped Matrix

noncomputable section

namespace ACQuantum

/-! ## Moving registers -/

/-- `X × (A × B) ≃ A × (X × B)`: a classical register moved behind `A`. -/
def Equiv.behind (X A B : Type*) : X × (A × B) ≃ A × (X × B) where
  toFun := fun ⟨x, a, b⟩ => (a, x, b)
  invFun := fun ⟨a, x, b⟩ => (x, a, b)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- `X × (A × B) ≃ (A × X) × B`: a classical register joined to `A`. -/
def Equiv.joinLeft (X A B : Type*) : X × (A × B) ≃ (A × X) × B where
  toFun := fun ⟨x, a, b⟩ => ((a, x), b)
  invFun := fun ⟨⟨a, x⟩, b⟩ => (x, a, b)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- `(X × Y) × (A × B) ≃ (A × X) × (B × Y)`: two classical registers joined, one to each side. -/
def Equiv.joinBoth (X Y A B : Type*) : (X × Y) × (A × B) ≃ (A × X) × (B × Y) where
  toFun := fun ⟨⟨x, y⟩, a, b⟩ => ((a, x), (b, y))
  invFun := fun ⟨⟨a, x⟩, ⟨b, y⟩⟩ => ((x, y), a, b)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-! ## The deep ones -/

/-- **The entropic uncertainty relation** (TL17 Prop. 4). A sub-normalized state `τ_APRS`, classical on `P`
(blocks `τ p`), invariant under a bijection `q` of `P`; for each `p` a generalized measurement `{F p x}ₓ` of `A`,
with outcome `X`, giving `σ_XPRS`. Then `H^ε_min(X|PR)_σ + H^ε_max(X|PS)_σ ≥ log (1/c)` for every
`c ≥ c_q = max_{p,x,z} ‖F (q p) x (F p z)†‖²_∞` (written as the operator inequality it is). -/
def UncertaintyRelation : Prop :=
  ∀ {P X A R S : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (τ : P → HermitianMat (A × (R × S)) ℂ) (q : P ≃ P) (F : P → X → Matrix A A ℂ) (c ε : ℝ),
    SubNormalized (cq τ) → 0 ≤ ε → ε < √(cq τ).trace → (∀ p, τ (q p) = τ p) →
    (∀ p, ∑ x, (F p x)ᴴ * F p x = 1) →
    0 < c → (∀ p x z, (1 : HermitianMat A ℂ).conj (F (q p) x * (F p z)ᴴ) ≤ c • 1) →
    let σ := fun p x => ((τ p).conj (Matrix.kronecker (F p x) (1 : Matrix (R × S) (R × S) ℂ))).traceLeft
    ((Real.log (1 / c) : ℝ) : EReal) ≤
      HminSmooth ε (cq fun x => cq fun p => (σ p x).traceRight) +
        HmaxSmooth ε (cq fun x => cq fun p => (σ p x).traceLeft)

/-- A **universal₂** family of functions `X → K`, indexed by seeds `S` (TL17 Def. 2): two distinct inputs
collide for exactly a `1/|K|` fraction of the seeds. -/
def Universal₂ {S X K : Type*} [Fintype S] [Fintype K] [DecidableEq K] (f : S → X → K) : Prop :=
  ∀ x x', x ≠ x' →
    ((Finset.univ.filter fun s => f s x = f s x').card : ℝ) * Fintype.card K = Fintype.card S

/-- **The leftover hash lemma** (TL17 Prop. 9). A sub-normalized state `σ_XD`, classical on `X`, hashed by a
universal₂ family `f` with a uniform seed `S`: the hash `K`, beside `S` and `D`, is within trace distance
`½·√(|K| e^{-H^ε_min(X|D)_σ}) + 2ε` of a uniform `K` independent of them (TL17: `½·2^{-(H^ε_min − ℓ)/2} + 2ε`,
`|K| = 2^ℓ`). Stated for every lower bound `h` of the smooth min-entropy, which is how it is used. Over any finite
`X` and `K` (TL17: bit strings). -/
def LeftoverHash : Prop :=
  ∀ {X D K S : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K]
    [Fintype S] [DecidableEq S] [Nonempty S] (σ : X → HermitianMat D ℂ) (f : S → X → K) (ε h : ℝ),
    SubNormalized (cq σ) → 0 ≤ ε → ε < √(cq σ).trace → Universal₂ f → (h : EReal) ≤ HminSmooth ε (cq σ) →
    (1 / 2 : ℝ) * ((cq fun k => cq fun s => (Fintype.card S : ℝ)⁻¹ •
          ∑ x ∈ Finset.univ.filter (fun x => f s x = k), σ x) -
        cq fun _ => cq fun _ => ((Fintype.card K : ℝ) * Fintype.card S)⁻¹ • ∑ x, σ x).mat.traceNorm ≤
      (1 / 2 : ℝ) * √(Fintype.card K * Real.exp (-h)) + 2 * ε

/-! ## The toolkit of smooth entropies -/

/-- **Data processing** (TL17 eq. 18): a channel `Λ` on the side information `B` of a cq state `ρ_XB` makes `X`
no less uncertain. -/
def DataProcessing : Prop :=
  ∀ {X B C : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (ρ : X → HermitianMat B ℂ) (Λ : CPTPMap B C) (ε : ℝ),
    SubNormalized (cq ρ) → 0 ≤ ε → ε < √(cq ρ).trace →
    HminSmooth ε (cq ρ) ≤ HminSmooth ε (cq fun x => Λ.toHPMap (ρ x)) ∧
      HmaxSmooth ε (cq ρ) ≤ HmaxSmooth ε (cq fun x => Λ.toHPMap (ρ x))

/-- **The chain rule** (TL17 eq. 19): learning a classical register `X` lowers the smooth min-entropy of `A` by at
most `log |X|`, `H^ε_min(A|BX)_ρ ≥ H^ε_min(A|B)_ρ − log |X|`. -/
def ChainRule : Prop :=
  ∀ {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : X → HermitianMat (A × B) ℂ) (ε : ℝ),
    SubNormalized (cq ρ) → 0 ≤ ε → ε < √(cq ρ).trace →
    HminSmooth ε (∑ x, ρ x) - ((Real.log (Fintype.card X) : ℝ) : EReal) ≤
      HminSmooth ε ((cq ρ).reindex (Equiv.behind X A B))

/-- **Smoothing away an unlikely event** (TL17 Lemma 7): a cq state is within purified distance `√ε` of itself
outside an event `Ω` of probability `ε`, renormalized. Narrower than TL17's (which asserts that some state with
`Pr[Ω] = 0` is that close): this is the state its proof constructs. -/
def SmoothingEvent : Prop :=
  ∀ {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (ρ : X → HermitianMat A ℂ) (Ω : X → Prop) [DecidablePred Ω],
    SubNormalized (cq ρ) → prob Ω ρ < (cq ρ).trace →
    purifiedDist (cq ρ) (cq (restrict (¬Ω ·) ((1 - prob Ω ρ)⁻¹ • ρ))) ≤ √(prob Ω ρ)

/-- **Restricting to an event** (TL17 Lemma 10): for a state `ρ_ABXY` classical on `X` and `Y` (blocks
`ρ (x, y)`) and an event `Ω` on `X × Y`, `H^ε_min(AX ∧ Ω | BY)_ρ ≥ H^ε_min(AX|BY)_ρ`, and the same with `Y`
forgotten, `H^ε_min(AX ∧ Ω | B)_ρ ≥ H^ε_min(AX|B)_ρ`. -/
def RestrictEvent : Prop :=
  ∀ {X Y A B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (ρ : X × Y → HermitianMat (A × B) ℂ) (Ω : X × Y → Prop) [DecidablePred Ω]
    (ε : ℝ), SubNormalized (cq ρ) → 0 < prob Ω ρ → 0 ≤ ε → ε < √(prob Ω ρ) →
    HminSmooth ε ((cq ρ).reindex (Equiv.joinBoth X Y A B)) ≤
        HminSmooth ε ((cq (restrict Ω ρ)).reindex (Equiv.joinBoth X Y A B)) ∧
      HminSmooth ε ((cq fun x => ∑ y, ρ (x, y)).reindex (Equiv.joinLeft X A B)) ≤
        HminSmooth ε ((cq fun x => ∑ y, restrict Ω ρ (x, y)).reindex (Equiv.joinLeft X A B))

/-- The facts about quantum states TL17's proof uses, as one hypothesis. -/
structure QIFacts : Prop where
  uncertainty : UncertaintyRelation
  leftoverHash : LeftoverHash
  dataProcessing : DataProcessing
  chainRule : ChainRule
  smoothing : SmoothingEvent
  restriction : RestrictEvent

/-! ## Classical -/

/-- **Sampling without replacement** (TL17 Lemma 6, from Serfling's bound): whatever the bits `z` of `m = n + k`
positions, a uniformly random set `Π` of `k` of them rarely shows at most `kδ` ones while the other `n` hold at
least `n(δ + ν)`. TL17 leaves `ν > 0` implicit (with `ν ≤ 0` the bound is false). -/
def SamplingBound : Prop :=
  ∀ (n k : ℕ) (z : Fin (n + k) → Bool) (δ ν : ℝ), 0 < ν →
    (((Finset.univ.powersetCard k).filter fun π : Finset (Fin (n + k)) =>
        ((π.filter (z ·)).card : ℝ) ≤ k * δ ∧ n * (δ + ν) ≤ (πᶜ.filter (z ·)).card).card : ℝ) /
      (n + k).choose k ≤ Real.exp (-2 * ν ^ 2 * n * k ^ 2 / ((n + k) * (k + 1)))

end ACQuantum
