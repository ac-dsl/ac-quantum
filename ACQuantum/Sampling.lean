/-
# Serfling's bound for sampling without replacement (`samplingBound_holds`)

Proves `ACQuantum.SamplingBound` (Tomamichel–Leverrier 2017, Lemma 6), discharging the classical
sampling hypothesis of BB84 from Lean's standard axioms only.

The proof follows Serfling's (1974) exponential martingale argument directly by elementary finite-set
induction on the unsampled block size `n` (no measure-theory overhead):

1. **Bernoulli Hoeffding lemma** (`bernoulli_mgf_le`): for `p ∈ [0, 1]` and `s : ℝ`,
   `p * exp (s * (1 - p)) + (1 - p) * exp (-s * p) ≤ exp (s^2 / 8)`.
2. **Without-replacement MGF bound** (`mgf_sample_le`): for a population `U` of size `n + k`
   (`k ≥ 1`) with `z : α → Bool` and mean `μ`, the average of `exp (λ * (|S ∩ Z| - n * μ))` over
   all `n`-element subsets `S ⊆ U` is at most `exp (λ^2 / 8 * ∑_{m=1}^n (k / (m + k - 1))^2)`.
3. **Telescoping variance bound** (`sum_serfling_var_le`):
   `∑_{m=1}^n (k / (m + k - 1))^2 ≤ n * (k + 1) / (n + k)`.
4. **Chernoff + complement bijection** (`samplingBound_holds`): apply Markov's inequality to
   `S = πᶜ` (`|S| = n`) with `t = n * k * ν / (n + k)` and optimize `λ`.
-/
import ACQuantum.Assumptions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section

namespace ACQuantum

section SamplingProof

/-! ## 1. Bernoulli Hoeffding lemma -/

private lemma bernoulli_denom_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) :
    0 < 1 - p + p * Real.exp s := by
  have hexp : 0 < Real.exp s := Real.exp_pos s
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · simp
  · have h1 : 0 ≤ 1 - p := by linarith
    have h2 : 0 < p * Real.exp s := mul_pos hp0' hexp
    linarith

/-- Log-MGF of a centered Bernoulli(`p`) random variable: `φ(s) = -s p + log (1 - p + p e^s)`. -/
private def bernLogMgf (p s : ℝ) : ℝ :=
  -s * p + Real.log (1 - p + p * Real.exp s)

private lemma hasDerivAt_bernLogMgf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) :
    HasDerivAt (bernLogMgf p) (-p + p * Real.exp s / (1 - p + p * Real.exp s)) s := by
  have hden : 1 - p + p * Real.exp s ≠ 0 := (bernoulli_denom_pos hp0 hp1 s).ne'
  have h1 : HasDerivAt (fun t => -t * p) (-p) s := by
    have := (hasDerivAt_id s).neg.mul_const p
    simpa using this
  have h2 : HasDerivAt (fun t => 1 - p + p * Real.exp t) (p * Real.exp s) s := by
    have := ((Real.hasDerivAt_exp s).const_mul p).const_add (1 - p)
    simpa using this
  exact h1.add (h2.log hden)

private lemma hasDerivAt_bernLogMgf_deriv {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) :
    HasDerivAt (fun t => -p + p * Real.exp t / (1 - p + p * Real.exp t))
      (p * Real.exp s * (1 - p) / (1 - p + p * Real.exp s) ^ 2) s := by
  have hden : 1 - p + p * Real.exp s ≠ 0 := (bernoulli_denom_pos hp0 hp1 s).ne'
  have hnum : HasDerivAt (fun t => p * Real.exp t) (p * Real.exp s) s := by
    simpa using (Real.hasDerivAt_exp s).const_mul p
  have hden' : HasDerivAt (fun t => 1 - p + p * Real.exp t) (p * Real.exp s) s := by
    simpa using hnum.const_add (1 - p)
  have hq := (hnum.div hden' hden).const_add (-p)
  convert hq using 1
  ring

/-- Second derivative bound: `φ''(s) ≤ 1 / 4`. -/
private lemma bernLogMgf_d2_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) :
    p * Real.exp s * (1 - p) / (1 - p + p * Real.exp s) ^ 2 ≤ 1 / 4 := by
  set a := 1 - p
  set b := p * Real.exp s
  have hden : 0 < a + b := bernoulli_denom_pos hp0 hp1 s
  rw [div_le_iff₀ (sq_pos_of_pos hden)]
  nlinarith [sq_nonneg (a - b)]

/-- **Bernoulli Hoeffding lemma**: for every `p ∈ [0, 1]` and `s : ℝ`,
`p e^{s(1-p)} + (1-p) e^{-sp} ≤ e^{s²/8}`. -/
private lemma bernoulli_mgf_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) :
    p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (-s * p) ≤ Real.exp (s ^ 2 / 8) := by
  have hlhs : p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (-s * p) =
      Real.exp (bernLogMgf p s) := by
    have hden := bernoulli_denom_pos hp0 hp1 s
    rw [bernLogMgf, Real.exp_add, Real.exp_log hden]
    have hmul : Real.exp (-s * p) * Real.exp s = Real.exp (s * (1 - p)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (-s * p)
        = p * (Real.exp (-s * p) * Real.exp s) + (1 - p) * Real.exp (-s * p) := by rw [hmul]
      _ = Real.exp (-s * p) * (1 - p + p * Real.exp s) := by ring
  rw [hlhs]
  apply Real.exp_le_exp.mpr
  -- Show `g(t) = t^2 / 8 - bernLogMgf p t ≥ 0` via first & second derivatives.
  let g : ℝ → ℝ := fun t => t ^ 2 / 8 - bernLogMgf p t
  let g' : ℝ → ℝ := fun t => t / 4 - (-p + p * Real.exp t / (1 - p + p * Real.exp t))
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (t / 4) t := by
      have := ((hasDerivAt_pow 2 t).div_const (8 : ℝ))
      convert this using 1; ring
    exact h1.sub (hasDerivAt_bernLogMgf hp0 hp1 t)
  have hg' : ∀ t, HasDerivAt g' (1 / 4 - p * Real.exp t * (1 - p) / (1 - p + p * Real.exp t) ^ 2) t :=
    fun t => by
      have h1 : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) t := by
        simpa using (hasDerivAt_id t).div_const (4 : ℝ)
      exact h1.sub (hasDerivAt_bernLogMgf_deriv hp0 hp1 t)
  have hg'_mono : Monotone g' :=
    monotone_of_deriv_nonneg (fun t => (hg' t).differentiableAt) fun t => by
      rw [(hg' t).deriv]
      linarith [bernLogMgf_d2_le hp0 hp1 t]
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg0 : g 0 = 0 := by simp [g, bernLogMgf]
  have hnonneg : 0 ≤ g s := by
    rcases le_total 0 s with hs | hs
    · have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hg t).continuousAt.continuousWithinAt)
          (fun t _ => (hg t).differentiableAt.differentiableWithinAt)
          fun t ht => by
            rw [(hg t).deriv]
            have := hg'_mono (le_of_lt (by simpa using ht))
            linarith [hg'0]
      simpa [hg0] using hmono (le_refl (0 : ℝ)) hs hs
    · have hanti : AntitoneOn g (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun t _ => (hg t).continuousAt.continuousWithinAt)
          (fun t _ => (hg t).differentiableAt.differentiableWithinAt)
          fun t ht => by
            rw [(hg t).deriv]
            have := hg'_mono (le_of_lt (by simpa using ht))
            linarith [hg'0]
      simpa [hg0] using hanti hs (le_refl (0 : ℝ)) hs
  dsimp only [g] at hnonneg
  linarith

/-! ## 2. Double counting for `powersetCard` -/

private lemma sum_powersetCard_succ {α : Type*} [DecidableEq α]
    (U : Finset α) (n : ℕ) (f : Finset α → ℝ) :
    ((n + 1 : ℕ) : ℝ) * ∑ S ∈ U.powersetCard (n + 1), f S =
      ∑ a ∈ U, ∑ S' ∈ (U.erase a).powersetCard n, f (insert a S') := by
  have h1 : ∀ S ∈ U.powersetCard (n + 1),
      ((n + 1 : ℕ) : ℝ) * f S = ∑ a ∈ S, f S := fun S hS => by
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul]
  rw [Finset.mul_sum, Finset.sum_congr rfl h1]
  have hL : (∑ S ∈ U.powersetCard (n + 1), ∑ a ∈ S, f S) =
      ∑ x ∈ (U.powersetCard (n + 1)).sigma (fun S => S), f x.1 :=
    (Finset.sum_sigma _ _ (fun x => f x.1)).symm
  have hR : (∑ a ∈ U, ∑ S' ∈ (U.erase a).powersetCard n, f (insert a S')) =
      ∑ y ∈ U.sigma (fun a => (U.erase a).powersetCard n), f (insert y.1 y.2) :=
    (Finset.sum_sigma U (fun a => (U.erase a).powersetCard n) (fun y => f (insert y.1 y.2))).symm
  rw [hL, hR]
  refine Finset.sum_bij
    (fun x _ => ⟨x.2, x.1.erase x.2⟩)
    (fun x hx => ?_)
    (fun x₁ hx₁ x₂ hx₂ heq => ?_)
    (fun y hy => ?_)
    (fun x hx => ?_)
  · simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx ⊢
    refine ⟨hx.1.1 hx.2, ?_, ?_⟩
    · exact Finset.erase_subset_erase x.2 hx.1.1
    · rw [Finset.card_erase_of_mem hx.2, hx.1.2]; omega
  · simp only [Finset.mem_sigma] at hx₁ hx₂
    have ha : x₁.2 = x₂.2 := congrArg Sigma.fst heq
    have hs : x₁.1.erase x₁.2 = x₂.1.erase x₂.2 := by
      have := congrArg Sigma.snd heq
      simpa [ha] using this
    have hS : x₁.1 = x₂.1 := by
      rw [← Finset.insert_erase hx₁.2, ← Finset.insert_erase hx₂.2, hs, ha]
    exact Sigma.ext hS (heq_of_eq ha)
  · simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hy ⊢
    have ha_not : y.1 ∉ y.2 := fun h => (Finset.mem_erase.mp (hy.2.1 h)).1 rfl
    refine ⟨⟨insert y.1 y.2, y.1⟩, ?_, ?_⟩
    · refine ⟨⟨Finset.insert_subset hy.1 (hy.2.1.trans (Finset.erase_subset _ _)), ?_⟩,
        Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem ha_not, hy.2.2]
    · simp [Finset.erase_insert ha_not]
  · simp only [Finset.mem_sigma] at hx
    rw [Finset.insert_erase hx.2]

/-! ## 3. Without-replacement MGF bound (Serfling martingale by induction on `n`) -/

/-- Sum of squared martingale coefficients `∑_{m=1}^n (k / (m + k - 1))^2`. -/
private def serflingVar (n k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, ((k : ℝ) / ((m + k : ℕ) : ℝ)) ^ 2

private lemma serflingVar_zero (k : ℕ) : serflingVar 0 k = 0 := by simp [serflingVar]

private lemma serflingVar_succ (n k : ℕ) :
    serflingVar (n + 1) k = serflingVar n k + ((k : ℝ) / ((n + k : ℕ) : ℝ)) ^ 2 := by
  simp [serflingVar, Finset.sum_range_succ]

private lemma mgf_sample_le {α : Type*} [DecidableEq α] (z : α → Bool) (k : ℕ) (hk : 0 < k)
    (lam : ℝ) :
    ∀ (n : ℕ) (U : Finset α), U.card = n + k →
      (∑ S ∈ U.powersetCard n,
          Real.exp (lam * (((S.filter (z ·)).card : ℝ) -
            (n : ℝ) * ((U.filter (z ·)).card : ℝ) / ((n + k : ℕ) : ℝ)))) ≤
        ((n + k).choose n : ℝ) * Real.exp (lam ^ 2 / 8 * serflingVar n k) := by
  intro n
  induction n with
  | zero =>
    intro U _
    simp [serflingVar_zero]
  | succ n ih =>
    intro U hU
    set M : ℝ := ((U.filter (z ·)).card : ℝ)
    set N : ℝ := ((n + 1 + k : ℕ) : ℝ)
    set p : ℝ := M / N
    have hNpos : 0 < N := by positivity
    have hnk_pos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      rw [div_le_one hNpos]
      have hle : (U.filter (z ·)).card ≤ U.card := Finset.card_filter_le _ _
      rw [hU] at hle
      dsimp only [M, N]
      exact_mod_cast hle
    -- Apply double counting on `U.powersetCard (n + 1)`.
    have hstep :
        ((n + 1 : ℕ) : ℝ) *
          (∑ S ∈ U.powersetCard (n + 1),
            Real.exp (lam * (((S.filter (z ·)).card : ℝ) - ((n + 1 : ℕ) : ℝ) * p))) =
        ∑ a ∈ U,
          Real.exp (lam * ((k : ℝ) / ((n + k : ℕ) : ℝ)) * ((if z a then (1 : ℝ) else 0) - p)) *
          (∑ S' ∈ (U.erase a).powersetCard n,
            Real.exp (lam * (((S'.filter (z ·)).card : ℝ) -
              (n : ℝ) * (((U.erase a).filter (z ·)).card : ℝ) / ((n + k : ℕ) : ℝ)))) := by
      rw [sum_powersetCard_succ]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S' hS' => ?_
      have ha_not : a ∉ S' := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS').1 h)).1 rfl
      have hS'_card : (((insert a S').filter (z ·)).card : ℝ) =
          ((S'.filter (z ·)).card : ℝ) + if z a then (1 : ℝ) else 0 := by
        rw [Finset.filter_insert]
        by_cases hz : z a = true
        · simp [hz, Finset.card_insert_of_notMem (fun h => ha_not (Finset.mem_filter.mp h).1)]
        · simp [hz]
      have hU'_card : (((U.erase a).filter (z ·)).card : ℝ) =
          M - if z a then (1 : ℝ) else 0 := by
        have hpart : (U.filter (z ·)).card =
            ((U.erase a).filter (z ·)).card + if z a then 1 else 0 := by
          have h1 : U = insert a (U.erase a) := (Finset.insert_erase ha).symm
          conv_lhs => rw [h1, Finset.filter_insert]
          by_cases hz : z a = true
          · simp [hz, Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl)]
          · simp [hz]
        have hcast : M = (((U.erase a).filter (z ·)).card : ℝ) + if z a then (1 : ℝ) else 0 := by
          dsimp only [M]
          rw [hpart, Nat.cast_add]
          split_ifs <;> simp
        linarith
      rw [← Real.exp_add]
      congr 1
      rw [hS'_card, hU'_card]
      have hN_eq : N = ((n + k : ℕ) : ℝ) + 1 := by
        dsimp only [N]; push_cast; ring
      have hn1_eq : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      have hnk_eq : ((n + k : ℕ) : ℝ) = (n : ℝ) + (k : ℝ) := by push_cast; ring
      dsimp only [p]
      field_simp [hNpos.ne', hnk_pos.ne']
      rw [hN_eq, hn1_eq, hnk_eq]
      ring
    -- Apply induction hypothesis to each `U.erase a`.
    have hbound1 :
        ((n + 1 : ℕ) : ℝ) *
          (∑ S ∈ U.powersetCard (n + 1),
            Real.exp (lam * (((S.filter (z ·)).card : ℝ) - ((n + 1 : ℕ) : ℝ) * p))) ≤
        (((n + k).choose n : ℝ) * Real.exp (lam ^ 2 / 8 * serflingVar n k)) *
          (∑ a ∈ U, Real.exp (lam * ((k : ℝ) / ((n + k : ℕ) : ℝ)) *
            ((if z a then (1 : ℝ) else 0) - p))) := by
      rw [hstep, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have hU' : (U.erase a).card = n + k := by
        rw [Finset.card_erase_of_mem ha, hU]; omega
      have hih := ih (U.erase a) hU'
      rw [mul_comm (((n + k).choose n : ℝ) * _)]
      exact mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
    -- Evaluate the Bernoulli sum over `a ∈ U` and apply `bernoulli_mgf_le`.
    set s := lam * ((k : ℝ) / ((n + k : ℕ) : ℝ))
    have hbern_sum :
        (∑ a ∈ U, Real.exp (s * ((if z a then (1 : ℝ) else 0) - p))) =
        N * (p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (-s * p)) := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not U (fun a => z a = true)
        (fun a => Real.exp (s * ((if z a then (1 : ℝ) else 0) - p)))).symm
      rw [hsplit]
      have hT : (∑ a ∈ U.filter (fun a => z a = true),
          Real.exp (s * ((if z a then (1 : ℝ) else 0) - p))) =
          M * Real.exp (s * (1 - p)) := by
        calc _ = ∑ _a ∈ U.filter (fun a => z a = true), Real.exp (s * (1 - p)) :=
              Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_filter.mp ha).2]
          _ = M * Real.exp (s * (1 - p)) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hF : (∑ a ∈ U.filter (fun a => ¬ z a = true),
          Real.exp (s * ((if z a then (1 : ℝ) else 0) - p))) =
          (N - M) * Real.exp (-s * p) := by
        calc _ = ∑ _a ∈ U.filter (fun a => ¬ z a = true), Real.exp (-s * p) :=
              Finset.sum_congr rfl fun a ha => by
                have hz : ¬ z a = true := (Finset.mem_filter.mp ha).2
                simp [hz, neg_mul]
          _ = ((U.filter (fun a => ¬ z a = true)).card : ℝ) * Real.exp (-s * p) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (N - M) * Real.exp (-s * p) := by
              have hadd := Finset.card_filter_add_card_filter_not (s := U) (fun a => z a = true)
              rw [hU] at hadd
              have hcast : M + ((U.filter (fun a => ¬ z a = true)).card : ℝ) = N := by
                dsimp only [M, N]; exact_mod_cast hadd
              congr 1; linarith
      rw [hT, hF]
      dsimp only [p]
      field_simp [hNpos.ne']
    have hbern_le :
        (∑ a ∈ U, Real.exp (s * ((if z a then (1 : ℝ) else 0) - p))) ≤
        N * Real.exp (s ^ 2 / 8) := by
      rw [hbern_sum]
      exact mul_le_mul_of_nonneg_left (bernoulli_mgf_le hp0 hp1 s) hNpos.le
    -- Combine and divide by `n + 1`.
    have hchoose : ((n + 1 : ℕ) : ℝ) * ((n + 1 + k).choose (n + 1) : ℝ) =
        N * ((n + k).choose n : ℝ) := by
      have hnat : (n + 1) * (n + 1 + k).choose (n + 1) = (n + 1 + k) * (n + k).choose n := by
        have h := Nat.add_one_mul_choose_eq (n + k) n
        have heq : n + k + 1 = n + 1 + k := by omega
        rw [heq] at h
        linarith
      dsimp only [N]
      exact_mod_cast hnat
    have hcomb :
        ((n + 1 : ℕ) : ℝ) *
          (∑ S ∈ U.powersetCard (n + 1),
            Real.exp (lam * (((S.filter (z ·)).card : ℝ) - ((n + 1 : ℕ) : ℝ) * p))) ≤
        ((n + 1 : ℕ) : ℝ) *
          (((n + 1 + k).choose (n + 1) : ℝ) * Real.exp (lam ^ 2 / 8 * serflingVar (n + 1) k)) := by
      calc _ ≤ (((n + k).choose n : ℝ) * Real.exp (lam ^ 2 / 8 * serflingVar n k)) *
              (N * Real.exp (s ^ 2 / 8)) :=
            hbound1.trans (mul_le_mul_of_nonneg_left hbern_le (by positivity))
        _ = (N * ((n + k).choose n : ℝ)) *
              (Real.exp (lam ^ 2 / 8 * serflingVar n k) * Real.exp (s ^ 2 / 8)) := by ring
        _ = (((n + 1 : ℕ) : ℝ) * ((n + 1 + k).choose (n + 1) : ℝ)) *
              Real.exp (lam ^ 2 / 8 * serflingVar (n + 1) k) := by
            rw [← hchoose, ← Real.exp_add, serflingVar_succ]
            congr 2; dsimp only [s]; ring
        _ = _ := by ring
    simpa only [p, mul_div_assoc] using le_of_mul_le_mul_left hcomb hn1_pos

/-! ## 4. Telescoping variance bound -/

private lemma serflingVar_le (n k : ℕ) (hk : 0 < k) :
    serflingVar n k ≤ (n : ℝ) * ((k : ℝ) + 1) / ((n : ℝ) + (k : ℝ)) := by
  induction n with
  | zero => simp [serflingVar_zero]
  | succ n ih =>
    rw [serflingVar_succ]
    have hk_pos : (0 : ℝ) < k := by positivity
    have hnk_pos : (0 : ℝ) < (n : ℝ) + (k : ℝ) := by positivity
    have hnk1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + (k : ℝ) := by positivity
    have hterm : ((k : ℝ) / ((n + k : ℕ) : ℝ)) ^ 2 ≤
        ((n + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) + (k : ℝ)) -
        (n : ℝ) * ((k : ℝ) + 1) / ((n : ℝ) + (k : ℝ)) := by
      have hcast1 : ((n + k : ℕ) : ℝ) = (n : ℝ) + (k : ℝ) := by push_cast; ring
      have hcast2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast1, hcast2]
      rw [div_pow, div_sub_div _ _ (by positivity) hnk_pos.ne',
        div_le_div_iff₀ (sq_pos_of_pos hnk_pos) (mul_pos (by positivity) hnk_pos)]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hdiff :
          ((n : ℝ) + 1) * ((k : ℝ) + 1) * ((n : ℝ) + (k : ℝ)) -
              ((n : ℝ) + 1 + (k : ℝ)) * ((n : ℝ) * ((k : ℝ) + 1)) =
            (k : ℝ) * ((k : ℝ) + 1) := by ring
      have hfactor :
          (k : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) + (k : ℝ)) ^ 2 -
            (k : ℝ) ^ 2 * (((n : ℝ) + 1 + (k : ℝ)) * ((n : ℝ) + (k : ℝ))) =
          (n : ℝ) * (k : ℝ) * ((n : ℝ) + (k : ℝ)) := by ring
      have hnn : 0 ≤ (n : ℝ) * (k : ℝ) * ((n : ℝ) + (k : ℝ)) := by positivity
      rw [hdiff]
      linarith
    push_cast at hterm ⊢
    linarith

end SamplingProof

/-! ## 5. Main theorem: `ACQuantum.SamplingBound` -/

/-- **Serfling's sampling-without-replacement bound** (TL17 Lemma 6): proves
`ACQuantum.SamplingBound` unconditionally from Lean's standard axioms. -/
theorem samplingBound_holds : SamplingBound := by
  intro n k z δ ν hν
  -- Handle degenerate cases `n = 0` or `k = 0` (RHS = 1, LHS ≤ 1).
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.exp_zero]
    have hpos : (0 : ℝ) < ((0 + k).choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ 0 + k)
    rw [div_le_one hpos]
    exact_mod_cast (Finset.card_filter_le _ _).trans
      (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero]
    have hpos : (0 : ℝ) < ((n + 0).choose 0 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 0 ≤ n + 0)
    rw [div_le_one hpos]
    exact_mod_cast (Finset.card_filter_le _ _).trans
      (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])
  -- Main case: `n > 0`, `k > 0`.
  set U : Finset (Fin (n + k)) := Finset.univ
  set M : ℝ := ((U.filter (z ·)).card : ℝ)
  set t : ℝ := (n : ℝ) * (k : ℝ) * ν / ((n : ℝ) + (k : ℝ))
  set V : ℝ := (n : ℝ) * ((k : ℝ) + 1) / ((n : ℝ) + (k : ℝ))
  set lam : ℝ := 4 * t / V
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hN_pos : (0 : ℝ) < (n : ℝ) + (k : ℝ) := by positivity
  have ht_pos : 0 < t := by positivity
  have hV_pos : 0 < V := by positivity
  have hlam_pos : 0 < lam := by positivity
  have hchoose_eq : (n + k).choose k = (n + k).choose n := by
    rw [← Nat.choose_symm (by omega : n ≤ n + k), Nat.add_sub_cancel_left]
  have hchoose_pos : (0 : ℝ) < ((n + k).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n ≤ n + k)
  -- Biject bad `k`-subsets `π` into `n`-subsets `S = πᶜ` satisfying `|S ∩ Z| - n*M/(n+k) ≥ t`.
  set BadK := (U.powersetCard k).filter fun π : Finset (Fin (n + k)) =>
    ((π.filter (z ·)).card : ℝ) ≤ (k : ℝ) * δ ∧ (n : ℝ) * (δ + ν) ≤ (πᶜ.filter (z ·)).card
  set BadN := (U.powersetCard n).filter fun S : Finset (Fin (n + k)) =>
    t ≤ ((S.filter (z ·)).card : ℝ) - (n : ℝ) * M / ((n + k : ℕ) : ℝ)
  have hcard_le : BadK.card ≤ BadN.card := by
    refine Finset.card_le_card_of_injOn (fun π => πᶜ) (fun π hπ => ?_)
      (fun π₁ _ π₂ _ h => compl_injective h)
    simp only [Finset.mem_coe, BadK, BadN, Finset.mem_filter, Finset.mem_powersetCard] at hπ ⊢
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_compl, Fintype.card_fin, hπ.1.2]; omega
    · have hsum_z : ((π.filter (z ·)).card : ℝ) + ((πᶜ.filter (z ·)).card : ℝ) = M := by
        have hdisj : Disjoint (π.filter (z ·)) (πᶜ.filter (z ·)) :=
          Finset.disjoint_filter_filter disjoint_compl_right
        have hunion : π.filter (z ·) ∪ πᶜ.filter (z ·) = U.filter (z ·) := by
          ext i; simp [U]; tauto
        have hnat : (π.filter (z ·)).card + (πᶜ.filter (z ·)).card = (U.filter (z ·)).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        dsimp only [M]
        exact_mod_cast hnat
      have h1 := hπ.2.1
      have h2 := hπ.2.2
      have hcast : ((n + k : ℕ) : ℝ) = (n : ℝ) + (k : ℝ) := by push_cast; ring
      rw [hcast]
      dsimp only [t]
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hN_pos]
      nlinarith
  -- Markov's inequality on `BadN` + `mgf_sample_le` + `serflingVar_le`.
  have hmarkov : (BadN.card : ℝ) * Real.exp (lam * t) ≤
      ∑ S ∈ U.powersetCard n,
        Real.exp (lam * (((S.filter (z ·)).card : ℝ) - (n : ℝ) * M / ((n + k : ℕ) : ℝ))) := by
    calc (BadN.card : ℝ) * Real.exp (lam * t)
        = ∑ _S ∈ BadN, Real.exp (lam * t) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ BadN,
            Real.exp (lam * (((S.filter (z ·)).card : ℝ) - (n : ℝ) * M / ((n + k : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun S hS => Real.exp_le_exp.mpr <|
            mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hS).2 hlam_pos.le
      _ ≤ ∑ S ∈ U.powersetCard n,
            Real.exp (lam * (((S.filter (z ·)).card : ℝ) - (n : ℝ) * M / ((n + k : ℕ) : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            (Real.exp_pos _).le
  have hmgf := mgf_sample_le z k hk lam n U (by simp [U])
  have hvar := serflingVar_le n k hk
  have hexp_var : Real.exp (lam ^ 2 / 8 * serflingVar n k) ≤ Real.exp (lam ^ 2 / 8 * V) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvar (by positivity))
  have hbad_le : (BadK.card : ℝ) * Real.exp (lam * t) ≤
      ((n + k).choose n : ℝ) * Real.exp (lam ^ 2 / 8 * V) := by
    calc (BadK.card : ℝ) * Real.exp (lam * t)
        ≤ (BadN.card : ℝ) * Real.exp (lam * t) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (Real.exp_pos _).le
      _ ≤ ((n + k).choose n : ℝ) * Real.exp (lam ^ 2 / 8 * serflingVar n k) :=
          hmarkov.trans hmgf
      _ ≤ ((n + k).choose n : ℝ) * Real.exp (lam ^ 2 / 8 * V) :=
          mul_le_mul_of_nonneg_left hexp_var hchoose_pos.le
  -- Divide by `(n + k).choose k * exp (lam * t)` and simplify the exponent.
  rw [hchoose_eq, div_le_iff₀ hchoose_pos]
  have hdiv : (BadK.card : ℝ) ≤
      ((n + k).choose n : ℝ) * (Real.exp (lam ^ 2 / 8 * V) / Real.exp (lam * t)) := by
    rw [← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
    exact hbad_le
  refine hdiv.trans ?_
  rw [← Real.exp_sub, mul_comm _ (((n + k).choose n : ℝ))]
  gcongr
  have hexp_eq : lam ^ 2 / 8 * V - lam * t =
      -2 * ν ^ 2 * (n : ℝ) * (k : ℝ) ^ 2 / (((n : ℝ) + (k : ℝ)) * ((k : ℝ) + 1)) := by
    dsimp only [lam, t, V]
    field_simp [hN_pos.ne', hn_pos.ne', hk_pos.ne']
    ring
  rw [hexp_eq]

/-- info: 'ACQuantum.samplingBound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms samplingBound_holds

end ACQuantum

end
