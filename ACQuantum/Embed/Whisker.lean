/-
# ι and the tensor product

A kernel on a state, beside a port, is what a step does to the rest of a resource. Beside a kernel that
reads the port (all classical code does), it is again the channel of one kernel.
-/
import ACQuantum.Embed.Iota

open CategoryTheory MonoidalCategory Matrix MatrixMap

noncomputable section

namespace ACQuantum.QSys

variable {X S S' Z : QSys}

/-- The weight of the kernel `κ` followed by `f`, beside a port. -/
theorem wt_whisker (κ : S → PMF S') (f : (X ⊗ S' : QSys).carrier → PMF Z) (x : X) (s : S) (z : Z) :
    wt (fun p : (X ⊗ S : QSys).carrier => (κ (p : X × S).2).bind fun s' => f (((p : X × S).1, s'))) (x, s) z =
      ∑ s', wt κ s s' * wt f (x, s') z := by
  simp only [wt, PMF.bind_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun y _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp [ENNReal.toReal_mul]

/-- **A kernel beside a port, then a kernel that reads the port**, is one kernel. -/
theorem whiskerLeft_iota_comp (X : QSys) (κ : S → PMF S') (f : (X ⊗ S' : QSys).carrier → PMF Z) :
    (X ◁ iota κ) ≫ iota f =
      iota (fun p : (X ⊗ S : QSys).carrier => (κ (p : X × S).2).bind fun s' => f (((p : X × S).1, s'))) := by
  apply hom_ext
  change mm _ = mm _
  refine mm_ext fun i j => ?_
  obtain ⟨x, s⟩ := i; obtain ⟨x', t⟩ := j
  rw [mm_comp, LinearMap.comp_apply, mm_whiskerLeft]
  erw [single_pair x x' s t, kron_map_of_kron_state]
  ext z z'
  rw [mm_iota, mm_iota]
  by_cases hz : z = z'
  · simp only [hz, ↓reduceIte]
    simp only [kroneckerMap_apply, MatrixMap.id, LinearMap.id_apply, mm_iota, single_apply]
    by_cases hx : x = x'
    · subst hx
      by_cases ht : s = t
      · subst ht
        simp only [and_self, true_and, ↓reduceIte, mul_one, mul_zero, mul_ite, ite_mul, one_mul, zero_mul,
          Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, wt_whisker]
        erw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, wt_whisker]
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.ofReal_sum,
          Complex.ofReal_mul]
        apply Finset.sum_congr rfl
        intro s' _
        ring
      · have h0 : ∀ w, ¬(s = w ∧ t = w) := fun w ⟨h1, h2⟩ => ht (h1.trans h2.symm)
        simp [h0]
    · have h0 : ∀ w, ¬(x = w ∧ x' = w) := fun w ⟨h1, h2⟩ => hx (h1.trans h2.symm)
      simp [h0]
  · simp [hz]

open scoped Classical in
/-- **What ι writes**: a diagonal, the probabilities of the outcomes. -/
theorem mm_iota_single {A Y : QSys} (f : A → PMF Y) (a a' : A) :
    mm (iota f) (single a a' (1 : ℂ)) =
      if a = a' then ∑ u, (wt f a u : ℂ) • single u u (1 : ℂ) else 0 := by
  ext y y'
  rw [mm_iota]
  by_cases hyy : y = y'
  · subst hyy
    by_cases haa : a = a'
    · subst haa
      simp [Matrix.sum_apply, single_apply]
    · have h0 : ∀ w, ¬(a = w ∧ a' = w) := fun w ⟨h1, h2⟩ => haa (h1.trans h2.symm)
      simp [haa, h0]
  · by_cases haa : a = a'
    · subst haa
      have h0 : ∀ u, ¬(u = y ∧ u = y') := fun u ⟨h1, h2⟩ => hyy (h1.symm.trans h2)
      simp [hyy, Matrix.sum_apply, single_apply, h0]
    · simp [hyy, haa]

open scoped Classical in
/-- A kernel beside a port, on a matrix unit, entrywise. -/
theorem mm_whiskerLeft_iota_single (Y : QSys) (κ : S → PMF S') (y y' : Y) (s t : S) (b b' : Y)
    (c c' : S') :
    mm (Y ◁ iota κ) (single ((y, s) : (Y ⊗ S : QSys).carrier) ((y', t) : (Y ⊗ S : QSys).carrier) (1 : ℂ))
        ((b, c) : (Y ⊗ S' : QSys).carrier) ((b', c') : (Y ⊗ S' : QSys).carrier) =
      (if y = b ∧ y' = b' then 1 else 0) *
        (if s = t then (if c = c' then (wt κ s c : ℂ) else 0) else 0) := by
  rw [mm_whiskerLeft]
  erw [single_pair y y' s t, kron_map_of_kron_state]
  simp only [kroneckerMap_apply, MatrixMap.id, LinearMap.id_apply, mm_iota_single, single_apply]
  split_ifs <;> simp_all [Matrix.sum_apply, single_apply]

/-- The kernel `f` followed by `κ` on the state beside the port it wrote. -/
def whiskerK {A Y S S' : QSys} (f : A → PMF (Y ⊗ S : QSys).carrier) (κ : S → PMF S') :
    A → PMF (Y ⊗ S' : QSys).carrier :=
  fun a => (f a).bind fun p => (κ (p : Y × S).2).map fun t =>
    (((p : Y × S).1, t) : (Y ⊗ S' : QSys).carrier)

theorem wt_whiskerK {A Y S S' : QSys} (f : A → PMF (Y ⊗ S : QSys).carrier) (κ : S → PMF S')
    (a : A) (y : Y) (s' : S') :
    wt (whiskerK f κ) a ((y, s') : (Y ⊗ S' : QSys).carrier) =
      ∑ s, wt f a ((y, s) : (Y ⊗ S : QSys).carrier) * wt κ s s' := by
  have h1 : ∀ p : (Y ⊗ S : QSys).carrier,
      ((κ (p : Y × S).2).map fun t => (((p : Y × S).1, t) : (Y ⊗ S' : QSys).carrier))
        ((y, s') : (Y ⊗ S' : QSys).carrier) =
        if (p : Y × S).1 = y then κ (p : Y × S).2 s' else 0 := by
    intro p
    simp only [PMF.map_apply]
    rw [tsum_eq_single s']
    · by_cases hp : (p : Y × S).1 = y
      · simp [hp]
      · have : ¬ (((y, s') : (Y ⊗ S' : QSys).carrier) = (((p : Y × S).1, s') : (Y ⊗ S' : QSys).carrier)) :=
          fun e => hp (Prod.mk.inj e).1.symm
        simp [hp, this]
    · intro t ht
      have : ¬ (((y, s') : (Y ⊗ S' : QSys).carrier) = (((p : Y × S).1, t) : (Y ⊗ S' : QSys).carrier)) :=
        fun e => ht (Prod.mk.inj e).2.symm
      simp [this]
  simp only [wt, whiskerK, PMF.bind_apply, tsum_fintype, h1]
  erw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y (fun y1 _ hy1 => Finset.sum_eq_zero (fun s _ => by
      show (f a) (y1, s) * (if y1 = y then _ else 0) = 0
      rw [ite_eq_right_iff.mpr (fun h => absurd h hy1), mul_zero])) (by simp)]
  simp only [↓reduceIte]
  rw [ENNReal.toReal_sum (fun s _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp [ENNReal.toReal_mul]

open scoped Classical in
/-- **A kernel, then a kernel beside its output**: one kernel. -/
theorem iota_comp_whiskerLeft {A Y S S' : QSys} (f : A → PMF (Y ⊗ S : QSys).carrier) (κ : S → PMF S') :
    iota f ≫ (Y ◁ iota κ) = iota (whiskerK f κ) := by
  apply hom_ext
  change mm _ = mm _
  refine mm_ext fun a a' => ?_
  rw [mm_comp, LinearMap.comp_apply, mm_iota_single, mm_iota_single]
  by_cases haa : a = a'
  · simp only [haa, ↓reduceIte]
    rw [map_sum]
    ext z z'
    obtain ⟨y2, s2⟩ := z; obtain ⟨y2', s2'⟩ := z'
    simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    erw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [mm_whiskerLeft_iota_single, single_apply, Prod.mk.injEq]
    by_cases hy : y2 = y2'
    · subst hy
      by_cases hs : s2 = s2'
      · subst hs
        simp only [and_self, ↓reduceIte, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single y2 (fun x _ hx => by simp [hx]) (by simp)]
        rw [Finset.sum_eq_single y2 (fun x _ hx => Finset.sum_eq_zero (fun y _ => by rw [if_neg (fun h => hx (Prod.mk.inj h).1)])) (by simp)]
        rw [Finset.sum_eq_single s2 (fun y _ hy => by rw [if_neg (fun h => hy (Prod.mk.inj h).2)]) (by simp)]
        simp only [↓reduceIte, wt_whiskerK, Complex.ofReal_sum, Complex.ofReal_mul]
      · have h0 : ∀ (x : Y.carrier) (y : S'.carrier), ¬(((x, y) : Y.carrier × S'.carrier) = (y2, s2) ∧
            ((x, y) : Y.carrier × S'.carrier) = (y2, s2')) := fun x y h =>
          hs ((Prod.mk.inj h.1).2.symm.trans (Prod.mk.inj h.2).2)
        simp [hs, h0]
    · have h0 : ∀ x : Y.carrier, ¬(x = y2 ∧ x = y2') := fun x h => hy (h.1.symm.trans h.2)
      have h1 : ∀ (x : Y.carrier) (y : S'.carrier), ¬(((x, y) : Y.carrier × S'.carrier) = (y2, s2) ∧
            ((x, y) : Y.carrier × S'.carrier) = (y2', s2')) := fun x y h =>
          hy ((Prod.mk.inj h.1).1.symm.trans (Prod.mk.inj h.2).1)
      simp [h0, h1]
  · simp [haa]

end ACQuantum.QSys

end
