/-
# Classical code in the quantum model is a kernel

The quantum counterpart of `ACClassical.Eff`: a classical resource's step in `QSys` is the channel of
the `PMF` computation its handler describes (`res_step_eq`), proved once, by induction on the code.
-/
import ACLang.Target.Eff.Basic
import ACClassical.ToPMF
import ACQuantum.Classical
import ACQuantum.Embed.Iota

open CategoryTheory MonoidalCategory AC ACLang Matrix MatrixMap
open AC (Register)
open ACClassical (toPMF)

noncomputable section

namespace ACQuantum.QSys

theorem close_sampleAt {X : Type} [Fintype X] [Nonempty X] [CanHold QSys X] {B : QSys}
    (k : X → Prog (CIface.empty (C := QSys)).iface (ctx ([] : List QSys)) B) :
    (sampleAt (P := (CIface.empty (C := QSys)).iface) X [] (B := B) k).close =
      ACLang.sample X (fun x => (k x).close) := by
  simp only [sampleAt, close_precomp, Prog.close_case, ACLang.sample, sampleWith, caseAt]
  simp only [Category.assoc, Register.comp_case, intro, split, join, appendIso]
  refine congr (congrArg (fun f => Register.case f) ?_) (funext fun x => ?_)
  · simp only [Iso.symm_inv, Iso.symm_hom, Iso.symm_symm_eq]
    monoidal
  · simp only [Iso.symm_symm_eq]

/-- The values of a list of register types, as an element of the state they make up (the identity,
written by recursion so that it computes). -/
def ev : (Ts : List (RegTy QSys)) → Vals Ts → (ctx (regs Ts)).carrier
  | [], _ => PUnit.unit
  | _ :: Ts, p => ((p.1, ev Ts p.2) : (_ ⊗ _ : QSys).carrier)

/-- The inverse of `ev`. -/
def unev : (Ts : List (RegTy QSys)) → (ctx (regs Ts)).carrier → Vals Ts
  | [], _ => PUnit.unit
  | _ :: Ts, p => ((p : _ × _).1, unev Ts (p : _ × _).2)

@[simp] theorem unev_ev : (Ts : List (RegTy QSys)) → (v : Vals Ts) → unev Ts (ev Ts v) = v
  | [], ⟨⟩ => rfl
  | _ :: Ts, (x, v) => by simp [unev, ev, unev_ev Ts v]

@[simp] theorem ev_unev : (Ts : List (RegTy QSys)) → (w : (ctx (regs Ts)).carrier) →
    ev Ts (unev Ts w) = w
  | [], _ => rfl
  | _ :: Ts, p => by
    obtain ⟨x, w⟩ := p
    simp [unev, ev, ev_unev Ts w]

/-- **Preparing known values** prepares their matrix unit. -/
theorem mm_writeVals : (Ts : List (RegTy QSys)) → (v : Vals Ts) →
    mm (writeVals Ts v) (single PUnit.unit PUnit.unit 1) = single (ev Ts v) (ev Ts v) 1
  | [], ⟨⟩ => by
    simp [writeVals, ev]
  | T :: Ts, (x, vs) => by
    have hc : Finite T.X ∧ Nonempty T.X := T.can.can
    have := hc.1; have := hc.2
    let _ := Fintype.ofFinite T.X; let _ := Classical.decEq T.X
    simp only [writeVals, mm_comp, LinearMap.comp_apply, mm_leftUnitor_inv, submatrix_mm_apply,
      submatrix_single_equiv, mm_tensorHom, Equiv.punitProd_symm_apply]
    erw [single_pair (PUnit.unit : PUnit) PUnit.unit (PUnit.unit : PUnit) PUnit.unit]
    erw [kron_map_of_kron_state]
    rw [mm_writeVals Ts vs]
    erw [register_point, prepare_map]
    simp only [single_kronecker_single, ev, mul_one, Matrix.single_apply]
    rfl

open scoped Classical in
/-- **Reading every register, from a matrix unit**: nothing off the diagonal, and on it the branch for
the values held. -/
theorem mm_readVals {B : QSys} :
    (Ts : List (RegTy QSys)) → (k : Vals Ts → Prog (CIface.empty (C := QSys)).iface (𝟙_ QSys) B) →
      (i j : Vals Ts) →
      mm (readVals Ts k).close (single (ev Ts i) (ev Ts j) 1) =
        if i = j then mm (k i).close (single PUnit.unit PUnit.unit 1) else 0
  | [], k, i, j => by
    obtain ⟨⟩ := i; obtain ⟨⟩ := j
    simp [readVals, ev]
  | T :: Ts, k, i, j => by
    obtain ⟨t, s⟩ := i; obtain ⟨t', s'⟩ := j
    have hc : Finite T.X ∧ Nonempty T.X := T.can.can
    have := hc.1; have := hc.2
    let _ := Fintype.ofFinite T.X; let _ := Classical.decEq T.X
    simp only [readVals, Prog.close_case, close_precomp]
    rw [register_case]
    refine (mm_case_leftUnitor _ t t' (ev Ts s) (ev Ts s')).trans ?_
    by_cases htt : t = t'
    · subst htt
      simp only [↓reduceIte, mm_comp, LinearMap.comp_apply, mm_leftUnitor_hom, submatrix_mm_apply,
        submatrix_single_equiv, Prod.mk.injEq, true_and]
      simp only [Equiv.symm_symm, Equiv.punitProd_apply]
      exact mm_readVals Ts (fun vs => k (t, vs)) s s'
    · simp [htt]

/-- **Compiled classical code, in the quantum model, is the computation the code describes**: from the
base state, the branches weighted by the probabilities of `toPMF`. -/
theorem mm_toProg {α : Type} [Fintype α] {B : QSys} (c : Eff (CIface.empty (C := QSys)) α)
    (g : α → (𝟙_ QSys ⟶ B)) :
    mm (c.toProg (Γ := []) (fun a => Prog.ret (g a))).close (single PUnit.unit PUnit.unit 1) =
      ∑ a, ((toPMF c a).toReal : ℂ) • mm (g a) (single PUnit.unit PUnit.unit 1) := by
  induction c with
  | pure a =>
    simp only [Eff.toProg, Prog.close_ret, toPMF, PMF.pure_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  | draw X c ih =>
    simp only [Eff.toProg, close_sampleAt]
    have hp : ∀ a, ((toPMF (Eff.draw X c)) a).toReal =
        ((Fintype.card X : ℝ)⁻¹) * ∑ x, ((toPMF (c x)) a).toReal := by
      intro a
      simp only [toPMF, PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply]
      rw [ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ENNReal.toReal_mul]
      simp
    erw [mm_sample]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, ih, hp]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_smul, smul_smul]
    congr 1
    simp [invCard]
  | ask i _ _ => exact i.elim

theorem finite_vals : (Ts : List (RegTy QSys)) → Finite (Vals Ts)
  | [] => inferInstanceAs (Finite PUnit)
  | T :: Ts => by
    have hc : Finite T.X ∧ Nonempty T.X := T.can.can
    have := hc.1; have := finite_vals Ts
    exact inferInstanceAs (Finite (T.X × Vals Ts))

open scoped Classical in
/-- The kernel a classical handler's step describes, on the states of the resource. -/
def stepK {O : CIface QSys} {Ts : List (RegTy QSys)} (h : CIface.Handler CIface.empty O Ts) (j : O.Port) :
    (O.iface.In j ⊗ ctx (regs Ts) : QSys).carrier → PMF (O.iface.Out j ⊗ ctx (regs Ts) : QSys).carrier :=
  fun x => (toPMF (h j (x : _ × _).1 (unev Ts (x : _ × _).2))).map fun p => (p.1, ev Ts p.2)

theorem ev_inj (Ts : List (RegTy QSys)) {v v' : Vals Ts} (h : ev Ts v = ev Ts v') : v = v' := by
  simpa using congrArg (unev Ts) h

/-- The weight of a transition of the step's kernel: the probability of the outcome decoded. -/
theorem wt_stepK {O : CIface QSys} {Ts : List (RegTy QSys)} (h : CIface.Handler CIface.empty O Ts)
    (j : O.Port) (q : (O.iface.In j).carrier) (v : Vals Ts)
    (a : (O.iface.Out j ⊗ ctx (regs Ts) : QSys).carrier) :
    wt (stepK h j) (q, ev Ts v) a =
      (toPMF (h j q v) (unev (RegTy.of (O.A j) :: Ts) a)).toReal := by
  simp only [wt, stepK, unev_ev, PMF.map_apply]
  congr 1
  rw [tsum_eq_single (unev (RegTy.of (O.A j) :: Ts) a)]
  · have e : ((unev (RegTy.of (O.A j) :: Ts) a).1, ev Ts (unev (RegTy.of (O.A j) :: Ts) a).2) = a :=
      ev_unev (RegTy.of (O.A j) :: Ts) a
    simp only [e, ↓reduceIte]
  · intro b hb
    have : ¬ a = (b.1, ev Ts b.2) := by
      rintro rfl
      exact hb (by simp [unev])
    simp [this]

open scoped Classical in
/-- **A classical resource's step, in the quantum model**: the channel of the kernel its handler's
code describes. -/
theorem res_step_eq {O : CIface QSys} {Ts : List (RegTy QSys)}
    (init : Eff (CIface.empty (C := QSys)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts) (j : O.Port) :
    (CIface.Handler.res init h).step j = iota (stepK h j) := by
  apply hom_ext
  change mm _ = mm _
  refine mm_ext fun x y => ?_
  obtain ⟨q, w⟩ := x; obtain ⟨q', w'⟩ := y
  obtain ⟨v, rfl⟩ : ∃ v, w = ev Ts v := ⟨unev Ts w, (ev_unev Ts w).symm⟩
  obtain ⟨v', rfl⟩ : ∃ v, w' = ev Ts v := ⟨unev Ts w', (ev_unev Ts w').symm⟩
  have := finite_vals Ts
  have hA : Finite (O.A j) := by
    have hc : Finite (O.A j) ∧ Nonempty (O.A j) := (O.canA j).can
    exact hc.1
  let _ := Fintype.ofFinite (O.A j × Vals Ts)
  have key := mm_readVals (B := (O.iface.Out j ⊗ ctx (regs Ts))) (RegTy.of (O.Q j) :: Ts)
    (fun qv => (h j qv.1 qv.2).toProg (Γ := []) fun av =>
      .ret (writeVals (RegTy.of (O.A j) :: Ts) av)) (q, v) (q', v')
  refine Eq.trans key ?_
  dsimp only
  rw [mm_toProg (h j q v) (fun av => writeVals (RegTy.of (O.A j) :: Ts) av)]
  have hw : ∀ av : O.A j × Vals Ts,
      mm (X := 𝟙_ QSys) (Y := O.iface.Out j ⊗ ctx (regs Ts))
        (writeVals (RegTy.of (O.A j) :: Ts) av) (single PUnit.unit PUnit.unit 1) =
      single (ev (RegTy.of (O.A j) :: Ts) av) (ev (RegTy.of (O.A j) :: Ts) av) 1 :=
    fun av => mm_writeVals (RegTy.of (O.A j) :: Ts) av
  simp only [hw]
  ext a b
  rw [mm_iota]
  have hA' : ∀ x, ev (RegTy.of (O.A j) :: Ts) x = a ↔ x = unev (RegTy.of (O.A j) :: Ts) a := fun x =>
    ⟨fun e => by rw [← e, unev_ev], fun e => by rw [e, ev_unev]⟩
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    by_cases hqv : (q, v) = (q', v')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqv
      simp only [↓reduceIte, Matrix.sum_apply, Matrix.smul_apply, single_apply, smul_eq_mul,
        and_self, hA', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ]
      symm
      refine (Finset.sum_eq_single_of_mem (q, ev Ts v) (Finset.mem_univ _)
        (fun x' _ hx' => by simp [Ne.symm hx'])).trans ?_
      simp only [↓reduceIte]
      rw [wt_stepK]
    · have hne : ∀ x' : (O.iface.In j ⊗ ctx (regs Ts) : QSys).carrier,
          single (q, ev Ts v) (q', ev Ts v') (1 : ℂ) x' x' = 0 := by
        intro x'
        rw [single_apply]
        split_ifs with hh
        · exfalso
          obtain ⟨h1, h2⟩ := hh
          obtain ⟨rfl, e⟩ := Prod.mk.inj (h1.trans h2.symm)
          exact hqv (by rw [ev_inj Ts e])
        · rfl
      simp [hqv, hne]
  · have hne : ∀ x, ¬(ev (RegTy.of (O.A j) :: Ts) x = a ∧ ev (RegTy.of (O.A j) :: Ts) x = b) :=
      fun x ⟨h1, h2⟩ => hab (h1.symm.trans h2)
    by_cases hqv : (q, v) = (q', v')
    · simp [hqv, hab, Matrix.sum_apply, single_apply, hne]
    · simp [hqv, hab]

/-- **A classical resource's preparation, in the quantum model**: the channel of the kernel that always
gives the distribution of the initial code. -/
theorem res_init_eq {O : CIface QSys} {Ts : List (RegTy QSys)}
    (init : Eff (CIface.empty (C := QSys)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts) :
    (CIface.Handler.res init h).init =
      iota (X := 𝟙_ QSys) (fun _ => (toPMF init).map (ev Ts)) := by
  have := finite_vals Ts
  let _ := Fintype.ofFinite (Vals Ts)
  apply hom_ext
  change mm _ = mm _
  refine mm_ext fun i j => ?_
  obtain ⟨⟩ := i; obtain ⟨⟩ := j
  have hw : ∀ v : Vals Ts, mm (X := 𝟙_ QSys) (Y := (CIface.Handler.res init h).State)
      (writeVals Ts v) (single PUnit.unit PUnit.unit 1) = single (ev Ts v) (ev Ts v) 1 :=
    fun v => mm_writeVals Ts v
  show mm (init.toProg (Γ := []) fun v => Prog.ret (writeVals Ts v)).close _ = _
  rw [mm_toProg init (fun v => writeVals Ts v)]
  simp only [hw]
  ext a b
  rw [mm_iota]
  have hp : ((PMF.map (ev Ts) (toPMF init)) a).toReal = ((toPMF init) (unev Ts a)).toReal := by
    simp only [PMF.map_apply]
    congr 1
    rw [tsum_eq_single (unev Ts a)]
    · simp
    · intro b hb
      have : ¬ a = ev Ts b := by rintro rfl; exact hb (by simp)
      simp [this]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, wt, Matrix.sum_apply, Matrix.smul_apply, single_apply, smul_eq_mul,
      and_self, mul_ite, mul_one, mul_zero]
    rw [hp]
    refine (Finset.sum_eq_single_of_mem (unev Ts a) (Finset.mem_univ _) (fun b _ hb => ?_)).trans ?_
    · have : ¬ ev Ts b = a := fun e => hb (by rw [← e, unev_ev])
      simp [this]
    · simp only [ev_unev, ↓reduceIte, Finset.univ_unique, Finset.sum_singleton]
      simp
      intro h
      exact absurd rfl h
  · have hne : ∀ x, ¬(ev Ts x = a ∧ ev Ts x = b) := fun x ⟨h1, h2⟩ => hab (h1.symm.trans h2)
    simp [hab, Matrix.sum_apply, single_apply, hne]

end ACQuantum.QSys

end
