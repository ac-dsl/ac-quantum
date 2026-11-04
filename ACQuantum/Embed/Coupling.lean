/-
# Couplings of classical resources, in the quantum model

The quantum counterpart of `ACClassical.res_equiv_of_coupling`: two classical resources are equivalent
when a kernel from one's state to the other's commutes with their preparations and with every step
(from normalised states). Stated with the same `PMF` hypotheses, so that the tactics that compute them
(`fused_simp`, over `toPMF`) are the classical ones; proved by `equiv_of_homOn`, with `ι` of the kernels
as the state maps, and the steps and preparations read as kernels (`Reading`).
-/
import ACHelpers.Core.Unfold
import ACQuantum.Embed.Reading
import ACQuantum.Embed.Whisker

open CategoryTheory MonoidalCategory AC ACLang
open ACClassical (toPMF)

noncomputable section

namespace ACQuantum.QSys

variable {O : CIface QSys} {Ts Ts' : List (RegTy QSys)}

/-- A kernel on states of values, as a channel between the registers holding them. -/
def stateK (κ : Vals Ts → PMF (Vals Ts')) : (ctx (regs Ts) : QSys) ⟶ ctx (regs Ts') :=
  iota fun x => (κ (unev Ts x)).map (ev Ts')

theorem stepK_ev (h : CIface.Handler CIface.empty O Ts) (j : O.Port) (q : (O.iface.In j).carrier)
    (v : Vals Ts) :
    stepK h j (q, ev Ts v) = (toPMF (h j q v)).map fun a => (a.1, ev Ts a.2) := by
  simp [stepK]

/-- **A coupling up to a normaliser**: two classical resources are equivalent when the kernel `κ`
commutes with preparation and with every step taken from a state `ν` normalised. -/
theorem coupling (i : Eff (CIface.empty (C := QSys)) (Vals Ts))
    (h : CIface.Handler CIface.empty O Ts) (i' : Eff (CIface.empty (C := QSys)) (Vals Ts'))
    (h' : CIface.Handler CIface.empty O Ts') (ν : Vals Ts → PMF (Vals Ts))
    (κ : Vals Ts → PMF (Vals Ts'))
    (init_ν : (toPMF i).bind ν = toPMF i)
    (step_ν : ∀ j q v, (ν v).bind (fun w => (toPMF (h j q w)).bind fun p => (ν p.2).map (p.1, ·)) =
      (ν v).bind fun w => toPMF (h j q w))
    (init : (toPMF i).bind κ = toPMF i')
    (step : ∀ j q v, (ν v).bind (fun w => (toPMF (h j q w)).bind fun p => (κ p.2).map (p.1, ·)) =
      ((ν v).bind κ).bind fun w => toPMF (h' j q w)) :
    (h.res i).toConv ≈ (h'.res i').toConv :=
  equiv_of_homOn (Resource.toConv_toRes _) (Resource.toConv_toRes _)
    { I := stateK ν
      h := stateK κ
      init_I := by
        rw [res_init_eq, stateK, iota_comp]
        congr 1
        funext u
        rw [PMF.bind_map]
        simp only [Function.comp_def, unev_ev]
        rw [← PMF.map_bind, init_ν]
      step_I := fun j => by
        rw [res_step_eq, stateK, iota_comp_whiskerLeft, whiskerLeft_iota_comp, whiskerLeft_iota_comp]
        congr 1
        funext p
        obtain ⟨q, w⟩ := p
        obtain ⟨v, rfl⟩ : ∃ v, w = ev Ts v := ⟨unev Ts w, (ev_unev Ts w).symm⟩
        have := congrArg (PMF.map fun p => ((p.1, ev Ts p.2) : (O.iface.Out j ⊗ ctx (regs Ts) : QSys).carrier))
          (step_ν j q v)
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at this
        dsimp only
        simp only [unev_ev, PMF.bind_map, Function.comp_def]
        have e1 : ∀ u, whiskerK (stepK h j) (fun x => PMF.map (ev Ts) (ν (unev Ts x))) (q, ev Ts u) =
            (toPMF (h j q u)).bind fun a => PMF.map (fun x => (a.1, ev Ts x)) (ν a.2) := by
          intro u
          simp only [whiskerK]
          rw [stepK_ev h j q u, PMF.bind_map]
          simp [Function.comp_def, PMF.map_comp, unev_ev]
        simp only [e1, stepK_ev h j q]
        exact this
      init := by
        rw [res_init_eq, stateK, iota_comp, res_init_eq]
        congr 1
        funext u
        rw [PMF.bind_map]
        simp only [Function.comp_def, unev_ev]
        rw [← PMF.map_bind, init]
      step := fun j => by
        rw [res_step_eq, res_step_eq, stateK, stateK, iota_comp_whiskerLeft, iota_comp,
          whiskerLeft_iota_comp, whiskerLeft_iota_comp]
        congr 1
        funext p
        obtain ⟨q, w⟩ := p
        obtain ⟨v, rfl⟩ : ∃ v, w = ev Ts v := ⟨unev Ts w, (ev_unev Ts w).symm⟩
        have := congrArg (PMF.map fun p => ((p.1, ev Ts' p.2) : (O.iface.Out j ⊗ ctx (regs Ts') : QSys).carrier))
          (step j q v)
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at this
        dsimp only
        simp only [unev_ev, PMF.bind_map, Function.comp_def]
        have e1 : ∀ u, whiskerK (stepK h j) (fun x => PMF.map (ev Ts') (κ (unev Ts x))) (q, ev Ts u) =
            (toPMF (h j q u)).bind fun a => PMF.map (fun x => (a.1, ev Ts' x)) (κ a.2) := by
          intro u
          simp only [whiskerK]
          rw [stepK_ev h j q u, PMF.bind_map]
          simp [Function.comp_def, PMF.map_comp, unev_ev]
        simp only [e1]
        conv_rhs => rw [PMF.bind_bind]
        simp only [PMF.bind_map, Function.comp_def, stepK_ev h' j q]
        rw [PMF.bind_bind] at this
        exact this }

/-- **The quantum model reads its classical resources as kernels**: so a classical resource's
equivalence is proved by a coupling (`ACClassical.res_equiv_of_coupling`), with ac-classical's tactics. -/
instance : ACClassical.ClassicalKernels QSys := ⟨coupling⟩

end ACQuantum.QSys

end
