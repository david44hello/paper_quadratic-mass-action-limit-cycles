/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Family
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! # A single linear equation for an affine three-space of log fluxes -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

abbrev Flux := Fin 4 → ℝ
abbrev Params := ℝ × Point

theorem quotient_functional (A : Params →ₗ[ℝ] Flux) (hi : Function.Injective A) :
    ∃ L : Flux →L[ℝ] ℝ, ∀ w, L w = 0 ↔ ∃ a, A a = w := by
  have hd : Module.finrank ℝ Params = 3 := by simp [Params,Point,Module.finrank_prod]
  have he : Module.finrank ℝ Flux = 4 := by simp [Flux]
  have hn : ¬ Function.Surjective A := by
    intro hs
    have h := LinearMap.finrank_le_finrank_of_surjective hs
    rw [he,hd] at h
    exact (by decide : ¬ (4:ℕ) ≤ 3) h
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨v,hv⟩ := hn
  let E : (Params × ℝ) →ₗ[ℝ] Flux :=
    { toFun := fun p => A p.1 + p.2 • v
      map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul]; abel
      map_smul' := by
        intro c p
        simp [smul_add,smul_smul] }
  have hinj : Function.Injective E := by
    intro p q hpq
    have h : A (p.1-q.1) = (q.2-p.2) • v := by
      rw [map_sub,sub_smul,sub_eq_sub_iff_add_eq_add]
      rw [add_comm (q.2 • v)]
      exact hpq
    have h₂ : p.2 = q.2 := by
      by_contra hne
      have h₀ := sub_ne_zero.mpr (Ne.symm hne)
      exact hv ((q.2-p.2)⁻¹ • (p.1-q.1)) (by rw [map_smul,h,inv_smul_smul₀ h₀])
    rw [h₂,sub_self,zero_smul,← map_zero A] at h
    exact Prod.ext (sub_eq_zero.mp (hi h)) h₂
  have heq : Module.finrank ℝ (Params × ℝ) = Module.finrank ℝ Flux := by
    rw [Module.finrank_prod,hd,he]
    simp
  have hb := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj
  let F := LinearEquiv.ofBijective E ⟨hinj,hb⟩
  let L := ((LinearMap.snd ℝ Params ℝ).comp F.symm.toLinearMap).toContinuousLinearMap
  refine ⟨L,fun w => ?_⟩
  change (F.symm w).2 = 0 ↔ _
  constructor
  · intro h
    have hw : A (F.symm w).1 + (F.symm w).2 • v = w := F.apply_symm_apply w
    exact ⟨(F.symm w).1,by simpa only [h,zero_smul,add_zero] using hw⟩
  rintro ⟨p,rfl⟩
  have hw : A p = F (p,0) := by
    change A p = A p + (0:ℝ) • v
    simp
  rw [hw,F.symm_apply_apply]

end Census
end PositiveCycles
