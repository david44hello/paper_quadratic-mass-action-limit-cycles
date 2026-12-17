/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Third
public import PositiveCycles.Chen.Fourth
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Transport of the four isolated images to the original field -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

def inversion : Point ≃ₜ Point where
  toFun z := -z
  invFun z := -z
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

theorem near_out : Carries inversion near.field (reverseField model.field) := by
  intro γ T h
  refine ⟨h.1,h.2.1.comp _,fun t => ?_,?_⟩
  · rw [reverse_eval]
    have hd := (h.2.2.1 t).neg
    rw [near_eval] at hd
    exact hd
  · obtain ⟨s,t,hst⟩ := h.2.2.2
    exact ⟨s,t,inversion.injective.ne hst⟩

theorem near_in : Carries inversion.symm (reverseField model.field) near.field := by
  intro γ T h
  refine ⟨h.1,h.2.1.comp _,fun t => ?_,?_⟩
  · have hd := (h.2.2.1 t).neg
    rw [reverse_eval,neg_neg] at hd
    change HasDerivAt _ (near.field.eval (-(γ t))) t
    rw [near_eval,neg_neg]
    exact hd
  · obtain ⟨s,t,hst⟩ := h.2.2.2
    exact ⟨s,t,inversion.symm.injective.ne hst⟩

theorem far_out : Carries shift far.field model.field := by
  intro γ T h
  refine ⟨h.1,h.2.1.comp _,fun t => ?_,?_⟩
  · have hd := (h.2.2.1 t).const_add ((0,1) : Point)
    rw [far_eval] at hd
    exact hd
  · obtain ⟨s,t,hst⟩ := h.2.2.2
    exact ⟨s,t,shift.injective.ne hst⟩

theorem far_in : Carries shift.symm model.field far.field := by
  intro γ T h
  refine ⟨h.1,h.2.1.comp _,fun t => ?_,?_⟩
  · rw [far_eval,Function.comp_apply,shift.apply_symm_apply]
    exact (h.2.2.1 t).const_add (-((0,1) : Point))
  · obtain ⟨s,t,hst⟩ := h.2.2.2
    exact ⟨s,t,shift.symm.injective.ne hst⟩

theorem model_k : model.k = 1/3 := by norm_num [Data.k,model,chen]

theorem near_nest {D : Orbit} {y : ℝ} (h : Marked D y) (hl : -(1/3) < y) (hu : y < 0) :
    inversion '' D ∈ Nest model.field 0 := by
  apply small_section member (limit_reverse.mp (cycle_image near_out near_in h.1))
    (neg_pos.mpr hu) (by rw [model_k]; linarith)
  exact ⟨(0,y),h.2.1,by change -((0,y):Point) = _; simp⟩

theorem upper_one : (Nest model.field (0,1)).Nonempty := by
  obtain ⟨D,hD,y,hy,he⟩ := fourth
  have hs := cycle_image far_out far_in hD
  refine ⟨_,large_section member hs (y := 1+y) (by rw [model_k]; linarith [hy.1])
    (by linarith [hy.2]) ?_⟩
  exact ⟨(0,y),he,by change ((0,1):Point) + (0,y) = _; simp [Prod.mk_add_mk]⟩

end Charts.Chen
end PositiveCycles
