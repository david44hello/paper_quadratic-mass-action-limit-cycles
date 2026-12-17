/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Axis
public import PositiveCycles.Examples.Transport
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! # Affine transport without a constraint on either coordinate sign -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

open Charts Examples

def frame (L : Change) (w : Point) : Point ≃ₜ Point :=
  L.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft w)

variable (L : Change) (w : Point) (f : Field)

theorem frame_back (z : Point) : (frame L w).symm z = L.symm (z-w) := by
  apply (frame L w).injective
  rw [Homeomorph.apply_symm_apply]
  change z = w + L (L.symm (z-w))
  rw [LinearEquiv.apply_symm_apply,add_comm,sub_add_cancel]

theorem pulled (z : Point) : (pull L w 1 f).eval ((frame L w).symm z) = L.symm (f.eval z) := by
  have he : w + L ((frame L w).symm z) = z := (frame L w).apply_symm_apply z
  rw [pull_eval,he,one_smul]

theorem go_back : Carries (frame L w).symm f (pull L w 1 f) := by
  intro γ T h
  refine ⟨h.1,h.2.1.comp _,fun t => ?_,?_⟩
  · have hd := L.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((h.2.2.1 t).sub_const w)
    rw [Function.comp_apply,pulled]
    convert hd using 1
    · exact funext fun s => frame_back L w (γ s)
    · rfl
  · obtain ⟨u,v,hu⟩ := h.2.2.2
    exact ⟨u,v,(frame L w).symm.injective.ne hu⟩

theorem go_forward : Carries (frame L w) (pull L w 1 f) f := by
  intro γ T h
  refine ⟨h.1,h.2.1.comp _,fun t => ?_,?_⟩
  · have hd := L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (h.2.2.1 t)
    have he : L ((pull L w 1 f).eval (γ t)) = f.eval ((frame L w) (γ t)) := by
      rw [pull_eval,one_smul,LinearEquiv.apply_symm_apply]
      rfl
    rw [Function.comp_apply,← he]
    exact hd.const_add w
  · obtain ⟨u,v,hu⟩ := h.2.2.2
    exact ⟨u,v,(frame L w).injective.ne hu⟩

theorem pull_nest {p : Point} {S : Orbit} (h : S ∈ Nest f p) :
    (frame L w).symm '' S ∈ Nest (pull L w 1 f) ((frame L w).symm p) := by
  refine ⟨cycle_image (go_back L w f) (go_forward L w f) h.1,?_,inside_image _ h.2.2⟩
  rw [Equilibrium,pulled,show f.eval p = 0 from h.2.1,map_zero]

end Four
end PositiveCycles
