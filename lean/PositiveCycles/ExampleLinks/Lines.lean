/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ExampleLinks.Network
public import PositiveCycles.Examples.Multiplier
import Mathlib.Analysis.Calculus.MeanValue

/-! # A common conserved normal coordinate in deficient rank -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace ExampleLinks

open Examples

theorem confined_lines {N : Network} (ha : Admissible N)
    (h : ¬ ∃ a ∈ N, ∃ b ∈ N, cross (vector a) (vector b) ≠ 0) :
    ∃ v : Point, v ≠ 0 ∧ ∀ (γ : ℝ → Point) (s t : ℝ),
      (∀ u ∈ uIcc s t, HasDerivAt γ ((massAction N).eval (γ u)) u) →
      cross v (γ s) = cross v (γ t) := by
  obtain ⟨v,hv,hdir⟩ := normal_direction h
  refine ⟨v,hv,?_⟩
  intro γ s t hγ
  let F := fun u => cross v (γ u)
  have hd (u) (hu : u ∈ uIcc s t) : HasDerivAt F 0 u := by
    have hu' := dependent ha hdir (γ u)
    have he : HasDerivAt F (cross v ((massAction N).eval (γ u))) u :=
      ((vel_snd (hγ u hu)).const_mul v.1).sub ((vel_fst (hγ u hu)).const_mul v.2)
    rwa [hu'] at he
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le (f := F) (C := 0)
    (fun u hu => (hd u hu).differentiableAt)
    (fun u hu => by rw [(hd u hu).deriv,norm_zero])
    (convex_uIcc s t) right_mem_uIcc left_mem_uIcc
  simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero] using hb

end ExampleLinks
end PositiveCycles
