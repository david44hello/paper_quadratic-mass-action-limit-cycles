/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Contours
public import PositiveCycles.Coverage.Separation
public import PositiveCycles.Direct

/-! # Two nested contours and the positive four-cycle threshold

The field has one turn on both fixed contours, even after a small
perturbation. The outer contour adds no second enclosed equilibrium
to the original field.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

theorem nested_index {f : Field} {C D : Orbit}
    (hc : LimitCycle f C) (hd : LimitCycle f D) (he : Within C D) :
    ∃ p, Surrounds f C p ∧ Surrounds f D p ∧
      (∀ q, Equilibrium f q → Inside D q → q = p) ∧
      ∃ γ η T S, Oriented f C p γ T ∧ Oriented f D p η S ∧
        ∀ᶠ g in 𝓝 f, OneTurn (fun t => Slices.plane (g.eval (γ t))) T ∧
          OneTurn (fun t => Slices.plane (g.eval (η t))) S := by
  obtain ⟨p,hp,hq,hu⟩ := same_nest hc.1 hd.1 (fun z hz => he (Or.inr hz))
  obtain ⟨γ,T,hγ⟩ := oriented_contour hc.1 hp
  obtain ⟨η,S,hη⟩ := oriented_contour hd.1 hq
  exact ⟨p,hp,hq,fun q h₁ h₂ => hu q ⟨h₁,h₂⟩,γ,η,T,S,hγ,hη,
    (contour_index hγ).2.and (contour_index hη).2⟩

theorem threshold_yes
    (h : ∃ (N : Examples.Network) (p : Point), Examples.Admissible N ∧
      AtLeast 4 (PositiveNest (Examples.massAction N) p)) : 4 ≤ S₂ :=
  threshold_B_direct.mpr h

end Coverage
end PositiveCycles
