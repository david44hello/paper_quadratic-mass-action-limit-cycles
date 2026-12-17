/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Normalization
public import PositiveCycles.Centers
public import PositiveCycles.Examples.Scaled
import Mathlib.Tactic.Ring

/-! # Matching the focal calculation to the local energy

At parameter zero the energy derivative has the normalized radial
term of degree four and the full remainder of degree five. Both
vanishing branches of the normalized coefficient give centers.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Examples

def energy₀ (u v : ℝ) := Examples.energy u v - Examples.μ/2*(u^2-u*v)

private theorem direction₀ (u v a b : ℝ) :
    directional energy₀ u v a b =
      energyU u v*a + energyV u v*b - μ/2*(2*u*a - (a*v + u*b)) := by
  have hu := line_deriv u a
  have hv := line_deriv v b
  have hd := (energy_motion hu hv).sub (((hu.pow 2).sub (hu.mul hv)).const_mul (μ/2))
  simpa [directional,energy₀] using! hd.deriv

theorem energy_match (u v : ℝ) :
    Examples.directional energy₀ u v (Focal.localZero (u,v)).1 (Focal.localZero (u,v)).2 =
      2*(Real.sqrt 2*(9*Real.sqrt 2)/(3/2))*(Examples.rSq u v)^2 +
        Examples.fourthU u v*v^2 + Examples.fourthV u v*Examples.quadraticV u v := by
  rw [direction₀,Focal.cubic_rate.2.1]
  simp only [Focal.localZero, du, energyU,energyV,rSq,fourthU,fourthV,quadraticV]
  ring

theorem centers {α β : ℝ} (hz : Focal.Radial α β 0) : Focal.Center (Focal.system α β) :=
  Focal.center_branches α β ((Focal.zero_branches α β).mp hz)

end Coverage
end PositiveCycles
