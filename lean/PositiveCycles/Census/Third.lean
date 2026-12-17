/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Count

/-! # Exact census subtotals for supports 11 to 15 -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem sum1234 : subtotal ⟨1,2,3,4⟩ = ⟨13,711,123,0⟩ := by
  decide +kernel

theorem sum1235 : subtotal ⟨1,2,3,5⟩ = ⟨6,399,77,0⟩ := by
  decide +kernel

theorem sum1245 : subtotal ⟨1,2,4,5⟩ = ⟨6,180,43,0⟩ := by
  decide +kernel

theorem sum1345 : subtotal ⟨1,3,4,5⟩ = ⟨0,549,43,0⟩ := by
  decide +kernel

theorem sum2345 : subtotal ⟨2,3,4,5⟩ = ⟨0,605,80,0⟩ := by
  decide +kernel

end Census
end PositiveCycles
