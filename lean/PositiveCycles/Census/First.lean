/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Count

/-! # Exact census subtotals for supports 1 to 5 -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem sum0123 : subtotal ⟨0,1,2,3⟩ = ⟨0,185,87,0⟩ := by
  decide +kernel

theorem sum0124 : subtotal ⟨0,1,2,4⟩ = ⟨4,288,41,0⟩ := by
  decide +kernel

theorem sum0125 : subtotal ⟨0,1,2,5⟩ = ⟨0,127,0,0⟩ := by
  decide +kernel

theorem sum0134 : subtotal ⟨0,1,3,4⟩ = ⟨0,279,77,0⟩ := by
  decide +kernel

theorem sum0135 : subtotal ⟨0,1,3,5⟩ = ⟨0,275,45,0⟩ := by
  decide +kernel

end Census
end PositiveCycles
