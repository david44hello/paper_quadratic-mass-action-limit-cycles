/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Count

/-! # Exact census subtotals for supports 6 to 10 -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem sum0145 : subtotal ⟨0,1,4,5⟩ = ⟨4,162,33,0⟩ := by
  decide +kernel

theorem sum0234 : subtotal ⟨0,2,3,4⟩ = ⟨0,485,96,0⟩ := by
  decide +kernel

theorem sum0235 : subtotal ⟨0,2,3,5⟩ = ⟨0,220,56,0⟩ := by
  decide +kernel

theorem sum0245 : subtotal ⟨0,2,4,5⟩ = ⟨0,107,2,0⟩ := by
  decide +kernel

theorem sum0345 : subtotal ⟨0,3,4,5⟩ = ⟨0,458,31,0⟩ := by
  decide +kernel

end Census
end PositiveCycles
