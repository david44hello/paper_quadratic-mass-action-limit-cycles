/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.First
public import PositiveCycles.Census.Second
public import PositiveCycles.Census.Third

/-! # All supports combined, with no unclassified entries -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

theorem evaluated : total = ⟨33,5030,834,0⟩ := by
  simp only [total,supports,sumList,sum0123,sum0124,sum0125,sum0134,sum0135,
    sum0145,sum0234,sum0235,sum0245,sum0345,sum1234,sum1235,sum1245,sum1345,sum2345]
  rfl

end Census
end PositiveCycles
