/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Outer.Cones
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict sign on sector 3 by homogeneous subdivision -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Outer

set_option maxHeartbeats 12000000 in
theorem sector3 : Good r3 r4 axis := by
  refine ab (ab (ac ?_ ?_) ?_) ?_
  all_goals
    intro a b c ha hb hc hp
    simp only [r3,r4,axis,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,test,gap,dx,dv,velocity,vertical,quartic,div,song]
    ring_nf
    rcases hp with hp|hp <;> positivity

end Charts.Outer
end PositiveCycles
