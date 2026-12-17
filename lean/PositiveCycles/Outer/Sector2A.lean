/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Outer.Cones
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Upper left sector, first part -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Outer

set_option maxHeartbeats 1600000 in
theorem sector2a : Good (r2+r3) r3 axis := by
  intro a b c ha hb hc hp
  simp only [r2,r3,axis,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,test,gap,dx,dv,velocity,vertical,quartic,div,song]
  ring_nf
  rcases hp with hp|hp <;> positivity

end Charts.Outer
end PositiveCycles
