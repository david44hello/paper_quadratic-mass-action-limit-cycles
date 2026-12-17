/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Origin.High
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The lower sector on the right -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Origin

open PositiveCycles.Charts.Small

set_option maxHeartbeats 48000000 in
theorem east_lower : Cone high east down axis := by
  refine ab (ab (ab ?_ ?_) ?_) ?_
  all_goals
    intro a b c ha hb hc
    simp only [east,down,axis,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,high,B6,B7,B8,B9,B10]
    ring_nf
    positivity

end Charts.Origin
end PositiveCycles
