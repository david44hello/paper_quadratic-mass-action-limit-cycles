/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Origin.High
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sign on the first cone above the horizontal axis -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Origin

open PositiveCycles.Charts.Small

set_option maxHeartbeats 18000000 in
theorem east_first : Cone high (east+upE+upE) upE axis := by
    intro a b c ha hb hc
    simp only [east,upE,axis,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,high,B6,B7,B8,B9,B10]
    ring_nf
    positivity

end Charts.Origin
end PositiveCycles
