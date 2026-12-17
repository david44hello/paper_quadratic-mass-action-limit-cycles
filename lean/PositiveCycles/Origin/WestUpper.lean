/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Origin.High
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The upper sector to the left of the vertical axis -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Origin

open PositiveCycles.Charts.Small

set_option maxHeartbeats 48000000 in
theorem west_upper_1 : Cone high (west+upW) upW axis := by
  refine ab ?_ ?_
  all_goals
    intro a b c ha hb hc
    simp only [west,upW,axis,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,high,B6,B7,B8,B9,B10]
    ring_nf
    positivity

set_option maxHeartbeats 48000000 in
theorem west_upper_2 : Cone high west (west+upW) axis := by
  refine ac (ac ?_ ?_) ?_
  all_goals
    intro a b c ha hb hc
    simp only [west,upW,axis,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,high,B6,B7,B8,B9,B10]
    ring_nf
    positivity

theorem west_upper : Cone high west upW axis :=
  ab west_upper_1 west_upper_2

end Charts.Origin
end PositiveCycles
