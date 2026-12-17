/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.Quadratic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Degree 3 of the focal energy and the exact rotation identity -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

open Piece

def H3 : Piece 3 :=
  plus (term 0 3 (54999999999998875000000000000000000000000000000000001 / 1875000000000000000000000000000000000000000000000000))
    (plus (term 2 1 20)
    (term 3 0 (59999999999999 / 15000000000000)))

theorem cost3 : H3.cost ≤ 200 := by
  norm_num [H3,plus,term,abs_of_pos,abs_of_neg]

theorem rotate3 (x y : ℝ) :
    H2.dir x y (P x y) (Q x y) + H3.dir x y (-y) x = 0 := by
  simp only [H2,H3,dir,plus,term,P,Q,song]
  ring

end Charts.Small
end PositiveCycles
