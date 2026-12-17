/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.Degree3
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Degree 4 of the focal energy and the exact rotation identity -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

open Piece

def K4 : ℝ := 1 / 5000000000000000000000000000000000000000000000000000

def H4 : Piece 4 :=
  plus (term 0 4 (2343749999999890625000000001250000000000000000000000098749999999997750000000000000000000000000000000000001 / 3125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (plus (term 1 3 (-1 / 5000000000000000000000000000000000000000000000000000))
    (plus (term 2 2 (52499999999999012499999999998750000000000000000000001 / 125000000000000000000000000000000000000000000000000))
    (term 3 1 (499999999999990000000000000000000000000000000000000001 / 5000000000000000000000000000000000000000000000000000))))

theorem cost4 : H4.cost ≤ 6000 := by
  norm_num [H4,plus,term,abs_of_pos,abs_of_neg]

theorem rotate4 (x y : ℝ) :
    H3.dir x y (P x y) (Q x y) + H4.dir x y (-y) x = K4*(R x y)^2 := by
  simp only [H3,H4,dir,plus,term,P,Q,song,R,K4]
  ring

end Charts.Small
end PositiveCycles
