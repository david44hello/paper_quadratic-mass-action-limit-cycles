/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Local.Degree1
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Degree 2 of the divergence correction and the exact rotation identity -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Local

open PositiveCycles.Charts.Small

open Small.Piece

def J2 : ℝ := 1 / 2500000000000000000000000000000000000000000000000000

def D2 : Piece 2 :=
  plus (term 0 2 (1718749999999903125000000001250000000000000000000000087499999999997750000000000000000000000000000000000001 / 3125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (term 1 1 (12499999999999749999999999999999999999999999999999999 / 2500000000000000000000000000000000000000000000000000))

theorem bound2 : D2.cost ≤ 1200 := by
  norm_num [D2,plus,term,abs_of_pos,abs_of_neg]

theorem cancel2 (x y : ℝ) :
    D1.dir x y (P x y) (Q x y) + D2.dir x y (-y) x = J2*(R x y)^1 := by
  simp only [D1,D2,dir,plus,term,P,Q,song,R,J2]
  ring

end Charts.Local
end PositiveCycles
