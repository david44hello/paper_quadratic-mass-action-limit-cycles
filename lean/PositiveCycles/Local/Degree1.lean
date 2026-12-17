/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The first term of a correction to the Songling divergence -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Local

open PositiveCycles.Charts.Small

open Small.Piece

def D1 : Piece 1 := plus (term 1 0 song.c) (term 0 1 (20+song.M))

theorem bound1 : D1.cost ≤ 51 := by norm_num [D1,term,plus,song]

theorem cancel1 (x y : ℝ) :
    song.field.trace (x,y) + D1.dir x y (-y) x = -ε := by
  simp only [D1,term,plus,dir,Field.trace,Data.field,Quad.dx,Quad.dy,song,ε]
  ring

end Charts.Local
end PositiveCycles
