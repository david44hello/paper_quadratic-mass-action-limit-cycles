/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.Piece
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The exact Songling coefficients and the leading quadratic energy -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

def P (x y : ℝ) := -10*x^2 + song.c*x*y + y^2
def Q (x y : ℝ) := x^2 - song.M*x*y
def R (x y : ℝ) := x^2 + y^2
def ε : ℝ := 1/10^200

theorem field (x y : ℝ) : song.field.eval (x,y) = (-y+P x y-ε*x,x+Q x y) := by
  ext <;> simp only [Data.field,Field.eval,Quad.eval,P,Q,song,ε] <;> ring

theorem eps_pos : 0 < ε := by norm_num [ε]

open Piece

def H2 : Piece 2 := plus (term 2 0 1) (term 0 2 1)

theorem quadratic (x y u v : ℝ) : H2.dir x y u v = 2*x*u+2*y*v := by
  norm_num [H2,dir,plus,term]

theorem rotate2 (x y : ℝ) : H2.dir x y (-y) x = 0 := by rw [quadratic]; ring

end Charts.Small
end PositiveCycles
