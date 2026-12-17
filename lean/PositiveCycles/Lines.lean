/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Inputs
public import PositiveCycles.Algebra
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # The two straight branches of the isocline through two equilibria -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

def axis (h c x : ℝ) : Point := (x, h*x+c)
def offset (h c : ℝ) : Line := ⟨-h, 1, -c⟩

@[simp] theorem offset_axis (h c x : ℝ) : (offset h c).eval (axis h c x) = 0 := by
  simp only [offset, Line.eval, Line.linear, axis]
  ring

theorem offset_eq (h c : ℝ) (z : Point) : (offset h c).eval z = 0 ↔ z = axis h c z.1 := by
  simp only [offset, Line.eval, Line.linear, axis, Prod.ext_iff, true_and]
  constructor <;> intro he <;> linarith

def second (f : Field) (h c : ℝ) : Line :=
  let A := f.P.top (1,h)
  let B := f.Q.top (1,h)
  ⟨A * (f.Q.xy + h*f.Q.yy) - B * (f.P.xy + h*f.P.yy),
   A * f.Q.yy - B * f.P.yy,
   A * (f.Q.y + c*f.Q.yy) - B * (f.P.y + c*f.P.yy)⟩

structure Chord (f : Field) (a b h c : ℝ) : Prop where
  ordered : a < b
  left : Equilibrium f (axis h c a)
  right : Equilibrium f (axis h c b)

namespace Chord
variable {f : Field} {a b h c : ℝ} (H : Chord f a b h c)

include H

theorem first_component (t : ℝ) :
    f.P.eval (axis h c t) = f.P.top (1,h) * (t-a) * (t-b) :=
  Quad.chord H.ordered (congrArg Prod.fst H.left) (congrArg Prod.fst H.right) t

theorem second_component (t : ℝ) :
    f.Q.eval (axis h c t) = f.Q.top (1,h) * (t-a) * (t-b) :=
  Quad.chord H.ordered (congrArg Prod.snd H.left) (congrArg Prod.snd H.right) t

theorem factor (z : Point) :
    f.P.top (1,h) * f.Q.eval z - f.Q.top (1,h) * f.P.eval z =
      (offset h c).eval z * (second f h c).eval z := by
  rw [f.Q.transverse h c z, f.P.transverse h c z]
  have hp := H.first_component z.1
  have hq := H.second_component z.1
  unfold axis at hp hq
  rw [hp, hq]
  simp only [Quad.remainder, offset, second, Line.eval, Line.linear]
  ring

theorem jacobian_axis (x : ℝ) :
    f.det (axis h c x) = (2*x-a-b) * (second f h c).eval (axis h c x) := by
  have hp := Quad.chord_slope (p := f.P) (h := h) (c := c) H.ordered
    (congrArg Prod.fst H.left) (congrArg Prod.fst H.right) x
  have hq := Quad.chord_slope (p := f.Q) (h := h) (c := c) H.ordered
    (congrArg Prod.snd H.left) (congrArg Prod.snd H.right) x
  have he : (second f h c).eval (axis h c x) =
      f.P.top (1,h)*f.Q.dy (axis h c x) - f.Q.top (1,h)*f.P.dy (axis h c x) := by
    simp only [second, Line.eval, Line.linear, Quad.dy, axis]
    ring
  rw [he, Field.det]
  unfold axis
  linear_combination f.Q.dy (x,h*x+c) * hp - f.P.dy (x,h*x+c) * hq

theorem separates (hp : 0 < f.det (axis h c a)) (hq : 0 < f.det (axis h c b)) :
    (second f h c).eval (axis h c a) < 0 ∧ 0 < (second f h c).eval (axis h c b) := by
  rw [H.jacobian_axis] at hp hq
  constructor
  · exact neg_of_mul_pos_right hp (by linarith [H.ordered])
  · exact pos_of_mul_pos_right hq (by linarith [H.ordered])

end Chord

theorem factor_dx (f : Field) (h c : ℝ) (z : Point) :
    f.P.top (1,h) * f.Q.dx z - f.Q.top (1,h) * f.P.dx z =
    -h * (second f h c).eval z + (offset h c).eval z * (second f h c).a +
      (f.P.top (1,h) * (f.Q.x + h*f.Q.y + c*f.Q.xy + 2*h*c*f.Q.yy) -
       f.Q.top (1,h) * (f.P.x + h*f.P.y + c*f.P.xy + 2*h*c*f.P.yy)) := by
  simp only [second, offset, Line.eval, Line.linear, Quad.dx, Quad.top]
  ring

theorem factor_dy (f : Field) (h c : ℝ) (z : Point) :
    f.P.top (1,h) * f.Q.dy z - f.Q.top (1,h) * f.P.dy z =
    (second f h c).eval z + (offset h c).eval z * (second f h c).b := by
  simp only [second, offset, Line.eval, Line.linear, Quad.dy]
  ring

theorem Chord.jacobian_second {f : Field} {a b h c : ℝ} (H : Chord f a b h c)
    {z : Point} (hz : (second f h c).eval z = 0) :
    f.P.top (1,h) * f.det z =
    -(offset h c).eval z * f.P.slope z (-(second f h c).b, (second f h c).a) := by
  have hp := Quad.chord_slope (p := f.P) (h := h) (c := c) H.ordered
    (congrArg Prod.fst H.left) (congrArg Prod.fst H.right) 0
  have hq := Quad.chord_slope (p := f.Q) (h := h) (c := c) H.ordered
    (congrArg Prod.snd H.left) (congrArg Prod.snd H.right) 0
  have hdx := factor_dx f h c z
  have hdy := factor_dy f h c z
  rw [hz] at hdx hdy
  have hx : f.P.top (1,h) * f.Q.dx z - f.Q.top (1,h) * f.P.dx z =
      (offset h c).eval z * (second f h c).a := by
    simp only [Quad.dx, Quad.dy] at hp hq
    linear_combination hdx + f.P.top (1,h)*hq - f.Q.top (1,h)*hp
  simp only [Quad.slope, Field.det]
  linear_combination f.P.dx z * hdy - f.P.dy z * hx

end PositiveCycles
