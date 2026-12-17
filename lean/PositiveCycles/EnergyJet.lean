/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Focal
public import PositiveCycles.Examples.Derivatives
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Derivatives of homogeneous corrections to the squared radius -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Focal
open Examples Real

theorem cubic_deriv (a b c d x y u v : ℝ) :
    directional (cubic a b c d) x y u v =
      (3*a*x^2 + 2*b*x*y + c*y^2)*u + (b*x^2 + 2*c*x*y + 3*d*y^2)*v := by
  have hx := line_deriv x u
  have hy := line_deriv y v
  have h := ((((hx.pow 3).const_mul a).add (((hx.pow 2).const_mul b).mul hy)).add
    ((hx.const_mul c).mul (hy.pow 2))).add ((hy.pow 3).const_mul d)
  unfold directional cubic
  refine h.deriv.trans ?_
  norm_num
  ring

theorem quartic_deriv (A B C D E x y u v : ℝ) :
    directional (quartic A B C D E) x y u v =
      (4*A*x^3 + 3*B*x^2*y + 2*C*x*y^2 + D*y^3)*u +
        (B*x^3 + 2*C*x^2*y + 3*D*x*y^2 + 4*E*y^3)*v := by
  have hx := line_deriv x u
  have hy := line_deriv y v
  have h := (((((hx.pow 4).const_mul A).add (((hx.pow 3).const_mul B).mul hy)).add
    (((hx.pow 2).const_mul C).mul (hy.pow 2))).add ((hx.const_mul D).mul (hy.pow 3))).add
      ((hy.pow 4).const_mul E)
  unfold directional quartic
  refine h.deriv.trans ?_
  norm_num
  ring

end Focal
end PositiveCycles
