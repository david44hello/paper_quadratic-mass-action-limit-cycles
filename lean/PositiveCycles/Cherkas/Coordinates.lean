/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Clock
public import PositiveCycles.Cherkas.Calculus
public import PositiveCycles.Examples.Multiplier
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The velocity coordinate after the time change -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

open Examples

def chart (f : Field) (z : Point) := (z.1,H f z.1*(1+z.1*z.2))

variable {f : Field} {p q : Point}

theorem chart_injective {z w : Point} (hz : z.1 ≠ 0) (he : chart f z = chart f w) : z = w := by
  have hx := congrArg Prod.fst he
  change z.1 = w.1 at hx
  have hy : H f z.1*(1+z.1*z.2) = H f w.1*(1+w.1*w.2) := congrArg Prod.snd he
  rw [← hx] at hy
  exact Prod.ext hx (mul_left_cancel₀ hz
    (add_left_cancel (mul_left_cancel₀ (H_pos f hz).ne' hy)))

theorem velocity_eq (f : Field) {x : ℝ} (y : ℝ) (hx : x ≠ 0) :
    ((-f.Q.yy-1)*H f x/x)*(H f x*(1+x*y))*(1+x*y) +
      H f x*(H f x*(1+x*y)*y + x*(H f x*f.Q.eval (x,y))) =
      -force f x - damp f x*(H f x*(1+x*y)) := by
  simp only [force,damp,W4,W2,Quad.eval]
  field_simp
  ring

theorem after_change {x y : ℝ → ℝ} {t : ℝ} (hn : x t ≠ 0)
    (hx : HasDerivAt x (H f (x t)*(1+x t*y t)) t)
    (hy : HasDerivAt y (H f (x t)*f.Q.eval (x t,y t)) t) :
    HasDerivAt (fun u => H f (x u)*(1+x u*y u))
      (-force f (x t) - damp f (x t)*(H f (x t)*(1+x t*y t))) t := by
  rw [← velocity_eq f (y t) hn]
  exact ((H_deriv f hn).comp t hx).mul ((hx.mul hy).const_add 1)

end Cherkas
end PositiveCycles
