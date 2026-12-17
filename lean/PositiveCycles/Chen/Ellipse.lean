/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Outer
public import PositiveCycles.Chen.Estimates
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A small ellipse pointing outwards at the second focus -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

namespace Ellipse

def energy (z : Point) := far.energy z.1 z.2
def a (x y : ℝ) := 2*far.b*x + far.a*y
def b (x y : ℝ) := far.a*x + 2*y
def change (x y : ℝ) := a x y*far.P x y + b x y*far.Q x y

theorem ce : Continuous energy := by unfold energy Shape.energy; fun_prop

theorem motion {γ : ℝ → Point} (hd : HasDerivAt γ (far.field.eval (γ 0)) 0) :
    HasDerivAt (energy ∘ γ) (change (γ 0).1 (γ 0).2) 0 := by
  rw [Shape.eval] at hd
  have hx := vel_fst hd
  have hy := vel_snd hd
  convert! ((((hx.pow 2).const_mul far.b).add ((hx.const_mul far.a).mul hy)).add
    (hy.pow 2)) using 1
  simp only [change,a,b]
  norm_num
  ring

theorem expansion (z : Point) : change z.1 z.2 = far.a*energy z +
    (a z.1 z.2*Energy.p z.1 z.2 + b z.1 z.2*Energy.q z.1 z.2) := by
  unfold change energy Shape.energy a b Shape.P Shape.Q Energy.p Energy.q
  ring

theorem circle {z : Point} (he : energy z = (1/10000)^2) :
    0 < change z.1 z.2 := by
  let r := Real.sqrt (Energy.r2 z)
  have hp : 0 ≤ r := Real.sqrt_nonneg _
  have hr : r^2 = Energy.r2 z := Real.sq_sqrt (Energy.positive z)
  have hl : Energy.r2 z / 2 ≤ energy z := far.lower _ _
  have hs : r ≤ 1/1000 := (sq_le_sq₀ hp (by norm_num)).mp (by linarith)
  obtain ⟨hx,hy⟩ := Energy.coord hp hr
  obtain ⟨h₁,h₂⟩ := Energy.nonlinear hx hy
  have ha : |far.a| ≤ 1 := (abs_of_pos far.ha).trans_le (far.hac.trans Shape.c_bounds.2.le)
  have hA : |a z.1 z.2| ≤ 5*r := by
    refine (Bounds.add (Bounds.mul (show |2*far.b| ≤ 4 by norm_num [far]) hx)
      (Bounds.mul ha hy)).trans_eq ?_
    ring
  have hB : |b z.1 z.2| ≤ 3*r := by
    refine (Bounds.add (Bounds.mul ha hx) (Bounds.mul (show |(2:ℝ)| ≤ 2 by norm_num) hy)).trans_eq ?_
    ring
  have hb := (abs_le.mp (Bounds.add (Bounds.mul hA h₁) (Bounds.mul hB h₂))).1
  have ht : 1/2 < far.a := by norm_num [far,c,u,v]
  rw [expansion]
  linarith only [mul_lt_mul_of_pos_right ht (show 0 < energy z by rw [he]; norm_num),
    hb,hl,hr,mul_le_mul_of_nonneg_right hs (sq_nonneg r),sq_nonneg r]

end Ellipse

end Charts.Chen
end PositiveCycles
