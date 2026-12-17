/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Crossing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Radii on compact subintervals of the restoring region -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Comparison

structure Radius (m : Model) (e : ℝ) where
  M : ℝ
  ne : e ≠ 0
  bound : 0 < M
  pos : ∀ r ∈ Icc 0 M, 0 < 1+e*r
  good : ∀ r ∈ Icc 0 M, 0 < m.h (1+e*r)

namespace Radius

variable {m : Model} {e r : ℝ} (d : Radius m e)

theorem positive (hr : r ∈ Ioc 0 d.M) : 0 < e * m.B (1+e*r) := by
  have ht := Ioc_subset_Icc_self hr
  rw [Model.B,add_sub_cancel_left,← mul_div_assoc]
  apply div_pos _ (d.pos _ ht)
  convert mul_pos (mul_pos (sq_pos_of_ne_zero d.ne) (sq_pos_of_pos (m.wp (1+e*r))))
    (mul_pos hr.1 (d.good _ ht)) using 1
  ring

def wing : Wing 0 where
  M := d.M
  A r := m.A (1+e*r)
  D r := m.D (1+e*r) * e
  B r := e * m.B (1+e*r)
  G r := m.G (1+e*r)
  Z r := m.A (1+e*r) * (m.D (1+e*r) * e) / (e * m.B (1+e*r))
  bound := d.bound
  atA := by simp [Model.A]
  atB := by simp [Model.B]
  atG := by simp [Model.G]
  dA := by
    intro r hr
    have h : HasDerivAt (fun t => 1+e*t) e r := by
      simpa only [mul_one] using! ((hasDerivAt_id' r).const_mul e).const_add 1
    exact (m.dA (d.pos _ hr)).comp r h
  dG := by
    intro r hr
    have h : HasDerivAt (fun t => 1+e*t) e r := by
      simpa only [mul_one] using! ((hasDerivAt_id' r).const_mul e).const_add 1
    rw [mul_comm]
    exact (m.dG (d.pos _ hr)).comp r h
  cD := fun _ hr => (((m.cD (d.pos _ hr)).comp (f := fun t => 1+e*t)
    (by fun_prop)).mul continuousAt_const).continuousWithinAt
  cB := fun _ hr => (continuousAt_const.mul ((m.cB (d.pos _ hr)).comp (f := fun t => 1+e*t)
    (by fun_prop))).continuousWithinAt
  positive := fun _ => d.positive
  coeff := by
    intro r hr
    rw [div_mul_cancel₀ _ (d.positive hr).ne',zero_add]

theorem coeff (hr : r ∈ Icc 0 d.M) : d.wing.k r = m.K (1+e*r) := by
  change (e*m.B (1+e*r))/(m.D (1+e*r)*e) = _
  rw [mul_comm (m.D _),mul_div_mul_left _ _ d.ne,m.K_eq (d.pos _ hr)]

end Radius

end InvariantBranch
end PositiveCycles
