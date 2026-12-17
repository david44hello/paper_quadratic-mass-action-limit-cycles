/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Definitions
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The power weight and the primitive of the damping term -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

variable {f : Field} {p q : Point} {x : ℝ}

theorem H_pos (f : Field) (hx : x ≠ 0) : 0 < H f x :=
  Real.rpow_pos_of_pos (abs_pos.mpr hx) _

theorem H_deriv (f : Field) (hx : x ≠ 0) :
    HasDerivAt (H f) ((-f.Q.yy-1)*H f x/x) x := by
  have ha : HasDerivAt (fun t : ℝ => |t|) (|x|/x) x := by
    rcases hx.lt_or_gt with h|h
    · rw [abs_of_neg h,neg_div,div_self hx]
      exact hasDerivAt_abs_neg h
    · rw [abs_of_pos h,div_self hx]
      exact hasDerivAt_abs_pos h
  have hn := (abs_pos.mpr hx).ne'
  convert! ha.rpow_const (p := -f.Q.yy-1) (Or.inl hn) using 1
  rw [Real.rpow_sub_one hn]
  unfold H
  field_simp

theorem R_deriv (f : Field) (x : ℝ) :
    HasDerivAt (R f) (2*f.Q.xy/(f.Q.yy-1)*x + f.Q.y/f.Q.yy) x := by
  have hd := hasDerivAt_id' x
  convert! ((((hd.pow 2).const_mul (f.Q.xy/(f.Q.yy-1))).add
    (hd.const_mul (f.Q.y/f.Q.yy))).sub_const ((1+2*f.Q.yy)/(1+f.Q.yy))) using 1
  norm_num
  ring

theorem primitive_deriv (h : Plane.Canonical f p q) (hx : x ≠ 0) :
    HasDerivAt (primitive f) (damp f x) x := by
  have h₀ := h.power.1
  have h₁ : f.Q.yy-1 ≠ 0 := sub_ne_zero.mpr h.power.2.ne
  have h₂ : 1+f.Q.yy ≠ 0 := by linarith
  convert! (H_deriv f hx).mul (R_deriv f x) using 1
  unfold R damp W2
  field_simp
  ring

theorem force_cont (f : Field) (hx : x ≠ 0) : ContinuousAt (force f) x := by
  have hc : Continuous (W4 f) := by unfold W4; fun_prop
  exact (hc.continuousAt.mul ((H_deriv f hx).continuousAt.pow 2)).div continuousAt_id hx

theorem damp_cont (f : Field) (hx : x ≠ 0) : ContinuousAt (damp f) x := by
  have hc : Continuous (W2 f) := by unfold W2; fun_prop
  exact (hc.continuousAt.mul (H_deriv f hx).continuousAt).div continuousAt_id hx

end Cherkas
end PositiveCycles
