/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coprime.Definitions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The period mean is an equilibrium for an affine field -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coprime

open MeasureTheory Examples

variable {f g : Field} {γ : ℝ → Point} {T : ℝ} {S : Orbit}

theorem integrated (q : Quad) (ha : q.xx = 0 ∧ q.xy = 0 ∧ q.yy = 0)
    (hc : Continuous γ) (ht : 0 < T) :
    (∫ t in (0:ℝ)..T, q.eval (γ t)) = T * q.eval (mean γ T) := by
  have hx : Continuous (fun t => q.x * (γ t).1) := continuous_const.mul hc.fst
  have hy : Continuous (fun t => q.y * (γ t).2) := continuous_const.mul hc.snd
  have hc' : Continuous (fun t => q.c + q.x * (γ t).1) := continuous_const.add hx
  simp only [Quad.eval,ha.1,ha.2.1,ha.2.2,zero_mul,add_zero,mean]
  rw [intervalIntegral.integral_add (hc'.intervalIntegrable _ _) (hy.intervalIntegrable _ _),
    intervalIntegral.integral_add intervalIntegrable_const (hx.intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,sub_zero,smul_eq_mul]
  field_simp

theorem average (ha : Affine f) (h : PeriodicSolution f γ T) :
    Equilibrium f (mean γ T) := by
  have he : γ T = γ 0 := by simpa using h.2.1 0
  have zero (q : Quad) (hq : q.xx = 0 ∧ q.xy = 0 ∧ q.yy = 0)
      (u : ℝ → ℝ) (hd : ∀ t, HasDerivAt u (q.eval (γ t)) t) (hu : u T = u 0) :
      q.eval (mean γ T) = 0 := by
    have hc : Continuous (fun t => q.eval (γ t)) := by
      have := h.continuous
      unfold Quad.eval
      fun_prop
    have hi := integrated q hq h.continuous h.1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := u) (fun t _ => hd t)
      (hc.intervalIntegrable _ _),hu,sub_self] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left h.1.ne'
  exact Prod.ext (zero f.P ha.1 (fun t => (γ t).1) (fun t => vel_fst (h.2.2.1 t))
      (congrArg Prod.fst he))
    (zero f.Q ha.2 (fun t => (γ t).2) (fun t => vel_snd (h.2.2.1 t))
      (congrArg Prod.snd he))

end Coprime
end PositiveCycles
