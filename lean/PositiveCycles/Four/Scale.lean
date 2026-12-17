/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Band
public import PositiveCycles.Lienard.Interface
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # The signed radial scale and its primitive on an open interval -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

open Real

def primitive (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ u in a..x, f u

theorem primitive_deriv {l r a x : ℝ} {f : ℝ → ℝ} (ha : a ∈ Ioo l r)
    (hc : ContinuousOn f (Ioo l r)) (hx : x ∈ Ioo l r) :
    HasDerivAt (primitive a f) (f x) x := by
  have hi := (hc.mono (ordConnected_Ioo.uIcc_subset ha hx)).intervalIntegrable
    (μ := MeasureTheory.volume)
  exact intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hc.continuousAt (isOpen_Ioo.mem_nhds hx))

theorem primitive_smooth {l r a : ℝ} {f : ℝ → ℝ} (ha : a ∈ Ioo l r)
    (hc : ContinuousOn f (Ioo l r)) : ContDiffOn ℝ 1 (primitive a f) (Ioo l r) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  refine ⟨fun x hx => (primitive_deriv ha hc hx).differentiableAt.differentiableWithinAt,?_⟩
  exact hc.congr fun x hx => (primitive_deriv ha hc hx).hasDerivWithinAt.derivWithin
    (isOpen_Ioo.uniqueDiffOn x hx)

namespace Form

variable (m : Form) (p : Point)

def kernel (u : ℝ) := -m.J u / m.B u
def σ := primitive (slope p) m.kernel
def L (u : ℝ) := p.1 * exp (m.σ p u)
def rate (u : ℝ) := m.B u * m.L p u
def den (u : ℝ) := (m.B u)^2 * m.L p u
def F (u : ℝ) := m.A u / m.rate p u
def g (u : ℝ) := m.D u / m.den p u

theorem scale_base : m.L p (slope p) = p.1 := by simp [L,σ,primitive]

end Form

namespace Band

variable {m : Form} {p : Point} {l r u : ℝ}

theorem continuous_kernel (h : Band m p l r) : ContinuousOn m.kernel (Ioo l r) := by
  unfold Form.kernel
  apply ContinuousOn.div _ _ h.regular
  · unfold Form.J; fun_prop
  · unfold Form.B Form.J; fun_prop

theorem scale_ne (h : Band m p l r) (x : ℝ) : m.L p x ≠ 0 :=
  mul_ne_zero h.off (exp_pos _).ne'

theorem rate_ne (h : Band m p l r) (hu : u ∈ Ioo l r) : m.rate p u ≠ 0 :=
  mul_ne_zero (h.regular _ hu) (h.scale_ne _)

theorem den_ne (h : Band m p l r) (hu : u ∈ Ioo l r) : m.den p u ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (h.regular _ hu)) (h.scale_ne _)

theorem deriv_scale (h : Band m p l r) (hu : u ∈ Ioo l r) :
    HasDerivAt (m.L p) (m.L p u * m.kernel u) u := by
  have hd := primitive_deriv h.mem h.continuous_kernel hu
  simpa only [Form.L,Form.σ,mul_assoc] using! hd.exp.const_mul p.1

theorem scale_smooth (h : Band m p l r) : ContDiffOn ℝ 1 (m.L p) (Ioo l r) :=
  contDiffOn_const.mul (primitive_smooth h.mem h.continuous_kernel).exp

end Band

end Four
end PositiveCycles
