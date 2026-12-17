/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Motion
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # An exponential weight tests each cubic comparison along periodic orbits -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

open Real

namespace Form

variable (m : Form) (p : Point) (c : ℝ)

def G := primitive (slope p) (m.g p)
def drift (u : ℝ) := m.F p u - 1 - c*m.G p u

def vertical (c w : ℝ) := exp (-c*w) * (exp w - 1)
def energy (z : Point) :=
  exp (-c*m.height p z) * m.G p (slope z) + primitive 0 (vertical c) (m.height p z)

def denergy (z v : Point) :=
  exp (-c*m.height p z) * (m.g p (slope z) * dslope z v +
    (exp (m.height p z) - 1 - c*m.G p (slope z)) * m.dheight z v)

theorem vertical_deriv (c w : ℝ) : HasDerivAt (primitive 0 (vertical c)) (vertical c w) w := by
  have hc : Continuous (vertical c) := by unfold vertical; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 w)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

end Form

namespace Band

variable {m : Form} {p : Point} {l r u : ℝ}

variable {γ : ℝ → Point} {t : ℝ} {z v : Point}

theorem deriv_G (h : Band m p l r) (hu : u ∈ Ioo l r) :
    HasDerivAt (m.G p) (m.g p u) u :=
  primitive_deriv h.mem h.smooth_g.continuousOn hu

theorem drift_base (h : Band m p l r) (c : ℝ) : m.drift p c (slope p) = 0 := by
  simp [Form.drift,Form.G,primitive,h.atF]

theorem drift_deriv (h : Band m p l r) (c : ℝ) (hu : u ∈ Ioo l r) :
    HasDerivAt (m.drift p c) (m.test c u / m.den p u) u := by
  convert ((h.deriv_F hu).sub_const 1).sub ((h.deriv_G hu).const_mul c) using 1
  · rfl
  rw [Form.test,sub_div,Form.g,mul_div_assoc]

theorem energy_deriv (h : Band m p l r) (c : ℝ) (hd : HasDerivAt γ v t)
    (hx : (γ t).1 ≠ 0) (hu : slope (γ t) ∈ Ioo l r) :
    HasDerivAt (m.energy p c ∘ γ) (m.denergy p c (γ t) v) t := by
  have hw := h.deriv_height hd hx hu
  have hg := (h.deriv_G hu).comp t (deriv_slope hd hx)
  have hv := (Form.vertical_deriv c _).comp t hw
  convert (((hw.const_mul (-c)).exp).mul hg).add hv using 1
  · rfl
  simp only [Function.comp_apply,Form.vertical,Form.denergy]
  ring

theorem energy_flow (h : Band m p l r) (c : ℝ) (hx : 0 < p.1*z.1)
    (hu : slope z ∈ Ioo l r) :
    m.denergy p c z (m.field.eval z) =
      exp (-c*m.height p z) * m.rate p (slope z) * m.g p (slope z) * m.drift p c (slope z) := by
  rw [Form.denergy,h.du hx hu,h.dz (mul_ne_zero_iff.mp hx.ne').2 hu,Form.drift]
  ring

end Band

end Four
end PositiveCycles
