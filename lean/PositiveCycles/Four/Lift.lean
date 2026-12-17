/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Transform
public import PositiveCycles.Examples.Multiplier
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The slope and logarithmic height chart and its differential -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

open Real Examples

def dslope (z v : Point) := (v.2 - slope z * v.1) / z.1

namespace Form

variable (m : Form) (p : Point)

def height (z : Point) := log (z.1/p.1) - m.σ p (slope z)
def dheight (z v : Point) := v.1/z.1 - m.kernel (slope z)*dslope z v
def back (u w : ℝ) : Point := (m.L p u * exp w,m.L p u * exp w * u)

theorem base (hp : p.1 ≠ 0) : m.back p (slope p) 0 = p := by
  simp only [back,scale_base,exp_zero,mul_one]
  exact recover_point hp

theorem exp_height {z : Point} (hz : 0 < p.1*z.1) :
    exp (m.height p z) = z.1/m.L p (slope z) := by
  have hp := (mul_ne_zero_iff.mp hz.ne').1
  have hpos : 0 < z.1/p.1 := by
    rw [div_eq_mul_inv]
    convert mul_pos hz (inv_pos.mpr (sq_pos_of_ne_zero hp)) using 1
    field_simp
  rw [height,exp_sub,exp_log hpos,L,div_div]

theorem back_eq {z : Point} (hz : 0 < p.1*z.1) :
    m.back p (slope z) (m.height p z) = z := by
  have hh := mul_ne_zero_iff.mp hz.ne'
  have he : m.L p (slope z) ≠ 0 := mul_ne_zero hh.1 (exp_pos _).ne'
  rw [back,m.exp_height p hz,mul_div_cancel₀ _ he]
  exact recover_point hh.2

theorem area {z : Point} (v w : Point) (hz : z.1 ≠ 0) :
    m.dheight z v * dslope z w - dslope z v * m.dheight z w = cross v w / z.1^2 := by
  unfold dheight dslope cross
  field_simp
  ring

end Form

variable {γ : ℝ → Point} {v : Point} {t : ℝ}

theorem deriv_slope (hd : HasDerivAt γ v t) (hx : (γ t).1 ≠ 0) :
    HasDerivAt (slope ∘ γ) (dslope (γ t) v) t := by
  convert (vel_snd hd).div (vel_fst hd) hx using 1
  · rfl
  unfold dslope slope
  field_simp

namespace Band

variable {m : Form} {p : Point} {l r u : ℝ}

theorem deriv_height (h : Band m p l r) (hd : HasDerivAt γ v t) (hx : (γ t).1 ≠ 0)
    (hu : slope (γ t) ∈ Ioo l r) :
    HasDerivAt (m.height p ∘ γ) (m.dheight (γ t) v) t := by
  have h₁ := ((vel_fst hd).div_const p.1).log (div_ne_zero hx h.off)
  have h₂ := (primitive_deriv h.mem h.continuous_kernel hu).comp t (deriv_slope hd hx)
  convert h₁.sub h₂ using 1
  · rfl
  rw [Form.dheight,div_div_div_cancel_right₀ h.off]

end Band

end Four
end PositiveCycles
