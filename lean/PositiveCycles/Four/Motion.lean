/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Lift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The transformed differential equations with the original time variable -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

open Real

namespace Band

variable {m : Form} {p : Point} {l r u : ℝ}

variable {z : Point} {γ : ℝ → Point} {t : ℝ}

theorem du_raw (m : Form) (hx : z.1 ≠ 0) :
    dslope z (m.field.eval z) = m.A (slope z) - m.B (slope z)*z.1 := by
  have he := m.eval_u (slope z) z.1
  rw [recover_point hx] at he
  rw [dslope,Field.eval,he,mul_div_cancel_left₀ _ hx]

theorem du (h : Band m p l r) (hx : 0 < p.1*z.1) (hu : slope z ∈ Ioo l r) :
    dslope z (m.field.eval z) =
      m.rate p (slope z) * (m.F p (slope z) - exp (m.height p z)) := by
  rw [du_raw _ (mul_ne_zero_iff.mp hx.ne').2,Form.F,m.exp_height p hx,mul_sub,
    mul_div_cancel₀ _ (h.rate_ne hu),Form.rate,mul_assoc,mul_div_cancel₀ _ (h.scale_ne _)]

theorem dz (h : Band m p l r) (hx : z.1 ≠ 0) (hu : slope z ∈ Ioo l r) :
    m.dheight z (m.field.eval z) = m.rate p (slope z) * m.g p (slope z) := by
  have he := m.eval_x (slope z) z.1
  rw [recover_point hx] at he
  rw [Form.dheight,du_raw _ hx,show (m.field.eval z).1 = _ from he,mul_div_cancel_left₀ _ hx]
  have hb := h.regular _ hu
  have hl := h.scale_ne (slope z)
  unfold Form.kernel Form.rate Form.g Form.den Form.D
  field_simp
  ring

theorem moving_u (h : Band m p l r) (hd : HasDerivAt γ (m.field.eval (γ t)) t)
    (hx : 0 < p.1*(γ t).1) (hu : slope (γ t) ∈ Ioo l r) :
    HasDerivAt (slope ∘ γ)
      (m.rate p (slope (γ t)) * (m.F p (slope (γ t)) - exp (m.height p (γ t)))) t :=
  h.du hx hu ▸ deriv_slope hd (mul_ne_zero_iff.mp hx.ne').2

theorem moving_z (h : Band m p l r) (hd : HasDerivAt γ (m.field.eval (γ t)) t)
    (hx : (γ t).1 ≠ 0) (hu : slope (γ t) ∈ Ioo l r) :
    HasDerivAt (m.height p ∘ γ) (m.rate p (slope (γ t))*m.g p (slope (γ t))) t :=
  h.dz hx hu ▸ h.deriv_height hd hx hu

end Band

end Four
end PositiveCycles
