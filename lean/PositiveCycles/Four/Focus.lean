/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Transform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Trace, positive restoring derivative and discriminant in the Liénard band -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

open Real

namespace Band

variable {m : Form} {p : Point} {l r u : ℝ}

theorem trace_ratio (h : Band m p l r) :
    deriv (m.F p) (slope p) = m.field.trace p / m.rate p (slope p) := by
  have hp : Equilibrium m.field (p.1,p.1*slope p) := by rw [recover_point h.off]; exact h.focus.1
  have ht := m.trace_at_zero h.off hp
  rw [recover_point h.off] at ht
  rw [(h.deriv_F h.mem).deriv,ht,Form.N,((m.zero_iff _ _ h.off).mp hp).2]
  unfold Form.den Form.rate
  have hb := h.regular _ h.mem
  have he := h.scale_ne (slope p)
  field_simp

theorem det_ratio (h : Band m p l r) :
    deriv (m.g p) (slope p) = m.field.det p / m.rate p (slope p)^2 := by
  have hp : Equilibrium m.field (p.1,p.1*slope p) := by rw [recover_point h.off]; exact h.focus.1
  have ht := m.det_at_zero h.off hp
  rw [recover_point h.off] at ht
  rw [h.deriv_g_base.deriv,ht,Form.den,Form.rate,m.scale_base]
  have hb := h.regular _ h.mem
  have hx := h.off
  field_simp

theorem g'_pos (h : Band m p l r) : 0 < deriv (m.g p) (slope p) := by
  rw [h.det_ratio]
  exact div_pos (Form.pos_det h.focus) (sq_pos_of_ne_zero (h.rate_ne h.mem))

theorem discriminant (h : Band m p l r) :
    (deriv (m.F p) (slope p))^2 < 4*deriv (m.g p) (slope p) := by
  rw [h.trace_ratio,h.det_ratio,div_pow,← mul_div_assoc]
  exact div_lt_div_of_pos_right h.focus.2 (sq_pos_of_ne_zero (h.rate_ne h.mem))

theorem at_pole (h : Band m p l r) :
    deriv (m.F p) (slope p) * deriv (m.g p) (slope p) =
      -m.W (slope p) / m.den p (slope p)^2 := by
  rw [(h.deriv_F h.mem).deriv,h.deriv_g_base.deriv,Form.W,(Form.focus_root h.off h.focus).1,
    mul_zero,zero_sub,neg_neg,div_mul_div_comm,sq]

end Band

end Four
end PositiveCycles
