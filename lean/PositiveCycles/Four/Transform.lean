/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Scale
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Liénard coefficients and their derivatives on the signed band -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

open Real

namespace Band

variable {m : Form} {p : Point} {l r u : ℝ}

theorem smooth_rate (h : Band m p l r) : ContDiffOn ℝ 1 (m.rate p) (Ioo l r) := by
  apply ContDiffOn.mul _ h.scale_smooth
  unfold Form.B Form.J
  fun_prop

theorem smooth_den (h : Band m p l r) : ContDiffOn ℝ 1 (m.den p) (Ioo l r) := by
  apply ContDiffOn.mul _ h.scale_smooth
  unfold Form.B Form.J
  fun_prop

theorem smooth_F (h : Band m p l r) : ContDiffOn ℝ 1 (m.F p) (Ioo l r) := by
  apply ContDiffOn.div _ h.smooth_rate (fun _ hu => h.rate_ne hu)
  unfold Form.A Form.C
  fun_prop

theorem smooth_g (h : Band m p l r) : ContDiffOn ℝ 1 (m.g p) (Ioo l r) := by
  apply ContDiffOn.div _ h.smooth_den (fun _ hu => h.den_ne hu)
  unfold Form.D Form.B Form.A Form.J Form.C
  fun_prop

theorem atF (h : Band m p l r) : m.F p (slope p) = 1 := by
  have hp : Equilibrium m.field (p.1,p.1*slope p) := by rw [recover_point h.off]; exact h.focus.1
  apply (div_eq_one_iff_eq (h.rate_ne h.mem)).mpr
  rw [Form.rate,m.scale_base]
  exact ((m.zero_iff _ _ h.off).mp hp).2

theorem atG (h : Band m p l r) : m.g p (slope p) = 0 := by
  rw [Form.g,(Form.focus_root h.off h.focus).1,zero_div]

theorem deriv_F (h : Band m p l r) (hu : u ∈ Ioo l r) :
    HasDerivAt (m.F p) (m.N u / m.den p u) u := by
  have hd : HasDerivAt (m.rate p)
      (m.B' u * m.L p u + m.B u * (m.L p u * m.kernel u)) u :=
    (m.deriv_B u).mul (h.deriv_scale hu)
  convert (m.deriv_A u).div hd (h.rate_ne hu) using 1
  · rfl
  unfold Form.N Form.rate Form.den Form.kernel
  have hb := h.regular _ hu
  have he := h.scale_ne u
  field_simp
  ring

theorem deriv_g_base (h : Band m p l r) :
    HasDerivAt (m.g p) (m.D' (slope p) / m.den p (slope p)) (slope p) := by
  have hd := (h.smooth_den.differentiableOn one_ne_zero).differentiableAt
    (isOpen_Ioo.mem_nhds h.mem)
  convert (m.deriv_D (slope p)).div hd.hasDerivAt (h.den_ne h.mem) using 1
  · rfl
  rw [(Form.focus_root h.off h.focus).1,zero_mul,sub_zero]
  have hn := h.den_ne h.mem
  field_simp

theorem restores_g (h : Band m p l r) (hu : u ∈ Ioo l r) (hne : u ≠ slope p) :
    0 < (u-slope p)*m.g p u := by
  have hb := h.regular _ hu
  have he := exp_pos (m.σ p u)
  have hp := h.off
  convert div_pos (h.restores _ hu hne)
    (mul_pos (mul_pos (sq_pos_of_ne_zero hb) (sq_pos_of_ne_zero hp)) he) using 1
  unfold Form.g Form.den Form.L
  field_simp

end Band

end Four
end PositiveCycles
