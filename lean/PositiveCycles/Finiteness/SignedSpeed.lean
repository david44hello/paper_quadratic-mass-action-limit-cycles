/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.ZeroLimits
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Strict increase of the differentiable signed radius -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Profiles
open Set Filter Topology Plane Cherkas Escape GraphFrame Real

variable {f : Field} {p q z : Point} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

theorem sign_X (ha : a ≠ 0) {t : ℝ} :
    (0 < t → 0 < (X a t-a)*X a t) ∧ (t < 0 → (X a t-a)*X a t < 0) := by
  have he : (X a t-a)*X a t = (exp t-1)*(a^2*exp t) := by unfold X; ring
  have hp := mul_pos (sq_pos_of_ne_zero ha) (exp_pos t)
  rw [he]
  exact ⟨fun h => mul_pos (sub_pos.mpr (one_lt_exp_iff.mpr h)) hp,
    fun h => mul_neg_of_neg_of_pos (sub_neg.mpr (exp_lt_one_iff.mpr h)) hp⟩

theorem end_signs (hf : Canonical f p q) (ha : a = p.1 ∨ a = q.1) {t : ℝ} :
    (0 < t → 0 < V f a t) ∧ (t < 0 → V f a t < 0) := by
  have hn := focus_ne hf ha
  have hp := sq_pos_of_pos (H_pos f (X_ne hn t))
  have hh := X_side hn t
  exact ⟨fun h => mul_pos (outer_sign hf ha hh ((sign_X hn).1 h)) hp,
    fun h => mul_neg_of_neg_of_pos (inner_sign hf ha hh ((sign_X hn).2 h)) hp⟩

theorem G_pos (hf : Canonical f p q) (ha : a = p.1 ∨ a = q.1)
    {t : ℝ} (ht : t ≠ 0) : 0 < G f a t := by
  have hd := G_deriv f (focus_ne hf ha)
  have hc : Continuous (G f a) := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  rw [← G_zero f a]
  rcases ht.lt_or_gt with h|h
  · exact Lienard.fall h hc.continuousOn fun u hu =>
      ⟨_,(end_signs hf ha).2 hu.2,hd u⟩
  exact Lienard.rise h hc.continuousOn fun u hu =>
    ⟨_,(end_signs hf ha).1 hu.1,hd u⟩

theorem U_deriv (hf : Canonical f p q) (ha : a = p.1 ∨ a = q.1)
    {t : ℝ} (ht : t ≠ 0) : HasDerivAt (U f a) (V f a t / U f a t) t := by
  have hu := mul_pos (show (0:ℝ) < 2 by norm_num) (G_pos hf ha ht)
  have he := ((G_deriv f (focus_ne hf ha) t).const_mul 2).sqrt hu.ne'
  rw [mul_div_mul_left _ _ two_ne_zero] at he
  exact he

theorem away_zero (hf : Canonical f p q) (ha : a = p.1 ∨ a = q.1)
    {t : ℝ} (ht : t ≠ 0) :
    signed f a t ≠ 0 ∧ 0 < speed f a t ∧ HasDerivAt (signed f a) (speed f a t) t := by
  have hp : 0 < U f a t := sqrt_pos.mpr
    (mul_pos (show (0:ℝ) < 2 by norm_num) (G_pos hf ha ht))
  rw [speed,ite_eq_right ht]
  rcases ht.lt_or_gt with h|h
  · have he : signed f a =ᶠ[𝓝 t] (fun x => -U f a x) :=
      (eventually_lt_nhds h).mono fun _ h => ite_eq_left h
    rw [he.self_of_nhds]
    refine ⟨(neg_neg_of_pos hp).ne,div_pos_of_neg_of_neg
      ((end_signs hf ha).2 h) (neg_neg_of_pos hp),?_⟩
    rw [div_neg]
    exact (U_deriv hf ha ht).neg.congr_of_eventuallyEq he
  have he : signed f a =ᶠ[𝓝 t] U f a :=
    (eventually_gt_nhds h).mono fun _ h => ite_eq_right h.not_gt
  rw [he.self_of_nhds]
  exact ⟨hp.ne',div_pos ((end_signs hf ha).1 h) hp,(U_deriv hf ha ht).congr_of_eventuallyEq he⟩

theorem V_cont (f : Field) (ha : a ≠ 0) : Continuous (V f a) := by
  have hc : Continuous (fun w => H f (X a w)) :=
    continuous_iff_continuousAt.mpr fun t => (weight_deriv f ha t).continuousAt
  have hw : Continuous (W4 f) := by unfold W4; fun_prop
  exact (hw.comp (show Continuous (X a) by unfold X; fun_prop)).mul (hc.pow 2)

theorem smooth_radius (hf : Canonical f p q) (hz : z = p ∨ z = q) (ho : Occupied f z) :
    Continuous (speed f z.1) ∧ ∀ t : ℝ, 0 < speed f z.1 t ∧
      HasDerivAt (signed f z.1) (speed f z.1 t) t := by
  have ha := at_focus hz
  have hd (t : ℝ) : 0 < speed f z.1 t ∧ HasDerivAt (signed f z.1) (speed f z.1 t) t := by
    by_cases he : t = 0
    · subst t
      exact ⟨by simpa [speed] using sqrt_pos.mpr (norm_pos hf hz ho),deriv_zero hf hz⟩
    exact (away_zero hf ha he).2
  refine ⟨continuous_iff_continuousAt.mpr ?_,hd⟩
  intro t
  by_cases ht : t = 0
  · subst t
    exact continuous_zero hf hz ho
  have he : speed f z.1 =ᶠ[𝓝 t] (fun w => V f z.1 w/signed f z.1 w) :=
    (eventually_ne_nhds ht).mono fun _ h => ite_eq_right h
  exact ((V_cont f (focus_ne hf ha)).continuousAt.div (hd t).2.continuousAt
    (away_zero hf ha ht).1).congr he.symm

end PositiveCycles.Profiles
