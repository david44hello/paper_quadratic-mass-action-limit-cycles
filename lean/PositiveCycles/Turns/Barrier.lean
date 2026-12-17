/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Data
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Square-root barriers and their integrating factors -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

open Real

variable {T m M t b c s : ℝ} {k u v U V : ℝ → ℝ}

variable {n : ℝ}

theorem Wing.lower (h : Wing s k T m u) (d : Strip k T M) (hm : m ≤ M)
    (ht : t ∈ Icc T m) : d.c*√(m-t) ≤ u t := by
  have hc := d.small
  let F (x : ℝ) := half u x - d.c^2/2*(m-x)
  have hf : ContinuousOn F (Icc T m) := h.ch.sub
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
  have he : 0 ≤ F m := by simp [F,h.end_half]
  have hb (x : ℝ) (hx : x ∈ Icc T m) (hn : F x < 0) : u x < d.c*√(m-x) := by
    rw [← sq_lt_sq₀ (h.nonneg hx) (by positivity),mul_pow,sq_sqrt (sub_nonneg.mpr hx.2)]
    unfold F half at hn
    linarith
  have ht' : 0 ≤ F t := by
    apply backward_barrier hf he _ ht
    intro x hx hn
    have hu := hb x (Ioo_subset_Icc_self hx) hn
    have hr := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sub_le_sub hm hx.1.le)) hc.le
    have hv := d.low x ⟨hx.1.le,hx.2.le.trans hm⟩
    have hw : s*u x ≤ u x := by
      rcases h.sign with e|e <;> rw [e] <;> linarith [h.pos x (Ioo_subset_Ico_self hx)]
    refine ⟨_,?_,(h.deriv _ hx).sub (((hasDerivAt_id' x).const_sub m).const_mul (d.c^2/2))⟩
    linarith
  rw [← sq_le_sq₀ (by positivity) (h.nonneg ht),mul_pow,sq_sqrt (sub_nonneg.mpr ht.2)]
  unfold F half at ht'
  linarith

def weight (c n x : ℝ) := exp ((4/c)*√(n-x))
def coeff (c n x : ℝ) := 2/(c*√(n-x))

theorem weight_pos (c n x : ℝ) : 0 < weight c n x := exp_pos _

theorem weight_cont (c n : ℝ) : Continuous (weight c n) := by unfold weight; fun_prop

theorem weight_deriv (c : ℝ) (ht : t < n) :
    HasDerivAt (weight c n) (-coeff c n t * weight c n t) t := by
  convert! ((((hasDerivAt_id' t).const_sub n).sqrt (sub_pos.mpr ht).ne').const_mul (4/c)).exp using 1
  unfold weight coeff
  ring

theorem weighted_down {F : ℝ → ℝ} (hc : ContinuousOn F (Icc T m)) (hm : m ≤ n)
    (hd : ∀ t ∈ Ioo T m, ∃ d, HasDerivAt F d t ∧ d ≤ coeff c n t * F t) :
    AntitoneOn (fun x => weight c n x * F x) (Icc T m) := by
  apply dec ((weight_cont _ _).continuousOn.mul hc)
  intro x hx
  obtain ⟨d,hh,he⟩ := hd x hx
  refine ⟨_,?_,(weight_deriv c (hx.2.trans_le hm)).mul hh⟩
  linarith only [mul_le_mul_of_nonneg_left he (weight_pos c n x).le]

theorem weighted_up {F : ℝ → ℝ} (hc : ContinuousOn F (Icc T m)) (hm : m ≤ n)
    (hd : ∀ t ∈ Ioo T m, ∃ d, HasDerivAt F d t ∧ -(coeff c n t * F t) ≤ d) :
    MonotoneOn (fun x => F x / weight c n x) (Icc T m) := by
  apply inc (hc.div (weight_cont _ _).continuousOn (fun x _ => (weight_pos _ _ _).ne'))
  intro x hx
  obtain ⟨d,hh,he⟩ := hd x hx
  refine ⟨_,?_,hh.div (weight_deriv c (hx.2.trans_le hm)) (weight_pos _ _ _).ne'⟩
  apply div_nonneg _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left he (weight_pos c n x).le]

end Turns
end PositiveCycles
