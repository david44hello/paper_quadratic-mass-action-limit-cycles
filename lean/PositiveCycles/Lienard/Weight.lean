/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lienard.Interface
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted coordinates on the transverse axis -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard
open Real

variable {u v : ℝ} {f : ℝ → ℝ}

theorem rise (h : u < v) (hc : ContinuousOn f (Icc u v))
    (hd : ∀ t ∈ Ioo u v, ∃ d > 0, HasDerivAt f d t) : f u < f v := by
  apply strictMonoOn_of_deriv_pos (convex_Icc u v) hc _ (left_mem_Icc.mpr h.le)
    (right_mem_Icc.mpr h.le) h
  intro t ht
  rw [interior_Icc] at ht
  obtain ⟨d,hp,he⟩ := hd t ht
  rwa [he.deriv]

theorem fall (h : u < v) (hc : ContinuousOn f (Icc u v))
    (hd : ∀ t ∈ Ioo u v, ∃ d < 0, HasDerivAt f d t) : f v < f u := by
  apply strictAntiOn_of_deriv_neg (convex_Icc u v) hc _ (left_mem_Icc.mpr h.le)
    (right_mem_Icc.mpr h.le) h
  intro t ht
  rw [interior_Icc] at ht
  obtain ⟨d,hp,he⟩ := hd t ht
  rwa [he.deriv]

def prim (u : ℝ) (f : ℝ → ℝ) (v : ℝ) := ∫ s in u..v, f s

theorem prim_deriv (hf : Continuous f) (u v : ℝ) : HasDerivAt (prim u f) (f v) v :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable u v)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

def V (c z : ℝ) := exp (-c*z)
def Z (c : ℝ) := prim 0 (V c)
def W (c : ℝ) := prim 0 (fun z => V c z * (exp z - 1))

theorem V_pos (c z : ℝ) : 0 < V c z := exp_pos _

theorem dV (c z : ℝ) : HasDerivAt (V c) (V c z * -c) z := by
  simpa only [mul_one] using! ((hasDerivAt_id' z).const_mul (-c)).exp

theorem dZ (c z : ℝ) : HasDerivAt (Z c) (V c z) z :=
  prim_deriv (f := V c) (by unfold V; fun_prop) 0 z

theorem dW (c z : ℝ) : HasDerivAt (W c) (V c z * (exp z - 1)) z :=
  prim_deriv (f := fun z => V c z * (exp z - 1)) (by unfold V; fun_prop) 0 z

/-- Remainder in the tangent inequality for W in the Z coordinate. -/
def J (c z w : ℝ) := W c w - W c z - (exp z - 1) * (Z c w - Z c z)

theorem dJ (c z w : ℝ) : HasDerivAt (J c z) (V c w * (exp w - exp z)) w := by
  convert! ((dW c w).sub_const (W c z)).sub
    (((dZ c w).sub_const (Z c z)).const_mul (exp z - 1)) using 1
  ring

theorem J_pos (c : ℝ) {z w : ℝ} (h : z ≠ w) : 0 < J c z w := by
  have hc : Continuous (J c z) := continuous_iff_continuousAt.mpr fun w => (dJ c z w).continuousAt
  have he : J c z z = 0 := by simp [J]
  rw [← he]
  rcases h.lt_or_gt with hw|hw
  · exact rise hw hc.continuousOn fun t ht =>
      ⟨_, mul_pos (V_pos c t) (sub_pos.mpr (exp_lt_exp.mpr ht.1)), dJ c z t⟩
  · exact fall hw hc.continuousOn fun t ht =>
      ⟨_, mul_neg_of_pos_of_neg (V_pos c t) (sub_neg.mpr (exp_lt_exp.mpr ht.2)), dJ c z t⟩

/-- For larger exponents c the gain in W is smaller on positive intervals
and the loss is larger on negative intervals. -/
theorem W_compare {a b c d : ℝ} (hab : a < b) (h : b ≤ 0 ∨ 0 ≤ a) (hcd : c < d) :
    W d b - W d a < W c b - W c a := by
  have hd (t : ℝ) := (dW d t).sub (dW c t)
  have hc : Continuous (fun t => W d t - W c t) :=
    continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  suffices W d b - W c b < W d a - W c a by linarith
  apply fall hab hc.continuousOn
  intro t ht
  refine ⟨_, ?_, hd t⟩
  rw [← sub_mul]
  rcases h with hb|ha
  · have ht' := ht.2.trans_le hb
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (exp_lt_exp.mpr
      (mul_lt_mul_of_neg_right (neg_lt_neg hcd) ht'))) (sub_neg.mpr (exp_lt_one_iff.mpr ht'))
  · have ht' := ha.trans_lt ht.1
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (exp_lt_exp.mpr
      (mul_lt_mul_of_pos_right (neg_lt_neg hcd) ht'))) (sub_pos.mpr (one_lt_exp_iff.mpr ht'))

end Lienard
end PositiveCycles
