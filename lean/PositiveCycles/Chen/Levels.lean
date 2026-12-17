/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Estimates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Using the negative axis to label energy levels -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

namespace Energy

def level (t : ℝ) := E (0,-t)
def SmallRadius (t : ℝ) := t ∈ Ioc 0 (1/10^10)

theorem cE : Continuous E := by
  unfold E value R
  simp only [H3,H4,H5,H6,Small.Piece.plus,Small.Piece.term]
  fun_prop

theorem cr2 : Continuous r2 := by unfold r2 R; fun_prop

theorem ray (t : ℝ) : r2 (0,-t) = t^2 := by simp [r2,R]

theorem increasing : StrictMonoOn level (Icc 0 (1/10^9)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact (cE.comp (show Continuous (fun t : ℝ => ((0,-t) : Point)) by fun_prop)).continuousOn
  intro t ht
  rw [interior_Icc] at ht
  have hd : HasDerivAt level (diff 0 (-t) 0 (-1)) t :=
    motion (hasDerivAt_const _ (0:ℝ)) (hasDerivAt_id' t).neg
  rw [hd.deriv]
  have hh := tail_bound (show |(0:ℝ)| ≤ t by simpa using ht.1.le)
    (show |-t| ≤ t by rw [abs_neg,abs_of_pos ht.1]) (by linarith [ht.2])
    (show |(0:ℝ)| ≤ 1 by norm_num) (show |(-1:ℝ)| ≤ 1 by norm_num)
  unfold diff
  linarith only [(abs_le.mp hh).1,ht.1,mul_le_mul_of_nonneg_right ht.2.le ht.1.le]

variable {t : ℝ} {z : Point}

theorem small (ht : SmallRadius t) : t ∈ Icc (0:ℝ) (1/10^9) :=
  ⟨ht.1.le,ht.2.trans (by norm_num)⟩

theorem enclose (ht : SmallRadius t) : 9/10*t^2 ≤ level t ∧ level t ≤ 11/10*t^2 := by
  have h : r2 (0,-t) ≤ scale := by rw [ray]; exact pow_le_pow_left₀ ht.1.le (small ht).2 2
  obtain ⟨hl,hu,_⟩ := estimates h
  rw [ray] at hl hu
  exact ⟨hl,hu⟩

theorem level_pos (ht : SmallRadius t) : 0 < level t :=
  lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_pos ht.1)) (enclose ht).1

theorem strict (ht : SmallRadius t) (hs : r2 z ≤ scale) (he : E z ≤ level t) :
    r2 z < scale := by
  have h := pow_le_pow_left₀ ht.1.le ht.2 2
  unfold scale
  linarith only [(estimates hs).1,h,he,(enclose ht).2]

theorem locate (ht : SmallRadius t) (hs : r2 z ≤ scale) (he : E z = level t) :
    t^2/2 ≤ r2 z ∧ r2 z ≤ 2*t^2 := by
  obtain ⟨hl,hu,_⟩ := estimates hs
  obtain ⟨ha,hb⟩ := enclose ht
  constructor <;> linarith only [he,hl,hu,ha,hb,sq_nonneg t]

def Rising (t : ℝ) := 0 < v*9/10 - u/2*(2*t^2) + 9/100*(t^2/2)^2
def Falling (t : ℝ) := v*11/10 - u/2*(t^2/2) + 101/100*(2*t^2)^2 < 0

theorem rise (ht : SmallRadius t) (hs : r2 z ≤ scale) (he : E z = level t) (h : Rising t) :
    0 < rate z := by
  obtain ⟨hl,hu⟩ := locate ht hs he
  have hp := div_pos (sq_pos_of_pos ht.1) (show (0:ℝ) < 2 by norm_num)
  refine lt_of_lt_of_le (mul_pos ?_ (hp.trans_le hl)) (estimates hs).2.2.1
  unfold Rising at h
  linarith only [h,mul_le_mul_of_nonneg_left hu box.1.1.le,pow_le_pow_left₀ hp.le hl 2]

theorem fall (ht : SmallRadius t) (hs : r2 z ≤ scale) (he : E z = level t) (h : Falling t) :
    rate z < 0 := by
  obtain ⟨hl,hu⟩ := locate ht hs he
  have hp := div_pos (sq_pos_of_pos ht.1) (show (0:ℝ) < 2 by norm_num)
  refine lt_of_le_of_lt (estimates hs).2.2.2 (mul_neg_of_neg_of_pos ?_ (hp.trans_le hl))
  unfold Falling at h
  linarith only [h,mul_le_mul_of_nonneg_left hl box.1.1.le,pow_le_pow_left₀ (positive z) hu 2]

end Energy

end Charts.Chen
end PositiveCycles
