/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.Continuation
public import PositiveCycles.Examples.Rotation
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # A strictly increasing angle and a complete turn before time eight -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

open Real Examples.Turn

variable {s t : ℝ} {γ : ℝ → Point}

def θ (γ : ℝ → Point) := angle speed γ 8

theorem angle_start : θ γ 0 = 0 := angle_zero _ _ _

theorem angle_motion (hs : s ∈ starts) (h : Segment song.field.eval (s,0) 8 γ)
    (ht : t ∈ Icc (0:ℝ) 8) : HasDerivAt (θ γ) (speed (γ t)) t := by
  apply h.angle_deriv (S := {z | 0 < ρ z}) _ _ _ ht
  · apply ContinuousOn.div _ continuous_ρ.continuousOn (fun z hz => (show 0 < ρ z from hz).ne')
    unfold cross Field.eval Quad.eval
    fun_prop
  · exact fun u hu => positive hs (confinement hs h hu hu.2)

theorem angle_cont (hs : s ∈ starts) (h : Segment song.field.eval (s,0) 8 γ) :
    ContinuousOn (θ γ) (Icc 0 8) :=
  fun _ ht => (angle_motion hs h ht).continuousAt.continuousWithinAt

theorem angle_bounds (hs : s ∈ starts) (h : Segment song.field.eval (s,0) 8 γ)
    (ht : t ∈ Icc (0:ℝ) 8) : 99/100 ≤ speed (γ t) ∧ speed (γ t) ≤ 101/100 :=
  angular_speed (in_disk hs (confinement hs h ht ht.2)) (positive hs (confinement hs h ht ht.2))

theorem angle_increasing (hs : s ∈ starts) (h : Segment song.field.eval (s,0) 8 γ) :
    StrictMonoOn (θ γ) (Icc 0 8) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (angle_cont hs h)
  intro u hu
  rw [(angle_motion hs h (interior_subset hu)).deriv]
  exact lt_of_lt_of_le (by norm_num) (angle_bounds hs h (interior_subset hu)).1

theorem angle_estimate (hs : s ∈ starts) (h : Segment song.field.eval (s,0) 8 γ)
    (ht : t ∈ Icc (0:ℝ) 8) : |θ γ t - t| ≤ t/100 := by
  have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) 8) :=
    ((angle_motion hs h hx).sub (hasDerivAt_id' x)).hasDerivWithinAt (s := Icc (0:ℝ) 8)
  have he (x : ℝ) (hx : x ∈ Ico (0:ℝ) 8) : ‖speed (γ x)-1‖ ≤ 1/100 := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [angle_bounds hs h (Ico_subset_Icc_self hx)]
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd he t ht
  simpa [Real.norm_eq_abs,angle_start,div_eq_mul_inv,mul_comm] using hh

theorem turn_exists (hs : s ∈ starts) (h : Segment song.field.eval (s,0) 8 γ) :
    ∃ t ∈ Ioo (0:ℝ) 8, θ γ t = 2*π := by
  have hh := (abs_le.mp (angle_estimate hs h (right_mem_Icc.mpr (by norm_num)))).1
  exact intermediate_value_Ioo (by norm_num) (angle_cont hs h)
    (show 2*π ∈ Ioo (θ γ 0) (θ γ 8) from
      ⟨by rw [angle_start]; exact two_pi_pos,by linarith [pi_lt_d2]⟩)

end Charts.Small
end PositiveCycles
