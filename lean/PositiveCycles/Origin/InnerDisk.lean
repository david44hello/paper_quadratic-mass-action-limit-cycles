/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Local
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # A trajectory entering the inner disk stays small over the next revolution -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Origin

open PositiveCycles.Charts.Small

open Examples.Turn

def inner (p : Point) := ρ p ≤ 1/10^12

variable {γ : ℝ → Point} {T t : ℝ}

theorem stays (h : PeriodicSolution song.field γ T) (hi : inner (γ 0))
    (ht : t ∈ Icc (0:ℝ) 8) : ρ (γ t) < 2/10^12 := by
  unfold inner at hi
  by_contra! hbad
  let bad := {x ∈ Icc (0:ℝ) 8 | 2/10^12 ≤ ρ (γ x)}
  have hk : IsCompact bad := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_ρ.comp h.continuous))
  obtain ⟨b,⟨hb,hb'⟩,hm⟩ := hk.exists_isLeast ⟨t,ht,hbad⟩
  have hd (u : ℝ) (_ : u ∈ Icc (0:ℝ) b) :=
    (radial_motion (h.2.2.1 u)).hasDerivWithinAt (s := Icc (0:ℝ) b)
  have hbound (u : ℝ) (hu : u ∈ Ico 0 b) : ‖dρ (γ u)‖ ≤ (2/10^12)/1000 := by
    have he : ρ (γ u) ≤ 2/10^12 := le_of_not_gt (fun hh =>
      hu.2.not_ge (hm ⟨⟨hu.1,hu.2.le.trans hb.2⟩,hh.le⟩))
    have hz : γ u ∈ disk := he.trans (by norm_num)
    rw [Real.norm_eq_abs]
    exact (speed_error hz).1.trans (div_le_div_of_nonneg_right he (by norm_num))
  have hest := norm_image_sub_le_of_norm_deriv_le_segment' hd hbound b (right_mem_Icc.mpr hb.1)
  rw [Real.norm_eq_abs,Function.comp_apply,Function.comp_apply,abs_le] at hest
  linarith [hb.2]

theorem away (h : PeriodicSolution song.field γ T) (t : ℝ) : 0 < ρ (γ t) := by
  by_contra! hn
  have he : γ t = 0 := by
    unfold ρ R at hn
    exact Prod.ext (by change (γ t).1 = 0; nlinarith [sq_nonneg (γ t).2])
      (by change (γ t).2 = 0; nlinarith [sq_nonneg (γ t).1])
  have hc : PeriodicOrbit song.field (range γ) := ⟨γ,T,h,rfl⟩
  exact hc.regular (mem_range_self t) (by rw [he]; simp [Data.field,Field.eval,Quad.eval])

theorem angle_deriv (h : PeriodicSolution song.field γ T) (ht : t ∈ Icc (0:ℝ) 8) :
    HasDerivAt (θ γ) (speed (γ t)) t := by
  have hh : Segment song.field.eval (γ 0) 8 γ := ⟨rfl,fun u _ => h.2.2.1 u⟩
  apply hh.angle_deriv (S := {z | 0 < ρ z}) _ _ _ ht
  · apply ContinuousOn.div _ continuous_ρ.continuousOn (fun z hz => (show 0 < ρ z from hz).ne')
    unfold cross Field.eval Quad.eval
    fun_prop
  · exact fun u _ => away h u

theorem angle_reaches (h : PeriodicSolution song.field γ T) (hi : inner (γ 0)) :
    2*Real.pi < θ γ 8 := by
  have hd (x) (hx : x ∈ Icc (0:ℝ) 8) :=
    ((angle_deriv h hx).sub (hasDerivAt_id' x)).hasDerivWithinAt (s := Icc (0:ℝ) 8)
  have he (x : ℝ) (hx : x ∈ Ico 0 8) : ‖speed (γ x)-1‖ ≤ 1/100 := by
    have hz : γ x ∈ disk := (stays h hi (Ico_subset_Icc_self hx)).le.trans (by norm_num)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [angular_speed hz (away h x)]
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd he 8 (right_mem_Icc.mpr (by norm_num))
  simp only [Pi.sub_apply,Real.norm_eq_abs,angle_start,sub_zero,abs_le] at hh
  linarith [Real.pi_lt_d2]

end Charts.Origin
end PositiveCycles
