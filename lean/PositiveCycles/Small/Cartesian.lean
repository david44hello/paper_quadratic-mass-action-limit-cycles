/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.Angle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reading both section coordinates from the accumulated angle -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

open Real Examples.Turn

variable {s t : ℝ} {γ : ℝ → Point}

theorem polar_identity (hs : s ∈ starts) (h : Segment song.field.eval (s,0) 8 γ)
    (ht : t ∈ Icc (0:ℝ) 8) :
    (γ t).1 * cos (θ γ t) + (γ t).2 * sin (θ γ t) = sqrt (ρ (γ t)) := by
  let u := fun t => (γ t).1
  let v := fun t => -(γ t).2
  have hc := fixed_component (g := component u v (fun t => cos (θ γ t))
      (fun t => -sin (θ γ t))) ht.1 (by
    intro w hw
    have hw' := Icc_subset_Icc_right ht.2 hw
    have hd := h.2 w hw'
    have hz := angle_motion hs h hw'
    have hp := positive hs (confinement hs h hw' hw'.2)
    refine zero_component (Examples.vel_fst hd) (Examples.vel_snd hd).neg hz.cos
      (by rw [neg_mul]; exact hz.sin.neg) ?_ ?_
    · simpa [u,v,ρ,R] using hp
    simp only [u,v,neg_sq,speed,ρ,R,cross]
    unfold ρ R at hp
    rw [div_mul_cancel₀ _ hp.ne']
    ring)
  have hp := sqrt_pos.mpr (positive hs (confinement hs h ht ht.2))
  simp only [component,u,v,neg_sq,neg_mul_neg,angle_start,h.1,cos_zero,sin_zero,mul_one,
    zero_mul,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sqrt_sq hs.1.le,
    div_self hs.1.ne'] at hc
  exact (div_eq_one_iff_eq hp.ne').mp hc

theorem polar (hs : s ∈ starts) (h : Segment song.field.eval (s,0) 8 γ)
    (ht : t ∈ Icc (0:ℝ) 8) :
    (γ t).1 = sqrt (ρ (γ t))*cos (θ γ t) ∧ (γ t).2 = sqrt (ρ (γ t))*sin (θ γ t) := by
  let r := sqrt (ρ (γ t))
  let u := cos (θ γ t)
  let v := sin (θ γ t)
  have h₁ : (γ t).1*u+(γ t).2*v = r := polar_identity hs h ht
  have h₂ : v^2+u^2 = 1 := sin_sq_add_cos_sq (θ γ t)
  have h₃ : r^2 = (γ t).1^2+(γ t).2^2 := sq_sqrt (radius _)
  have hz : ((γ t).1-r*u)^2 + ((γ t).2-r*v)^2 = 0 := by
    linear_combination -2*r*h₁ + r^2*h₂ - h₃
  obtain ⟨h₄,h₅⟩ := add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _) |>.mp hz
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h₄),sub_eq_zero.mp (sq_eq_zero_iff.mp h₅)⟩

theorem at_turn (hs : s ∈ starts) (h : Segment song.field.eval (s,0) 8 γ)
    (ht : t ∈ Icc (0:ℝ) 8) (he : θ γ t = 2*π) :
    0 < (γ t).1 ∧ (γ t).2 = 0 := by
  obtain ⟨hx,hy⟩ := polar hs h ht
  rw [hx,hy,he,cos_two_pi,sin_two_pi,mul_one,mul_zero]
  exact ⟨sqrt_pos.mpr (positive hs (confinement hs h ht ht.2)),rfl⟩

theorem only_turn (hs : s ∈ starts) (h : Segment song.field.eval (s,0) 8 γ)
    (ht : t ∈ Ioc (0:ℝ) 8) (hx : 0 < (γ t).1) (hy : (γ t).2 = 0) :
    θ γ t = 2*π := by
  have ht' := Ioc_subset_Icc_self ht
  have hc := polar_identity hs h ht'
  simp [ρ,R,hy,sqrt_sq hx.le] at hc
  have he : cos (θ γ t) = 1 := by
    apply mul_left_cancel₀ hx.ne'
    simpa [hx.le,sqrt_sq] using hc
  have hh := angle_increasing hs h (left_mem_Icc.mpr (by norm_num)) ht' ht.1
  rw [angle_start] at hh
  have hlt := (abs_le.mp (angle_estimate hs h ht')).2
  apply sub_eq_zero.mp
  rw [← cos_eq_one_iff_of_lt_of_lt (by linarith : -(2*π) < θ γ t - 2*π)
    (by linarith [ht.2,pi_gt_three] : θ γ t - 2*π < 2*π),cos_sub_two_pi,he]

end Charts.Small
end PositiveCycles
