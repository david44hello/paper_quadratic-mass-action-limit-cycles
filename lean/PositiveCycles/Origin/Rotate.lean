/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Origin.InnerDisk
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A positive horizontal hit after entrance into the inner disk -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Origin

open PositiveCycles.Charts.Small

open Real Examples.Turn

theorem initial_phase (z : Point) :
    ∃ a ∈ Icc (-(2*π)) 0, z.1*cos a + z.2*sin a = sqrt (ρ z) := by
  let w : ℂ := ⟨z.1,z.2⟩
  have he : z.1*cos w.arg + z.2*sin w.arg = sqrt (ρ z) := by
    have hx : ‖w‖*cos w.arg = z.1 := Complex.norm_mul_cos_arg w
    have hy : ‖w‖*sin w.arg = z.2 := Complex.norm_mul_sin_arg w
    have hr : sqrt (ρ z) = ‖w‖ := by
      rw [Complex.norm_def]
      simp [Complex.normSq_apply,w,ρ,R,sq]
    rw [hr]
    linear_combination ‖w‖*sin_sq_add_cos_sq w.arg - cos w.arg*hx - sin w.arg*hy
  rcases le_total w.arg 0 with h|h
  · exact ⟨w.arg,⟨by linarith [Complex.neg_pi_lt_arg w,pi_pos],h⟩,he⟩
  exact ⟨w.arg-2*π,⟨by linarith,by linarith [Complex.arg_le_pi w,pi_pos]⟩,
    by rwa [cos_sub_two_pi,sin_sub_two_pi]⟩

variable {γ : ℝ → Point} {T t a : ℝ}

theorem phase_hit (h : PeriodicSolution song.field γ T)
    (ha : (γ 0).1*cos a+(γ 0).2*sin a = sqrt (ρ (γ 0)))
    (ht : t ∈ Icc (0:ℝ) 8) (he : θ γ t = -a) :
    (γ t).1 = sqrt (ρ (γ t)) ∧ (γ t).2 = 0 := by
  let φ := fun u => θ γ u + a
  let x := fun u => (γ u).1
  let y := fun u => -(γ u).2
  have hc := fixed_component (g := component x y (fun u => cos (φ u))
      (fun u => -sin (φ u))) ht.1 (by
    intro w hw
    have hd := h.2.2.1 w
    have hz : HasDerivAt φ (speed (γ w)) w :=
      (angle_deriv h (Icc_subset_Icc_right ht.2 hw)).add_const a
    have hp := away h w
    refine zero_component (Examples.vel_fst hd) (Examples.vel_snd hd).neg hz.cos
      (by rw [neg_mul]; exact hz.sin.neg) ?_ ?_
    · simpa [x,y,ρ,R] using hp
    simp only [x,y,neg_sq,speed,ρ,R,cross]
    unfold ρ R at hp
    rw [div_mul_cancel₀ _ hp.ne']
    ring)
  have hpos := sqrt_pos.mpr (away h 0)
  simp only [component,x,y,neg_sq,neg_mul_neg,φ,angle_start,he,neg_add_cancel,zero_add,
    cos_zero,sin_zero,mul_one,mul_zero,add_zero,ha] at hc
  change (γ t).1/sqrt (ρ (γ t)) = sqrt (ρ (γ 0))/sqrt (ρ (γ 0)) at hc
  rw [div_self hpos.ne'] at hc
  have hx := (div_eq_one_iff_eq (sqrt_pos.mpr (away h t)).ne').mp hc
  have hh := sq_sqrt (radius (γ t))
  rw [← hx] at hh
  unfold ρ R at hh
  exact ⟨hx,by nlinarith⟩

theorem disk_hit (h : PeriodicSolution song.field γ T) (hi : inner (γ 0)) :
    ∃ x ∈ starts, (x,0) ∈ range γ := by
  obtain ⟨a,ha,he⟩ := initial_phase (γ 0)
  obtain ⟨t,ht,hθ⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 8)
    (f := θ γ) (fun _ hu => (angle_deriv h hu).continuousAt.continuousWithinAt)
    (show -a ∈ Icc (θ γ 0) (θ γ 8) from
      ⟨by rw [angle_start]; exact neg_nonneg.mpr ha.2,by linarith [ha.1,angle_reaches h hi]⟩)
  obtain ⟨hx,hy⟩ := phase_hit h he ht hθ
  have hp := away h t
  have hlt := sqrt_lt_sqrt hp.le
    ((stays h hi ht).trans (by norm_num : (2:ℝ)/10^12 < (2/10^6)^2))
  rw [sqrt_sq (by norm_num : (0:ℝ) ≤ 2/10^6)] at hlt
  exact ⟨_,⟨sqrt_pos.mpr hp,hlt⟩,t,Prod.ext hx hy⟩

end Charts.Origin
end PositiveCycles
