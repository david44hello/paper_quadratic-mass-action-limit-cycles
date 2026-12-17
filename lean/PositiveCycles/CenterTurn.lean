/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Conservation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A return to the initial ray in at most four times pi -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Focal
open Examples Real

open Metric
variable {α β : ℝ} {z v : Point} {γ : ℝ → Point} {r t T : ℝ}

open Turn
namespace Disk

def speedAt (f : Field) (z : Point) := cross z (f.eval z) / radiusSq z

theorem speed_cont (f : Field) : ContinuousOn (speedAt f) {z | z ≠ 0} := by
  unfold speedAt
  apply ContinuousOn.div
  · unfold cross Field.eval Quad.eval
    fun_prop
  · unfold radiusSq
    fun_prop
  exact fun _ hz => (radiusSq_pos hz).ne'

theorem full_angle (h : Disk α β r) (hg : Segment (system α β).eval z (4*π) γ)
    (hs : ∀ s ∈ Icc (0:ℝ) (4*π), γ s ∈ closedBall (0:Point) r ∧ γ s ≠ 0) :
    ∃ s ∈ Ioc (0:ℝ) (4*π), angle (speedAt (system α β)) γ (4*π) s = 2*π := by
  let θ := angle (speedAt (system α β)) γ (4*π)
  have hp : 0 < 4*π := by positivity
  have hd := hg.angle_deriv (speed_cont (system α β)) (fun u hu => (hs u hu).2)
  have hc : ContinuousOn θ (Icc 0 (4*π)) :=
    fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have hm (u : ℝ) (hu : u ∈ interior (Icc (0:ℝ) (4*π))) : 1/2 ≤ deriv θ u := by
    obtain ⟨hz,hn⟩ := hs u (interior_subset hu)
    rw [show deriv θ u = _ from (hd u (interior_subset hu)).deriv, speedAt,
      le_div_iff₀ (radiusSq_pos hn)]
    linarith [h.speed _ hz]
  have hl := (convex_Icc (0:ℝ) (4*π)).mul_sub_le_image_sub_of_le_deriv hc
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    hm 0 (left_mem_Icc.mpr hp.le) _ (right_mem_Icc.mpr hp.le) hp.le
  have hz : θ 0 = 0 := angle_zero _ _ _
  apply intermediate_value_Ioc hp.le hc
  rw [hz] at hl ⊢
  exact ⟨by positivity, by linarith⟩

theorem scaled_of_ratios {x y : Point} (hx : x ≠ 0) (hy : y ≠ 0)
    (h₁ : y.1 / sqrt (radiusSq y) = x.1 / sqrt (radiusSq x))
    (h₂ : y.2 / sqrt (radiusSq y) = x.2 / sqrt (radiusSq x)) :
    ∃ k : ℝ, 0 < k ∧ y = k • x := by
  have hu := sqrt_pos.mpr (radiusSq_pos hx)
  have hv := sqrt_pos.mpr (radiusSq_pos hy)
  refine ⟨_, div_pos hv hu, ?_⟩
  rw [div_eq_div_iff hv.ne' hu.ne'] at h₁ h₂
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> linarith

theorem after_turn {f : Field} (hg : Segment f.eval z T γ) (ht : t ∈ Ioc 0 T)
    (hn : ∀ s ∈ Icc (0:ℝ) T, γ s ≠ 0)
    (he : angle (speedAt f) γ T t = 2*π) :
    ∃ k : ℝ, 0 < k ∧ γ t = k • z := by
  let θ := angle (speedAt f) γ T
  let u := fun s => (γ s).1
  let v := fun s => -(γ s).2
  have hd := hg.angle_deriv (speed_cont f) hn
  have ht' := Ioc_subset_Icc_self ht
  have hr (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < u s^2+v s^2 := by
    simpa [u, v, radiusSq] using radiusSq_pos (hn s hs)
  have hw (s : ℝ) (hs : s ∈ Icc 0 T) :
      speedAt f (γ s) * (u s^2+v s^2) = v s*(f.eval (γ s)).1 - u s*(-(f.eval (γ s)).2) := by
    have hh := div_mul_cancel₀ (cross (γ s) (f.eval (γ s))) (radiusSq_pos (hn s hs)).ne'
    unfold radiusSq at hh
    simp only [speedAt, u, v, neg_sq, radiusSq]
    rw [hh, cross]
    ring
  have hc := fixed_component (g := component u v (fun s => cos (θ s))
      (fun s => -sin (θ s))) ht.1.le (by
    intro s hs
    have ha := Icc_subset_Icc_right ht.2 hs
    have htθ : HasDerivAt θ _ s := hd s ha
    exact zero_component (vel_fst (hg.2 _ ha)) (vel_snd (hg.2 _ ha)).neg
      htθ.cos (by rw [neg_mul]; exact htθ.sin.neg) (hr s ha) (hw s ha))
  have hs := fixed_component (g := component u v (fun s => sin (θ s))
      (fun s => cos (θ s))) ht.1.le (by
    intro s hu
    have ha := Icc_subset_Icc_right ht.2 hu
    have htθ : HasDerivAt θ _ s := hd s ha
    exact zero_component (vel_fst (hg.2 _ ha)) (vel_snd (hg.2 _ ha)).neg
      htθ.sin htθ.cos (hr s ha) (hw s ha))
  rw [← hg.1]
  apply scaled_of_ratios (hn _ (left_mem_Icc.mpr (ht.1.le.trans ht.2))) (hn _ ht')
  · simpa [radiusSq, component, θ, u, v, angle_zero, he] using hc
  · simpa [radiusSq, component, θ, u, v, angle_zero, he, neg_div] using hs

end Disk
end Focal
end PositiveCycles
