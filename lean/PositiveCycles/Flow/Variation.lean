/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.Family
import Mathlib.Algebra.Order.ToIntervalMod

/-! # Endpoint variations of a periodic solution at its original period -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology
open scoped ContDiff

open Variation

variable {f : Field} {γ : ℝ → Point} {T : ℝ} {X : Field → Point → ℝ → Point}

theorem terminal_rotation (h : PeriodicSolution f γ T) (hx : AnalyticFlowAt f γ T X)
    (H : Field) (hr : Rotates f H (range γ)) :
    ∃ w : Point, 0 < cross (f.eval (γ 0)) w ∧
      HasDerivAt (fun s => X (pencil f H s) (γ 0) T) w 0 := by
  obtain ⟨w,he,hw⟩ := pencil_start h hx H
  refine ⟨w,?_,hw⟩
  rw [he]
  apply mul_pos (Real.exp_pos _)
  apply intervalIntegral.integral_pos h.1 (weighted_continuous h H).continuousOn
  · intro t _
    exact mul_nonneg (Real.exp_pos _).le (hr.1 _ (mem_range_self t))
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := hr.2
  let t := toIcoMod h.1 0 s
  have ht : t ∈ Icc 0 T := Ico_subset_Icc_self (toIcoMod_mem_Ico' h.1 s)
  have ht' : γ t = γ s := h.2.1.sub_zsmul_eq _
  exact ⟨t,ht,mul_pos (Real.exp_pos _) (by rw [force,ht']; exact hs)⟩

theorem terminal_section (h : PeriodicSolution f γ T) (hx : AnalyticFlowAt f γ T X)
    (v : Point) :
    ∃ w : Point, cross (f.eval (γ 0)) w =
      Real.exp (logMultiplier f γ T) * cross (f.eval (γ 0)) v ∧
      HasDerivAt (fun s => X f (SectionPoint (γ 0) v s) T) w 0 := by
  let Z : Field := ⟨⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩⟩
  have hp (s : ℝ) : pencil f Z s = f := by simp [Z,pencil,Quad.pencil]
  have hzero (t : ℝ) : weighted f Z γ t = 0 := by
    simp [weighted,force,cross,Field.eval,Quad.eval,Z]
  obtain ⟨w,he,hw⟩ := terminal_formula h hx Z v
  refine ⟨w,?_,?_⟩
  · simpa [hzero] using he
  · simpa only [hp] using hw

end PositiveCycles
