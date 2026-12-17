/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Local.Zones
public import PositiveCycles.Local.Multiplier
public import PositiveCycles.Examples.Weight
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating the adjusted trace on one complete turn -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Local

open PositiveCycles.Charts.Small

open Examples.Turn

variable {s k t : ℝ} {γ : ℝ → Point}

theorem loop (hs : s ∈ starts) (hz : displacement s = 0) :
    ∃ γ, PeriodicSolution song.field γ (time s) ∧ γ 0 = (s,0) := by
  obtain ⟨γ,h⟩ := segment hs
  have ht := (hit hs).1
  have hh : Segment song.field.eval (s,0) (time s) γ :=
    ⟨h.1,fun _ hu => h.2 _ (Icc_subset_Icc_right ht.2.le hu)⟩
  have he : γ (time s) = (s,0) := by
    rw [← follows h (Ioo_subset_Icc_self ht),endpoint hs,show ret s = s from sub_eq_zero.mp hz]
  obtain ⟨η,hη,ha,_⟩ := repeat_segment ht.1 hh he
    (fun e => (axis_regular hs.1).ne' (congrArg Prod.snd e))
  exact ⟨η,hη,ha⟩

theorem tighter (hs : s ∈ starts) (h : PeriodicSolution song.field γ (time s))
    (h₀ : γ 0 = (s,0)) (ht : t ∈ Icc 0 (time s)) : ρ (γ t) ∈ tight s := by
  have hh : Segment song.field.eval (s,0) 8 γ := ⟨h₀,fun u _ => h.2.2.1 u⟩
  have hu : t ∈ Icc (0:ℝ) 8 := ⟨ht.1,ht.2.trans (hit hs).1.2.le⟩
  have hd (x : ℝ) (_ : x ∈ Icc (0:ℝ) 8) :=
    (radial_motion (h.2.2.1 x)).hasDerivWithinAt (s := Icc (0:ℝ) 8)
  have hb (x : ℝ) (hx : x ∈ Ico (0:ℝ) 8) : ‖dρ (γ x)‖ ≤ 2*s^2/1000 := by
    have he := confinement hs hh (Ico_subset_Icc_self hx) hx.2.le
    rw [Real.norm_eq_abs]
    exact (speed_error (in_disk hs he)).1.trans (div_le_div_of_nonneg_right he.2 (by norm_num))
  have he := norm_image_sub_le_of_norm_deriv_le_segment' hd hb t hu
  simp only [Function.comp_apply,h₀,show ρ (s,0) = s^2 by simp [ρ,R],Real.norm_eq_abs,
    sub_zero,abs_le] at he
  constructor <;> linarith [mul_le_mul_of_nonneg_left hu.2 (sq_nonneg s),sq_nonneg s]

def acc (k : ℝ) (γ : ℝ → Point) (t : ℝ) :=
  logMultiplier song.field γ t + potential (γ t).1 (γ t).2 - k*E (γ t)

theorem acc_deriv (k : ℝ) (h : PeriodicSolution song.field γ (time s)) (t : ℝ) :
    HasDerivAt (acc k γ) (adjusted k (γ t)) t := by
  have hd := h.2.2.1 t
  have he := ((Examples.Isolation.trace_deriv h t).add (potential_along hd)).sub
    ((along hd).const_mul k)
  rw [add_sub_cancel] at he
  exact he

theorem acc_diff (k : ℝ) (h : PeriodicSolution song.field γ (time s)) :
    acc k γ (time s) - acc k γ 0 = logMultiplier song.field γ (time s) := by
  have he : γ (time s) = γ 0 := by simpa using h.2.1 0
  simp only [acc,he,logMultiplier,intervalIntegral.integral_same]
  ring

end Charts.Local
end PositiveCycles
