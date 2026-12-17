/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Ray
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Tactic.Linarith

/-! # Lifting a plane curve through a crossing of the positive ray

With the initial angle zero, the crossing signs force a positive increment.
If the positive ray is not hit between the endpoints, the increment cannot
exceed one full turn.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Real Slices

variable {u : ℝ → ℂ} {T : ℝ}

theorem lift_from_ray (hc : Continuous u) (hn : ∀ t, u t ≠ 0)
    (hr : 0 < (u 0).re) (hi : (u 0).im = 0) :
    ∃ g : ℝ → ℂ, Continuous g ∧ (g 0).im = 0 ∧ ∀ t, Complex.exp (g t) = u t := by
  let p : C(ℝ, {w : ℂ // w ≠ 0}) := ⟨fun t => ⟨_, hn t⟩, hc.subtype_mk _⟩
  obtain ⟨g, ⟨hg, he⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts p 0
    (Complex.log (u 0)) (Subtype.ext (Complex.exp_log (hn 0)))
  refine ⟨g, g.continuous, ?_, fun t => congrArg Subtype.val (congrFun he t)⟩
  have hu : u 0 = ((u 0).re : ℂ) := Complex.ext rfl hi
  rw [hg, hu, ← Complex.ofReal_log hr.le, Complex.ofReal_im]

theorem one_angle {a : ℝ → ℝ} (ht : 0 < T) (hc : Continuous a) (hz : a 0 = 0)
    (hu : Up a 0) (hv : Up (fun t => a t - a T) T)
    (hn : ∀ t ∈ Ioo 0 T, a t = 0 ∨ a t = 2*π → False) :
    a T ∈ Ioc 0 (2*π) := by
  constructor
  · by_contra! he
    obtain ⟨x, hx, h₀, h₁⟩ := (hu.2.and (eventually_mem_nhdsWithin.and
      ((eventually_lt_nhds (half_pos ht)).filter_mono nhdsWithin_le_nhds))).exists
    obtain ⟨y, hy, h₂, h₃⟩ := (hv.1.and (eventually_mem_nhdsWithin.and
      ((eventually_gt_nhds (half_lt_self ht)).filter_mono nhdsWithin_le_nhds))).exists
    have hxy : x < y := h₁.trans h₃
    obtain ⟨t, h, ha⟩ := intermediate_value_Icc' hxy.le hc.continuousOn
      (show (0:ℝ) ∈ Icc (a y) (a x) from ⟨(sub_neg.mp hy).le.trans he, hx.le⟩)
    exact hn t ⟨lt_of_lt_of_le h₀ h.1, lt_of_le_of_lt h.2 h₂⟩ (.inl ha)
  · by_contra! he
    obtain ⟨t, h, ha⟩ := intermediate_value_Icc ht.le hc.continuousOn
      (show 2*π ∈ Icc (a 0) (a T) from ⟨hz.le.trans two_pi_pos.le, he.le⟩)
    have h₀ := h.1.lt_of_ne fun e => two_pi_pos.ne (hz.symm.trans (e.symm ▸ ha))
    have h₁ := h.2.lt_of_ne fun e => he.ne' (e ▸ ha)
    exact hn t ⟨h₀, h₁⟩ (.inr ha)

end Coverage
end PositiveCycles
