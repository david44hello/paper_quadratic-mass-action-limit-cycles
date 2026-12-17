/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The potential radius gives a full half-square graph on the height interval -/

@[expose] public section
noncomputable section
namespace PositiveCycles.GraphFrame
open Set Filter Topology Plane Cherkas Escape

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

theorem full_graph (hf : Canonical f p q) (ha : a = p.1 ∨ a = q.1)
    (hs : s = 1 ∨ s = -1) (hm : Matches f a s φ) (b : Branch f a s C l h x) :
    Full φ (h - primitive f a) (primitive f a - l) (sideMap f a x) := by
  let T := primitive f a
  have inside (w : ℝ) (hw : w ∈ Icc (-(h-T)) (T-l)) : T-w ∈ Icc l h :=
    ⟨by linarith only [hw.2],by linarith only [hw.1]⟩
  have inner (w : ℝ) (hw : w ∈ Ioo (-(h-T)) (T-l)) : T-w ∈ Ioo l h :=
    ⟨by linarith only [hw.2],by linarith only [hw.1]⟩
  have slope (w : ℝ) (hw : w ∈ Ioo (-(h-T)) (T-l)) :
      HasDerivAt (Turns.half (sideMap f a x)) (φ (sideMap f a x w) - w) w := by
    have hi := inner w hw
    have hx := b.side _ (Ioo_subset_Icc_self hi)
    have hne := right_ne_zero_of_mul ((restoring hf ha).2 _ hx (below b hi)).ne'
    have hd := ((potential_deriv f hx).comp _ (b.slope _ hi)).comp w
      ((hasDerivAt_id' w).const_sub T)
    have he : (potential f a ∘ x) ∘ (fun t => T-t) =ᶠ[𝓝 w] Turns.half (sideMap f a x) := by
      filter_upwards [Ioo_mem_nhds hw.1 hw.2] with t ht
      have hn := GraphFrame.potential_nonneg hf ha (b.side _ (inside _ (Ioo_subset_Icc_self ht)))
      change potential f a (x (T-t)) = (Real.sqrt (2*potential f a (x (T-t))))^2/2
      rw [Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn)]
      ring
    rw [show φ (sideMap f a x w) = primitive f a - primitive f (x (T-w)) from
      hm _ hx (b.width _ hi)]
    apply HasDerivAt.congr_of_eventuallyEq _ he.symm
    convert! hd using 1
    rw [mul_div_cancel₀ _ hne]
    change _ = (_ - (primitive f a - w)) * -1
    ring
  have co : ContinuousOn (sideMap f a x) (Icc (-(h-T)) (T-l)) := by
    have he := (Balance.continuous_potential b.toGraph).comp
      (show ContinuousOn (fun w => T-w) (Icc (-(h-T)) (T-l)) by fun_prop)
      (fun w hw => inside w hw)
    exact (continuousOn_const.mul he).sqrt
  refine ⟨⟨co,fun _ _ => Real.sqrt_nonneg _,?_,slope⟩,sub_pos.mpr b.low,sub_pos.mpr b.high,?_,?_⟩
  · rw [sideMap,sub_sub_cancel,b.start,radius_eq]
  · rw [sideMap,show primitive f a - -(h-primitive f a) = h by ring,b.finish,radius_eq]
  · intro w hw
    have hi := inner w hw
    have hne := focus_ne hf ha
    have hh := radius_strict hf ha hs (mul_self_pos.mpr hne)
      (b.side _ (Ioo_subset_Icc_self hi)) (by simp) (by simpa using b.width _ hi)
    rwa [radius_eq] at hh

end PositiveCycles.GraphFrame
