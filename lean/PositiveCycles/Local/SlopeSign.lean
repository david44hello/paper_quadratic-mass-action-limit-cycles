/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Local.Accumulation
public import PositiveCycles.Local.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # Every crossing of the return displacement has the prescribed direction -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Local

open PositiveCycles.Charts.Small

open Real

variable {s k : ℝ}

theorem upwards (hs : s ∈ starts) (hz : displacement s = 0)
    (hp : ∀ z, ρ z ∈ tight s → 0 < adjusted k z) : Slices.Up displacement s := by
  obtain ⟨γ,h,h₀⟩ := loop hs hz
  have hd := acc_deriv k h
  have hm : StrictMonoOn (acc k γ) (Icc 0 (time s)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hd t).deriv]
    exact hp _ (tighter hs h h₀ (interior_subset ht))
  have he := hm (left_mem_Icc.mpr h.1.le) (right_mem_Icc.mpr h.1.le) h.1
  apply Slices.up_of_pos (displacement_deriv hs hz h h₀) hz
  rw [sub_pos,one_lt_exp_iff,← acc_diff k h]
  exact sub_pos.mpr he

theorem downwards (hs : s ∈ starts) (hz : displacement s = 0)
    (hn : ∀ z, ρ z ∈ tight s → adjusted k z < 0) :
    Slices.Up (fun t => -displacement t) s := by
  obtain ⟨γ,h,h₀⟩ := loop hs hz
  have hd := acc_deriv k h
  have hm : StrictAntiOn (acc k γ) (Icc 0 (time s)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hd t).deriv]
    exact hn _ (tighter hs h h₀ (interior_subset ht))
  have he := hm (left_mem_Icc.mpr h.1.le) (right_mem_Icc.mpr h.1.le) h.1
  apply Slices.up_of_pos (displacement_deriv hs hz h h₀).neg (neg_eq_zero.mpr hz)
  rw [neg_pos,sub_neg,exp_lt_one_iff,← acc_diff k h]
  exact sub_neg.mpr he

theorem up_first (hs : s ∈ starts) (hz : displacement s = 0) (hh : s ≤ 1/10^60) :
    Slices.Up displacement s :=
  upwards hs hz (k := (3/2)/s^2) fun _ ht => first hs hh ht

theorem down_middle (hs : s ∈ starts) (hz : displacement s = 0)
    (hl : 1/10^60 ≤ s) (hh : s ≤ 1/10^15) : Slices.Up (fun t => -displacement t) s :=
  downwards hs hz (k := (5/2)/s^2) fun _ ht => middle hs hl hh ht

theorem up_last (hs : s ∈ starts) (hz : displacement s = 0) (hl : 1/10^15 ≤ s) :
    Slices.Up displacement s :=
  upwards hs hz (k := (7/2)/s^2) fun _ ht => last hs hl ht

end Charts.Local
end PositiveCycles
