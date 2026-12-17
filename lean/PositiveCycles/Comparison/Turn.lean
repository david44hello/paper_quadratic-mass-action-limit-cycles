/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.CutOrder
public import PositiveCycles.Local.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # A radial graph has one turn -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

variable {C lo hi β l h r s t u v : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}

def speed (W : Wing C) (x : ℝ → ℝ) (y : ℝ) := y+C+W.A (x y)

structure Turn (W : Wing C) (l h : ℝ) (x : ℝ → ℝ) (m : ℝ) : Prop where
  leg : Leg W l h x
  inside : m ∈ Ioo l h
  zero : speed W x m = 0

namespace Leg
variable (p : Leg W l h x)
include p

theorem cSpeed : ContinuousOn (speed W x) (Icc l h) :=
  (continuousOn_id.add continuousOn_const).add (W.cA.comp p.cont p.maps)

theorem initial : speed W x l < 0 := by
  rw [speed,p.start,W.atA,add_zero]
  linarith only [p.low]

theorem final : 0 < speed W x h := by
  rw [speed,p.finish,W.atA,add_zero]
  linarith only [p.high]

theorem turning : ∃ m, Turn W l h x m := by
  obtain ⟨m,hm,he⟩ := intermediate_value_Ioo p.length.le p.cSpeed
    (show (0:ℝ) ∈ Ioo (speed W x l) (speed W x h) from ⟨p.initial,p.final⟩)
  exact ⟨m,p,hm,he⟩

theorem crossing (y : ℝ) (hy : y ∈ Icc l h) (he : speed W x y = 0) :
    Slices.Up (speed W x) y := by
  have hb : y ∈ Ioo l h := ⟨hy.1.lt_of_ne (by rintro rfl; exact p.initial.ne he),
    hy.2.lt_of_ne (by rintro rfl; exact p.final.ne' he)⟩
  have hs : HasDerivAt x 0 y := by
    have hh := p.slope _ hb
    rw [show y+C+W.A (x y) = 0 from he,neg_zero,zero_div] at hh
    exact hh
  refine Slices.up_of_pos ?_ he zero_lt_one
  simpa only [mul_zero,add_zero] using!
    ((hasDerivAt_id' y).add_const C).add ((W.dA _ (p.maps hy)).comp y hs)

end Leg

namespace Turn
variable {m : ℝ} (p : Turn W l h x m)
include p

theorem only (ht : t ∈ Icc l h) (he : speed W x t = 0) : t = m :=
  Charts.Local.unique_up ordConnected_Icc p.leg.cSpeed p.leg.crossing ht
    (Ioo_subset_Icc_self p.inside) he p.zero

theorem neg (ht : t ∈ Ico l m) : speed W x t < 0 := by
  by_contra! hn
  have hsub : Icc l t ⊆ Icc l h := Icc_subset_Icc_right (ht.2.trans p.inside.2).le
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc ht.1 (p.leg.cSpeed.mono hsub)
    (show (0:ℝ) ∈ Icc _ _ from ⟨p.leg.initial.le,hn⟩)
  exact (hv.2.trans_lt ht.2).ne (p.only (hsub hv) he)

theorem pos (ht : t ∈ Ioc m h) : 0 < speed W x t := by
  by_contra! hn
  have hsub : Icc t h ⊆ Icc l h := Icc_subset_Icc_left (p.inside.1.trans ht.1).le
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc ht.2 (p.leg.cSpeed.mono hsub)
    (show (0:ℝ) ∈ Icc _ _ from ⟨hn,p.leg.final.le⟩)
  exact (ht.1.trans_le hv.1).ne' (p.only (hsub hv) he)

theorem up : StrictMonoOn x (Icc l m) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (p.leg.cont.mono (Icc_subset_Icc_right p.inside.2.le))
  intro y hy
  rw [interior_Icc] at hy
  have hh : y ∈ Ioo l h := ⟨hy.1,hy.2.trans p.inside.2⟩
  rw [(p.leg.slope _ hh).deriv]
  exact div_pos (neg_pos.mpr (p.neg ⟨hy.1.le,hy.2⟩)) (W.positive _ (p.leg.inside _ hh))

theorem down : StrictAntiOn x (Icc m h) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (p.leg.cont.mono (Icc_subset_Icc_left p.inside.1.le))
  intro y hy
  rw [interior_Icc] at hy
  have hh : y ∈ Ioo l h := ⟨p.inside.1.trans hy.1,hy.2⟩
  rw [(p.leg.slope _ hh).deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (p.pos ⟨hy.1,hy.2.le⟩))
    (W.positive _ (p.leg.inside _ hh))

theorem max (ht : t ∈ Icc l h) : x t ≤ x m := by
  rcases le_total t m with h₁|h₁
  · exact p.up.monotoneOn ⟨ht.1,h₁⟩ (right_mem_Icc.mpr p.inside.1.le) h₁
  · exact p.down.antitoneOn (left_mem_Icc.mpr p.inside.2.le) ⟨h₁,ht.2⟩ h₁

end Turn

end Comparison
end PositiveCycles
