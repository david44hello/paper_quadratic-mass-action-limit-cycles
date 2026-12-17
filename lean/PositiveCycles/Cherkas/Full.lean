/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Splice
public import PositiveCycles.Cherkas.Leg
import Mathlib.Tactic.Linarith

/-! # Both branches span the global range of heights -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

variable {f : Field} {p q : Point} {a s l h : ℝ} {C : Orbit} {x : ℝ → ℝ}

theorem Branch.height (g : Branch f a s C l h x) {r : ℝ} (hr : r ∈ Icc l h) :
    r ∈ heights f C := by
  refine ⟨_,g.path r hr,?_⟩
  simp [point]

theorem Loop.full (g : Loop f a s C) :
    ∃ l h x, Branch f a s C l h x ∧ IsLeast (heights f C) l ∧ IsGreatest (heights f C) h := by
  have hk := g.py.compact_of_continuous g.period.ne' g.cy
  obtain ⟨_,⟨u,rfl⟩,hl⟩ := hk.exists_isLeast (range_nonempty _)
  obtain ⟨_,⟨v,rfl⟩,hh⟩ := hk.exists_isGreatest (range_nonempty _)
  obtain ⟨t,x,hx⟩ := g.from_low (u := u) (fun r => hl (mem_range_self r))
  obtain ⟨r,z,hz⟩ := g.to_high (v := v) (fun t => hh (mem_range_self t))
  have hu : IsLeast (heights f C) (g.y u) := by rw [← g.image]; exact ⟨mem_range_self _,hl⟩
  have hv : IsGreatest (heights f C) (g.y v) := by rw [← g.image]; exact ⟨mem_range_self _,hh⟩
  obtain ⟨w,hw⟩ := hx.bridge hz g.signed (hu.2 (hz.height (left_mem_Icc.mpr hz.length.le)))
    (hv.2 (hx.height (right_mem_Icc.mpr hx.length.le)))
  exact ⟨_,_,w,hw,hu,hv⟩

theorem both_branches (hf : Regular f p q) (ha : a = p.1 ∨ a = q.1)
    (hc : Circuit (damp f) (force f) a C) :
    ∃ l h x z, Branch f a 1 C l h x ∧ Branch f a (-1) C l h z := by
  obtain ⟨g⟩ := loop hf ha hc (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = -1)
  obtain ⟨G⟩ := loop hf ha hc (Or.inr rfl : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1)
  obtain ⟨l,h,x,hx,hl,hh⟩ := g.full
  obtain ⟨L,H,z,hz,hL,hH⟩ := G.full
  rw [hL.unique hl,hH.unique hh] at hz
  exact ⟨l,h,x,z,hx,hz⟩

theorem oval {z : ℝ → ℝ} (hx : Branch f a 1 C l h x) (hz : Branch f a (-1) C l h z) :
    Oval f a l h x z := by
  refine ⟨hx.toGraph,hz.toGraph,fun y hy => ?_,fun y hy => ?_⟩
  · linarith only [hx.width y hy]
  · linarith only [hz.width y hy]

end Cherkas
end PositiveCycles
