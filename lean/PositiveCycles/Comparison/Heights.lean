/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Turn

/-! # Height at a prescribed radius on either portion of a leg -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

open Lienard
variable {C l h r t : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}
variable {m n b σ : ℝ} {y w : ℝ → ℝ}

namespace Turn
variable (p : Turn W l h x m)
include p

theorem extent : x m ∈ Ioc 0 W.M := p.leg.inside m p.inside

theorem lower_exists : ∃ y, Sync 0 (x m) l m id x y := by
  have hc := p.leg.cont.mono (Icc_subset_Icc_right p.inside.2.le)
  refine sync_exists continuousOn_id hc p.up.injOn ?_
  intro t ht
  exact intermediate_value_Icc p.inside.1.le hc (by rwa [p.leg.start])

theorem upper_exists : ∃ y, Sync 0 (x m) m h id x y := by
  have hc := p.leg.cont.mono (Icc_subset_Icc_left p.inside.1.le)
  refine sync_exists continuousOn_id hc p.down.injOn ?_
  intro t ht
  exact intermediate_value_Icc' p.inside.2.le hc (by rwa [p.leg.finish])

def lower := p.lower_exists.choose
def upper := p.upper_exists.choose

theorem lo : Sync 0 (x m) l m id x p.lower := p.lower_exists.choose_spec
theorem hi : Sync 0 (x m) m h id x p.upper := p.upper_exists.choose_spec

theorem xlo (ht : t ∈ Icc 0 (x m)) : x (p.lower t) = t := p.lo.eq _ ht
theorem xhi (ht : t ∈ Icc 0 (x m)) : x (p.upper t) = t := p.hi.eq _ ht

theorem lower_mono : StrictMonoOn p.lower (Icc 0 (x m)) := by
  intro r hr t ht h
  apply (p.up.lt_iff_lt (p.lo.into hr) (p.lo.into ht)).mp
  rwa [p.xlo hr,p.xlo ht]

theorem upper_anti : StrictAntiOn p.upper (Icc 0 (x m)) := by
  intro r hr t ht h
  apply (p.down.lt_iff_gt (p.hi.into hr) (p.hi.into ht)).mp
  rwa [p.xhi hr,p.xhi ht]

theorem ends : p.lower 0 = l ∧ p.upper 0 = h := by
  have he := left_mem_Icc.mpr p.extent.1.le
  exact ⟨p.up.injOn (p.lo.into he) (left_mem_Icc.mpr p.inside.1.le)
    ((p.xlo he).trans p.leg.start.symm),p.down.injOn (p.hi.into he)
    (right_mem_Icc.mpr p.inside.2.le) ((p.xhi he).trans p.leg.finish.symm)⟩

theorem joint : p.lower (x m) = m ∧ p.upper (x m) = m := by
  have he := right_mem_Icc.mpr p.extent.1.le
  exact ⟨p.up.injOn (p.lo.into he) (right_mem_Icc.mpr p.inside.1.le) (p.xlo he),
    p.down.injOn (p.hi.into he) (left_mem_Icc.mpr p.inside.2.le) (p.xhi he)⟩

theorem band (ht : t ∈ Icc l h) (hr : r ∈ Icc 0 (x m)) :
    r ≤ x t ↔ p.lower r ≤ t ∧ t ≤ p.upper r := by
  have hl := p.lo.into hr
  have hh := p.hi.into hr
  rcases le_total t m with h₁|h₁
  · have he := p.up.le_iff_le hl (show t ∈ Icc l m from ⟨ht.1,h₁⟩)
    rw [p.xlo hr] at he
    exact he.trans (and_iff_left (h₁.trans hh.1)).symm
  · have he := p.down.le_iff_ge hh (show t ∈ Icc m h from ⟨h₁,ht.2⟩)
    rw [p.xhi hr] at he
    exact he.trans (and_iff_right (hl.2.trans h₁)).symm

theorem strict_band (ht : t ∈ Icc l h) (hr : r ∈ Icc 0 (x m)) (hx : r < x t) :
    p.lower r < t ∧ t < p.upper r := by
  obtain ⟨hl,hh⟩ := (p.band ht hr).mp hx.le
  exact ⟨hl.lt_of_ne fun he => hx.ne ((p.xlo hr).symm.trans (congrArg x he)),
    hh.lt_of_ne fun he => hx.ne ((p.xhi hr).symm.trans (congrArg x he.symm))⟩

end Turn

end Comparison
end PositiveCycles
