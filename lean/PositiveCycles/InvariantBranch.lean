/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Nonzero
public import PositiveCycles.InvariantBranch.Perturb

/-! # At most one limit cycle in a quadratic field with a proper invariant line -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Four Charts

variable {f : Field} {p q : Point}

theorem nest (hn : Normal f) (a : ℝ) : (Nest f (a,0)).Subsingleton := by
  by_contra h
  obtain ⟨g,hg,hd,hh⟩ := perturb hn h
  exact hh (nonzero hg hd)

theorem normal_bound (hn : Normal f) : AtMostOne f := by
  intro C hC D hD
  change LimitCycle f C at hC
  change LimitCycle f D at hD
  obtain ⟨p,hp,_⟩ := (unique_focus hC.1).1
  obtain ⟨q,hq,_⟩ := (unique_focus hD.1).1
  have hc : C ∈ Nest f p := ⟨hC,hp⟩
  have hd : D ∈ Nest f q := ⟨hD,hq⟩
  obtain rfl := shared hn hc hd
  obtain ⟨a,b⟩ := p
  have hb : b = 0 := (axis hn hc).2
  subst b
  exact nest hn a hc hd

/-- All isolated periodic images in the full plane are counted, including
those on the same side of the line and those surrounding a weak focus. -/
theorem line_bound {l : Line} (hl : l.proper) (hi : Invariant f l) :
    AtMostOne f := by
  intro C hC D hD
  change LimitCycle f C at hC
  change LimitCycle f D at hD
  obtain ⟨p,hp,_⟩ := (unique_focus hC.1).1
  obtain ⟨q,hq,_⟩ := (unique_focus hD.1).1
  have hc : C ∈ Nest f p := ⟨hC,hp⟩
  have hd : D ∈ Nest f q := ⟨hD,hq⟩
  obtain ⟨L,w,hn,_⟩ := normalize hl hi hc
  have he := normal_bound hn (pull_nest L w f hc).1 (pull_nest L w f hd).1
  exact (Set.image_injective.mpr (frame L w).symm.injective) he

/-- The invariant second branch of the isocline through two foci. -/
theorem unique (I : Isocline f p q) (_hne : p ≠ q)
    (_hp : Focus f p) (_hq : Focus f q) (hi : Invariant f I.divider) :
    AtMostOne f :=
  line_bound I.divider_proper hi

end InvariantBranch
end PositiveCycles
