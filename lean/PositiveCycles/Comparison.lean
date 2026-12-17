/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Extent

/-! # Excluding simultaneous nesting on a selected half-line

Near the focus, the two visits to the same primitive level force
opposite strict inequalities for the changes of the two half-squares.
The four-arc comparison on the outer portions rules out these inequalities
once the inner right turn is known to be farther than the left. -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

theorem exclusion : Exclusion := by
  intro C L R lo hi β l h a b x z X Z f hx hz
  obtain ⟨u,T,d,t,ht,hl,hr⟩ := f.cut hx.inner hz.inner
  obtain ⟨m,p⟩ := hx.inner.turning
  obtain ⟨n,q⟩ := hz.inner.turning
  obtain ⟨M,P⟩ := hx.outer.turning
  obtain ⟨N,Q⟩ := hz.outer.turning
  have h₁ := d.reaches p q ht hl hr
  have hm := hx.extent p P
  have hn := hz.extent q Q
  have h₂ := h₁.larger P.extent Q.extent hm hn
  obtain ⟨hL,hR⟩ := h₁.rise P.extent Q.extent hm hn
  have hT := d.first.1
  have hu := h₁.upper_gap (hx.spreadU p P) (hz.spreadU q Q) (p.sameU q) (P.sameU Q)
  have hv := h₁.lower_gap (hx.spreadV p P) (hz.spreadV q Q) (p.sameV q) (P.sameV Q)
  apply hv.not_ge
  exact Turns.compare hT hL hR (p.farther q h₁)
    (d.left.positive_on hT h₂.left_max) (d.right.positive_on hT h₂.right_max)
    h₂.overlap (d.decreasing.mono (Icc_subset_Icc_right h₂.right_max))
    (d.left.arc p h₁.left.1.le hT.le h₁.beforeL)
    (d.left.arc P h₂.left.1.le hT.le h₂.beforeL)
    (d.right.arc q h₁.right.1.le hT.le h₁.beforeR)
    (d.right.arc Q h₂.right.1.le hT.le h₂.beforeR) hu

/-- For a selected focus, two strictly nested Liénard ovals are impossible. -/
theorem unique {f : Field} {p q : Point} {a : ℝ}
    (hf : Cherkas.Regular f p q) (ha : a = p.1 ∨ a = q.1)
    (hs : Levels.Selected f a) : ¬ Cherkas.Nested f a :=
  unique_of_exclusion exclusion hf ha hs

theorem comparison : Cherkas.Comparison := comparison_of_exclusion exclusion

end Comparison

end PositiveCycles
