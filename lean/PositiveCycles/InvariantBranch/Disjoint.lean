/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Envelope
public import PositiveCycles.InvariantBranch.Full
public import PositiveCycles.InvariantBranch.Rays
import Mathlib.Tactic.Linarith

/-! # A single periodic image for the normalized model -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

namespace Loop

variable {m : Model} {S D : Orbit} {l : Radius m (-1)} {r : Radius m 1}

theorem branches (g : Loop m S)
    (hl : ∀ z ∈ S, (radial (-1) z).1 ≤ l.M)
    (hr : ∀ z ∈ S, (radial 1 z).1 ≤ r.M) :
    ∃ a b x y, Branch l.wing (radial (-1) '' S) a b x ∧ Branch r.wing (radial 1 '' S) a b y := by
  obtain ⟨p⟩ := g.journey l (.inr rfl) hl
  obtain ⟨q⟩ := g.journey r (.inl rfl) hr
  obtain ⟨a,b,x,hx,ha,hb⟩ := p.full
  obtain ⟨u,v,y,hy,hu,hv⟩ := q.full
  rw [radial_height] at ha hb hu hv
  rw [hu.unique ha,hv.unique hb] at hy
  exact ⟨a,b,x,y,hx,hy⟩

theorem impossible (g : Loop m S) (G : Loop m D) (ha : 0 < m.h 1) (hd : Disjoint S D) :
    False := by
  obtain ⟨l,h₁,h₂⟩ := envelope g G ha (Or.inr rfl : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1)
  obtain ⟨r,h₃,h₄⟩ := envelope g G ha (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = -1)
  obtain ⟨a,b,x,z,hx,hz⟩ := g.branches (l := l) (r := r) h₁ h₃
  obtain ⟨u,v,X,Z,hX,hZ⟩ := G.branches (l := l) (r := r) h₂ h₄
  have hh := Model.criterion l r
  have hd₁ := radial_disjoint l.ne hd
  have hd₂ := radial_disjoint r.ne hd
  rcases lt_trichotomy u a with h|h|h
  · exact hh.exclusion (hx.ordered hX hd₁ h) (hz.ordered hZ hd₂ h)
  · subst u
    have hleft := hx.path a (left_mem_Icc.mpr hx.toLeg.length.le)
    have hright := hX.path a (left_mem_Icc.mpr hX.toLeg.length.le)
    rw [hx.start] at hleft
    rw [hX.start] at hright
    exact disjoint_left.mp hd₁ hleft hright
  · exact hh.exclusion (hX.ordered hx hd₁.symm h) (hZ.ordered hz hd₂.symm h)

end Loop

end InvariantBranch
end PositiveCycles
