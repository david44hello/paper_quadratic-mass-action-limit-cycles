/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Generic.LineCount
public import PositiveCycles.Generic.Cubic
import Mathlib.Tactic.NormNum

/-! # Four simple finite intersections for every regular pair of conics -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Conics

namespace Form

def FourPoints (A B : Form ℂ) :=
  ∃ E : Finset Z, E.card = 4 ∧ ∀ z, intersects A B z ↔ z ∈ E

variable {A B : Form ℂ}

theorem Regular.count_split (h : A.Regular B) (hs : A.Splits) : A.FourPoints B := by
  classical
  obtain ⟨l,m,c,hc,he⟩ := hs
  have hz (z) : A.lower z = 0 ↔ l.eval z = 0 ∨ m.eval z = 0 := by
    rw [← mul_eq_zero,← he,mul_eq_zero,or_iff_right hc]
  obtain ⟨E,hE,h₁⟩ := h.line_count l (fun z h => (hz z).mpr (Or.inl h))
  obtain ⟨F,hF,h₂⟩ := h.line_count m (fun z h => (hz z).mpr (Or.inr h))
  have hd : Disjoint E F := by
    apply Finset.disjoint_left.mpr
    intro z hx hy
    exact h.no_both hc he z ((h₁ z).mp hx).1 ((h₂ z).mp hy).1 ((h₁ z).mp hx).2
  refine ⟨E ∪ F,by rw [Finset.card_union_of_disjoint hd,hE,hF],?_⟩
  intro z
  rw [Finset.mem_union,h₁,h₂,intersects,hz,or_and_right]

theorem Regular.count (h : A.Regular B) : A.FourPoints B := by
  rcases singular_member A B with hb|⟨t,ht⟩
  · obtain ⟨E,hE,he⟩ := h.swap.count_split (h.swap.split hb)
    exact ⟨E,hE,fun z => (and_comm (a := A.lower z = 0) (b := B.lower z = 0)).trans (he z)⟩
  obtain ⟨E,hE,he⟩ := (h.add t).count_split ((h.add t).split ht)
  exact ⟨E,hE,fun z => (intersects_add _ _ t z).symm.trans (he z)⟩

end Form

theorem bezout {f : Field} (hi : NoInfinity f) (ht : Transverse f) : Four f := by
  obtain ⟨E,hE,he⟩ := (regular hi ht).count
  exact ⟨E,hE,fun z => (common_iff f z).trans (he z)⟩

theorem example_generic : Generic examplePair := by
  have hi : NoInfinity examplePair := (infinity_iff _).mpr (by norm_num [resultant,examplePair])
  have ht : Transverse examplePair := by
    intro z hz
    have hx : z.1 ≠ 0 := by
      intro he
      have h := hz.1
      norm_num [eval,examplePair,he] at h
    have hy : z.2 ≠ 0 := by
      intro he
      have h := hz.2
      norm_num [eval,examplePair,he] at h
    simp [jac,dx,dy,examplePair,hx,hy]
  exact ⟨hi,ht,bezout hi ht⟩

end Conics
end PositiveCycles
