/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Family
import Mathlib.Tactic.Ring

/-! # A fixed field and its species exchange have the same determinant signs -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

variable {f : Field} {z w : Point} {d : Diagram}

theorem pos_swap (hz : PosEq f.exchange z) : PosEq f z.swap := by
  have he := hz.2
  rw [Equilibrium,Field.exchange_eval] at he
  exact ⟨⟨hz.1.2,hz.1.1⟩,by simpa [Equilibrium] using congrArg Prod.swap he⟩

theorem fields_iff : f ∈ Fields (Class d) ↔ f ∈ Family d ∨ f.exchange ∈ Family d := by
  rw [Fields,Class,sUnion_insert,sUnion_singleton,mem_union,mem_image]
  constructor
  · rintro (h|⟨g,hg,rfl⟩)
    · exact .inl h
    · exact .inr hg
  rintro (h|h)
  · exact .inl h
  · exact .inr ⟨_,h,Field.exchange_exchange f⟩

theorem same_sign_cases (P : ℝ → Prop) :
    (∃ g ∈ Fields (Class d), ∃ p, PosEq g p ∧ P (g.det p)) ↔
    ∃ g ∈ Family d, ∃ p, PosEq g p ∧ P (g.det p) := by
  constructor
  · rintro ⟨g,hg,p,hp,h⟩
    rcases fields_iff.mp hg with hu|hu
    · exact ⟨g,hu,p,hp,h⟩
    · exact ⟨g.exchange,hu,p.swap,pos_swap (f := g.exchange) hp,by simpa [Field.exchange_det] using h⟩
  rintro ⟨g,hg,p,hp,h⟩
  exact ⟨g,fields_iff.mpr (.inl hg),p,hp,h⟩

theorem pair_cases (hf : f ∈ Fields (Class d)) (hz : PosEq f z) (hw : PosEq f w) (hne : z ≠ w) :
    ∃ g ∈ Family d, ∃ a b, PosEq g a ∧ PosEq g b ∧ a ≠ b ∧ g.det a = f.det z ∧ g.det b = f.det w := by
  rcases fields_iff.mp hf with h|h
  · exact ⟨f,h,z,w,hz,hw,hne,rfl,rfl⟩
  · exact ⟨f.exchange,h,z.swap,w.swap,pos_swap (f := f.exchange) hz,pos_swap (f := f.exchange) hw,
      fun he => hne (by simpa using congrArg Prod.swap he),
      by simp [Field.exchange_det],by simp [Field.exchange_det]⟩

end Census
end PositiveCycles
