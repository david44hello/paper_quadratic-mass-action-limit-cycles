/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Journey
import Mathlib.Tactic.Linarith

/-! # Interlacing and strict order of branches in the radius coordinate -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Comparison

namespace Branch

variable {W : Wing 0} {S D : Orbit} {l h L H u v : ℝ} {x X : ℝ → ℝ}

theorem meet (g : Branch W S l h x) (G : Branch W D L H X)
    (hu : u ≤ v) (hg : Icc u v ⊆ Icc l h) (hG : Icc u v ⊆ Icc L H)
    (ha : x u ≤ X u) (hb : X v ≤ x v) :
    ∃ y ∈ Icc u v, x y = X y := by
  obtain ⟨y,hy,hz⟩ := intermediate_value_Icc hu ((g.cont.mono hg).sub (G.cont.mono hG))
    (show (0:ℝ) ∈ Icc (x u-X u) (x v-X v) from ⟨sub_nonpos.mpr ha,sub_nonneg.mpr hb⟩)
  exact ⟨y,hy,sub_eq_zero.mp hz⟩

theorem cross (g : Branch W S l h x) (G : Branch W D L H X)
    (hl : L < l) (hh : H < h) :
    ∃ y ∈ Ioo l H, x y = X y := by
  have h₀ := g.low.trans G.high
  have h₁ : x l < X l := g.start.trans_lt (G.inside _ ⟨hl,h₀⟩).1
  have h₂ : X H < x H := G.finish.trans_lt (g.inside _ ⟨h₀,hh⟩).1
  obtain ⟨y,hy,he⟩ := g.meet G h₀.le (Icc_subset_Icc le_rfl hh.le)
    (Icc_subset_Icc hl.le le_rfl) h₁.le h₂.le
  refine ⟨y,⟨hy.1.lt_of_ne ?_,hy.2.lt_of_ne ?_⟩,he⟩
  · rintro rfl
    exact h₁.ne he
  · rintro rfl
    exact h₂.ne he.symm

theorem ordered (g : Branch W S l h x) (G : Branch W D L H X)
    (hd : Disjoint S D) (hl : L < l) : Layers W l h L H x X := by
  have sep (y : ℝ) (hy : y ∈ Icc l h) (hy' : y ∈ Icc L H) (he : x y = X y) : False := by
    have hc := g.path _ hy
    rw [he] at hc
    exact disjoint_left.mp hd hc (G.path y hy')
  have hh : h < H := by
    rcases lt_trichotomy h H with ht|ht|ht
    · exact ht
    · subst H
      exact (sep _ (right_mem_Icc.mpr g.toLeg.length.le) (right_mem_Icc.mpr G.toLeg.length.le)
        (g.finish.trans G.finish.symm)).elim
    obtain ⟨y,hy,he⟩ := g.cross G hl ht
    exact (sep y ⟨hy.1.le,(hy.2.trans ht).le⟩ ⟨(hl.trans hy.1).le,hy.2.le⟩ he).elim
  refine ⟨g.toLeg,G.toLeg,hl,hh,?_⟩
  intro y hy
  by_contra! hn
  have h₁ : x l < X l := g.start.trans_lt (G.inside _ ⟨hl,g.toLeg.length.trans hh⟩).1
  have hx := Icc_subset_Icc (le_refl l) hy.2
  have hX := Icc_subset_Icc hl.le (hy.2.trans hh.le)
  obtain ⟨z,hz,he⟩ := g.meet G hy.1 hx hX h₁.le hn
  exact sep z (hx hz) (hX hz) he

end Branch

end InvariantBranch
end PositiveCycles
