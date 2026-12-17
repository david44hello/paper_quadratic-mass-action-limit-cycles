/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Branch
import Mathlib.Tactic.Linarith

/-! # Interlacing and strict containment of branches -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

namespace Branch

variable {f : Field} {a s l h L H u v : ℝ} {C D : Orbit} {x X : ℝ → ℝ}

def w (s a : ℝ) (x : ℝ → ℝ) (y : ℝ) := s*(a-x y)

theorem length (g : Branch f a s C l h x) : l < h := g.low.trans g.high

theorem cw (g : Branch f a s C l h x) : ContinuousOn (w s a x) (Icc l h) :=
  continuousOn_const.mul (continuousOn_const.sub g.cont)

theorem lower (g : Branch f a s C l h x) : w s a x l = 0 := by simp [w,g.start]
theorem upper (g : Branch f a s C l h x) : w s a x h = 0 := by simp [w,g.finish]

theorem meet (g : Branch f a s C l h x) (G : Branch f a s D L H X) (hs : s ≠ 0)
    (hu : u ≤ v) (hg : Icc u v ⊆ Icc l h) (hG : Icc u v ⊆ Icc L H)
    (ha : w s a x u ≤ w s a X u) (hb : w s a X v ≤ w s a x v) :
    ∃ y ∈ Icc u v, x y = X y := by
  have hc := (g.cw.mono hg).sub (G.cw.mono hG)
  obtain ⟨y,hy,hz⟩ := intermediate_value_Icc hu hc
    (show (0:ℝ) ∈ Icc (w s a x u - w s a X u) (w s a x v - w s a X v) from
      ⟨sub_nonpos.mpr ha,sub_nonneg.mpr hb⟩)
  have he : a-x y = a-X y := mul_left_cancel₀ hs (sub_eq_zero.mp hz)
  exact ⟨y,hy,by linarith⟩

theorem cross (g : Branch f a s C l h x) (G : Branch f a s D L H X) (hs : s ≠ 0)
    (hl : L < l) (hh : H < h) :
    ∃ y ∈ Ioo l H, x y = X y := by
  have h₀ := g.low.trans G.high
  have h₁ : w s a x l < w s a X l := g.lower.trans_lt (G.width _ ⟨hl,h₀⟩)
  have h₂ : w s a X H < w s a x H := G.upper.trans_lt (g.width _ ⟨h₀,hh⟩)
  obtain ⟨y,hy,he⟩ := g.meet G hs h₀.le (Icc_subset_Icc le_rfl hh.le)
    (Icc_subset_Icc hl.le le_rfl) h₁.le h₂.le
  refine ⟨y,⟨hy.1.lt_of_ne ?_,hy.2.lt_of_ne ?_⟩,he⟩
  · rintro rfl
    exact h₁.ne (by unfold w; rw [he])
  · rintro rfl
    exact h₂.ne (by unfold w; rw [he])

theorem ordered (g : Branch f a s C l h x) (G : Branch f a s D L H X)
    (hs : s ≠ 0) (hd : Disjoint C D) (hl : L < l) :
    h < H ∧ ∀ y ∈ Icc l h, w s a x y < w s a X y := by
  have sep (y : ℝ) (hy : y ∈ Icc l h) (hy' : y ∈ Icc L H) (he : x y = X y) : False := by
    have hc := g.path _ hy
    rw [he] at hc
    exact disjoint_left.mp hd hc (G.path y hy')
  have hh : h < H := by
    rcases lt_trichotomy h H with ht|ht|ht
    · exact ht
    · subst H
      exact (sep _ (right_mem_Icc.mpr g.length.le) (right_mem_Icc.mpr G.length.le)
        (g.finish.trans G.finish.symm)).elim
    obtain ⟨y,hy,he⟩ := g.cross G hs hl ht
    exact (sep y ⟨hy.1.le,(hy.2.trans ht).le⟩ ⟨(hl.trans hy.1).le,hy.2.le⟩ he).elim
  refine ⟨hh,?_⟩
  intro y hy
  by_contra! hn
  have h₁ : w s a x l < w s a X l := g.lower.trans_lt (G.width _ ⟨hl,g.length.trans hh⟩)
  have hx := Icc_subset_Icc (le_refl l) hy.2
  have hX := Icc_subset_Icc hl.le (hy.2.trans hh.le)
  obtain ⟨z,hz,he⟩ := g.meet G hs hy.1 hx hX h₁.le hn
  exact sep z (hx hz) (hX hz) he

end Branch

end Cherkas
end PositiveCycles
