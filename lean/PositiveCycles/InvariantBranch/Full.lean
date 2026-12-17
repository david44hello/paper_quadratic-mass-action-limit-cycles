/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Leg
public import PositiveCycles.InvariantBranch.Order
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Joining two monotone portions across the entire height interval -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Comparison

namespace Branch
variable {W : Wing 0} {C : Orbit} {l h L H : ℝ} {x X : ℝ → ℝ}

theorem splice (g : Branch W C l h x) (G : Branch W C L H X)
    {t : ℝ} (ht : t ∈ Ioo l h) (ht' : t ∈ Ioo L H) (he : x t = X t) :
    ∃ y, Branch W C l H y := by
  let z (b : ℝ) := if b ≤ t then x b else X b
  have h₁ (b : ℝ) (hb : b ≤ t) : z b = x b := ite_eq_left hb
  have h₂ (b : ℝ) (hb : t ≤ b) : z b = X b := by
    rcases hb.eq_or_lt with rfl|h
    · exact (h₁ _ le_rfl).trans he
    · exact ite_eq_right h.not_ge
  refine ⟨z,⟨⟨g.low,G.high,?_,(h₁ _ ht.1.le).trans g.start,
    (h₂ _ ht'.2.le).trans G.finish,?_,?_⟩,?_⟩⟩
  · have c₁ : ContinuousOn z (Icc l t) :=
      (g.cont.mono (Icc_subset_Icc le_rfl ht.2.le)).congr fun b hb => h₁ b hb.2
    have c₂ : ContinuousOn z (Icc t H) :=
      (G.cont.mono (Icc_subset_Icc ht'.1.le le_rfl)).congr fun b hb => h₂ b hb.1
    rw [← Icc_union_Icc_eq_Icc ht.1.le ht'.2.le]
    exact c₁.union_of_isClosed c₂ isClosed_Icc isClosed_Icc
  · intro b hb
    rcases le_total b t with hu|hu
    · rw [h₁ b hu]
      exact g.inside _ ⟨hb.1,hu.trans_lt ht.2⟩
    · rw [h₂ b hu]
      exact G.inside _ ⟨ht'.1.trans_le hu,hb.2⟩
  · intro b hb
    rcases lt_trichotomy b t with hu|rfl|hu
    · rw [h₁ b hu.le]
      apply (g.slope b ⟨hb.1,hu.trans ht.2⟩).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hu] with r hr
      exact h₁ r hr.le
    · rw [h₁ b le_rfl]
      have hl : HasDerivWithinAt z (-(b+0+W.A (x b))/W.B (x b)) (Iic b) b :=
        (g.slope b ht).hasDerivWithinAt.congr_of_mem (fun r hr => h₁ r hr) le_rfl
      have hr : HasDerivWithinAt z (-(b+0+W.A (x b))/W.B (x b)) (Ici b) b := by
        rw [he]
        exact (G.slope b ht').hasDerivWithinAt.congr_of_mem (fun r hr => h₂ r hr) le_rfl
      have hd := hl.union hr
      rwa [Iic_union_Ici,hasDerivWithinAt_univ] at hd
    · rw [h₂ b hu.le]
      apply (G.slope b ⟨ht'.1.trans hu,hb.2⟩).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hu] with r hr
      exact h₂ r hr.le
  · intro b hb
    rcases le_total b t with hu|hu
    · rw [h₁ b hu]
      exact g.path _ ⟨hb.1,hu.trans ht.2.le⟩
    · rw [h₂ b hu]
      exact G.path _ ⟨ht'.1.le.trans hu,hb.2⟩

theorem bridge (g : Branch W C l h x) (G : Branch W C L H X)
    (hl : l ≤ L) (hh : h ≤ H) : ∃ y, Branch W C l H y := by
  rcases hl.eq_or_lt with rfl|hl
  · exact ⟨X,G⟩
  rcases hh.eq_or_lt with rfl|hh
  · exact ⟨x,g⟩
  obtain ⟨t,ht,he⟩ := G.cross g hl hh
  exact g.splice G ⟨hl.trans ht.1,ht.2⟩ ⟨ht.1,ht.2.trans hh⟩ he.symm

theorem height (g : Branch W C l h x) {y : ℝ} (hy : y ∈ Icc l h) :
    y ∈ Prod.snd '' C := ⟨_,g.path _ hy,rfl⟩

end Branch

theorem Journey.full {W : Wing 0} {C : Orbit} (g : Journey W C) :
    ∃ l h x, Branch W C l h x ∧ IsLeast (Prod.snd '' C) l ∧ IsGreatest (Prod.snd '' C) h := by
  have hk := g.py.compact_of_continuous g.period.ne' g.cy
  obtain ⟨_,⟨u,rfl⟩,hl⟩ := hk.exists_isLeast (range_nonempty _)
  obtain ⟨_,⟨v,rfl⟩,hh⟩ := hk.exists_isGreatest (range_nonempty _)
  obtain ⟨t,x,hx⟩ := g.from_low (u := u) (fun r => hl (mem_range_self r))
  obtain ⟨r,z,hz⟩ := g.to_high (v := v) (fun t => hh (mem_range_self t))
  have hu : IsLeast (Prod.snd '' C) (g.y u) := by rw [← g.image]; exact ⟨mem_range_self _,hl⟩
  have hv : IsGreatest (Prod.snd '' C) (g.y v) := by rw [← g.image]; exact ⟨mem_range_self _,hh⟩
  obtain ⟨w,hw⟩ := hx.bridge hz (hu.2 (hz.height (left_mem_Icc.mpr hz.toLeg.length.le)))
    (hv.2 (hx.height (right_mem_Icc.mpr hx.toLeg.length.le)))
  exact ⟨_,_,w,hw,hu,hv⟩

end InvariantBranch
end PositiveCycles
