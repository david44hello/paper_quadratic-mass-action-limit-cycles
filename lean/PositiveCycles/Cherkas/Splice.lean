/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Order
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Joining two graphs at an interior intersection -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

namespace Branch

variable {f : Field} {a s l h L H : ℝ} {C : Orbit} {x X : ℝ → ℝ}

theorem splice (g : Branch f a s C l h x) (G : Branch f a s C L H X)
    {t : ℝ} (ht : t ∈ Ioo l h) (ht' : t ∈ Ioo L H) (he : x t = X t) :
    ∃ y, Branch f a s C l H y := by
  let z (b : ℝ) := if b ≤ t then x b else X b
  have h₁ (b : ℝ) (hb : b ≤ t) : z b = x b := ite_eq_left hb
  have h₂ (b : ℝ) (hb : t ≤ b) : z b = X b := by
    rcases hb.eq_or_lt with rfl|h
    · exact (h₁ _ le_rfl).trans he
    · exact ite_eq_right h.not_ge
  refine ⟨z,⟨⟨g.low,G.high,?_,(h₁ _ ht.1.le).trans g.start,
    (h₂ _ ht'.2.le).trans G.finish,?_,?_⟩,?_,?_⟩⟩
  · have c₁ : ContinuousOn z (Icc l t) :=
      (g.cont.mono (Icc_subset_Icc le_rfl ht.2.le)).congr fun b hb => h₁ b hb.2
    have c₂ : ContinuousOn z (Icc t H) :=
      (G.cont.mono (Icc_subset_Icc ht'.1.le le_rfl)).congr fun b hb => h₂ b hb.1
    rw [← Icc_union_Icc_eq_Icc ht.1.le ht'.2.le]
    exact c₁.union_of_isClosed c₂ isClosed_Icc isClosed_Icc
  · intro b hb
    rcases le_total b t with hu|hu
    · rw [h₁ b hu]
      exact g.side _ ⟨hb.1,hu.trans ht.2.le⟩
    · rw [h₂ b hu]
      exact G.side _ ⟨ht'.1.le.trans hu,hb.2⟩
  · intro b hb
    rcases lt_trichotomy b t with hu|rfl|hu
    · rw [h₁ b hu.le]
      apply (g.slope b ⟨hb.1,hu.trans ht.2⟩).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hu] with r hr
      exact h₁ r hr.le
    · rw [h₁ b le_rfl]
      have hl : HasDerivWithinAt z ((primitive f (x b)-b)/force f (x b)) (Iic b) b :=
        (g.slope b ht).hasDerivWithinAt.congr_of_mem (fun r hr => h₁ r hr) le_rfl
      have hr : HasDerivWithinAt z ((primitive f (x b)-b)/force f (x b)) (Ici b) b := by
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
      exact g.width _ ⟨hb.1,hu.trans_lt ht.2⟩
    · rw [h₂ b hu]
      exact G.width _ ⟨ht'.1.trans_le hu,hb.2⟩
  · intro b hb
    rcases le_total b t with hu|hu
    · rw [h₁ b hu]
      exact g.path _ ⟨hb.1,hu.trans ht.2.le⟩
    · rw [h₂ b hu]
      exact G.path _ ⟨ht'.1.le.trans hu,hb.2⟩

theorem bridge (g : Branch f a s C l h x) (G : Branch f a s C L H X)
    (hs : s ≠ 0) (hl : l ≤ L) (hh : h ≤ H) : ∃ y, Branch f a s C l H y := by
  rcases hl.eq_or_lt with rfl|hl
  · exact ⟨X,G⟩
  rcases hh.eq_or_lt with rfl|hh
  · exact ⟨x,g⟩
  obtain ⟨t,ht,he⟩ := G.cross g hs hl hh
  exact g.splice G ⟨hl.trans ht.1,ht.2⟩ ⟨ht.1,ht.2.trans hh⟩ he.symm

end Branch

end Cherkas
end PositiveCycles
