/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Cut
import Mathlib.Tactic.Linarith

/-! # Strict comparison on either side of the common cut -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

variable {C lo hi β l h r s t u v : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}

namespace Cut

variable {T : ℝ} (d : Cut L R lo hi β u T)
include d

theorem level : L.Z (d.left.inv T) = R.Z (d.right.inv T) := by
  apply mul_right_cancel₀ (d.left.positive d.first).ne'
  rw [d.left.product d.first,d.same,d.right.product d.second]

theorem middle : L.Z (d.left.inv T) ∈ Ioo lo hi ∧ R.Z (d.right.inv T) ∈ Ioo lo hi := by
  have h₁ := d.facing.lower _ (d.left.inside d.first)
  have h₂ := d.facing.upper _ (d.right.inside d.second)
  exact ⟨⟨h₁,d.level.trans_lt h₂⟩,⟨h₁.trans_eq d.level,h₂⟩⟩

theorem before (ht : t ∈ Ioo 0 T) : d.left.k t < d.right.k t := by
  have hl : t ∈ Ioc 0 (L.A L.M) := ⟨ht.1,ht.2.le.trans d.first.2⟩
  have hr : t ∈ Ioc 0 (R.A R.M) := ⟨ht.1,ht.2.le.trans d.second.2⟩
  have h₁ := d.facing.anti _ (d.left.inside hl) _ (d.left.inside d.first)
    (d.left.inc (Ioc_subset_Icc_self hl) (Ioc_subset_Icc_self d.first) ht.2) (.inr d.middle.1)
  have h₂ := d.facing.mono _ (d.right.inside hr) _ (d.right.inside d.second)
    (d.right.inc (Ioc_subset_Icc_self hr) (Ioc_subset_Icc_self d.second) ht.2) (.inr d.middle.2)
  have hz := (h₂.trans_eq d.level.symm).trans h₁
  have hp := d.facing.low.trans (d.facing.lower _ (d.left.inside hl))
  apply (mul_lt_mul_iff_right₀ hp).mp
  rw [d.left.product hl,← d.right.product hr]
  exact mul_lt_mul_of_pos_right hz (d.right.positive hr)

theorem far_right (ht : t ∈ Icc T (R.A R.M)) :
    R.Z (d.right.inv t) ∈ Ioo lo hi := by
  have hr : t ∈ Ioc 0 (R.A R.M) := ⟨d.second.1.trans_le ht.1,ht.2⟩
  rcases ht.1.eq_or_lt with rfl|h
  · exact d.middle.2
  have he := d.facing.mono _ (d.right.inside d.second) _ (d.right.inside hr)
    (d.right.inc (Ioc_subset_Icc_self d.second) (Ioc_subset_Icc_self hr) h) (.inl d.middle.2)
  exact ⟨d.middle.2.1.trans he,d.facing.upper _ (d.right.inside hr)⟩

theorem after_lt (ht : T < t) (h₁ : t ≤ L.A L.M) (h₂ : t ≤ R.A R.M) :
    d.right.k t < d.left.k t := by
  have hl : t ∈ Ioc 0 (L.A L.M) := ⟨d.first.1.trans ht,h₁⟩
  have hr : t ∈ Ioc 0 (R.A R.M) := ⟨d.second.1.trans ht,h₂⟩
  have ha := d.facing.anti _ (d.left.inside d.first) _ (d.left.inside hl)
    (d.left.inc (Ioc_subset_Icc_self d.first) (Ioc_subset_Icc_self hl) ht) (.inl d.middle.1)
  have hb := d.facing.mono _ (d.right.inside d.second) _ (d.right.inside hr)
    (d.right.inc (Ioc_subset_Icc_self d.second) (Ioc_subset_Icc_self hr) ht) (.inl d.middle.2)
  have hz := (ha.trans_eq d.level).trans hb
  have hp := d.facing.low.trans (d.facing.lower _ (d.left.inside hl))
  apply (mul_lt_mul_iff_right₀ hp).mp
  rw [d.left.product hl,← d.right.product hr]
  exact mul_lt_mul_of_pos_right hz (d.right.positive hr)

theorem decreasing : AntitoneOn (fun t => d.right.k t / t) (Icc T (R.A R.M)) := by
  intro s hs t ht h
  rcases h.eq_or_lt with rfl|hst
  · exact le_rfl
  have hi : s ∈ Ioc 0 (R.A R.M) := ⟨d.second.1.trans_le hs.1,hs.2⟩
  have hj : t ∈ Ioc 0 (R.A R.M) := ⟨d.second.1.trans_le ht.1,ht.2⟩
  have ha := d.facing.mono _ (d.right.inside hi) _ (d.right.inside hj)
    (d.right.inc (Ioc_subset_Icc_self hi) (Ioc_subset_Icc_self hj) hst) (.inl (d.far_right hs))
  have hb := d.facing.low.trans (d.far_right hs).1
  apply (div_le_div_iff₀ hj.1 hi.1).mpr
  apply (mul_le_mul_iff_right₀ hb).mp
  rw [← mul_assoc,← mul_assoc,d.right.product hi]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha.le
    (d.right.positive hj).le) hi.1.le).trans ?_
  rw [d.right.product hj]
  linarith only [mul_lt_mul_of_pos_left hst d.facing.pos]

end Cut

end Comparison
end PositiveCycles
