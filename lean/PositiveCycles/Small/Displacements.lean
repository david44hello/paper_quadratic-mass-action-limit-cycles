/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Alternating signs and isolated fixed points of the first return -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

open Examples.Turn

variable {s a b : ℝ}

theorem on_axis (hs : s ∈ starts) : s ∈ Ioo (0:ℝ) (1/10^5) :=
  ⟨hs.1,by linarith [hs.2]⟩

theorem ret_axis (hs : s ∈ starts) : ret s ∈ Ioo (0:ℝ) (1/10^5) :=
  ⟨ret_pos hs,(ret_bounds hs).2⟩

theorem falling_ret (hs : s ∈ starts) (hf : Falling s) : displacement s < 0 := by
  obtain ⟨γ,h⟩ := segment hs
  have ht := (hit hs).1
  have hd (t) (hu : t ∈ Icc (0:ℝ) 8) := along (h.2 t hu)
  have hm : StrictAntiOn (E ∘ γ) (Icc 0 8) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t hu => (hd t hu).continuousAt.continuousWithinAt)
    intro t hu
    have he := interior_subset hu
    rw [(hd _ he).deriv]
    exact hf _ (confinement hs h he he.2)
  have hlt := hm (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self ht) ht.1
  simp only [Function.comp_apply,h.1,← follows h (Ioo_subset_Icc_self ht),endpoint hs] at hlt
  exact sub_neg.mpr ((axis_increasing.lt_iff_lt (ret_axis hs) (on_axis hs)).mp hlt)

theorem rising_ret (hs : s ∈ starts) (hf : Rising s) : 0 < displacement s := by
  obtain ⟨γ,h⟩ := segment hs
  have ht := (hit hs).1
  have hd (t) (hu : t ∈ Icc (0:ℝ) 8) := along (h.2 t hu)
  have hm : StrictMonoOn (E ∘ γ) (Icc 0 8) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t hu => (hd t hu).continuousAt.continuousWithinAt)
    intro t hu
    have he := interior_subset hu
    rw [(hd _ he).deriv]
    exact hf _ (confinement hs h he he.2)
  have hlt := hm (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self ht) ht.1
  simp only [Function.comp_apply,h.1,← follows h (Ioo_subset_Icc_self ht),endpoint hs] at hlt
  exact sub_pos.mpr ((axis_increasing.lt_iff_lt (on_axis hs) (ret_axis hs)).mp hlt)

theorem isolated_between (ha : a ∈ starts) (hb : b ∈ starts) (hab : a < b)
    (h : displacement a*displacement b < 0) :
    ∃ s ∈ Ioo a b, s ∈ starts ∧ IsolatedZero displacement s := by
  have hi : Icc a b ⊆ starts := ordConnected_Ioo.out ha hb
  have hd := analytic_displacement.mono hi
  obtain ⟨s,hs,he⟩ := interior_zero hab hd.continuousOn h
  exact ⟨s,hs,hi (Ioo_subset_Icc_self hs),
    isolated_of_analytic hd (left_ne_zero_of_mul h.ne) hs he⟩

theorem sign_data :
    displacement (1/10^80) < 0 ∧ 0 < displacement (1/10^60) ∧
    displacement (1/10^15) < 0 ∧ 0 < displacement (1/10^6) :=
  ⟨falling_ret (by norm_num [starts]) sign_one,rising_ret (by norm_num [starts]) sign_two,
    falling_ret (by norm_num [starts]) sign_three,rising_ret (by norm_num [starts]) sign_four⟩

end Charts.Small
end PositiveCycles
