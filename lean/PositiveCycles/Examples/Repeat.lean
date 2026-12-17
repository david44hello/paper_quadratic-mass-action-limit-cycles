/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Segments
public import PositiveCycles.Examples.TimeReverse
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

/-! # A solution segment returning to its initial point extends periodically -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Turn

open Set Filter Topology

variable {G : Field} {x : Point} {T : ℝ} {γ : ℝ → Point}

theorem repeat_segment (hT : 0 < T) (h : Segment G.eval x T γ) (he : γ T = x)
    (hx : G.eval x ≠ 0) :
    ∃ η : ℝ → Point, PeriodicSolution G η T ∧ η 0 = x ∧ range η ⊆ γ '' Icc 0 T := by
  let η := fun s => γ (toIcoMod hT 0 s)
  have hp : Function.Periodic η T := by
    intro t
    simp only [η,toIcoMod_add_right]
  have hc : EqOn η γ (Icc 0 T) := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl|hlt
    · simpa only [zero_add,h.1,he] using hp 0 |>.trans (show η 0 = x by
        simp [η,toIcoMod_apply_left,h.1])
    · exact congrArg γ ((toIcoMod_eq_self hT).mpr ⟨ht.1,by simpa using hlt⟩)
  have h₀ : η 0 = x := (hc (left_mem_Icc.mpr hT.le)).trans h.1
  have hd (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivAt η (G.eval (η t)) t := by
    have hr : HasDerivWithinAt η (G.eval (η t)) (Icc 0 T) t := by
      rw [hc (Ico_subset_Icc_self ht)]
      exact (h.2 t (Ico_subset_Icc_self ht)).hasDerivWithinAt.congr_of_mem
        (fun _ hu => hc hu) (Ico_subset_Icc_self ht)
    rcases ht.1.eq_or_lt with rfl|hlt
    · have ha : HasDerivAt (fun u => γ (u+T)) (G.eval (η 0)) 0 := by
        apply HasDerivAt.comp_add_const
        rw [zero_add,h₀,← he]
        exact h.2 T (right_mem_Icc.mpr hT.le)
      have hl : HasDerivWithinAt η (G.eval (η 0)) (Icc (-T) 0) 0 := by
        apply ha.hasDerivWithinAt.congr_of_mem _ (right_mem_Icc.mpr (by linarith))
        intro u hu
        exact (hp u).symm.trans (hc ⟨by linarith [hu.1],by linarith [hu.2]⟩)
      apply (hl.union hr).hasDerivAt
      apply mem_of_superset (Icc_mem_nhds (neg_neg_of_pos hT) hT)
      exact fun u hu => (le_total u 0).imp (fun h' => ⟨hu.1,h'⟩) (fun h' => ⟨h',hu.2⟩)
    · exact hr.hasDerivAt (Icc_mem_nhds hlt ht.2)
  have hall (t : ℝ) : HasDerivAt η (G.eval (η t)) t := by
    let n := toIcoDiv hT 0 t
    have ht : t-n • T ∈ Ico 0 T := toIcoMod_mem_Ico' hT t
    have heq : (fun s => η (s-n • T)) = η := funext fun _ => hp.sub_zsmul_eq n
    have hh := (hd _ ht).comp_sub_const t (n • T)
    rw [heq,hp.sub_zsmul_eq] at hh
    exact hh
  refine ⟨η,⟨hT,hp,hall,?_⟩,h₀,?_⟩
  · by_contra! hn
    have hconst : η = fun _ => x := funext fun s => (hn s 0).trans h₀
    have hzero := hall 0
    rw [h₀,hconst] at hzero
    exact hx (hzero.unique (hasDerivAt_const _ _))
  · rintro _ ⟨s,rfl⟩
    exact ⟨_,Ico_subset_Icc_self (toIcoMod_mem_Ico' hT s),rfl⟩

end Turn

end PositiveCycles.Examples
