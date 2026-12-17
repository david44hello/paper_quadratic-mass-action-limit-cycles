/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.ReturnAnalytic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

/-! # Injectivity and strict order of the return map on the whole interval -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

open LocalFlow Examples.Turn

variable {s r u : ℝ} {γ : ℝ → Point}

theorem from_endpoint (hs : s ∈ starts) (h : Segment song.field.eval (s,0) 8 γ)
    (hu : u ∈ Icc (-(time s)) 0) : flow song.field (ret s,0) u = γ (u+time s) := by
  have ht := (hit hs).1
  have ha : Arc song.field (ret s,0) (-time s) (fun t => γ (t+time s)) := by
    rw [Arc,uIcc_of_ge (neg_nonpos.mpr ht.1.le)]
    refine ⟨?_,fun t h' => ?_⟩
    · rw [zero_add,← follows h (Ioo_subset_Icc_self ht),endpoint hs]
    exact (h.2 _ (show t+time s ∈ Icc (0:ℝ) 8 from
      ⟨by linarith [h'.1],by linarith [h'.2,ht.2]⟩)).comp_add_const t _
  exact ha.agree (by rw [uIcc_of_ge (neg_nonpos.mpr ht.1.le)]; exact hu)

theorem ordered_duration (hs : s ∈ starts) (hr : r ∈ starts) (he : ret s = ret r)
    (hle : time s ≤ time r) : s = r := by
  obtain ⟨γ,hγ⟩ := segment hs
  obtain ⟨η,hη⟩ := segment hr
  have ht := (hit hs).1
  have hv := (hit hr).1
  have hh := from_endpoint hs hγ (u := -time s) ⟨le_rfl,neg_nonpos.mpr ht.1.le⟩
  rw [he,from_endpoint hr hη ⟨neg_le_neg hle,neg_nonpos.mpr ht.1.le⟩,neg_add_cancel,hγ.1] at hh
  rcases hle.eq_or_lt with hl|hl
  · rw [hl,neg_add_cancel,hη.1] at hh
    exact (congrArg Prod.fst hh).symm
  have hm : -time s + time r ∈ Ioo (0:ℝ) 8 := ⟨by linarith,by linarith [ht.1,hv.2]⟩
  have hi : Hit r (-time s + time r) := by
    rw [Hit,follows hη (Ioo_subset_Icc_self hm),hh]
    exact ⟨hm,hs.1,rfl⟩
  exact False.elim (by linarith [time_eq hr hi,ht.1])

theorem return_inj : InjOn ret starts := by
  intro s hs r hr he
  rcases le_total (time s) (time r) with h|h
  · exact ordered_duration hs hr he h
  · exact (ordered_duration hr hs he.symm h).symm

theorem return_cont : ContinuousOn ret starts :=
  fun _ hs => (ret_smooth hs).continuousAt.continuousWithinAt

theorem return_order : StrictMonoOn ret starts := by
  intro s hs r hr hsr
  obtain ⟨a,ha,hb⟩ := exists_between (lt_min hs.1 (half_pos (ret_pos hr)))
  obtain ⟨has,har⟩ := lt_min_iff.mp hb
  have hi : Icc a s ⊆ starts := fun _ hx => ⟨ha.trans_le hx.1,hx.2.trans_lt hs.2⟩
  have hl := (ret_bounds (hi (left_mem_Icc.mpr has.le))).1
  have hu : ret a < ret r := by linarith
  by_contra! hn
  obtain ⟨b,hb,hbe⟩ := intermediate_value_Icc has.le (return_cont.mono hi)
    (show ret r ∈ Icc (ret a) (ret s) from ⟨hu.le,hn⟩)
  exact (hb.2.trans_lt hsr).ne (return_inj (hi hb) hr hbe)

end Charts.Small
end PositiveCycles
