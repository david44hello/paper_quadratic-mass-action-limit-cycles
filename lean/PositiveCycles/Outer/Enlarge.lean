/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Outer.Wedge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Trapping regions covering any prescribed compact subinterval of the section -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Outer

open Examples Far

theorem deep_band {a : ℝ} (ha : 0 < a) :
    ∃ d ∈ Ioo (0:ℝ) (1/4), d < a ∧ Turn.Inward song.field.eval (band d) := by
  obtain ⟨r,hr,hmin⟩ := (compact_region.inter_right open_small.isClosed_compl).exists_forall_le'
    Far.cE.continuousOn (a := 0) (fun z hz => lt_of_not_ge fun h => hz.2 (zero_small z h))
  obtain ⟨d,hd,hb⟩ := exists_between (lt_min (lt_min hr ha) (by norm_num : (0:ℝ) < 1/4))
  obtain ⟨hr',ht⟩ := lt_min_iff.mp hb
  obtain ⟨hr'',ha'⟩ := lt_min_iff.mp hr'
  refine ⟨d,⟨hd,ht⟩,ha',?_⟩
  rintro γ ⟨hγ,he⟩ h
  have hg := inward_region γ hγ h
  have hh := positive_right ((Eslope h).sub_const d) (sub_nonneg.mpr he) (by
    intro hz
    have heq : Far.E (γ 0) = d := sub_eq_zero.mp hz
    refine increasing_small _ ?_ (heq.symm ▸ hd)
    exact Classical.byContradiction fun hn =>
      hr''.not_ge ((hmin (γ 0) ⟨hγ,hn⟩).trans_eq heq))
  filter_upwards [hg,hh] with t ht' h'
  exact ⟨ht',sub_nonneg.mp h'.le⟩

theorem enlarge {u : ℝ} (hu : u < 1) : ∃ h : Trap, u < h.upper := by
  obtain ⟨d,hd,hb,hi⟩ := deep_band (sq_pos_of_pos (sub_pos.mpr hu))
  obtain ⟨r,hr,hv⟩ := small_angle hd.1
  obtain ⟨e,he,he'⟩ := exists_between (lt_min hr (div_pos hd.1 (by norm_num : (0:ℝ) < 24)))
  have hm : Turn.Inward song.field.eval (S d e) := by
    rintro γ ⟨hg,hg'⟩ hh
    have h := positive_right ((angle_deriv hh).sub_const e) (sub_nonneg.mpr hg') (by
      intro hz
      apply hv _ hg
      rw [show W (γ 0) = e from sub_eq_zero.mp hz]
      exact ⟨he.le,(lt_min_iff.mp he').1⟩)
    filter_upwards [hi γ hg hh,h] with t ht ht'
    exact ⟨ht,sub_nonneg.mp ht'.le⟩
  refine ⟨⟨d,e,hd,⟨he,(lt_min_iff.mp he').2⟩,hm⟩,?_⟩
  change u < 1 - Real.sqrt d
  have hh := Real.sqrt_lt_sqrt hd.1.le hb
  rw [Real.sqrt_sq (sub_pos.mpr hu).le] at hh
  linarith

end Charts.Outer
end PositiveCycles
