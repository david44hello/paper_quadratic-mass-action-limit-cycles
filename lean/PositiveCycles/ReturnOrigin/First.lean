/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ReturnOrigin.Return
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Matching the initial displacement and selecting its earliest zero -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.ReturnOrigin

open Examples Turn LocalFlow
namespace Trip

variable {b : ℝ} {g : RingBand b} (f : Trip g) {s : ℝ}

theorem coincide (hs : s ∈ Icc start b) (ht : s ∈ Small.starts) :
    f.disp s = Small.displacement s := by
  let γ := f.L.flow (ray s)
  have hγ : Segment song.field.eval (s,0) 8 γ :=
    ⟨(f.L.segment _ (g.interval hs)).1,fun t hu =>
      (f.L.segment _ (g.interval hs)).2 t (Icc_subset_Icc_right f.long hu)⟩
  have hh := Small.hit ht
  have he := (Small.hit_iff ht hγ hh.1).mp hh
  have hu := Ioo_subset_Icc_self hh.1
  have he' : Turn.angle Small.speed γ f.T (Small.time s) = 2*Real.pi := by
    refine Eq.trans ?_ he
    unfold Small.θ Turn.angle
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu.1]
    intro t ht'
    have hl := ht'.2.trans hu.2
    simp only [Turn.extend,min_eq_right (hl.trans f.long),min_eq_right hl,max_eq_right ht'.1]
  have ht' := f.unique _ hs (f.bound s hs) (Icc_subset_Icc_right f.long hu)
    ((f.full _ hs).trans he'.symm)
  unfold disp ret Small.displacement Small.ret
  rw [ht',Small.follows hγ hu]

theorem initial_pos : 0 < f.disp start := by
  rw [f.coincide (left_mem_Icc.mpr g.long.le) initial]
  exact Small.sign_data.2.2.2

theorem earliest : ∃ u ∈ Ioc start b, f.disp u = 0 ∧ ∀ v ∈ Ico start u, 0 < f.disp v := by
  have hk : IsCompact (Icc start b ∩ f.disp ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset
      (f.continuous.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hb := right_mem_Icc.mpr g.long.le
  obtain ⟨u,⟨hu,he⟩,hm⟩ := hk.exists_isLeast ⟨b,hb,f.zero hb g.outer.1.1 g.upper⟩
  change f.disp u = 0 at he
  refine ⟨u,⟨hu.1.lt_of_ne (fun h => f.initial_pos.ne' (h.symm ▸ he)),hu.2⟩,he,?_⟩
  intro v hv
  by_contra! hn
  have hsub : Icc start v ⊆ Icc start b := Icc_subset_Icc_right (hv.2.le.trans hu.2)
  obtain ⟨w,hw,heq⟩ := intermediate_value_Icc' hv.1 (f.continuous.mono hsub)
    (mem_Icc.mpr ⟨hn,f.initial_pos.le⟩)
  exact hv.2.not_ge ((hm ⟨hsub hw,heq⟩).trans hw.2)

theorem misses (hs : s ∈ Ioc start b) (hz : f.disp s = 0)
    {D : Orbit} (hd : PeriodicOrbit song.field D) (hh : ray s ∈ D) :
    ¬ Origin.HasHit D := by
  rintro ⟨u,hu,hm⟩
  have hp := spos.trans hs.1
  have he := single hd hh (show ray u ∈ D from hm) hp hu.1
  subst u
  have hz' := (f.coincide (Ioc_subset_Icc_self hs) hu).symm.trans hz
  obtain ⟨t,ht,ht',he'⟩ := Small.isolated_between (by norm_num [Small.starts])
    (by norm_num [Small.starts]) (by norm_num)
    (mul_neg_of_neg_of_pos Small.sign_data.2.2.1 Small.sign_data.2.2.2)
  have ha : (1/10^15:ℝ) < start := by norm_num [start]
  have h := Local.same_last hu ht' hz' he'.1 (ha.trans hs.1).le ht.1.le
  exact hs.1.not_ge (h.symm ▸ (show t ≤ start from ht.2.le))

end Trip

end Charts.ReturnOrigin
end PositiveCycles
