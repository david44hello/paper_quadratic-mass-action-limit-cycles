/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.SignChange.Endpoints
import Mathlib.Tactic.Linarith

/-! # A sign-changing zero persists, and a semistable zero can split in two -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace SignChange

variable {f : Field} {p : Point} {C U : Orbit}

theorem persists {W : ReturnWindow f C p U} (hw : Controlled W) (hz : Changes (W.D f) 0)
    {V : Orbit} (ho : IsOpen V) (hv : C ⊆ V) (ε : ℝ) (hε : 0 < ε) :
    ∃ r ∈ Ioo (0:ℝ) (min ε W.r), W.D f (-r) * W.D f r < 0 ∧
      ∀ᶠ g in 𝓝 f, Returns W g r ∧ W.D g (-r) * W.D g r < 0 ∧
        ∃ s ∈ Ioo (-r) r, Changes (W.D g) s ∧ ∃ A, Realizes W g V s A := by
  obtain ⟨_,k,hl,hr⟩ := hz
  obtain ⟨r,⟨hsmall,hall⟩,ha,hb⟩ :=
    ((shrink hw ho hv ε hε).and ((neg_side.eventually hl).and hr)).exists
  have hs := opposite ha hb
  refine ⟨r,hsmall,hs,?_⟩
  filter_upwards [hall] with g hg
  have hp := product_keep hg.2.1.1 hg.2.1.2
  have he := ((mul_pos_iff.mp hp).resolve_left (fun h => hs.not_gt h.1)).2
  obtain ⟨s,hm,hz⟩ := between (neg_lt_self hsmall.1) hg.1.1 he
  exact ⟨hg.1,he,s,hm,hz,hg.2.2 s hm hz.1⟩

theorem splits {W : ReturnWindow f C p U} (hw : Controlled W) (hz : Semi (W.D f) 0)
    {V : Orbit} (ho : IsOpen V) (hv : C ⊆ V) (ε : ℝ) (hε : 0 < ε) :
    ∃ r ∈ Ioo (0:ℝ) (min ε W.r), 0 < W.D f (-r) * W.D f r ∧
      ∀ᶠ g in 𝓝 f, Returns W g r ∧ 0 < W.D g (-r) * W.D g r ∧
        (W.D g (-r) * W.D g 0 < 0 → W.D g 0 * W.D g r < 0 →
          ∃ s ∈ Ioo (-r) (0:ℝ), ∃ t ∈ Ioo (0:ℝ) r,
            Changes (W.D g) s ∧ Changes (W.D g) t ∧
            ∃ A B, A ≠ B ∧ Realizes W g V s A ∧ Realizes W g V t B) := by
  obtain ⟨_,k,hk⟩ := hz
  have hl := neg_side.eventually (hk.filter_mono (nhdsLT_le_nhdsNE _))
  have hr := hk.filter_mono (nhdsGT_le_nhdsNE _)
  obtain ⟨r,⟨hsmall,hall⟩,ha,hb⟩ := ((shrink hw ho hv ε hε).and (hl.and hr)).exists
  have hs := same ha hb
  refine ⟨r,hsmall,hs,?_⟩
  filter_upwards [hall] with g hg
  have hp := product_keep hg.2.1.1 hg.2.1.2
  refine ⟨hg.1,pos_of_mul_pos_right hp hs.le,?_⟩
  intro h₁ h₂
  have hpos := hsmall.1
  obtain ⟨s,hsm,hcs⟩ := between (neg_neg_of_pos hpos)
    (fun t ht => hg.1.1 t (Icc_subset_Icc_right hpos.le ht)) h₁
  obtain ⟨t,htm,hct⟩ := between hpos
    (fun t ht => hg.1.1 t (Icc_subset_Icc_left (neg_nonpos.mpr hpos.le) ht)) h₂
  have hsr : s ∈ Ioo (-r) r := ⟨hsm.1,hsm.2.trans hpos⟩
  have htr : t ∈ Ioo (-r) r := ⟨(neg_neg_of_pos hpos).trans htm.1,htm.2⟩
  obtain ⟨A,hA⟩ := hg.2.2 _ hsr hcs.1
  obtain ⟨B,hB⟩ := hg.2.2 _ htr hct.1
  refine ⟨s,hsm,t,htm,hcs,hct,A,B,?_,hA,hB⟩
  intro he
  subst B
  have hlt := (lt_min_iff.mp hsmall.2).2
  have hm := Ioo_subset_Ioo (neg_le_neg hlt.le) hlt.le hsr
  exact (hsm.2.trans htm.1).ne
    ((hB.2.2.2.1 s hm).mp ((hA.2.2.2.1 s hm).mpr rfl))

end SignChange
end PositiveCycles
