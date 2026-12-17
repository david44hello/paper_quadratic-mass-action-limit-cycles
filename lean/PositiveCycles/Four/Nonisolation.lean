/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Transverse

/-! # A regular first integral is incompatible with isolation of a periodic image -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

open Section Examples LocalFlow

namespace Transverse

variable {f : Field} {V : Set Point} {E : Point → ℝ} {S : Orbit} {p : Point}

theorem impossible (h : Transverse f V E) (ho : IsOpen V) (hs : S ∈ Nest f p)
    (hv : S ⊆ V) : False := by
  obtain ⟨γ,T,hγ,rfl,hn,hshort⟩ := choose_origin hs.1.1 hs.2.2
  obtain ⟨_,U,hu,hsub,hiso⟩ := hs.1
  have hw := ho.inter hu
  have hW : range γ ⊆ V ∩ U := subset_inter hv hsub
  have he : Transverse f (V ∩ U) E := fun η t v ht => h η t v ht.1
  obtain ⟨I,hI,hinj,hdown⟩ := he.injective_section hw (hW (mem_range_self 0)) hn.ne
  obtain ⟨τ,ht⟩ := select_time hγ hn
  obtain ⟨R,hR,hits⟩ := ht.first_hits hγ hshort hw hW
  have hi : Tendsto (fun s : ℝ => (f.coeffs,s)) (𝓝 0) (𝓝 (start f)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hr := (ht.result_smooth hγ).continuousAt.tendsto
  rw [ht.fixed hγ] at hr
  have hall : ∀ᶠ s : ℝ in 𝓝 0, s = 0 := by
    filter_upwards [hi.eventually hits,hi.eventually (hr.eventually hI),hI,
      Ioo_mem_nhds (neg_neg_of_pos hR) hR] with s hhit hout hsi hsR
    simp only [ofCoeffs_coeffs] at hhit
    have hit : ReturnsIn f (γ 0) R s (delta (γ 0) τ f s) (V ∩ U) := hhit
    apply Timing.fixed_unique f γ R (fun D hd hm => hiso D hd (hm.trans inter_subset_right))
      hsR (hdown _ hsi) hit
    have hv := he.returns hit
    rw [delta,add_sub_cancel] at hv
    exact sub_eq_zero.mpr (hinj hout hsi hv)
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs₁,hs₂⟩ := (hpos.and (hall.filter_mono nhdsWithin_le_nhds)).exists
  exact hs₁.ne' hs₂

end Transverse

end Four
end PositiveCycles
