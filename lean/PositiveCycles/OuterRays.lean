/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Collar
import Mathlib.Tactic.Linarith

/-! # The extreme crossings of a line through two interior points -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Collar

variable {f : Field} {C : Orbit} {γ : ℝ → Point} {T : ℝ} {N : Point → Point}

variable {p v : Point}

theorem before (hc : IsCompact C) (hp : Inside C p) (hv : v ≠ 0) :
    ∃ a : ℝ, a < 0 ∧ p + a • v ∈ C ∧ ∀ s ∈ Ioc a 0, Inside C (p + s • v) := by
  let g := fun t : ℝ => p + t • v
  have hg : Continuous g := by unfold g; fun_prop
  let S := Iic (0 : ℝ) ∩ g ⁻¹' C
  have hclosed : IsClosed S := isClosed_Iic.inter (hc.isClosed.preimage hg)
  obtain ⟨u, hu, hz⟩ := hp.hit (-v) (neg_ne_zero.mpr hv)
  have hn : S.Nonempty := ⟨-u, neg_nonpos.mpr hu, by simpa [g] using hz⟩
  have hm := hclosed.isGreatest_csSup hn ⟨0, fun _ hs => hs.1⟩
  have hneg : sSup S < 0 := lt_of_le_of_ne hm.1.1 fun he => hp.1 (by
    have he' : g (sSup S) ∈ C := hm.1.2
    simpa [g, he] using he')
  refine ⟨_, hneg, hm.1.2, ?_⟩
  intro s hs
  have hdis : g '' Ioc (sSup S) 0 ⊆ Cᶜ := by
    rintro _ ⟨t, ht, rfl⟩ ht'
    exact ht.1.not_ge (hm.2 ⟨ht.2, ht'⟩)
  exact propagate (isPreconnected_Ioc.image g hg.continuousOn) hdis
    ⟨0, ⟨hneg, le_rfl⟩, by simp [g]⟩ (mem_image_of_mem _ hs) hp

theorem beyond (hc : IsCompact C) (hp : Inside C (p+v)) (hv : v ≠ 0) :
    ∃ b : ℝ, 1 < b ∧ p + b • v ∈ C ∧ ∀ s, b < s → ¬ Inside C (p + s • v) := by
  let g := fun t : ℝ => p + t • v
  have hg : Continuous g := by unfold g; fun_prop
  let S := g ⁻¹' C
  have hclosed : IsClosed S := hc.isClosed.preimage hg
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuousOn (continuous_id.sub
    (continuous_const (y := p))).continuousOn
  have hb : BddAbove S := by
    refine ⟨R / ‖v‖, fun t ht => (le_div_iff₀ (norm_pos_iff.mpr hv)).mpr ?_⟩
    have h : ‖p + t • v - p‖ ≤ R := hR (g t) ht
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
    exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg _)) h
  obtain ⟨u, hu, hz⟩ := hp.hit v hv
  have hu' : 0 < u := hu.lt_of_ne fun he => hp.1 (by simpa [← he] using hz)
  have hmem : 1+u ∈ S := by
    change p + (1+u) • v ∈ C
    rwa [add_smul, one_smul, ← add_assoc]
  have hm := hclosed.isGreatest_csSup ⟨_, hmem⟩ hb
  refine ⟨_, lt_of_lt_of_le (by linarith : 1 < 1+u) (hm.2 hmem), hm.1, ?_⟩
  intro s hs hi
  obtain ⟨t, ht, h⟩ := hi.hit v hv
  have hh : s+t ∈ S := by
    change p + (s+t) • v ∈ C
    rwa [add_smul, ← add_assoc]
  linarith [hm.2 hh]

theorem cannot_point_right (hc : PeriodicOrbit f C) (hp : Inside C p) (hq : Inside C (p+v))
    (hv : v ≠ 0) (hN : Continuous N) (hn : ∀ z ∈ C, cross (f.eval z) (N z) ≠ 0)
    (h : ∀ t : ℝ, t < 0 ∨ 1 < t → ∃ r : ℝ, 0 < r ∧ N (p + t • v) = r • v) :
    False := by
  obtain ⟨a, ha, hx, hl⟩ := before hc.compact hp hv
  obtain ⟨b, hb, hy, hr⟩ := beyond hc.compact hq hv
  obtain ⟨c, hc', he⟩ := h a (Or.inl ha)
  obtain ⟨d, hd', he'⟩ := h b (Or.inr hb)
  obtain ⟨u, hu, hpos, hlt⟩ := ((uniform hc hN hn).and (eventually_mem_nhdsWithin.and
    ((eventually_lt_nhds (div_pos (neg_pos.mpr ha) hc')).filter_mono nhdsWithin_le_nhds))).exists
  have hu' : 0 < u := hpos
  have hl' := hl (a+u*c) ⟨by linarith [mul_pos hu' hc'], by linarith [(lt_div_iff₀ hc').mp hlt]⟩
  have hr' := hr (b+u*d) (by linarith [mul_pos hu' hd'])
  apply hr'
  rw [add_smul, ← add_assoc, ← smul_smul, ← he']
  refine side_constant hc hN hu hx hy ?_
  rwa [he, smul_smul, add_assoc, ← add_smul]

end Collar
end PositiveCycles
