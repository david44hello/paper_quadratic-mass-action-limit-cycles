/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Gap

/-! # The interior is star-shaped about its enclosed equilibrium

There is exactly one boundary point on each ray. The segment up to that
point belongs to the bounded component and the open tail lies outside.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Collar

variable {f : Field} {C : Orbit} {p z : Point}

theorem ray_unique (hc : PeriodicOrbit f C) (hp : Surrounds f C p)
    {v : Point} (hv : v ≠ 0) :
    ∃! t : ℝ, 0 < t ∧ p + t • v ∈ C := by
  obtain ⟨a, ha, hx⟩ := hp.2.hit v hv
  have ha' : 0 < a := ha.lt_of_ne fun h => hp.2.1 (by simpa [← h] using hx)
  refine ⟨a, ⟨ha', hx⟩, ?_⟩
  rintro b ⟨hb, hy⟩
  exact le_antisymm (le_of_not_gt fun hab => radial_gap_hits hc hp hv ha' hab hx hy)
    (le_of_not_gt fun hba => radial_gap_hits hc hp hv hb hba hy hx)

theorem star_inside (hc : PeriodicOrbit f C) (hp : Surrounds f C p)
    (hz : z ∈ C) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    Inside C (p + t • (z-p)) := by
  have hv : z-p ≠ 0 := sub_ne_zero.mpr fun he => hp.2.1 (he ▸ hz)
  let g := fun u : ℝ => p + u • (z-p)
  have hg : Continuous g := by unfold g; fun_prop
  have hsub : g '' Ico 0 1 ⊆ Cᶜ := by
    rintro _ ⟨s, hs, rfl⟩ h
    rcases hs.1.eq_or_lt with he | ha
    · exact hp.2.1 (by simpa [g, ← he] using h)
    · exact radial_gap_hits hc hp hv ha hs.2 h (by simpa)
  exact propagate (isPreconnected_Ico.image g hg.continuousOn) hsub
    ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp [g]⟩ (mem_image_of_mem g ht) hp.2

theorem star_outside (hc : PeriodicOrbit f C) (hp : Surrounds f C p)
    (hz : z ∈ C) {t : ℝ} (ht : 1 < t) :
    ¬ Inside C (p + t • (z-p)) := by
  have hv : z-p ≠ 0 := sub_ne_zero.mpr fun he => hp.2.1 (he ▸ hz)
  exact radial_gap hc hp hv zero_lt_one ht (by simpa)

end Coverage
end PositiveCycles
