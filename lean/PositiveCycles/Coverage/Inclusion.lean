/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Separation

/-! # From containment of a curve to containment of its interior

Two disjoint compact connected curves cannot each lie inside the other.
A rightmost point of their union gives a contradiction. A segment from
an interior point to the first hit on its boundary transfers containment
to the whole bounded region.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Collar

variable {f : Field} {C D : Orbit} {p : Point}

theorem curve_connected (hc : PeriodicOrbit f C) : IsPreconnected C := by
  obtain ⟨γ,T,h,rfl⟩ := hc
  exact isPreconnected_range h.continuous

theorem curve_inside (hc : PeriodicOrbit f C) (hdis : Disjoint C D)
    (hp : p ∈ C) (hi : Inside D p) : C ⊆ InteriorOf D := by
  intro z hz
  exact propagate (curve_connected hc) (fun _ h => Set.disjoint_left.mp hdis h) hp hz hi

theorem further_right (hp : Inside C p) : ∃ z ∈ C, p.1 < z.1 := by
  obtain ⟨t,ht,hz⟩ := hp.hit ((1,0):Point) (by simp)
  have he : 0 < t := ht.lt_of_ne fun h => hp.1 (by simpa [← h] using hz)
  exact ⟨_,hz,by simp [he]⟩

theorem no_mutual (hc : PeriodicOrbit f C) (hd : PeriodicOrbit f D)
    (h : C ⊆ InteriorOf D) : ¬ D ⊆ InteriorOf C := by
  intro h'
  obtain ⟨x,hx,hm⟩ := (hc.compact.union hd.compact).exists_isMaxOn
    (hc.nonempty.mono subset_union_left) continuous_fst.continuousOn
  rcases hx with hx | hx
  · obtain ⟨y,hy,he⟩ := further_right (h hx)
    exact he.not_ge (hm (Or.inr hy))
  · obtain ⟨y,hy,he⟩ := further_right (h' hx)
    exact he.not_ge (hm (Or.inl hy))

theorem inclusion (hc : PeriodicOrbit f C) (hd : PeriodicOrbit f D)
    (h : C ⊆ InteriorOf D) : Within C D := by
  have hdis : Disjoint C D := Set.disjoint_left.mpr fun _ hz => (show Inside D _ from h hz).1
  have hout (z) (hz : z ∈ D) : ¬Inside C z := fun hi =>
    no_mutual hc hd h (curve_inside hd hdis.symm hz hi)
  rintro z (hz | hz)
  · exact h hz
  let v : Point := (1,0)
  obtain ⟨a,ha,hx,hl⟩ := Collar.before hc.compact (show Inside C z from hz) (show v ≠ 0 by simp [v])
  let g := fun t : ℝ => z + t • v
  have hg : Continuous g := by unfold g; fun_prop
  have hs : g '' Icc a 0 ⊆ Dᶜ := by
    rintro _ ⟨t,ht,rfl⟩ ht'
    rcases ht.1.eq_or_lt with he | he
    · subst t
      exact Set.disjoint_left.mp hdis hx ht'
    · exact hout _ ht' (hl t ⟨he,ht.2⟩)
  exact propagate (isPreconnected_Icc.image g hg.continuousOn) hs
    (mem_image_of_mem g (left_mem_Icc.mpr ha.le))
    ⟨0,right_mem_Icc.mpr ha.le, by simp [g]⟩ (h hx)

theorem within_order (hc : PeriodicOrbit f C) (hd : PeriodicOrbit f D)
    (h : Within C D) : ¬ Within D C := fun h' =>
  no_mutual hc hd (subset_union_left.trans h) (subset_union_left.trans h')

theorem within_intersects (hc : PeriodicOrbit f C) (h : Within C D) :
    ¬Disjoint (InteriorOf C) (InteriorOf D) := by
  obtain ⟨p,hp⟩ := (unique_focus hc).1.exists
  exact fun hs => Set.disjoint_left.mp hs hp.2 (h (.inr hp.2))

end Coverage
end PositiveCycles
