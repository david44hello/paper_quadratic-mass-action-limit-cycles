/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ChordInterior
import Mathlib.Analysis.Normed.Module.Convex

/-! # Enclosure persists for nearby periodic images in a sufficiently thin neighborhood -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

open Examples Metric

/-- One open neighborhood of the original image works for all nearby fields.
The original point need not remain an equilibrium. -/
theorem enclosure_stable {f : Field} {C : Orbit} {p : Point} (hc : PeriodicOrbit f C)
    (hp : Surrounds f C p) :
    ∃ U : Set Point, IsOpen U ∧ C ⊆ U ∧
      ∀ᶠ g in 𝓝 f, ∀ D : Orbit, PeriodicOrbit g D → D ⊆ U → Inside D p := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (hc.compact.isClosed.isOpen_compl.mem_nhds (show p ∈ Cᶜ from hp.2.1))
  obtain ⟨U,hu,hcU,hnear⟩ := chords_near hc hp isOpen_ball (mem_ball_self hr)
  have hsub : C ⊆ (closedBall p r)ᶜ := fun _ hx hb => hs hb hx
  refine ⟨U ∩ (closedBall p r)ᶜ, hu.inter isClosed_closedBall.isOpen_compl,
    subset_inter hcU hsub, ?_⟩
  filter_upwards [hnear] with g hg
  intro D hd hdU
  obtain ⟨x,hx,y,hy,t,ht,he⟩ := chord_zero hd
  have hi := chord_interior hd hx hy (Ioo_subset_Icc_self ht) he
  have hb := hg _ (hdU hx).1 _ (hdU hy).1 _ (Ioo_subset_Icc_self ht) he
  have hdis : ball p r ⊆ Dᶜ := fun _ hz hd' => (hdU hd').2 (ball_subset_closedBall hz)
  exact Collar.propagate (convex_ball p r).isPreconnected hdis hb (mem_ball_self hr) hi

end PositiveCycles
