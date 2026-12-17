/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Nested

/-! # Keeping an inner curve inside a moving outer one

Separate the segments from the old common equilibrium to the whole
inner curve from the outer boundary. Compactness allows uniform
neighborhoods of the two curves. The new outer orbit still surrounds
the old reference point, so the segments carry the inclusion.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

variable {C D : Orbit} {p : Point} {f : Field}

def rayPoint (p z : Point) (t : ℝ) := p + t • (z-p)

theorem spoke_neighborhood (hc : C ∈ Nest f p) (hd : PeriodicOrbit f D)
    (h : Within C D) :
    ∃ U V : Orbit, IsOpen U ∧ IsOpen V ∧ C ⊆ U ∧ D ⊆ V ∧
      ∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, rayPoint p z t ∉ V := by
  let g := Function.uncurry (rayPoint p)
  have hg : Continuous g := by unfold g Function.uncurry rayPoint; fun_prop
  let K := C ×ˢ Icc (0:ℝ) 1
  have hk : IsCompact K := hc.1.1.compact.prod isCompact_Icc
  have hdis : Disjoint (g '' K) D := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨z,t⟩, ⟨hz,ht⟩, rfl⟩
    have hm : g (z,t) ∈ C ∪ InteriorOf C := by
      rcases ht.2.eq_or_lt with eq | lt
      · change t = 1 at eq
        exact Or.inl (by simpa [g,rayPoint,eq] using hz)
      · exact Or.inr (star_inside hc.1.1 hc.2 hz ⟨ht.1,lt⟩)
    exact (show Inside D _ from h hm).1
  obtain ⟨A,V,ha,hv,ha',hv',hav⟩ :=
    normal_separation (hk.image hg).isClosed hd.compact.isClosed hdis
  obtain ⟨U,W,hu,_,hu',hw',huw⟩ := generalized_tube_lemma hc.1.1.compact
    isCompact_Icc (ha.preimage hg) (image_subset_iff.mp ha')
  exact ⟨U,V,hu,hv,hu',hv',fun z hz t ht =>
    Set.disjoint_left.mp hav (huw (a := (z,t)) ⟨hz,hw' ht⟩)⟩

theorem nest_neighborhood (hc : C ∈ Nest f p) (hd : D ∈ Nest f p) (h : Within C D) :
    ∃ U V : Orbit, IsOpen U ∧ IsOpen V ∧ C ⊆ U ∧ D ⊆ V ∧ Disjoint U V ∧
      ∀ᶠ k in 𝓝 f, ∀ A B, PeriodicOrbit k A → PeriodicOrbit k B → A ⊆ U → B ⊆ V →
        Within A B := by
  obtain ⟨U,V,hu,hv,hu',hv',hs⟩ := spoke_neighborhood hc hd.1.1 h
  obtain ⟨W,hw,hw',hn⟩ := enclosure_stable hd.1.1 hd.2
  have hdis : Disjoint U (V ∩ W) := by
    refine Set.disjoint_left.mpr fun z hz h' => ?_
    exact hs z hz 1 (right_mem_Icc.mpr zero_le_one) (by simpa [rayPoint] using h'.1)
  refine ⟨U,V ∩ W,hu,hv.inter hw,hu',subset_inter hv' hw',hdis,?_⟩
  filter_upwards [hn] with k hk
  intro A B ha hb ha' hb'
  apply inclusion ha hb
  intro z hz
  have hi := hk B hb (hb'.trans inter_subset_right)
  have hg : Continuous (rayPoint p z) := by unfold rayPoint; fun_prop
  have hsub : rayPoint p z '' Icc (0:ℝ) 1 ⊆ Bᶜ := by
    rintro _ ⟨t,ht,rfl⟩ h'
    exact hs z (ha' hz) t ht (hb' h').1
  exact Collar.propagate (isPreconnected_Icc.image _ hg.continuousOn) hsub
    ⟨0,left_mem_Icc.mpr zero_le_one, by simp [rayPoint]⟩
    ⟨1,right_mem_Icc.mpr zero_le_one, by simp [rayPoint]⟩ hi

end Coverage
end PositiveCycles
