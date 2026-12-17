/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.FixedCharts
public import PositiveCycles.Examples.BaseCycles
import Mathlib.Tactic.Linarith

/-! # Persistence under distribution, trapping and isolation hypotheses

Nearby and DirectBounds give separate proofs for nearby rates.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set Filter Topology

variable {k : ℝ} {S T : Orbit} {G : Field}

theorem split_interiors (hb : B k ≠ 0)
    (hs : S ⊆ (directFrame hb).e '' K) (ht : T ⊆ (otherFrame hb).e '' K) :
    Disjoint {u | Inside S u} {u | Inside T u} := by
  let e := chartHomeo hb
  have hl : e.symm '' S ⊆ K := by
    have he : S ⊆ e '' K := hs
    rw [e.image_symm]
    exact (preimage_mono he).trans_eq (e.preimage_image K)
  have hr : ∀ w ∈ e.symm '' T, Annulus (reflect w) := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨u,hu,he⟩ := ht hw
    change e (reflect u) = w at he
    rw [← he,e.symm_apply_apply,reflect_twice]
    exact hu
  rw [Set.disjoint_left]
  intro z hz hz'
  exact (inside_left hl (inside_image e.symm hz)).not_ge
    (inside_right hr (inside_image e.symm hz')).le

theorem pair_of_disjoint (zt : QuadraticTheory)
    (hS : Repelling G S) (hT : Attracting G T)
    (ps : ∀ z ∈ S, Positive z) (pt : ∀ z ∈ T, Positive z)
    (hd : Disjoint {u | Inside S u} {u | Inside T u}) : TwoNests G := by
  obtain ⟨x,hx,-⟩ := zt.unique G S hS.1
  obtain ⟨y,hy,-⟩ := zt.unique G T hT.1
  have hne : x ≠ y := by
    rintro rfl
    exact Set.disjoint_left.mp hd hx.2 hy.2
  have hst : S ≠ T := by
    rintro rfl
    exact Set.disjoint_left.mp hd hx.2 hx.2
  have hdet (z : Point) (hz : Occupied G z) : G.det z ≠ 0 := by
    have h := zt.focus G z hz
    exact ne_of_gt (by linarith [sq_nonneg (G.trace z)])
  exact ⟨S,T,x,y,hst,hne,⟨hS.1,ps⟩,⟨hT.1,pt⟩,hS,hT,hx,hy,
    hdet x ⟨S,hS.1,hx⟩,hdet y ⟨T,hT.1,hy⟩,hd⟩

theorem nearby_eight (zt : QuadraticTheory) (pb : BackwardTrapping)
    (iso : MultiplierIsolation) {k : ℝ} (hk : ExactEight k) :
    networkAt (ratesAt k) = eight k ∧
    ∀ᶠ r in 𝓝 (ratesAt k), Admissible (networkAt r) ∧ TwoNests (massAction (networkAt r)) := by
  have hb := (parameter_bounds hk.parameter.1.le hk.parameter.2.1.le).1.ne'
  refine ⟨exact_network _,?_⟩
  filter_upwards [nearby_allowed hk,direct_persists hk hb,other_persists hk hb] with r ha hd ho
  obtain ⟨S,hS,hs⟩ := Frame.repeller hd pb iso
  obtain ⟨T,hT,ht⟩ := Frame.repeller ho pb iso
  rw [varying_field]
  refine ⟨ha,pair_of_disjoint zt hS (of_reverse_repelling iso hT) ?_ ?_
    (split_interiors hb hs ht)⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := hs hz
    exact (hk.positive w hw).1
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := ht hz
    exact (hk.positive w hw).2

theorem rational_eight (zt : QuadraticTheory) (pb : BackwardTrapping)
    (iso : MultiplierIsolation) {k : ℝ} (hk : ExactEight k) :
    ratesAt k ∈ closure {r : Rates | (networkAt r).length = 8 ∧ DistinctSteps (networkAt r) ∧
      SmallProducts (networkAt r) ∧ Admissible (networkAt r) ∧ RationalRates (networkAt r) ∧
      TwoNests (massAction (networkAt r))} := by
  apply mem_closure_iff_frequently.mpr
  apply ((rational_dense (ratesAt k)).and_eventually (nearby_eight zt pb iso hk).2).mono
  rintro r ⟨hr,ha,ht⟩
  exact ⟨rfl,(fixed_steps r).1,(fixed_steps r).2,ha,hr,ht⟩

theorem rational_example (zt : QuadraticTheory) (pb : BackwardTrapping)
    (iso : MultiplierIsolation) :
    ∃ r : Rates, (networkAt r).length = 8 ∧ DistinctSteps (networkAt r) ∧
      SmallProducts (networkAt r) ∧ Admissible (networkAt r) ∧ RationalRates (networkAt r) ∧
      TwoNests (massAction (networkAt r)) := by
  obtain ⟨k,hk⟩ := eight_exact
  exact (mem_closure_iff_frequently.mp (rational_eight zt pb iso hk)).exists

end PositiveCycles.Examples
