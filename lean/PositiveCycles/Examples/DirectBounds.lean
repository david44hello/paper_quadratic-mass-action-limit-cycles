/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Focus
public import PositiveCycles.Examples.Nearby
public import PositiveCycles.Examples.Lower
public import Mathlib.Order.Lattice.Nat

/-! # Reaction counts and rational perturbations without external hypotheses -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Filter Set Topology

theorem cycle_lower_direct (N : Network) (ha : Admissible N)
    (hb : SmallProducts N) (hc : SeparatedCycles (massAction N)) : 5 ≤ N.length := by
  obtain ⟨S,T,-,hs,ht,hd⟩ := hc
  obtain ⟨z,hz⟩ := enclosed hs.1.1
  obtain ⟨w,hw⟩ := enclosed ht.1.1
  have hne : z ≠ w := by
    rintro rfl
    exact Set.disjoint_left.mp hd hz.2 hw.2
  exact foci_lower N ha hb (hz.2.positive hs.2) (hw.2.positive ht.2) hne
    (enclosed_focus hs.1.1 hz) (enclosed_focus ht.1.1 hw)

theorem reaction_bounds_direct : sInf counts ∈ counts ∧ 5 ≤ sInf counts ∧ sInf counts ≤ 8 := by
  obtain ⟨N,hN,ha,hp,hd,-,hc⟩ := cycle_upper_direct
  have hu : 8 ∈ counts := ⟨N,hN,ha,hp,hd,hc⟩
  have hm := Nat.sInf_mem (show counts.Nonempty from ⟨8,hu⟩)
  refine ⟨hm,?_,Nat.sInf_le hu⟩
  obtain ⟨M,hM,h₁,h₂,-,h₃⟩ := hm
  exact (cycle_lower_direct M h₁ h₂ h₃).trans_eq hM

theorem nearby_eight_direct
    {k : ℝ} (hk : ExactEight k) :
    networkAt (ratesAt k) = eight k ∧
    ∀ᶠ r in 𝓝 (ratesAt k), Admissible (networkAt r) ∧ TwoNests (massAction (networkAt r)) := by
  refine ⟨exact_network _,?_⟩
  filter_upwards [nearby_allowed hk,nearby_pair hk] with r ha h
  obtain ⟨S,T,hne,ps,pt,hS,hT,hd⟩ := h
  obtain ⟨x,hx⟩ := enclosed ps.1.1
  obtain ⟨y,hy⟩ := enclosed pt.1.1
  have hxy : x ≠ y := by
    rintro rfl
    exact Set.disjoint_left.mp hd hx.2 hy.2
  rw [varying_field]
  exact ⟨ha,S,T,x,y,hne,hxy,ps,pt,hS,hT,hx,hy,
    (focus_det_pos (enclosed_focus ps.1.1 hx)).ne',
    (focus_det_pos (enclosed_focus pt.1.1 hy)).ne',hd⟩

theorem rational_eight_direct
    {k : ℝ} (hk : ExactEight k) :
    ratesAt k ∈ closure {r : Rates | (networkAt r).length = 8 ∧ DistinctSteps (networkAt r) ∧
      SmallProducts (networkAt r) ∧ Admissible (networkAt r) ∧ RationalRates (networkAt r) ∧
      TwoNests (massAction (networkAt r))} := by
  apply mem_closure_iff_frequently.mpr
  apply ((rational_dense (ratesAt k)).and_eventually (nearby_eight_direct hk).2).mono
  rintro r ⟨hr,ha,ht⟩
  exact ⟨rfl,(fixed_steps r).1,(fixed_steps r).2,ha,hr,ht⟩

theorem rational_example_direct :
    ∃ r : Rates, (networkAt r).length = 8 ∧ DistinctSteps (networkAt r) ∧
      SmallProducts (networkAt r) ∧ Admissible (networkAt r) ∧ RationalRates (networkAt r) ∧
      TwoNests (massAction (networkAt r)) := by
  obtain ⟨k,hk⟩ := eight_exact
  exact (mem_closure_iff_frequently.mp (rational_eight_direct hk)).exists

end PositiveCycles.Examples
