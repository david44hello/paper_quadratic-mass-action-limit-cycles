/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Nearby
public import PositiveCycles.Examples.Bounds

/-! # Enclosed equilibria and reaction bounds given the plane distribution properties

DirectBounds proves the rate and minimum assertions independently.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set Filter Topology

theorem nearby_eight_of_quadratic (zt : QuadraticTheory)
    {k : ℝ} (hk : ExactEight k) :
    networkAt (ratesAt k) = eight k ∧
    ∀ᶠ r in 𝓝 (ratesAt k), Admissible (networkAt r) ∧ TwoNests (massAction (networkAt r)) := by
  refine ⟨exact_network _,?_⟩
  filter_upwards [nearby_allowed hk,nearby_pair hk] with r ha h
  obtain ⟨S,T,-,ps,pt,hS,hT,hd⟩ := h
  rw [varying_field]
  exact ⟨ha,pair_of_disjoint zt hS hT ps.2 pt.2 hd⟩

theorem rational_eight_of_quadratic (zt : QuadraticTheory)
    {k : ℝ} (hk : ExactEight k) :
    ratesAt k ∈ closure {r : Rates | (networkAt r).length = 8 ∧ DistinctSteps (networkAt r) ∧
      SmallProducts (networkAt r) ∧ Admissible (networkAt r) ∧ RationalRates (networkAt r) ∧
      TwoNests (massAction (networkAt r))} := by
  apply mem_closure_iff_frequently.mpr
  apply ((rational_dense (ratesAt k)).and_eventually (nearby_eight_of_quadratic zt hk).2).mono
  rintro r ⟨hr,ha,ht⟩
  exact ⟨rfl,(fixed_steps r).1,(fixed_steps r).2,ha,hr,ht⟩

theorem rational_example_of_quadratic (zt : QuadraticTheory) :
    ∃ r : Rates, (networkAt r).length = 8 ∧ DistinctSteps (networkAt r) ∧
      SmallProducts (networkAt r) ∧ Admissible (networkAt r) ∧ RationalRates (networkAt r) ∧
      TwoNests (massAction (networkAt r)) := by
  obtain ⟨k,hk⟩ := eight_exact
  exact (mem_closure_iff_frequently.mp (rational_eight_of_quadratic zt hk)).exists

theorem cycle_upper_of_quadratic (zt : QuadraticTheory) :
    ∃ N : Network, N.length = 8 ∧ Admissible N ∧ SmallProducts N ∧ DistinctSteps N ∧
      RationalRates N ∧ SeparatedCycles (massAction N) := by
  obtain ⟨r,hl,hd,hp,ha,hq,S,T,_,_,hne,_,hs,ht,_,_,_,_,_,_,hdis⟩ := rational_example_of_quadratic zt
  exact ⟨networkAt r,hl,ha,hp,hd,hq,S,T,hne,hs,ht,hdis⟩

theorem reaction_bounds_of_quadratic (zt : QuadraticTheory) :
    sInf counts ∈ counts ∧ 5 ≤ sInf counts ∧ sInf counts ≤ 8 := by
  obtain ⟨N,hN,ha,hp,hd,-,hc⟩ := cycle_upper_of_quadratic zt
  have hu : 8 ∈ counts := ⟨N,hN,ha,hp,hd,hc⟩
  have hm := Nat.sInf_mem (show counts.Nonempty from ⟨8,hu⟩)
  refine ⟨hm,?_,Nat.sInf_le hu⟩
  obtain ⟨M,hM,h₁,h₂,-,h₃⟩ := hm
  exact (cycle_lower zt M h₁ h₂ h₃).trans_eq hM

end PositiveCycles.Examples
