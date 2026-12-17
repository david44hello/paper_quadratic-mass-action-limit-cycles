/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Lower
public import PositiveCycles.Examples.Persistence
public import Mathlib.Order.Lattice.Nat

/-! # Reaction bounds under distribution, trapping and isolation hypotheses

DirectBounds proves that the minimum is attained and lies between
five and eight without using these hypotheses.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set

theorem cycle_lower (zt : QuadraticTheory) (N : Network) (ha : Admissible N)
    (hb : SmallProducts N) (hc : SeparatedCycles (massAction N)) : 5 ≤ N.length := by
  obtain ⟨S,T,-,hs,ht,hd⟩ := hc
  obtain ⟨z,hz,-⟩ := zt.unique _ _ hs.1
  obtain ⟨w,hw,-⟩ := zt.unique _ _ ht.1
  have hne : z ≠ w := by
    rintro rfl
    exact Set.disjoint_left.mp hd hz.2 hw.2
  obtain ⟨pz,hf⟩ := zt.positive_focus hs hz
  obtain ⟨pw,hg⟩ := zt.positive_focus ht hw
  exact foci_lower N ha hb pz pw hne hf hg

theorem cycle_upper (zt : QuadraticTheory) (pb : BackwardTrapping) (iso : MultiplierIsolation) :
    ∃ N : Network, N.length = 8 ∧ Admissible N ∧ SmallProducts N ∧ DistinctSteps N ∧
      RationalRates N ∧ SeparatedCycles (massAction N) := by
  obtain ⟨r,hl,hd,hp,ha,hq,S,T,_,_,hne,_,hs,ht,_,_,_,_,_,_,hdis⟩ := rational_example zt pb iso
  exact ⟨networkAt r,hl,ha,hp,hd,hq,S,T,hne,hs,ht,hdis⟩

theorem reaction_bounds (zt : QuadraticTheory) (pb : BackwardTrapping)
    (iso : MultiplierIsolation) : sInf counts ∈ counts ∧ 5 ≤ sInf counts ∧ sInf counts ≤ 8 := by
  obtain ⟨N,hN,ha,hp,hd,-,hc⟩ := cycle_upper zt pb iso
  have hu : 8 ∈ counts := ⟨N,hN,ha,hp,hd,hc⟩
  have hm := Nat.sInf_mem (show counts.Nonempty from ⟨8,hu⟩)
  refine ⟨hm,?_,Nat.sInf_le hu⟩
  obtain ⟨M,hM,h₁,h₂,-,h₃⟩ := hm
  exact (cycle_lower zt M h₁ h₂ h₃).trans_eq hM

end PositiveCycles.Examples
