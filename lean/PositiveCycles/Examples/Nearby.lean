/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.TurnOrbit
public import PositiveCycles.Examples.Persistence
public import PositiveCycles.Examples.ReactionCount

/-! # Persistence and rational realizations without an external orbit input -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set Filter Topology

variable {k : ℝ}

theorem smooth_direct (hb : B k ≠ 0) : (directFrame hb).smooth := by
  change ContDiff ℝ 1 (chartInv k) ∧ ContDiff ℝ 1 (pull k)
  unfold chartInv pull
  constructor <;> fun_prop

theorem smooth_other (hb : B k ≠ 0) : (otherFrame hb).smooth := by
  change ContDiff ℝ 1 (fun z => reflect (chartInv k z)) ∧ ContDiff ℝ 1 (fun w => -pull k w)
  unfold reflect chartInv pull
  constructor <;> fun_prop

theorem spins_direct (hk : ExactEight k) (hb : B k ≠ 0) :
    ∀ᶠ r in 𝓝 (ratesAt k), (directFrame hb).spins (varying r) := by
  apply Frame.spins_near _ _ varying_eval
  intro z
  change pull k ((varying (ratesAt k)).eval (chart k z)) = _
  rw [varying_exact,hk.transport,pull_push hb]

theorem spins_other (hk : ExactEight k) (hb : B k ≠ 0) :
    ∀ᶠ r in 𝓝 (ratesAt k), (otherFrame hb).spins (reverseField (varying r)) := by
  apply Frame.spins_near _ (fun r => reverseField (varying r))
  · simp only [reverse_eval]
    exact varying_eval.neg
  · intro z
    change -pull k ((reverseField (varying (ratesAt k))).eval (chart k (reflect z))) = _
    rw [varying_exact,reverse_eval,pull_neg,neg_neg,hk.transport,pull_push hb,symmetric]

theorem nearby_pair {k : ℝ} (hk : ExactEight k) :
    ∀ᶠ r in 𝓝 (ratesAt k), ∃ S T : Orbit, S ≠ T ∧ PositiveCycle (varying r) S ∧
      PositiveCycle (varying r) T ∧ Repelling (varying r) S ∧ Attracting (varying r) T ∧
      Disjoint {u | Inside S u} {u | Inside T u} := by
  have hb := (parameter_bounds hk.parameter.1.le hk.parameter.2.1.le).1.ne'
  filter_upwards [direct_persists hk hb,other_persists hk hb,spins_direct hk hb,spins_other hk hb]
    with r hd ho hd' ho'
  obtain ⟨S,hS,hs,u,_,hu⟩ := Frame.repeller_from_turn (smooth_direct hb) hd hd'
  obtain ⟨T,hT,ht,-⟩ := Frame.repeller_from_turn (smooth_other hb) ho ho'
  have hat := of_reverse_repelling multiplier_isolation hT
  have hne : S ≠ T := by
    intro he
    obtain ⟨z,hz,he₁⟩ := hs hu
    obtain ⟨w,hw,he₂⟩ := ht (he ▸ hu)
    have hzw : z = reflect w := hk.left_inv.injective (he₁.trans he₂.symm)
    exact (separated w hw).2.2 (hzw ▸ hz)
  refine ⟨S,T,hne,⟨hS.1,?_⟩,⟨hat.1,?_⟩,hS,hat,split_interiors hb hs ht⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := hs hz
    exact (hk.positive w hw).1
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := ht hz
    exact (hk.positive w hw).2

theorem cycle_upper_direct :
    ∃ N : Network, N.length = 8 ∧ Admissible N ∧ SmallProducts N ∧ DistinctSteps N ∧
      RationalRates N ∧ SeparatedCycles (massAction N) := by
  obtain ⟨k,hk⟩ := eight_exact
  obtain ⟨r,hq,ha,S,T,hne,hs,ht,-,-,hd⟩ :=
    ((rational_dense (ratesAt k)).and_eventually ((nearby_allowed hk).and (nearby_pair hk))).exists
  refine ⟨networkAt r,rfl,ha,(fixed_steps r).2,(fixed_steps r).1,hq,?_⟩
  rw [varying_field]
  exact ⟨S,T,hne,hs,ht,hd⟩

end PositiveCycles.Examples
