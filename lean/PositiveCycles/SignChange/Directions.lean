/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane.Axes
public import PositiveCycles.Coverage.Counts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Independent infinitesimal rotations without restrictions on the positions of the foci -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace SignChange

variable {f : Field} {p q : Point}

/-- For the rotation argument the intercept can have either sign. -/
theorem ordered (ha : p.1 < q.1) (hp : Equilibrium f p) (hq : Equilibrium f q)
    (dp : 0 < f.det p) (dq : 0 < f.det q) : Nonempty (Isocline f p q) := by
  let h := (q.2-p.2)/(q.1-p.1)
  let c := p.2-h*p.1
  have hm : h*(q.1-p.1) = q.2-p.2 := div_mul_cancel₀ _ (sub_pos.mpr ha).ne'
  have he : axis h c p.1 = p := Prod.ext rfl (by simp [axis,c])
  have he' : axis h c q.1 = q :=
    Prod.ext rfl (show h*q.1+c = q.2 by unfold c; linarith)
  have H : Chord f p.1 q.1 h c := ⟨ha,by rwa [he],by rwa [he']⟩
  obtain ⟨hl,hr⟩ := H.separates (by rwa [he]) (by rwa [he'])
  rw [he] at hl
  rw [he'] at hr
  refine ⟨⟨(f.P.top (1,h),f.Q.top (1,h)),offset h c,(second f h c).negate,
    ?_,Or.inr one_ne_zero,he ▸ offset_axis h c p.1,he' ▸ offset_axis h c q.1,
    by rwa [Line.negate_eval,neg_pos],by rw [Line.negate_eval]; exact neg_neg_of_pos hr,?_⟩⟩
  · intro hw
    have hA : f.P.top (1,h) = 0 := congrArg Prod.fst hw
    have hB : f.Q.top (1,h) = 0 := congrArg Prod.snd hw
    simp [second,Line.eval,Line.linear,hA,hB] at hl
  · intro z
    rw [Line.negate_eval,mul_neg,← H.factor]
    simp only [cross,Field.eval]
    ring

theorem separated (hne : p.1 ≠ q.1) (hp : Equilibrium f p) (hq : Equilibrium f q)
    (dp : 0 < f.det p) (dq : 0 < f.det q) : Nonempty (Isocline f p q) := by
  rcases hne.lt_or_gt with h|h
  · exact ordered h hp hq dp dq
  obtain ⟨I⟩ := ordered h hq hp dq dp
  exact ⟨I.reverse⟩

theorem directions (hne : p ≠ q) (hp : Occupied f p) (hq : Occupied f q) :
    IndependentTurns f p q := by
  have ep := hp.focus_direct.1
  have eq := hq.focus_direct.1
  have dp : 0 < f.det p := by linarith [hp.focus_direct.2,sq_nonneg (f.trace p)]
  have dq : 0 < f.det q := by linarith [hq.focus_direct.2,sq_nonneg (f.trace q)]
  by_cases hx : p.1 = q.1
  · have hy : p.swap.1 ≠ q.swap.1 := fun he => hne (Prod.ext hx he)
    obtain ⟨I⟩ := separated hy ((equilibrium_exchange _ _).mpr ep)
      ((equilibrium_exchange _ _).mpr eq)
      (by rwa [Field.exchange_det,Prod.swap_swap]) (by rwa [Field.exchange_det,Prod.swap_swap])
    exact Plane.independent I.exchange
  obtain ⟨I⟩ := separated hx ep eq dp dq
  exact Plane.independent I

end SignChange
end PositiveCycles
