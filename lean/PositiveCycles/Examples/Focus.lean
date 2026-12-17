/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.ChordZero
public import PositiveCycles.Examples.LineCross
public import PositiveCycles.Geometry
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Existence and the discriminant of enclosed equilibria -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set ChordZero

theorem enclosed {G : Field} {S : Orbit} (hs : PeriodicOrbit G S) :
    ∃ z, Surrounds G S z := by
  obtain ⟨x,hx,y,hy,t,ht,he⟩ := chord_zero hs
  let v := y-x
  let z := x+t • v
  have hv : v ≠ 0 := by
    intro h
    change Equilibrium G (x+t • v) at he
    rw [h,smul_zero,add_zero] at he
    exact hs.regular hx he
  refine ⟨z,he,?_⟩
  rcases le_total 0 (lin G z v * quad G v) with h|h
  · refine inside_ray hs he hv h ⟨1-t,sub_pos.mpr ht.2,?_⟩
    have hh : z+(1-t) • v = y := by
      rw [show z = x+t • v from rfl,add_assoc,← add_smul,show t+(1-t) = 1 by ring,one_smul]
      simp [v]
    rwa [hh]
  · have hh : 0 ≤ lin G z (-v) * quad G (-v) := by
      rw [lin_neg,quad_neg,mul_neg]
      exact neg_nonneg.mpr h
    refine inside_ray hs he (neg_ne_zero.mpr hv) hh ⟨t,ht.1,?_⟩
    simpa [z] using hx

theorem real_direction {G : Field} {z : Point} (h : 4*G.det z ≤ G.trace z^2) :
    ∃ v : Point, v ≠ 0 ∧ lin G z v = 0 := by
  by_cases hb : G.P.dy z = 0
  · exact ⟨(0,1),by simp,by simp [lin,Quad.slope,hb]⟩
  let D := G.trace z^2 - 4*G.det z
  refine ⟨(2*G.P.dy z,G.Q.dy z-G.P.dx z+Real.sqrt D),?_,?_⟩
  · exact fun he => mul_ne_zero two_ne_zero hb (congrArg Prod.fst he)
  · have hh : Real.sqrt D ^ 2 = (G.P.dx z+G.Q.dy z)^2 -
        4*(G.P.dx z*G.Q.dy z-G.P.dy z*G.Q.dx z) := Real.sq_sqrt (sub_nonneg.mpr h)
    simp only [lin,Quad.slope]
    linear_combination G.P.dy z*hh

theorem enclosed_focus {G : Field} {S : Orbit} {z : Point}
    (hs : PeriodicOrbit G S) (hz : Surrounds G S z) : Focus G z := by
  refine ⟨hz.1,lt_of_not_ge ?_⟩
  intro h
  obtain ⟨v,hv,he⟩ := real_direction h
  obtain ⟨t,-,ht⟩ := hz.2.hit v hv
  exact lin_ne hs hz.1 hv ⟨_,ht,on_line z v t⟩ he

end PositiveCycles.Examples
