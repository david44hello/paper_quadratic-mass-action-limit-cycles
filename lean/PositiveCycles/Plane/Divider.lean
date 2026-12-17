/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane.Reduce
public import PositiveCycles.TransverseRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The line of off-axis equilibria between two foci -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Plane

open Charts Four

/-- The vertical axis contains the two prescribed equilibria.
The second isocline meets the open segment joining them. -/
structure Axial (f : Field) : Prop where
  left : Equilibrium f 0
  right : Equilibrium f e₂
  normal : f.P.yy ≠ 0
  positive : 0 < denom f
  cuts : intercept f ∈ Ioo (0:ℝ) 1

variable {f : Field}

theorem axial (hp : Focus f 0) (hq : Focus f e₂) : Axial f := by
  obtain ⟨m,rfl⟩ := of_zeros hp.1 hq.1
  have hd := Form.pos_det hp
  have he := Form.pos_det hq
  have ht := hp.2
  simp only [e₂,Form.field,Field.det,Field.trace,Quad.dx,Quad.dy,Prod.fst_zero,
    Prod.snd_zero] at hd he ht
  have hA : m.a02 ≠ 0 := by
    intro hz
    rw [hz] at ht
    linarith only [ht,sq_nonneg (m.a10+m.b02)]
  have hw : 0 < denom m.field := by
    simp only [denom,Form.field]
    linarith only [hd,he]
  refine ⟨hp.1,hq.1,hA,hw,div_pos ?_ hw,(div_lt_one hw).mpr ?_⟩
  · simp only [Form.field]
    linarith only [hd]
  · simp only [denom,Form.field]
    linarith only [he]

theorem Axial.axis (d : Axial f) (y : ℝ) :
    f.eval (0,y) = (f.P.yy*y*(y-1),f.Q.yy*y*(y-1)) := by
  obtain ⟨m,rfl⟩ := of_zeros d.left d.right
  exact m.axis_eval y

theorem Axial.constant (d : Axial f) : base f = f.P.yy * intercept f * (intercept f - 1) := by
  have hp := congrArg Prod.fst (d.axis (intercept f))
  change f.P.eval (0,intercept f) = _ at hp
  simpa [base,Quad.eval] using hp

theorem Axial.sign (d : Axial f) : f.P.yy * base f < 0 := by
  rw [d.constant,← mul_assoc,← mul_assoc,← sq]
  exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_ne_zero d.normal) d.cuts.1)
    (sub_neg.mpr d.cuts.2)

def onDivider (f : Field) (x : ℝ) : Point := (x,intercept f + gradient f*x)

theorem Axial.zero_iff (d : Axial f) (z : Point) :
    Equilibrium f z ↔ z = 0 ∨ z = e₂ ∨
      z = onDivider f z.1 ∧ lead f*z.1^2 + middle f*z.1 + base f = 0 := by
  have h := combination d.left d.right d.positive.ne' z
  constructor
  · intro he
    have hp : f.P.eval z = 0 := congrArg Prod.fst he
    have hq : f.Q.eval z = 0 := congrArg Prod.snd he
    rw [hp,hq,mul_zero,mul_zero,sub_zero] at h
    rcases mul_eq_zero.mp h.symm with hx | hy
    · have hx' := (mul_eq_zero.mp hx).resolve_right d.positive.ne'
      have hv : f.P.yy*z.2*(z.2-1) = 0 := by
        have hu := congrArg Prod.fst (d.axis z.2)
        rw [← hx'] at hu
        exact hu.symm.trans hp
      rcases mul_eq_zero.mp hv with h₁ | h₂
      · exact Or.inl (Prod.ext hx' ((mul_eq_zero.mp h₁).resolve_left d.normal))
      · exact Or.inr (Or.inl (Prod.ext hx' (sub_eq_zero.mp h₂)))
    · have hz : z = onDivider f z.1 := Prod.ext rfl (sub_eq_zero.mp hy).symm
      exact Or.inr (Or.inr ⟨hz,(restricted f z.1).symm.trans
        ((congrArg f.P.eval hz.symm).trans hp)⟩)
  · rintro (rfl | rfl | ⟨hz,he⟩)
    · exact d.left
    · exact d.right
    · have hp := (congrArg f.P.eval hz).trans ((restricted f z.1).trans he)
      have hy : z.2 = intercept f + gradient f*z.1 := congrArg Prod.snd hz
      rw [hp,mul_zero,sub_zero,← hy,sub_self,mul_zero] at h
      exact Prod.ext hp ((mul_eq_zero.mp h).resolve_left d.normal)

end Plane
end PositiveCycles
