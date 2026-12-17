/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Generic.Forms
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The binary quadratic resultant detects common points at infinity -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Conics

theorem square_root (z : ℂ) : ∃ w : ℂ, w^2 = z :=
  IsAlgClosed.exists_pow_nat_eq z (by decide)

theorem binary_zero (a b c : ℂ) :
    ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ a*x^2+b*x*y+c*y^2 = 0 := by
  by_cases ha : a = 0
  · exact ⟨1,0,Or.inl one_ne_zero,by simp [ha]⟩
  obtain ⟨s,hs⟩ := square_root (discrim a b c)
  rw [sq] at hs
  refine ⟨(-b+s)/(2*a),1,Or.inr one_ne_zero,?_⟩
  simpa only [sq,one_mul,mul_one] using
    (quadratic_eq_zero_iff ha hs.symm ((-b+s)/(2*a))).mpr (Or.inl rfl)

namespace Binary

variable {a b c d e g : ℂ}

theorem dependent_zero (hu : b*g-c*e = 0) (hv : c*d-a*g = 0) (hw : a*e-b*d = 0) :
    ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ a*x^2+b*x*y+c*y^2 = 0 ∧ d*x^2+e*x*y+g*y^2 = 0 := by
  obtain ⟨x,y,hn,h⟩ := binary_zero a b c
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · by_cases hc : c = 0
      · obtain ⟨s,t,ht,hg⟩ := binary_zero d e g
        exact ⟨s,t,ht,by simp [ha,hb,hc],hg⟩
      refine ⟨x,y,hn,h,(mul_eq_zero.mp ?_).resolve_left hc⟩
      linear_combination g*h + x^2*hv - x*y*hu
    refine ⟨x,y,hn,h,(mul_eq_zero.mp ?_).resolve_left hb⟩
    linear_combination e*h - x^2*hw + y^2*hu
  refine ⟨x,y,hn,h,(mul_eq_zero.mp ?_).resolve_left ha⟩
  linear_combination d*h + x*y*hw - y^2*hv

theorem minor_zero (h : (c*d-a*g)^2 - (b*g-c*e)*(a*e-b*d) = 0) :
    ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ a*x^2+b*x*y+c*y^2 = 0 ∧ d*x^2+e*x*y+g*y^2 = 0 := by
  by_cases hu : b*g-c*e = 0
  · by_cases hw : a*e-b*d = 0
    · exact dependent_zero hu (by simpa [hu] using h) hw
    refine ⟨c*d-a*g,a*e-b*d,Or.inr hw,?_,?_⟩
    · linear_combination a*h
    · linear_combination d*h
  refine ⟨b*g-c*e,c*d-a*g,Or.inl hu,?_,?_⟩
  · linear_combination c*h
  · linear_combination g*h

theorem vanishes {x y : ℂ} (hn : x ≠ 0 ∨ y ≠ 0)
    (hp : a*x^2+b*x*y+c*y^2 = 0) (hq : d*x^2+e*x*y+g*y^2 = 0) :
    (c*d-a*g)^2 - (b*g-c*e)*(a*e-b*d) = 0 := by
  let u := b*g-c*e
  let v := c*d-a*g
  let w := a*e-b*d
  have h₁ : -v*x^2 + u*x*y = 0 := by unfold u v; linear_combination g*hp - c*hq
  have h₂ : w*x^2 - u*y^2 = 0 := by unfold u w; linear_combination e*hp - b*hq
  have h₃ : v*y^2 - w*x*y = 0 := by unfold v w; linear_combination d*hp - a*hq
  change v^2-u*w = 0
  rcases hn with hx|hy
  · apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 4 hx)
    linear_combination (-v*x^2-u*x*y)*h₁ - u*x^2*h₂
  · apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 4 hy)
    linear_combination (v*y^2+w*x*y)*h₃ + w*y^2*h₂

end Binary

theorem infinity_iff (f : Field) : NoInfinity f ↔ resultant f ≠ 0 := by
  let a : ℂ := f.P.xx
  let b : ℂ := f.P.xy
  let c : ℂ := f.P.yy
  let d : ℂ := f.Q.xx
  let e : ℂ := f.Q.xy
  let g : ℂ := f.Q.yy
  have hres : (resultant f : ℂ) = (c*d-a*g)^2 - (b*g-c*e)*(a*e-b*d) := by
    simp only [resultant,a,b,c,d,e,g,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  rw [← Complex.ofReal_ne_zero,hres]
  constructor
  · intro hi hh
    obtain ⟨x,y,hn,hp,hq⟩ := Binary.minor_zero hh
    have hz := hi (x,y) hp hq
    exact hn.elim (fun h => h (congrArg Prod.fst hz)) (fun h => h (congrArg Prod.snd hz))
  · intro hn z hp hq
    by_contra he
    exact hn (Binary.vanishes (x := z.1) (y := z.2)
      (or_iff_not_imp_left.mpr fun h₁ h₂ => he (Prod.ext (not_ne_iff.mp h₁) h₂)) hp hq)

end Conics
end PositiveCycles
