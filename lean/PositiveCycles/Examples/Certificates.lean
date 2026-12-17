/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Data

/-! # Exact certificates for the two network realizations -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

def directional (f : ℝ → ℝ → ℝ) (u v a b : ℝ) : ℝ :=
  deriv (fun t => f (u+t*a) (v+t*b)) 0

def energyRate (u v : ℝ) : ℝ := directional energy u v (du u v) (dv u v)
def angularNumerator (u v : ℝ) : ℝ := u*dv u v-v*du u v

def modifiedDiv (u v : ℝ) : ℝ :=
  deriv (fun t => du t v) u + deriv (fun t => dv u t) v -
    directional phi u v (du u v) (dv u v)

structure ExactEleven : Prop where
  size : eleven.length = 11
  steps : DistinctSteps eleven
  admissible : Admissible eleven
  small : SmallProducts eleven
  rational : RationalRates eleven
  field : massAction eleven = baseField
  simple : FourSimple baseField
  fixed : Equilibrium baseField p ∧ Equilibrium baseField q ∧ p ≠ q
  determinant : baseField.det p = 2+μ ∧ baseField.det q = 2+μ
  traces : baseField.trace p = -μ ∧ baseField.trace q = μ
  symmetry : ∀ z, baseField.eval (reflect z) = baseField.eval z
  coordinates : ∀ u v, baseField.eval (fromLocal (u,v)) = (du u v,2*du u v-dv u v)

structure EnergyBounds : Prop where
  estimate : ∀ u v, 0 < rSq u v → rSq u v ≤ R^2 →
    |energy u v-rSq u v| < rSq u v/1000 ∧
    1999*rSq u v/1000 < directional energy u v u v ∧
    |energyRate u v+μ*rSq u v-24*(rSq u v)^2| < μ*rSq u v/20 ∧
    199*rSq u v/100 < angularNumerator u v
  rim : ∀ u v, rSq u v = R^2 → μ/16 < energy u v
  innerRate : ∀ u v, rSq u v ≤ R^2 → energy u v = μ/32 → energyRate u v < 0
  outerRate : ∀ u v, rSq u v ≤ R^2 → energy u v = μ/16 → 0 < energyRate u v
  divergence : ∀ u v, AnnulusUV u v → μ/3 < modifiedDiv u v
  enclosure : ∀ u v, AnnulusUV u v →
    17/10^8 < Real.sqrt (rSq u v) ∧ Real.sqrt (rSq u v) < 26/10^8
  separated : ∀ z, Annulus z → Positive z ∧ Positive (reflect z) ∧ ¬Annulus (reflect z)

structure ExactEight (k : ℝ) : Prop where
  parameter : 2 < k ∧ k < 3 ∧ H k = 0 ∧ IsAlgebraic ℚ k
  size : (eight k).length = 8
  steps : DistinctSteps (eight k)
  admissible : Admissible (eight k)
  small : SmallProducts (eight k)
  algebraic : AlgebraicRates (eight k)
  field : massAction (eight k) = eightField k
  left_inv : Function.LeftInverse (chartInv k) (chart k)
  right_inv : Function.RightInverse (chartInv k) (chart k)
  derivative : ∀ z w, HasDerivAt (fun t : ℝ => chart k (z + t • w)) (push k w) 0
  transport : ∀ z, (eightField k).eval (chart k z) = push k (baseField.eval z)
  positive : ∀ z, Annulus z → Positive (chart k z) ∧ Positive (chart k (reflect z))

end PositiveCycles.Examples
