/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Certificates

/-! # Cubic radial coefficient for the two-parameter family -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Focal
open Examples Real

def system (α β : ℝ) : Field := ⟨⟨0,0,-1,0,2,α⟩,⟨0,1,0,-1,0,β⟩⟩

def first (α x y : ℝ) := 2*x*y + α*y^2
def second (β x y : ℝ) := -x^2 + β*y^2

def cubic (a b c d x y : ℝ) := a*x^3+b*x^2*y+c*x*y^2+d*y^3
def quartic (A B C D E x y : ℝ) := A*x^4+B*x^3*y+C*x^2*y^2+D*x*y^3+E*y^4

/-- Normalized energy starts with x²+y². The cubic term in its derivative
is zero. Its quartic term equals 2k times the fourth power of radius.
This defines the cubic coefficient k in the radial equation. -/
def Radial (α β k : ℝ) : Prop :=
  ∃ a b c d A B C D E : ℝ, ∀ x y : ℝ,
    2*x*first α x y + 2*y*second β x y + directional (cubic a b c d) x y (-y) x = 0 ∧
    directional (cubic a b c d) x y (first α x y) (second β x y) +
      directional (quartic A B C D E) x y (-y) x = 2*k*(x^2+y^2)^2

/-- The rotation (x,y)=(-V,U) uses the parameter order of Rousseau
and Schlomiuk, equation (4.1). -/
def rsField (a b c d : ℝ) : Field := ⟨⟨0,0,-1,a,b,1⟩,⟨0,1,0,c,d,0⟩⟩

/-- The expression in equation (4.5) of Rousseau and Schlomiuk. -/
def rs (a b c d : ℝ) := (b*(a+1)-c*(d+2*a))/8

def alpha := -4*Real.sqrt 2
def beta : ℝ := -10
def transform (z : Point) : Point := (z.1-z.2/Real.sqrt 2, z.1+Real.sqrt 2*z.2)
def rotate (z : Point) : Point := (-z.2,z.1)

def localZero (z : Point) : Point :=
  (du z.1 z.2, 2*z.1-8*z.1^2+12*z.1*z.2-6*z.2^2)

def hamiltonian (α x y : ℝ) := (x^2+y^2)/2 - x^3/3 - x*y^2 - α*y^3/3

end Focal
end PositiveCycles
