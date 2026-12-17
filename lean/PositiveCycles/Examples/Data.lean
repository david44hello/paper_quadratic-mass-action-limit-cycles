/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Network

/-! # Fields and coordinate changes in the two-nest example -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

def μ : ℝ := 1/10^12
def R : ℝ := 1/2000000
def p : Point := (1,2)
def q : Point := (2,3)

def baseField : Field :=
  ⟨⟨0,-2,1,4,-4,1⟩,⟨10+3*μ,2+μ,-(10+3*μ),16-2*μ,-(20-2*μ),8⟩⟩

def eleven : Network :=
  [⟨1,0,0,0,2⟩, ⟨0,1,1,1,1⟩, ⟨2,0,3,0,4⟩, ⟨1,1,0,1,4⟩, ⟨0,2,1,2,1⟩,
   ⟨0,0,0,1,10+3*μ⟩, ⟨1,0,1,1,2+μ⟩, ⟨0,1,0,0,10+3*μ⟩,
   ⟨2,0,2,1,16-2*μ⟩, ⟨1,1,1,0,20-2*μ⟩, ⟨0,2,0,3,8⟩]

def reflect (z : Point) : Point := (3-z.1,5-z.2)
def toLocal (z : Point) : Point := (z.1-1,2*z.1-z.2)
def fromLocal (z : Point) : Point := (1+z.1,2+2*z.1-z.2)

def du (_u v : ℝ) : ℝ := -v + v^2
def dv (u v : ℝ) : ℝ := 2*u-8*u^2+12*u*v-6*v^2+μ*(u-v)*(1-2*u)
def rSq (u v : ℝ) : ℝ := u^2+v^2/2

def energy (u v : ℝ) : ℝ :=
  rSq u v + μ/2*(u^2-u*v) - 32/3*u^3 - 6*u*v^2 - 7/3*v^3 +
    24*u^4 + 12*u^3*v + 30*u*v^3 + 3/2*v^4

def phi (u v : ℝ) : ℝ := 12*u + 6*v + 36*u^2

def AnnulusUV (u v : ℝ) : Prop :=
  μ/32 ≤ energy u v ∧ energy u v ≤ μ/16 ∧ rSq u v ≤ R^2

def Annulus (z : Point) : Prop := AnnulusUV (toLocal z).1 (toLocal z).2

def B (k : ℝ) : ℝ := k+6-(6+μ)/k
def A (k : ℝ) : ℝ := (12+3*μ-k-B k)/(12+2*μ)
def C (k : ℝ) : ℝ := (1-A k)*(10+3*μ-(8+2*μ)*A k)
def U (k : ℝ) : ℝ := 8+2*μ-(12+2*μ)*k+(6+k)*k^2
def H (k : ℝ) : ℝ := (16+4*μ)*A k-(18+5*μ)+k*B k

def chart (k : ℝ) (z : Point) : Point :=
  (z.1-A k,(k*(z.1-A k)-(2*z.1-z.2))/B k)

def chartInv (k : ℝ) (z : Point) : Point :=
  (z.1+A k,2*(z.1+A k)-k*z.1+B k*z.2)

def push (k : ℝ) (w : Point) : Point := (w.1,(w.2+(k-2)*w.1)/B k)

def eight (k : ℝ) : Network :=
  [⟨0,0,0,1,C k/B k⟩, ⟨1,0,0,0,k⟩, ⟨0,1,1,0,B k⟩, ⟨1,1,0,0,2*k*B k⟩,
   ⟨2,0,3,0,k^2⟩, ⟨2,0,2,1,U k/B k⟩, ⟨0,2,1,2,(B k)^2⟩, ⟨0,2,0,3,(k+6)*B k⟩]

def eightField (k : ℝ) : Field :=
  ⟨⟨0,-k,B k,k^2,-2*k*B k,(B k)^2⟩,⟨C k/B k,0,-B k,U k/B k,-2*k*B k,(k+6)*B k⟩⟩

end PositiveCycles.Examples
