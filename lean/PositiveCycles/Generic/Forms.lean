/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Generic.Definitions
import Mathlib.Tactic.Ring

/-! # A symmetric coefficient matrix for the doubled homogenization -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Conics

abbrev Coeff := Bool × Fin 6
def coords (f : Field) (i : Coeff) : ℝ :=
  if i.1 then f.P.coeffs i.2 else f.Q.coeffs i.2
def resultant (f : Field) : ℝ :=
  (f.P.xx*f.Q.yy - f.P.yy*f.Q.xx)^2 -
  (f.P.xx*f.Q.xy - f.P.xy*f.Q.xx)*(f.P.xy*f.Q.yy - f.P.yy*f.Q.xy)

abbrev HPoint := ℂ × ℂ × ℂ
def grad (p : Quad) (z : HPoint) : HPoint :=
  (2*p.xx*z.1 + p.xy*z.2.1 + p.x*z.2.2,
   p.xy*z.1 + 2*p.yy*z.2.1 + p.y*z.2.2,
   p.x*z.1 + p.y*z.2.1 + 2*p.c*z.2.2)
def homog (p : Quad) (z : HPoint) : ℂ :=
  p.xx*z.1^2 + p.xy*z.1*z.2.1 + p.yy*z.2.1^2 +
    p.x*z.1*z.2.2 + p.y*z.2.1*z.2.2 + p.c*z.2.2^2
def ProjectiveBad (f : Field) : Prop :=
  ∃ z : HPoint, z ≠ 0 ∧ homog f.P z = 0 ∧ homog f.Q z = 0 ∧
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a • grad f.P z + b • grad f.Q z = 0


/-- The six entries, with the off-diagonal entries listed once. -/
structure Form (R : Type) where
  a : R
  b : R
  c : R
  d : R
  e : R
  g : R

namespace Form

variable {R : Type} [CommRing R]

def det (A : Form R) :=
  A.a*A.c*A.g + 2*A.b*A.d*A.e - A.a*A.e^2 - A.c*A.d^2 - A.g*A.b^2

def mixed (A B : Form R) :=
  (A.c*A.g-A.e^2)*B.a + (A.a*A.g-A.d^2)*B.c + (A.a*A.c-A.b^2)*B.g +
    2*((A.d*A.e-A.b*A.g)*B.b + (A.b*A.e-A.c*A.d)*B.d + (A.b*A.d-A.a*A.e)*B.e)

def addMul (A B : Form R) (t : R) : Form R :=
  ⟨A.a+t*B.a,A.b+t*B.b,A.c+t*B.c,A.d+t*B.d,A.e+t*B.e,A.g+t*B.g⟩

theorem det_add (A B : Form R) (t : R) :
    (A.addMul B t).det = B.det*t^3 + B.mixed A*t^2 + A.mixed B*t + A.det := by
  simp only [det,mixed,addMul]
  ring

theorem mixed_add (A B : Form R) (t : R) :
    (A.addMul B t).mixed B = 3*B.det*t^2 + 2*B.mixed A*t + A.mixed B := by
  simp only [det,mixed,addMul]
  ring

variable (A B : Form ℂ)

def act (z : HPoint) : HPoint :=
  (A.a*z.1 + A.b*z.2.1 + A.d*z.2.2,
   A.b*z.1 + A.c*z.2.1 + A.e*z.2.2,
   A.d*z.1 + A.e*z.2.1 + A.g*z.2.2)

def value (z : HPoint) : ℂ :=
  z.1*(A.act z).1 + z.2.1*(A.act z).2.1 + z.2.2*(A.act z).2.2

def lower (z : Z) := A.value (z.1,z.2,1)
def leading (z : Z) := A.value (z.1,z.2,0)
def normal (z : Z) : Z := ((A.act (z.1,z.2,1)).1,(A.act (z.1,z.2,1)).2.1)

theorem act_add (t : ℂ) (z : HPoint) :
    (A.addMul B t).act z = A.act z + t • B.act z := by
  apply Prod.ext <;> try apply Prod.ext
  all_goals simp [act,addMul]; ring

theorem value_add (t : ℂ) (z : HPoint) :
    (A.addMul B t).value z = A.value z + t * B.value z := by
  simp only [value,act_add,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem value_zero {z : HPoint} (h : A.act z = 0) : A.value z = 0 := by
  simp [value,h]

end Form

def matrix (p : Quad) : Form ℂ := ⟨2*p.xx,p.xy,2*p.yy,p.x,p.y,2*p.c⟩

theorem act_eq (p : Quad) (z : HPoint) : (matrix p).act z = grad p z := rfl

theorem value_eq (p : Quad) (z : HPoint) : (matrix p).value z = 2 * homog p z := by
  simp only [Form.value,Form.act,matrix,homog]
  ring

theorem lower_eq (p : Quad) (z : Z) : (matrix p).lower z = 2 * eval p z := by
  rw [Form.lower,value_eq]
  simp only [homog,eval]
  ring

theorem leading_eq (p : Quad) (z : Z) : (matrix p).leading z = 2 * top p z := by
  rw [Form.leading,value_eq]
  simp [homog,top]

theorem normal_eq (p : Quad) (z : Z) : (matrix p).normal z = (dx p z,dy p z) := by
  apply Prod.ext <;> simp only [Form.normal,act_eq,grad,dx,dy] <;> ring

end Conics
end PositiveCycles
