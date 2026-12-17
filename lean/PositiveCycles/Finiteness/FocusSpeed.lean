/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.FarEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # A signed radius, its inverse and the two actual limiting slopes -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Profiles
open Set Filter Topology Plane Cherkas Escape GraphFrame Real

variable {f : Field} {p q z : Point} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

def signed (f : Field) (a t : ℝ) := if t < 0 then -U f a t else U f a t

def normSlope (f : Field) (a : ℝ) := a^2 * f.det (a,-1/a) * H f a ^ 2

def speed (f : Field) (a t : ℝ) :=
  if t = 0 then √(normSlope f a) else V f a t / signed f a t

variable {t : ℝ}

theorem at_axis (hf : Canonical f p q) (hz : z = p ∨ z = q) :
    z.1 ≠ 0 ∧ z.2 = -1/z.1 :=
  hyperbola hf (hz.elim (fun h => h.symm ▸ hf.left) (fun h => h.symm ▸ hf.right))

theorem deriv_W4 (hf : Canonical f p q) (hz : z = p ∨ z = q) :
    HasDerivAt (W4 f) (z.1*f.det z) z.1 := by
  obtain ⟨hn,he⟩ := at_axis hf hz
  have hh := (W4_zero hf hn).mpr (at_focus hz)
  have hd := hasDerivAt_id' z.1
  have hl := (hd.pow 2).neg.mul
    (((hd.const_mul f.Q.x).const_add f.Q.c).add ((hd.pow 2).const_mul f.Q.xx))
  have hr := hd.mul ((hd.const_mul f.Q.xy).const_add f.Q.y)
  convert! (hl.add hr).sub_const f.Q.yy using 1
  simp only [Field.det,hf.first,Quad.dx,Quad.dy,he]
  simp only [W4] at hh
  norm_num
  field_simp
  linear_combination -2*hh

@[simp] theorem X_zero (a : ℝ) : X a 0 = a := by simp [X]
@[simp] theorem G_zero (f : Field) (a : ℝ) : G f a 0 = 0 := by simp [G,potential]
@[simp] theorem U_zero (f : Field) (a : ℝ) : U f a 0 = 0 := by simp [U,radius_eq]
@[simp] theorem signed_zero (f : Field) (a : ℝ) : signed f a 0 = 0 := by simp [signed]

theorem norm_eq (hf : Canonical f p q) (hz : z = p ∨ z = q) :
    normSlope f z.1 = z.1^2 * f.det z * H f z.1 ^ 2 := by
  have he : (z.1,-1/z.1) = z := Prod.ext rfl (at_axis hf hz).2.symm
  rw [normSlope,he]

theorem norm_pos (hf : Canonical f p q) (hz : z = p ∨ z = q) (ho : Occupied f z) :
    0 < normSlope f z.1 := by
  have hn := (at_axis hf hz).1
  rw [norm_eq hf hz]
  have hp : 0 < f.det z := by linarith only [ho.focus_direct.2,sq_nonneg (f.trace z)]
  exact mul_pos (mul_pos (sq_pos_of_ne_zero hn) hp) (sq_pos_of_pos (H_pos _ hn))

theorem V_zero (hf : Canonical f p q) (hz : z = p ∨ z = q) :
    V f z.1 0 = 0 := by
  rw [V,X_zero,(W4_zero hf (at_axis hf hz).1).mpr (at_focus hz),zero_mul]

theorem V_deriv (hf : Canonical f p q) (hz : z = p ∨ z = q) :
    HasDerivAt (V f z.1) (normSlope f z.1) 0 := by
  have hn := (at_axis hf hz).1
  have hw := (W4_zero hf hn).mpr (at_focus hz)
  have hd : HasDerivAt (W4 f) (z.1*f.det z) (X z.1 0) := by
    rw [X_zero]
    exact deriv_W4 hf hz
  convert! (hd.comp 0 (X_deriv z.1 0)).mul ((weight_deriv f hn 0).pow 2) using 1
  simp only [Function.comp_apply,Pi.pow_apply,X_zero,hw,norm_eq hf hz]
  ring

end PositiveCycles.Profiles
