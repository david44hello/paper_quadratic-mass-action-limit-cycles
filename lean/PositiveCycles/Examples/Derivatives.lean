/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Certificates
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # Differentiating the local energy and the divergence correction -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

def energyU (u v : ℝ) : ℝ :=
  2*u+μ*(u-v/2)-32*u^2-6*v^2+96*u^3+36*u^2*v+30*v^3
def energyV (u v : ℝ) : ℝ :=
  v-μ*u/2-12*u*v-7*v^2+12*u^3+90*u*v^2+6*v^3

theorem energy_motion {u v : ℝ → ℝ} {a b t : ℝ} (hu : HasDerivAt u a t)
    (hv : HasDerivAt v b t) :
    HasDerivAt (fun s => energy (u s) (v s))
      (energyU (u t) (v t)*a + energyV (u t) (v t)*b) t := by
  have h₁ := ((hu.pow 2).add ((hv.pow 2).div_const 2)).add
    (((hu.pow 2).sub (hu.mul hv)).const_mul (μ/2))
  have h₂ := ((h₁.sub ((hu.pow 3).const_mul (32/3))).sub
    ((hu.const_mul 6).mul (hv.pow 2))).sub ((hv.pow 3).const_mul (7/3))
  have h₃ := (((h₂.add ((hu.pow 4).const_mul 24)).add (((hu.pow 3).const_mul 12).mul hv)).add
    ((hu.const_mul 30).mul (hv.pow 3))).add ((hv.pow 4).const_mul (3/2))
  convert h₃ using 1
  · rfl
  unfold energyU energyV
  norm_num
  ring

theorem phi_motion {u v : ℝ → ℝ} {a b t : ℝ} (hu : HasDerivAt u a t)
    (hv : HasDerivAt v b t) :
    HasDerivAt (fun s => phi (u s) (v s)) ((12+72*u t)*a+6*b) t := by
  convert ((hu.const_mul 12).add (hv.const_mul 6)).add ((hu.pow 2).const_mul 36) using 1
  · rfl
  norm_num
  ring

theorem line_deriv (u a : ℝ) : HasDerivAt (fun t : ℝ => u+t*a) a 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add u

theorem energy_direction (u v a b : ℝ) :
    directional energy u v a b = energyU u v*a + energyV u v*b := by
  simpa [directional] using (energy_motion (line_deriv u a) (line_deriv v b)).deriv

theorem phi_direction (u v a b : ℝ) :
    directional phi u v a b = (12+72*u)*a+6*b := by
  simpa [directional] using (phi_motion (line_deriv u a) (line_deriv v b)).deriv

theorem local_divergence (u v : ℝ) :
    deriv (fun t => du t v) u + deriv (fun t => dv u t) v = 12*u-12*v-μ*(1-2*u) := by
  have ht := hasDerivAt_id' v
  have h₁ := ((ht.const_mul (12*u)).const_add (2*u-8*u^2)).sub ((ht.pow 2).const_mul 6)
  have h₂ := h₁.add (((ht.const_sub u).const_mul μ).mul_const (1-2*u))
  have h : HasDerivAt (fun t => dv u t) (12*u-12*v-μ*(1-2*u)) v := by
    convert h₂ using 1
    · rfl
    norm_num
    ring
  rw [h.deriv,show (fun t => du t v) = fun _ : ℝ => -v + v^2 by rfl,
    deriv_const',zero_add]

theorem divergence_identity (u v : ℝ) :
    modifiedDiv u v + μ - 48*rSq u v =
      μ*(-4*u+6*v+12*u^2-12*u*v)-72*u*v^2 := by
  rw [modifiedDiv,local_divergence,phi_direction]
  unfold du dv rSq
  ring

theorem trace_local (u v : ℝ) : baseField.trace (fromLocal (u,v)) =
    modifiedDiv u v + directional phi u v (du u v) (dv u v) := by
  rw [modifiedDiv,local_divergence,sub_add_cancel]
  simp only [baseField,Field.trace,Quad.dx,Quad.dy,fromLocal]
  ring

end PositiveCycles.Examples
