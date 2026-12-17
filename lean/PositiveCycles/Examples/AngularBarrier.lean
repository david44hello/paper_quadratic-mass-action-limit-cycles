/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Strips
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # At a radial tangency the crossing sign is prescribed -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Strip

def linearPart (u v : ℝ) := (2+μ)*u^2-μ*u*v+v^2
def hU (u v : ℝ) := dv u v + u*(2-16*u+12*v+μ*(1-4*u+2*v))
def hV (u v : ℝ) := u*(12*u-12*v-μ*(1-2*u))-du u v-v*(-1+2*v)
def change (u v : ℝ) := hU u v*du u v + hV u v*dv u v
def angle (z : Point) := angularNumerator (toLocal z).1 (toLocal z).2
def sector (z : Point) := (toLocal z).1*(toLocal z).2

theorem tangent_identity (u v : ℝ) (h : angularNumerator u v = 0) :
    u*v*change u v = v^2*(1-v)*linearPart u v := by
  have he : u*hU u v+v*hV u v = 3*angularNumerator u v-linearPart u v := by
    unfold hU hV linearPart angularNumerator du dv
    ring
  have hh : u*change u v = -du u v*linearPart u v := by
    rw [h] at he
    unfold angularNumerator at h
    unfold change
    linear_combination du u v*he + hV u v*h
  calc
    _ = v*(u*change u v) := by ring
    _ = _ := by rw [hh,du]; ring

theorem linear_pos {u v : ℝ} (hv : v ≠ 0) : 0 < linearPart u v := by
  have h : linearPart u v = (2+μ/2)*u^2 + (1-μ/2)*v^2 + μ/2*(u-v)^2 := by
    rw [linearPart]; ring
  rw [h]
  have h₁ : 0 < 1-μ/2 := by norm_num [μ]
  have hm := mu_pos
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (by positivity)
    (mul_pos h₁ (sq_pos_of_ne_zero hv))) (by positivity)

variable {S : Orbit} {z : Point}

theorem sector_ne (h : S ∈ Nest baseField p) (hz : z ∈ S) (ha : angle z ≤ 0) :
    sector z ≠ 0 := by
  let u := (toLocal z).1
  let v := (toLocal z).2
  have hv : v < 1 := v_lt h (.inl hz)
  have hu : u < (2+μ)/(8+2*μ) := u_lt h hz
  have hn : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! hp
    have he : z = p := by
      rw [← local_left z,show toLocal z = (0,0) from Prod.ext hp.1 hp.2]
      simp [fromLocal,p]
    exact h.2.2.1 (he ▸ hz)
  change u*dv u v-v*du u v ≤ 0 at ha
  intro he
  rcases mul_eq_zero.mp (show u*v = 0 from he) with h₀|h₀
  · rw [h₀,zero_mul,du] at ha
    linarith [mul_pos (sq_pos_of_ne_zero (hn.resolve_left (not_not.mpr h₀))) (sub_pos.mpr hv)]
  · have hh : u*(8+2*μ) < 2+μ := (lt_div_iff₀ (by linarith [mu_pos])).mp hu
    rw [h₀,dv,du] at ha
    linarith [mul_pos (sq_pos_of_ne_zero (hn.resolve_right (not_not.mpr h₀))) (sub_pos.mpr hh)]

theorem sign_at_tangent (h : S ∈ Nest baseField p) (hz : z ∈ S) (ha : angle z = 0) :
    0 < sector z * change (toLocal z).1 (toLocal z).2 := by
  have hv := (mul_ne_zero_iff.mp (sector_ne h hz ha.le)).2
  rw [sector,tangent_identity _ _ ha]
  exact mul_pos (mul_pos (sq_pos_of_ne_zero hv) (sub_pos.mpr (v_lt h (.inl hz)))) (linear_pos hv)

end Strip

end PositiveCycles.Examples
