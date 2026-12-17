/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.AffinePair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Jacobian determinants in an arbitrary affine chart

A centered first difference of a quadratic is twice its differential.
This identity allows a proof entirely in coordinates for either orientation.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts
open Examples

def area (L : Change) := cross (L e₁) (L e₂)

theorem cross_map (L : Change) (u v : Point) :
    cross (L u) (L v) = area L * cross u v := by
  rw [expand L u, expand L v]
  simp [cross, area]
  ring

theorem area_ne (L : Change) : area L ≠ 0 := by
  have h := cross_map L.symm (L e₁) (L e₂)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    show cross e₁ e₂ = 1 from by simp [cross, e₁, e₂]] at h
  intro e
  change 1 = area L.symm * area L at h
  rw [e, mul_zero] at h
  exact one_ne_zero h

def diff (f : Field) (z v : Point) := f.eval (z+v) - f.eval (z-v)

theorem diff_eval (f : Field) (z v : Point) :
    diff f z v = (2*f.P.slope z v, 2*f.Q.slope z v) := by
  ext <;> simp [diff, Field.eval, Quad.eval, Quad.slope, Quad.dx, Quad.dy] <;> ring

theorem cross_diff (f : Field) (z u v : Point) :
    cross (diff f z u) (diff f z v) = 4*f.det z * cross u v := by
  rw [diff_eval, diff_eval]
  simp only [Field.det, cross, Quad.slope]
  ring

variable {L : Change} {s : ℝ} {w : Point} {f g : Field}

theorem Inward.diff_eq (h : Inward f g L w s) (z v : Point) :
    diff g (w+L z) (L v) = s • L (diff f z v) := by
  rw [diff, add_assoc w (L z) (L v), ← map_add, add_sub_assoc,
    ← map_sub, h.2.2, h.2.2, diff, map_sub, smul_sub]

theorem Inward.det_eq (h : Inward f g L w s) (z : Point) : g.det (w+L z) = f.det z := by
  have he := cross_diff g (w+L z) (L e₁) (L e₂)
  rw [h.diff_eq, h.diff_eq] at he
  have hs (u v : Point) : cross (s • u) (s • v) = cross u v := by
    rcases h.2.1 with rfl | rfl <;> simp [cross]
  rw [hs, cross_map, cross_diff, show cross e₁ e₂ = 1 from by simp [cross, e₁, e₂],
    mul_one] at he
  change area L * (4*f.det z) = 4*g.det (w+L z) * area L at he
  apply mul_left_cancel₀ (area_ne L)
  linarith

theorem Inward.equilibrium (h : Inward f g L w s) {z : Point} (hz : Equilibrium f z) :
    Equilibrium g (w+L z) := by
  rw [Equilibrium, h.2.2, show f.eval z = 0 from hz, map_zero, smul_zero]

theorem pull_zero (L : Change) (w : Point) (s : ℝ) {z : Point} (hz : Equilibrium g (w+L z)) :
    Equilibrium (pull L w s g) z := by
  rw [Equilibrium, pull_eval, show g.eval (w+L z) = 0 from hz, map_zero, smul_zero]

end Charts
end PositiveCycles
