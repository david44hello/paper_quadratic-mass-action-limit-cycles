/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.ClassicalFoci
public import PositiveCycles.Examples.Normal
import Mathlib.Tactic.Linarith

/-! # Transporting the linearization and local index

An invertible affine map and a choice of time direction suffice.
The determinant of the linear part of the chart may have either sign.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

namespace ClassicalChart

open Charts

variable {a : Data} {f g : Field} {L : Charts.Change} {w : Point} {s : ℝ}

private theorem twice (k : Field) (p v : Point) :
    Charts.diff k p v = (2:ℝ) • Examples.Isolation.jac k p v := by
  rw [diff_eval]
  rfl

theorem conjugate (hs : s = 1 ∨ s = -1)
    (he : ∀ z, g.eval (w+L z) = s • L (f.eval z)) (z u : Point) :
    Examples.Isolation.jac g (w+L z) (L u) = s • L (Examples.Isolation.jac f z u) ∧
      g.det (w+L z) = f.det z := by
  have hd (v : Point) : Charts.diff g (w+L z) (L v) = s • L (Charts.diff f z v) := by
    rw [Charts.diff,add_assoc w (L z) (L v),← map_add,add_sub_assoc,← map_sub,
      he,he,Charts.diff,map_sub,smul_sub]
  constructor
  · have hm := hd u
    rw [twice,twice,map_smul,smul_comm s (2:ℝ)] at hm
    exact smul_right_injective Point (two_ne_zero : (2:ℝ) ≠ 0) hm
  · have h := cross_diff g (w+L z) (L e₁) (L e₂)
    have ht (x y : Point) : cross (s • x) (s • y) = cross x y := by
      rcases hs with rfl | rfl <;> simp [cross]
    rw [hd,hd,ht,cross_map,cross_diff,show cross e₁ e₂ = 1 by simp [cross,e₁,e₂],mul_one] at h
    change area L * (4*f.det z) = 4*g.det (w+L z) * area L at h
    apply mul_left_cancel₀ (area_ne L)
    linarith

theorem preserve (hs : s = 1 ∨ s = -1)
    (he : ∀ z, g.eval (w+L z) = s • L (f.eval z)) {p : Point}
    (hp : Equilibrium f p) (hd : f.det p ≠ 0) :
    LocalIndex g (w+L p) (Real.sign (f.det p)) := by
  have hz : Equilibrium g (w+L p) := by
    rw [Equilibrium,he,show f.eval p = 0 from hp,map_zero,smul_zero]
  have h := (conjugate hs he p 0).2
  rw [← h]
  exact simple_index hz (h.trans_ne hd)

end ClassicalChart

end Coverage
end PositiveCycles
