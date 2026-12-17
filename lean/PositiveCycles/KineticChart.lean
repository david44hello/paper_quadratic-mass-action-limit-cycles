/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ClassicalBounds
public import PositiveCycles.Examples.Realization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The rational shear, reversed time and the two face polynomials -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts
open Examples

def lin (a : Data) := -1 + 20*a.lam + (2+20*a.c)*a.k
def quad (a : Data) := 8000*a.d + 400*(a.A-a.M) - 20*a.c - 1

def kineticField (a : Data) : Field :=
  ⟨⟨a.k*(1-a.k), -a.lam-a.c*a.k, lin a, a.A+20*a.d,
    -40*a.A+a.c+20*a.M-800*a.d, quad a⟩, ⟨0, 0, 0, a.d, a.M-40*a.d, 400*a.d-20*a.M⟩⟩

theorem face_polynomials (a : Data) (x y : ℝ) :
    (kineticField a).Q.eval (x,0) = a.d*x^2 ∧
    (kineticField a).P.eval (0,y) = a.k*(1-a.k) + lin a*y + quad a*y^2 := by
  simp [kineticField, Quad.eval]

theorem song_kinetic_bounds :
    -1 - 20/10^200 + 82/26 < lin song ∧ 8000-16*400-5*20-1 < quad song := by
  norm_num [lin, quad, Data.k, song]

theorem chen_kinetic_bounds {u v : ℝ} (hu : |u| ≤ 1/10) (hv : |v| ≤ 1/10) :
    -3+20/3 ≤ lin (chen u v) ∧ 16000/9-23 ≤ quad (chen u v) := by
  rw [abs_le] at hu hv
  simp only [lin, quad, Data.k, chen]
  constructor <;> linarith

variable {a : Data}

theorem chart_kinetic (ha : Family a) : Kinetic (kineticField a) := by
  have h : 0 ≤ lin a ∧ 0 ≤ quad a := by
    rcases ha with rfl | ⟨u, v, hu, hv, rfl⟩
    · obtain ⟨h₁, h₂⟩ := song_kinetic_bounds
      exact ⟨le_trans (by norm_num) h₁.le, le_trans (by norm_num) h₂.le⟩
    · obtain ⟨h₁, h₂⟩ := chen_kinetic_bounds hu hv
      exact ⟨le_trans (by norm_num) h₁, le_trans (by norm_num) h₂⟩
  exact ⟨mul_nonneg ha.k_bounds.1.le (sub_nonneg.mpr ha.k_bounds.2.le),
    h.1, h.2, le_rfl, le_rfl, ha.parameters.2.le⟩

theorem back_chart (a : Data) (z : Point) : back a (chart a z) = z := by
  ext <;> simp [back, chart]
  ring

theorem chart_back (a : Data) (z : Point) : chart a (back a z) = z := by
  ext <;> simp [back, chart]

theorem reversed (ha : Family a) (z : Point) :
    (kineticField a).eval (chart a z) =
      (-(a.field.P.eval z) + 20*a.field.Q.eval z, a.field.Q.eval z) := by
  have hm : a.M * a.k = 1 := mul_one_div_cancel (zero_lt_one.trans ha.parameters.1).ne'
  have hq : (kineticField a).Q.eval (chart a z) = a.field.Q.eval z := by
    simp only [kineticField, chart, Data.field, Quad.eval]
    linear_combination z.1 * hm
  refine Prod.ext ?_ hq
  change (kineticField a).P.eval (chart a z) = -(a.field.P.eval z) + 20*a.field.Q.eval z
  rw [← hq]
  simp only [kineticField, chart, Data.field, Quad.eval, lin, quad]
  ring

theorem chart_centers (a : Data) :
    chart a 0 = (20*a.k, a.k) ∧ chart a (0,1) = (20*(a.k-1), a.k-1) := by
  constructor <;> ext <;> simp [chart]
  ring

theorem rational_chart (a : Data) (ha : Family a) : ∃ r : ℚ, a.k = r := by
  rcases ha with rfl | ⟨u,v,_,_,rfl⟩
  · exact ⟨1/(25 + 8/10^52 - 9/10^13), by norm_num [song, Data.k]⟩
  · exact ⟨1/3, by norm_num [chen, Data.k]⟩

end Charts
end PositiveCycles
