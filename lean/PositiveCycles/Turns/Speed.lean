/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Data
public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # A lower cutoff makes the square-root equation uniformly Lipschitz -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

open Real

variable {T m M t b c s : ℝ} {k u v U V : ℝ → ℝ}

open Metric
open scoped NNReal

def speed (c r x : ℝ) := √(max (2*x) ((c*r)^2))

variable {r x y : ℝ}

theorem speed_sq (c r x : ℝ) : speed c r x ^ 2 = max (2*x) ((c*r)^2) :=
  sq_sqrt ((sq_nonneg _).trans (le_max_right _ _))

theorem min_speed (c r x : ℝ) : c*r ≤ speed c r x :=
  (le_abs_self (c*r)).trans (abs_le_of_sq_le_sq (b := speed c r x) (by rw [speed_sq]; exact le_max_right _ _)
    (sqrt_nonneg _))

theorem speed_diff (c r : ℝ) (hxy : y ≤ x) :
    0 ≤ speed c r x-speed c r y ∧ c*r*(speed c r x-speed c r y) ≤ x-y := by
  have he := sqrt_le_sqrt (max_le_max (mul_le_mul_of_nonneg_left hxy
    (by norm_num : (0:ℝ) ≤ 2)) (le_refl ((c*r)^2)))
  have hd : 0 ≤ speed c r x-speed c r y := sub_nonneg.mpr he
  have hm : speed c r x^2 ≤ speed c r y^2 + 2*(x-y) := by
    rw [speed_sq,speed_sq]
    exact max_le (by linarith [le_max_left (2*y) ((c*r)^2)])
      (by linarith [le_max_right (2*y) ((c*r)^2)])
  have ht := mul_le_mul_of_nonneg_right (add_le_add (min_speed c r x) (min_speed c r y)) hd
  exact ⟨hd,by linarith only [hm,ht]⟩

def rhs (s c m : ℝ) (k : ℝ → ℝ) (r x : ℝ) :=
  2*r*(k (m-r^2) - s*speed c r x)

theorem lipschitz_diff (hs : s = 1 ∨ s = -1) (hc : 0 < c) (hr : 0 ≤ r) (hxy : y ≤ x)
    (m : ℝ) (k : ℝ → ℝ) :
    dist (rhs s c m k r x) (rhs s c m k r y) ≤ 2/c * dist x y := by
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy),div_mul_eq_mul_div,
    abs_le]
  obtain ⟨hh,h⟩ := speed_diff c r hxy
  have hp := mul_nonneg (mul_nonneg hc.le hr) hh
  unfold rhs
  rw [neg_le,le_div_iff₀ hc,le_div_iff₀ hc]
  rcases hs with e|e <;> rw [e] <;> constructor <;> linarith only [hp,h]

theorem lipschitz (hs : s = 1 ∨ s = -1) (hc : 0 < c) (hr : 0 ≤ r) (m : ℝ) (k : ℝ → ℝ) :
    LipschitzWith ⟨2/c,by positivity⟩ (rhs s c m k r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rcases le_total y x with h|h
  · exact lipschitz_diff hs hc hr h m k
  · rw [dist_comm,dist_comm x]
    exact lipschitz_diff hs hc hr h m k

end Turns
end PositiveCycles
