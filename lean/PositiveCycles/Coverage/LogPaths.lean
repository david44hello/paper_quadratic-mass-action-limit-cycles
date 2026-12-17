/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Winding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Continuous logarithms of paths and their increments

A continuous logarithm exists for every path in the punctured plane.
Two choices have the same increment on every subinterval.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open scoped unitInterval

theorem log_path {z : I → ℂ} (hc : Continuous z) (hz : ∀ t, z t ≠ 0) :
    ∃ g : C(I, ℂ), ∀ t, Complex.exp (g t) = z t := by
  let p : C(I, {w : ℂ // w ≠ 0}) := ⟨fun t => ⟨_, hz t⟩, hc.subtype_mk _⟩
  obtain ⟨g, he, _⟩ := Complex.isCoveringMap_exp.exists_path_lifts p
    (Complex.log (z 0)) (Subtype.ext (Complex.exp_log (hz 0)).symm)
  exact ⟨g, fun t => congrArg Subtype.val (congrFun he t)⟩

theorem increment_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {g k : X → ℂ} (hg : Continuous g) (hk : Continuous k)
    (he : ∀ t, Complex.exp (g t) = Complex.exp (k t)) (s t : X) :
    g t - g s = k t - k s := by
  have h : (fun u => g u - g s) = fun u => k u - k s := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq (hg.sub continuous_const)
      (hk.sub continuous_const) ?_ s (by simp)
    exact funext fun u => Subtype.ext (by
      change Complex.exp (g u - g s) = Complex.exp (k u - k s)
      rw [Complex.exp_sub, Complex.exp_sub, he, he])
  exact congrFun h t

/-- If the origin is missed, no point of the segment lies on the ray
opposite its initial endpoint. -/
theorem avoid_opposite {u v : ℂ} (h : ∀ t : I, u + (t : ℝ) * v ≠ 0)
    (t : I) {r : ℝ} (hr : 0 < r) : u + (t : ℝ) * v ≠ -(r : ℂ) * u := by
  intro he
  have hp : 0 < 1 + r := by linarith
  let s : I := ⟨(t : ℝ) / (1 + r), div_nonneg t.2.1 hp.le,
    (div_le_one hp).mpr (t.2.2.trans (by linarith))⟩
  apply h s
  have hn : (1 : ℂ) + r ≠ 0 := by exact_mod_cast hp.ne'
  change u + (((t : ℝ) / (1 + r) : ℝ) : ℂ) * v = 0
  rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
  apply mul_left_cancel₀ hn
  field_simp
  linear_combination he

end Coverage
end PositiveCycles
