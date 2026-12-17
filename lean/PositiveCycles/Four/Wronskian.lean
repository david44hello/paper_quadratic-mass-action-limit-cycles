/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Cubic
public import PositiveCycles.Four.Jacobian
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # One strict Wronskian sign on the entire slope line -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

namespace Form

def W (m : Form) (u : ℝ) := m.N' u*m.D u - m.N u*m.D' u

variable {m : Form} {I K : Set ℝ} {a r : ℝ}

/-- A single simple root excludes multiple roots of a quadratic. -/
theorem D_simple (ha : m.D a = 0) (ha' : m.D' a ≠ 0) (hr : m.D r = 0) :
    m.D' r ≠ 0 := by
  rcases eq_or_ne r a with rfl|hne
  · exact ha'
  have he := m.quadratic_chord a r
  rw [hr,ha,sub_zero,mul_zero] at he
  intro hd
  have hh := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)
  exact ha' (by simpa [hd] using hh)

theorem TwoIntervals.no_common (h : TwoIntervals m I K) (hr : m.D r = 0)
    (hr' : m.D' r ≠ 0) : m.N r ≠ 0 := by
  intro hn
  have hz : m.test (m.N' r / m.D' r) r = 0 := by simp [test,hr,hn]
  exact h.simple hz (by rw [div_mul_cancel₀ _ hr',sub_self])

theorem TwoIntervals.W_ne (h : TwoIntervals m I K) (ha : m.D a = 0)
    (ha' : m.D' a ≠ 0) (r : ℝ) : m.W r ≠ 0 := by
  by_cases hd : m.D r = 0
  · have hd' := D_simple ha ha' hd
    rw [W,hd,mul_zero,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (h.no_common hd hd') hd')
  have hz : m.test (m.N r / m.D r) r = 0 := by
    rw [test,div_mul_cancel₀ _ hd,sub_self]
  intro hw
  apply h.simple hz
  unfold W at hw
  field_simp
  linear_combination hw

theorem fixed_sign {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ x, f x ≠ 0) :
    (∀ x, 0 < f x) ∨ (∀ x, f x < 0) := by
  by_cases hp : ∀ x, 0 < f x
  · exact .inl hp
  push Not at hp
  obtain ⟨u,hu⟩ := hp
  right
  intro v
  by_contra! hv
  obtain ⟨x,hx⟩ := intermediate_value_univ u v hc
    (show (0:ℝ) ∈ Icc (f u) (f v) from ⟨hu,hv⟩)
  exact hn x hx

theorem TwoIntervals.W_sign (h : TwoIntervals m I K) (ha : m.D a = 0)
    (ha' : m.D' a ≠ 0) : (∀ u, 0 < m.W u) ∨ (∀ u, m.W u < 0) := by
  apply fixed_sign _ (h.W_ne ha ha')
  unfold W D D' N N' A A' B B' C J
  fun_prop

end Form

end Four
end PositiveCycles
