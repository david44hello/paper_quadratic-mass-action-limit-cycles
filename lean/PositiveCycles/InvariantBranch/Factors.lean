/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Restoring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The two factors in the second component and the position of the damping zero -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

variable {f : Field} {a t : ℝ} {C : Orbit}

theorem second (ha : a ≠ 0) (he : Equilibrium f (a,0)) (z : Point) :
    f.Q.eval z = -(z.1/a-1)*rest f a z.1 + damping f z.1*z.2 + f.Q.yy*z.2^2 := by
  have h := base_zero he
  unfold base at h
  unfold Quad.eval rest damping
  field_simp
  linear_combination h

theorem right_damping (ha : a ≠ 0) (ht : damping f t = 0) (x : ℝ) :
    damping f x = (f.Q.xy*a)*(x/a-t/a) := by
  unfold damping at *
  field_simp
  linarith only [ht]

theorem left_damping {x : ℝ} (ht : damping f t = 0) (hnt : t ≠ 0) (hx : x ≠ 0) :
    (a/x)*damping f x = f.Q.y * (a/x-a/t) := by
  unfold damping at *
  field_simp
  linear_combination a*x*ht

theorem orient (c : ℝ) (hc : c ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ*c := by
  rcases hc.lt_or_gt with h|h
  · exact ⟨-1,.inr rfl,by simpa using h⟩
  · exact ⟨1,.inl rfl,by simpa using h⟩

theorem ratio_pos {a x : ℝ} (hx : 0 < a*x) : 0 < x/a :=
  div_pos_iff.mpr (mul_pos_iff.mp ((mul_comm _ _).trans_gt hx))

theorem position (hn : Normal f) (hc : C ∈ Nest f (a,0)) (hd : damping f a ≠ 0) :
    ∃ t, 0 < a*t ∧ 0 < rest f a t ∧ damping f t = 0 ∧
      ((1 < t/a ∧ f.Q.xy*a ≠ 0) ∨ (1 < a/t ∧ f.Q.y ≠ 0)) := by
  have ha : a ≠ 0 := (axis hn hc).1
  obtain ⟨z,hz,ht⟩ := root hn hc.1.1 (side hn hc)
  have hp : 0 < a*z.1 := side hn hc z hz
  have hnt := right_ne_zero_of_mul hp.ne'
  have he := right_damping ha ht a
  have hne := ratio_pos hp
  refine ⟨_,hp,rest_pos hn hc hz,ht,?_⟩
  rw [div_self ha] at he
  rw [he] at hd
  rcases (sub_ne_zero.mp (right_ne_zero_of_mul hd)).lt_or_gt with h|h
  · exact .inl ⟨h,left_ne_zero_of_mul hd⟩
  · refine .inr ⟨?_,?_⟩
    · rw [← inv_div]
      exact one_lt_inv₀ hne |>.mpr h
    · intro hy
      rw [damping,hy,zero_add] at ht
      exact left_ne_zero_of_mul hd (by rw [(mul_eq_zero.mp ht).resolve_right hnt,zero_mul])

end InvariantBranch
end PositiveCycles
