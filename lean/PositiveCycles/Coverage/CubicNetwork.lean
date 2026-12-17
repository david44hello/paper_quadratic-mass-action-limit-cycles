/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Degree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Realizing a quadratic field times the first coordinate

Increasing the first exponent of each monomial by one permits either
sign for the first component. Only the coefficients of the second
component along the horizontal axis still constrain the construction.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

namespace Degree

open Examples

variable {f : Field}

def realizeThree (f : Field) : Network :=
  term 1 0 f.P.c f.Q.c ++ term 2 0 f.P.x f.Q.x ++ term 1 1 f.P.y f.Q.y ++
  term 3 0 f.P.xx f.Q.xx ++ term 2 1 f.P.xy f.Q.xy ++ term 1 2 f.P.yy f.Q.yy

private theorem append {M N : Network} (hm : Three M) (hn : Three N) : Three (M++N) :=
  fun a ha => (List.mem_append.mp ha).elim (hm a) (hn a)

private theorem bound {i j : ℕ} (h : i+j ≤ 3) (a b : ℝ) : Three (term i j a b) := by
  apply append
  · unfold xStep
    split
    · simp [Three]
    · rename_i ha; simp [Three,h,abs_pos.mpr ha]
  · unfold yStep
    split
    · simp [Three]
    · rename_i hb; simp [Three,h,abs_pos.mpr hb]

theorem size (f : Field) : Three (realizeThree f) := by
  unfold realizeThree
  repeat' first | exact bound (by decide) _ _ | apply append

private theorem add_action (M N : Network) (z : Point) :
    action (M++N) z = action M z + action N z := by simp [action]

private theorem act_term (i j : ℕ) (a b : ℝ) (ha : i = 0 → 0 ≤ a) (hb : j = 0 → 0 ≤ b)
    (z : Point) : action (term i j a b) z = (a*z.1^i*z.2^j,b*z.1^i*z.2^j) := by
  have hx : action (xStep i j a) z = (a*z.1^i*z.2^j,0) := by
    unfold xStep
    split
    · rename_i h; simp [action,h,Prod.mk_zero_zero]
    · simp [action,contribution]
      linear_combination z.1^i*z.2^j * step_eq i a ha
  have hy : action (yStep i j b) z = (0,b*z.1^i*z.2^j) := by
    unfold yStep
    split
    · rename_i h; simp [action,h,Prod.mk_zero_zero]
    · simp [action,contribution]
      linear_combination z.1^i*z.2^j * step_eq j b hb
  rw [term,add_action,hx,hy]
  simp

theorem exact_action (h₀ : 0 ≤ f.Q.c) (h₁ : 0 ≤ f.Q.x) (h₂ : 0 ≤ f.Q.xx) :
    action (realizeThree f) = multiplied f := by
  funext z
  simp only [realizeThree,add_action]
  rw [act_term 1 0 _ _ (by simp) (fun _ => h₀),
    act_term 2 0 _ _ (by simp) (fun _ => h₁),act_term 1 1 _ _ (by simp) (by simp),
    act_term 3 0 _ _ (by simp) (fun _ => h₂),act_term 2 1 _ _ (by simp) (by simp),
    act_term 1 2 _ _ (by simp) (by simp)]
  apply Prod.ext <;> simp [multiplied,Field.eval,Quad.eval] <;> ring

end Degree

end Coverage
end PositiveCycles
