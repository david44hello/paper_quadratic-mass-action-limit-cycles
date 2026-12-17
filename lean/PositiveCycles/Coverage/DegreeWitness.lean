/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.CubicAxis
public import PositiveCycles.Coverage.CubicNetwork

/-! # Necessity of the quadratic degree hypothesis

On the open quadrant a positive time change keeps the four isolated
images. The additional equilibria on the vertical axis lie outside
every one of their bounded interiors.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

namespace Degree

open Examples

variable {f : Field}

private theorem around_mul {C : Orbit} {p : Point} (h : Around f.eval C p) :
    Around (multiplied f) C p := by
  obtain ⟨hi,hp,he,hc,hu⟩ := h
  refine ⟨(preserve f hp).mpr ((as_quadratic f C).mp hi),hp,?_,hc,?_⟩
  · rw [multiplied,he,smul_zero]
  · intro z hz hin
    have hx := (hin.positive hp).1
    exact hu z ((smul_eq_zero.mp hz).resolve_left hx.ne') hin

private theorem split_mul (h : Split f.eval) : Split (multiplied f) := by
  obtain ⟨p,q,C,D,hne,hp,hq,hi,hn,hc,hd⟩ := h
  exact ⟨p,q,C,D,hne,hp,hq,hi,hn,fun i => around_mul (hc i),around_mul hd⟩

theorem no_degree_bound :
    ∃ (f : Field) (N : Network), Three N ∧ action N = multiplied f ∧
      (∀ g : Field, g.eval ≠ action N) ∧
      (∀ y : ℝ, 0 ≤ y → 0 ≤ (action N (0,y)).1) ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ (action N (x,0)).2) ∧ Split (action N) := by
  obtain ⟨A,ha,hs⟩ := ((eventually_gt_atTop (1:ℝ)).and three_one).exists
  obtain ⟨h₀,h₁,h₂⟩ := coefficients ha
  have he := exact_action h₀.le h₁.le h₂.le
  refine ⟨model A,realizeThree (model A),size _,he,?_⟩
  rw [he]
  refine ⟨cubic h₂,?_,?_,split_mul hs⟩
  · intro y _
    simp [multiplied]
  · intro x hx
    change 0 ≤ x*(model A).Q.eval (x,0)
    apply mul_nonneg hx
    simp only [Quad.eval,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    exact add_nonneg (add_nonneg h₀.le (mul_nonneg h₁.le hx)) (mul_nonneg h₂.le (sq_nonneg x))

end Degree

end Coverage
end PositiveCycles
