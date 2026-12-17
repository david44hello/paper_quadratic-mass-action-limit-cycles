/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Model
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Angular estimates for both centered systems -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

namespace Shape
variable (g : Shape) {x y : ℝ}

def energy (x y : ℝ) := g.b*x^2+g.a*x*y+y^2

def W (x y : ℝ) := y*g.P x y - x*g.Q x y

theorem lower (x y : ℝ) : (x^2+y^2)/2 ≤ g.energy x y := by
  have hb := mul_le_mul_of_nonneg_right g.hb (sq_nonneg x)
  unfold energy
  rcases le_total 0 (x*y) with h|h
  · linarith only [hb,sq_nonneg x,sq_nonneg y,mul_nonneg g.ha.le h]
  · linarith only [hb,sq_nonneg (x+y),mul_le_mul_of_nonpos_right
      (g.hac.trans c_bounds.2.le) h]

theorem expand (x y : ℝ) :
    g.W x y = g.energy x y + y^3 + c*x*y^2 - 2/9*x^3 := by
  unfold W P Q energy
  ring

theorem raw (z : Point) : spin g.field 1 z = g.W z.1 z.2 := by
  simp only [spin,eval,W,one_mul]

theorem small_angle (hx : x ≤ 1/3) (hy : -(7/10) ≤ y) (hp : 0 < x^2+y^2) :
    0 < g.W x y := by
  rw [expand]
  have hb := mul_le_mul_of_nonneg_right g.hb (sq_nonneg x)
  have ht := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
  have hv := mul_le_mul_of_nonneg_right hy (sq_nonneg y)
  rcases le_total 0 x with hs|hs
  · have hc := mul_nonneg (mul_nonneg c_bounds.1.le hs) (sq_nonneg y)
    unfold energy
    rcases le_total 0 (x*y) with h|h
    · linarith only [hb,ht,hv,hp,hc,mul_nonneg g.ha.le h,sq_nonneg x,sq_nonneg y]
    · linarith only [hb,ht,hv,hp,hc,mul_le_mul_of_nonpos_right
        (g.hac.trans c_bounds.2.le) h,sq_nonneg (7*x+4*y),sq_nonneg x,sq_nonneg y]
  have hc := mul_le_mul_of_nonpos_right c_bounds.2.le (mul_nonpos_of_nonpos_of_nonneg hs (sq_nonneg y))
  rcases le_total 0 y with h|h
  · linarith only [g.lower x y,hp,hc,mul_nonneg (sq_nonneg (y+2*x/3))
      (show 0 ≤ y-x/3 by linarith),mul_nonpos_of_nonpos_of_nonneg hs (sq_nonneg x)]
  · have ha := mul_nonneg g.ha.le (mul_nonneg_of_nonpos_of_nonpos hs h)
    have hh := mul_le_mul_of_nonneg_right hy (mul_nonneg_of_nonpos_of_nonpos hs h)
    unfold energy
    linarith only [hb,ht,hv,hp,hc,ha,hh,sq_nonneg (2*x-y),sq_nonneg x,sq_nonneg y]

theorem turning (hy : -(7/10) ≤ y) (hp : 0 < x^2+y^2) (hw : g.W x y = 0) :
    0 < x ∧ g.P x y < 0 := by
  have hx : 1/3 < x := lt_of_not_ge fun h => (g.small_angle h hy hp).ne' hw
  have h₀ : 0 < x := by linarith
  have hu := mul_le_mul_of_nonneg_right (g.hac.trans c_bounds.2.le) h₀.le
  refine ⟨h₀,?_⟩
  by_contra! hn
  rcases le_total 0 y with h|h
  · have hq : 0 ≤ g.Q x y :=
      nonneg_of_mul_nonneg_right (by unfold W at hw; linarith [mul_nonneg h hn]) h₀
    unfold Q at hq
    have hl := nonneg_of_mul_nonneg_right hq h₀
    have hc := mul_le_mul_of_nonneg_right c_bounds.2.le (mul_nonneg h₀.le h)
    unfold P at hn
    have h₁ : 1+y < x := by linarith [g.hb]
    linarith only [hu,hc,hn,h₀,mul_lt_mul_of_pos_right h₁ h₀,
      mul_le_mul_of_nonneg_right h₁.le h,mul_nonneg h₀.le h,sq_nonneg x]
  · unfold P at hn
    linarith only [hn,hu,mul_lt_mul_of_pos_right hx h₀,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg c_bounds.1.le h₀.le) h,
      mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ 1+y by linarith)]

end Shape

end Charts.Chen
end PositiveCycles
