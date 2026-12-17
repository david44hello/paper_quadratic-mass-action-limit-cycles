/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Quadratic restrictions on chords and coordinate exchange -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Quad

/-- Homogeneous quadratic part. -/
def top (p : Quad) (v : Point) : ℝ := p.xx * v.1^2 + p.xy * v.1 * v.2 + p.yy * v.2^2

def slope (p : Quad) (z v : Point) : ℝ := p.dx z * v.1 + p.dy z * v.2

theorem along (p : Quad) (z v : Point) (t : ℝ) :
    p.eval (z + t • v) = p.top v * (t*t) + p.slope z v*t + p.eval z := by
  simp only [eval, top, slope, dx, dy, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem slope_along (p : Quad) (z v : Point) (t : ℝ) :
    p.slope (z + t • v) v = 2 * p.top v * t + p.slope z v := by
  simp only [slope, dx, dy, top, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Restricted to the line y = h x + c, two distinct zeros determine
the entire quadratic up to its leading coefficient. -/
theorem chord {p : Quad} {a b h c : ℝ} (hab : a < b)
    (ha : p.eval (a,h*a+c) = 0) (hb : p.eval (b,h*b+c) = 0) (t : ℝ) :
    p.eval (t,h*t+c) = p.top (1,h) * (t-a) * (t-b) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hab.ne)
  simp only [eval, top] at ha hb ⊢
  linear_combination (t-b) * ha + (a-t) * hb

theorem chord_slope {p : Quad} {a b h c : ℝ} (hab : a < b)
    (ha : p.eval (a,h*a+c) = 0) (hb : p.eval (b,h*b+c) = 0) (t : ℝ) :
    p.dx (t,h*t+c) + h * p.dy (t,h*t+c) = p.top (1,h) * (2*t-a-b) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hab.ne)
  simp only [eval, top, dx, dy] at ha hb ⊢
  linear_combination ha - hb

/-- Divided difference in the transverse coordinate. -/
def remainder (p : Quad) (h c : ℝ) (z : Point) : ℝ :=
  p.y + p.xy*z.1 + p.yy*(z.2 + h*z.1 + c)

theorem transverse (p : Quad) (h c : ℝ) (z : Point) :
    p.eval z = p.eval (z.1, h*z.1+c) + (z.2-h*z.1-c) * p.remainder h c z := by
  simp only [eval, remainder]
  ring

def exchange (p : Quad) : Quad := ⟨p.c, p.y, p.x, p.yy, p.xy, p.xx⟩

@[simp] theorem exchange_eval (p : Quad) (z : Point) : p.exchange.eval z = p.eval z.swap := by
  simp only [eval, exchange, Prod.fst_swap, Prod.snd_swap]
  ring

@[simp] theorem exchange_dx (p : Quad) (z : Point) : p.exchange.dx z = p.dy z.swap := by
  simp only [dy, dx, exchange, Prod.fst_swap, Prod.snd_swap]
  ring

@[simp] theorem exchange_dy (p : Quad) (z : Point) : p.exchange.dy z = p.dx z.swap := by
  simp only [dy, dx, exchange, Prod.fst_swap, Prod.snd_swap]
  ring

end Quad

namespace Field

def exchange (f : Field) : Field := ⟨f.Q.exchange, f.P.exchange⟩

@[simp] theorem exchange_exchange (f : Field) : f.exchange.exchange = f := rfl

theorem exchange_eval (f : Field) (z : Point) : f.exchange.eval z = (f.eval z.swap).swap := by
  simp [eval, exchange]

theorem exchange_det (f : Field) (z : Point) : f.exchange.det z = f.det z.swap := by
  simp only [det, exchange, Quad.exchange_dx, Quad.exchange_dy]
  ring

theorem exchange_trace (f : Field) (z : Point) : f.exchange.trace z = f.trace z.swap := by
  simp [trace, exchange, add_comm]

end Field
end PositiveCycles
