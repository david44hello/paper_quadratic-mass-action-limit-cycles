/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Align
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The shared polynomial is fixed by the two roots and vertical restriction -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

variable {g : Field} {a b : ℝ}

theorem horizontal_terms {P : Quad} (ha : a < 0) (hb : 0 < b)
    (hc : P.c = 1) (hl : P.eval (a,0) = 0) (hr : P.eval (b,0) = 0) :
    P.x = -(1/a+1/b) ∧ P.xx = 1/(a*b) := by
  have he (t : ℝ) : P.eval (t,0) = P.xx * (t-a) * (t-b) := by
    simpa [Quad.top] using Quad.chord (p := P) (h := 0) (c := 0) (ha.trans hb)
      (by simpa using hl) (by simpa using hr) t
  have h₀ := he 0
  have h₁ := he 1
  simp only [Quad.eval, hc, mul_zero, add_zero, mul_one, one_pow, zero_pow (by decide : 2 ≠ 0)]
    at h₀ h₁
  have ha' := ha.ne
  have hb' := hb.ne'
  have hh : P.xx = 1/(a*b) := by
    rw [eq_div_iff (mul_ne_zero ha' hb')]
    linarith only [h₀]
  refine ⟨?_,hh⟩
  rw [hh] at h₁
  field_simp at h₁ ⊢
  linarith only [h₁]

theorem vertical_terms (h : ∀ t, g.P.eval (0,t) = g.Q.eval (0,t)) :
    g.P.y = g.Q.y ∧ g.P.yy = g.Q.yy := by
  have hl := h 1
  have hr := h (-1)
  have hm := h 0
  norm_num [Quad.eval] at hl hr hm
  constructor <;> linarith

theorem mixed_order (ha : a < 0) (hb : 0 < b)
    (hx : g.P.x = -(1/a+1/b)) (hx' : g.Q.x = -(1/a+1/b))
    (ht : g.P.xx = 1/(a*b)) (ht' : g.Q.xx = 1/(a*b))
    (hy : g.P.y = g.Q.y) (hd : 0 < g.det (a,0)) : g.Q.xy < g.P.xy := by
  have ha' := ha.ne
  have hb' := hb.ne'
  have he : g.det (a,0) = ((a-b)/(a*b)) * a * (g.Q.xy - g.P.xy) := by
    rw [Field.det,Quad.dx,Quad.dy,Quad.dx,Quad.dy,hx,hx',ht,ht',hy]
    field_simp
    ring
  have hp := div_pos_of_neg_of_neg (sub_neg.mpr (ha.trans hb)) (mul_neg_of_neg_of_pos ha hb)
  rw [he] at hd
  exact sub_neg.mp ((mul_pos_iff.mp hd).resolve_left
    (fun h => (mul_neg_of_pos_of_neg hp ha).not_gt h.1)).2

end Coverage
end PositiveCycles
