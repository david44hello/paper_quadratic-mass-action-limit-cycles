/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Repair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Strict face inequalities while keeping two prescribed equilibria -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

/-- On the vertical ray this polynomial equals 1+y². The two factors in
each term make it vanish at the chosen positive points. -/
def axisCorrection (p q : Point) : Quad :=
  ⟨1, -p.1⁻¹-q.1⁻¹, 0, (1+p.2*q.2)/(p.1*q.1), -p.2/p.1-q.2/q.1, 1⟩

def correction (p q : Point) : Field :=
  ⟨axisCorrection p q, (axisCorrection p.swap q.swap).exchange⟩

theorem axisCorrection_eval (p q z : Point) :
    (axisCorrection p q).eval z =
    (1 - z.1/p.1) * (1 - z.1/q.1) +
    (z.2 - p.2*z.1/p.1) * (z.2 - q.2*z.1/q.1) := by
  simp only [axisCorrection, Quad.eval, div_eq_mul_inv, mul_inv_rev]
  ring

theorem correction_zero {p q : Point} (hp : Positive p) (hq : Positive q) :
    (correction p q).eval p = 0 ∧ (correction p q).eval q = 0 := by
  have term (a b : Point) (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) :
      (axisCorrection a b).eval a = 0 ∧ (axisCorrection a b).eval b = 0 := by
    simp [axisCorrection_eval, ha, hb, div_self]
  have h₁ := term p q hp.1.ne' hq.1.ne'
  have h₂ := term p.swap q.swap hp.2.ne' hq.2.ne'
  simp [correction, Field.eval, h₁, h₂]

theorem correct_faces {f : Field} {t : ℝ} (hf : Faces f) (p q : Point) (ht : 0 < t) :
    StrictFaces (pencil f (correction p q) t) := by
  have htop (P : Quad) (h : ∀ y : ℝ, 0 ≤ y → 0 ≤ P.eval (0,y)) : 0 ≤ P.yy := by
    by_contra! hn
    let y := (|P.c| + |P.y| + 1)/(-P.yy) + 1
    have hp : 0 < (|P.c| + |P.y| + 1)/(-P.yy) :=
      div_pos (by positivity) (neg_pos.mpr hn)
    have hy : 1 < y := by unfold y; linarith
    have he : -P.yy * (y - 1) = |P.c| + |P.y| + 1 := by
      rw [show y - 1 = (|P.c| + |P.y| + 1)/(-P.yy) by unfold y; ring,
        mul_div_cancel₀ _ (neg_pos.mpr hn).ne']
    have hle : P.yy * y + P.y < -|P.c| := by linarith [le_abs_self P.y]
    have hh := h y (by linarith)
    simp [Quad.eval] at hh
    linarith [mul_lt_mul_of_pos_right hle (show 0 < y by linarith),
      mul_le_mul_of_nonneg_left hy.le (abs_nonneg P.c), le_abs_self P.c]
  constructor
  · intro y hy
    simp only [pencil, correction, Quad.eval_pencil, axisCorrection_eval]
    simp only [zero_div, mul_zero, sub_zero, one_mul]
    exact add_pos_of_nonneg_of_pos (hf.1 y hy) (mul_pos ht (by nlinarith [sq_nonneg y]))
  · intro x hx
    simp only [pencil, correction, Quad.eval_pencil, Quad.exchange_eval,
      Prod.swap_prod_mk, axisCorrection_eval]
    simp only [zero_div, mul_zero, sub_zero, one_mul]
    exact add_pos_of_nonneg_of_pos (hf.2 x hx) (mul_pos ht (by nlinarith [sq_nonneg x]))
  · simpa [pencil, Quad.pencil, correction, axisCorrection] using
      add_pos_of_nonneg_of_pos (htop f.P hf.1) ht
  · have hh : 0 ≤ f.Q.exchange.yy := htop _ (fun y hy => by simpa using hf.2 y hy)
    simpa [pencil, Quad.pencil, correction, Quad.exchange, axisCorrection] using
      add_pos_of_nonneg_of_pos hh ht

theorem approx_of_strict {f : Field} {p q : Point} (hf : Faces f)
    (hp : Positive p) (hq : Positive q) (ep : Equilibrium f p) (eq : Equilibrium f q)
    (dp : 0 < f.det p) (dq : 0 < f.det q)
    (h : ∀ g : Field, StrictFaces g → Equilibrium g p → Equilibrium g q →
      0 < g.det p → 0 < g.det q → Approximable g p q) : Approximable f p q := by
  let g := correction p q
  unfold Approximable
  apply isClosed_closure.mem_of_tendsto (pencil_tendsto f g)
  filter_upwards [pencil_det_pos dp g, pencil_det_pos dq g, self_mem_nhdsWithin] with t h₁ h₂ ht
  apply h _ (correct_faces hf p q ht) _ _ h₁ h₂
  · rw [Equilibrium, eval_pencil, show f.eval p = 0 from ep, show g.eval p = 0 from
      (correction_zero hp hq).1, smul_zero, zero_add]
  · rw [Equilibrium, eval_pencil, show f.eval q = 0 from eq, show g.eval q = 0 from
      (correction_zero hp hq).2, smul_zero, zero_add]

end PositiveCycles
