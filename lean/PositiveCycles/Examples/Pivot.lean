/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Sparse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Interchanging the constant and first homogeneous coordinate -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

def pivotPoint (z : Point) : Point := (1/z.1,z.2/z.1)
def pivotQuad (f : Quad) : Quad := ⟨f.xx,f.x,f.xy,f.c,f.y,f.yy⟩
def pivotField (G : Field) : Field := ⟨pivotQuad G.P,pivotQuad G.Q⟩

variable {G : Field} {z : Point} {f : Quad}

theorem pivot_twice (hz : Positive z) : pivotPoint (pivotPoint z) = z := by
  have h := hz.1.ne'
  apply Prod.ext <;> simp only [pivotPoint] <;> field_simp

theorem pivot_positive (hz : Positive z) : Positive (pivotPoint z) :=
  ⟨one_div_pos.mpr hz.1,div_pos hz.2 hz.1⟩

theorem pivot_eval (hz : Positive z) (f : Quad) :
    (pivotQuad f).eval (pivotPoint z) = f.eval z / z.1^2 := by
  have h := hz.1.ne'
  simp only [pivotQuad,pivotPoint,Quad.eval]
  field_simp
  ring

theorem pivot_zero (hz : Positive z) (he : Equilibrium G z) :
    Equilibrium (pivotField G) (pivotPoint z) := by
  apply Prod.ext
  · change (pivotQuad G.P).eval (pivotPoint z) = 0
    rw [pivot_eval hz,show G.P.eval z = 0 from congrArg Prod.fst he,zero_div]
  · change (pivotQuad G.Q).eval (pivotPoint z) = 0
    rw [pivot_eval hz,show G.Q.eval z = 0 from congrArg Prod.snd he,zero_div]

theorem pivot_dx (hz : Positive z) (he : f.eval z = 0) :
    (pivotQuad f).dx (pivotPoint z) = -f.dx z - z.2 / z.1 * f.dy z := by
  have h := hz.1.ne'
  calc
    _ = 2*f.eval z / z.1 - f.dx z - z.2 / z.1 * f.dy z := by
      simp only [pivotQuad,pivotPoint,Quad.dx,Quad.dy,Quad.eval]
      field_simp
      ring
    _ = _ := by rw [he,mul_zero,zero_div,zero_sub]

theorem pivot_dy (hz : Positive z) (f : Quad) :
    (pivotQuad f).dy (pivotPoint z) = f.dy z / z.1 := by
  have h := hz.1.ne'
  simp only [pivotQuad,pivotPoint,Quad.dy]
  field_simp
  ring

theorem pivot_det (hz : Positive z) (he : Equilibrium G z) :
    (pivotField G).det (pivotPoint z) = -G.det z / z.1 := by
  have hp : G.P.eval z = 0 := congrArg Prod.fst he
  have hq : G.Q.eval z = 0 := congrArg Prod.snd he
  simp only [pivotField,Field.det,pivot_dx hz hp,pivot_dx hz hq,pivot_dy hz]
  ring

theorem SameSign.pivot (h : SameSign G) : SameSign (pivotField G) := by
  obtain ⟨z,w,hz,hw,hne,he,hf,hd⟩ := h
  refine ⟨_,_,pivot_positive hz,pivot_positive hw,?_,pivot_zero hz he,pivot_zero hw hf,?_⟩
  · intro heq
    apply hne
    rw [← pivot_twice hz,heq,pivot_twice hw]
  · rw [pivot_det hz he,pivot_det hw hf,div_mul_div_comm,neg_mul_neg]
    exact div_pos hd (mul_pos hz.1 hw.1)

end PositiveCycles.Examples
