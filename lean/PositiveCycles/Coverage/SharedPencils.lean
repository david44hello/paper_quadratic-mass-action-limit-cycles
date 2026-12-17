/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.SharedForm
public import PositiveCycles.WeightSign
import Mathlib.Tactic.Ring

/-! # Varying the common coefficients of the two components

The two directions add the same term to both components. In the
normalized plane the second straight branch is the vertical axis.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

namespace Shared

def mixed : Field := ⟨⟨0,0,0,0,1,0⟩,⟨0,0,0,0,1,0⟩⟩
def vertical : Field := ⟨⟨0,0,1,0,0,0⟩,⟨0,0,1,0,0,0⟩⟩
def Allowed (H : Field) := H = mixed ∨ H = opposite mixed ∨ H = vertical ∨ H = opposite vertical
def Signed (s : Bool) (r : ℝ) := if s then 0 < r else r < 0

variable {m : Shared} {C D U V : Orbit}

private theorem mixed_eval (u v : ℝ) : mixed.eval (u,v) = (u*v,u*v) := by
  simp [mixed, Field.eval, Quad.eval]

private theorem vertical_eval (u v : ℝ) : vertical.eval (u,v) = (v,v) := by
  simp [vertical, Field.eval, Quad.eval]

theorem change_mixed (m : Shared) (s u v : ℝ) :
    (pencil m.field mixed s).eval (u,v) =
      ((m.a+s)*u*v+m.base u v,(m.b+s)*u*v+m.base u v) := by
  rw [eval_pencil, equations, mixed_eval]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] <;> ring

theorem change_vertical (m : Shared) (s u v : ℝ) :
    (pencil m.field vertical s).eval (u,v) =
      let g := (1-u/m.u₁)*(1-u/m.u₂)+(m.p₁+s)*v+m.p₂*v^2
      (m.a*u*v+g,m.b*u*v+g) := by
  rw [eval_pencil, equations, vertical_eval]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, base] <;> ring

theorem determinants (m : Shared) (u v : ℝ) :
    cross (m.field.eval (u,v)) (mixed.eval (u,v)) = (m.a-m.b)*u^2*v^2 ∧
    cross (m.field.eval (u,v)) (vertical.eval (u,v)) = (m.a-m.b)*u*v^2 := by
  rw [equations, mixed_eval, vertical_eval]
  constructor <;> simp only [cross] <;> ring

private def axes (m : Shared) : Isocline m.field (m.u₁,0) (m.u₂,0) where
  w := (1,1)
  through := ⟨0,-(m.a-m.b),0⟩
  divider := ⟨-1,0,0⟩
  nonzero := by simp
  proper := Or.inr (neg_ne_zero.mpr (sub_pos.mpr m.greater).ne')
  left := by simp [Line.eval, Line.linear]
  right := by simp [Line.eval, Line.linear]
  pos := by simpa [Line.eval, Line.linear] using m.left
  neg := by simpa [Line.eval, Line.linear] using m.right
  factor := by
    rintro ⟨u,v⟩
    rw [equations]
    simp only [cross, Line.eval, Line.linear]
    ring

theorem misses (hc : C ∈ Nest m.field (m.u₁,0)) (hd : D ∈ Nest m.field (m.u₂,0)) :
    (∀ z ∈ C, z.1 < 0) ∧ ∀ z ∈ D, 0 < z.1 := by
  constructor
  · intro z hz
    simpa [axes, Line.eval, Line.linear] using m.axes.positive_direct hc z hz
  · intro z hz
    have hp := m.axes.reverse.positive_direct hd z hz
    rw [Isocline.reverse, Line.negate_eval] at hp
    simpa [axes, Line.eval, Line.linear] using hp

end Shared

end Coverage
end PositiveCycles
