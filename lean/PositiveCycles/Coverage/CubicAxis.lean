/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.ShiftSong
public import PositiveCycles.Coverage.ClassicalFoci
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The second component on the horizontal axis

After the translation and shear all three coefficients on this axis
are positive. Multiplication by the first coordinate then produces a
genuine cubic, as witnessed by its third finite difference.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

namespace Degree

open Examples

variable {f : Field}

open Charts

def m := song.M - song.c
def constant (A : ℝ) := (98-song.lam)*A + (9792-99*m)*A^2
def linear (A : ℝ) := song.lam+2+(98*m+216)*A

theorem axis (A X : ℝ) :
    (model A).Q.eval (X,0) = constant A + linear A*X + (m-8)*X^2 := by
  change ((model A).eval (X,0)).2 = _
  rw [model_eval, ClassicalChart.classical_equations]
  simp only [constant,linear,m,show song.A = 10 from rfl,show song.d = 1 from rfl]
  ring

private theorem coeffs (A : ℝ) :
    (model A).Q.c = constant A ∧ (model A).Q.x = linear A ∧ (model A).Q.xx = m-8 := by
  have h₀ := axis A 0
  have h₁ := axis A 1
  have h₂ := axis A (-1)
  simp only [Quad.eval] at h₀ h₁ h₂
  refine ⟨?_,?_,?_⟩ <;> linarith only [h₀,h₁,h₂]

theorem coefficients {A : ℝ} (ha : 1 < A) :
    0 < (model A).Q.c ∧ 0 < (model A).Q.x ∧ 0 < (model A).Q.xx := by
  obtain ⟨h₀,h₁,h₂⟩ := coeffs A
  rw [h₀,h₁,h₂]
  obtain ⟨h₃,h₄,h₅,h₆⟩ := song_parameters
  have hm : 19 < m := by unfold m; linarith
  have hn : m < 22 := by unfold m; linarith
  have hl : -1 < song.lam ∧ song.lam < 0 := by norm_num [song]
  have hA : 0 < A := by linarith
  unfold constant linear
  exact ⟨add_pos (mul_pos (by linarith) hA) (mul_pos (by linarith) (sq_pos_of_pos hA)),
    add_pos (by linarith) (mul_pos (by linarith) hA),by linarith⟩

theorem cubic (h : 0 < f.Q.xx) (g : Field) : g.eval ≠ multiplied f := by
  intro he
  have hv (x : ℝ) : g.Q.eval (x,0) = x*f.Q.eval (x,0) :=
    congrArg Prod.snd (congrFun he (x,0))
  have h₀ := hv 0
  have h₁ := hv 1
  have h₂ := hv 2
  have h₃ := hv 3
  simp only [Quad.eval] at h₀ h₁ h₂ h₃
  linarith only [h,h₀,h₁,h₂,h₃]

end Degree

end Coverage
end PositiveCycles
