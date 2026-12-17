/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Isolated
public import PositiveCycles.ChartConsequences
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Centering the two foci of the Chen and Wang field -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

/-- A rational choice of the two perturbation parameters. -/
def u : ℝ := 1/10^30
def v : ℝ := 1/10^100
def c := 1-u
def model := chen u v

theorem box : u ∈ Ioo 0 (1/10) ∧ v ∈ Ioo 0 (1/10) := by
  norm_num [u,v]

theorem member : Family model :=
  Or.inr ⟨u,v,by norm_num [u],by norm_num [v],rfl⟩

structure Shape where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hac : a ≤ c
  hb : 1 ≤ b
  hb' : b ≤ 2

def near : Shape := ⟨v,1,by norm_num [v],by norm_num [c,u,v],by norm_num,by norm_num⟩
def far : Shape := ⟨c-v,2,by norm_num [c,u,v],by norm_num [c,u,v],by norm_num,by norm_num⟩

namespace Shape
variable (g : Shape)

def P (x y : ℝ) := g.a*x + y - 3*x^2 + c*x*y + y^2
def Q (x y : ℝ) := x*(-g.b+2/9*x-3*y)

def field : Field := ⟨⟨0,g.a,1,-3,c,1⟩,⟨0,-g.b,0,2/9,-3,0⟩⟩

theorem eval (z : Point) : g.field.eval z = (g.P z.1 z.2,g.Q z.1 z.2) := by
  simp only [P,Q,field,Field.eval,Quad.eval]
  congr 1 <;> ring

theorem vertical (y : ℝ) : (g.field.eval (0,y)).2 = 0 := by simp [eval,Q]

theorem c_bounds : 0 < c ∧ c < 1 := by norm_num [c,u]

end Shape

theorem near_eval (z : Point) : near.field.eval z = model.field.eval (-z) := by
  rw [Shape.eval]
  ext <;> simp only [Shape.P,Shape.Q,near,model,chen,c,Data.field,Field.eval,Quad.eval,
    Prod.fst_neg,Prod.snd_neg] <;> ring

def shift : Point ≃ₜ Point := Homeomorph.addLeft (0,1)

theorem far_eval (z : Point) : far.field.eval z = model.field.eval (shift z) := by
  rw [Shape.eval]
  change _ = model.field.eval ((0,1) + z)
  ext <;> simp only [Shape.P,Shape.Q,far,model,chen,c,Data.field,Field.eval,Quad.eval,
    Prod.fst_add,Prod.snd_add] <;> ring

end Charts.Chen
end PositiveCycles
