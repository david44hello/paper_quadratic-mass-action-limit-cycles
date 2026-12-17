/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.EnergyJet
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Unique cubic coefficient by the polynomial energy equations -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Focal
open Examples Real

theorem constructed (α β : ℝ) : Radial α β (α*(1+β)/4) := by
  refine ⟨(2+4*β)/3, 0, 2*β, -2*α/3, 1+β, α*(1+β)/2, 0, -α*(1+β)/2,
    -β*(1+β), fun x y => ?_⟩
  simp only [cubic_deriv, quartic_deriv, first, second]
  constructor <;> ring

theorem radial_unique {α β k : ℝ} (h : Radial α β k) : k = α*(1+β)/4 := by
  obtain ⟨a,b,c,d,A,B,C,D,E,he⟩ := h
  obtain ⟨h₁, g₁⟩ := he 1 0
  obtain ⟨h₂, g₂⟩ := he 0 1
  obtain ⟨h₃, g₃⟩ := he 1 1
  obtain ⟨h₄, g₄⟩ := he 1 (-1)
  norm_num [cubic_deriv, first, second] at h₁ h₂ h₃ h₄
  have ha : a = (2+4*β)/3 := by linarith only [h₁, h₂, h₃, h₄]
  have hb : b = 0 := by linarith only [h₁]
  have hc : c = 2*β := by linarith only [h₂]
  have hd : d = -2*α/3 := by linarith only [h₁, h₂, h₃, h₄]
  subst a b c d
  norm_num [cubic_deriv, quartic_deriv, first, second] at g₁ g₂ g₃ g₄
  linarith only [g₁, g₂, g₃, g₄]

theorem focal_formula (α β k : ℝ) : Radial α β k ↔ k = α*(1+β)/4 :=
  ⟨radial_unique, fun h => h.symm ▸ constructed α β⟩

theorem rs_agreement (α β : ℝ) (z : Point) :
    (rsField (-β) 0 α (-2)).eval (rotate z) = rotate ((system α β).eval z) ∧
    Radial α β (rs (-β) 0 α (-2)) := by
  constructor
  · ext <;> simp [rsField, rotate, system, Field.eval, Quad.eval] <;> ring
  · rw [focal_formula, rs]
    ring

theorem zero_branches (α β : ℝ) :
    Radial α β 0 ↔ α = 0 ∨ β = -1 := by
  rw [focal_formula, eq_comm, div_eq_zero_iff, or_iff_left (by norm_num : (4:ℝ) ≠ 0), mul_eq_zero]
  exact or_congr Iff.rfl (by constructor <;> intro h <;> linarith)

end Focal
end PositiveCycles
