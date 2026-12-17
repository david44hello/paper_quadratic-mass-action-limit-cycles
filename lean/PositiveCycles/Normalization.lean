/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Radial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The energy and time normalization, and the two zero branches -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Focal
open Examples Real

theorem root_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem normalization (z : Point) :
    localZero (transform z) = Real.sqrt 2 • transform ((system alpha beta).eval z) ∧
    rSq (transform z).1 (transform z).2 = 3*(z.1^2+z.2^2)/2 := by
  have hd (x : ℝ) : x / Real.sqrt 2 = Real.sqrt 2*x/2 := by
    rw [div_eq_iff (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    linear_combination -(x/2)*root_sq
  simp only [localZero, transform, du, system, Field.eval, Quad.eval, alpha, beta,
    rSq, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hd]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linear_combination ((z.1-z.1^2)/2)*root_sq
  · linear_combination (z.1^2-z.1)*root_sq
  · linear_combination (3*z.2^2/4)*root_sq

theorem cubic_rate :
    Radial alpha beta (9*Real.sqrt 2) ∧
    Real.sqrt 2 * (9*Real.sqrt 2) / (3/2) = 12 ∧
    2 * (Real.sqrt 2 * (9*Real.sqrt 2) / (3/2)) = 24 := by
  rw [focal_formula, alpha, beta]
  refine ⟨by ring, ?_, ?_⟩ <;> linarith [root_sq]

theorem reversible (β x y : ℝ) :
    (system 0 β).eval (x,-y) = (-((system 0 β).eval (x,y)).1, ((system 0 β).eval (x,y)).2) := by
  ext <;> simp [system, Field.eval, Quad.eval]
  ring

theorem hamiltonian_field (α x y : ℝ) :
    (system α (-1)).eval (x,y) = (-deriv (hamiltonian α x) y,
      deriv (fun t => hamiltonian α t y) x) := by
  have hx := hasDerivAt_id' x
  have hy := hasDerivAt_id' y
  have hu := (((((hx.pow 2).add_const (y^2)).div_const 2).sub
    ((hx.pow 3).div_const 3)).sub (hx.mul_const (y^2))).sub_const (α*y^3/3)
  have hv := (((((hy.pow 2).const_add (x^2)).div_const 2).sub_const
    (x^3/3)).sub ((hy.pow 2).const_mul x)).sub (((hy.pow 3).const_mul α).div_const 3)
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (congrArg Neg.neg hv.deriv.symm)
    norm_num [system, Field.eval, Quad.eval]
    ring
  · refine Eq.trans ?_ hu.deriv.symm
    norm_num [system, Field.eval, Quad.eval]
    ring

end Focal
end PositiveCycles
