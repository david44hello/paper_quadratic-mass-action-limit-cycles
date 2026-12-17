/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.NoLine
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Normal velocity on lines through an equilibrium -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace ChordZero

open Set

def line (p v : Point) : Line := ⟨v.2,-v.1,v.1*p.2-v.2*p.1⟩
def quad (G : Field) (v : Point) := v.2*G.P.top v-v.1*G.Q.top v
def lin (G : Field) (p v : Point) := v.2*G.P.slope p v-v.1*G.Q.slope p v

variable {G : Field} {p v z : Point}

theorem line_proper (p : Point) (hv : v ≠ 0) : (line p v).proper := by
  by_cases h : v.2 = 0
  · exact Or.inr (neg_ne_zero.mpr (fun h' => hv (Prod.ext h' h)))
  · exact Or.inl h

theorem on_line (p v : Point) (t : ℝ) : (line p v).eval (p+t • v) = 0 := by
  simp only [line,Line.eval,Line.linear,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul]
  ring

theorem axis_offset (p v : Point) (t : ℝ) :
    Slices.axis (line p v) p - Slices.axis (line p v) (p+t • v) = t*(v.1^2+v.2^2) := by
  simp only [line,Slices.axis,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem length_pos (hv : v ≠ 0) : 0 < v.1^2+v.2^2 := by
  by_cases h : v.1 = 0
  · have h' : v.2 ≠ 0 := fun h' => hv (Prod.ext h h')
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h')
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

theorem along_line (hv : v ≠ 0) (he : (line p v).eval z = 0) :
    ∃ t : ℝ, z = p+t • v := by
  let t := (Slices.axis (line p v) p - Slices.axis (line p v) z)/(v.1^2+v.2^2)
  have ht : t*(v.1^2+v.2^2) = Slices.axis (line p v) p - Slices.axis (line p v) z :=
    div_mul_cancel₀ _ (length_pos hv).ne'
  simp only [line,Line.eval,Line.linear,Slices.axis] at he ht
  refine ⟨t,?_⟩
  apply Prod.ext <;> apply mul_left_cancel₀ (length_pos hv).ne' <;>
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination v.2*he-v.1*ht
  · linear_combination -v.1*he-v.2*ht

theorem line_velocity (hp : Equilibrium G p) (v : Point) (t : ℝ) :
    (line p v).linear (G.eval (p+t • v)) = t*(lin G p v + t*quad G v) := by
  simp only [line,Line.linear,Field.eval,G.P.along,G.Q.along,
    show G.P.eval p = 0 from congrArg Prod.fst hp,
    show G.Q.eval p = 0 from congrArg Prod.snd hp,lin,quad]
  ring

theorem lin_neg (G : Field) (p v : Point) : lin G p (-v) = lin G p v := by
  simp only [lin,Quad.slope,Prod.fst_neg,Prod.snd_neg]
  ring

theorem quad_neg (G : Field) (v : Point) : quad G (-v) = -quad G v := by
  simp only [quad,Quad.top,Prod.fst_neg,Prod.snd_neg]
  ring

end ChordZero

end PositiveCycles.Examples
