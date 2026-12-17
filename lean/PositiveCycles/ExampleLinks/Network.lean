/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Action
public import PositiveCycles.Examples.NormalLine
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reaction vectors, equilibrium rates and planar rank -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace ExampleLinks

open Examples

def vector (a : Reaction) : Point := ((a.k : ℝ)-a.i,(a.l : ℝ)-a.j)
def flux (z : Point) (a : Reaction) := a.rate * z.1^a.i * z.2^a.j

theorem one_term (a : Reaction) (z : Point) : contribution a z = flux z a • vector a := rfl

theorem single_arrow (a : Reaction) (ha : Admissible [a]) (z : Point) :
    (massAction [a]).eval z = flux z a • vector a ∧
    (a.dx < 0 → 0 < a.i) ∧ (a.dy < 0 → 0 < a.j) := by
  have hp := (ha a List.mem_cons_self).1
  refine ⟨by rw [massAction_eval _ ha]; simp [one_term],?_,?_⟩
  · intro hd
    have hx := sub_neg.mp (neg_of_mul_neg_right hd hp.le)
    exact lt_of_le_of_lt (Nat.zero_le a.k) (by exact_mod_cast hx)
  · intro hd
    have hy := sub_neg.mp (neg_of_mul_neg_right hd hp.le)
    exact lt_of_le_of_lt (Nat.zero_le a.l) (by exact_mod_cast hy)

theorem face_square :
    ∃ f : Field, Faces f ∧ ¬ Kinetic f ∧ f.P.y = -2 ∧ ∀ y, f.P.eval (0,y) = (y-1)^2 := by
  refine ⟨⟨⟨1,0,-2,0,0,1⟩,⟨0,0,0,0,0,0⟩⟩,⟨?_,?_⟩,?_,rfl,?_⟩
  · intro y _
    simp only [Quad.eval]
    nlinarith [sq_nonneg (y-1)]
  · simp [Quad.eval]
  · norm_num [Kinetic]
  · intro y
    simp only [Quad.eval]
    ring

theorem positive_kernel {N : Network} (ha : Admissible N) {z : Point}
    (hp : Positive z) (he : Equilibrium (massAction N) z) :
    (∀ a ∈ N, 0 < flux z a) ∧ (N.map (fun a => flux z a • vector a)).sum = 0 := by
  constructor
  · intro a ha'
    exact mul_pos (mul_pos (ha a ha').1 (pow_pos hp.1 _)) (pow_pos hp.2 _)
  · simpa only [massAction_eval N ha,one_term,Equilibrium] using he

variable {N : Network}

/-- A common direction for the columns is a common direction for all velocities. -/
theorem dependent {v : Point} (ha : Admissible N)
    (h : ∀ a ∈ N, cross v (vector a) = 0) (z : Point) :
    cross v ((massAction N).eval z) = 0 := by
  rw [massAction_eval N ha]
  clear ha
  induction N with
  | nil => simp [cross]
  | cons a N ih =>
    have hb := h a List.mem_cons_self
    have hn := ih (fun b h' => h b (List.mem_cons_of_mem _ h'))
    rw [List.map_cons,List.sum_cons,one_term]
    simp only [cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hb hn ⊢
    linear_combination flux z a * hb + hn

theorem normal_direction (h : ¬ ∃ a ∈ N, ∃ b ∈ N, cross (vector a) (vector b) ≠ 0) :
    ∃ v : Point, v ≠ 0 ∧ ∀ a ∈ N, cross v (vector a) = 0 := by
  by_cases hn : ∃ a ∈ N, vector a ≠ 0
  · obtain ⟨a,ha,hv⟩ := hn
    exact ⟨vector a,hv,fun b hb => Classical.byContradiction fun he => h ⟨a,ha,b,hb,he⟩⟩
  refine ⟨(1,0),by simp,fun a ha => ?_⟩
  have hv : vector a = 0 := Classical.byContradiction fun hv => hn ⟨a,ha,hv⟩
  simp [hv,cross]

theorem rank_two {N : Network} (ha : Admissible N) {S : Orbit}
    (hs : PeriodicOrbit (massAction N) S) :
    ∃ a ∈ N, ∃ b ∈ N, cross (vector a) (vector b) ≠ 0 := by
  by_contra hn
  obtain ⟨v,hv,hd⟩ := normal_direction hn
  obtain ⟨z,hz⟩ := hs.nonempty
  apply ChordZero.no_invariant_line hs (ChordZero.line_proper z hv)
    ⟨z,hz,by simpa using ChordZero.on_line z v 0⟩
  intro y _
  have hx := dependent ha hd y
  simp only [ChordZero.line,Line.linear,cross] at hx ⊢
  linarith

theorem eigen_line {f : Field} {z v : Point} {c : ℝ} (he : Equilibrium f z)
    (hv : (f.P.slope z v,f.Q.slope z v) = c • v) :
    ∃ a : ℝ, ∀ t : ℝ, cross v (f.eval (z+t • v)) = a*t^2 := by
  have hx : f.P.slope z v = c*v.1 := congrArg Prod.fst hv
  have hy : f.Q.slope z v = c*v.2 := congrArg Prod.snd hv
  refine ⟨-ChordZero.quad f v,fun t => ?_⟩
  have hh := ChordZero.line_velocity he v t
  simp only [ChordZero.line,Line.linear,ChordZero.lin,hx,hy,cross] at hh ⊢
  linarith

end ExampleLinks
end PositiveCycles
