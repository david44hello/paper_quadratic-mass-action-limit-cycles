/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Side
public import PositiveCycles.Distribution
public import PositiveCycles.ReturnTheorem
public import PositiveCycles.Plane.Opening
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The invariant line survives a perturbation that splits a semistable cycle -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

def shear (k : ℝ) : Field := ⟨⟨0,0,0,0,0,0⟩,⟨0,0,0,0,k,0⟩⟩

variable {f : Field} {a k : ℝ} {C : Orbit}

theorem shear_rotates (hn : Normal f) (hc : C ∈ Nest f (a,0)) :
    Rotates f (shear 1) C := by
  have he (z : Point) : cross (f.eval z) ((shear 1).eval z) = (z.1*z.2)^2 := by
    simp only [cross,Field.eval,shear]
    rw [hn]
    simp [Quad.eval,sq]
  obtain ⟨z,hz,hz'⟩ := hc.2.2.off_line (l := ⟨0,1,0⟩) (Or.inr one_ne_zero)
    (by simp [Line.eval,Line.linear])
  simp [Line.eval,Line.linear] at hz'
  simp only [Rotates,he]
  exact ⟨fun _ _ => sq_nonneg _,z,hz,sq_pos_of_ne_zero (mul_ne_zero (avoids hn hc.1.1 hz) hz')⟩

theorem shear_keeps (hn : Normal f) (he : Equilibrium f (a,0)) (k t : ℝ) :
    Normal (pencil f (shear k) t) ∧ Equilibrium (pencil f (shear k) t) (a,0) := by
  refine ⟨?_,he.pencil_eq (by simp [Equilibrium,shear,Field.eval,Quad.eval]) t⟩
  intro z
  simpa [pencil,shear,Quad.pencil] using hn z

theorem shear_ne (f : Field) (ha : a ≠ 0) (hk : k ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, damping (pencil f (shear k) t) a ≠ 0 := by
  filter_upwards [Plane.small_nonzero (damping f a) _ (mul_ne_zero hk ha)] with t ht
  convert ht using 2
  unfold damping pencil shear Quad.pencil
  dsimp
  ring

theorem perturb (hn : Normal f) (hh : ¬(Nest f (a,0)).Subsingleton) :
    ∃ g, Normal g ∧ damping g a ≠ 0 ∧ ¬(Nest g (a,0)).Subsingleton := by
  obtain ⟨C,hc,_⟩ := Set.not_subsingleton_iff.mp hh
  have ha : a ≠ 0 := (axis hn hc).1
  have use_split (k : ℝ) (hk : k ≠ 0)
      (h : ∀ᶠ t : ℝ in 𝓝[>] 0, PairPersists (pencil f (shear k) t) (a,0)) :
      ∃ g, Normal g ∧ damping g a ≠ 0 ∧ ¬(Nest g (a,0)).Subsingleton := by
    obtain ⟨t,h₁,h₂⟩ := (h.and (shear_ne f ha hk)).exists
    have hu := shear_keeps hn hc.2.1 k t
    exact ⟨_,hu.1,h₂,h₁.self_of_nhds hu.2⟩
  rcases pair_or_split return_theory hh with h|⟨D,hd,s,hs⟩
  · exact use_split 1 one_ne_zero
      ((pencil_tendsto _ _).eventually (eventually_eventually_nhds.mpr h))
  cases s
  · apply use_split (-1) (neg_ne_zero.mpr one_ne_zero)
    apply hs
    change Rotates f (opposite (shear (-1))) D
    rw [show opposite (shear (-1)) = shear 1 by simp [opposite,shear,Quad.negate]]
    exact shear_rotates hn hd
  · exact use_split 1 one_ne_zero (hs _ (shear_rotates hn hd))

end InvariantBranch
end PositiveCycles
