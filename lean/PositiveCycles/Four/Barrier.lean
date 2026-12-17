/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Normalize
public import PositiveCycles.Examples.LineCross
public import PositiveCycles.Slices
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Every cycle around an off-axis focus stays in its open half-plane -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

namespace Form

open Examples.ChordZero

variable {m : Form} {S : Orbit} {p : Point}

/-- If the axis is invariant the orbit cannot touch it. Otherwise a point
of zero normal speed on the axis is one of the two chosen equilibria. -/
theorem axis_regular (hs : PeriodicOrbit m.field S) (hz : ∃ z ∈ S, z.1 = 0) :
    m.a02 ≠ 0 := by
  intro ha
  let l : Line := ⟨1,0,0⟩
  apply no_invariant_line hs (l := l) (Or.inl one_ne_zero)
  · simpa [l,Line.eval,Line.linear] using hz
  rintro ⟨x,y⟩ he
  have hx : x = 0 := by simpa [l,Line.eval,Line.linear] using he
  rw [hx,axis_eval]
  simp [l,Line.linear,ha]

theorem axis_zero (ha : m.a02 ≠ 0) {z : Point} (hz : z.1 = 0)
    (hn : (m.field.eval z).1 = 0) : Equilibrium m.field z := by
  obtain ⟨x,y⟩ := z
  change x = 0 at hz
  rw [hz,axis_eval] at hn
  have he : y*(y-1) = 0 := (mul_eq_zero.mp
    (show m.a02*(y*(y-1)) = 0 by rw [← mul_assoc]; exact hn)).resolve_left ha
  rw [Equilibrium,hz,axis_eval,mul_assoc,mul_assoc,he,mul_zero,mul_zero]
  rfl

theorem half_plane (hs : S ∈ Nest m.field p) (hp : p.1 ≠ 0) :
    ∀ z ∈ S, 0 < p.1*z.1 := by
  let l : Line := ⟨p.1,0,0⟩
  have hl (z : Point) : l.eval z = p.1*z.1 := by simp [l,Line.eval,Line.linear]
  have he (z : Point) (hz : l.eval z = 0) : z.1 = 0 :=
    (mul_eq_zero.mp ((hl z).symm.trans hz)).resolve_left hp
  have hn (z : Point) (hz : l.linear (m.field.eval z) = 0) : (m.field.eval z).1 = 0 :=
    (mul_eq_zero.mp (by simpa [l,Line.linear] using hz : p.1*(m.field.eval z).1 = 0)).resolve_left hp
  have hpos : 0 < l.eval p := by rw [hl,← sq]; exact sq_pos_of_ne_zero hp
  by_contra! hneg
  obtain ⟨x,hxS,y,_,hx,hy,ha,hb,hc⟩ :=
    jordan_slices _ _ _ l hs.1 hs.2.2 (Or.inl hp) hpos (by simpa only [hl] using hneg)
      (fun z hz h₀ h₁ => hs.1.1.regular hz (axis_zero
        (axis_regular hs.1.1 ⟨z,hz,he z h₀⟩) (he z h₀) (hn z h₁)))
  have h02 := axis_regular hs.1.1 ⟨x,hxS,he x hx⟩
  let w := fun t : ℝ => (1-t) • x + t • y
  let g := fun t => l.linear (m.field.eval (w t))
  have hg : Continuous g := by unfold g Line.linear Field.eval Quad.eval w; fun_prop
  obtain ⟨t,ht,hz⟩ := intermediate_value_Ioo zero_le_one hg.continuousOn
    (show (0:ℝ) ∈ Ioo (g 0) (g 1) by simpa [g,w] using And.intro ha hb)
  have hw : (w t).1 = 0 := by simp [w,he x hx,he y hy]
  have hi : Surrounds m.field S (w t) := ⟨axis_zero h02 hw (hn _ hz),hc _ ht⟩
  exact hp (((unique_focus hs.1.1).1.unique hi hs.2) ▸ hw)

end Form

end Four
end PositiveCycles
