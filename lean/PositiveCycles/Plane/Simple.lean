/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane.Direction
import Mathlib.Tactic.Ring

/-! # Making the selected direction simple without moving the foci -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Plane

open Charts Four

/-- Add t A x (u x − y) to the vertical component. -/
def sharpen (m : Form) (u t : ℝ) : Form :=
  { m with b20 := m.b20 + t*(m.a02*u), b11 := m.b11 + t*(-m.a02) }

theorem sharpen_tendsto (m : Form) (u : ℝ) :
    Tendsto (fun t => (sharpen m u t).field) (𝓝[>] 0) (𝓝 m.field) := by
  let H : Field := ⟨⟨0,0,0,0,0,0⟩,⟨0,0,0,m.a02*u,-m.a02,0⟩⟩
  have he : (fun t => (sharpen m u t).field) = pencil m.field H := by
    funext t
    simp [H,pencil,Quad.pencil,sharpen,Form.field]
  rw [he]
  exact pencil_tendsto _ _

theorem sharpen_effect (m : Form) (u t : ℝ) :
    (sharpen m u t).B u = m.B u ∧
    (sharpen m u t).a02 * (sharpen m u t).B' u = m.a02*m.B' u + t*m.a02^2 := by
  simp only [sharpen,Form.B,Form.B',Form.J]
  constructor <;> ring

def DirectionExclusion : Prop :=
  ∀ (m : Form) (u : ℝ), Axial m.field → discriminant m.field < 0 →
    m.B u = 0 → m.a02 * m.J u < 0 → 0 < m.a02 * m.B' u →
    PairPersists m.field 0 → PairPersists m.field e₂ → False

theorem direction_suffices (ex : DirectionExclusion) : GenericExclusion := by
  intro f d _ hl ht hp hq
  obtain ⟨m,rfl⟩ := of_zeros d.left d.right
  obtain ⟨u,hu,hj,hb⟩ := direction d hl ht
  have hh := (sharpen_tendsto m u).eventually
    ((eventually_eventually_nhds.mpr hp).and (eventually_eventually_nhds.mpr hq))
  obtain ⟨t,ht',hp',hq'⟩ := (eventually_mem_nhdsWithin.and hh).exists
  let n := sharpen m u t
  have e₀ : Equilibrium n.field 0 := by
    change n.field.eval (0,0) = 0
    simp [n.axis_eval]
  have e₁ : Equilibrium n.field e₂ := by simp [Equilibrium,e₂,n.axis_eval]
  have d' := axial (focus_pair e₀ hp') (focus_pair e₁ hq')
  obtain ⟨he,htilt⟩ := sharpen_effect m u t
  refine ex n u d' (negative d' hp' hq').1 (he.trans hu) hj ?_ hp' hq'
  exact htilt.symm ▸ add_pos_of_nonneg_of_pos hb
    (mul_pos (show 0 < t from ht') (sq_pos_of_ne_zero (left_ne_zero_of_mul hj.ne)))

end Plane
end PositiveCycles
