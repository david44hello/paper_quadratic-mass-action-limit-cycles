/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane.Coordinates
import Mathlib.Tactic.Ring

/-! # A transverse direction with both persistent pairs -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Plane

open Charts Four

/-- In coordinates w = y − ux add t w(w−1) to Q.
The homogeneous change vanishes to second order in the chosen slope. -/
def displace (m : Form) (u t : ℝ) : Form :=
  { m with
    b10 := m.b10 + t*u
    b02 := m.b02 + t
    b11 := m.b11 + t*(-2*u)
    b20 := m.b20 + t*u^2 }

theorem displace_tendsto (m : Form) (u : ℝ) :
    Tendsto (fun t => (displace m u t).field) (𝓝[>] 0) (𝓝 m.field) := by
  let H : Field := ⟨⟨0,0,0,0,0,0⟩,⟨0,u,-1,u^2,-2*u,1⟩⟩
  have he : (fun t => (displace m u t).field) = pencil m.field H := by
    funext t
    simp [H,pencil,Quad.pencil,displace,Form.field]
    ring
  rw [he]
  exact pencil_tendsto _ _

theorem displace_effect (m : Form) (u t : ℝ) :
    (displace m u t).B u = m.B u ∧ (displace m u t).B' u = m.B' u ∧
    R (displace m u t) u = R m u + t := by
  simp only [displace,Form.B,Form.B',Form.J,R]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem select_direction {m : Form} {u : ℝ} (hu : m.B u = 0) (hj : m.a02 * m.J u < 0)
    (hb : 0 < m.a02 * m.B' u) (hp : PairPersists m.field 0) (hq : PairPersists m.field e₂) :
    ∃ n : Form, Selected n u ∧ PairPersists n.field 0 ∧ PairPersists n.field e₂ := by
  have hh := (displace_tendsto m u).eventually
    ((eventually_eventually_nhds.mpr hp).and (eventually_eventually_nhds.mpr hq))
  obtain ⟨t,ht,hp',hq'⟩ := ((small_nonzero (R m u) 1 one_ne_zero).and hh).exists
  let n := displace m u t
  have e₀ : Equilibrium n.field 0 := by
    change n.field.eval (0,0) = 0
    simp [n.axis_eval]
  have e₁ : Equilibrium n.field e₂ := by simp [Equilibrium,e₂,n.axis_eval]
  have h₀ := focus_pair e₀ hp'
  have h₁ := focus_pair e₁ hq'
  have d := axial h₀ h₁
  obtain ⟨hd,hl⟩ := negative d hp' hq'
  obtain ⟨he,hk,hr⟩ := displace_effect m u t
  refine ⟨n,⟨d,hd,hl,he.trans hu,hj,?_,?_,h₀,h₁⟩,hp',hq'⟩
  · rw [show n.B' u = _ from hk]
    exact hb
  · rw [show R n u = _ from hr]
    simpa only [mul_one] using ht

end Plane
end PositiveCycles
