/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Projection
import Mathlib.Tactic.Ring

/-! # Opposite signed radii give disjoint closed slope intervals -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

namespace Form

open Examples.ChordZero

variable {m : Form} {p q : Point} {S T : Orbit} {u : ℝ}

theorem origin (m : Form) : Equilibrium m.field 0 := by
  simp [Equilibrium,field,Field.eval,Quad.eval,Prod.ext_iff]

theorem chord_product (m : Form) (x u : ℝ) :
    lin m.field 0 (x,x*u)*quad m.field (x,x*u) =
      -(m.A u*m.B u*x)*(x^2)^2 := by
  simp only [lin,quad,field,Quad.top,Quad.slope,Quad.dx,Quad.dy,Prod.fst_zero,
    Prod.snd_zero,A,B,C,J]
  ring

theorem ray_sign (hs : S ∈ Nest m.field p) (hp : p.1 ≠ 0) {z : Point} (hz : z ∈ S) :
    0 < m.A (slope z)*m.B (slope z)*z.1 := by
  have hx := radius_ne hs hp hz
  have hv : z ≠ 0 := fun h => hx (congrArg Prod.fst h)
  have he := m.chord_product z.1 (slope z)
  rw [recover_point hx] at he
  by_contra! hn
  have hi : Inside S 0 :=
    inside_ray hs.1.1 m.origin hv (he.symm ▸ mul_nonneg (neg_nonneg.mpr hn) (sq_nonneg _))
      ⟨1,one_pos,by simpa using hz⟩
  exact hp (congrArg Prod.fst ((unique_focus hs.1.1).1.unique hs.2 ⟨m.origin,hi⟩))

theorem proj_sign (hs : S ∈ Nest m.field p) (hp : p.1 ≠ 0) (hu : u ∈ proj S) :
    0 < m.A u*m.B u*p.1 := by
  obtain ⟨z,hz,rfl⟩ := hu
  apply pos_of_mul_pos_left _ (sq_nonneg z.1)
  convert mul_pos (ray_sign hs hp hz) (half_plane hs hp z hz) using 1
  ring

theorem B_ne (hs : S ∈ Nest m.field p) (hp : p.1 ≠ 0) (hu : u ∈ proj S) :
    m.B u ≠ 0 :=
  (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (proj_sign hs hp hu).ne').1).2

theorem focus_opposite (hp : p.1 ≠ 0) (hq : q.1 ≠ 0) (hpq : p ≠ q)
    (hf : Focus m.field p) (hg : Focus m.field q) : p.1*q.1 < 0 := by
  apply opposite (m := m) (u := slope p) (v := slope q) hp hq <;>
    simp only [recover_point hp,recover_point hq] <;> assumption

theorem separated (hs : S ∈ Nest m.field p) (ht : T ∈ Nest m.field q)
    (hp : p.1 ≠ 0) (hq : q.1 ≠ 0) (hpq : p ≠ q) : Disjoint (proj S) (proj T) := by
  have h := focus_opposite hp hq hpq ((unique_focus hs.1.1).2 _ hs.2)
    ((unique_focus ht.1.1).2 _ ht.2)
  rw [Set.disjoint_left]
  intro u hu hv
  have hh := mul_pos (proj_sign hs hp hu) (proj_sign ht hq hv)
  apply h.not_ge
  apply le_of_lt
  apply pos_of_mul_pos_left _ (sq_nonneg (m.A u*m.B u))
  convert hh using 1
  ring

end Form

end Four
end PositiveCycles
