/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.OpenChord
public import PositiveCycles.Plane.Transport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Two straight isoclines in normalized affine coordinates

The new coordinates have independent linear parts. They measure the
signed offsets from the two lines and give equal unit velocities at
the crossing without rescaling time.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Charts Four

structure Shared where
  u₁ : ℝ
  u₂ : ℝ
  a : ℝ
  b : ℝ
  p₁ : ℝ
  p₂ : ℝ
  left : u₁ < 0
  right : 0 < u₂
  greater : b < a

namespace Shared

def base (m : Shared) (u v : ℝ) :=
  (1-u/m.u₁)*(1-u/m.u₂) + m.p₁*v + m.p₂*v^2

def component (m : Shared) (c : ℝ) : Quad :=
  ⟨1,-(1/m.u₁+1/m.u₂),m.p₁,1/(m.u₁*m.u₂),c,m.p₂⟩

def field (m : Shared) : Field := ⟨m.component m.a,m.component m.b⟩

end Shared

variable {f : Field} {p q : Point}

structure Normalized (I : Isocline f p q) (L : Change) (w : Point) (m : Shared) : Prop where
  between : ∃ t ∈ Ioo (0:ℝ) 1, w = p + t • (q-p)
  chord : ∀ z, ((frame L w).symm z).2 = 0 ↔ I.through.eval z = 0
  cut : ∀ z, ((frame L w).symm z).1 = 0 ↔ I.divider.eval z = 0
  field : pull L w 1 f = m.field
  centers : ((frame L w).symm p = (m.u₁,0) ∧ (frame L w).symm q = (m.u₂,0)) ∨
    ((frame L w).symm q = (m.u₁,0) ∧ (frame L w).symm p = (m.u₂,0))

theorem Shared.equations (m : Shared) (u v : ℝ) :
    m.field.eval (u,v) = (m.a*u*v + m.base u v, m.b*u*v + m.base u v) := by
  have hn := m.left.ne
  have hp := m.right.ne'
  apply Prod.ext <;> simp only [field, component, Field.eval, Quad.eval, base] <;>
    field_simp <;> ring

theorem normals (I : Isocline f p q) (hne : p ≠ q) (hp : Occupied f p) (hq : Occupied f q) :
    I.through.linear I.w ≠ 0 ∧ I.divider.linear I.w ≠ 0 := by
  have ht : ¬InvariantBranch.Invariant f I.through := by
    intro hi
    obtain ⟨C,hc⟩ := hp
    exact InvariantBranch.axis_off I.proper hi hc.1.1 hc.2.2 I.left
  exact ⟨normal_nonzero I.nonzero ht (fun z hz => by rw [I.factor,hz,zero_mul]),
    normal_nonzero I.nonzero (InvariantBranch.excludes I hne hp hq)
      (fun z hz => by rw [I.factor,hz,mul_zero])⟩

theorem cross_point (I : Isocline f p q) (hne : p ≠ q) (hp : Occupied f p) (hq : Occupied f q) :
    ∃ t ∈ Ioo (0:ℝ) 1, let w := p + t • (q-p)
      I.through.eval w = 0 ∧ I.divider.eval w = 0 ∧
      I.through.linear (f.eval w) ≠ 0 ∧ I.divider.linear (f.eval w) ≠ 0 := by
  obtain ⟨t,ht,h₁,h₂⟩ := cuts_chord I
  obtain ⟨ha,hb⟩ := normals I hne hp hq
  have hz := no_third hp.focus_direct hq.focus_direct.1 hne ht
  have he : cross (f.eval (p+t • (q-p))) I.w = 0 := by rw [I.factor,h₁,zero_mul]
  exact ⟨t,ht,h₁,h₂,fun h => hz (Line.zero_of_parallel ha he h),
    fun h => hz (Line.zero_of_parallel hb he h)⟩

end Coverage
end PositiveCycles
