/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Definitions
public import PositiveCycles.Plane.Opening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing zero traces without changing any equilibrium -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

variable {f : Field} {p q : Point}

def perturb (f : Field) := pencil f ⟨⟨0,0,0,0,0,0⟩,f.P⟩

theorem perturb_eval (f : Field) (t : ℝ) (z : Point) :
    (perturb f t).eval z = ((f.eval z).1,(f.eval z).2+t*(f.eval z).1) := by
  simp [perturb,pencil,Field.eval]
  simp [Quad.eval]

theorem perturb_eq (f : Field) (t : ℝ) (z : Point) :
    Equilibrium (perturb f t) z ↔ Equilibrium f z := by
  rw [Equilibrium,Equilibrium,perturb_eval]
  constructor
  · intro he
    have hx : (f.eval z).1 = 0 := congrArg Prod.fst he
    have hy : (f.eval z).2+t*(f.eval z).1 = 0 := congrArg Prod.snd he
    exact Prod.ext hx (by simpa [hx] using hy)
  intro he
  rw [he]
  simp [Prod.mk_zero_zero]

theorem perturb_trace (h : Plane.Canonical f p q) (t : ℝ) (z : Point) :
    (perturb f t).trace z = f.trace z + t*z.1 := by
  simp only [perturb,pencil,Quad.pencil,Field.trace,Quad.dx,Quad.dy,h.first]
  ring

theorem perturb_canonical (h : Plane.Canonical f p q) (t : ℝ) :
    Plane.Canonical (perturb f t) p q := by
  refine ⟨?_,?_,?_,(perturb_eq f t p).mpr h.left,(perturb_eq f t q).mpr h.right,
    h.ordered,fun z hz => h.only z ((perturb_eq f t z).mp hz)⟩
  · simp [perturb,pencil,Quad.pencil,h.first]
  · simpa [perturb,pencil,Quad.pencil,h.first] using h.leading
  · simpa [perturb,pencil,Quad.pencil,h.first] using h.power

theorem remove_zero (h : Plane.Canonical f p q) (hp : PairPersists f p) (hq : PairPersists f q) :
    ∃ g, Plane.Canonical g p q ∧ PairPersists g p ∧ PairPersists g q ∧
      g.trace p ≠ 0 ∧ g.trace q ≠ 0 := by
  have ht : Tendsto (perturb f) (𝓝[>] 0) (𝓝 f) := pencil_tendsto _ _
  have hr := ht.eventually
    ((eventually_eventually_nhds.mpr hp).and (eventually_eventually_nhds.mpr hq))
  obtain ⟨t,⟨hp',hq'⟩,hl,hu⟩ := (hr.and
    ((Plane.small_nonzero (f.trace p) _ h.ordered.1.ne).and
      (Plane.small_nonzero (f.trace q) _ h.ordered.2.ne'))).exists
  exact ⟨perturb f t,perturb_canonical h t,hp',hq',by rwa [perturb_trace h],
    by rwa [perturb_trace h]⟩

end Cherkas
end PositiveCycles
