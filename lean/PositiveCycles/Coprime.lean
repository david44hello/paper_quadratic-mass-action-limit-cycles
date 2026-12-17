/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coprime.Polynomial
public import PositiveCycles.Coprime.Local
public import PositiveCycles.Coprime.Scaled

/-! # Any field with a limit cycle is genuinely quadratic with coprime components -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coprime

variable {f : Field} {S : Orbit}

theorem reduction (h : LimitCycle f S) :
    ¬ Affine f ∧ (∃ z, f.P.eval z ≠ 0) ∧ (∃ z, f.Q.eval z ≠ 0) ∧
    ∀ P : Poly, P ∣ poly f.P → P ∣ poly f.Q → P.totalDegree = 0 := by
  obtain ⟨hp,hq⟩ := components h
  refine ⟨fun ha => no_affine ha S h,hp,hq,?_⟩
  intro P hP hQ
  by_contra hn
  obtain ⟨g,ha,hg⟩ := divide (Nat.pos_of_ne_zero hn) hP hQ
  exact no_scaled hg ha S h

end Coprime
end PositiveCycles
