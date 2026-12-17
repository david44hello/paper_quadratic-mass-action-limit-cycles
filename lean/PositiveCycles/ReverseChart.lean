/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.KineticChart
public import PositiveCycles.Quadrant
public import PositiveCycles.Examples.TimeReverse
public import PositiveCycles.Examples.Transport
public import PositiveCycles.Examples.Multiplier
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! # Periodic images and isolation under the time-reversing chart -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts
open Examples

variable {a : Data} {C D : Orbit} {f : Field}

theorem undo_reverse (hc : PeriodicOrbit (reverseField f) C) : PeriodicOrbit f C := by
  obtain ⟨γ, T, h, rfl⟩ := hc
  refine ⟨_, T, of_reverse_solution h, ?_⟩
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact mem_range_self (T-t)
  · rintro ⟨t, rfl⟩
    exact ⟨T-t, by simp⟩

theorem periodic_reverse : PeriodicOrbit (reverseField f) C ↔ PeriodicOrbit f C := by
  refine ⟨undo_reverse, fun h => undo_reverse ?_⟩
  simpa [reverseField, negQuad] using h

theorem limit_reverse : LimitCycle (reverseField f) C ↔ LimitCycle f C := by
  simp only [LimitCycle, periodic_reverse]

def coordinates (a : Data) : Point ≃ₜ Point where
  toFun := chart a
  invFun := back a
  left_inv := back_chart a
  right_inv := chart_back a
  continuous_toFun := by unfold chart; fun_prop
  continuous_invFun := by unfold back; fun_prop

theorem chart_carries (ha : Family a) : Carries (coordinates a) a.field (reverseField (kineticField a)) := by
  intro γ T h
  refine ⟨h.1, h.2.1.comp _, fun t => ?_, ?_⟩
  · change HasDerivAt (fun u => chart a (γ u)) ((reverseField (kineticField a)).eval (chart a (γ t))) t
    rw [reverse_eval, reversed ha]
    have hx := vel_fst (h.2.2.1 t)
    have hy := vel_snd (h.2.2.1 t)
    convert (hx.sub ((hy.sub_const a.k).const_mul 20)).prodMk (hy.const_sub a.k) using 1
    · rfl
    ext <;> simp [Field.eval]
    ring
  · obtain ⟨u, v, hne⟩ := h.2.2.2
    exact ⟨u, v, (coordinates a).injective.ne hne⟩

theorem back_carries (ha : Family a) : Carries (coordinates a).symm (reverseField (kineticField a)) a.field := by
  intro γ T h
  refine ⟨h.1, h.2.1.comp _, fun t => ?_, ?_⟩
  · change HasDerivAt (fun u => back a (γ u)) (a.field.eval (back a (γ t))) t
    have he := reversed ha (back a (γ t))
    rw [chart_back] at he
    have hd := h.2.2.1 t
    rw [reverse_eval, he] at hd
    have hx := vel_fst hd
    have hy := vel_snd hd
    convert (hx.sub (hy.const_mul 20)).prodMk (hy.const_sub a.k) using 1
    · rfl
    ext <;> simp [Field.eval]
  · obtain ⟨u, v, hne⟩ := h.2.2.2
    exact ⟨u, v, (coordinates a).symm.injective.ne hne⟩

theorem cycle_chart (ha : Family a) (h : LimitCycle a.field C) :
    LimitCycle (kineticField a) (chart a '' C) :=
  limit_reverse.mp (cycle_image (chart_carries ha) (back_carries ha) h)

theorem cycle_back (ha : Family a) (h : LimitCycle (kineticField a) D) :
    ∃ C, LimitCycle a.field C ∧ D = chart a '' C := by
  have hh := cycle_image (back_carries ha) (chart_carries ha) (limit_reverse.mpr h)
  rw [(coordinates a).image_symm] at hh
  exact ⟨_, hh, ((coordinates a).image_preimage D).symm⟩

theorem chart_image_injective (a : Data) : Function.Injective (fun C : Orbit => chart a '' C) := by
  intro S T he
  have hh := congrArg (fun u => (coordinates a) ⁻¹' u)
    (show coordinates a '' S = coordinates a '' T from he)
  simpa using hh

end Charts
end PositiveCycles
