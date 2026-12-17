/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ReverseChart
import Mathlib.Tactic.NormNum

/-! # Which orbits survive in the open quadrant? -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts
open Examples

variable {a : Data} {C : Orbit}

theorem first_positive (ha : Family a) : Positive (chart a 0) := by
  rw [(chart_centers a).1]
  exact ⟨mul_pos (by norm_num) ha.k_bounds.1, ha.k_bounds.1⟩

theorem second_negative (ha : Family a) : ¬ Positive (chart a (0,1)) := by
  rw [(chart_centers a).2]
  exact fun h => (sub_neg.mpr ha.k_bounds.2).not_gt h.2

theorem transported (ha : Family a) {z : Point} (h : C ∈ Nest a.field z) :
    chart a '' C ∈ Nest (kineticField a) (chart a z) := by
  refine ⟨cycle_chart ha h.1, ?_, inside_image (coordinates a) h.2.2⟩
  have hx : a.field.P.eval z = 0 := congrArg Prod.fst h.2.1
  have hy : a.field.Q.eval z = 0 := congrArg Prod.snd h.2.1
  rw [Equilibrium, reversed ha, hx, hy]
  simp [Prod.mk_zero_zero]

theorem first_retained (ha : Family a) (h : C ∈ Nest a.field 0) :
    chart a '' C ∈ PositiveNest (kineticField a) (chart a 0) := by
  have hh := transported ha h
  exact ⟨positive_of_inside (kinetic_faces (chart_kinetic ha)) hh.1 hh.2.2 (first_positive ha), hh.2⟩

theorem second_excluded (ha : Family a) (h : C ∈ Nest a.field (0,1)) :
    ¬ PositiveCycle (kineticField a) (chart a '' C) :=
  fun hh => second_negative ha ((transported ha h).2.2.positive hh.2)

theorem explicit_retains (ha : Family a) : Retains a (kineticField a) :=
  ⟨chart_kinetic ha, reversed ha, fun _ h => (first_retained ha h).1, fun _ => second_excluded ha⟩

theorem retained (ha : Family a) : ∃ N : Network, Admissible N ∧ Retains a (massAction N) := by
  obtain ⟨N, hN, he⟩ := (kinetic_iff _).mp (chart_kinetic ha)
  exact ⟨N, hN, he.symm ▸ explicit_retains ha⟩

theorem three_images (ha : Family a) (hn : AtLeast 3 (Nest a.field 0)) :
    AtLeast 3 (PositiveNest (kineticField a) (chart a 0)) := by
  obtain ⟨F, hi, hf⟩ := hn
  exact ⟨fun i => chart a '' F i, (chart_image_injective a).comp hi, fun i => first_retained ha (hf i)⟩

theorem three_retained (ha : Family a) (hn : AtLeast 3 (Nest a.field 0)) :
    ∃ N : Network, Admissible N ∧ Retains a (massAction N) ∧
      AtLeast 3 (PositiveNest (massAction N) (chart a 0)) := by
  obtain ⟨N, hN, he⟩ := (kinetic_iff _).mp (chart_kinetic ha)
  refine ⟨N, hN, ?_⟩
  rw [he]
  exact ⟨explicit_retains ha, three_images ha hn⟩

end Charts
end PositiveCycles
