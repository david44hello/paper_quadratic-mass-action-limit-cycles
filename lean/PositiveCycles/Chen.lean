/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Three
public import PositiveCycles.Nests
import Mathlib.Tactic.NormNum

/-! # A rational Chen and Wang witness and its positive kinetic images -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts
open Examples

/-- Three isolated cycles around the origin and a fourth around the other
focus, for one positive parameter pair in the Chen and Wang family.
The parameters in the proof are a choice of witness for existence. -/
theorem chen_wang :
    ∃ u v : ℝ, u ∈ Ioo 0 (1/10) ∧ v ∈ Ioo 0 (1/10) ∧
      ∃ (C : Fin 3 → Orbit) (D : Orbit), Function.Injective C ∧
        (∀ i, C i ∈ Nest (chen u v).field 0) ∧
        D ∈ Nest (chen u v).field (0,1) ∧ (∀ i, C i ≠ D) := by
  obtain ⟨C,hi,hc⟩ := Chen.origin_three
  obtain ⟨D,hd⟩ := Chen.upper_one
  refine ⟨Chen.u,Chen.v,Chen.box.1,Chen.box.2,C,D,hi,hc,hd,?_⟩
  intro i he
  have hD : C i ∈ Nest Chen.model.field (0,1) := he.symm ▸ hd
  have hn : (0:Point) ≠ (0,1) := fun h => (zero_ne_one : (0:ℝ) ≠ 1) (congrArg Prod.snd h)
  exact hn ((unique_focus (hc i).1.1).1.unique (hc i).2 hD.2)

/-- The same pair gives a kinetic chart retaining at least three
positive cycles around the image of the origin. -/
theorem chen_direct :
    ∃ u v : ℝ, u ∈ Ioo 0 (1/10) ∧ v ∈ Ioo 0 (1/10) ∧
      AtLeast 3 (Nest (chen u v).field 0) ∧
      (Nest (chen u v).field (0,1)).Nonempty ∧
      ∃ N : Network, Admissible N ∧ Retains (chen u v) (massAction N) ∧
        AtLeast 3 (PositiveNest (massAction N) (chart (chen u v) 0)) := by
  refine ⟨Chen.u,Chen.v,Chen.box.1,Chen.box.2,Chen.origin_three,Chen.upper_one,?_⟩
  exact chen_transfer (by norm_num [Chen.u]) (by norm_num [Chen.v]) Chen.origin_three

end Charts
end PositiveCycles
