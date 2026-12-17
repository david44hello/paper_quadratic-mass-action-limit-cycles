/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Unique
public import PositiveCycles.Examples.Focus

/-! # Each periodic image encloses one equilibrium and there are at most two nests -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

open Examples

variable {f : Field} {C D : Orbit} {p q w : Point}

theorem unique_focus (hc : PeriodicOrbit f C) :
    (∃! p, Surrounds f C p) ∧ ∀ p, Surrounds f C p → Focus f p := by
  obtain ⟨p, hp⟩ := enclosed hc
  exact ⟨⟨p, hp, fun q hq => (unique_surrounded hc hp hq (enclosed_focus hc hp)).symm⟩,
    fun _ h => enclosed_focus hc h⟩

theorem Occupied.focus_direct (hp : Occupied f p) : Focus f p := by
  obtain ⟨C, hc, hp⟩ := hp
  exact enclosed_focus hc.1 hp

theorem two_nests (hp : Occupied f p) (hq : Occupied f q)
    (hw : Occupied f w) (hne : p ≠ q) : w = p ∨ w = q :=
  at_most_two_foci hp.focus_direct hq.focus_direct hw.focus_direct hne

/-- The approximation lemma from two disjoint positive cycles, retaining
both enclosed equilibria in every approximant. -/
theorem four_from_cycles (hf : Faces f) (hc : PositiveCycle f C) (hd : PositiveCycle f D)
    (hdis : Disjoint {p | Inside C p} {p | Inside D p}) :
    ∃ p q, Surrounds f C p ∧ Surrounds f D q ∧ p ≠ q ∧ Approximable f p q := by
  obtain ⟨p, hp⟩ := enclosed hc.1.1
  obtain ⟨q, hq⟩ := enclosed hd.1.1
  have hne : p ≠ q := fun e => disjoint_left.mp hdis hp.2 (e.symm ▸ hq.2)
  exact ⟨p, q, hp, hq, hne, approximate_four f p q hf (hp.2.positive hc.2)
    (hq.2.positive hd.2) hne (enclosed_focus hc.1.1 hp) (enclosed_focus hd.1.1 hq)⟩

/-- Inclusion of the bounded interiors forces a common equilibrium. -/
theorem same_nest (hc : PeriodicOrbit f C) (hd : PeriodicOrbit f D)
    (h : ∀ z, Inside C z → Inside D z) :
    ∃ p, Surrounds f C p ∧ Surrounds f D p ∧ ∀ q, Surrounds f D q → q = p := by
  obtain ⟨p, hp⟩ := enclosed hc
  have hp' : Surrounds f D p := ⟨hp.1, h p hp.2⟩
  exact ⟨p, hp, hp', fun _ hq => (unique_focus hd).1.unique hq hp'⟩

end PositiveCycles
