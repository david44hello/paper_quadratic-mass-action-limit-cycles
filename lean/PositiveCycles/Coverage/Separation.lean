/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.SignChange.Directions
public import PositiveCycles.EnclosureStable
public import PositiveCycles.Coverage.Rays
import Mathlib.Tactic.Linarith

/-! # The relative positions of distinct periodic orbits

For different enclosed equilibria the second straight isocline gives
strictly separating half-planes for the entire bounded regions.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

def InteriorOf (C : Orbit) := {z | Inside C z}

def Within (C D : Orbit) := C ∪ InteriorOf C ⊆ InteriorOf D

def SameArrangement (C D A B : Orbit) : Prop :=
  (Within C D ↔ Within A B) ∧ (Within D C ↔ Within B A) ∧
  (Disjoint (InteriorOf C) (InteriorOf D) ↔ Disjoint (InteriorOf A) (InteriorOf B))

variable {C D : Orbit} {p q : Point} {f : Field}

/-- No axis assumption is needed for the separating line. -/
theorem isocline_pair (hpq : p ≠ q) (hp : Occupied f p) (hq : Occupied f q) :
    Nonempty (Isocline f p q) := by
  have ep := hp.focus_direct.1
  have eq := hq.focus_direct.1
  have dp : 0 < f.det p := by linarith [hp.focus_direct.2, sq_nonneg (f.trace p)]
  have dq : 0 < f.det q := by linarith [hq.focus_direct.2, sq_nonneg (f.trace q)]
  by_cases hx : p.1 = q.1
  · have hy : p.swap.1 ≠ q.swap.1 := fun he => hpq (Prod.ext hx he)
    obtain ⟨I⟩ := SignChange.separated hy ((equilibrium_exchange _ _).mpr ep)
      ((equilibrium_exchange _ _).mpr eq)
      (by rwa [Field.exchange_det, Prod.swap_swap]) (by rwa [Field.exchange_det, Prod.swap_swap])
    exact ⟨I.exchange⟩
  exact SignChange.separated hx ep eq dp dq

theorem line_separation {l : Line} (hl : l.proper)
    (hc : ∀ z ∈ C, 0 < l.eval z) (hd : ∀ z ∈ D, 0 < l.negate.eval z) :
    Disjoint (InteriorOf C) (InteriorOf D) := by
  rw [Set.disjoint_left]
  intro z hz hw
  have hl' : l.negate.proper := by simpa [Line.negate,Line.proper] using hl
  have hy := Inside.half_plane hw l.negate hl' hd
  rw [Line.negate_eval, neg_pos] at hy
  exact hy.not_ge (Inside.half_plane hz l hl hc).le

theorem separate_iff (hc : C ∈ Nest f p) (hd : D ∈ Nest f q) :
    Disjoint (InteriorOf C) (InteriorOf D) ↔ p ≠ q := by
  constructor
  · intro h he
    subst q
    exact Set.disjoint_left.mp h hc.2.2 hd.2.2
  · intro h
    obtain ⟨I⟩ := isocline_pair (f := f) h ⟨C,hc⟩ ⟨D,hd⟩
    exact line_separation I.divider_proper (I.positive_direct hc) (I.reverse.positive_direct hd)

theorem same_point (hc : C ∈ Nest f p) (hd : D ∈ Nest f q)
    (h : Within C D) : p = q := by
  exact (unique_focus hd.1.1).1.unique ⟨hc.2.1,h (Or.inr hc.2.2)⟩ hd.2

end Coverage
end PositiveCycles
