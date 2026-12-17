/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Rays
public import PositiveCycles.Census.Finite
import Mathlib.Tactic.Ring

/-! # The semantic content of the four possible census outcomes -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

inductive Label
  | reject
  | flat
  | single
  | mixed
  | error
  deriving DecidableEq, Repr

def PairSigns (c : Set (Set Field)) :=
  ∀ {f : Field} {z w : Point}, f ∈ Fields c → PosEq f z → PosEq f w → z ≠ w →
    f.det z * f.det w < 0

def Result (d : Diagram) : Label → Prop
  | .reject => ¬ Eligible d
  | .flat => Eligible d ∧ ¬ Regular (Class d)
  | .single => Eligible d ∧ Regular (Class d) ∧ ¬ Singular (Class d)
  | .mixed => Eligible d ∧ Regular (Class d) ∧ Singular (Class d) ∧ PairSigns (Class d)
  | .error => False

def Table.Result (d : Table) : Label → Prop
  | .reject => ¬(d.Full ∧ ∃ q, d.Good q)
  | .flat => d.Full ∧ (∃ q, d.Good q) ∧ ¬ d.HasRegular
  | .single => d.Full ∧ d.HasRegular ∧ ¬ d.HasSingular
  | .mixed => d.Full ∧ d.HasRegular ∧ d.HasSingular ∧ d.Crosses
  | .error => False

variable {d : Diagram} {I : Indices} {l : Label}

namespace Enumerates
variable (e : Enumerates d I)
include e

theorem full : RankTwo d ↔ (table d I).Full := by
  constructor
  · rintro ⟨u,v,h⟩
    have hu : u ∈ active d := by
      by_contra hh
      exact h (by rw [inactive hh]; simp [cross])
    have hv : v ∈ active d := by
      by_contra hh
      exact h (by rw [inactive hh]; simp [cross])
    rw [← e.image,Finset.mem_image] at hu hv
    obtain ⟨i,_,rfl⟩ := hu
    obtain ⟨j,_,rfl⟩ := hv
    exact ⟨i,j,h⟩
  rintro ⟨i,j,h⟩
  exact ⟨I i,I j,h⟩

theorem result (hd : Valid d) (h : (table d I).Result l) : Result d l := by
  have he : Eligible d ↔ (table d I).Full ∧ ∃ q, (table d I).Good q := by
    rw [Eligible,and_iff_right hd,e.full,e.kernel]
  have ha (hr : (table d I).HasRegular) (hk : (table d I).Full) : Eligible d := by
    obtain ⟨q,hq,_⟩ := hr
    exact he.mpr ⟨hk,q,hq⟩
  cases l with
  | error => exact False.elim h
  | reject => exact mt he.mp h
  | flat => exact ⟨he.mpr ⟨h.1,h.2.1⟩,mt e.regular_iff.mp h.2.2⟩
  | single => exact ⟨ha h.2.1 h.1,e.regular_iff.mpr h.2.1,mt e.singular_iff.mp h.2.2⟩
  | mixed =>
    have hr := e.regular_iff.mpr h.2.1
    exact ⟨ha h.2.1 h.1,hr,e.singular_iff.mpr h.2.2.1,
      fun hf hz hw hn => opposite_of_crosses e hr h.2.2.2 hf hz hw hn⟩

end Enumerates

end Census
end PositiveCycles
