/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Dynamic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Bijection between occupied slots and listed reactions -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

open Examples

def src (a : Reaction) := (a.i,a.j)
def dst (a : Reaction) := (a.k,a.l)
def slot (a : Reaction) := Function.invFun source (src a)

variable {d : Diagram} {N : Network} {a b : Reaction} {i : Site}

theorem slot_eq (h : src a = source i) : slot a = i := by
  rw [slot,h]
  exact Function.leftInverse_invFun source_injective i

theorem active_iff : i ∈ active d ↔ d i ≠ source i := by simp [active]

theorem inactive (hi : i ∉ active d) : column d i = 0 := by
  have he := not_not.mp (mt active_iff.mpr hi)
  simp [column,delta,he,Prod.mk_zero_zero]

namespace Represents
variable (h : Represents d N)
include h

theorem info (ha : a ∈ N) :
    0 < a.rate ∧ slot a ∈ active d ∧ src a = source (slot a) ∧ dst a = d (slot a) := by
  obtain ⟨hp,j,hj,hx,hy⟩ := h.2.1 a ha
  rw [slot_eq hx]
  exact ⟨hp,hj,hx,hy⟩

theorem preimage (hi : i ∈ active d) : ∃ a ∈ N, slot a = i := by
  obtain ⟨b,hb,he⟩ := h.2.2 i hi
  exact ⟨b,hb,slot_eq he⟩

theorem inj (ha : a ∈ N) (hb : b ∈ N) (he : slot a = slot b) : a = b :=
  List.inj_on_of_nodup_map h.1 ha hb ((h.info ha).2.2.1.trans
    ((congrArg source he).trans (h.info hb).2.2.1.symm))

theorem slots : (N.map slot).Nodup := (h.1.of_map _).map_on (fun _ ha _ hb => h.inj ha hb)

theorem eq : (N.map slot).toFinset = active d := by
  ext i
  rw [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (h.info ha).2.1
  exact h.preimage

theorem card : (active d).card = N.length := by
  rw [← h.eq,List.toFinset_card_of_nodup h.slots,List.length_map]

theorem sum {M : Type} [AddCommMonoid M] (v : Site → M) :
    (N.map (v ∘ slot)).sum = ∑ i ∈ active d, v i := by
  rw [← h.eq,List.sum_toFinset _ h.slots,List.map_map]

theorem vector (ha : a ∈ N) : ExampleLinks.vector a = column d (slot a) := by
  rw [column,delta,← (h.info ha).2.2.1,← (h.info ha).2.2.2]
  rfl

theorem rates {k : Reaction → ℝ} (hk : ∀ a ∈ N, 0 < k a) :
    ∃ r : Site → ℝ, (∀ i, 0 < r i) ∧ ∀ a ∈ N, r (slot a) = k a := by
  classical
  have hall (i : Site) : ∃ x : ℝ, 0 < x ∧ ∀ a ∈ N, slot a = i → x = k a := by
    by_cases hi : i ∈ active d
    · obtain ⟨b,hb,rfl⟩ := h.preimage hi
      exact ⟨_,hk _ hb,fun _ ha he => congrArg k (h.inj hb ha he.symm)⟩
    exact ⟨1,zero_lt_one,fun _ ha he => (hi (he ▸ (h.info ha).2.1)).elim⟩
  choose r hp he using hall
  exact ⟨r,hp,fun _ ha => he _ _ ha rfl⟩

end Represents

end Census
end PositiveCycles
