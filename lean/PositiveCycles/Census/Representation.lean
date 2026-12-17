/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Slots
import Mathlib.Tactic.Choose

/-! # Exact correspondence with the network size and distinctness conditions -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

open Examples
variable {N : Network} {d : Diagram}

theorem from_network (hn : Networks N) : ∃ d, Valid d ∧ Represents d N := by
  classical
  obtain ⟨ha,hp,hd,hl,hs⟩ := hn
  have hit (a) (h : a ∈ N) : src a = source (slot a) := by
    obtain ⟨i,hi⟩ := source_exists (s := src a) (ha a h).2
    rw [slot_eq hi.symm,hi]
  have get (i : Site) : ∃ p : Complex, p.1+p.2 ≤ 3 ∧
      (∀ a ∈ N, slot a = i → dst a = p) ∧ (p ≠ source i → ∃ a ∈ N, src a = source i) := by
    by_cases hx : ∃ a ∈ N, src a = source i
    · obtain ⟨a,ha',he⟩ := hx
      refine ⟨dst a,hp _ ha',?_,fun _ => ⟨a,ha',he⟩⟩
      intro b hb hh
      exact congrArg dst (List.inj_on_of_nodup_map hs hb ha'
        ((hit b hb).trans ((congrArg source hh).trans he.symm)))
    · exact ⟨source i,(source_bound i).trans (by decide),
        fun a h he => (hx ⟨a,h,(hit a h).trans (congrArg source he)⟩).elim,fun h => (h rfl).elim⟩
  choose d hb hy hz using get
  have h : Represents d N := by
    refine ⟨hs,?_,fun i hi => hz i (active_iff.mp hi)⟩
    intro a h
    have he := hy _ a h rfl
    exact ⟨(ha _ h).1,slot a,active_iff.mpr (fun e => hd.2 a h
      ((hit a h).trans (he.trans e).symm)),hit _ h,he⟩
  exact ⟨d,⟨h.card.trans hl,hb⟩,h⟩

theorem to_network (hd : Valid d) (h : Represents d N) : Networks N := by
  refine ⟨?_,?_,⟨?_,?_⟩,h.card.symm.trans hd.1,h.1⟩
  · intro a ha
    refine ⟨(h.info ha).1,?_⟩
    change (src a).1 + (src a).2 ≤ 2
    rw [(h.info ha).2.2.1]
    exact source_bound _
  · intro a ha
    change (dst a).1 + (dst a).2 ≤ 3
    rw [(h.info ha).2.2.2]
    exact hd.2 _
  · apply (h.1.of_map _).map_on
    intro a ha b hb he
    exact List.inj_on_of_nodup_map h.1 ha hb
      (congrArg (fun v : ℕ × ℕ × ℕ × ℕ => (v.1,v.2.1)) he)
  · intro a ha
    change src a ≠ dst a
    rw [(h.info ha).2.2.1,(h.info ha).2.2.2]
    exact (active_iff.mp (h.info ha).2.1).symm

theorem represents_iff : Networks N ↔ ∃ d, Valid d ∧ Represents d N :=
  ⟨from_network,fun ⟨_,hd,h⟩ => to_network hd h⟩

def arrow (d : Diagram) (r : Site → ℝ) (i : Site) : Reaction :=
  ⟨(source i).1,(source i).2,(d i).1,(d i).2,r i⟩

def list (d : Diagram) (r : Site → ℝ) : Network :=
  (active d).toList.map (arrow d r)

theorem represents (d : Diagram) {r : Site → ℝ} (hr : ∀ i, 0 < r i) :
    Represents d (list d r) := by
  refine ⟨?_,?_,?_⟩
  · rw [list,List.map_map]
    exact (active d).nodup_toList.map source_injective
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact ⟨hr i,i,Finset.mem_toList.mp hi,rfl,rfl⟩
  · intro i hi
    exact ⟨_,List.mem_map_of_mem (f := arrow d r) (Finset.mem_toList.mpr hi),rfl⟩

end Census
end PositiveCycles
