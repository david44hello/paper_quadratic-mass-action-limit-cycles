/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Action
import Mathlib.Tactic.Ring

/-! # Merging equal ordered reactions and removing self reactions -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace ReactionMinimum

open Examples

def key (a : Reaction) := (a.i,a.j,a.k,a.l)
def total (N : Network) (z : Point) := (N.map (fun a => contribution a z)).sum

theorem total_cons (a : Reaction) (N : Network) (z : Point) :
    total (a::N) z = contribution a z + total N z := by simp [total]

def addRate (a b : Reaction) : Reaction := {b with rate := a.rate + b.rate}

theorem merge_eq (a b : Reaction) (h : key a = key b) (z : Point) :
    contribution (addRate a b) z = contribution a z + contribution b z := by
  obtain ⟨hi,hj,hk,hl⟩ := (show a.i = b.i ∧ a.j = b.j ∧ a.k = b.k ∧ a.l = b.l
    from by simpa [key] using h)
  ext <;> simp [contribution,addRate,hi,hj,hk,hl] <;> ring

theorem null_eq (a : Reaction) (h : (a.i,a.j) = (a.k,a.l)) (z : Point) :
    contribution a z = 0 := by
  obtain ⟨hu,hv⟩ := Prod.mk.inj h
  simp [contribution,hu,hv,Prod.mk_zero_zero]

theorem increase (a : Reaction) (ha : 0 < a.rate) (N : Network) (hn : Admissible N)
    (hh : key a ∈ N.map key) :
    ∃ M : Network, M.map key = N.map key ∧ Admissible M ∧
      ∀ z, total M z = contribution a z + total N z := by
  induction N with
  | nil => simp at hh
  | cons b N ih =>
    have hb := hn b List.mem_cons_self
    have ht : Admissible N := fun _ h => hn _ (List.mem_cons_of_mem _ h)
    rw [List.map_cons,List.mem_cons] at hh
    rcases hh with h|h
    · refine ⟨addRate a b :: N,rfl,?_,fun z => ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl|hc
        · exact ⟨add_pos ha hb.1,hb.2⟩
        exact ht c hc
      rw [total_cons,merge_eq _ _ h,total_cons,add_assoc]
    obtain ⟨M,he,hm,hu⟩ := ih ht h
    refine ⟨b::M,by rw [List.map_cons,List.map_cons,he],?_,fun z => ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact hb
      exact hm c hc
    rw [total_cons,hu,total_cons,add_left_comm]

theorem retained {N M : Network} (he : M.map key = N.map key)
    (hb : SmallProducts N) (hd : DistinctSteps N) :
    SmallProducts M ∧ DistinctSteps M := by
  have props (a) (ha : a ∈ M) : a.k+a.l ≤ 3 ∧ (a.i,a.j) ≠ (a.k,a.l) := by
    have hm := List.mem_map_of_mem (f := key) ha
    rw [he] at hm
    obtain ⟨b,hb',hk⟩ := List.mem_map.mp hm
    obtain ⟨hi,hj,hk',hl⟩ := (show b.i = a.i ∧ b.j = a.j ∧ b.k = a.k ∧ b.l = a.l
      from by simpa [key] using hk)
    rw [← hi,← hj,← hk',← hl]
    exact ⟨hb b hb',hd.2 b hb'⟩
  exact ⟨fun _ ha => (props _ ha).1,show (M.map key).Nodup by rw [he]; exact hd.1,
    fun _ ha => (props _ ha).2⟩

end ReactionMinimum
end PositiveCycles
