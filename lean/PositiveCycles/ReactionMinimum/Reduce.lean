/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ReactionMinimum.Merge
public import PositiveCycles.Plane.Transport

/-! # Reducing the reaction list without changing the mass-action field -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace ReactionMinimum

open Examples

theorem simplify_list (N : Network) (ha : Admissible N) (hb : SmallProducts N) :
    ∃ M : Network, M.length ≤ N.length ∧ Admissible M ∧ SmallProducts M ∧
      DistinctSteps M ∧ ∀ z, total M z = total N z := by
  induction N with
  | nil => exact ⟨[],le_rfl,ha,hb,by simp [DistinctSteps],fun _ => rfl⟩
  | cons a N ih =>
    have h := ha a List.mem_cons_self
    have hp := hb a List.mem_cons_self
    obtain ⟨M,hl,hu,hv,hd,he⟩ :=
      ih (fun _ hm => ha _ (List.mem_cons_of_mem _ hm))
        (fun _ hm => hb _ (List.mem_cons_of_mem _ hm))
    have hle := hl.trans (Nat.le_succ N.length)
    by_cases hn : (a.i,a.j) = (a.k,a.l)
    · exact ⟨M,hle,hu,hv,hd,fun z => by rw [total_cons,null_eq a hn,zero_add,he]⟩
    by_cases hh : key a ∈ M.map key
    · obtain ⟨L,he',hL,ht⟩ := increase a h.1 M hu hh
      have hlen : L.length = M.length := by simpa using congrArg List.length he'
      have hr := retained he' hv hd
      exact ⟨L,hlen.trans_le hle,hL,hr.1,hr.2,fun z => by rw [ht,he,total_cons]⟩
    refine ⟨a::M,Nat.succ_le_succ hl,?_,?_,⟨?_,?_⟩,fun z => ?_⟩
    · intro b hmem
      rcases List.mem_cons.mp hmem with rfl|hmem
      · exact h
      exact hu b hmem
    · intro b hmem
      rcases List.mem_cons.mp hmem with rfl|hmem
      · exact hp
      exact hv b hmem
    · exact List.nodup_cons.mpr ⟨hh,hd.1⟩
    · intro b hmem
      rcases List.mem_cons.mp hmem with rfl|hmem
      · exact hn
      exact hd.2 b hmem
    rw [total_cons,he,total_cons]

theorem reduce (N : Network) (ha : Admissible N) (hb : SmallProducts N) :
    ∃ M : Network, M.length ≤ N.length ∧ Admissible M ∧ SmallProducts M ∧
      DistinctSteps M ∧ massAction M = massAction N := by
  obtain ⟨M,hl,hu,hv,hd,he⟩ := simplify_list N ha hb
  refine ⟨M,hl,hu,hv,hd,Plane.fields_equal fun z => ?_⟩
  rw [massAction_eval _ hu,massAction_eval _ ha]
  exact he z

end ReactionMinimum
end PositiveCycles
