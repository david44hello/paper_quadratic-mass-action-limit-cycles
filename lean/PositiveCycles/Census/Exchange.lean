/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Scale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The action of the species permutation on admissible diagrams -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

variable {d : Diagram}

def flip : Equiv.Perm Site := ⟨swap,swap,by decide,by decide⟩

theorem active_swap (d : Diagram) (i : Site) : i ∈ active (exchange d) ↔ swap i ∈ active d := by
  rw [active_ne,active_ne,column_swap]
  constructor
  · exact fun h he => h (by rw [he]; rfl)
  · exact fun h he => h (by simpa using congrArg Prod.swap he)

theorem active_card (d : Diagram) : (active (exchange d)).card = (active d).card := by
  apply Finset.card_bij (fun i _ => swap i)
  · exact fun _ h => (active_swap _ _).mp h
  · exact fun _ _ _ _ h => flip.injective h
  · intro i hi
    have he : swap (swap i) = i := flip.right_inv _
    exact ⟨swap i,(active_swap _ _).mpr (he.symm ▸ hi),he⟩

theorem flip_eligible (h : Eligible d) : Eligible (exchange d) := by
  obtain ⟨⟨hc,hd⟩,⟨i,j,hij⟩,k,hk,h₀⟩ := h
  refine ⟨⟨(active_card d).trans hc,fun t => ?_⟩,⟨swap i,swap j,?_⟩,k ∘ swap,fun _ => hk _,?_⟩
  · simpa only [exchange,Prod.fst_swap,Prod.snd_swap,add_comm] using hd (swap t)
  · have he : ∀ i, swap (swap i) = i := flip.right_inv
    rw [column_swap,column_swap,he,he]
    convert neg_ne_zero.mpr hij using 1
    simp only [cross,Prod.fst_swap,Prod.snd_swap]
    ring
  have hu := (Equiv.sum_comp flip (fun i => k i • column d i)).trans h₀
  have hs : (∑ i, k (swap i) • column d (swap i)) = 0 := hu
  have hp := congrArg Prod.swap hs
  simp only [Function.comp_apply,column_swap]
  rw [unroll] at hp ⊢
  exact hp

theorem same_class (d : Diagram) : Class (exchange d) = Class d := by
  rw [Class,Class,← swap_family,← swap_family,exchange_twice]
  exact pair_comm _ _

end Census
end PositiveCycles
