/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Canonical
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-! # The fifteen possible supports, each occurring once -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

def slots (s : Sites) : Finset Site := Finset.univ.image s.at4

theorem nodup_supports : supports.Nodup := by decide +kernel

theorem injective_sites {s : Sites} (hs : s ∈ supports) : Function.Injective s.at4 := by
  have h : ∀ s ∈ supports, ∀ i j, s.at4 i = s.at4 j → i = j := by decide +kernel
  exact fun _ _ => h s hs _ _

theorem slots_card {s : Sites} (hs : s ∈ supports) : (slots s).card = 4 := by
  rw [slots,Finset.card_image_of_injective _ (injective_sites hs)]
  simp

theorem slots_eq {s r : Sites} (hs : s ∈ supports) (hr : r ∈ supports)
    (he : slots s = slots r) : s = r := by
  have h : ∀ s ∈ supports, ∀ r ∈ supports,
      (∀ i, ∃ j, r.at4 j = s.at4 i) → s = r := by decide +kernel
  apply h s hs r hr
  intro i
  have hm : s.at4 i ∈ slots r := he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
  exact ⟨j,hj⟩

theorem complete : (supports.map slots).toFinset =
    (Finset.univ : Finset Site).powersetCard 4 := by
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,slots_card hs⟩
  · have h := nodup_supports.map_on (f := slots) (fun _ hs _ hr => slots_eq hs hr)
    rw [List.toFinset_card_of_nodup h,List.length_map,Finset.card_powersetCard,
      Finset.card_univ]
    decide

theorem support_exists {d : Diagram} (hd : Valid d) :
    ∃ s ∈ supports, slots s = active d := by
  apply List.mem_map.mp
  rw [← List.mem_toFinset,complete]
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hd.1⟩

end Census
end PositiveCycles
