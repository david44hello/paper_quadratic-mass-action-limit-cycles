/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Tally

/-! # Transferring the kernel totals to the population of dynamic classes -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

attribute [local irreducible] catalogue total

abbrev ClassSet := Set (Set Field)

def Checked := ∀ v ∈ catalogue, label v ≠ .error

theorem no_errors (a : List Entry) (he : (bucket .error a).length = 0) :
    ∀ v ∈ a, label v ≠ .error := by
  have hh : bucket .error a = [] := List.length_eq_zero_iff.mp he
  intro v hv hn
  have hm : v ∈ bucket .error a :=
    List.mem_filter.mpr ⟨hv,decide_eq_true hn⟩
  rw [hh] at hm
  exact List.not_mem_nil hm

theorem checked_of_total (he : total.d = 0) : Checked := by
  apply no_errors catalogue
  exact (congrArg Block.d ((buckets catalogue).symm.trans tally_eq)).trans he

def meaning : Label → ClassSet → Prop
  | .flat => fun c => ¬Regular c
  | .single => fun c => Regular c ∧ ¬Singular c
  | .mixed => fun c => Regular c ∧ Singular c
  | _ => fun _ => False

variable {v w : Entry} {l : Label}

theorem selected_of (he : label v ≠ .reject) : selected (raw v) = true := by
  by_contra hn
  exact he (ite_eq_right hn)

theorem good_entry (h : Checked) (hv : v ∈ catalogue) (he : label v ≠ .reject) :
    Eligible (raw v) ∧ meaning (label v) (item v) := by
  have hu : Result (raw v) (label v) := (mem_catalogue.mp hv).result (selected_of he) (h _ hv)
  cases ha : label v with
  | reject => exact (he ha).elim
  | error => exact (h _ hv ha).elim
  | flat => rw [ha] at hu; exact hu
  | single => rw [ha] at hu; exact hu
  | mixed => rw [ha] at hu; exact ⟨hu.1,hu.2.1,hu.2.2.1⟩

theorem entry_exists (h : Checked) {c : ClassSet} (hc : c ∈ Population) :
    ∃ v ∈ catalogue, item v = c ∧ Result (raw v) (label v) ∧ Eligible (raw v) := by
  obtain ⟨d,hp,hs,hd,he⟩ := representative hc
  obtain ⟨v,hv,rfl⟩ := raw_onto hp hd.1
  exact ⟨v,hv,he,(mem_catalogue.mp hv).result hs (h _ hv),hd⟩

open Classical in
def byClass (c : ClassSet) : Label :=
  if Regular c then if Singular c then .mixed else .single else .flat

theorem label_eq {i : Label} {c : ClassSet} (h : meaning i c) : i = byClass c := by
  unfold byClass
  cases i with
  | reject | error => exact False.elim h
  | flat =>
    change ¬ Regular c at h
    rw [ite_eq_right h]
  | single =>
    change Regular c ∧ ¬ Singular c at h
    rw [ite_eq_left h.1,ite_eq_right h.2]
  | mixed =>
    change Regular c ∧ Singular c at h
    rw [ite_eq_left h.1,ite_eq_left h.2]

theorem unique_label {i j : Label} {c : ClassSet} (hi : meaning i c) (hj : meaning j c) : i = j :=
  (label_eq hi).trans (label_eq hj).symm

theorem entry_type (h : Checked) {c : ClassSet} (hc : c ∈ Population) (hl : meaning l c) :
    ∃ v ∈ catalogue, label v = l ∧ item v = c := by
  obtain ⟨v,hv,rfl,hv',he⟩ := entry_exists h hc
  refine ⟨v,hv,?_,rfl⟩
  change meaning l (Class (raw v)) at hl
  have hn : label v ≠ .reject := fun h => by rw [h] at hv'; exact hv' he
  have hm := (good_entry h hv hn).2
  change meaning (label v) (Class (raw v)) at hm
  exact unique_label hm hl

theorem bucket_nd (hl : l ≠ .reject) : ((bucket l catalogue).map item).Nodup := by
  apply (catalogue_nodup.filter (eqLabel l)).map_on
  intro a ha b hb he
  obtain ⟨ha,ha'⟩ := List.mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := List.mem_filter.mp hb
  have h₁ : label a = l := of_decide_eq_true ha'
  have h₂ : label b = l := of_decide_eq_true hb'
  exact raw_inj ha hb (canonical (mem_catalogue.mp ha).primitive (mem_catalogue.mp hb).primitive
    (selected_of (h₁ ▸ hl)) (selected_of (h₂ ▸ hl)) he)

theorem bucket_eq (h : Checked) (hl : l ≠ .reject) :
    {c ∈ Population | meaning l c}.ncard = (bucket l catalogue).length := by
  classical
  have he : {c ∈ Population | meaning l c} =
      (((bucket l catalogue).map item).toFinset : Set ClassSet) := by
    ext c
    rw [mem_ofPred_eq,Finset.mem_coe,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨hc,hc'⟩
      obtain ⟨v,hv,hv',hh⟩ := entry_type h hc hc'
      exact ⟨v,List.mem_filter.mpr ⟨hv,decide_eq_true hv'⟩,hh⟩
    rintro ⟨v,hv,rfl⟩
    obtain ⟨hv,hv'⟩ := List.mem_filter.mp hv
    have h₁ : label v = l := of_decide_eq_true hv'
    obtain ⟨hg,hm⟩ := good_entry h hv (h₁ ▸ hl)
    exact ⟨⟨raw v,hg,rfl⟩,h₁ ▸ hm⟩
  rw [he,Set.ncard_coe_finset,List.toFinset_card_of_nodup (bucket_nd hl),List.length_map]

end Census
end PositiveCycles
