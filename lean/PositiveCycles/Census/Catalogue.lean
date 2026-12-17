/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Entry
public import PositiveCycles.Census.Count
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-! # Completeness and uniqueness of the list before counting -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

def tuple (v : Complex × Complex × Complex × Complex) : Products :=
  ⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩

def options (s : Sites) : List Products :=
  ((choices s.a) ×ˢ ((choices s.b) ×ˢ ((choices s.c) ×ˢ (choices s.d)))).map tuple

abbrev Entry := Sites × Products

def catalogue : List Entry := supports.flatMap fun s => (options s).map (Prod.mk s)

def raw (v : Entry) := diagram v.1 v.2
def item (v : Entry) := Class (raw v)
def label (v : Entry) := judge v.1 v.2

theorem mem_options {s : Sites} {p : Products} :
    p ∈ options s ↔ ∀ i, p.at4 i ∈ choices (s.at4 i) := by
  constructor
  · intro h
    obtain ⟨⟨a,b,c,d⟩,hh,rfl⟩ := List.mem_map.mp h
    simp only [List.mem_product] at hh
    intro i
    fin_cases i
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2.1
    · exact hh.2.2.2
  intro h
  exact List.mem_map.mpr ⟨(p.a,p.b,p.c,p.d),List.mem_product.mpr
    ⟨h 0,List.mem_product.mpr ⟨h 1,List.mem_product.mpr ⟨h 2,h 3⟩⟩⟩,rfl⟩

theorem mem_catalogue {v : Entry} : v ∈ catalogue ↔ Allowed v.1 v.2 := by
  obtain ⟨s,p⟩ := v
  simp [catalogue,Allowed,List.mem_flatMap,mem_options]

theorem unique_options (s : Sites) : (options s).Nodup := by
  have h : Function.Injective tuple := by
    rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ hh
    simpa [tuple] using hh
  exact ((distinct _).product ((distinct _).product ((distinct _).product (distinct _)))).map h

theorem catalogue_nodup : catalogue.Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · exact fun s _ => (unique_options s).map (fun _ _ h => (Prod.mk.inj h).2)
  · apply nodup_supports.imp
    intro s t hn v hs ht
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hs
    obtain ⟨q,_,he⟩ := List.mem_map.mp ht
    exact hn (congrArg Prod.fst he).symm

theorem raw_inj {v w : Entry} (hv : v ∈ catalogue) (hw : w ∈ catalogue) (he : raw v = raw w) :
    v = w := by
  obtain ⟨s,p⟩ := v
  obtain ⟨r,q⟩ := w
  have ha : Allowed s p := mem_catalogue.mp hv
  have hb : Allowed r q := mem_catalogue.mp hw
  change diagram s p = diagram r q at he
  obtain rfl := slots_eq ha.1 hb.1 (ha.active_eq.symm.trans ((congrArg active he).trans hb.active_eq))
  have hh (i : Fin 4) : p.at4 i = q.at4 i := by
    rw [← diagram_at ha.1,← diagram_at hb.1,he]
  have hp : p = q := by
    obtain ⟨a,b,c,d⟩ := p
    obtain ⟨e,f,g,h⟩ := q
    rw [Block.mk.injEq]
    exact ⟨hh 0,hh 1,hh 2,hh 3⟩
  rw [hp]

theorem raw_onto {d : Diagram} (hp : Primitive d) (hd : Valid d) :
    ∃ v ∈ catalogue, raw v = d := by
  obtain ⟨s,hs,he⟩ := support_exists hd
  let p := s.map d
  have ha : Allowed s p := by
    refine ⟨hs,fun i => ?_⟩
    rw [show p = s.map d from rfl,Block.map_at]
    apply hp.mem
    rw [← he]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨(s,p),mem_catalogue.mpr ha,?_⟩
  funext i
  change diagram s p i = d i
  by_cases hi : i ∈ slots s
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    rw [diagram_at hs]
    exact Block.map_at _ _ _
  rw [diagram_off hi]
  rw [he] at hi
  exact (not_not.mp (mt active_iff.mpr hi)).symm

end Census
end PositiveCycles
