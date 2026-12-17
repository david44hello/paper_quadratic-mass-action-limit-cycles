/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Definitions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp

/-! # Equality of families is positive rescaling of corresponding nonzero columns -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

open Examples

variable {d e : Diagram} {f : Field}

theorem source_injective : Function.Injective source := by
  change ∀ ⦃i j : Fin 6⦄, source i = source j → i = j
  decide

theorem source_bound (i : Site) : (source i).1 + (source i).2 ≤ 2 := by
  revert i
  decide

theorem source_exists {s : Complex} (hs : s.1+s.2 ≤ 2) : ∃ i, source i = s := by
  obtain ⟨a,b⟩ := s
  change a+b ≤ 2 at hs
  have h : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨
      (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2) := by omega
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem source_swap (i : Site) : source (swap i) = (source i).swap := by revert i; decide

theorem exchange_twice (d : Diagram) : exchange (exchange d) = d := by
  have hs : ∀ i, swap (swap i) = i := by decide
  funext i
  simp [exchange,hs]

theorem column_swap (d : Diagram) (i : Site) :
    column (exchange d) i = (column d (swap i)).swap := by
  simp [exchange,column,delta,source_swap]

theorem swap_coeff (f : Field) (i : Site) :
    coeffAt f.exchange i = (coeffAt f (swap i)).swap := by
  fin_cases i <;> rfl

theorem swap_mem (hf : f ∈ Family d) : f.exchange ∈ Family (exchange d) := by
  obtain ⟨k,hk,h⟩ := hf
  refine ⟨k ∘ swap,fun _ => hk _,fun i => ?_⟩
  rw [swap_coeff,h,column_swap]
  rfl

theorem swap_family (d : Diagram) : Family (exchange d) = Field.exchange '' Family d := by
  ext f
  constructor
  · intro h
    exact ⟨_,by simpa only [exchange_twice] using swap_mem h,Field.exchange_exchange f⟩
  rintro ⟨g,hg,rfl⟩
  exact swap_mem hg

def pack (x : Site → ℝ) : Quad := ⟨x 0,x 1,x 2,x 3,x 4,x 5⟩

def fieldOf (v : Site → Point) : Field := ⟨pack (Prod.fst ∘ v),pack (Prod.snd ∘ v)⟩

theorem at_field (v : Site → Point) (i : Site) : coeffAt (fieldOf v) i = v i := by
  fin_cases i <;> rfl

theorem unit_mem (d : Diagram) : fieldOf (column d) ∈ Family d :=
  ⟨fun _ => 1,fun _ => zero_lt_one,fun _ => by rw [at_field,one_smul]⟩

theorem Rays.reverse (h : Rays d e) : Rays e d := by
  intro i
  obtain ⟨k,hk,he⟩ := h i
  exact ⟨k⁻¹,inv_pos.mpr hk,by rw [he,inv_smul_smul₀ hk.ne']⟩

theorem Rays.sub (h : Rays d e) : Family e ⊆ Family d := by
  choose a ha he using h
  rintro f ⟨k,hk,hf⟩
  exact ⟨fun i => k i * a i,fun i => mul_pos (hk _) (ha _),fun i => by rw [hf,he,mul_smul]⟩

theorem family_iff : Family d = Family e ↔ Rays d e := by
  constructor
  · intro he
    have hm := unit_mem e
    rw [← he] at hm
    obtain ⟨k,hk,h⟩ := hm
    exact fun i => ⟨k i,hk i,(at_field _ i).symm.trans (h i)⟩
  · intro h
    exact Subset.antisymm h.reverse.sub h.sub

theorem class_eq : Class d = Class e ↔ Rays d e ∨ Rays (exchange d) e := by
  rw [← family_iff,← family_iff]
  constructor
  · intro h
    have he : Family e ∈ Class d := by rw [h]; exact mem_insert _ _
    rw [Class,← swap_family,mem_insert_iff,mem_singleton_iff] at he
    exact he.imp Eq.symm Eq.symm
  rintro (he|he)
  · rw [Class,Class,he]
  · rw [Class,Class,← he,← swap_family,← swap_family,exchange_twice]
    exact pair_comm _ _

end Census
end PositiveCycles
