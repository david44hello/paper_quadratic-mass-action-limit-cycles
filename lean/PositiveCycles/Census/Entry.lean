/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Support
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The diagram determined by one row of the finite census -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

def Allowed (s : Sites) (p : Products) : Prop :=
  s ∈ supports ∧ ∀ i, p.at4 i ∈ choices (s.at4 i)

variable {s : Sites} {p : Products}

theorem diagram_at (hs : s ∈ supports) (p : Products) (i : Fin 4) :
    diagram s p (s.at4 i) = p.at4 i := by
  have hi := injective_sites hs
  change (if s.at4 i = s.at4 0 then p.a else if s.at4 i = s.at4 1 then p.b
    else if s.at4 i = s.at4 2 then p.c else if s.at4 i = s.at4 3 then p.d
    else source (s.at4 i)) = _
  simp only [hi.eq_iff]
  fin_cases i <;> rfl

theorem diagram_off {i : Site} (hi : i ∉ slots s) (p : Products) :
    diagram s p i = source i := by
  have h (j) : i ≠ s.at4 j := fun he =>
    hi (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,he.symm⟩)
  have ha : i ≠ s.a := h 0
  have hb : i ≠ s.b := h 1
  have hc : i ≠ s.c := h 2
  have hd : i ≠ s.d := h 3
  simp [diagram,ha,hb,hc,hd]

namespace Allowed
variable (h : Allowed s p)
include h

theorem primitive : Primitive (diagram s p) := by
  intro i
  by_cases hi : i ∈ slots s
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact List.mem_cons.mpr (.inr (by rw [diagram_at h.1]; exact h.2 j))
  exact List.mem_cons.mpr (.inl (diagram_off hi p))

theorem active_eq : active (diagram s p) = slots s := by
  ext i
  rw [active_iff]
  constructor
  · exact fun hn => Classical.byContradiction fun hi => hn (diagram_off hi p)
  · intro hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    rw [diagram_at h.1]
    exact (admissible _ _ (h.2 j)).1

theorem valid : Valid (diagram s p) := ⟨by rw [h.active_eq]; exact slots_card h.1,h.primitive.small⟩

theorem indices : Enumerates (diagram s p) s.at4 :=
  ⟨injective_sites h.1,h.active_eq.symm⟩

theorem table_eq : (data s p).asTable = table (diagram s p) s.at4 := by
  have hv : real ∘ (data s p).V.at4 = column (diagram s p) ∘ s.at4 := by
    funext i
    simp only [data,Block.zip_at,Function.comp_apply,column,real_reaction,diagram_at h.1]
  have hx : row (data s p).x = X ∘ s.at4 := by
    funext i
    simp [data,row,X,Block.map_at]
  have hy : row (data s p).y = Y ∘ s.at4 := by
    funext i
    simp [data,row,Y,Block.map_at]
  rw [Data.asTable,hv,hx,hy]
  rfl

theorem result (hs : selected (diagram s p) = true) (hn : judge s p ≠ .error) :
    Result (diagram s p) (judge s p) := by
  simp only [judge,hs,ite_true] at hn ⊢
  apply h.indices.result h.valid
  rw [← h.table_eq]
  exact test_sound _ hn

end Allowed

end Census
end PositiveCycles
