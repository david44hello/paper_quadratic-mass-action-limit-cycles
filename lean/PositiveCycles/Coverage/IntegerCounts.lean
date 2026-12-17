/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Counts
public import PositiveCycles.Finiteness.PairFinite
public import PositiveCycles.Coprime.Dilation
import Mathlib.Data.Fintype.EquivFin

/-! # The integer interpretation of the comparison table

For two occupied nests, finiteness follows from the quadratic field
and the existence of both nests. The count for an arbitrary field
takes a separate per-field finiteness hypothesis. No numerical upper bound uniform in the field is used.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

/-- The degree-two case of Rodrigo Bamón, Publ. Math. IHÉS 64 (1986),
111–142, Theorem A on p. 112, doi:10.1007/BF02699193 (refereed).
The affine case is handled separately. -/
def Bamon := ∀ f : Field, ¬ Coprime.Affine f → {C | LimitCycle f C}.Finite

private theorem finite_images (hb : Bamon) (f : Field) :
    {C | LimitCycle f C}.Finite := by
  by_cases ha : Coprime.Affine f
  · have he : {C | LimitCycle f C} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun C => Coprime.no_affine ha C)
    rw [he]
    exact Set.finite_empty
  · exact hb f ha

private theorem by_size {S : Set Orbit} (hs : S.Finite) :
    ∃ k : ℕ, ∀ n, AtLeast n S ↔ n ≤ k := by
  let _ := hs.fintype
  refine ⟨Fintype.card S,fun n => ?_⟩
  constructor
  · rintro ⟨C,hi,hc⟩
    let e : Fin n → S := fun i => ⟨C i,hc i⟩
    have hin : Function.Injective e := fun i j h => hi (congrArg Subtype.val h)
    simpa using Fintype.card_le_of_injective e hin
  · intro hn
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin n) ≤ Fintype.card S by simpa using hn)
    exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i => (e i).property⟩

/-- Positive cycles have an integer count given Bamón's Theorem A. -/
theorem integer_count (hb : Bamon) (f : Field) :
    {C | PositiveCycle f C}.Finite ∧ ∃ k : ℕ, ∀ n, AtLeast n {C | PositiveCycle f C} ↔ n ≤ k := by
  have hs : {C | PositiveCycle f C}.Finite :=
    (finite_images hb f).subset (fun _ h => h.1)
  exact ⟨hs,by_size hs⟩

private theorem unique_size {S : Set Orbit} (h : ∃! C, C ∈ S) : S.ncard = 1 := by
  obtain ⟨C,hC,he⟩ := h
  exact Set.ncard_eq_one.mpr ⟨C,Set.ext fun D =>
    ⟨fun hd => Set.mem_singleton_iff.mpr (he D hd),
      fun hd => (Set.mem_singleton_iff.mp hd).symm ▸ hC⟩⟩

/-- The larger entry in the unrestricted two-nest comparison is a
positive integer. Both counts are finite for this field. -/
theorem before_integer {f : Field} {p q : Point} (hne : p ≠ q)
    (hp : (PositiveNest f p).Nonempty) (hq : (PositiveNest f q).Nonempty) :
    (PositiveNest f p).Finite ∧ (PositiveNest f q).Finite ∧
    ∃ k : ℕ, 1 ≤ k ∧
      (((PositiveNest f p).ncard = k ∧ (PositiveNest f q).ncard = 1) ∨
       ((PositiveNest f q).ncard = k ∧ (PositiveNest f p).ncard = 1)) := by
  have hs := Magnify.plane_finite hne (hp.mono subset_nest) (hq.mono subset_nest)
  have h₁ : (PositiveNest f p).Finite := hs.subset (fun _ h => h.1.1)
  have h₂ : (PositiveNest f q).Finite := hs.subset (fun _ h => h.1.1)
  refine ⟨h₁,h₂,?_⟩
  rcases before hne hp hq with h|h
  · exact ⟨_,(Set.ncard_pos h₂).mpr hq,Or.inr ⟨rfl,unique_size h⟩⟩
  · exact ⟨_,(Set.ncard_pos h₁).mpr hp,Or.inl ⟨rfl,unique_size h⟩⟩

end Coverage
end PositiveCycles
