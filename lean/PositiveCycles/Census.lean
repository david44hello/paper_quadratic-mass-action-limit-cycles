/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Partition
public import PositiveCycles.Census.Totals
public import PositiveCycles.ExampleLinks.Sources
public import PositiveCycles.Examples.Focus
public import PositiveCycles.Examples.Eliminate
public import PositiveCycles.Examples.ReactionCount

/-! # Dynamic classes of four-reaction networks and their positive equilibria -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

attribute [local irreducible] catalogue total

/-- The classification in Banaji, Boros and Hofbauer, Lemma 21,
Theorem 22 and Remark 23(f–h), at the scope of the reaction bound.
The partition uses the possible singularities over all positive rates.
The sign conclusions concern a single fixed choice of rates. -/
theorem checked : Checked :=
  checked_of_total (congrArg Block.d evaluated)

theorem lengths :
    (bucket .flat catalogue).length = 33 ∧ (bucket .single catalogue).length = 5030 ∧
      (bucket .mixed catalogue).length = 834 := by
  have h := (buckets catalogue).symm.trans (tally_eq.trans evaluated)
  exact ⟨congrArg Block.a h,congrArg Block.b h,congrArg Block.c h⟩

theorem exceptional : {c ∈ Population | ¬ Regular c}.ncard = 33 :=
  (bucket_eq (l := .flat) checked (by decide)).trans lengths.1

theorem nonsingular : {c ∈ Population | Regular c ∧ ¬ Singular c}.ncard = 5030 :=
  (bucket_eq (l := .single) checked (by decide)).trans lengths.2.1

theorem mixed : {c ∈ Population | Regular c ∧ Singular c}.ncard = 834 :=
  (bucket_eq (l := .mixed) checked (by decide)).trans lengths.2.2

theorem regular : {c ∈ Population | Regular c}.ncard = 5864 := by
  let A := {c ∈ Population | Regular c ∧ ¬ Singular c}
  let B := {c ∈ Population | Regular c ∧ Singular c}
  have hu : {c ∈ Population | Regular c} = A ∪ B := by
    ext c
    constructor
    · rintro ⟨hc,hr⟩
      exact (Classical.em (Singular c)).elim (fun h => Or.inr ⟨hc,hr,h⟩) (fun h => Or.inl ⟨hc,hr,h⟩)
    · exact fun (h : c ∈ A ∨ c ∈ B) => h.elim (fun a => ⟨a.1,a.2.1⟩) (fun b => ⟨b.1,b.2.1⟩)
  have hd : Disjoint A B := disjoint_left.mpr fun _ ha hb => ha.2.2 hb.2.2
  rw [hu,ncard_union_eq hd (finite.subset (fun _ ha => ha.1)) (finite.subset (fun _ hb => hb.1))]
  exact congrArg₂ Nat.add nonsingular mixed

theorem count : Population.ncard = 5897 := by
  let A := {c ∈ Population | ¬ Regular c}
  let B := {c ∈ Population | Regular c}
  have hu : Population = A ∪ B := by
    ext c
    constructor
    · intro hc
      exact (Classical.em (Regular c)).elim (fun h => Or.inr ⟨hc,h⟩) (fun h => Or.inl ⟨hc,h⟩)
    · exact fun (h : c ∈ A ∨ c ∈ B) => h.elim (fun a => a.1) (fun b => b.1)
  have hd : Disjoint A B := disjoint_left.mpr fun _ ha hb => ha.2 hb.2
  rw [hu,ncard_union_eq hd (finite.subset (fun _ ha => ha.1)) (finite.subset (fun _ hb => hb.1))]
  exact congrArg₂ Nat.add exceptional regular

variable {c : Set (Set Field)} {f : Field} {z w : Point}

theorem opposite (hc : c ∈ Population) (hr : Regular c) (hs : Singular c)
    (hf : f ∈ Fields c) (hz : PosEq f z) (hw : PosEq f w) (hne : z ≠ w) :
    f.det z * f.det w < 0 := by
  obtain ⟨v,hv,he,rfl⟩ := entry_type checked hc (l := .mixed) ⟨hr,hs⟩
  have h := (mem_catalogue.mp hv).result
    (selected_of (v := v) (by rw [he]; decide)) (checked v hv)
  change Result (raw v) (label v) at h
  rw [he] at h
  exact h.2.2.2 hf hz hw hne

/-- The determinant obstruction used for disjoint interiors. -/
theorem excludes (hc : c ∈ Population) (hf : f ∈ Fields c) (hz : PosEq f z) (hw : PosEq f w)
    (hp : 0 < f.det z) (hq : 0 < f.det w) : z = w := by
  have hr : Regular c := ⟨f,hf,z,hz,hp.ne'⟩
  by_cases hs : Singular c
  · by_contra hne
    exact (mul_pos hp hq).not_ge (opposite hc hr hs hf hz hw hne).le
  exact single hc hr hs hf hz hw

open Examples

/-- Applying the classification to two occupied, disjoint interiors. -/
theorem via_census (N : Network) (ha : Admissible N) (hb : SmallProducts N)
    (hd : DistinctSteps N) (hc : SeparatedCycles (massAction N)) : 5 ≤ N.length := by
  obtain ⟨S,T,_,hs,ht,hdis⟩ := hc
  obtain ⟨z,hz⟩ := enclosed hs.1.1
  obtain ⟨w,hw⟩ := enclosed ht.1.1
  have hp := hz.2.positive hs.2
  have hq := hw.2.positive ht.2
  have hn : z ≠ w := by
    rintro rfl
    exact disjoint_left.mp hdis hz.2 hw.2
  have hu := focus_det_pos (enclosed_focus hs.1.1 hz)
  have hv := focus_det_pos (enclosed_focus ht.1.1 hw)
  have h₁ := ExampleLinks.four_sources ha hp hq hn hz.1 hw.1 hu.ne'
  let L := N.map (fun a => (a.i,a.j))
  have h₂ : L.length = N.length := List.length_map _
  have h₃ : L.toFinset.card ≤ L.length := List.toFinset_card_le L
  change 4 ≤ L.toFinset.card at h₁
  by_contra! h
  have h₄ : L.Nodup :=
    (Multiset.toFinset_card_eq_card_iff_nodup (m := ⟦L⟧)).mp
      (show L.toFinset.card = L.length by omega)
  obtain ⟨d,hd',he⟩ := represents_iff.mp (show Networks N from ⟨ha,hb,hd,by omega,h₄⟩)
  have hr := (rank_iff he).mpr (ExampleLinks.rank_two ha hs.1.1)
  have hk := (kernel_iff he).mpr ⟨_,ExampleLinks.positive_kernel ha hp hz.1⟩
  have hy : Class d ∈ Population := ⟨d,⟨hd',hr,hk⟩,rfl⟩
  exact hn (excludes hy (fields_iff.mpr (.inl (member he))) ⟨hp,hz.1⟩ ⟨hq,hw.1⟩ hu hv)

end Census
end PositiveCycles
