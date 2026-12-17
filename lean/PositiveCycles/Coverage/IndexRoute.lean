/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.ThreeRings
public import PositiveCycles.Coverage.Picture

/-! # Distribution by the triangle index and one fixed rotation

The unrestricted comparison gives a sign change in the second nest.
If necessary a small output rotation splits a semistable image in the
first nest. Fix that angle and the three new annuli before applying
the rotated approximating sequence. The four-equilibrium theorem then
excludes the resulting configuration.

This proof uses the independent plane comparison and the index argument.
It complements the direct proof based on an approximation retaining the
two original equilibria.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

variable {f : Field} {p q : Point} {C D E : Orbit}

theorem sequence_exclusion (hpq : p ≠ q) (hc : C ∈ Nest f p) (hd : D ∈ Nest f p)
    (hcd : C ≠ D) (he : E ∈ Nest f q) {g : ℕ → Field}
    (hg : Tendsto g atTop (𝓝 f)) (h4 : ∀ᶠ j in atTop, FourSimple (g j)) : False := by
  obtain ⟨θ,_,A,B,F,h,hA,hB,hF⟩ := stabilize hpq hc hd hcd he (ε := 1) one_pos
  obtain ⟨_,_,_,_,_,_,_,_,_,hu⟩ := three_bands h hA hB hF
  obtain ⟨ht,hs⟩ := rotated_approximation θ hg h4
  obtain ⟨j,hj,A',B',F',_,_,_,hj'⟩ := (hs.and (ht.eventually hu)).exists
  exact impossible_four hj' hj.1

theorem index_one (hf : Faces f) (hpq : p ≠ q)
    (hp : (PositiveNest f p).Nonempty) (hq : (PositiveNest f q).Nonempty) :
    ∃! C, C ∈ PositiveNest f p := by
  obtain ⟨C,hc⟩ := hp
  obtain ⟨E,he⟩ := hq
  have hc' := subset_nest hc
  have he' := subset_nest he
  have hdis := (separate_iff hc' he').mpr hpq
  obtain ⟨_,g,_,hg,_,hh⟩ := picture_sequence hf hc.1 he.1 hdis
  refine ⟨C,hc,?_⟩
  intro D hd
  by_contra hn
  exact sequence_exclusion hpq (subset_nest hd) hc' hn he' hg (hh.mono (fun _ h => h.1))

theorem index_distribution (hf : Faces f) : OneEach f := by
  intro p q hpq hp hq
  exact ⟨index_one hf hpq hp hq,index_one hf hpq.symm hq hp⟩

end Coverage
end PositiveCycles
