/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.SignChange.Persistence
public import PositiveCycles.SignChange.Directions

/-! # The singleton in a pair of unequal nests has a sign-changing displacement -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace SignChange

variable {f : Field} {p q : Point} {C U : Orbit}

theorem endpoints_opposite (hne : p ≠ q) (hp : ¬(Nest f p).Subsingleton) (hc : C ∈ Nest f q)
    (W : ReturnWindow f C q U) : W.D f (-W.r) * W.D f W.r < 0 := by
  obtain ⟨D,hD,_⟩ := Set.not_subsingleton_iff.mp hp
  have hi := directions hne (show Occupied f p from ⟨D,hD⟩) (show Occupied f q from ⟨C,hc⟩)
  have hn := no_second_split Coverage.unrestricted return_theory hne hi hp hc
  rcases lt_or_gt_of_ne W.endpoints.1 with ha|ha <;>
    rcases lt_or_gt_of_ne W.endpoints.2 with hb|hb
  · exact (hn true (W.left_negative ha hb)).elim
  · exact mul_neg_of_neg_of_pos ha hb
  · exact mul_neg_of_pos_of_neg ha hb
  · exact (hn false (W.left_positive ha hb)).elim

theorem singleton (hne : p ≠ q) (hp : ¬(Nest f p).Subsingleton) (hc : C ∈ Nest f q)
    {W : ReturnWindow f C q U} (hw : Controlled W) :
    (Nest f q).Subsingleton ∧ W.D f (-W.r) * W.D f W.r < 0 ∧ Changes (W.D f) 0 := by
  have he := endpoints_opposite hne hp hc W
  obtain ⟨s,hs,hz⟩ := between (neg_lt_self W.positive) W.returns.self_of_nhds.1 he
  have hzero := (hw.1 s (Ioo_subset_Icc_self hs)).mp hz.1.1
  exact ⟨(plane_bound f p q hne).resolve_left hp,he,hzero ▸ hz⟩

end SignChange
end PositiveCycles
