/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Ratios

/-! # Inverting the increasing part of a radial primitive -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

open Lienard
variable {C lo hi β l h r s t u v : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}

/-- The part with A ≥ 0 after the minimum. -/
structure Climb {C : ℝ} (W : Wing C) (u : ℝ) : Prop where
  base : u ∈ Icc 0 W.M
  zero : W.A u = 0
  strict : StrictMonoOn W.A (Icc u W.M)
  pos : ∀ r ∈ Icc u W.M, 0 < W.D r

namespace Climb

variable (d : Climb W u)
include d

theorem end_nonneg : 0 ≤ W.A W.M :=
  d.zero ▸ d.strict.monotoneOn (left_mem_Icc.mpr d.base.2) (right_mem_Icc.mpr d.base.2) d.base.2

theorem sub : Icc u W.M ⊆ Icc 0 W.M := Icc_subset_Icc_left d.base.1

theorem lift (hr : r ∈ Icc u W.M) : W.A r ∈ Icc 0 (W.A W.M) :=
  ⟨d.zero.symm.trans_le (d.strict.monotoneOn (left_mem_Icc.mpr d.base.2) hr hr.1),
    d.strict.monotoneOn hr (right_mem_Icc.mpr d.base.2) hr.2⟩

theorem exists_inverse : ∃ g, Sync 0 (W.A W.M) u W.M id W.A g := by
  refine sync_exists continuousOn_id (W.cA.mono d.sub) d.strict.injOn ?_
  intro t ht
  exact intermediate_value_Icc d.base.2 (W.cA.mono d.sub)
    (show t ∈ Icc (W.A u) (W.A W.M) by rwa [d.zero])

def inv := d.exists_inverse.choose

theorem back : Sync 0 (W.A W.M) u W.M id W.A d.inv := d.exists_inverse.choose_spec

theorem apply (ht : t ∈ Icc 0 (W.A W.M)) : W.A (d.inv t) = t := d.back.eq t ht

theorem undo (hr : r ∈ Icc u W.M) : d.inv (W.A r) = r :=
  d.strict.injOn (d.back.into (d.lift hr)) hr (d.apply (d.lift hr))

theorem start : d.inv 0 = u := by
  have he := d.undo (left_mem_Icc.mpr d.base.2)
  rwa [d.zero] at he

theorem inc : StrictMonoOn d.inv (Icc 0 (W.A W.M)) := by
  intro s hs t ht h
  apply (d.strict.lt_iff_lt (d.back.into hs) (d.back.into ht)).mp
  rwa [d.apply hs,d.apply ht]

theorem above (ht : t ∈ Ioc 0 (W.A W.M)) : u < d.inv t :=
  d.start.symm.trans_lt (d.inc (left_mem_Icc.mpr d.end_nonneg) (Ioc_subset_Icc_self ht) ht.1)

theorem inside (ht : t ∈ Ioc 0 (W.A W.M)) : d.inv t ∈ Ioc 0 W.M :=
  ⟨d.base.1.trans_lt (d.above ht),(d.back.into (Ioc_subset_Icc_self ht)).2⟩

def k (t : ℝ) := W.k (d.inv t)

theorem continuous : ContinuousOn d.k (Icc 0 (W.A W.M)) := by
  have hc : ContinuousOn W.k (Icc u W.M) :=
    (W.cB.mono d.sub).div (W.cD.mono d.sub) (fun x hx => (d.pos x hx).ne')
  exact hc.comp d.back.cont d.back.into

theorem positive (ht : t ∈ Ioc 0 (W.A W.M)) : 0 < d.k t :=
  W.k_pos (d.inside ht) (d.pos _ (d.back.into (Ioc_subset_Icc_self ht)))

theorem product (ht : t ∈ Ioc 0 (W.A W.M)) : W.Z (d.inv t) * d.k t = C + t := by
  have hi := Ioc_subset_Icc_self ht
  exact (W.k_eq (d.inside ht) (d.pos _ (d.back.into hi))).trans
    (congrArg (C + ·) (d.apply hi))

end Climb

end Comparison
end PositiveCycles
