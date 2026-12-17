/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lienard.Side
import Mathlib.Topology.Order.IntermediateValue

/-! # A compact arc as a graph over its heights -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard.Pairing

open Real

variable {L : Side}

def lo (f : Arc L) := f.z f.a
def hi (f : Arc L) := f.z f.b
def levels (f : Arc L) := Icc (lo f) (hi f)
def times (f : Arc L) := Icc f.a f.b
def atLevel (f : Arc L) (y : ℝ) := Function.invFunOn f.z (times f) y
def width (f : Arc L) (y : ℝ) := f.x (atLevel f y)

variable (f : Arc L) {t y : ℝ}

theorem lo_neg : lo f < 0 := f.bottom
theorem hi_pos : 0 < hi f := f.top
theorem span : lo f < hi f := (lo_neg f).trans (hi_pos f)

theorem levels_eq : levels f = f.z '' times f := by
  refine subset_antisymm (intermediate_value_Icc f.length.le f.cz.continuousOn) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨f.increasing.monotoneOn (left_mem_Icc.mpr f.length.le) ht ht.1,
    f.increasing.monotoneOn ht (right_mem_Icc.mpr f.length.le) ht.2⟩

theorem atLevel_spec (hy : y ∈ levels f) : atLevel f y ∈ times f ∧ f.z (atLevel f y) = y := by
  rw [levels_eq] at hy
  exact ⟨Function.invFunOn_mem hy,Function.invFunOn_eq hy⟩

theorem read_width (ht : t ∈ times f) : width f (f.z t) = f.x t :=
  congrArg f.x (f.increasing.injOn.leftInvOn_invFunOn ht)

theorem width_low : width f (lo f) = 0 :=
  (read_width f (left_mem_Icc.mpr f.length.le)).trans f.start

theorem width_high : width f (hi f) = 0 :=
  (read_width f (right_mem_Icc.mpr f.length.le)).trans f.finish

theorem atLevel_inside (hy : y ∈ Ioo (lo f) (hi f)) : atLevel f y ∈ Ioo f.a f.b := by
  obtain ⟨ht,he⟩ := atLevel_spec f (Ioo_subset_Icc_self hy)
  exact ⟨(f.increasing.lt_iff_lt (left_mem_Icc.mpr f.length.le) ht).mp (hy.1.trans_eq he.symm),
    (f.increasing.lt_iff_lt ht (right_mem_Icc.mpr f.length.le)).mp (he.trans_lt hy.2)⟩

theorem width_pos (hy : y ∈ Ioo (lo f) (hi f)) : 0 < width f y :=
  (f.strip _ (atLevel_inside f hy)).1

theorem width_cont : ContinuousOn (width f) (levels f) := by
  rw [continuousOn_iff_isClosed]
  intro S hs
  have hk : IsCompact (times f ∩ f.x ⁻¹' S) := isCompact_Icc.inter_right (hs.preimage f.cx)
  refine ⟨_,(hk.image f.cz).isClosed,?_⟩
  ext y
  constructor
  · rintro ⟨hy,hy'⟩
    obtain ⟨ht,he⟩ := atLevel_spec f hy'
    exact ⟨⟨_,⟨ht,hy⟩,he⟩,hy'⟩
  · rintro ⟨⟨t,⟨ht,hx⟩,rfl⟩,hy⟩
    exact ⟨show width f (f.z t) ∈ S by rw [read_width f ht]; exact hx,hy⟩

end Lienard.Pairing
end PositiveCycles
