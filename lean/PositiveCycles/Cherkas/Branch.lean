/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Extremes
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Inverting height on a single ascending leg -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

structure Branch (f : Field) (a s : ℝ) (C : Orbit) (l h : ℝ) (x : ℝ → ℝ) : Prop
    extends Graph f a l h x where
  width : ∀ y ∈ Ioo l h, 0 < s*(a-x y)
  path : ∀ y ∈ Icc l h, point f (x y) y ∈ C

variable {f : Field} {a s u v : ℝ} {C : Orbit}

theorem inverse_cont {y : ℝ → ℝ} (hc : Continuous y) (hm : StrictMonoOn y (Icc u v))
    (huv : u < v) :
    ContinuousOn (Function.invFunOn y (Icc u v)) (Icc (y u) (y v)) := by
  rw [continuousOn_iff_isClosed]
  intro S hs
  have hk : IsCompact (Icc u v ∩ S) := isCompact_Icc.inter_right hs
  refine ⟨_,(hk.image hc).isClosed,?_⟩
  ext t
  constructor
  · rintro ⟨ht,h'⟩
    have hy := intermediate_value_Icc huv.le hc.continuousOn h'
    exact ⟨⟨_,⟨Function.invFunOn_mem hy,ht⟩,Function.invFunOn_eq hy⟩,h'⟩
  · rintro ⟨⟨b,⟨hb,hb'⟩,rfl⟩,ht⟩
    refine ⟨?_,ht⟩
    change Function.invFunOn y (Icc u v) (y b) ∈ S
    rwa [hm.injOn.leftInvOn_invFunOn hb]

namespace Loop

variable (g : Loop f a s C)

theorem branch (huv : u < v) (hu : g.x u = a) (hv : g.x v = a)
    (hl : g.y u < primitive f a) (hh : primitive f a < g.y v)
    (hp : ∀ t ∈ Ioo u v, 0 < g.width t) :
    ∃ x, Branch f a s C (g.y u) (g.y v) x := by
  let τ := Function.invFunOn g.y (Icc u v)
  have hm := g.mono hp
  have hc : ContinuousOn τ (Icc (g.y u) (g.y v)) := inverse_cont g.cy hm huv
  have spec (y) (hy : y ∈ Icc (g.y u) (g.y v)) : τ y ∈ Icc u v ∧ g.y (τ y) = y := by
    have h := intermediate_value_Icc huv.le g.cy.continuousOn hy
    exact ⟨Function.invFunOn_mem h,Function.invFunOn_eq h⟩
  have inner (y) (hy : y ∈ Ioo (g.y u) (g.y v)) : τ y ∈ Ioo u v := by
    obtain ⟨ht,he⟩ := spec y (Ioo_subset_Icc_self hy)
    exact ⟨(hm.lt_iff_lt (left_mem_Icc.mpr huv.le) ht).mp (hy.1.trans_eq he.symm),
      (hm.lt_iff_lt ht (right_mem_Icc.mpr huv.le)).mp (he.trans_lt hy.2)⟩
  refine ⟨g.x ∘ τ,⟨⟨hl,hh,g.cx.comp_continuousOn hc,?_,?_,fun y _ => g.side _,?_⟩,
    fun y hy => hp _ (inner y hy),?_⟩⟩
  · exact (congrArg g.x (hm.injOn.leftInvOn_invFunOn (left_mem_Icc.mpr huv.le))).trans hu
  · exact (congrArg g.x (hm.injOn.leftInvOn_invFunOn (right_mem_Icc.mpr huv.le))).trans hv
  · intro y hy
    have hn := g.rising (hp _ (inner y hy))
    have hmem := Icc_mem_nhds hy.1 hy.2
    have hi := (g.dy (τ y)).of_local_left_inverse (hc.continuousAt hmem) hn.ne'
      (eventually_of_mem hmem fun b hb => (spec b hb).2)
    have hs := g.signed
    have hf := right_ne_zero_of_mul hn.ne'
    convert (g.dx (τ y)).comp y hi using 1
    rw [(spec y (Ioo_subset_Icc_self hy)).2]
    simp only [Function.comp_apply]
    field_simp
    ring
  · intro y hy
    have h := g.onCurve (τ y)
    rwa [(spec y hy).2] at h

end Loop

end Cherkas
end PositiveCycles
