/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.OrbitFacts
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! # A periodic function cannot cross a level only upwards -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Slices

variable {f : Field} {C : Orbit} {γ : ℝ → Point} {T : ℝ} {p q : Point}

variable {u v : ℝ → ℝ} {x a : ℝ}

def Up (u : ℝ → ℝ) (x : ℝ) : Prop :=
  (∀ᶠ y in 𝓝[<] x, u y < 0) ∧ ∀ᶠ y in 𝓝[>] x, 0 < u y

theorem up_of_pos (hu : HasDerivAt u a x) (hx : u x = 0) (ha : 0 < a) : Up u x := by
  have hs := hu.tendsto_slope.eventually (lt_mem_nhds ha)
  constructor
  · filter_upwards [hs.filter_mono (nhdsLT_le_nhdsNE x), self_mem_nhdsWithin]
      with y hy (hyx : y < x)
    rw [slope_def_field, hx, sub_zero, div_pos_iff] at hy
    exact (hy.resolve_left fun h => (sub_neg.mpr hyx).not_gt h.2).1
  · filter_upwards [hs.filter_mono (nhdsGT_le_nhdsNE x), self_mem_nhdsWithin]
      with y hy (hxy : x < y)
    rw [slope_def_field, hx, sub_zero, div_pos_iff] at hy
    exact (hy.resolve_right fun h => (sub_pos.mpr hxy).not_gt h.2).1

theorem Up.transfer (h : Up u x) (he : ∀ᶠ t in 𝓝 x,
    (u t < 0 → v t < 0) ∧ (0 < u t → 0 < v t)) : Up v x :=
  ⟨(h.1.and (he.filter_mono nhdsWithin_le_nhds)).mono fun _ ht => ht.2.1 ht.1,
   (h.2.and (he.filter_mono nhdsWithin_le_nhds)).mono fun _ ht => ht.2.2 ht.1⟩

theorem no_up (hu : Continuous u) (per : Function.Periodic u T) (hp : 0 < T)
    (hx : u x = 0) (h : ∀ t, u t = 0 → Up u t) : False := by
  have hx' : u (x+T) = 0 := (per x).trans hx
  obtain ⟨b, hb, hbx⟩ := ((h _ hx').1.and
    ((eventually_gt_nhds (show x < x+T by linarith)).filter_mono nhdsWithin_le_nhds)).exists
  have hs : IsClosed ({t | 0 ≤ u t} ∩ Icc x b) :=
    (isClosed_le continuous_const hu).inter isClosed_Icc
  have hmem : b ∈ {t | 0 ≤ u t} := by
    refine hs.mem_of_ge_of_forall_exists_gt hx.ge hbx.le ?_
    rintro t ⟨(ht : 0 ≤ u t), _, htb⟩
    have hpos : ∀ᶠ y in 𝓝[>] t, 0 < u y := by
      rcases ht.eq_or_lt with he | hlt
      · exact (h t he.symm).2
      · exact (hu.continuousAt.eventually (lt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds
    obtain ⟨y, hy, hty, hyb⟩ := (hpos.and (eventually_mem_nhdsWithin.and
      ((eventually_lt_nhds htb).filter_mono nhdsWithin_le_nhds))).exists
    exact ⟨y, hy.le, hty, hyb.le⟩
  exact hb.not_ge hmem

theorem both_signs (hu : Continuous u) (per : Function.Periodic u T) (hp : 0 < T)
    (hx : u x = 0) (hd : ∀ t, HasDerivAt u (v t) t)
    (hne : ∀ t, u t = 0 → v t ≠ 0) :
    (∃ t, u t = 0 ∧ v t < 0) ∧ ∃ t, u t = 0 ∧ 0 < v t := by
  constructor
  · by_contra! hn
    exact no_up hu per hp hx fun t ht =>
      up_of_pos (hd t) ht ((hn t ht).lt_of_ne (hne t ht).symm)
  · by_contra! hn
    refine no_up (u := fun t => -u t) hu.neg (fun t => congrArg Neg.neg (per t))
      hp (by rw [hx, neg_zero] : -u x = 0) ?_
    intro t ht
    have he := neg_eq_zero.mp ht
    exact up_of_pos (hd t).neg ht (neg_pos.mpr ((hn t he).lt_of_ne (hne t he)))

end Slices
end PositiveCycles
