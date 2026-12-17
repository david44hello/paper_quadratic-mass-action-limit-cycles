/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Forward
public import PositiveCycles.Turns

/-! # The two graphs both extend beyond the cut -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

variable {C lo hi β l h r s t u v : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}
variable {m n b σ : ℝ} {y w : ℝ → ℝ}
variable {B T : ℝ} {X Y Z : ℝ → ℝ}
variable {i j I J : ℝ} {d : Cut L R lo hi β u T}

/-- Maximal radii i and j reached by the two graphs of one oval. -/
structure Reach {C : ℝ} {L R : Wing C} {lo hi β u T : ℝ}
    (_d : Cut L R lo hi β u T) (i j : ℝ) : Prop where
  left : i ∈ Ioc 0 L.M
  right : j ∈ Ioc u R.M
  beforeL : T < L.A i
  beforeR : T < R.A j

namespace Cut
variable (c : Cut L R lo hi β u T)
include c

theorem past (ht : t ∈ Icc 0 R.M) (hp : 0 < R.A t) : u < t := by
  have hn := ht.1.lt_of_ne (by rintro rfl; exact hp.ne' R.atA)
  have hβ := lt_of_not_ge (fun h => hp.not_ge (c.facing.dip ⟨hn,ht.2⟩ h).le)
  exact (c.facing.right_strict.lt_iff_lt ⟨c.after.le,c.u_max⟩ ⟨hβ.le,ht.2⟩).mp
    (c.right.zero.trans_lt hp)

theorem reaches (p : Turn L l h x m) (q : Turn R l h z n)
    (ht : t ∈ Ioo l h) (hl : T < L.A (x t)) (hr : T < R.A (z t)) :
    Reach c (x m) (z n) := by
  have he := Ioo_subset_Icc_self ht
  have hy := q.leg.maps he
  have hh := c.past hy (c.first.1.trans hr)
  have hu := hh.trans_le (q.max he)
  exact ⟨p.extent,⟨hu,q.extent.2⟩,
    hl.trans_le (c.left.strict.monotoneOn (p.leg.maps he)
      (Ioc_subset_Icc_self p.extent) (p.max he)),
    hr.trans_le (c.right.strict.monotoneOn ⟨hh.le,hy.2⟩ ⟨hu.le,q.extent.2⟩ (q.max he))⟩

theorem k_le (ht : T ≤ t) (hL : t ≤ L.A L.M) (hR : t ≤ R.A R.M) :
    c.right.k t ≤ c.left.k t := by
  rcases ht.eq_or_lt with rfl|h
  · exact c.same.ge
  · exact (c.after_lt h hL hR).le

end Cut

namespace Reach

variable (hij : Reach d i j)
include hij

theorem rise (hi' : I ∈ Ioc 0 L.M) (hj' : J ∈ Ioc 0 R.M)
    (h₁ : i < I) (h₂ : j < J) : L.A i < L.A I ∧ R.A j < R.A J :=
  ⟨d.left.strict (Ioc_subset_Icc_self hij.left) (Ioc_subset_Icc_self hi') h₁,
    d.right.strict (Ioc_subset_Icc_self hij.right) ⟨hij.right.1.le.trans h₂.le,hj'.2⟩ h₂⟩

theorem larger (hi' : I ∈ Ioc 0 L.M) (hj' : J ∈ Ioc 0 R.M)
    (h₁ : i < I) (h₂ : j < J) : Reach d I J := by
  obtain ⟨ha,hb⟩ := hij.rise hi' hj' h₁ h₂
  exact ⟨hi',⟨hij.right.1.trans h₂,hj'.2⟩,hij.beforeL.trans ha,hij.beforeR.trans hb⟩

theorem initial (hz : Motion R j σ z)
    (he : x 0 = z 0) : z u < x 0 := by
  rw [he]
  exact hz.order _ (left_mem_Icc.mpr hz.extent.1.le) _ ⟨d.u_pos.le,hij.right.1.le⟩
    d.u_pos (R.atA.trans d.right.zero.symm)

theorem speed_le (hx : Motion L i σ x) (hz : Motion R j σ z)
    (he : x 0 = z 0) (ht : t ∈ Icc 0 T) : z (d.right.inv t) ≤ x (d.left.inv t) := by
  have hL := d.left.branch hx hij.left.1.le le_rfl (d.first.1.trans hij.beforeL)
  have hR := d.right.branch hz hij.right.1.le le_rfl (d.second.1.trans hij.beforeR)
  exact d.speeds hL hR hij.beforeL hij.beforeR
    (by rw [Function.comp_apply,Function.comp_apply,d.left.start,d.right.start]
        exact hij.initial hz he) ht

end Reach

end Comparison
end PositiveCycles
