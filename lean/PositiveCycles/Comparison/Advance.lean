/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Reach
import Mathlib.Tactic.Linarith

/-! # Strict half-square gap inequalities at the common cut -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

open Real
open Turns (half)
variable {C lo hi β l h r s t u v : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}
variable {m n b σ : ℝ} {y w : ℝ → ℝ}
variable {B T : ℝ} {X Y Z : ℝ → ℝ}
variable {i j I J : ℝ} {d : Cut L R lo hi β u T}

theorem Climb.before (p : Climb W u) (hb : b ∈ Icc u W.M) (hm : T < W.A b)
    (ht : t ∈ Icc 0 T) : p.inv t ∈ Ico 0 b :=
  ⟨(p.inverse_le hb ⟨ht.1,ht.2.trans hm.le⟩).1,p.inverse_lt hb ⟨ht.1,ht.2.trans_lt hm⟩⟩

theorem Spread.cgrowth (g : Spread W b B σ x X) (p : Climb W u)
    (hu : u ≤ b) (hm : T < W.A b) :
    ContinuousOn (growth σ x X ∘ p.inv) (Icc 0 T) := by
  have hb : b ∈ Icc u W.M := ⟨hu,g.inner.extent.2⟩
  exact g.continuous.comp (p.back.cont.mono (Icc_subset_Icc_right (hm.le.trans (p.lift hb).2)))
    (fun _ ht => p.before hb hm ht)

theorem Spread.dgrowth (g : Spread W b B σ x X) (p : Climb W u)
    (hu : u ≤ b) (hm : T < W.A b) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (growth σ x X ∘ p.inv) (2/(X (p.inv t)+x (p.inv t))) t := by
  have hb : b ∈ Icc u W.M := ⟨hu,g.inner.extent.2⟩
  have hi : t ∈ Ioo 0 (W.A W.M) := ⟨ht.1,(ht.2.trans hm).trans_le (p.lift hb).2⟩
  exact g.along_level p.back hi ⟨(p.inside ⟨hi.1,hi.2.le⟩).1,
    (p.before hb hm (Ioo_subset_Icc_self ht)).2⟩
    (p.pos _ (p.back.into (Ioo_subset_Icc_self hi))).ne'

namespace Reach
variable (hij : Reach d i j)
include hij

theorem advance (hx : Spread L i I σ x X) (hz : Spread R j J σ z Z)
    (he : x 0 = z 0) (hE : X 0 = Z 0) :
    growth σ x X (d.left.inv T) < growth σ z Z (d.right.inv T) := by
  have ho := hij.larger hx.outer.extent hz.outer.extent hx.longer hz.longer
  let F := fun s => growth σ z Z (d.right.inv s) - growth σ x X (d.left.inv s)
  have hc : ContinuousOn F (Icc 0 T) :=
    (hz.cgrowth d.right hij.right.1.le hij.beforeR).sub
      (hx.cgrowth d.left hij.left.1.le hij.beforeL)
  have hh : MonotoneOn F (Icc 0 T) := by
    apply Turns.inc hc
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hR := d.right.before (Ioc_subset_Icc_self hij.right) hij.beforeR ht'
    have hs := add_le_add (ho.speed_le hx.outer hz.outer hE ht') (hij.speed_le hx.inner hz.inner he ht')
    refine ⟨_,?_,(hz.dgrowth d.right hij.right.1.le hij.beforeR ht).sub
      (hx.dgrowth d.left hij.left.1.le hij.beforeL ht)⟩
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_left (by norm_num) (hz.sum hR) hs
  have h₀ : 0 < F 0 := by
    have hb : growth σ x X 0 = growth σ z Z 0 := by simp only [growth,half,he,hE]
    unfold F
    rw [d.left.start,d.right.start,hb]
    exact sub_pos.mpr (d.dip_growth hz hij.right.1)
  exact sub_pos.mp (h₀.trans_le (hh (left_mem_Icc.mpr d.first.1.le)
    (right_mem_Icc.mpr d.first.1.le) d.first.1.le))

theorem upper_gap (hx : Spread L i I 1 x X) (hz : Spread R j J 1 z Z)
    (he : x 0 = z 0) (hE : X 0 = Z 0) :
    half (X ∘ d.left.inv) T - half (x ∘ d.left.inv) T <
      half (Z ∘ d.right.inv) T - half (z ∘ d.right.inv) T := by
  have hl := d.left.before (Ioc_subset_Icc_self hij.left) hij.beforeL (right_mem_Icc.mpr d.first.1.le)
  have hr := d.right.before (Ioc_subset_Icc_self hij.right) hij.beforeR (right_mem_Icc.mpr d.first.1.le)
  have h := hij.advance hx hz he hE
  rw [growth,growth,one_mul,one_mul] at h
  exact (Real.log_lt_log_iff (hx.gap hl) (hz.gap hr)).mp h

theorem lower_gap (hx : Spread L i I (-1) x X) (hz : Spread R j J (-1) z Z)
    (he : x 0 = z 0) (hE : X 0 = Z 0) :
    half (Z ∘ d.right.inv) T - half (z ∘ d.right.inv) T <
      half (X ∘ d.left.inv) T - half (x ∘ d.left.inv) T := by
  have hl := d.left.before (Ioc_subset_Icc_self hij.left) hij.beforeL (right_mem_Icc.mpr d.first.1.le)
  have hr := d.right.before (Ioc_subset_Icc_self hij.right) hij.beforeR (right_mem_Icc.mpr d.first.1.le)
  have h := hij.advance hx hz he hE
  rw [growth,growth,neg_one_mul,neg_one_mul,neg_lt_neg_iff] at h
  exact (Real.log_lt_log_iff (hz.gap hr) (hx.gap hl)).mp h

end Reach

end Comparison
end PositiveCycles
