/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Ray
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # Transporting nested height graphs to compact radial intervals -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

open Cherkas

variable {f : Field} {a e M l h L H : ℝ} {x X : ℝ → ℝ}

def radius (a e : ℝ) (x : ℝ → ℝ) := fun y => distance a e (x y)

theorem radius_cont (g : Graph f a l h x) : ContinuousOn (radius a e x) (Icc l h) :=
  (g.cont.sub continuousOn_const).div_const _

theorem radius_pos (hp : ∀ y ∈ Ioo l h, 0 < e*(x y-a)) :
    ∀ y ∈ Ioo l h, 0 < radius a e x y := by
  intro y hy
  exact div_pos_iff.mpr (mul_pos_iff.mp ((mul_comm _ _).trans_gt (hp y hy)))

theorem enclose (d : Aim f a) (g : Graph f a l h x) (he : e ≠ 0)
    (hp : ∀ y ∈ Ioo l h, 0 < e*(x y-a)) :
    ∃ M, Ray f a e M ∧ ∀ y ∈ Icc l h, radius a e x y ≤ M := by
  have hu : primitive f a ∈ Ioo l h := ⟨g.low,g.high⟩
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_,Ioo_subset_Icc_self hu⟩
    (radius_cont (e := e) g)
  refine ⟨_,⟨d,he,(radius_pos hp _ hu).trans_le (hm (Ioo_subset_Icc_self hu)),?_⟩,fun _ hy => hm hy⟩
  have h₁ := g.side t ht
  change 0 < a * atRadius a e (distance a e (x t))
  rwa [at_distance he]

theorem lift_leg (d : Ray f a e M) (g : Graph f a l h x)
    (hp : ∀ y ∈ Ioo l h, 0 < e*(x y-a))
    (hb : ∀ y ∈ Icc l h, radius a e x y ≤ M) :
    Leg d.wing l h (radius a e x) := by
  refine ⟨by simpa using g.low,by simpa using g.high,radius_cont g,
    by simp [radius,distance,g.start],by simp [radius,distance,g.finish],
    fun y hy => ⟨radius_pos hp y hy,hb y (Ioo_subset_Icc_self hy)⟩,?_⟩
  intro y hy
  convert! ((g.slope y hy).sub_const a).div_const e using 1
  change -(y + -primitive f a + (primitive f a - primitive f
    (atRadius a e (distance a e (x y))))) /
    (e * force f (atRadius a e (distance a e (x y)))) = _
  rw [at_distance d.ne]
  ring

theorem lift_layers (d : Aim f a) (he : e ≠ 0)
    (g : Graph f a l h x) (G : Graph f a L H X)
    (hl : L < l) (hh : h < H)
    (hp : ∀ y ∈ Ioo l h, 0 < e*(x y-a)) (hP : ∀ y ∈ Ioo L H, 0 < e*(X y-a))
    (ho : ∀ y ∈ Icc l h, 0 < e*(X y-x y)) :
    ∃ M, ∃ r : Ray f a e M, Layers r.wing l h L H (radius a e x) (radius a e X) := by
  obtain ⟨b,r,hb⟩ := enclose d G he hP
  have hlt (y : ℝ) (hy : y ∈ Icc l h) : radius a e x y < radius a e X y := by
    have hv := div_pos_iff.mpr (mul_pos_iff.mp ((mul_comm _ _).trans_gt (ho y hy)))
    apply sub_pos.mp
    unfold radius distance
    rwa [← sub_div,sub_sub_sub_cancel_right]
  exact ⟨b,r,lift_leg r g hp (fun y hy => (hlt y hy).le.trans
    (hb _ (Icc_subset_Icc hl.le hh.le hy))),lift_leg r G hP hb,hl,hh,hlt⟩

end Comparison
end PositiveCycles
