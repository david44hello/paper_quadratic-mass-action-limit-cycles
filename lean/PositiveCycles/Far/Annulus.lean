/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Far.Inner
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Trimming the region where the angular velocity is small -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Far

open Examples Real

def W (z : Point) := angle z.1 z.2
def S (d e : ℝ) := band d ∩ {z | e ≤ W z}

theorem cW : Continuous W := by unfold W angle P Q; fun_prop
theorem compact_S (d e : ℝ) : IsCompact (S d e) :=
  (compact_band d).inter_right (isClosed_le continuous_const cW)

theorem small_angle {d : ℝ} (hd : 0 < d) :
    ∃ r > (0:ℝ), ∀ z ∈ band d, W z ∈ Ico 0 r → 0 < motion z.1 z.2 := by
  let bad := {z : Point | 0 ≤ W z} ∩ {z : Point | motion z.1 z.2 ≤ 0}
  have hb : IsClosed bad := by
    have hm : Continuous (fun z : Point => motion z.1 z.2) := by
      unfold motion ax ay P Q; fun_prop
    exact (isClosed_le continuous_const cW).inter (isClosed_le hm continuous_const)
  obtain ⟨r,hr,hmin⟩ := ((compact_band d).inter_right hb).exists_forall_le'
    cW.continuousOn (a := 0) (by
      rintro z ⟨⟨hz,he⟩,hw,hv⟩
      exact lt_of_le_of_ne hw fun heq => hv.not_gt (tangent hz.1 (hd.trans_le he) heq.symm))
  exact ⟨r,hr,fun z hz hw => lt_of_not_ge fun h => hw.2.not_ge (hmin z ⟨hz,hw.1,h⟩)⟩

structure Trap where
  d : ℝ
  e : ℝ
  size : d ∈ Ioo 0 (1/4)
  cutoff : e ∈ Ioo 0 (d/24)
  inward : Turn.Inward song.field.eval (S d e)

theorem trapping : Nonempty Trap := by
  obtain ⟨d,hd,hi⟩ := inner_level
  obtain ⟨r,hr,hv⟩ := small_angle hd.1
  obtain ⟨e,he,he'⟩ := exists_between (lt_min hr (div_pos hd.1 (by norm_num : (0:ℝ) < 24)))
  refine ⟨⟨d,e,hd,⟨he,(lt_min_iff.mp he').2⟩,?_⟩⟩
  rintro γ ⟨hg,hg'⟩ hh
  have h := positive_right ((angle_deriv hh).sub_const e) (sub_nonneg.mpr hg') (by
    intro hz
    apply hv _ hg
    rw [show W (γ 0) = e from sub_eq_zero.mp hz]
    exact ⟨he.le,(lt_min_iff.mp he').1⟩)
  filter_upwards [hi γ hg hh,h] with t ht ht'
  exact ⟨ht,sub_nonneg.mp ht'.le⟩

namespace Trap
variable (h : Trap)

def upper := 1 - sqrt h.d

theorem interval : 1/24 < h.upper ∧ h.upper < 1 := by
  have hp := sqrt_pos.mpr h.size.1
  have hu := sq_sqrt h.size.1.le
  unfold upper
  constructor <;> nlinarith [h.size.2]

theorem axis {y : ℝ} (hy : y < 1) : (0,y) ∈ S h.d h.e ↔ y ∈ Icc (1/24) h.upper := by
  have he : E (0,y) = (y-1)^2 := by simp [E,energy]
  have hw : W (0,y) = y*(y-1)^2 := by simp only [W,angle,P,Q]; ring
  have hd : h.d ≤ E (0,y) ↔ y ≤ h.upper := by
    rw [he,show (y-1)^2 = (1-y)^2 by ring]
    unfold upper
    constructor
    · intro hh
      have hh' : sqrt h.d ≤ 1-y := Real.sqrt_le_iff.mpr ⟨(sub_pos.mpr hy).le,hh⟩
      linarith
    · intro hh
      exact (Real.sqrt_le_iff.mp (show sqrt h.d ≤ 1-y by linarith)).2
  constructor
  · rintro ⟨⟨hr,he'⟩,_⟩
    exact ⟨(on_axis hy.le).mp hr,hd.mp he'⟩
  rintro ⟨hl,hu⟩
  have he' := hd.mpr hu
  refine ⟨⟨(on_axis hy.le).mpr hl,he'⟩,?_⟩
  change h.e ≤ W (0,y)
  rw [hw]
  rw [he] at he'
  linarith only [h.cutoff.2,he',mul_le_mul_of_nonneg_right hl (sq_nonneg (y-1))]

end Trap

end Charts.Far
end PositiveCycles
