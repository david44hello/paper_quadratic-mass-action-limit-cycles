/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Ellipse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # An isolated cycle about the upper focus -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

namespace Ellipse

def ringBand : Shape.Band far where
  K := far.region ∩ {z | (1/10000)^2 ≤ energy z}
  U := -(1/10000)
  interval := by norm_num [far]
  compact := far.compact_region.inter_right (isClosed_le continuous_const ce)
  sub := fun _ hz => hz.1
  away := by
    rintro z ⟨_,he⟩
    change (1/10000)^2 ≤ energy z at he
    by_contra! hn
    have hx : z.1 = 0 := by nlinarith [sq_nonneg z.2]
    have hy : z.2 = 0 := by nlinarith
    norm_num [energy,Shape.energy,hx,hy] at he
  inward := by
    rintro γ ⟨hg,he⟩ hd
    have hh := positive_right ((motion hd).sub_const ((1/10000)^2)) (sub_nonneg.mpr he)
      (fun he' => circle (sub_eq_zero.mp he'))
    filter_upwards [far.inward_region γ hg hd,hh] with t ht ht'
    exact ⟨ht,sub_nonneg.mp ht'.le⟩
  axis := by
    intro y hy
    rw [Set.mem_inter_iff,far.on_axis (by linarith),mem_ofPred_eq]
    have he : energy (0,y) = (-y)^2 := by simp [energy,Shape.energy]
    rw [he,sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/10000) (neg_pos.mpr hy).le]
    exact and_congr_right fun _ => by constructor <;> intro h <;> linarith

end Ellipse

theorem fourth : ∃ D : Orbit, LimitCycle far.field D ∧
    ∃ y ∈ Ioc (-(2/3):ℝ) (-(1/10000)), (0,y) ∈ D := by
  obtain ⟨D,hD,y,hy,hx,_⟩ := Ellipse.ringBand.cycle
  have hl : -(2:ℝ)/3 < y := hy.1
  exact ⟨D,hD,y,⟨by linarith,hy.2⟩,hx⟩

end Charts.Chen
end PositiveCycles
