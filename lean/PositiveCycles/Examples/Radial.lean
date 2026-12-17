/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Energy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strict radial increase and uniqueness of the level radius -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set

def level (L : ℝ) : Set Point := {z | energy z.1 z.2 = L ∧ rSq z.1 z.2 ≤ R^2}

namespace Oval

def radial (z : Point) (r : ℝ) := energy (r*z.1) (r*z.2)
def slope (z : Point) (r : ℝ) :=
  energyU (r*z.1) (r*z.2)*z.1 + energyV (r*z.1) (r*z.2)*z.2

theorem radial_deriv (z : Point) (r : ℝ) : HasDerivAt (radial z) (slope z r) r := by
  have h (a : ℝ) : HasDerivAt (fun t => t*a) a r := by
    simpa using! (hasDerivAt_id' r).mul_const a
  exact energy_motion (h z.1) (h z.2)

variable {z : Point} {r : ℝ}

theorem norm_pos (hz : z ≠ 0) : 0 < rSq z.1 z.2 := by
  by_contra! h
  rw [rSq] at h
  apply hz
  exact Prod.ext (by change z.1 = 0; nlinarith [sq_nonneg z.2])
    (by change z.2 = 0; nlinarith [sq_nonneg z.1])

theorem rSq_scale (r : ℝ) (z : Point) :
    rSq (r*z.1) (r*z.2) = r^2*rSq z.1 z.2 := by unfold rSq; ring

theorem slope_pos (hz : z ≠ 0) (hr : 0 < r) (h : rSq (r*z.1) (r*z.2) ≤ R^2) :
    0 < slope z r := by
  have h₀ : 0 < rSq (r*z.1) (r*z.2) :=
    (rSq_scale r z).symm ▸ mul_pos (sq_pos_of_pos hr) (norm_pos hz)
  have he := (estimates _ _ h₀ h).2.1
  rw [energy_direction] at he
  apply pos_of_mul_pos_right _ hr.le
  unfold slope
  linarith

theorem radial_interval (hz : z ≠ 0) :
    ∃ b > (0:ℝ), rSq (b*z.1) (b*z.2) = R^2 ∧
      (∀ r ≥ (0:ℝ), rSq (r*z.1) (r*z.2) ≤ R^2 ↔ r ≤ b) ∧
      StrictMonoOn (radial z) (Icc 0 b) := by
  let b := R/Real.sqrt (rSq z.1 z.2)
  have hp := norm_pos hz
  have hb : 0 < b := div_pos R_pos (Real.sqrt_pos.mpr hp)
  have he : b^2*rSq z.1 z.2 = R^2 := by
    unfold b
    rw [div_pow,Real.sq_sqrt hp.le,div_mul_cancel₀ _ hp.ne']
  have hi (r : ℝ) (hr : 0 ≤ r) : rSq (r*z.1) (r*z.2) ≤ R^2 ↔ r ≤ b := by
    rw [rSq_scale,← he,mul_le_mul_iff_left₀ hp,sq_le_sq₀ hr hb.le]
  refine ⟨b,hb,(rSq_scale b z).trans he,hi,?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t _ => (radial_deriv z t).continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Icc] at ht
  rw [(radial_deriv z t).deriv]
  exact slope_pos hz ht.1 ((hi t ht.1.le).mpr ht.2.le)

end Oval

theorem level_ray {L : ℝ} (hl : μ/32 ≤ L) (hu : L ≤ μ/16) (z : Point) (hz : z ≠ 0) :
    ∃! r : ℝ, 0 < r ∧ r • z ∈ level L := by
  obtain ⟨b,hb,he,hi,hm⟩ := Oval.radial_interval hz
  have hc : Continuous (Oval.radial z) :=
    continuous_iff_continuousAt.mpr fun t => (Oval.radial_deriv z t).continuousAt
  have hzero : Oval.radial z 0 < L :=
    (show Oval.radial z 0 < μ/32 by norm_num [Oval.radial,energy,rSq,μ]).trans_le hl
  have htop : L < Oval.radial z b := hu.trans_lt (rim_energy _ _ he)
  obtain ⟨r,hr,her⟩ := intermediate_value_Icc hb.le hc.continuousOn
    (show L ∈ Icc (Oval.radial z 0) (Oval.radial z b) from ⟨hzero.le,htop.le⟩)
  have hr' : 0 < r := (hm.lt_iff_lt (left_mem_Icc.mpr hb.le) hr).mp (hzero.trans_eq her.symm)
  refine ⟨r,⟨hr',her,(hi r hr.1).mpr hr.2⟩,?_⟩
  rintro s ⟨hs,hs₁,hs₂⟩
  exact hm.injOn ⟨hs.le,(hi s hs.le).mp hs₂⟩ hr
    ((show Oval.radial z s = L from hs₁).trans her.symm)

end PositiveCycles.Examples
