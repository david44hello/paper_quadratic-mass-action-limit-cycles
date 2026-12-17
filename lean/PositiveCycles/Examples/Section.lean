/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Crossing
public import PositiveCycles.Examples.FrameOrbit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # The positive horizontal section of the energy annulus -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Turn

open Set

theorem radial_increase : StrictMonoOn (fun x => energy x 0) (Icc 0 R) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact (show Continuous (fun x => energy x 0) by unfold energy rSq; fun_prop).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  have hd : HasDerivAt (fun x => energy x 0) (energyU x 0) x := by
    simpa using! energy_motion (hasDerivAt_id' x) (hasDerivAt_const x (0:ℝ))
  rw [hd.deriv]
  have hp : 0 < rSq x 0 := by simpa [rSq] using sq_pos_of_pos hx.1
  have hR : rSq x 0 ≤ R^2 := by simpa [rSq] using pow_le_pow_left₀ hx.1.le hx.2.le 2
  have h := (estimates x 0 hp hR).2.1
  rw [energy_direction,mul_zero,add_zero] at h
  exact pos_of_mul_pos_left (by linarith : 0 < energyU x 0*x) hx.1.le

theorem ray_segment :
    ∃ a b : ℝ, a ≤ b ∧ ∀ x : ℝ, x ∈ Icc a b ↔ 0 < x ∧ AnnulusUV x 0 := by
  have hc : Continuous (fun x => energy x 0) := by unfold energy rSq; fun_prop
  have h₀ : energy 0 0 < μ/32 := by norm_num [energy,rSq,μ]
  have hR := rim_energy R 0 (by simp [rSq])
  have hh : μ/32 < μ/16 := by linarith [mu_pos]
  obtain ⟨a,ha,hea⟩ := intermediate_value_Icc R_pos.le hc.continuousOn
    (show μ/32 ∈ Icc (energy 0 0) (energy R 0) from ⟨h₀.le,(hh.trans hR).le⟩)
  obtain ⟨b,hb,heb⟩ := intermediate_value_Icc R_pos.le hc.continuousOn
    (show μ/16 ∈ Icc (energy 0 0) (energy R 0) from ⟨(h₀.trans hh).le,hR.le⟩)
  have ha' : 0 < a := (radial_increase.lt_iff_lt (left_mem_Icc.mpr R_pos.le) ha).mp
    (h₀.trans_eq hea.symm)
  refine ⟨a,b,(radial_increase.le_iff_le ha hb).mp (hea.trans_le (hh.le.trans_eq heb.symm)),?_⟩
  intro x
  constructor
  · intro hx
    have hx' : x ∈ Icc 0 R := Icc_subset_Icc ha.1 hb.2 hx
    exact ⟨ha'.trans_le hx.1,hea.ge.trans (radial_increase.monotoneOn ha hx' hx.1),
      (radial_increase.monotoneOn hx' hb hx.2).trans_eq heb,
      by simpa [rSq] using pow_le_pow_left₀ hx'.1 hx'.2 2⟩
  · rintro ⟨hx,he⟩
    have hx' : x ∈ Icc 0 R :=
      ⟨hx.le,(le_abs_self x).trans (coords R_pos.le he.2.2).1⟩
    exact ⟨(radial_increase.le_iff_le ha hx').mp (hea.trans_le he.1),
      (radial_increase.le_iff_le hx' hb).mp (he.2.1.trans_eq heb.symm)⟩

end Turn

end PositiveCycles.Examples
