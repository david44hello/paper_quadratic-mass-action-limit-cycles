/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.Speed
public import PositiveCycles.Examples.Segments
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform control of squared radius through time eight -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

open Examples.Turn

def starts := Ioo (0:ℝ) (2/10^6)
def tube (s : ℝ) := Icc (s^2/2) (2*s^2)

variable {γ : ℝ → Point} {s t T : ℝ} {z : Point}

theorem small (hs : s ∈ starts) : 2*s^2 < (1/10^5)^2 := by
  have he := pow_le_pow_left₀ hs.1.le hs.2.le 2
  linarith

theorem in_disk (hs : s ∈ starts) (hz : ρ z ∈ tube s) : z ∈ disk :=
  hz.2.trans (small hs).le

theorem positive (hs : s ∈ starts) (hz : ρ z ∈ tube s) : 0 < ρ z :=
  (half_pos (sq_pos_of_pos hs.1)).trans_le hz.1

theorem confinement (hs : s ∈ starts) (h : Segment song.field.eval (s,0) T γ)
    (ht : t ∈ Icc 0 T) (ht' : t ≤ 8) : ρ (γ t) ∈ tube s := by
  have hest (b : ℝ) (hb : b ∈ Icc 0 t) (hu : ∀ x ∈ Ico 0 b, ρ (γ x) ≤ 2*s^2) :
      ρ (γ b) ∈ Ioo (s^2/2) (2*s^2) := by
    have hsub : Icc (0:ℝ) b ⊆ Icc 0 T := Icc_subset_Icc_right (hb.2.trans ht.2)
    have hd (x : ℝ) (hx : x ∈ Icc 0 b) :=
      (radial_motion (h.2 x (hsub hx))).hasDerivWithinAt (s := Icc 0 b)
    have hbound (x : ℝ) (hx : x ∈ Ico 0 b) : ‖dρ (γ x)‖ ≤ 2*s^2/1000 := by
      rw [Real.norm_eq_abs]
      exact (speed_error (z := γ x) ((hu x hx).trans (small hs).le)).1.trans
        (div_le_div_of_nonneg_right (hu x hx) (by norm_num))
    have he := norm_image_sub_le_of_norm_deriv_le_segment' hd hbound b (right_mem_Icc.mpr hb.1)
    simp only [Function.comp_apply,h.1,show ρ (s,0) = s^2 by simp [ρ,R],Real.norm_eq_abs,
      sub_zero,abs_le] at he
    have hi := mul_le_mul_of_nonneg_left (hb.2.trans ht') (sq_nonneg s)
    constructor <;> linarith [sq_pos_of_pos hs.1]
  have hu : ∀ x ∈ Icc (0:ℝ) t, ρ (γ x) < 2*s^2 := by
    by_contra! hn
    let bad := {x ∈ Icc (0:ℝ) t | 2*s^2 ≤ ρ (γ x)}
    have hc : ContinuousOn (ρ ∘ γ) (Icc 0 t) :=
      continuous_ρ.comp_continuousOn (h.cont.mono (Icc_subset_Icc_right ht.2))
    have hk : IsCompact bad := isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) (fun _ h => h.1)
    obtain ⟨b,⟨hb,hb'⟩,hmin⟩ := hk.exists_isLeast hn
    apply (hest b hb _).2.not_ge hb'
    intro u hu
    exact le_of_not_gt fun hgt => hu.2.not_ge
      (hmin ⟨⟨hu.1,hu.2.le.trans hb.2⟩,hgt.le⟩)
  exact Ioo_subset_Icc_self (hest t (right_mem_Icc.mpr ht.1)
    (fun u hu' => (hu u (Ico_subset_Icc_self hu')).le))

end Charts.Small
end PositiveCycles
