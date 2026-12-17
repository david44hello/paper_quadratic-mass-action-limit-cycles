/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.Confinement
public import PositiveCycles.Flow
import Mathlib.Tactic.Linarith

/-! # Analytic continuation of the Songling flow to time eight -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

open LocalFlow Examples.Turn

def box : Set Point := Icc (-1) 1 ×ˢ Icc (-1) 1

theorem uniform_time : ∃ b > (0:ℝ), ∀ t ∈ Ioc 0 b, ∀ z ∈ box, Ready (song.field.coeffs,z,t) := by
  have hk : IsCompact box := isCompact_Icc.prod isCompact_Icc
  apply mem_nhdsGT_iff_exists_Ioc_subset.mp
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  apply hk.eventually_forall_of_forall_eventually (x₀ := (0:ℝ))
    (P := fun t z => Ready (song.field.coeffs,z,t))
  intro z _
  have hc : Continuous (fun u : ℝ × Point => (song.field.coeffs,u.2,u.1)) := by fun_prop
  exact (hc.tendsto (0,z)).eventually (short_time _ _).eventually

variable {s t : ℝ}

theorem segment_of_ready (hr : Ready (song.field.coeffs,(s,0),t)) (ht : 0 ≤ t) :
    ∃ γ, Segment song.field.eval (s,0) t γ := by
  have h : ExistsAt (ofCoeffs song.field.coeffs) (s,0) t := hr.2.self_of_nhds
  rw [ofCoeffs_coeffs] at h
  obtain ⟨γ,hγ⟩ := h
  exact ⟨γ,(Arc.positive ht).mp hγ⟩

theorem stays_in_box (hs : s ∈ starts) (ht : t ∈ Icc (0:ℝ) 8)
    (hr : Ready (song.field.coeffs,(s,0),t)) : flow song.field (s,0) t ∈ box := by
  obtain ⟨γ,hγ⟩ := segment_of_ready hr ht.1
  rw [((Arc.positive ht.1).mpr hγ).value]
  have hz := in_disk hs (confinement hs hγ (right_mem_Icc.mpr ht.1) ht.2)
  obtain ⟨hx,hy⟩ := coordinates (z := γ t) (by norm_num : (0:ℝ) ≤ 1/10^5) hz
  exact ⟨abs_le.mp (hx.trans (by norm_num)),abs_le.mp (hy.trans (by norm_num))⟩

theorem ready (hs : s ∈ starts) (ht : t ∈ Icc (0:ℝ) 8) :
    Ready (song.field.coeffs,(s,0),t) := by
  obtain ⟨b,hb,hstep⟩ := uniform_time
  obtain ⟨n,hn⟩ := exists_nat_gt (t/b)
  suffices hall : ∀ n : ℕ, ∀ v ∈ Icc (0:ℝ) 8, v ≤ n*b →
      Ready (song.field.coeffs,(s,0),v) from hall n t ht ((div_lt_iff₀ hb).mp hn).le
  intro m
  induction m with
  | zero =>
    intro u hu hle
    have he : u = 0 := le_antisymm (by simpa using hle) hu.1
    subst u
    exact short_time _ _
  | succ m ih =>
    intro u hu hle
    rcases le_or_gt u (m*b) with h|h
    · exact ih _ hu h
    have hm : (m:ℝ)*b ∈ Icc (0:ℝ) 8 := ⟨by positivity,h.le.trans hu.2⟩
    have hi := ih _ hm le_rfl
    apply patch hm.1 h hi
    rw [ofCoeffs_coeffs]
    rw [Nat.cast_succ,add_mul,one_mul] at hle
    exact hstep _ ⟨sub_pos.mpr h,by linarith⟩ _ (stays_in_box hs hm hi)

theorem segment (hs : s ∈ starts) : ∃ γ, Segment song.field.eval (s,0) 8 γ :=
  segment_of_ready (ready hs (right_mem_Icc.mpr (by norm_num))) (by norm_num)

end Charts.Small
end PositiveCycles
