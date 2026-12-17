/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.CenterDisk
public import PositiveCycles.Examples.Rotation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Conservation up to the rim and continuation on the compact disk -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Focal
open Examples Real

open Metric
variable {α β : ℝ} {z v : Point} {γ : ℝ → Point} {r t T : ℝ}

open Turn
namespace Disk

theorem conserved (h : Disk α β r) (hg : Segment (system α β).eval z T γ)
    (ht : t ∈ Icc 0 T) (hb : ∀ u ∈ Icc (0:ℝ) t, γ u ∈ closedBall (0:Point) r) :
    integral α β (γ t) = integral α β z := by
  have hd (u) (hu : u ∈ Icc 0 t) : HasDerivAt (integral α β ∘ γ) 0 u := by
    have hh := integral_deriv h.branch (hg.2 u (Icc_subset_Icc_right ht.2 hu))
      (h.strip _ (hb u hu))
    simpa [cross, mul_comm] using hh
  simpa [hg.1] using fixed_component ht.1 hd

/-- A first hit of the rim would contradict conservation on the preceding closed interval. -/
theorem confined (h : Disk α β r) (hg : Segment (system α β).eval z T γ)
    (hz : ‖z‖ < r) (hb : ∀ w : Point, ‖w‖ = r → integral α β z < integral α β w)
    (ht : t ∈ Icc 0 T) : ‖γ t‖ < r := by
  by_contra! hbad
  let bad := Icc (0:ℝ) T ∩ γ ⁻¹' {w : Point | r ≤ ‖w‖}
  have hk : IsCompact bad := by
    apply isCompact_Icc.of_isClosed_subset _ inter_subset_left
    exact hg.cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_le continuous_const continuous_norm)
  obtain ⟨s, ⟨hs, hsr⟩, hm⟩ := hk.exists_isLeast ⟨t,ht,hbad⟩
  change r ≤ ‖γ s‖ at hsr
  have hpre (u) (hu : u ∈ Icc 0 s) (hlt : u < s) : ‖γ u‖ < r :=
    lt_of_not_ge fun hr => hlt.not_ge (hm ⟨Icc_subset_Icc_right hs.2 hu, hr⟩)
  have he : ‖γ s‖ = r := by
    by_contra hn
    have h₀ : ‖γ 0‖ < r := by rwa [hg.1]
    obtain ⟨u,hu,he⟩ := intermediate_value_Ioo hs.1
      (hg.cont.norm.mono (Icc_subset_Icc_right hs.2))
      (show r ∈ Ioo _ _ from ⟨h₀,lt_of_le_of_ne hsr (Ne.symm hn)⟩)
    exact (hpre _ (Ioo_subset_Icc_self hu) hu.2).ne he
  apply (hb _ he).ne'
  refine h.conserved hg hs ?_
  intro u hu
  rw [mem_closedBall_zero_iff]
  rcases hu.2.eq_or_lt with rfl | hlt
  · exact he.le
  · exact (hpre _ hu hlt).le

theorem level_stays (h : Disk α β r) (hg : Segment (system α β).eval z T γ)
    (hz : ‖z‖ < r) (hb : ∀ w : Point, ‖w‖ = r → integral α β z < integral α β w)
    (ht : t ∈ Icc 0 T) : integral α β (γ t) = integral α β z :=
  h.conserved hg ht fun _ hu => mem_closedBall_zero_iff.mpr
    (h.confined hg hz hb (Icc_subset_Icc_right ht.2 hu)).le

theorem long_segment (h : Disk α β r) (hz : ‖z‖ < r)
    (hb : ∀ w : Point, ‖w‖ = r → integral α β z < integral α β w) (T : ℝ) :
    ∃ γ, Segment (system α β).eval z T γ := by
  obtain ⟨b, hb', step⟩ := short (system α β).smooth (isCompact_closedBall (0:Point) r)
  have hall (n : ℕ) : ∃ γ, Segment (system α β).eval z (n*b) γ := by
    induction n with
    | zero =>
      obtain ⟨γ,hγ⟩ := step z (mem_closedBall_zero_iff.mpr hz.le)
      rw [Nat.cast_zero,zero_mul]
      exact ⟨γ,hγ.1,fun t ht => hγ.2 t (Icc_subset_Icc_right hb'.le ht)⟩
    | succ n ih =>
      obtain ⟨γ,hγ⟩ := ih
      have hn : 0 ≤ (n:ℝ)*b := by positivity
      have hr := h.confined hγ hz hb (right_mem_Icc.mpr hn)
      obtain ⟨η,hη⟩ := step _ (mem_closedBall_zero_iff.mpr hr.le)
      rw [Nat.cast_succ,add_mul,one_mul]
      exact glue hn hb'.le hγ hη
  obtain ⟨n, hn⟩ := exists_nat_gt (T/b)
  obtain ⟨γ,hγ⟩ := hall n
  exact ⟨γ,hγ.1,fun u hu => hγ.2 u (Icc_subset_Icc_right ((div_lt_iff₀ hb').mp hn).le hu)⟩

end Disk
end Focal
end PositiveCycles
