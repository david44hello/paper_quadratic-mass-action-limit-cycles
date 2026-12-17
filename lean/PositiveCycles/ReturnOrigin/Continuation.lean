/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ReturnOrigin.Fill
import Mathlib.Tactic.Choose
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Flow up to a fixed time in a compact invariant band -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.ReturnOrigin

open Examples Turn
open scoped NNReal

/-- Only solution segments need to stay in the band. At a periodic
boundary, a differentiable test curve with the same initial velocity
could still leave the band. -/
def Stable (f : Point → Point) (S : Set Point) :=
  ∀ {x T γ}, Segment f x T γ → x ∈ S → MapsTo γ (Icc 0 T) S

variable {f : Point → Point} {ω : Point → ℝ} {S : Set Point} {x : Point}

theorem extend_segment (hf : ContDiff ℝ 1 f) (hs : IsCompact S) (hi : Stable f S)
    (hx : x ∈ S) (T : ℝ) : ∃ γ, Segment f x T γ := by
  obtain ⟨b,hb,hstep⟩ := short hf hs
  have hall (n : ℕ) : ∃ γ, Segment f x (n*b) γ := by
    induction n with
    | zero =>
      obtain ⟨γ,hγ⟩ := hstep x hx
      rw [Nat.cast_zero,zero_mul]
      exact ⟨γ,hγ.1,fun t ht => hγ.2 t (Icc_subset_Icc_right hb.le ht)⟩
    | succ n ih =>
      obtain ⟨γ,hγ⟩ := ih
      have hp : 0 ≤ (n:ℝ)*b := by positivity
      obtain ⟨η,hη⟩ := hstep _ (hi hγ hx (right_mem_Icc.mpr hp))
      rw [Nat.cast_succ,add_mul,one_mul]
      exact glue hp hb.le hγ hη
  obtain ⟨n,hn⟩ := exists_nat_gt (T/b)
  obtain ⟨γ,hγ⟩ := hall n
  exact ⟨γ,hγ.1,fun t ht => hγ.2 t (Icc_subset_Icc_right ((div_lt_iff₀ hb).mp hn).le ht)⟩

theorem family (hf : ContDiff ℝ 1 f) (ho : ∀ x ∈ S, ContDiffAt ℝ 1 ω x)
    (hs : IsCompact S) (hi : Stable f S) (T : ℝ) : Nonempty (Turn.Family f ω S T) := by
  choose! γ hγ using fun x (hx : x ∈ S) => extend_segment hf hs hi hx T
  have hS := fun x (hx : x ∈ S) => hi (hγ x hx) hx
  have hc : ContinuousOn ω S := fun x hx => (ho x hx).continuousAt.continuousWithinAt
  let l := fun x => lifted ω (γ x) T
  have hd (x : Point) (hx : x ∈ S) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (l x) (liftField f ω (l x t)) t := (hγ x hx).lift_deriv hc (hS x hx) t ht
  have hcont (x : Point) (hx : x ∈ S) : ContinuousOn (l x) (Icc 0 T) :=
    fun t ht => (hd x hx t ht).continuousAt.continuousWithinAt
  obtain ⟨L,hL⟩ := lift_lipschitz hf ho hs
  let M : ℝ≥0 := ⟨Real.exp (L*T),(Real.exp_pos _).le⟩
  refine ⟨γ,hγ,hS,continuousOn_prod_of_continuousOn_lipschitzOnWith _ M hcont ?_⟩
  intro t ht
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have he : dist (l x 0) (l y 0) ≤ dist x y := by
    simp [l,lifted,angle_zero,(hγ x hx).1,(hγ y hy).1,Prod.dist_eq,dist_nonneg]
  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => liftField f ω)
    (s := fun _ => Prod.fst ⁻¹' S) (fun _ _ => hL)
    (hcont x hx) (fun s h => (hd x hx s (Ico_subset_Icc_self h)).hasDerivWithinAt)
    (fun _ h => hS x hx (Ico_subset_Icc_self h))
    (hcont y hy) (fun s h => (hd y hy s (Ico_subset_Icc_self h)).hasDerivWithinAt)
    (fun _ h => hS y hy (Ico_subset_Icc_self h)) he t ht
  rw [sub_zero,mul_comm (dist x y)] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 L.coe_nonneg)) dist_nonneg)

end Charts.ReturnOrigin
end PositiveCycles
