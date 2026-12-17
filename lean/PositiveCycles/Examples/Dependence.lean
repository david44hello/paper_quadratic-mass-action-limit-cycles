/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.AngleFlow
import Mathlib.Tactic.Choose
import Mathlib.Analysis.ODE.Gronwall

/-! # Continuous dependence on the initial point on a compact region -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Turn

open Set
open scoped NNReal

structure Family (f : Point → Point) (ω : Point → ℝ) (S : Set Point) (T : ℝ) where
  flow : Point → ℝ → Point
  segment : ∀ x ∈ S, Segment f x T (flow x)
  stays : ∀ x ∈ S, MapsTo (flow x) (Icc 0 T) S
  cont : ContinuousOn (fun p : Point × ℝ => lifted ω (flow p.1) T p.2) (S ×ˢ Icc 0 T)

variable {f : Point → Point} {ω : Point → ℝ} {S : Set Point} {T : ℝ}

theorem exists_family (hf : ContDiff ℝ 1 f) (ho : ∀ x ∈ S, ContDiffAt ℝ 1 ω x)
    (hs : IsCompact S) (hi : Inward f S) (T : ℝ) : Nonempty (Family f ω S T) := by
  choose! γ hγ using fun x (hx : x ∈ S) => exists_segment hf hs hi hx T
  have hS := fun x (hx : x ∈ S) => (hγ x hx).stays hs hi hx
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

end Turn

end PositiveCycles.Examples
