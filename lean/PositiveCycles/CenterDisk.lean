/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.FirstIntegral
public import PositiveCycles.OrbitFacts
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positive angular velocity and a strictly increasing energy on short rays -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Focal
open Examples Real

open Metric
variable {α β : ℝ} {z v : Point} {γ : ℝ → Point} {r t T : ℝ}

def radiusSq (z : Point) := z.1^2+z.2^2

theorem radiusSq_pos (hz : z ≠ 0) : 0 < radiusSq z := by
  unfold radiusSq
  by_cases hx : z.1 = 0
  · have hy : z.2 ≠ 0 := fun he => hz (Prod.ext hx he)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

structure Disk (α β r : ℝ) : Prop where
  branch : α = 0 ∨ β = -1
  pos : 0 < r
  strip : ∀ z ∈ closedBall (0 : Point) r, z.1 < 1/4
  speed : ∀ z ∈ closedBall (0 : Point) r, radiusSq z / 2 ≤ cross z ((system α β).eval z)

theorem disk_exists (h : α = 0 ∨ β = -1) {U : Set Point} (hu : U ∈ 𝓝 0) :
    ∃ r, Disk α β r ∧ closedBall 0 r ⊆ U := by
  have hx : ∀ᶠ z : Point in 𝓝 0, z.1 < 1/4 :=
    continuous_fst.continuousAt.eventually (gt_mem_nhds (by norm_num : (0:Point).1 < 1/4))
  have hc : Continuous (fun z : Point => 1+(β-2)*z.1-α*z.2) := by fun_prop
  have hy : ∀ᶠ z : Point in 𝓝 0, 1/2 < 1+(β-2)*z.1-α*z.2 :=
    (hc.tendsto 0).eventually (lt_mem_nhds (by simp; norm_num))
  obtain ⟨r, hr, hh⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hu (inter_mem hx hy))
  refine ⟨r, ⟨h, hr, fun z hz => (hh hz).2.1, ?_⟩, fun z hz => (hh hz).1⟩
  intro z hz
  have h₁ : z.1 < 1/4 := (hh hz).2.1
  have h₂ : 1/2 < 1+(β-2)*z.1-α*z.2 := (hh hz).2.2
  simp only [radiusSq, cross, system, Field.eval, Quad.eval]
  linarith [mul_nonneg (show 0 ≤ 1/2-z.1 by linarith) (sq_nonneg z.1),
    mul_nonneg (sub_nonneg.mpr h₂.le) (sq_nonneg z.2)]

namespace Disk

theorem turns (h : Disk α β r) (hz : z ∈ closedBall (0:Point) r) (hn : z ≠ 0) :
    0 < cross z ((system α β).eval z) :=
  (half_pos (radiusSq_pos hn)).trans_le (h.speed z hz)

theorem no_zero (h : Disk α β r) (hz : z ∈ closedBall (0:Point) r) (hn : z ≠ 0) :
    (system α β).eval z ≠ 0 := by
  intro he
  exact (h.turns hz hn).ne' (by rw [he]; simp [cross])

theorem radial_strict (h : Disk α β r) (hz : z ∈ closedBall (0:Point) r) (hn : z ≠ 0) :
    StrictMonoOn (fun s : ℝ => integral α β (s • z)) (Icc 0 1) := by
  have hc := integral_cont α β
  apply strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) 1) (by fun_prop)
  intro s hs
  rw [interior_Icc] at hs
  have hm : s • z ∈ closedBall (0:Point) r := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans (mem_closedBall_zero_iff.mp hz)
  have hv := h.turns hm (smul_ne_zero hs.1.ne' hn)
  have hd : HasDerivAt (fun t : ℝ => t • z) z s := by
    simpa using (hasDerivAt_id' s).smul_const z
  have ha := integral_deriv h.branch hd (h.strip _ hm)
  change 0 < deriv (integral α β ∘ (fun t : ℝ => t • z)) s
  rw [ha.deriv]
  apply mul_pos (weight_pos _ _)
  apply pos_of_mul_pos_right _ hs.1.le
  convert hv using 1
  simp [cross]
  ring

theorem positive (h : Disk α β r) (hz : z ∈ closedBall (0:Point) r) (hn : z ≠ 0) :
    0 < integral α β z := by
  simpa using h.radial_strict hz hn (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one

theorem threshold (h : Disk α β r) :
    ∃ b > (0:ℝ), ∀ z : Point, ‖z‖ = r → b ≤ integral α β z := by
  obtain ⟨b, hb, hmin⟩ := (isCompact_sphere (0 : Point) r).exists_forall_le'
    (integral_cont α β).continuousOn (a := 0) (fun z hz =>
      h.positive (sphere_subset_closedBall hz) (fun he =>
        h.pos.ne (by simpa [he] using mem_sphere_zero_iff_norm.mp hz)))
  exact ⟨b,hb,fun z hz => hmin z (mem_sphere_zero_iff_norm.mpr hz)⟩

end Disk
end Focal
end PositiveCycles
