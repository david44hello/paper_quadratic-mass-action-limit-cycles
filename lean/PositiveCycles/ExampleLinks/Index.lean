/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Nests
public import PositiveCycles.Examples.PolarSmooth
public import PositiveCycles.Examples.Eliminate
public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The total local index inside a quadratic periodic image -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace ExampleLinks

open Examples
open Examples.ChordZero Slices

def CircleIndexOne (f : Field) (p : Point) : Prop :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 (2*Real.pi)) ∧
    (∀ t ∈ Icc (0:ℝ) (2*Real.pi), Complex.exp (g t) =
      Slices.plane (f.eval (p + r • (Real.cos t, Real.sin t)))) ∧
    g (2*Real.pi) = g 0 + (2*Real.pi:ℂ)*Complex.I

variable {f : Field} {S : Orbit} {p : Point}

/-- Uniform transversality to every radius for small positive circles. -/
theorem small_circle (h : PeriodicOrbit f S) (hp : Surrounds f S p) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) (2*Real.pi),
      cross (Oval.dir t) (f.eval (p + r • Oval.dir t)) ≠ 0 := by
  let D := fun z : ℝ × ℝ => lin f p (Oval.dir z.2) + z.1 * quad f (Oval.dir z.2)
  have hc : Continuous D := by
    unfold D lin quad Quad.slope Quad.top Oval.dir
    fun_prop
  have hu : ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc (0:ℝ) (2*Real.pi), D (r,t) ≠ 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    obtain ⟨s,_,hs⟩ := hp.2.hit (Oval.dir t) (Oval.dir_ne t)
    have hn := lin_ne h hp.1 (Oval.dir_ne t) ⟨_,hs,on_line _ _ _⟩
    exact (hc.continuousAt (x := (0,t))).eventually_ne (by simpa [D] using hn)
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr hr'
  intro t ht he
  have hm := line_velocity hp.1 (Oval.dir t) r
  have hh : r * D (r,t) ≠ 0 := mul_ne_zero (show 0 < r from hr').ne' (hr t ht)
  apply hh
  change r * (lin f p (Oval.dir t) + r * quad f (Oval.dir t)) = 0
  rw [← hm]
  simp only [cross,ChordZero.line,Line.linear] at he ⊢
  linarith

/-- Removing the radial rotation leaves a loop off the logarithmic cut. -/
theorem circle_index (h : PeriodicOrbit f S) (hp : Surrounds f S p) :
    CircleIndexOne f p := by
  filter_upwards [small_circle h hp] with r hr
  let u := fun t : ℝ => plane (f.eval (p+r • Oval.dir t))
  let H := fun t : ℝ => Complex.exp ((↑(-t) : ℂ)*Complex.I) * u t
  have hu : Continuous u := by
    have hc := f.smooth.continuous
    exact plane_continuous.comp (hc.comp (show Continuous (fun t => p+r • Oval.dir t) by
      unfold Oval.dir; fun_prop))
  have hc : Continuous H := by unfold H; fun_prop
  have hs : ∀ t ∈ Icc (0:ℝ) (2*Real.pi), H t ∈ Complex.slitPlane := by
    intro t ht
    apply Complex.mem_slitPlane_iff.mpr
    right
    have him : (H t).im = cross (Oval.dir t) (f.eval (p+r • Oval.dir t)) := by
      unfold H
      rw [Complex.mul_im,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg]
      simp only [u,plane,cross,Oval.dir]
      ring
    rw [him]
    exact hr t ht
  have he : H (2*Real.pi) = H 0 := by
    have hv : u (2*Real.pi) = u 0 := by simp [u,Oval.dir]
    simp [H,hv,Complex.exp_neg,Complex.exp_two_pi_mul_I]
  refine ⟨fun t => (t:ℂ)*Complex.I + Complex.log (H t),?_,?_,?_⟩
  · exact (show Continuous (fun t : ℝ => (t:ℂ)*Complex.I) by fun_prop).continuousOn.add
      (hc.continuousOn.clog hs)
  · intro t ht
    rw [Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero (hs t ht))]
    change Complex.exp _ * (Complex.exp _ * u t) = u t
    rw [← mul_assoc,← Complex.exp_add,Complex.ofReal_neg,neg_mul,add_neg_cancel,
      Complex.exp_zero,one_mul]
  · simp [he,add_comm]

theorem index_sum {f : Field} {S : Orbit} (h : PeriodicOrbit f S) :
    ∃ P : Finset Point, (∀ p, p ∈ P ↔ Surrounds f S p) ∧
      (∀ p ∈ P, CircleIndexOne f p ∧ 0 < f.det p) ∧
      (∑ p ∈ P, Real.sign (f.det p)) = 1 := by
  obtain ⟨⟨p,hp,hu⟩,hf⟩ := unique_focus h
  have hd := focus_det_pos (hf p hp)
  refine ⟨{p},?_,?_,?_⟩
  · intro q
    rw [Finset.mem_singleton]
    exact ⟨fun he => he.symm ▸ hp,hu q⟩
  · intro q hq
    obtain rfl := Finset.mem_singleton.mp hq
    exact ⟨circle_index h hp,hd⟩
  · rw [Finset.sum_singleton,Real.sign_of_pos hd]

end ExampleLinks
end PositiveCycles
