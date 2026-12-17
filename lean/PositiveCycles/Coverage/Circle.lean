/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Phase
public import PositiveCycles.Examples.PolarSmooth
import Mathlib.Tactic.Ring

/-! # Local index at any simple real equilibrium

On sufficiently small positive circles the nonlinear correction to the
derivative has a continuous principal log. After a second log correction
the remaining factor is a radius or its conjugate.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Slices Real Examples.Oval

def LocalIndex (f : Field) (p : Point) (s : ℝ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 (2*Real.pi)) ∧
    (∀ t ∈ Icc (0:ℝ) (2*Real.pi), Complex.exp (g t) =
      plane (f.eval (p + r • (Real.cos t, Real.sin t)))) ∧
    g (2*Real.pi) = g 0 + (s:ℂ) * (2*Real.pi:ℂ)*Complex.I

variable {f : Field} {p : Point}

theorem on_small_circles (hp : Equilibrium f p) (hd : f.det p ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ Icc 0 (2*π),
      plane (f.eval (p + r • dir t)) / derivativeFactor f p (p + r • dir t) ∈
        Complex.slitPlane := by
  let x := fun a : ℝ × ℝ => p + a.1 • dir a.2
  have hx : Continuous x := by unfold x dir; fun_prop
  have he := eventually_nhdsWithin_iff.mp (near_slit hp hd)
  have hu : ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 (2*π), x (r,t) ≠ p →
      plane (f.eval (x (r,t))) / derivativeFactor f p (x (r,t)) ∈ Complex.slitPlane := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have ht : Tendsto x (𝓝 (0,t)) (𝓝 p) := by simpa [x] using hx.tendsto (0,t)
    exact ht.eventually he
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr (h : 0 < r)
  intro t ht
  exact hr t ht (fun eq => smul_ne_zero h.ne' (dir_ne t) (add_eq_left.mp eq))

theorem signed_circle (s r t : ℝ) (hs : s = 1 ∨ s = -1) :
    signedVector s (r • dir t) =
      (r:ℂ) * Complex.exp (((s*t:ℝ):ℂ)*Complex.I) := by
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im] <;>
    rcases hs with rfl | rfl <;> simp [signedVector, plane, dir]

theorem simple_index (hp : Equilibrium f p) (hd : f.det p ≠ 0) :
    LocalIndex f p (Real.sign (f.det p)) := by
  let s := Real.sign (f.det p)
  have hs : s = 1 ∨ s = -1 := by
    rcases hd.lt_or_gt with h | h
    · exact Or.inr (Real.sign_of_neg h)
    · exact Or.inl (Real.sign_of_pos h)
  obtain ⟨g, hg, he⟩ := direction_phase hd
  filter_upwards [on_small_circles hp hd, self_mem_nhdsWithin] with r hr (h : 0 < r)
  let z := fun t => p + r • dir t
  have hc : Continuous z := by unfold z dir; fun_prop
  have hn (t : ℝ) : z t ≠ p :=
    fun eq => smul_ne_zero h.ne' (dir_ne t) (add_eq_left.mp eq)
  let k := fun t => plane (f.eval (z t)) / derivativeFactor f p (z t)
  have hk : Continuous k := (plane_continuous.comp (f.smooth.continuous.comp hc)).div
    ((continuous_factor f p).comp hc) (fun t => factor_ne hd (hn t))
  have heq : z (2*π) = z 0 := by simp [z, dir]
  have hk' : k (2*π) = k 0 := by unfold k; rw [heq]
  have hG : Continuous (fun t => g (z t)) := hg.comp_continuous hc hn
  refine ⟨fun t => Complex.log (k t) + (g (z t) +
    (Complex.log (r:ℂ) + ((s*t:ℝ):ℂ)*Complex.I)), ?_, ?_, ?_⟩
  · exact (hk.continuousOn.clog hr).add (hG.continuousOn.add
      (continuousOn_const.add (by fun_prop)))
  · intro t ht
    change Complex.exp _ = plane (f.eval (z t))
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero
      (show k t ∈ Complex.slitPlane from hr t ht))]
    have hl : Complex.exp (g (z t) + (Complex.log (r:ℂ) + ((s*t:ℝ):ℂ)*Complex.I)) =
        derivativeFactor f p (z t) := by
      rw [Complex.exp_add, Complex.exp_add, Complex.exp_log (by exact_mod_cast h.ne'),
        ← signed_circle s r t hs, he _ (hn t)]
      simp [z, s]
    rw [hl]
    exact div_mul_cancel₀ _ (factor_ne hd (hn t))
  · simp only [heq, hk', Complex.ofReal_mul, Complex.ofReal_zero, Complex.ofReal_ofNat,
      mul_zero, s]
    ring

end Coverage
end PositiveCycles
