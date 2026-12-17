/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Frame
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Stability on a fixed annulus for varying vector fields -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Filter Set Topology MeasureTheory

namespace Frame

variable {c : Frame} {G : Field} {γ : ℝ → Point} {T : ℝ}

def penalty (c : Frame) (G : Field) (z : Point) :=
  potentialSlope (c.e.symm z) (c.L (G.eval z))

theorem penalty_deriv (c : Frame) {t : ℝ} (h : HasDerivAt γ (G.eval (γ t)) t) :
    HasDerivAt (potential ∘ c.e.symm ∘ γ) (c.penalty G (γ t)) t := by
  obtain ⟨hu,hv⟩ := local_derivatives (c.deriv h)
  exact phi_motion hu hv

theorem multiplier (hc : c.controls G) (h : PeriodicSolution G γ T)
    (hs : range γ ⊆ c.e '' K) : 0 < logMultiplier G γ T := by
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun s => (h.2.2.1 s).continuousAt
  have ht : Continuous (fun s => G.trace (γ s)) := by
    unfold Field.trace Quad.dx Quad.dy
    fun_prop
  have hl := c.cont
  have hd : Continuous (fun s => c.penalty G (γ s)) := by
    unfold penalty potentialSlope toLocal Field.eval Quad.eval
    fun_prop
  have hi := hd.intervalIntegrable (0:ℝ) T (μ := volume)
  have he : (∫ t in (0:ℝ)..T, c.penalty G (γ t)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := potential ∘ c.e.symm ∘ γ)
      (fun s _ => c.penalty_deriv (h.2.2.1 s)) hi]
    have hh := h.2.1 0
    rw [zero_add] at hh
    simp [hh]
  have hc' := ht.intervalIntegrable (0:ℝ) T (μ := volume)
  have hm := intervalIntegral.integral_mono_on h.1.le
    (intervalIntegrable_const (c := μ/3)) (hc'.sub hi)
    (fun t _ => (bounds hc (hs (mem_range_self t))).2.2.2.le)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hm
  rw [intervalIntegral.integral_sub hc' hi,he,sub_zero] at hm
  exact (mul_pos h.1 (div_pos mu_pos (by norm_num : (0:ℝ)<3))).trans_le hm

theorem repeller (hc : c.controls G) (pb : BackwardTrapping) (iso : MultiplierIsolation) :
    ∃ S : Orbit, Repelling G S ∧ S ⊆ c.e '' K := by
  obtain ⟨S,⟨γ,T,hγ,rfl⟩,hs⟩ := trapped hc pb
  have hp := multiplier hc hγ hs
  exact ⟨_,⟨iso _ _ _ hγ hp.ne',γ,T,hγ,rfl,hp⟩,hs⟩

theorem persists {X : Type*} [TopologicalSpace X] {x : X} (c : Frame) (F : X → Field)
    (hv : Continuous (fun y : X × Point => (F y.1).eval y.2))
    (hd : Continuous (fun y : X × Point => (F y.1).trace y.2))
    (hv₀ : ∀ z, c.L ((F x).eval (c.e z)) = baseField.eval z)
    (hd₀ : ∀ z, (F x).trace (c.e z) = baseField.trace z) :
    ∀ᶠ y in 𝓝 x, c.controls (F y) := by
  have ha : Continuous (fun y : X × Point => (y.1,c.e y.2)) := by fun_prop
  exact uniform_strict (v := fun y z => c.L ((F y).eval (c.e z)))
    (d := fun y z => (F y).trace (c.e z))
    (c.cont.comp (hv.comp ha)) (hd.comp ha) hv₀ hd₀

end Frame

end PositiveCycles.Examples
