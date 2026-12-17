/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Oriented
public import PositiveCycles.ChordInterior
import Mathlib.Tactic.Ring

/-! # The index of a nearby field on a fixed periodic contour

The ratio of the field to the radius has nonzero imaginary part.
Its principal logarithm has no increment. Compactness preserves the
strict inequality on the old contour under coefficient perturbations.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Slices

variable {f : Field} {C : Orbit} {p : Point}

theorem ratio_slit {x y : Point} (hx : plane x ≠ 0) (h : cross x y ≠ 0) :
    plane y / plane x ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (.inr ?_)
  have he : (plane y / plane x).im = cross x y / Complex.normSq (plane x) := by
    rw [Complex.div_im, ← sub_div]
    simp only [cross, plane]
    ring
  rw [he]
  exact div_ne_zero h (mt Complex.normSq_eq_zero.mp hx)

/-- Transversality suffices for equality of the two increments. -/
theorem turn_of_transverse {x y : ℝ → Point} {T : ℝ}
    (hx : Continuous x) (hy : Continuous y) (hxT : x T = x 0) (hyT : y T = y 0)
    (ht : OneTurn (fun t => plane (x t)) T)
    (h : ∀ t ∈ Icc 0 T, cross (x t) (y t) ≠ 0) :
    OneTurn (fun t => plane (y t)) T := by
  obtain ⟨g, hg, eg, hT⟩ := ht
  let k := fun t => plane (y t) / plane (x t)
  have hn (t) (hu : t ∈ Icc 0 T) : plane (x t) ≠ 0 := by
    exact (eg t hu).symm.trans_ne (Complex.exp_ne_zero _)
  have hc : ContinuousOn k (Icc 0 T) :=
    (plane_continuous.comp hy).continuousOn.div (plane_continuous.comp hx).continuousOn hn
  have hs (t) (hu : t ∈ Icc 0 T) : k t ∈ Complex.slitPlane :=
    ratio_slit (hn t hu) (h t hu)
  have he : k T = k 0 := by unfold k; rw [hxT, hyT]
  refine ⟨fun t => Complex.log (k t) + g t, (hc.clog hs).add hg, ?_, ?_⟩
  · intro t hu
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hs t hu)), eg t hu]
    exact div_mul_cancel₀ _ (hn t hu)
  · simp only [he, hT, add_assoc]

theorem contour_index {γ : ℝ → Point} {T : ℝ} (h : Oriented f C p γ T) :
    OneTurn (fun t => Slices.plane (f.eval (γ t))) T ∧
      ∀ᶠ k in 𝓝 f, OneTurn (fun t => Slices.plane (k.eval (γ t))) T := by
  obtain ⟨_, hper, _, _, ⟨σ, _, hd⟩, hw⟩ := h
  have hγ : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t => (hd t).1.continuousAt
  have he : γ T = γ 0 := by simpa using hper 0
  let A (w : Field × ℝ) := cross (γ w.2 - p) (w.1.eval (γ w.2))
  have hc : Continuous A := by
    have hg : Continuous (fun w : Field × ℝ => γ w.2) := hγ.comp continuous_snd
    have hv : Continuous (fun w : Field × ℝ => w.1.eval (γ w.2)) :=
      joint_field.comp (continuous_fst.prodMk hg)
    have hr : Continuous (fun w : Field × ℝ => γ w.2 - p) := hg.sub continuous_const
    exact (hr.fst.mul hv.snd).sub (hr.snd.mul hv.fst)
  have hn (t : ℝ) : A (f,t) ≠ 0 := by
    have hpos := (hd t).2
    have heq : cross (γ t - p) (σ • f.eval (γ t)) = σ * A (f,t) := by
      simp only [A, cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [heq] at hpos
    exact right_ne_zero_of_mul hpos.ne'
  have hh : ∀ᶠ k in 𝓝 f, ∀ t ∈ Icc 0 T, A (k,t) ≠ 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    exact (hc.continuousAt (x := (f,t))).eventually_ne (hn t)
  have hw' : ∀ᶠ k in 𝓝 f, OneTurn (fun t => plane (k.eval (γ t))) T := by
    filter_upwards [hh] with k hk
    exact turn_of_transverse (x := fun t => γ t - p) (y := fun t => k.eval (γ t))
      (hγ.sub continuous_const) (k.smooth.continuous.comp hγ) (by rw [he]) (by rw [he]) hw hk
  exact ⟨hw'.self_of_nhds, hw'⟩

end Coverage
end PositiveCycles
