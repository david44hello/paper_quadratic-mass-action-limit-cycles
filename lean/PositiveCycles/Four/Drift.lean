/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Energy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A one-sided cubic test makes the energy monotone over an entire period -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

open Real

theorem periodic_zero {f d : ℝ → ℝ} {P : ℝ} (hp : 0 < P)
    (hper : Function.Periodic f P) (hd : ∀ t, HasDerivAt f (d t) t)
    (hn : ∀ t, 0 ≤ d t) (s : ℝ) : d s = 0 := by
  have hm := monotone_of_hasDerivAt_nonneg hd hn
  have hmax : IsLocalMax f s := by
    apply Eventually.of_forall
    intro t
    obtain ⟨n,hn'⟩ := exists_nat_gt ((t-s)/P)
    have hh := hm (show t ≤ s+n*P by linarith [(div_lt_iff₀ hp).mp hn'])
    rwa [hper.nat_mul n s] at hh
  exact hmax.hasDerivAt_eq_zero (hd s)

namespace Band

variable {m : Form} {p : Point} {l r u : ℝ}

variable {S : Orbit} {c d : ℝ}

theorem drift_mono (h : Band m p l r) (hs : S ∈ Nest m.field p) (hi : proj S ⊆ Ioo l r)
    (hn : ∀ x ∈ proj S, 0 ≤ d*m.test c x) :
    MonotoneOn (fun x => d*p.1*m.drift p c x) (proj S) := by
  have hd (x) (hx : x ∈ proj S) := (h.drift_deriv c (hi hx)).const_mul (d*p.1)
  apply monotoneOn_of_hasDerivWithinAt_nonneg (proj_connected hs h.off).convex
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  have hb := h.regular x (hi (interior_subset hx))
  have hp := h.off
  have he := exp_pos (m.σ p x)
  convert div_nonneg (hn _ (interior_subset hx)) (mul_nonneg (sq_nonneg (m.B x)) he.le) using 1
  unfold Form.den Form.L
  field_simp

theorem drift_product (h : Band m p l r) (hs : S ∈ Nest m.field p) (hi : proj S ⊆ Ioo l r)
    (hn : ∀ x ∈ proj S, 0 ≤ d*m.test c x) (hu : u ∈ proj S) :
    0 ≤ m.g p u * (d*p.1*m.drift p c u) := by
  have hm := h.drift_mono hs hi hn
  have ha := focus_mem hs h.off
  rcases lt_trichotomy u (slope p) with hv|hv|hv
  · have hg := neg_of_mul_pos_right (h.restores_g (hi hu) hv.ne) (sub_nonpos.mpr hv.le)
    have hh := hm hu ha hv.le
    simp only [h.drift_base,mul_zero] at hh
    exact mul_nonneg_of_nonpos_of_nonpos hg.le hh
  · simp [hv,h.atG]
  · have hg := pos_of_mul_pos_right (h.restores_g (hi hu) hv.ne') (sub_nonneg.mpr hv.le)
    have hh := hm ha hu hv.le
    simp only [h.drift_base,mul_zero] at hh
    exact mul_nonneg hg.le hh

theorem clock_sign (h : Band m p l r) (hu : u ∈ Ioo l r) :
    0 < m.rate p (slope p) * m.rate p u := by
  let f := fun x => m.rate p (slope p) * m.rate p x
  have hc : ContinuousOn f (Ioo l r) := continuousOn_const.mul h.smooth_rate.continuousOn
  have hp : 0 < f (slope p) := by simpa only [f,sq] using sq_pos_of_ne_zero (h.rate_ne h.mem)
  by_contra! hn
  obtain ⟨x,hx,hz⟩ := isPreconnected_Ioo.intermediate_value hu h.mem hc
    (show (0:ℝ) ∈ Icc (f u) (f (slope p)) from ⟨hn,hp.le⟩)
  exact mul_ne_zero (h.rate_ne h.mem) (h.rate_ne hx) hz

end Band

end Four
end PositiveCycles
