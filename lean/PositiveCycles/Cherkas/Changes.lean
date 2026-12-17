/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Variation
public import PositiveCycles.Cherkas.Circuits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Both signs of the damping polynomial on every circuit -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

open Examples
variable {f : Field} {p q : Point} {a k : ℝ} {C : Orbit}

theorem no_fixed_sign (ha : a ≠ 0) (hc : Circuit (damp f) (force f) a C)
    (h₀ : 0 < f.Q.yy) (hk : k ≠ 0) (hs : ∀ z ∈ C, 0 ≤ k*W2 f z.1) : False := by
  obtain ⟨z,T,hT,hz,rfl,hx,hd,hv⟩ := hc
  let E (p : Point) := (-a*k)*energy f a p
  let D (t : ℝ) := (k*W2 f (z t).1)*(a/(z t).1)*H f (z t).1*(z t).2^2
  have he (t : ℝ) : HasDerivAt (E ∘ z) (D t) t := by
    convert! (energy_deriv (hx t) (hd t)).const_mul (-a*k) using 1
    unfold D damp
    ring
  have hp (t : ℝ) : 0 ≤ D t := by
    have h := div_pos_iff.mpr (mul_pos_iff.mp (hx t))
    exact mul_nonneg (mul_nonneg (mul_nonneg (hs _ (mem_range_self t)) h.le)
      (H_pos f (right_ne_zero_of_mul (hx t).ne')).le) (sq_nonneg _)
  have hc' : Continuous (fun t => (z t).2) :=
    continuous_iff_continuousAt.mpr fun t => (vel_snd (hd t)).continuousAt
  obtain ⟨t,ht,hw⟩ := moving (x := fun t => (z t).1) (fun t => vel_fst (hd t)) hc' hv h₀
  have hn := right_ne_zero_of_mul (hx t).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hk hw) (div_ne_zero ha hn))
    (H_pos f hn).ne') (pow_ne_zero 2 ht) (periodic_mono hT (hz.comp E) he hp t)

theorem changes (ha : a ≠ 0) (hc : Circuit (damp f) (force f) a C) (h₀ : 0 < f.Q.yy) :
    (∃ z ∈ C, W2 f z.1 < 0) ∧ (∃ z ∈ C, 0 < W2 f z.1) := by
  constructor
  · by_contra! h
    exact no_fixed_sign ha hc h₀ one_ne_zero (fun z hz => by simpa using h z hz)
  · by_contra! h
    exact no_fixed_sign ha hc h₀ (neg_ne_zero.mpr one_ne_zero) (fun z hz => by simpa using h z hz)

theorem positive_mixed (h : Plane.Canonical f p q)
    (hl : Two (damp f) (force f) p.1) (hr : Two (damp f) (force f) q.1) : 0 < f.Q.xy := by
  obtain ⟨_,_,h₁,_⟩ := hl
  obtain ⟨_,_,h₂,_⟩ := hr
  obtain ⟨z,hz,hn⟩ := (changes h.ordered.1.ne h₁ h.power.1).1
  obtain ⟨w,hw,hm⟩ := (changes h.ordered.2.ne' h₂ h.power.1).1
  obtain ⟨γ,_,_,_,rfl,ha,_⟩ := h₁
  obtain ⟨η,_,_,_,rfl,hb,_⟩ := h₂
  obtain ⟨s,rfl⟩ := hz
  obtain ⟨t,rfl⟩ := hw
  have hx := neg_of_mul_pos_right (ha s) h.ordered.1.le
  have hy := pos_of_mul_pos_right (hb t) h.ordered.2.le
  by_contra! hh
  unfold W2 at hn hm
  have hn' : 0 < f.Q.y*(γ s).1 := by
    linarith only [hn,h.power.1,mul_nonpos_of_nonpos_of_nonneg hh (sq_nonneg (γ s).1)]
  have hm' : 0 < f.Q.y*(η t).1 := by
    linarith only [hm,h.power.1,mul_nonpos_of_nonpos_of_nonneg hh (sq_nonneg (η t).1)]
  exact (neg_of_mul_pos_left hn' hx.le).not_ge (pos_of_mul_pos_left hm' hy.le).le

end Cherkas
end PositiveCycles
