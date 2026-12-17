/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.LoopLog
public import PositiveCycles.Crossings
public import PositiveCycles.Invariant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # One-sided ray crossings certify a bounded component -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Slices

variable {f : Field} {C : Orbit} {γ : ℝ → Point} {T : ℝ} {p q : Point}

open Real

theorem transfer_angle {u a : ℝ → ℝ} {x : ℝ} (hu : Up u x) (ha : Continuous a)
    (hx : a x = 0) (h : ∀ t, ∃ r : ℝ, 0 < r ∧ u t = r * sin (a t)) : Up a x := by
  apply hu.transfer
  have hv : ∀ᶠ t in 𝓝 x, a t ∈ Ioo (-π) π :=
    ha.continuousAt.eventually (Ioo_mem_nhds (by rw [hx]; exact neg_lt_zero.mpr pi_pos)
      (by rw [hx]; exact pi_pos))
  filter_upwards [hv] with t ht
  obtain ⟨r, hr, he⟩ := h t
  rw [he]
  constructor
  · intro hn
    by_contra! hz
    exact hn.not_ge (mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi hz ht.2.le))
  · intro hn
    by_contra! hz
    exact hn.not_ge (mul_nonpos_of_nonneg_of_nonpos hr.le (sin_nonpos_of_nonpos_of_neg_pi_le hz ht.1.le))

theorem ray_obstruction {u : ℝ → ℂ} (hp : 0 < T) {x σ : ℝ} (hs : σ = 1 ∨ σ = -1)
    (hx : (u x).re < 0) (hy : (u x).im = 0)
    (hc : ∀ t, (u t).re < 0 → (u t).im = 0 → Up (fun s => σ * (u s).im) t) :
    ¬ LogLoop u T := by
  rintro ⟨g, hg, pg, eg⟩
  let a (t : ℝ) := σ * ((g x).im - (g t).im)
  have ha : Continuous a := by unfold a; fun_prop
  have pa : Function.Periodic a T := fun t => by simp only [a, pg t]
  have he (t) : u t = Complex.exp (g t - g x) * u x := by
    rw [Complex.exp_sub, ← eg x, div_mul_cancel₀ _ (Complex.exp_ne_zero _), eg]
  have hw (t) : ∃ r : ℝ, 0 < r ∧ σ * (u t).im = r * sin (a t) := by
    refine ⟨exp (g t - g x).re * -(u x).re, mul_pos (exp_pos _) (neg_pos.mpr hx), ?_⟩
    rw [he t, Complex.mul_im, hy, Complex.exp_im, Complex.sub_im]
    rcases hs with rfl | rfl <;> simp only [a, one_mul, neg_one_mul, sin_neg] <;>
      rw [show (g t).im - (g x).im = -((g x).im - (g t).im) by ring, sin_neg] <;> ring
  refine no_up ha pa hp (x := x) (by simp [a]) fun t ht => ?_
  have hn : σ ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have ht' : (g t).im - (g x).im = 0 := sub_eq_zero.mpr
    (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hn)).symm
  have hv : (u t).re < 0 := by
    rw [he t, Complex.mul_re, hy, Complex.exp_re, Complex.sub_im, ht', cos_zero,
      mul_one, mul_zero, sub_zero]
    exact mul_neg_of_pos_of_neg (exp_pos _) hx
  have hz : (u t).im = 0 := by
    rw [he t, Complex.mul_im, hy, Complex.exp_im, Complex.sub_im, ht', sin_zero]
    ring
  exact transfer_angle (hc t hv hz) ha ht hw

def axis (l : Line) (z : Point) := l.b * z.1 - l.a * z.2

def factor (l : Line) : ℂ := ⟨l.b, l.a⟩

theorem frame_re (l : Line) (z p : Point) :
    (factor l * (plane z - plane p)).re = axis l z - axis l p := by
  simp [factor, plane, axis]
  ring

theorem frame_im (l : Line) (z p : Point) :
    (factor l * (plane z - plane p)).im = l.eval z - l.eval p := by
  simp [factor, plane, Line.eval, Line.linear]
  ring

theorem left_ray {l : Line} {σ : ℝ} (hl : l.proper) (hC : PeriodicOrbit f C)
    (hs : σ = 1 ∨ σ = -1) (hp : p ∉ C) (hz : l.eval p = 0)
    (hx : ∃ x ∈ C, l.eval x = 0 ∧ axis l x < axis l p)
    (hc : ∀ x ∈ C, l.eval x = 0 → axis l x < axis l p → 0 < σ * l.linear (f.eval x)) :
    Inside C p := by
  obtain ⟨γ, T, hg, rfl⟩ := hC
  obtain ⟨_, ⟨t, rfl⟩, hx, hlt⟩ := hx
  apply inside_of_no_log hg hp
  intro ha
  have hn : factor l ≠ 0 := by
    intro h
    exact hl.elim (fun h' => h' (congrArg Complex.im h)) (fun h' => h' (congrArg Complex.re h))
  refine ray_obstruction hg.1 (x := t) hs ?_ ?_ ?_ ((LogLoop.const hn).mul ha)
  · rw [frame_re]
    exact sub_neg.mpr hlt
  · rw [frame_im, hx, hz, sub_zero]
  · intro s hr hi
    rw [frame_re] at hr
    rw [frame_im, hz, sub_zero] at hi
    simp only [frame_im, hz, sub_zero]
    exact up_of_pos ((l.derivative (hg.2.2.1 s)).const_mul σ) (by simp [hi])
      (hc _ (mem_range_self _) hi (sub_neg.mp hr))

end Slices
end PositiveCycles
