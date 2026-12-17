/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Vertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # A weighted maximum bounds every point in an actual periodic image -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Envelope
open Set Filter Topology Plane Cherkas Escape GraphFrame Profiles Real

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

open Examples (vel_fst vel_snd)

def test (f : Field) (a : ℝ) (w : Point) :=
  potential f a w.1 * exp (-vertical f a w)

theorem test_deriv (hf : Canonical f p q) {γ : ℝ → Point} {t : ℝ}
    (hx : 0 < a*(γ t).1)
    (hd : HasDerivAt γ ((γ t).2, -force f (γ t).1 - damp f (γ t).1*(γ t).2) t) :
    HasDerivAt (test f a ∘ γ)
      (force f (γ t).1*((γ t).2-potential f a (γ t).1)*exp (-vertical f a (γ t))) t := by
  have hh : HasDerivAt (vertical f a ∘ γ) (force f (γ t).1) t := by
    have he := (primitive_deriv hf (right_ne_zero_of_mul hx.ne')).comp t (vel_fst hd)
    convert! ((vel_snd hd).add he).const_sub (primitive f a) using 1
    ring
  convert! ((potential_deriv f hx).comp t (vel_fst hd)).mul hh.neg.exp using 1
  simp only [Function.comp_apply,Pi.neg_apply]
  ring

variable {K M : ℝ}

theorem at_max (hf : Canonical f p q) (ha : a = p.1 ∨ a = q.1)
    (hm : 0 < M) (hk : ∀ y, 0 < a*y → primitive f a-primitive f y ≤ K*radius f a y)
    {w : Point} (hx : 0 < a*w.1) (hb : |vertical f a w| ≤ M)
    (he : force f w.1*(w.2-potential f a w.1)*exp (-vertical f a w) = 0) :
    potential f a w.1 ≤ 2*K^2+2*M := by
  by_cases hu : w.1 = a
  · rw [hu]
    simp only [potential,intervalIntegral.integral_same]
    positivity
  have hn := right_ne_zero_of_mul ((restoring hf ha).2 _ hx hu).ne'
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_right (exp_pos _).ne')).resolve_left hn)
  have hr : (radius f a w.1)^2 = 2*potential f a w.1 :=
    sq_sqrt (mul_nonneg (by norm_num) (GraphFrame.potential_nonneg hf ha hx))
  have h := (abs_le.mp hb).1
  unfold vertical at h
  linarith only [h,hh,hk _ hx,hr,sq_nonneg (K-radius f a w.1/2)]

theorem bound_circuit (hf : Canonical f p q) (ha : a = p.1 ∨ a = q.1)
    (hm : 0 < M) (hk : ∀ y, 0 < a*y → primitive f a-primitive f y ≤ K*radius f a y)
    (hc : Circuit (damp f) (force f) a C) (hb : ∀ w ∈ C, |vertical f a w| ≤ M) :
    ∀ w ∈ C, potential f a w.1 ≤ (2*K^2 + 2*M) * exp (2*M) := by
  obtain ⟨γ,T,hT,per,rfl,hx,hd,_⟩ := hc
  have he := fun t => test_deriv hf (hx t) (hd t)
  have hcont : Continuous (test f a ∘ γ) :=
    continuous_iff_continuousAt.mpr fun t => (he t).continuousAt
  have hcmp := (per.comp (test f a)).compact_of_continuous hT.ne' hcont
  obtain ⟨_,⟨t,rfl⟩,hg⟩ := hcmp.exists_isGreatest (range_nonempty _)
  have hmax : IsLocalMax (test f a ∘ γ) t :=
    Eventually.of_forall fun s => hg (mem_range_self s)
  have ht := hb _ (mem_range_self t)
  have hh := at_max hf ha hm hk (hx t) ht (hmax.hasDerivAt_eq_zero (he t))
  rintro _ ⟨s,rfl⟩
  have hs := hb _ (mem_range_self s)
  have hi : test f a (γ s) ≤ test f a (γ t) := hg (mem_range_self s)
  unfold test at hi
  have hu := mul_le_mul_of_nonneg_right hi (exp_pos (vertical f a (γ s))).le
  rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one,mul_assoc,← exp_add] at hu
  refine hu.trans (mul_le_mul hh (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity))
  linarith only [(abs_le.mp hs).2,(abs_le.mp ht).1]

theorem potential_bound (hf : Canonical f p q) (hz : z = p ∨ z = q)
    (ho : Occupied f z) (hb : 0 < f.Q.xy) (he : Balance.atZero f ≠ Balance.atInfinity f) :
    ∃ B > (0:ℝ), ∀ C ∈ Nest f z, ∀ w ∈ C, potential f z.1 w.1 ≤ B := by
  obtain ⟨M,hm,hB⟩ := vertical_bound hf hz ho hb he
  obtain ⟨K,_,hk⟩ := linear_majorant hf hz ho hb
  refine ⟨(2*K^2+2*M)*exp (2*M),by positivity,fun C hc w hw => ?_⟩
  exact bound_circuit hf (at_focus hz) hm hk (circuit hf hc) (hB C hc)
    (chart f w) (mem_image_of_mem _ hw)

end PositiveCycles.Envelope
