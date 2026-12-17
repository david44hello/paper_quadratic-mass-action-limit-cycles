/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.FrameOrbit
public import PositiveCycles.Examples.Conjugacy
public import PositiveCycles.Examples.TimeReverse
public import PositiveCycles.Examples.VaryRates
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two fixed annuli for independent variations of the rates -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Set Filter Topology

variable {k : ℝ}

theorem pull_neg (k : ℝ) (w : Point) : pull k (-w) = -pull k w := by
  apply Prod.ext
  · rfl
  · simp only [pull,Prod.fst_neg,Prod.snd_neg]
    ring

def directFrame (hb : B k ≠ 0) : Frame where
  e := chartHomeo hb
  L := pull k
  cont := by unfold pull; fun_prop
  zero := by simp [pull]
  odd := pull_neg k
  deriv := inv_deriv k

def reflection : Point ≃ₜ Point where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_twice
  right_inv := reflect_twice
  continuous_toFun := by unfold reflect; fun_prop
  continuous_invFun := by unfold reflect; fun_prop

theorem reflect_deriv {γ : ℝ → Point} {w : Point} {t : ℝ} (h : HasDerivAt γ w t) :
    HasDerivAt (reflect ∘ γ) (-w) t :=
  ((vel_fst h).const_sub 3).prodMk ((vel_snd h).const_sub 5)

def otherFrame (hb : B k ≠ 0) : Frame where
  e := reflection.trans (chartHomeo hb)
  L := fun w => -pull k w
  cont := by unfold pull; fun_prop
  zero := by simp [pull]
  odd := by intro w; rw [pull_neg]
  deriv := fun h => reflect_deriv (inv_deriv k h)

theorem direct_persists (hk : ExactEight k) (hb : B k ≠ 0) :
    ∀ᶠ r in 𝓝 (ratesAt k), (directFrame hb).controls (varying r) := by
  apply Frame.persists _ _ varying_eval varying_trace
  · intro z
    change pull k ((varying (ratesAt k)).eval (chart k z)) = _
    rw [varying_exact,hk.transport,pull_push hb]
  · intro z
    rw [varying_exact]
    exact trace_chart (by linarith [hk.parameter.1]) hb z

theorem other_persists (hk : ExactEight k) (hb : B k ≠ 0) :
    ∀ᶠ r in 𝓝 (ratesAt k), (otherFrame hb).controls (reverseField (varying r)) := by
  apply Frame.persists _ (fun r => reverseField (varying r))
  · simp only [reverse_eval]
    exact varying_eval.neg
  · simp only [reverse_trace]
    exact varying_trace.neg
  · intro z
    change -pull k ((reverseField (varying (ratesAt k))).eval (chart k (reflect z))) = _
    rw [varying_exact,reverse_eval,pull_neg,neg_neg,hk.transport,pull_push hb,symmetric]
  · intro z
    change (reverseField (varying (ratesAt k))).trace (chart k (reflect z)) = _
    rw [varying_exact,reverse_trace,trace_chart (by linarith [hk.parameter.1]) hb,trace_reflect,
      neg_neg]

end PositiveCycles.Examples
