/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Balance.Level
public import PositiveCycles.Balance.Matched
import Mathlib.Tactic.Linarith

/-! # No gap in the quartic levels of an occupied half-line

The use of polynomial levels allows coincidences between zeros of the
restoring term and the unshifted damping primitive. -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Balance

open Cherkas

variable {f : Field} {p q : Point} {a l h : ℝ} {x z : ℝ → ℝ}

theorem no_sign (hf : Regular f p q) (ha : a = p.1 ∨ a = q.1)
    (o : Oval f a l h x z) {c k : ℝ} (hk : k ≠ 0)
    (hs : ∀ u, 0 < a*u → 0 ≤ k*level f c u) : False := by
  by_cases hc : c = 0
  · subst c
    obtain ⟨u,v,hu,hv,h₁,h₂,he,_⟩ := matched hf ha o hk
    exact not_flat hf ha hk h₁ h₂ (test_mono hf.1 hs hu hv) he
  obtain ⟨u,v,hu,hv,h₁,h₂,he,hlt⟩ :=
    matched hf ha o (mul_ne_zero (mul_ne_zero hk (focus_ne hf.1 ha)) hc)
  have huv := (h₁.trans h₂).le
  have hm := test_mono hf.1 hs hu hv (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  rw [test,test,he] at hm
  linarith only [hm,hlt]

theorem changes (hf : Regular f p q) (ha : a = p.1 ∨ a = q.1)
    (o : Oval f a l h x z) (c : ℝ) :
    (∃ u : ℝ, 0 < a*u ∧ level f c u < 0) ∧ ∃ v : ℝ, 0 < a*v ∧ 0 < level f c v := by
  constructor
  · by_contra! hn
    exact no_sign (c := c) hf ha o one_ne_zero (fun u hu => by simpa using hn u hu)
  · by_contra! hn
    exact no_sign (c := c) hf ha o (neg_ne_zero.mpr one_ne_zero)
      (fun u hu => by simpa using hn u hu)

end Balance
end PositiveCycles
