/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Wronskian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-! # The direction of strict comparison is the same on all pole-free intervals -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

namespace Form

variable (m : Form)

theorem deriv_A (u : ℝ) : HasDerivAt m.A (m.A' u) u := by
  have h := hasDerivAt_id' u
  convert ((h.const_mul m.b02).const_sub m.b10).sub (h.mul
    ((h.const_mul m.a02).const_sub m.a10)) using 1
  · rfl
  unfold A'
  ring

theorem deriv_B (u : ℝ) : HasDerivAt m.B (m.B' u) u := by
  have h := hasDerivAt_id' u
  have h₂ := h.pow 2
  have hj := ((h.const_mul m.a11).const_add m.a20).add (h₂.const_mul m.a02)
  have hk := ((h.const_mul m.b11).const_add m.b20).add (h₂.const_mul m.b02)
  convert (h.mul hj).sub hk using 1
  · rfl
  unfold B'
  simp only [Pi.add_apply,Pi.pow_apply]
  ring

theorem deriv_D (r : ℝ) : HasDerivAt m.D (m.D' r) r := by
  have h := (hasDerivAt_id' r).sub_const r
  have he : m.D = fun u => m.D r + (u-r)*m.D' r + (u-r)^2*m.D₂ :=
    funext (m.D_expansion r)
  rw [he]
  convert ((h.mul_const (m.D' r)).const_add (m.D r)).add ((h.pow 2).mul_const m.D₂)
    using 1
  simp

theorem deriv_N (r : ℝ) : HasDerivAt m.N (m.N' r) r := by
  have hx := hasDerivAt_id' r
  have h := hx.sub_const r
  have he : m.N = fun u => m.N r + (u-r)*m.N' r +
      (u-r)^2*(m.N₃*u+(2*r*m.N₃+m.N₂)) := funext (m.N_expansion r)
  rw [he]
  convert ((h.mul_const (m.N' r)).const_add (m.N r)).add
    ((h.pow 2).mul ((hx.const_mul m.N₃).add_const (2*r*m.N₃+m.N₂))) using 1
  simp [Pi.pow_apply]

def ratio (u : ℝ) := m.N u / m.D u

variable {m} {I K : Set ℝ} {r a : ℝ}

theorem deriv_ratio (hd : m.D r ≠ 0) :
    HasDerivAt m.ratio (m.W r/(m.D r)^2) r := by
  convert (m.deriv_N r).div (m.deriv_D r) hd using 1
  · rfl
  unfold W
  ring

def Increasing (m : Form) : Prop :=
  ∀ S : Set ℝ, Convex ℝ S → (∀ u ∈ S, m.D u ≠ 0) → StrictMonoOn m.ratio S

def Decreasing (m : Form) : Prop :=
  ∀ S : Set ℝ, Convex ℝ S → (∀ u ∈ S, m.D u ≠ 0) → StrictAntiOn m.ratio S

theorem TwoIntervals.monotonicity (h : TwoIntervals m I K) (ha : m.D a = 0)
    (ha' : m.D' a ≠ 0) : m.Increasing ∨ m.Decreasing := by
  rcases h.W_sign ha ha' with hp|hn
  · left
    intro S hs hd
    apply strictMonoOn_of_deriv_pos hs
      (fun u hu => (deriv_ratio (hd u hu)).continuousAt.continuousWithinAt)
    intro u hu
    have he := hd u (interior_subset hu)
    rw [(deriv_ratio he).deriv]
    exact div_pos (hp u) (sq_pos_of_ne_zero he)
  · right
    intro S hs hd
    apply strictAntiOn_of_deriv_neg hs
      (fun u hu => (deriv_ratio (hd u hu)).continuousAt.continuousWithinAt)
    intro u hu
    have he := hd u (interior_subset hu)
    rw [(deriv_ratio he).deriv]
    exact div_neg_of_neg_of_pos (hn u) (sq_pos_of_ne_zero he)

end Form

end Four
end PositiveCycles
