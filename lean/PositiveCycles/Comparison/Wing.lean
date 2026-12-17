/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Sign
public import PositiveCycles.Lienard.Match
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Radial coordinates on the two sides of a focus

The height y is unshifted. The primitive equals −C−A, so the signed
velocity at height y is y+C+A. Radius increases away from the focus.
Only a compact interval containing the given curves is needed. -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

structure Wing (C : ℝ) where
  M : ℝ
  A : ℝ → ℝ
  D : ℝ → ℝ
  B : ℝ → ℝ
  G : ℝ → ℝ
  Z : ℝ → ℝ
  bound : 0 < M
  atA : A 0 = 0
  atB : B 0 = 0
  atG : G 0 = 0
  dA : ∀ r ∈ Icc 0 M, HasDerivAt A (D r) r
  dG : ∀ r ∈ Icc 0 M, HasDerivAt G (B r) r
  cD : ContinuousOn D (Icc 0 M)
  cB : ContinuousOn B (Icc 0 M)
  positive : ∀ r ∈ Ioc 0 M, 0 < B r
  coeff : ∀ r ∈ Ioc 0 M, Z r * B r = (C + A r) * D r

/-- A branch traced out as a graph over its height. -/
structure Leg {C : ℝ} (W : Wing C) (l h : ℝ) (x : ℝ → ℝ) : Prop where
  low : l < -C
  high : -C < h
  cont : ContinuousOn x (Icc l h)
  start : x l = 0
  finish : x h = 0
  inside : ∀ y ∈ Ioo l h, x y ∈ Ioc 0 W.M
  slope : ∀ y ∈ Ioo l h, HasDerivAt x (-(y+C+W.A (x y))/W.B (x y)) y

/-- The inner of two disjoint graphs on one side. -/
structure Layers {C : ℝ} (W : Wing C) (l h L H : ℝ) (x X : ℝ → ℝ) : Prop where
  inner : Leg W l h x
  outer : Leg W L H X
  low : L < l
  high : h < H
  strict : ∀ y ∈ Icc l h, x y < X y

variable {C l h : ℝ} {W : Wing C} {x : ℝ → ℝ}

namespace Wing
variable (W : Wing C)

theorem cA : ContinuousOn W.A (Icc 0 W.M) :=
  fun r hr => (W.dA r hr).continuousAt.continuousWithinAt

theorem cG : ContinuousOn W.G (Icc 0 W.M) :=
  fun r hr => (W.dG r hr).continuousAt.continuousWithinAt

theorem cZ : ContinuousOn W.Z (Ioc 0 W.M) := by
  have he : EqOn W.Z (fun r => (C + W.A r)*W.D r / W.B r) (Ioc 0 W.M) :=
    fun r hr => (eq_div_iff (W.positive r hr).ne').mpr (W.coeff r hr)
  exact (ContinuousOn.div (((continuousOn_const.add W.cA).mul W.cD).mono Ioc_subset_Icc_self)
    (W.cB.mono Ioc_subset_Icc_self) (fun r hr => (W.positive r hr).ne')).congr he

end Wing

namespace Leg
variable (g : Leg W l h x)
include g

theorem length : l < h := g.low.trans g.high

theorem maps : MapsTo x (Icc l h) (Icc 0 W.M) := by
  intro y hy
  rcases hy.1.eq_or_lt with rfl|h₁
  · rw [g.start]
    exact left_mem_Icc.mpr W.bound.le
  rcases hy.2.eq_or_lt with rfl|h₂
  · rw [g.finish]
    exact left_mem_Icc.mpr W.bound.le
  exact Ioc_subset_Icc_self (g.inside y ⟨h₁,h₂⟩)

theorem change (y : ℝ) (hy : y ∈ Ioo l h) :
    HasDerivAt (fun s => W.G (x s)) (-(y+C+W.A (x y))) y := by
  have hi := g.inside y hy
  simpa only [mul_div_cancel₀ _ (W.positive _ hi).ne'] using!
    (W.dG _ (Ioc_subset_Icc_self hi)).comp y (g.slope y hy)

end Leg

end Comparison
end PositiveCycles
