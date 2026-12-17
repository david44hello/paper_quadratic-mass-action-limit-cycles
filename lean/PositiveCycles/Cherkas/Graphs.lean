/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Definitions

/-! # Two branches matched by their common height -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

/-- The height variable is the sum of the velocity and the unshifted primitive. -/
structure Graph (f : Field) (a l h : ℝ) (x : ℝ → ℝ) : Prop where
  low : l < primitive f a
  high : primitive f a < h
  cont : ContinuousOn x (Icc l h)
  start : x l = a
  finish : x h = a
  side : ∀ y ∈ Icc l h, 0 < a*x y
  slope : ∀ y ∈ Ioo l h, HasDerivAt x ((primitive f (x y)-y)/force f (x y)) y

structure Oval (f : Field) (a l h : ℝ) (x z : ℝ → ℝ) : Prop where
  left : Graph f a l h x
  right : Graph f a l h z
  lt : ∀ y ∈ Ioo l h, x y < a
  gt : ∀ y ∈ Ioo l h, a < z y

def Nested (f : Field) (a : ℝ) : Prop :=
  ∃ l h L H x z X Z, Oval f a l h x z ∧ Oval f a L H X Z ∧
    L < l ∧ h < H ∧ ∀ y ∈ Icc l h, X y < x y ∧ z y < Z y

end Cherkas
end PositiveCycles
