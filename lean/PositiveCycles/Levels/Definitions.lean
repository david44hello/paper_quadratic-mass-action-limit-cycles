/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Balance.Middle
public import PositiveCycles.Cherkas.Restoring

/-! # A half-line selected by the two endpoint levels -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Levels

open Cherkas Balance

def span (f : Field) := atInfinity f - atZero f
def P (f : Field) (c x : ℝ) := span f * level f c x
def Z (f : Field) (x : ℝ) := W2 f x * R f x / W4 f x
def Middle (f : Field) (c : ℝ) := c ∈ Set.uIoo (atZero f) (atInfinity f)

/-- Sign information on the half-line of a chosen focus.
The last field measures strict order in the direction of increasing
absolute abscissa, oriented by the difference of endpoint levels. -/
structure Selected (f : Field) (a : ℝ) : Prop where
  zero_pos : 0 < atZero f
  infinity_pos : 0 < atInfinity f
  distinct : span f ≠ 0
  focus : ∀ c, P f c a < 0
  inner : ∀ {x}, 0 < a*x → (x-a)*x < 0 → 0 < span f * (Z f x - atZero f)
  outer : ∀ {x}, 0 < a*x → 0 < (x-a)*x → span f * (Z f x - atInfinity f) < 0
  match_level : ∀ {x y}, 0 < a*x → 0 < a*y → x < a → a < y →
    Z f x = Z f y → Middle f (Z f x)
  order : ∀ {x y}, 0 < a*x → 0 < a*y → x < y → 0 < (x-a)*(y-a) →
    (Middle f (Z f x) ∨ Middle f (Z f y)) → 0 < a * span f * (Z f y - Z f x)

end Levels
end PositiveCycles
