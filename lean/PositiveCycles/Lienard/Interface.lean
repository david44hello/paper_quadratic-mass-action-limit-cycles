/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Definitions
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Uniqueness comparison for the generalized Liénard reduction

The ratio is required to be monotone separately on the two sides of
the equilibrium. No value at its pole is used. Time may be rescaled
by a different positive continuous function on each curve.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard

def ratio (F g : ℝ → ℝ) (u : ℝ) : ℝ := deriv F u / g u

structure Strip (l a r : ℝ) (F g : ℝ → ℝ) : Prop where
  left : l < a
  right : a < r
  smoothF : ContDiffOn ℝ 1 F (Ioo l r)
  smoothG : ContDiffOn ℝ 1 g (Ioo l r)
  atF : F a = 1
  atG : g a = 0
  restoring : ∀ u ∈ Ioo l r, u ≠ a → 0 < (u-a)*g u
  focus : (deriv F a)^2 < 4*deriv g a
  monotonicity :
    (deriv F a < 0 ∧ StrictMonoOn (ratio F g) (Ioo l a) ∧ StrictMonoOn (ratio F g) (Ioo a r)) ∨
    (0 < deriv F a ∧ StrictAntiOn (ratio F g) (Ioo l a) ∧ StrictAntiOn (ratio F g) (Ioo a r))

structure Curve (l a r : ℝ) (F g u z rate : ℝ → ℝ) (T : ℝ) : Prop where
  period : 0 < T
  periodicU : Function.Periodic u T
  periodicZ : Function.Periodic z T
  continuous_rate : Continuous rate
  positive_rate : ∀ t, 0 < rate t
  inside : ∀ t, u t ∈ Ioo l r
  regular : ∀ t, (u t,z t) ≠ (a,0)
  du : ∀ t, HasDerivAt u (rate t * (F (u t) - Real.exp (z t))) t
  dz : ∀ t, HasDerivAt z (rate t * g (u t)) t

def Comparison : Prop :=
  ∀ {l a r : ℝ} {F g : ℝ → ℝ}, Strip l a r F g →
    ∀ {u z rate : ℝ → ℝ} {T : ℝ}, Curve l a r F g u z rate T →
    ∀ {v w speed : ℝ → ℝ} {S : ℝ}, Curve l a r F g v w speed S →
      ∃ t s, u t = v s ∧ z t = w s

end Lienard
end PositiveCycles
