/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.Interface
import Mathlib.Tactic.FinCases

/-! # The two six-tuples give exact coordinates on quadratic fields -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology
open scoped ContDiff

theorem ofCoeffs_coeffs (f : Field) : ofCoeffs f.coeffs = f := rfl

theorem coeffs_ofCoeffs (c : Coords) : (ofCoeffs c).coeffs = c := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

theorem continuous_ofCoeffs : Continuous ofCoeffs := by
  apply continuous_induced_rng.mpr
  rw [show Field.coeffs ∘ ofCoeffs = id from funext coeffs_ofCoeffs]
  exact continuous_id

end PositiveCycles
