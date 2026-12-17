/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Stability.Basin
public import PositiveCycles.Stability.Floquet

/-! # Simple first returns, Floquet eigenvectors and orbital asymptotic stability

The theorems `Stability.attracting` and `Stability.repelling` convert the
integral signs to a genuine first return in the original field and to
a basin of attraction in the contracting time direction.
`Stability.FirstReturn.floquet` gives the two independent eigenvectors
of the derivative of the flow over one least positive period. -/
