/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Generic.Density
public import PositiveCycles.Generic.Real

/-! # Density and real parity for transverse pairs of conics

The leading binary resultant excludes common points at infinity.
The discriminant of the homogeneous determinant pencil detects exactly
the common projective zeros with dependent gradients. A singular
member of each regular pencil splits into lines, each contributing
two distinct intersections. Complex conjugation gives real parity.
-/

@[expose] public section
namespace PositiveCycles

open Set Conics

theorem generic_dense : Dense {f : Field | Generic f} := by
  obtain ⟨P,hp⟩ := test_product
  simp only [show {f : Field | Generic f} = {f : Field | MvPolynomial.eval (coords f) P ≠ 0}
    from Set.ext fun f => hp f]
  exact dense_nonzero P examplePair ((hp _).mp example_generic)

end PositiveCycles
