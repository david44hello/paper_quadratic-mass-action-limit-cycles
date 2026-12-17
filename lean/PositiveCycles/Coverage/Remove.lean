/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Product
public import PositiveCycles.Coverage.FactorLimit
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap

/-! # Removing all simple zeros of a quadratic field

The quotient extends over each zero by the reciprocal of the product
of the other factors there. Its global logarithm exists because the
entire real plane is contractible.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Slices
open scoped Classical

def residual (f : Field) (E : Finset Point) (z : Point) : ℂ :=
  if z ∈ E then 1 / jacProduct f (E.erase z) z else plane (f.eval z) / jacProduct f E z

variable {f : Field} {E : Finset Point} {p : Point}

theorem erased_ne (hs : ∀ z ∈ E, f.det z ≠ 0) (p : Point) :
    jacProduct f (E.erase p) p ≠ 0 :=
  product_ne (fun z hz => hs z (Finset.mem_of_mem_erase hz)) (Finset.notMem_erase _ _)

theorem residual_ne (hE : ∀ z, Equilibrium f z ↔ z ∈ E)
    (hs : ∀ z ∈ E, f.det z ≠ 0) (p : Point) : residual f E p ≠ 0 := by
  by_cases hp : p ∈ E
  · simp only [residual, hp, ↓reduceIte]
    exact div_ne_zero one_ne_zero (erased_ne hs p)
  · simp only [residual, hp, ↓reduceIte]
    refine div_ne_zero ?_ (product_ne hs hp)
    exact fun he => hp ((hE p).mp (plane_injective (show plane (f.eval p) = plane 0 from he)))

theorem residual_eq (hE : ∀ z, Equilibrium f z ↔ z ∈ E)
    (hs : ∀ z ∈ E, f.det z ≠ 0) (p : Point) :
    plane (f.eval p) = residual f E p * jacProduct f E p := by
  by_cases hp : p ∈ E
  · rw [product_at_root f hp, mul_zero, show f.eval p = 0 from (hE p).mpr hp]
    rfl
  · simp only [residual, hp, ↓reduceIte, div_mul_cancel₀ _ (product_ne hs hp)]

theorem residual_continuous (hE : ∀ z, Equilibrium f z ↔ z ∈ E)
    (hs : ∀ z ∈ E, f.det z ≠ 0) : Continuous (residual f E) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  rw [continuousAt_iff_punctured_nhds]
  by_cases hp : p ∈ E
  · have hh := (factor_limit ((hE p).mpr hp) (hs p hp)).div
      (((continuous_product f (E.erase p)).tendsto p).mono_left nhdsWithin_le_nhds) (erased_ne hs p)
    rw [show residual f E p = 1 / jacProduct f (E.erase p) p by simp [residual, hp]]
    refine hh.congr' ?_
    filter_upwards [other_roots E p] with z hz
    change plane (f.eval z) / derivativeFactor f p z / jacProduct f (E.erase p) z = residual f E z
    simp only [residual, hz, ↓reduceIte, ← div_mul_eq_div_div, jacProduct]
    rw [Finset.mul_prod_erase _ (fun y => derivativeFactor f y z) hp]
  · have hh := ((plane_continuous.comp f.smooth.continuous).continuousAt.div
      (continuous_product f E).continuousAt (product_ne hs hp)).tendsto
    rw [show residual f E p = plane (f.eval p) / jacProduct f E p by simp [residual, hp]]
    refine (hh.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [other_roots E p] with z hz
    simp [residual, hz]

theorem factor_all (hE : ∀ z, Equilibrium f z ↔ z ∈ E)
    (hs : ∀ z ∈ E, f.det z ≠ 0) :
    ∃ g : Point → ℂ, Continuous g ∧ ∀ z, plane (f.eval z) =
      Complex.exp (g z) * ∏ p ∈ E, derivativeFactor f p z := by
  let path : C(Point, {w : ℂ // w ≠ 0}) :=
    ⟨fun z => ⟨_, residual_ne hE hs z⟩, (residual_continuous hE hs).subtype_mk _⟩
  obtain ⟨g, ⟨_, hg⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts path 0
    (Complex.log (residual f E 0)) (Subtype.ext (Complex.exp_log (residual_ne hE hs 0)))
  refine ⟨g, g.continuous, fun z => ?_⟩
  have he : Complex.exp (g z) = residual f E z := congrArg Subtype.val (congrFun hg z)
  rw [he]
  exact residual_eq hE hs z

end Coverage
end PositiveCycles
