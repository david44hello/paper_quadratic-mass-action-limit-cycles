/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.TwoMolecules.Angular
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination

/-! # The derivative of a quadratic field at a simple zero

Compose the real derivative with the identification of the plane with
the complex numbers. A nonsingular Jacobian makes this derivative a
real continuous linear equivalence.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Slices

def derivativeFactor (f : Field) (p z : Point) : ℂ :=
  plane (f.P.slope p (z-p), f.Q.slope p (z-p))

theorem field_differential (f : Field) (p v : Point) :
    fderiv ℝ f.eval p v = (f.P.slope p v, f.Q.slope p v) := by
  let γ := fun t : ℝ => p + t • v
  have hγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have h₀ : γ 0 = p := by simp [γ]
  have hd := (f.smooth.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
  have he : HasDerivAt (f.eval ∘ γ) (f.P.slope (γ 0) v, f.Q.slope (γ 0) v) 0 :=
    (Examples.Isolation.quad_deriv f.P hγ).prodMk (Examples.Isolation.quad_deriv f.Q hγ)
  simpa only [h₀] using hd.unique he

variable {f : Field} {p : Point}

theorem nonsingular (hd : f.det p ≠ 0) :
    Function.Bijective (fderiv ℝ f.eval p) := by
  let A := (fderiv ℝ f.eval p).toLinearMap
  have hinj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change fderiv ℝ f.eval p v = 0 at hv
    rw [field_differential, Prod.ext_iff] at hv
    simp only [Quad.slope, Prod.fst_zero, Prod.snd_zero] at hv
    have hx : f.det p * v.1 = 0 := by
      unfold Field.det
      linear_combination f.Q.dy p * hv.1 - f.P.dy p * hv.2
    have hy : f.det p * v.2 = 0 := by
      unfold Field.det
      linear_combination f.P.dx p * hv.2 - f.Q.dx p * hv.1
    exact Prod.ext ((mul_eq_zero.mp hx).resolve_left hd) ((mul_eq_zero.mp hy).resolve_left hd)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

theorem derivative_equiv (hd : f.det p ≠ 0) :
    ∃ L : Point ≃L[ℝ] ℂ, HasFDerivAt (fun z => plane (f.eval z)) L.toContinuousLinearMap p ∧
      ∀ z, L (z-p) = derivativeFactor f p z := by
  let A := LinearEquiv.ofBijective (fderiv ℝ f.eval p).toLinearMap (nonsingular hd)
  refine ⟨A.toContinuousLinearEquiv.trans Complex.equivRealProdCLM.symm, ?_, ?_⟩
  · exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp p
      (f.smooth.differentiable (by simp) p).hasFDerivAt
  · intro z
    change plane (fderiv ℝ f.eval p (z-p)) = _
    rw [field_differential]
    rfl

theorem factor_ne (hd : f.det p ≠ 0) {z : Point} (hz : z ≠ p) :
    derivativeFactor f p z ≠ 0 := by
  obtain ⟨L, _, he⟩ := derivative_equiv hd
  rw [← he, ne_eq, map_eq_zero_iff L L.injective]
  exact sub_ne_zero.mpr hz

end Coverage
end PositiveCycles
