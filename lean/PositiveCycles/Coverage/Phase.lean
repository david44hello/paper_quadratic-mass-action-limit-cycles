/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Direction
public import PositiveCycles.Coverage.FactorLimit

/-! # The signed radial factor of an invertible derivative

Off the center the derivative agrees with the signed radius up to
multiplication by a function having a single continuous logarithm.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Slices

variable {f : Field} {p : Point}

theorem direction_phase (hd : f.det p ≠ 0) :
    ∃ g : Point → ℂ, ContinuousOn g {p}ᶜ ∧ ∀ z, z ≠ p →
      derivativeFactor f p z = Complex.exp (g z) * signedVector (Real.sign (f.det p)) (z-p) := by
  let v := fun z => signedVector (Real.sign (f.det p)) (z-p)
  let A := column f p
  have hA : A ≠ 0 := column_ne hd
  have hv : Continuous v := by
    refine plane_continuous.comp
      (show Continuous (fun z : Point => ((z-p).1, Real.sign (f.det p)*(z-p).2)) from ?_)
    fun_prop
  have hn (z : Point) (hz : z ≠ p) : A * v z ≠ 0 :=
    mul_ne_zero hA (signed_ne (mt Real.sign_eq_zero_iff.mp hd) (sub_ne_zero.mpr hz))
  let k := fun z => derivativeFactor f p z / (A * v z)
  have hc : ContinuousOn k {p}ᶜ := (continuous_factor f p).continuousOn.div
    (continuous_const.mul hv).continuousOn hn
  refine ⟨fun z => Complex.log (k z) + Complex.log A,
    (hc.clog (fun _ hz => direction_slit hd hz)).add continuousOn_const, ?_⟩
  intro z hz
  have hs : k z ∈ Complex.slitPlane := direction_slit hd hz
  rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hs),
    Complex.exp_log hA, mul_assoc]
  exact (div_mul_cancel₀ _ (hn z hz)).symm

theorem near_slit (hp : Equilibrium f p) (hd : f.det p ≠ 0) :
    ∀ᶠ z in 𝓝[≠] p, plane (f.eval z) / derivativeFactor f p z ∈ Complex.slitPlane := by
  have h : (1:ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
  exact (factor_limit hp hd).eventually (Complex.isOpen_slitPlane.mem_nhds h)

end Coverage
end PositiveCycles
