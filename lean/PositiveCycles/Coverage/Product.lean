/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Jacobian

/-! # The finite product of the linear factors at simple zeros -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Slices

def jacProduct (f : Field) (E : Finset Point) (z : Point) :=
  ∏ p ∈ E, derivativeFactor f p z

variable {f : Field} {p z : Point} {E : Finset Point}

theorem continuous_factor (f : Field) (p : Point) : Continuous (derivativeFactor f p) := by
  refine plane_continuous.comp (show Continuous (fun z => (f.P.slope p (z-p), f.Q.slope p (z-p))) from ?_)
  unfold Quad.slope
  fun_prop

theorem continuous_product (f : Field) (E : Finset Point) : Continuous (jacProduct f E) :=
  continuous_finsetProd _ fun p _ => continuous_factor f p

theorem product_ne (hs : ∀ q ∈ E, f.det q ≠ 0) (hz : z ∉ E) :
    jacProduct f E z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  exact fun q hq => factor_ne (hs q hq) (fun e => hz (e.symm ▸ hq))

theorem product_at_root (f : Field) (hz : z ∈ E) : jacProduct f E z = 0 := by
  apply Finset.prod_eq_zero hz
  simp [derivativeFactor, Quad.slope, plane, Complex.ext_iff]

theorem other_roots (E : Finset Point) (p : Point) : ∀ᶠ z in 𝓝[≠] p, z ∉ E := by
  have ho := (E.erase p).finite_toSet.isClosed.isOpen_compl
  have h : ∀ᶠ z in 𝓝 p, z ∉ E.erase p := ho.mem_nhds (by simp)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz he
  exact fun h' => hz (Finset.mem_erase.mpr ⟨he,h'⟩)

end Coverage
end PositiveCycles
