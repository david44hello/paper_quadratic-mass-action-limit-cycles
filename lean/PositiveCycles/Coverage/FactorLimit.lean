/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Jacobian
import Mathlib.Analysis.Normed.Operator.Asymptotics

/-! # The quotient by the linear approximation has limit one -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Slices Asymptotics

variable {f : Field} {p : Point}

theorem factor_limit (hp : Equilibrium f p) (hd : f.det p ≠ 0) :
    Tendsto (fun z => plane (f.eval z) / derivativeFactor f p z) (𝓝[≠] p) (𝓝 1) := by
  obtain ⟨L, hL, he⟩ := derivative_equiv hd
  have hz : plane (f.eval p) = 0 := by rw [show f.eval p = 0 from hp]; rfl
  have ho : (fun z => plane (f.eval z) - derivativeFactor f p z) =o[𝓝[≠] p]
      derivativeFactor f p := by
    have hh := (hL.isLittleO.trans_isBigO (L.isBigO_sub_rev (𝓝 p) p)).mono
      (nhdsWithin_le_nhds (s := ({p} : Set Point)ᶜ))
    simpa only [hz, sub_zero, ContinuousLinearEquiv.coe_coe, he] using hh
  have hn : ∀ᶠ z in 𝓝[≠] p, derivativeFactor f p z ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz'
    exact factor_ne hd hz'
  have ht := (isLittleO_iff_tendsto' (hn.mono (fun _ h h₀ => (h h₀).elim))).mp ho
  have ht' := ht.add_const 1
  rw [zero_add] at ht'
  refine ht'.congr' ?_
  filter_upwards [hn] with z h
  simp only [sub_div, div_self h, sub_add_cancel]

end Coverage
end PositiveCycles
