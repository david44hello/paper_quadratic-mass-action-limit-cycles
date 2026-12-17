/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Rotate
public import PositiveCycles.Coverage.FirstVelocity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The displacement derivative for the actual angle parameter

For angles near zero a rotation is the spin pencil at the tangent
of the angle, followed by a positive change of speed. The first
return point is unchanged by this last step.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Real

variable {f : Field} {C U : Orbit} {p : Point}

theorem cosine_rescale (f : Field) {θ : ℝ} (h : cos θ ≠ 0) (z : Point) :
    (rotated θ f).eval z = cos θ • (pencil f (spin f) (tan θ)).eval z := by
  rw [rotated_eval, eval_pencil, spin_eval, tan_eq_sin_div_cos]
  apply Prod.ext <;>
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
    field_simp <;> ring

theorem pencil_at_angle (f : Field) :
    Tendsto (fun θ => pencil f (spin f) (tan θ)) (𝓝 0) (𝓝 f) := by
  have ht : Tendsto tan (𝓝 0) (𝓝 0) := by
    simpa using (Real.hasDerivAt_tan (x := 0) (by simp)).continuousAt.tendsto
  simpa only [Function.comp_def, pencil_zero] using
    ((continuous_pencil f (spin f)).tendsto 0).comp ht

theorem return_agrees (W : ReturnWindow f C p U) :
    (fun θ => W.D (rotated θ f) 0) =ᶠ[𝓝 0] (fun θ => W.D (pencil f (spin f) (tan θ)) 0) := by
  have hv : W.v ≠ 0 := by
    intro he
    have hh := W.transverse
    simp [he,PositiveCycles.cross] at hh
  have hm : (0:ℝ) ∈ Icc (-W.r) W.r := ⟨neg_nonpos.mpr W.small.1.le, W.small.1.le⟩
  have hpos : ∀ᶠ θ : ℝ in 𝓝 0, 0 < cos θ :=
    (Real.hasDerivAt_cos 0).continuousAt.tendsto.eventually (lt_mem_nhds (by simp))
  filter_upwards [(angle_limit f).eventually W.returns, (pencil_at_angle f).eventually W.returns,
    hpos] with θ hθ ht hc
  exact first_unique hv (hθ.2.1 0 hm) (first_scaled hc (cosine_rescale f hc.ne') (ht.2.1 0 hm))

theorem angle_displacement (W : ReturnWindow f C p U) (hc : LimitCycle f C) :
    ∃ a > (0:ℝ), HasDerivAt (fun θ => W.D (rotated θ f) 0) a 0 := by
  obtain ⟨a,ha,hd⟩ := W.variation (spin f) (spin_rotates hc)
  refine ⟨a,ha,?_⟩
  have ht : HasDerivAt tan 1 0 := by simpa using Real.hasDerivAt_tan (x := 0) (by simp)
  have hp : HasDerivAt (fun u => W.D (pencil f (spin f) u) 0) a (tan 0) := by
    rwa [tan_zero]
  apply HasDerivAt.congr_of_eventuallyEq _ (return_agrees W)
  simpa only [Function.comp_def,mul_one] using hp.comp 0 ht

end Coverage
end PositiveCycles
