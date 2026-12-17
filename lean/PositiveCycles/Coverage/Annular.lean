/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Band

/-! # Annular neighborhoods by positive radial scaling -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Slices

namespace Polar

variable {C : Orbit} {p x y : Point} {f : Field}

variable {h : C ≃ₜ UnitDir} {ε : ℝ}

theorem band_homeo (hp : Surrounds f C p)
    (hh : ∀ z : C, (h z : ℂ) = dir (z.val-p)) (he : ε < 1) :
    ∃ e : (C × Ioo (1-ε) (1+ε)) ≃ₜ band p h ε,
      ∀ z t, (e (z,t) : Point) = p + (t:ℝ) • (z.val-p) := by
  let F : C × Ioo (1-ε) (1+ε) → band p h ε :=
    fun w => ⟨_,band_ray hp hh he w.1 w.2.property⟩
  let G : band p h ε → C × Ioo (1-ε) (1+ε) :=
    fun u => (pointOn h (puncture u),⟨_,band_interval u⟩)
  have hF : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    unfold rayPoint
    fun_prop
  have hG : Continuous G := by
    exact ((continuous_pointOn h).comp continuous_puncture).prodMk
      (((continuous_scale hp h).comp continuous_puncture).subtype_mk _)
  have hleft : Function.LeftInverse G F := by
    rintro ⟨z,t⟩
    have ht : 0 < t.val := (sub_pos.mpr he).trans t.property.1
    exact Prod.ext (recover_hit hp hh z ht) (Subtype.ext (recover_scale hp hh z ht))
  have hright : Function.RightInverse G F := fun u =>
    Subtype.ext (recover_point hp hh (puncture u))
  exact ⟨⟨⟨F,G,hleft,hright⟩,hF,hG⟩,fun _ _ => rfl⟩

end Polar

end Coverage
end PositiveCycles
