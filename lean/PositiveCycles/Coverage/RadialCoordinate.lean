/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Polar

/-! # Coordinates given by the original hit and the radial scale

Positive rescaling gives a homeomorphism between the product of the
boundary with the positive reals and the punctured plane. Here the two
inverses are proved pointwise for later restriction to thin annuli.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Slices

namespace Polar

variable {C : Orbit} {p x y : Point} {f : Field}

abbrev Away (p : Point) := ({p}ᶜ : Set Point)

def pointOn (h : C ≃ₜ UnitDir) (u : Away p) : C :=
  h.symm ⟨_, dir_unit (show u.val ≠ p from u.property)⟩

def scale (h : C ≃ₜ UnitDir) (u : Away p) : ℝ :=
  ‖plane (u.val-p)‖ / ‖plane ((pointOn h u).val-p)‖

theorem continuous_pointOn (h : C ≃ₜ UnitDir) : Continuous (pointOn (p := p) h) :=
  h.symm.continuous.comp ((dir_continuous continuous_subtype_val
    (fun u : Away p => show u.val ≠ p from u.property)).subtype_mk _)

theorem continuous_scale (hp : Surrounds f C p) (h : C ≃ₜ UnitDir) :
    Continuous (scale (p := p) h) := by
  have hc := continuous_subtype_val.comp (continuous_pointOn (p := p) h)
  refine (plane_continuous.comp (continuous_subtype_val.sub continuous_const)).norm.div
    (plane_continuous.comp (hc.sub continuous_const)).norm ?_
  exact fun u => norm_ne_zero_iff.mpr (plane_sub_ne (off hp (pointOn h u)))

theorem away_ray (hp : Surrounds f C p) (z : C) {t : ℝ} (ht : 0 < t) :
    rayPoint p z.val t ≠ p := by
  intro he
  exact smul_ne_zero ht.ne' (sub_ne_zero.mpr (off hp z)) (add_eq_left.mp he)

variable {h : C ≃ₜ UnitDir}

theorem recover_point (hp : Surrounds f C p)
    (hh : ∀ z : C, (h z : ℂ) = dir (z.val-p)) (u : Away p) :
    rayPoint p (pointOn h u).val (scale h u) = u.val := by
  have he : dir (u.val-p) = dir ((pointOn h u).val-p) := by
    rw [← hh,pointOn,h.apply_symm_apply]
  have hs := dir_eq (show u.val ≠ p from u.property) (off hp (pointOn h u)) he
  rw [rayPoint, scale, ← hs, add_sub_cancel]

theorem recover_hit (hp : Surrounds f C p)
    (hh : ∀ z : C, (h z : ℂ) = dir (z.val-p)) (z : C) {t : ℝ} (ht : 0 < t) :
    pointOn h (⟨_,away_ray hp z ht⟩ : Away p) = z := by
  apply h.injective
  rw [pointOn, h.apply_symm_apply]
  apply Subtype.ext
  change dir (rayPoint p z.val t-p) = (h z : ℂ)
  rw [rayPoint, add_sub_cancel_left, dir_scale ht, hh]

theorem recover_scale (hp : Surrounds f C p)
    (hh : ∀ z : C, (h z : ℂ) = dir (z.val-p)) (z : C) {t : ℝ} (ht : 0 < t) :
    scale h (⟨_,away_ray hp z ht⟩ : Away p) = t := by
  rw [scale, recover_hit hp hh z ht]
  change ‖plane (rayPoint p z.val t-p)‖ / ‖plane (z.val-p)‖ = t
  rw [rayPoint, add_sub_cancel_left, radial_norm ht.le,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (plane_sub_ne (off hp z)))]

end Polar

end Coverage
end PositiveCycles
