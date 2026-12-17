/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.InteriorTurn
public import PositiveCycles.Coverage.PairPosition
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Radial projection from a periodic orbit to the unit circle

The norm used to project a radius to the circle is the complex norm.
A ray meets the image once, so the projection is a continuous bijection
from a compact space to a Hausdorff space.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Slices

namespace Polar

variable {C : Orbit} {p x y : Point} {f : Field}

abbrev UnitDir := Metric.sphere (0:ℂ) 1

def dir (v : Point) := plane v / (‖plane v‖:ℂ)

theorem as_complex (t : ℝ) (v : Point) : plane (t • v) = (t:ℂ) * plane v := by
  apply Complex.ext <;> simp [plane]

theorem radial_norm {t : ℝ} (ht : 0 ≤ t) (v : Point) :
    ‖plane (t • v)‖ = t * ‖plane v‖ := by
  rw [as_complex,norm_mul,Complex.norm_of_nonneg ht]

theorem dir_scale {t : ℝ} (ht : 0 < t) (v : Point) : dir (t • v) = dir v := by
  rw [dir, radial_norm ht.le, as_complex, Complex.ofReal_mul,
    mul_div_mul_left _ _ (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0), dir]

theorem dir_unit (hx : x ≠ p) : dir (x-p) ∈ UnitDir := by
  rw [UnitDir, mem_sphere_zero_iff_norm, dir, norm_div, Complex.norm_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr (plane_sub_ne hx))

theorem dir_continuous {X : Type*} [TopologicalSpace X] {z : X → Point}
    (hz : Continuous z) (h : ∀ x, z x ≠ p) : Continuous (fun x => dir (z x-p)) := by
  have hc := plane_continuous.comp (hz.sub (continuous_const (y := p)))
  refine hc.div (Complex.continuous_ofReal.comp hc.norm) ?_
  intro x
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (plane_sub_ne (h x)))

theorem dir_eq (hx : x ≠ p) (hy : y ≠ p) (he : dir (x-p) = dir (y-p)) :
    x-p = (‖plane (x-p)‖ / ‖plane (y-p)‖) • (y-p) := by
  have h₁ := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (plane_sub_ne hx))
  have h₂ := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (plane_sub_ne hy))
  apply plane_scale
  rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff h₂, mul_comm (‖plane (x-p)‖:ℂ)]
  exact (div_eq_div_iff h₁ h₂).mp he

theorem off (hp : Surrounds f C p) (z : C) : z.val ≠ p :=
  fun h => hp.2.1 (h ▸ z.property)

theorem homeo (hc : PeriodicOrbit f C) (hp : Surrounds f C p) :
    ∃ h : C ≃ₜ UnitDir, ∀ z : C, (h z : ℂ) = dir (z.val-p) := by
  let u : C → UnitDir := fun z => ⟨_, dir_unit (off hp z)⟩
  have hi : Function.Injective u := by
    intro z w he
    have hs := dir_eq (off hp z) (off hp w) (congrArg Subtype.val he)
    have hpos := div_pos (norm_pos_iff.mpr (plane_sub_ne (off hp z)))
      (norm_pos_iff.mpr (plane_sub_ne (off hp w)))
    have hw := ray_unique hc hp (sub_ne_zero.mpr (off hp w))
    have hone := hw.unique ⟨hpos, by rw [← hs,add_sub_cancel]; exact z.property⟩
      ⟨zero_lt_one,by rw [one_smul,add_sub_cancel]; exact w.property⟩
    rw [hone, one_smul] at hs
    exact Subtype.ext (sub_left_inj.mp hs)
  have ho : Function.Surjective u := by
    intro a
    let v : Point := (a.val.re,a.val.im)
    have hv : plane v = a.val := rfl
    have hnorm : ‖plane v‖ = 1 := by rw [hv]; exact mem_sphere_zero_iff_norm.mp a.property
    have hne : v ≠ 0 := by
      intro e
      rw [e,show plane 0 = 0 from rfl,norm_zero] at hnorm
      exact zero_ne_one hnorm
    obtain ⟨t,⟨ht,hz⟩,_⟩ := ray_unique hc hp hne
    refine ⟨⟨_,hz⟩,Subtype.ext ?_⟩
    change dir (p+t • v-p) = a.val
    rw [add_sub_cancel_left,dir_scale ht,dir,hnorm,Complex.ofReal_one,div_one,hv]
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hc.compact
  have hu : Continuous u := (dir_continuous continuous_subtype_val (off hp)).subtype_mk _
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective u ⟨hi,ho⟩) hu,
    fun _ => rfl⟩

end Polar

end Coverage
end PositiveCycles
