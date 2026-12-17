/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.RadialCoordinate

/-! # An open radial interval about a periodic image -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Slices

namespace Polar

variable {C : Orbit} {p x y : Point} {f : Field}

def band (p : Point) (h : C ≃ₜ UnitDir) (ε : ℝ) : Orbit :=
  Subtype.val '' {u : Away p | scale h u ∈ Ioo (1-ε) (1+ε)}

variable {h : C ≃ₜ UnitDir} {ε : ℝ}

theorem band_open (hp : Surrounds f C p) (h : C ≃ₜ UnitDir) (ε : ℝ) :
    IsOpen (band p h ε) :=
  isOpen_compl_singleton.isOpenMap_subtype_val _ (isOpen_Ioo.preimage (continuous_scale hp h))

theorem band_away (u : band p h ε) : u.val ≠ p := by
  obtain ⟨w, _, he⟩ := u.property
  exact he ▸ (show w.val ≠ p from w.property)

def puncture (u : band p h ε) : Away p := ⟨u.val,band_away u⟩

theorem continuous_puncture : Continuous (puncture (p := p) (h := h) (ε := ε)) :=
  continuous_subtype_val.subtype_mk _

theorem band_interval (u : band p h ε) :
    scale h (puncture u) ∈ Ioo (1-ε) (1+ε) := by
  obtain ⟨w,hw,he⟩ := u.property
  rw [show puncture u = w from Subtype.ext he.symm]
  exact hw

theorem band_ray (hp : Surrounds f C p) (hh : ∀ z : C, (h z : ℂ) = dir (z.val-p))
    (he : ε < 1) (z : C) {t : ℝ} (ht : t ∈ Ioo (1-ε) (1+ε)) :
    rayPoint p z.val t ∈ band p h ε := by
  have hpos := (sub_pos.mpr he).trans ht.1
  refine ⟨⟨_,away_ray hp z hpos⟩, ?_, rfl⟩
  change scale h (⟨_,away_ray hp z hpos⟩ : Away p) ∈ Ioo (1-ε) (1+ε)
  rwa [recover_scale hp hh z hpos]

theorem band_contains (hp : Surrounds f C p) (hh : ∀ z : C, (h z : ℂ) = dir (z.val-p))
    (hε : 0 < ε) (he : ε < 1) : C ⊆ band p h ε := by
  intro z hz
  have hi : (1:ℝ) ∈ Ioo (1-ε) (1+ε) := ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩
  simpa [rayPoint] using band_ray hp hh he ⟨z,hz⟩ hi

end Polar

end Coverage
end PositiveCycles
