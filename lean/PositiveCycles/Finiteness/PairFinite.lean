/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.ZoomFinite
public import PositiveCycles.Coverage.Counts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Finiteness for an arbitrary quadratic field with two occupied nests -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Magnify
open Set Filter Topology Plane Spin LocalFlow
open scoped ContDiff

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

variable {w v : Point} {γ : ℝ → Point} {t T : ℝ}

theorem other_finite (hne : p ≠ q) (hq : Occupied f q) : (Nest f p).Finite := by
  by_cases hs : (Nest f p).Subsingleton
  · exact hs.finite
  obtain ⟨g,l,r,e,hg,_,_,hb,he,hmap⟩ := ExactFrame.original_frame hne hs hq
  have h₁ := finite_nest hg (z := l) (Or.inl rfl) hb he
  have h₂ := finite_nest hg (z := r) (Or.inr rfl) hb he
  apply (finite_image_iff e.injective.image_injective.injOn).mp
  apply (h₁.union h₂).subset
  rintro _ ⟨D,hd,rfl⟩
  have hc := hmap D hd.1
  obtain ⟨w,hw,_⟩ := (unique_focus hc.1).1
  rcases hg.only w hw.1 with rfl|rfl
  · exact Or.inl ⟨hc,hw⟩
  exact Or.inr ⟨hc,hw⟩

theorem plane_finite (hne : p ≠ q) (hp : Occupied f p) (hq : Occupied f q) :
    {C | LimitCycle f C}.Finite := by
  apply ((other_finite hne hq).union (other_finite hne.symm hp)).subset
  intro C hc
  obtain ⟨w,hw,_⟩ := (unique_focus hc.1).1
  have hw' : Occupied f w := ⟨C,hc,hw⟩
  rcases two_nests hp hq hw' hne with rfl|rfl
  · exact Or.inl ⟨hc,hw⟩
  exact Or.inr ⟨hc,hw⟩

end PositiveCycles.Magnify
