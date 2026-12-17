/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Obstruction
public import PositiveCycles.Songling
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Box maximum, obstruction for orbit images, and transfer to a reaction system -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts
open Examples

theorem discriminant_convex :
    ConvexOn ℝ univ (fun z : Point => (chen z.1 z.2).disc) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v hu hv hsum
  have he : u = 1 - v := by linarith
  have h := mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x.2-y.2+(x.1-y.1)/3))
  rw [he] at h ⊢
  simp only [chen_disc, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linarith

/-- The lower-left corner realizes both coefficient bounds simultaneously. -/
theorem corner_maximum {u v : ℝ} (hu : |u| ≤ 1/10) (hv : |v| ≤ 1/10) :
    (chen u v).disc ≤ (chen (-1/10) (-1/10)).disc := by
  obtain ⟨ha, hb, hc⟩ := chen_bounds hu hv
  have hs : (chen u v).c₁^2 ≤ (179/405 : ℝ)^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg
    (by norm_num : (0:ℝ) ≤ 179/405)])
  rw [chen_disc (-1/10) (-1/10), Data.disc, hc]
  linarith

theorem cannot_retain_both {a : Data} (ha : Family a) {g : Field} {L : Change}
    {w : Point} {s : ℝ} (hc : Inward a.field g L w s)
    {C D : Orbit} (hC : Inside C 0) (hD : Inside D (0,1)) :
    ¬ ((∀ u ∈ (fun z => w+L z) '' C, Positive u) ∧
       (∀ u ∈ (fun z => w+L z) '' D, Positive u)) := by
  let e : Point ≃ₜ Point :=
    L.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft w)
  rintro ⟨h₁,h₂⟩
  exact obstruction ha g L w s hc
    ⟨(inside_image e hC).positive h₁, (inside_image e hD).positive h₂⟩

/-- Any corner or interior choice carrying three original origin cycles
produces at least three positive limit cycles. -/
theorem chen_transfer {u v : ℝ} (hu : |u| ≤ 1/10) (hv : |v| ≤ 1/10)
    (h : AtLeast 3 (Nest (chen u v).field 0)) :
    ∃ N : Network, Admissible N ∧ Retains (chen u v) (massAction N) ∧
      AtLeast 3 (PositiveNest (massAction N) (chart (chen u v) 0)) :=
  three_retained (Or.inr ⟨u,v,hu,hv,rfl⟩) h

end Charts
end PositiveCycles
