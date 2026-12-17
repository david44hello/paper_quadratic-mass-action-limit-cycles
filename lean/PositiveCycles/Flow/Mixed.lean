/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Flow.Interface
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Commutation of parameter and time derivatives on an analytic germ -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology
open scoped ContDiff

namespace Variation

def param (Y : Point → Point) (t : ℝ) := fderiv ℝ Y (0,t) (1,0)
def time (Y : Point → Point) (t s : ℝ) := fderiv ℝ Y (s,t) (0,1)

variable {Y : Point → Point} {s t : ℝ}

theorem along_first (h : ContDiffAt ℝ ω Y (0,t)) :
    HasDerivAt (fun s => Y (s,t)) (param Y t) 0 :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))

theorem along_second (h : ContDiffAt ℝ ω Y (s,t)) :
    HasDerivAt (fun u => Y (s,u)) (time Y t s) t :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))

theorem commute (h : ContDiffAt ℝ ω Y (0,t)) {w : Point}
    (ht : HasDerivAt (time Y t) w 0) : HasDerivAt (param Y) w t := by
  have hd : DifferentiableAt ℝ (fderiv ℝ Y) (0,t) :=
    (h.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have h₁ := hd.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 t))
  have h₂ := hd.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id' t))
  have he := h₁.clm_apply (hasDerivAt_const (0:ℝ) ((0,1) : Point))
  have hf := h₂.clm_apply (hasDerivAt_const t ((1,0) : Point))
  simp only [map_zero,add_zero] at he hf
  have eq := he.unique ht
  rw [h.isSymmSndFDerivAt_of_omega.eq (1,0) (0,1)] at eq
  rw [eq] at hf
  exact hf

end Variation
end PositiveCycles
