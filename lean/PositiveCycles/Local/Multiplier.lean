/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small
public import PositiveCycles.TimeCorrection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

/-! # The return derivative at a fixed point of the positive horizontal section -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Local

open PositiveCycles.Charts.Small

open LocalFlow Examples Real

variable {s : ℝ} {γ : ℝ → Point}

theorem displacement_deriv (hs : s ∈ starts) (hz : displacement s = 0)
    (hγ : PeriodicSolution song.field γ (time s)) (h₀ : γ 0 = (s,0)) :
    HasDerivAt displacement (exp (logMultiplier song.field γ (time s))-1) s := by
  let L := fderiv ℝ track (s,time s)
  have hd : HasFDerivAt track L (s,time s) :=
    ((track_smooth hs).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨w,he,hw⟩ := terminal_section hγ (Section.Timing.canonical hγ) (1,0)
  rw [h₀] at he hw
  have h₁ : L (1,0) = w := by
    have ha := ((hasDerivAt_id' (0:ℝ)).const_add s).prodMk (hasDerivAt_const 0 (time s))
    have hb : HasDerivAt (fun t => track (s+t,time s)) (L (1,0)) 0 :=
      hd.comp_hasDerivAt_of_eq (0:ℝ) ha (by simp)
    apply hb.unique
    simpa only [Section.point_eq,Section.point,track,path] using hw
  have h₂ : L (0,1) = song.field.eval (s,0) := by
    have hh : HasDerivAt (path s) (L (0,1)) (time s) :=
      hd.comp_hasDerivAt_of_eq (time s)
        ((hasDerivAt_const (time s) s).prodMk (hasDerivAt_id' (time s))) rfl
    have hv := path_deriv hs (hit hs).1
    rw [endpoint hs,show ret s = s from sub_eq_zero.mp hz] at hv
    exact hh.unique hv
  let b := deriv time s
  have hb : HasDerivAt time b s := ((time_smooth hs).differentiableAt (by simp)).hasDerivAt
  have hj : HasDerivAt (fun t => track (t,time t)) (L (1,b)) s :=
    hd.comp_hasDerivAt_of_eq s ((hasDerivAt_id' s).prodMk hb) rfl
  let k := (L (1,b)).1
  have hk : HasDerivAt ret k s := vel_fst hj
  have hf : HasDerivAt (fun t => track (t,time t)) (k,0) s := by
    apply (hk.prodMk (hasDerivAt_const s (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact endpoint ht
  have hl := hf.unique hj
  rw [show ((1,b) : Point) = (1,0) + b • ((0,1) : Point) by simp,
    map_add,map_smul,h₁,h₂] at hl
  have hh := congrArg (cross (song.field.eval (s,0))) hl
  have heq : k = exp (logMultiplier song.field γ (time s)) := by
    apply mul_right_cancel₀ (axis_regular hs.1).ne'
    simp only [cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hh he
    linarith only [hh,he]
  rw [← heq]
  exact hk.sub (hasDerivAt_id' s)

end Charts.Local
end PositiveCycles
