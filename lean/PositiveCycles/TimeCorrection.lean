/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.NearbyReturn
public import PositiveCycles.Flow.Variation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

/-! # Changing return time contributes only a tangent vector -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Section
open Examples LocalFlow
open scoped ContDiff
variable {f g : Field} {C D : Orbit} {γ : ℝ → Point} {x p : Point} {s r t T : ℝ}

namespace Timing
variable {τ : Params → ℝ}

theorem canonical (h : PeriodicSolution f γ T) : AnalyticFlowAt f γ T flow :=
  ⟨fun t _ => reference h t,uniform_interval h,fun t ht => (propagated h t ht.1).1⟩

theorem correction (ht : Timing f γ T τ) (h : PeriodicSolution f γ T)
    {a : ℝ → Params} {v : Params} {w : Point} (ha : a 0 = start f) (hd : HasDerivAt a v 0)
    (hw : HasDerivAt (fun u => run (γ 0) (a u,T)) w 0) :
    ∃ k : ℝ, HasDerivAt (fun u => result (γ 0) τ (a u)) k 0 ∧
      k * (-(f.eval (γ 0)).2) = cross (f.eval (γ 0)) w := by
  let L := fderiv ℝ (run (γ 0)) (start f,T)
  have hl : HasFDerivAt (run (γ 0)) L (start f,T) :=
    ((run_smooth h h.1.le).differentiableAt (by simp)).hasFDerivAt
  have h₁ : L (v,0) = w := by
    have hh : HasFDerivAt (run (γ 0)) L (a 0,T) := by rwa [ha]
    have hw' : HasDerivAt (fun u => run (γ 0) (a u,T)) (L (v,0)) 0 :=
      hh.comp_hasDerivAt_of_eq (0:ℝ) (hd.prodMk (hasDerivAt_const 0 T)) rfl
    exact hw'.unique hw
  have h₂ : L (0,1) = f.eval (γ 0) := by
    have he : HasDerivAt (fun b => run (γ 0) (start f,b)) (f.eval (γ 0)) T := by
      have hh : γ T = γ 0 := by simpa using h.2.1 0
      simp only [run_base h]
      simpa only [hh] using h.2.2.1 T
    exact (hl.comp_hasDerivAt_of_eq T ((hasDerivAt_const T (start f)).prodMk
      (hasDerivAt_id' T)) rfl).unique he
  have hτ : DifferentiableAt ℝ τ (a 0) := by rw [ha]; exact ht.smooth.differentiableAt (by simp)
  let b := deriv (τ ∘ a) 0
  have hb : HasDerivAt (fun u => τ (a u)) b 0 := (hτ.comp 0 hd.differentiableAt).hasDerivAt
  have hj : HasFDerivAt (run (γ 0)) L (a 0,τ (a 0)) := by rwa [ha,ht.base]
  have hj' : HasDerivAt (fun u => finalPoint (γ 0) τ (a u)) (L (v,b)) 0 :=
    hj.comp_hasDerivAt_of_eq (0:ℝ) (hd.prodMk hb) rfl
  have heq : L (v,b) = w + b • f.eval (γ 0) := by
    rw [show (v,b) = (v,(0:ℝ)) + b • ((0:Params),(1:ℝ)) by simp,
      map_add,map_smul,h₁,h₂]
  let k := (L (v,b)).1
  have hk : HasDerivAt (fun u => result (γ 0) τ (a u)) k 0 :=
    (vel_fst hj').sub_const _
  have hm : Tendsto a (𝓝 0) (𝓝 (start f)) := by rw [← ha]; exact hd.continuousAt
  have hf : HasDerivAt (fun u => finalPoint (γ 0) τ (a u)) (k,0) 0 := by
    apply ((hk.const_add (γ 0).1).prodMk (hasDerivAt_const 0 (γ 0).2)).congr_of_eventuallyEq
    exact hm.eventually ht.endpoint
  have hh := (hf.unique hj').trans heq
  refine ⟨k,hk,?_⟩
  have hc := congrArg (cross (f.eval (γ 0))) hh
  simp only [cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hc ⊢
  linarith

theorem section_derivative (ht : Timing f γ T τ) (h : PeriodicSolution f γ T)
    (hn : (f.eval (γ 0)).2 < 0) :
    HasDerivAt (fun u => result (γ 0) τ (f.coeffs,u)) (Real.exp (logMultiplier f γ T)) 0 := by
  obtain ⟨w,he,hw⟩ := terminal_section h (canonical h) (1,0)
  have ha := (hasDerivAt_const (0:ℝ) f.coeffs).prodMk (hasDerivAt_id' (0:ℝ))
  obtain ⟨k,hk,he'⟩ := ht.correction h (a := fun u => (f.coeffs,u)) (w := w) rfl ha
    (by simpa only [run,point_eq,ofCoeffs_coeffs] using hw)
  rw [he,show cross (f.eval (γ 0)) (1,0) = -(f.eval (γ 0)).2 by simp [cross]] at he'
  rwa [mul_right_cancel₀ (neg_ne_zero.mpr hn.ne) he'] at hk

end Timing
end Section
end PositiveCycles
