/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.TwoMolecules.TwoHits
public import PositiveCycles.Examples.FluxForm
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # The sign of the angular velocity about an enclosed equilibrium -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace TwoMolecules

open Examples ChordZero
variable {f : Field} {C : Orbit} {p z v : Point}

theorem rotate_nonneg (hc : PeriodicOrbit f C) (hp : Surrounds f C p)
    (hv : v ≠ 0) (hz : p+v ∈ C) : 0 ≤ f.Q.dx p * cross v (f.eval (p+v)) := by
  have hl : f.Q.dx p * lin f p v < 0 := by
    have hh := (enclosed_focus hc hp).angular_sign hv
    simp only [lin,PositiveCycles.angular,cross] at hh ⊢
    linarith only [hh]
  have he (t : ℝ) : f.Q.dx p * cross (f.eval (p+t • v)) v =
      t*(f.Q.dx p * lin f p v + t*(f.Q.dx p * quad f v)) := by
    have ht := line_velocity hp.1 v t
    simp only [line,Line.linear,cross] at ht ⊢
    linear_combination f.Q.dx p * ht
  by_contra! hn
  have hh : 0 < f.Q.dx p * lin f p v + f.Q.dx p * quad f v := by
    have ht := he 1
    rw [one_smul,one_mul,one_mul] at ht
    rw [← ht]
    unfold cross at hn ⊢
    linarith only [hn]
  have hq : 0 < f.Q.dx p * quad f v := by linarith
  refine opposed hc hp.2 hv hz (σ := f.Q.dx p) ?_
  intro t ht
  rw [he]
  rcases ht with ht|ht
  · exact mul_pos_of_neg_of_neg ht (add_neg hl (mul_neg_of_neg_of_pos ht hq))
  exact mul_pos (zero_lt_one.trans_le ht) (hh.trans_le
    (add_le_add_right (le_mul_of_one_le_left hq.le ht) _))

theorem radial_velocity (hc : PeriodicOrbit f C) (hz : z ∈ C)
    (hv : v ≠ 0) (he : cross v (f.eval z) = 0) :
    ∃ k : ℝ, k ≠ 0 ∧ f.eval z = k • v := by
  have hh : (line 0 v).eval (f.eval z) = 0 := by
    simp only [line,Line.eval,Line.linear,cross,Prod.fst_zero,Prod.snd_zero] at he ⊢
    linarith only [he]
  obtain ⟨k,hk⟩ := along_line hv hh
  rw [zero_add] at hk
  exact ⟨k,fun h => hc.regular hz (by rwa [h,zero_smul] at hk),hk⟩

theorem tangency_deriv (hp : Equilibrium f p) (he : cross (z-p) (f.eval z) = 0)
    {k : ℝ} (hk : f.eval z = k • (z-p)) :
    cross (z-p) (Isolation.jac f z (f.eval z)) = -k * PositiveCycles.angular f p (z-p) := by
  have h₁ := f.P.slope_sum p z
  have h₂ := f.Q.slope_sum p z
  rw [show f.P.eval p = 0 from congrArg Prod.fst hp] at h₁
  rw [show f.Q.eval p = 0 from congrArg Prod.snd hp] at h₂
  rw [hk]
  simp only [Isolation.jac,Quad.slope,PositiveCycles.angular,cross,Field.eval,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h₁ h₂ he ⊢
  linear_combination k*(z-p).1*h₂ - k*(z-p).2*h₁ + 2*k*he

end TwoMolecules

open TwoMolecules Examples in
theorem orbit_rotation {f : Field} {C : Orbit} {p z : Point}
    (hc : PeriodicOrbit f C) (hp : Surrounds f C p) (hz : z ∈ C) :
    0 < f.Q.dx p * cross (z-p) (f.eval z) := by
  have hg (x : Point) (hx : x ∈ C) : x-p ≠ 0 :=
    sub_ne_zero.mpr (fun he => hp.2.1 (he ▸ hx))
  have hn (x : Point) (hx : x ∈ C) : 0 ≤ f.Q.dx p * cross (x-p) (f.eval x) := by
    simpa using rotate_nonneg hc hp (hg x hx) (show p+(x-p) ∈ C by simpa)
  refine lt_of_le_of_ne (hn _ hz) ?_
  intro he
  have ha := (enclosed_focus hc hp).angular_sign (hg _ hz)
  have he' := (mul_eq_zero.mp he.symm).resolve_left (left_ne_zero_of_mul ha.ne')
  obtain ⟨k,hk,hv⟩ := radial_velocity hc hz (hg _ hz) he'
  obtain ⟨γ,hγ,hr,hd⟩ := hc.rebase hz
  have hd' : HasDerivAt (fun t => f.eval (γ t)) (Isolation.jac f (γ 0) (f.eval (γ 0))) 0 :=
    (Isolation.quad_deriv f.P (hd 0)).prodMk (Isolation.quad_deriv f.Q (hd 0))
  have hd₀ := (Flux.cross_deriv ((hd 0).sub_const p) hd').const_mul (f.Q.dx p)
  have hm : IsLocalMin (fun t => f.Q.dx p * cross (γ t-p) (f.eval (γ t))) 0 :=
    Eventually.of_forall fun t => by
      simpa only [hγ,← he] using hn (γ t) (hr ▸ mem_range_self t)
  have h := hm.hasDerivAt_eq_zero hd₀
  rw [hγ,tangency_deriv hp.1 he' hv,show cross (f.eval z) (f.eval z) = 0 by simp [cross,mul_comm],
    zero_add,mul_left_comm] at h
  exact mul_ne_zero (neg_ne_zero.mpr hk) ha.ne' h

end PositiveCycles
