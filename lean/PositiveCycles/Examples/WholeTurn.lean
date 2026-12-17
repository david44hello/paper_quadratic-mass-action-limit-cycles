/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.NoReversal
public import PositiveCycles.Examples.AngularBarrier
public import PositiveCycles.Examples.Spin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Every cycle at the first equilibrium has strict angular motion -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Strip

open Set

theorem angular_motion {u v : ℝ → ℝ} {t : ℝ}
    (hu : HasDerivAt u (du (u t) (v t)) t) (hv : HasDerivAt v (dv (u t) (v t)) t) :
    HasDerivAt (fun s => angularNumerator (u s) (v s)) (change (u t) (v t)) t := by
  have ha := hv.neg.add (hv.pow 2)
  have hb := ((((hu.const_mul 2).sub ((hu.pow 2).const_mul 8)).add
    ((hu.const_mul 12).mul hv)).sub ((hv.pow 2).const_mul 6)).add
      (((hu.sub hv).const_mul μ).mul ((hu.const_mul 2).const_sub 1))
  convert (hu.mul hb).sub (hv.mul ha) using 1
  · rfl
  simp only [change,hU,hV,du,dv,Pi.neg_apply,Pi.add_apply,Pi.sub_apply,Pi.pow_apply]
  norm_num
  ring

theorem angle_deriv {γ : ℝ → Point} {t : ℝ}
    (hd : HasDerivAt γ (baseField.eval (γ t)) t) :
    HasDerivAt (angle ∘ γ) (change (toLocal (γ t)).1 (toLocal (γ t)).2) t := by
  obtain ⟨hu,hv⟩ := local_derivatives hd
  rw [(local_equations _).2] at hv
  rw [(local_equations _).1] at hu
  exact angular_motion hu hv

theorem always_positive {S : Orbit} (h : S ∈ Nest baseField p) (z : Point) (hz : z ∈ S) :
    0 < angle z := by
  obtain ⟨γ,T,hγ,hr⟩ := h.1.1
  have hm (t : ℝ) : γ t ∈ S := hr ▸ mem_range_self t
  have hc := hγ.continuous
  have h₀ : Continuous (angle ∘ γ) := by
    unfold angle angularNumerator du dv toLocal
    fun_prop
  have h₁ : Continuous (sector ∘ γ) := by unfold sector toLocal; fun_prop
  have hex : ∃ t, 0 < angle (γ t) := by
    obtain ⟨t,-,ht⟩ := h.2.2.hit (0,1) (by simp)
    rw [← hr] at ht
    obtain ⟨s,hs⟩ := ht
    refine ⟨s,lt_of_not_ge (fun hn => sector_ne h (hm s) hn ?_)⟩
    rw [hs]
    simp [sector,p,toLocal]
  rw [← hr] at hz
  obtain ⟨s,rfl⟩ := hz
  exact no_reversal h₀ h₁ (hγ.2.1.comp angle) hγ.1
    (fun t => angle_deriv (hγ.2.2.1 t))
    (fun t => sector_ne h (hm t)) (fun t => sign_at_tangent h (hm t)) hex s

theorem spin {S : Orbit} (h : S ∈ Nest baseField p) (z : Point) (hz : z ∈ S) :
    0 < cross (baseField.eval z) (z-p) := by
  have he : angle z = PositiveCycles.Examples.angular z (baseField.eval z) := by
    rw [PositiveCycles.Examples.angular,(local_equations z).2,(local_equations z).1]
    rfl
  have hh := always_positive h z hz
  rw [he] at hh
  convert hh using 1
  simp only [cross,p,PositiveCycles.Examples.angular,toLocal,Prod.fst_sub,Prod.snd_sub]
  ring

end Strip

end PositiveCycles.Examples
