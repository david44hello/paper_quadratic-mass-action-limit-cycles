/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Flux
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rolle's theorem along the segment between two equilibrium fluxes -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

def blend (q r : Flux) (t : ℝ) := (1-t) • q + t • r
def logs (q : Flux) : Flux := fun i => Real.log (q i)
def velocity (q r : Flux) (t : ℝ) : Flux := fun i => (r i-q i) / blend q r t i

variable {q r : Flux} {t : ℝ}

theorem bright_blend (hq : Bright q) (hr : Bright r) (ht : t ∈ Icc (0:ℝ) 1) :
    Bright (blend q r t) := by
  intro i
  simp only [blend,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases ht.1.eq_or_lt with h|h
  · simpa [← h] using hq i
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hq _).le) (mul_pos h (hr _))

theorem log_deriv (hp : Bright (blend q r t)) :
    HasDerivAt (fun x => logs (blend q r x)) (velocity q r t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hd : HasDerivAt (fun x => blend q r x i) (r i-q i) t := by
    convert! ((((hasDerivAt_id' t).const_sub 1).mul_const (q i)).add
      ((hasDerivAt_id' t).mul_const (r i))) using 1
    ring
  exact hd.log (hp i).ne'

theorem log_rolle {A : Params →ₗ[ℝ] Flux} (hi : Function.Injective A)
    (hq : Bright q) (hr : Bright r) {p : Params} (he : A p = logs r - logs q) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ u, A u = velocity q r t := by
  obtain ⟨L,hL⟩ := quotient_functional A hi
  let F := fun t => L (logs (blend q r t))
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (L (velocity q r t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (log_deriv (bright_blend hq hr ht))
  have heq : F 0 = F 1 := by
    have h := (hL _).mpr ⟨p,he⟩
    rw [map_sub,sub_eq_zero] at h
    simpa [F,blend] using h.symm
  obtain ⟨t,ht,hh⟩ := exists_hasDerivAt_eq_zero (f' := fun x => L (velocity q r x))
    zero_lt_one (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    heq (fun _ hh => hd _ (Ioo_subset_Icc_self hh))
  exact ⟨t,ht,(hL _).mp hh⟩

theorem proportional (hq : Bright q) (hr : Bright r) (ht : t ∈ Ioo (0:ℝ) 1) {b : ℝ}
    (he : r-q = b • blend q r t) : ∃ k : ℝ, 0 < k ∧ r = k • q := by
  have h (i) : (1-b*t)*r i = (1+b*(1-t))*q i := by
    have hi : r i-q i = b*((1-t)*q i+t*r i) := congrFun he i
    linarith only [hi]
  have hn : 1-b*t ≠ 0 := by
    intro hh
    have hb : 0 < b := pos_of_mul_pos_left (by linarith only [hh] : 0 < b*t) ht.1.le
    have h₀ := h 0
    rw [hh,zero_mul] at h₀
    exact (mul_pos (add_pos zero_lt_one (mul_pos hb (sub_pos.mpr ht.2))) (hq 0)).ne h₀
  let k := (1+b*(1-t))/(1-b*t)
  have hk : r = k • q := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,show k = (1+b*(1-t))/(1-b*t) from rfl,div_mul_eq_mul_div,eq_div_iff hn,mul_comm]
    exact h i
  have hp : 0 < k*q 0 := (congrFun hk 0).symm.trans_gt (hr 0)
  exact ⟨k,pos_of_mul_pos_left hp (hq 0).le,hk⟩

end Census
end PositiveCycles
