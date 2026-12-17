/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Pairing.Graph
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # Joining two parametrizations at a common point with matching velocity -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard.Pairing

open Real

def joinAt (s : ℝ) (f g : ℝ → ℝ) (t : ℝ) := if t ≤ s then f t else g t

variable {s t : ℝ} {f g f' g' : ℝ → ℝ}

theorem joined_deriv (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (he : f s = g s) (hv : f' s = g' s) (x : ℝ) :
    HasDerivAt (joinAt s f g) (joinAt s f' g' x) x := by
  rcases lt_trichotomy x s with h|rfl|h
  · rw [show joinAt s f' g' x = f' x from ite_eq_left h.le]
    apply (hf x).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    exact ite_eq_left hy.le
  · have hl : HasDerivWithinAt (joinAt x f g) (f' x) (Iic x) x :=
      (hf x).hasDerivWithinAt.congr_of_mem (fun _ hy => ite_eq_left hy) le_rfl
    have hr : HasDerivWithinAt (joinAt x f g) (f' x) (Ici x) x := by
      rw [hv]
      apply (hg x).hasDerivWithinAt.congr_of_mem _ le_rfl
      intro y hy
      rcases (show x ≤ y from hy).eq_or_lt with rfl|h
      · simp [joinAt,he]
      exact ite_eq_right h.not_ge
    have hh := hl.union hr
    rw [Iic_union_Ici,hasDerivWithinAt_univ] at hh
    simpa only [joinAt,ite_eq_left le_rfl] using hh
  · rw [show joinAt s f' g' x = g' x from ite_eq_right h.not_ge]
    apply (hg x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    exact ite_eq_right hy.not_ge

theorem joined_motion {x y z w r q : ℝ → ℝ} {c : ℝ} {P : ℝ → ℝ → ℝ}
    (hf : ∀ a, HasDerivAt f (r a*P (x a) (z a)) a)
    (hg : ∀ b, HasDerivAt g (q b*P (y b) (w b)) b)
    (he : f s = g t) (hx : x s = y t) (hz : z s = w t) (hr : r s = c*q t)
    (v : ℝ) : HasDerivAt (joinAt s f (fun a => g (t+c*(a-s))))
      (joinAt s r (fun a => c*q (t+c*(a-s))) v *
        P (joinAt s x (fun a => y (t+c*(a-s))) v) (joinAt s z (fun a => w (t+c*(a-s))) v)) v := by
  let τ := fun a => t+c*(a-s)
  have hd (a : ℝ) : HasDerivAt (g ∘ τ) (c*q (τ a)*P (y (τ a)) (w (τ a))) a := by
    have ha : HasDerivAt τ c a := by
      simpa only [mul_one] using! (((hasDerivAt_id' a).sub_const s).const_mul c).const_add t
    convert (hg (τ a)).comp a ha using 1
    ring
  have hh := joined_deriv hf hd (s := s) (by simpa [τ] using he)
    (by simp [τ,hx,hz,hr]) v
  by_cases hv : v ≤ s
  · simpa only [joinAt,ite_eq_left hv,Function.comp_def,τ] using! hh
  · simpa only [joinAt,ite_eq_right hv,Function.comp_def,τ] using! hh

end Lienard.Pairing
end PositiveCycles
