/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lienard.Characteristic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # One turn in the horizontal coordinate, even for a merely continuous clock -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard
open Real

namespace Arc
variable {L : Side} (f : Arc L) {m s t : ℝ}

/-- The integrating factor eliminates the horizontal part of the derivative. -/
def drift (t : ℝ) := exp (-f.I t) * (L.A (f.x t) - exp (f.z t))

theorem ddrift (ht : t ∈ Icc f.a f.b) :
    HasDerivAt f.drift (-(exp (-f.I t) * exp (f.z t) * (f.r t * L.B (f.x t)))) t := by
  convert! ((f.dI ht).neg.exp).mul
    (((L.dA (f.inside ht)).comp t (f.dx t)).sub (f.dz t).exp) using 1
  simp only [Pi.neg_apply,Pi.sub_apply,Function.comp_apply,density]
  ring

theorem drift_anti : StrictAntiOn f.drift (Icc f.a f.b) := by
  have hc : ContinuousOn f.drift (Icc f.a f.b) :=
    fun _ ht => (f.ddrift ht).continuousAt.continuousWithinAt
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
  intro t ht
  rw [interior_Icc] at ht
  rw [(f.ddrift (Ioo_subset_Icc_self ht)).deriv]
  exact neg_neg_of_pos (mul_pos (mul_pos (exp_pos _) (exp_pos _))
    (mul_pos (f.speed _) (L.pos _ (f.strip _ ht))))

structure Turn (m : ℝ) : Prop where
  time : m ∈ Ioo f.a f.b
  zero : f.drift m = 0

theorem turning : ∃ m, f.Turn m := by
  have ha : 0 < f.drift f.a := by
    rw [drift,f.start,L.atA]
    exact mul_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_iff.mpr f.bottom))
  have hb : f.drift f.b < 0 := by
    rw [drift,f.finish,L.atA]
    exact mul_neg_of_pos_of_neg (exp_pos _) (sub_neg.mpr (one_lt_exp_iff.mpr f.top))
  have hc : ContinuousOn f.drift (Icc f.a f.b) :=
    fun _ ht => (f.ddrift ht).continuousAt.continuousWithinAt
  obtain ⟨m,hm,he⟩ := intermediate_value_Icc' f.length.le hc (mem_Icc.mpr ⟨hb.le,ha.le⟩)
  refine ⟨m,⟨hm.1.lt_of_ne ?_,hm.2.lt_of_ne ?_⟩,he⟩
  · intro h
    exact ha.ne' (h.symm ▸ he)
  · intro h
    exact hb.ne (h ▸ he)

variable {f}
namespace Turn

theorem left (h : f.Turn m) (ht : t ∈ Ico f.a m) :
    0 < f.r t * (L.A (f.x t) - exp (f.z t)) := by
  have hd := f.drift_anti (mem_Icc.mpr ⟨ht.1,(ht.2.trans h.time.2).le⟩)
    (Ioo_subset_Icc_self h.time) ht.2
  rw [h.zero,drift] at hd
  exact mul_pos (f.speed t) (pos_of_mul_pos_right hd (exp_pos _).le)

theorem right (h : f.Turn m) (ht : t ∈ Ioc m f.b) :
    f.r t * (L.A (f.x t) - exp (f.z t)) < 0 := by
  have hd := f.drift_anti (Ioo_subset_Icc_self h.time)
    (mem_Icc.mpr ⟨(h.time.1.trans ht.1).le,ht.2⟩) ht.1
  rw [h.zero,drift] at hd
  exact mul_neg_of_pos_of_neg (f.speed t) (neg_of_mul_neg_right hd (exp_pos _).le)

theorem up (h : f.Turn m) : StrictMonoOn f.x (Icc f.a m) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) f.cx.continuousOn
  intro s hs
  rw [interior_Icc] at hs
  rw [(f.dx s).deriv]
  exact h.left ⟨hs.1.le,hs.2⟩

theorem down (h : f.Turn m) : StrictAntiOn f.x (Icc m f.b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) f.cx.continuousOn
  intro s hs
  rw [interior_Icc] at hs
  rw [(f.dx s).deriv]
  exact h.right ⟨hs.1,hs.2.le⟩

theorem max (h : f.Turn m) (ht : t ∈ Icc f.a f.b) : f.x t ≤ f.x m := by
  rcases le_total t m with h₁|h₁
  · exact h.up.monotoneOn ⟨ht.1,h₁⟩ (right_mem_Icc.mpr h.time.1.le) h₁
  · exact h.down.antitoneOn (left_mem_Icc.mpr h.time.2.le) ⟨h₁,ht.2⟩ h₁

end Turn
end Arc

end Lienard
end PositiveCycles
