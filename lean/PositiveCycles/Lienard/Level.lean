/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lienard.Sweep
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination

/-! # Pairing two points of one arc with equal characteristic primitive -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard
open Real

namespace Arc.Cut
variable {L : Side} {f : Arc L} {u v r s k t : ℝ} (y : f.Cut k)

theorem middle_pos (hc : f.c = L.p k) (ht : t ∈ Ioo y.i y.j) :
    0 < L.σ * f.Q t := by
  rw [Q,hc]
  exact L.q_right y.active (f.strip _ (y.mid_in (Ioo_subset_Icc_self ht))) (y.middle ht)

theorem middle_fall (hc : f.c = L.p k) : StrictAntiOn f.K (Icc y.i y.j) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (f.cK.mono y.middle_sub) ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(f.dK (y.middle_sub (Ioo_subset_Icc_self ht))).deriv]
  exact neg_neg_of_pos (mul_pos (f.speed _) (y.middle_pos hc ht))

include y in
theorem side_rise (hc : f.c = L.p k) (huv : Icc u v ⊆ Icc f.a f.b)
    (hx : ∀ t ∈ Ioo u v, f.x t < k) : StrictMonoOn f.K (Icc u v) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (f.cK.mono huv) ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(f.dK (huv (Ioo_subset_Icc_self ht))).deriv,Q,hc]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (f.speed _)
    (L.q_left (f.strip _ (sub_open huv ht)) y.active (hx _ ht)))

theorem side_pair (hc : f.c = L.p k) (huv : u < v) (ha : Icc u v ⊆ Icc f.a f.b)
    (hx : ∀ t ∈ Ioo u v, f.x t < k)
    (hr : r ∈ Icc y.i y.j) (hr' : f.K r = f.K u)
    (hs : s ∈ Icc y.i y.j) (hs' : f.K s = f.K v) :
    f.P f v s < f.P f u r := by
  have h₁ := y.side_rise hc ha hx
  have h₂ := y.middle_fall hc
  have hu := left_mem_Icc.mpr huv.le
  have hv := right_mem_Icc.mpr huv.le
  have hi := left_mem_Icc.mpr y.span.le
  have hj := right_mem_Icc.mpr y.span.le
  have hr₁ : f.K y.j ≤ f.K u := hr' ▸ h₂.antitoneOn hr hj hr.2
  have hs₁ : f.K v ≤ f.K y.i := hs' ▸ h₂.antitoneOn hi hs hs.1
  refine f.sweep f huv ha y.middle_sub (f.cK.mono ha) (f.cK.mono y.middle_sub)
    h₂.injOn ?_ hr hr' hs hs' ?_
  · intro t ht
    exact intermediate_value_Icc' y.span.le (f.cK.mono y.middle_sub)
      ⟨hr₁.trans (h₁.monotoneOn hu ht ht.1), (h₁.monotoneOn ht hv ht.2).trans hs₁⟩
  intro t ht w hw he
  have ht' := Ioo_subset_Icc_self ht
  have hw₁ : f.K y.j < f.K w := by rw [he]; exact hr₁.trans_lt (h₁ hu ht' ht.1)
  have hw₂ : f.K w < f.K y.i := by rw [he]; exact (h₁ ht' hv ht.2).trans_le hs₁
  have hw' : w ∈ Ioo y.i y.j := ⟨(h₂.lt_iff_gt hw hi).mp hw₂,(h₂.lt_iff_gt hj hw).mp hw₁⟩
  have htx := f.strip _ (sub_open ha ht)
  have hn : L.σ * f.Q t < 0 := by
    rw [Q,hc]
    exact L.q_left htx y.active (hx _ ht)
  have hp := y.middle_pos hc hw'
  have htw := (hx _ ht).trans (y.middle hw')
  have hz : f.z t ≠ f.z w := fun h =>
    htw.ne (congrArg f.x (f.increasing.injOn (ha ht') (y.middle_sub hw) h))
  refine ⟨_,_,f.dK (ha ht'),f.dK (y.middle_sub hw),
    (neg_neg_of_pos (mul_pos (f.speed _) hp)).ne,?_⟩
  intro j he'
  apply f.same_level (sub_open ha ht) (y.mid_in hw) htw hz hn hp
  apply mul_left_cancel₀ (σ_ne L)
  linear_combination -he'

end Arc.Cut

end Lienard
end PositiveCycles
