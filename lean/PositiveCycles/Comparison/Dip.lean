/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Gap
import Mathlib.Tactic.Linarith

/-! # The gap across the dip of the right primitive -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

open Lienard
variable {C lo hi β l h r s t u v : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}
variable {m n b σ : ℝ} {y w : ℝ → ℝ}
variable {B T : ℝ} {X Y Z : ℝ → ℝ}

namespace Cut
variable (d : Cut L R lo hi β u T)
include d

theorem u_pos : 0 < u := d.facing.fold.trans d.after
theorem u_max : u ≤ R.M := d.right.base.2
theorem beta_mem : β ∈ Ioc 0 R.M := ⟨d.facing.fold,d.after.le.trans d.u_max⟩
theorem back_strict : StrictAntiOn R.A (Icc 0 β) := by
  simpa only [min_eq_left d.beta_mem.2] using d.facing.dip_strict

theorem dip_pair : ∃ y, Sync 0 β β u R.A R.A y ∧ y 0 = u ∧ y β = β := by
  have hc := R.cA.mono (Icc_subset_Icc_right d.beta_mem.2)
  have hn := R.cA.mono (Icc_subset_Icc d.facing.fold.le d.u_max)
  have h := d.facing.right_strict.mono (Icc_subset_Icc_right d.u_max)
  have hex (t) (ht : t ∈ Icc 0 β) : ∃ s ∈ Icc β u, R.A s = R.A t := by
    refine intermediate_value_Icc d.after.le hn ?_
    have h₁ := d.back_strict.antitoneOn ht (right_mem_Icc.mpr d.facing.fold.le) ht.2
    have h₂ := d.back_strict.antitoneOn (left_mem_Icc.mpr d.facing.fold.le) ht ht.1
    exact ⟨h₁,h₂.trans_eq (R.atA.trans d.right.zero.symm)⟩
  obtain ⟨y,hy⟩ := sync_exists hc hn h.injOn hex
  have h₁ := left_mem_Icc.mpr d.facing.fold.le
  have h₂ := right_mem_Icc.mpr d.facing.fold.le
  exact ⟨y,hy,h.injOn (hy.into h₁) (right_mem_Icc.mpr d.after.le)
    ((hy.eq _ h₁).trans (R.atA.trans d.right.zero.symm)),
    h.injOn (hy.into h₂) (left_mem_Icc.mpr d.after.le) (hy.eq _ h₂)⟩

theorem dip_change (g : Spread R b B σ x X) (hm : u < b)
    (hy : Sync 0 β β u R.A R.A y) (ht : t ∈ Ioo 0 β) :
    ∃ a > 0, HasDerivAt (fun r => growth σ x X r - growth σ x X (y r)) a t := by
  have ho := Ioo_subset_Icc_self ht
  have hv := hy.into ho
  have hw := hy.eq _ ho
  have h₀ : β < y t := by
    apply hv.1.lt_of_ne
    intro he
    exact (d.back_strict ho (right_mem_Icc.mpr d.facing.fold.le) ht.2).ne
      ((congrArg R.A he).trans hw)
  have hr := Icc_subset_Icc_right d.beta_mem.2 ho
  have hs := Icc_subset_Icc d.facing.fold.le d.u_max hv
  have hn := d.facing.right_down hr ht.2
  have hp := d.facing.right_up hs h₀
  obtain ⟨e,he,he'⟩ := hy.derivative ht (R.dA _ hr) (R.dA _ hs) hp.ne'
  have ha : t ∈ Ioo 0 b := ⟨ht.1,ht.2.trans (d.after.trans hm)⟩
  have hb : y t ∈ Ioo 0 b := ⟨d.facing.fold.trans h₀,hv.2.trans_lt hm⟩
  have hlt := ht.2.trans h₀
  have hi := Ioo_subset_Icc_self ha
  have hj := Ioo_subset_Icc_self hb
  have sub : Icc 0 b ⊆ Icc 0 B := Icc_subset_Icc_right g.longer.le
  have hi' := g.inner.order _ hi _ hj hlt hw.symm
  have ho' := g.outer.order _ (sub hi) _ (sub hj) hlt hw.symm
  have hu := g.sum (r := t) ⟨ha.1.le,ha.2⟩
  have hv' := g.sum (r := y t) ⟨hb.1.le,hb.2⟩
  refine ⟨_,?_,(g.rate ha).sub ((g.rate hb).comp t he)⟩
  apply sub_pos.mpr
  rw [div_mul_eq_mul_div,mul_assoc,he',div_lt_div_iff₀ hv' hu]
  exact mul_lt_mul_of_neg_left (add_lt_add ho' hi') (mul_neg_of_pos_of_neg (by norm_num) hn)

theorem dip_growth (g : Spread R b B σ x X) (hm : u < b) :
    growth σ x X 0 < growth σ x X u := by
  obtain ⟨y,hy,h₁,h₂⟩ := d.dip_pair
  have hc : ContinuousOn (fun r => growth σ x X r - growth σ x X (y r)) (Icc 0 β) := by
    have hs : Icc 0 β ⊆ Ico 0 b := fun _ hr => ⟨hr.1,hr.2.trans_lt (d.after.trans hm)⟩
    exact (g.continuous.mono hs).sub (g.continuous.comp hy.cont
      (fun _ hr => ⟨d.facing.fold.le.trans (hy.into hr).1,(hy.into hr).2.trans_lt hm⟩))
  have he := rise d.facing.fold hc (fun _ ht => d.dip_change g hm hy ht)
  simpa only [h₁,h₂,sub_self,sub_neg] using he

end Cut

end Comparison
end PositiveCycles
