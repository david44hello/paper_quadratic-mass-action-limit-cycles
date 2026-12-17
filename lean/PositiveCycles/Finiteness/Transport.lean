/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Full
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Transporting the log gap from the lower endpoint to a positive section -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Escape
open Real Set Filter Topology Turns

variable {φ ψ : ℝ → ℝ} {p q : ℝ} {S : Set ℝ}
    {b : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    {x X : ℝ → ℝ} {h j H L N K t W α m : ℝ}

theorem rate_floor (c : Lips φ K) (hw : 0 < W) (ha : 0 < α) (hm : 0 < m)
    {w y : ℝ} (ht : w ≤ W) (hy : 0 < y) (hl : -α ≤ w → m ≤ y) :
    α/y ≤ (φ y - w)/y + (K+(W+α)/m) := by
  have he : w + α ≤ (W+α)/m * y := by
    rcases le_total (-α) w with he|he
    · exact (add_le_add_left ht α).trans (by
        simpa only [div_mul_cancel₀ _ hm.ne'] using
          (mul_le_mul_of_nonneg_left (hl he) (div_pos (add_pos hw ha) hm).le))
    exact (show w+α ≤ 0 by linarith only [he]).trans
      (mul_pos (div_pos (add_pos hw ha) hm) hy).le
  apply (mul_le_mul_iff_left₀ hy).mp
  rw [add_mul,div_mul_cancel₀ _ hy.ne',div_mul_cancel₀ _ hy.ne']
  linarith only [he,(abs_le.mp (c.at_point hy.le)).1]

theorem log_bound (c : Lips φ K) {w : ℝ}
    (d : Pair φ (-h) L N x X) (ht : w ∈ Ioo (-h) L)
    (hy : 0 < x w) :
    |(φ (X w)-φ (x w))/gap X x w| ≤ 2*K/x w := by
  have hu := Ioo_subset_Icc_self ht
  have hp := d.positive hu
  have ho := d.order w hu
  rw [abs_div,abs_of_pos hp,div_le_div_iff₀ hp hy]
  have he := mul_le_mul_of_nonneg_right (c.bound _ _ hy.le ho.le) hy.le
  unfold gap half
  linarith only [he,mul_nonneg (mul_pos c.pos (hy.trans ho)).le (sub_nonneg.mpr ho.le)]

theorem change_bound (c : Lips φ K) (hw : 0 < W) (ha : 0 < α) (hm : 0 < m)
    (f : Full φ h L x) (d : Pair φ (-h) L N x X) (hl : W < L)
    (hc : ∀ w ∈ Icc (-α) W, m ≤ x w) :
    |log (gap X x W) - log (gap X x (-h))| ≤
      (2*K/α)*(x W + (K+(W+α)/m)*(W+h)) := by
  let M := K+(W+α)/m
  let J := 2*K/α
  have hj : 0 < J := div_pos (mul_pos (by norm_num) c.pos) ha
  have hW := (neg_neg_of_pos f.bottom).trans hw
  have hsign (s : ℝ) (hs : s = 1 ∨ s = -1) :
      s*(log (gap X x W)-log (gap X x (-h))) ≤ J*(x W + M*(W+h)) := by
    have H : AntitoneOn (fun t => s*log (gap X x t)-J*(x t+M*t)) (Icc (-h) W) := by
      have hm' : Icc (-h) W ⊆ Icc (-h) L := Icc_subset_Icc_right hl.le
      apply Turns.dec ((continuousOn_const.mul (d.continuous.mono hm')).sub
        (continuousOn_const.mul ((f.cont.mono hm').add (continuousOn_const.mul continuousOn_id))))
      intro t ht
      have hi : t ∈ Ioo (-h) L := ⟨ht.1,ht.2.trans hl⟩
      have hp := f.pos t hi
      have h₁ := log_bound c d hi hp
      have h₂ := rate_floor c hw ha hm ht.2.le hp (fun he => hc t ⟨he,ht.2.le⟩)
      have h₃ : 2*K/x t ≤ J*((φ (x t)-t)/x t + M) := by
        have hz : 2*K/x t = J*(α/x t) := by unfold J; field_simp
        rw [hz]
        exact mul_le_mul_of_nonneg_left h₂ hj.le
      refine ⟨_,?_,((d.derivative hi).const_mul s).sub
        (((f.dx hi).add ((hasDerivAt_id' t).const_mul M)).const_mul J)⟩
      rw [mul_one]
      apply sub_nonpos.mpr
      rcases hs with rfl|rfl
      · rw [one_mul]; exact (abs_le.mp h₁).2.trans h₃
      rw [neg_one_mul]
      exact (neg_le_abs _).trans (h₁.trans h₃)
    have he := H (left_mem_Icc.mpr hW.le) (right_mem_Icc.mpr hW.le) hW.le
    simp only [f.start] at he
    linarith only [he]
  apply abs_le.mpr
  constructor
  · rw [neg_le]
    simpa using hsign (-1) (Or.inr rfl)
  simpa using hsign 1 (Or.inl rfl)

end PositiveCycles.Escape
