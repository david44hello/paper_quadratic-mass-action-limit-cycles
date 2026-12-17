/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Far.West
public import PositiveCycles.Examples.Trapping
public import PositiveCycles.Examples.Segments
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Compact positive invariance above the tilted line -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Far

open Examples Turn

def region : Set Point := {z | 1/30 ≤ z.2 ∧ 1/24 + z.1/30 ≤ z.2 ∧
  z.1 ≤ R ∧ 2*z.2 ≤ R + z.1 ∧ (0 ≤ z.1 ∨ z.1^4 ≤ C*z.2^3)}

theorem compact_region : IsCompact region := by
  have h₁ : IsClosed region := by
    unfold region
    simp only [ofPred_and,ofPred_or]
    exact (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le (by fun_prop) continuous_snd).inter
        ((isClosed_le continuous_fst continuous_const).inter
          ((isClosed_le (by fun_prop) (by fun_prop)).inter
            ((isClosed_le continuous_const continuous_fst).union
              (isClosed_le (by fun_prop) (by fun_prop))))))
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-R) R ×ˢ Icc (1/30:ℝ) R)) h₁
  rintro z ⟨ha,_,hb,hc,_⟩
  exact ⟨⟨by linarith,hb⟩,ha,by linarith⟩

theorem on_axis {y : ℝ} (hy : y ≤ 1) : (0,y) ∈ region ↔ 1/24 ≤ y := by
  simp [region]
  constructor
  · intro h; exact h.2.1
  intro h
  exact ⟨by linarith,h,by norm_num [R], by norm_num [R]; linarith⟩

theorem roof_in {x y : ℝ} (hy : 1/30 ≤ y) (hx : x ≤ R)
    (hw : 0 ≤ x ∨ x^4 ≤ C*y^3) (he : R+x = 2*y) : 0 < P x y - 2*Q x y := by
  have hl : -(y/100) ≤ x := hw.elim (fun h => by linarith) (fun h => width hy h (by linarith))
  have hr : 12 < R := by norm_num [R]
  exact roof (by linarith) hl (by linarith)

variable {γ : ℝ → Point}

theorem curved (ha : 1/30 ≤ (γ 0).2) (hw : 0 ≤ (γ 0).1 ∨ (γ 0).1^4 ≤ C*(γ 0).2^3)
    (hd : HasDerivAt γ (song.field.eval (γ 0)) 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (γ t).1 ∨ (γ t).1^4 ≤ C*(γ t).2^3 := by
  rw [field] at hd
  have hx := vel_fst hd
  have hy := vel_snd hd
  rcases lt_trichotomy (γ 0).1 0 with h|h|h
  · have hh := hw.resolve_left h.not_ge
    have hh' := ((hy.pow 3).const_mul C).sub (hx.pow 4)
    have hp := positive_right hh' (sub_nonneg.mpr hh) (by
      intro he
      simpa only [Nat.cast_ofNat, Nat.reduceSub] using
        west h ha (sub_eq_zero.mp he).symm)
    exact hp.mono fun _ ht => Or.inr (sub_nonneg.mp ht.le)
  · have hh : (γ 0).1^4 < C*(γ 0).2^3 := by
      have hpos : 0 < (γ 0).2 := by linarith
      rw [h,zero_pow (by decide : 4 ≠ 0)]
      unfold C
      positivity
    have hp := (((hy.pow 3).const_mul C).sub (hx.pow 4)).continuousAt.eventually
      (lt_mem_nhds (sub_pos.mpr hh))
    exact (hp.filter_mono nhdsWithin_le_nhds).mono fun _ ht => Or.inr (sub_nonneg.mp ht.le)
  · exact ((hx.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds).mono
      fun _ ht => Or.inl ht.le

theorem inward_region : Turn.Inward song.field.eval region := by
  rintro γ ⟨ha,hb,hc,hd,he⟩ hγ
  have hw := curved ha he hγ
  rw [field] at hγ
  have hx := vel_fst hγ
  have hy := vel_snd hγ
  have hh := positive_right (hy.sub_const (1/30)) (sub_nonneg.mpr ha) (by
    intro h
    have h₁ := sub_eq_zero.mp h
    change 0 < Q _ _
    rw [h₁]
    exact floor (hb.trans_eq h₁))
  have ht := positive_right (hy.sub ((hx.div_const 30).const_add (1/24))) (sub_nonneg.mpr hb)
    (by
      intro h
      change (γ 0).2 - (1/24 + (γ 0).1/30) = 0 at h
      change 0 < Q _ _ - P _ _ / 30
      rw [sub_eq_zero.mp h]
      exact tilt _)
  have hr := positive_right (hx.const_sub R) (sub_nonneg.mpr hc) (by
    intro h
    change R - (γ 0).1 = 0 at h
    change 0 < -P _ _
    rw [← sub_eq_zero.mp h]
    exact neg_pos.mpr (east (by linarith) (by linarith)))
  have hu := positive_right ((hx.const_add R).sub (hy.const_mul 2)) (sub_nonneg.mpr hd) (by
    intro h
    exact roof_in ha hc he (sub_eq_zero.mp h))
  filter_upwards [hh,ht,hr,hu,hw] with t h₁ h₂ h₃ h₄ h₅
  exact ⟨sub_nonneg.mp h₁.le,sub_nonneg.mp h₂.le,sub_nonneg.mp h₃.le,
    sub_nonneg.mp h₄.le,h₅⟩

end Charts.Far
end PositiveCycles
