/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.West
public import PositiveCycles.Examples.Trapping
public import PositiveCycles.Examples.Segments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Positive invariance in the centered coordinates -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

namespace Shape
variable (g : Shape)

def region : Set Point := {z | -(7/10) ≤ z.2 ∧ g.line z.1 ≤ z.2 ∧
  z.1 ≤ R ∧ 2*z.2 ≤ R + z.1 ∧ (0 ≤ z.1 ∨ z.1^100 ≤ C*(z.2+1)^99)}

theorem compact_region : IsCompact g.region := by
  have h₁ : IsClosed g.region := by
    unfold region line
    simp only [ofPred_and,ofPred_or]
    exact (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le (by fun_prop) continuous_snd).inter
        ((isClosed_le continuous_fst continuous_const).inter
          ((isClosed_le (by fun_prop) (by fun_prop)).inter
            ((isClosed_le continuous_const continuous_fst).union
              (isClosed_le (by fun_prop) (by fun_prop))))))
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-R-2) R ×ˢ Icc (-(7/10):ℝ) R)) h₁
  rintro z ⟨ha,_,hb,hc,_⟩
  exact ⟨⟨by linarith,hb⟩,ha,by linarith⟩

theorem on_axis {y : ℝ} (hy : y ≤ 1) : (0,y) ∈ g.region ↔ -g.b/3 ≤ y := by
  simp [region,line]
  constructor
  · intro h; exact h.2.1
  intro h
  exact ⟨by linarith [g.hb'],h,by norm_num [R], by norm_num [R]; linarith⟩

theorem roof_in {x y : ℝ} (hy : -(7/10) ≤ y) (hx : x ≤ R)
    (hw : 0 ≤ x ∨ x^100 ≤ C*(y+1)^99) (he : R+x = 2*y) : 0 < g.P x y - 2*g.Q x y := by
  have hr : 100 < R := by norm_num [R]
  have hl : -(y/10) ≤ x := hw.elim (fun h => by linarith) (fun h => width hy h (by linarith))
  exact g.roof (by linarith) hl (by linarith)

variable {γ : ℝ → Point}

theorem curved (ha : -(7/10) ≤ (γ 0).2) (hw : 0 ≤ (γ 0).1 ∨ (γ 0).1^100 ≤ C*((γ 0).2+1)^99)
    (hd : HasDerivAt γ (g.field.eval (γ 0)) 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (γ t).1 ∨ (γ t).1^100 ≤ C*((γ t).2+1)^99 := by
  rw [eval] at hd
  have hx := vel_fst hd
  have hy := vel_snd hd
  rcases lt_trichotomy (γ 0).1 0 with h|h|h
  · have hh := hw.resolve_left h.not_ge
    have hh' := (((hy.add_const 1).pow 99).const_mul C).sub (hx.pow 100)
    have hp := positive_right hh' (sub_nonneg.mpr hh) (by
      intro he
      simpa only [Nat.cast_ofNat, Nat.reduceSub] using
        g.west h ha (sub_eq_zero.mp he).symm)
    exact hp.mono fun _ ht => Or.inr (sub_nonneg.mp ht.le)
  · have hh : (γ 0).1^100 < C*((γ 0).2+1)^99 := by
      have hpos : 0 < (γ 0).2+1 := by linarith
      rw [h,zero_pow (by decide : 100 ≠ 0)]
      unfold C
      positivity
    have hp := ((((hy.add_const 1).pow 99).const_mul C).sub (hx.pow 100)).continuousAt.eventually
      (lt_mem_nhds (sub_pos.mpr hh))
    exact (hp.filter_mono nhdsWithin_le_nhds).mono fun _ ht => Or.inr (sub_nonneg.mp ht.le)
  · exact ((hx.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds).mono
      fun _ ht => Or.inl ht.le

theorem inward_region : Turn.Inward g.field.eval g.region := by
  rintro γ ⟨ha,hb,hc,hd,he⟩ hγ
  have hw := g.curved ha he hγ
  rw [eval] at hγ
  have hx := vel_fst hγ
  have hy := vel_snd hγ
  have hh := positive_right (hy.sub_const (-(7/10))) (sub_nonneg.mpr ha) (by
    intro h
    have h₁ := sub_eq_zero.mp h
    change 0 < g.Q _ _
    rw [h₁]
    exact g.floor (hb.trans_eq h₁))
  have ht := positive_right (hy.sub ((hx.div_const 1000).const_add (-g.b/3))) (sub_nonneg.mpr hb)
    (by
      intro h
      change (γ 0).2 - (g.line (γ 0).1) = 0 at h
      change 0 < g.Q _ _ - g.P _ _ / 1000
      rw [sub_eq_zero.mp h]
      exact g.tilt _)
  have hr := positive_right (hx.const_sub R) (sub_nonneg.mpr hc) (by
    intro h
    change R - (γ 0).1 = 0 at h
    change 0 < -g.P _ _
    rw [← sub_eq_zero.mp h]
    exact neg_pos.mpr (g.east (by linarith) (by linarith)))
  have hu := positive_right ((hx.const_add R).sub (hy.const_mul 2)) (sub_nonneg.mpr hd) (by
    intro h
    exact g.roof_in ha hc he (sub_eq_zero.mp h))
  filter_upwards [hh,ht,hr,hu,hw] with t h₁ h₂ h₃ h₄ h₅
  exact ⟨sub_nonneg.mp h₁.le,sub_nonneg.mp h₂.le,sub_nonneg.mp h₃.le,
    sub_nonneg.mp h₄.le,h₅⟩

end Shape

end Charts.Chen
end PositiveCycles
