/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Mixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The angular root must be simple in the original field -/

@[expose] public section
noncomputable section
namespace PositiveCycles.ExactFrame
open Set Filter Topology Charts Four Plane

variable {f : Field} {p q : Point} {m : Form} {u : ℝ}

def linearFactor (m : Form) (u : ℝ) :=
  m.a11+2*m.a02*u+R m u-2*R m u*(m.J u/K m u)

def squareFactor (m : Form) (u : ℝ) :=
  K m u*m.a02 + (R m u)^2 - linearFactor m u*R m u - (m.J u/K m u)*(R m u)^2

namespace Raw

variable (s : Raw m u)

theorem sample_top (t : ℝ) :
    s.system.Q.xx + s.system.Q.xy*(K m u*t + R m u*scaleX m u) +
      s.system.Q.yy*(K m u*t + R m u*scaleX m u)^2 -
      R m u*scaleX m u*(K m u*t + R m u*scaleX m u) =
    K m u*(m.J u*t^2+(m.a11+2*m.a02*u)*t*scaleX m u + m.a02*(scaleX m u)^2) := by
  let v : Point := (t,u*t+scaleX m u)
  have he : s.L v = (1,K m u*t+R m u*scaleX m u) := by
    ext <;> simp [v,L,basis,s.scale_ne]
  have hh := s.top_eq v
  rw [he,s.first] at hh
  simp only [v,Quad.top,Form.field] at hh
  unfold Form.J
  linear_combination hh

theorem xy : s.system.Q.xy = scaleX m u * linearFactor m u := by
  have hp := s.sample_top 1
  have hn := s.sample_top (-1)
  rw [s.yy] at hp hn
  apply mul_left_cancel₀ s.regular
  unfold linearFactor
  linear_combination (hp - hn) / 2

theorem xx : s.system.Q.xx = (scaleX m u)^2 * squareFactor m u := by
  have he := s.sample_top 0
  rw [s.xy,s.yy] at he
  unfold squareFactor
  linear_combination he

theorem simple (s : Raw m u) (d : Loaded m) (h : Crossing m u) : 0 < m.a02*m.B' u := by
  rcases h with h|⟨hz,he⟩
  · exact h
  have hk : K m u = m.J u := by simp [K,hz]
  have hn := right_ne_zero_of_mul s.radial.ne
  have h₀ : linearFactor m u = 0 := by
    rw [linearFactor,hk,div_self hn]
    unfold R
    unfold curl at he
    linarith only [he]
  have h₁ := raw_mixed d s
  rw [s.xy,h₀,mul_zero] at h₁
  exact (lt_irrefl _ h₁).elim

end Raw

theorem original_direction (hp : ¬ (Nest m.field 0).Subsingleton)
    (hq : Occupied m.field e₂) : ∃ u : ℝ, Selected m u := by
  let d : Loaded m := ⟨hp,hq⟩
  obtain ⟨w,he,hr,hc⟩ := crossing_direction d.axis d.leading d.transverse
  have hs : 0 ≤ m.a02*m.B' w :=
    hc.elim (fun h => h.le) fun h => by rw [h.1,mul_zero]
  have hk : m.a02*K m w < 0 := by rw [K,mul_sub]; exact sub_neg.mpr (hr.trans_le hs)
  have ht : R m w ≠ 0 := by
    intro hz
    have ha : m.a02 ≠ 0 := d.axis.normal
    have hw : m.b02/m.a02 = w := (div_eq_iff ha).mpr (sub_eq_zero.mp hz)
    have h := slope_identity d.axis w
    rw [he,hw,sub_self,mul_zero,zero_mul,zero_add] at h
    have hw' := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left d.axis.positive.ne')
    exact d.transverse ((div_eq_iff ha).mp (hw.trans hw'))
  let s : Raw m w := ⟨d.first.focus_direct,hq.focus_direct,he,hr,hk,ht⟩
  exact ⟨w,d.axis,d.disc,d.leading,he,hr,s.simple d hc,ht,s.left,s.right⟩

end PositiveCycles.ExactFrame
