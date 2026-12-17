/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Region
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Trimming an annulus to strictly positive angular speed -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

namespace Shape
variable (g : Shape)

def ax (x y : ℝ) := y*(g.a-6*x+c*y)-g.Q x y-x*(-g.b+4/9*x-3*y)
def ay (x y : ℝ) := g.P x y + y*(1+c*x+2*y) + 3*x^2
def motion (x y : ℝ) := g.ax x y * g.P x y + g.ay x y * g.Q x y
def weight (z : Point) := g.W z.1 z.2

theorem cw : Continuous g.weight := by unfold weight W P Q; fun_prop

theorem derivative {γ : ℝ → Point} (hd : HasDerivAt γ (g.field.eval (γ 0)) 0) :
    HasDerivAt (g.weight ∘ γ) (g.motion (γ 0).1 (γ 0).2) 0 := by
  rw [eval] at hd
  have hx := vel_fst hd
  have hy := vel_snd hd
  have hp := ((((hx.const_mul g.a).add hy).sub ((hx.pow 2).const_mul 3)).add
    ((hx.const_mul c).mul hy)).add (hy.pow 2)
  have hq := hx.mul (((hx.const_mul (2/9)).const_add (-g.b)).sub (hy.const_mul 3))
  convert! (hy.mul hp).sub (hx.mul hq) using 1
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,motion,ax,ay,P,Q]
  norm_num
  ring

theorem tangent {x y : ℝ} (hy : -(7/10) ≤ y) (hp : 0 < x^2+y^2) (hw : g.W x y = 0) :
    0 < g.motion x y := by
  obtain ⟨hx,hn⟩ := g.turning hy hp hw
  have he := (half_pos hp).trans_le (g.lower x y)
  have hi : x*g.motion x y = g.P x y*(3*g.W x y-g.energy x y)-g.W x y*g.ay x y := by
    unfold motion W energy ax ay P Q
    ring
  rw [hw,mul_zero,zero_mul,sub_zero,zero_sub] at hi
  exact pos_of_mul_pos_right (hi.symm ▸ mul_pos_of_neg_of_neg hn (neg_neg_of_pos he)) hx.le

structure Band (g : Shape) where
  K : Set Point
  U : ℝ
  interval : -g.b/3 < U ∧ U < 0
  compact : IsCompact K
  sub : K ⊆ g.region
  away : ∀ z ∈ K, 0 < z.1^2+z.2^2
  inward : Turn.Inward g.field.eval K
  axis : ∀ {y : ℝ}, y < 0 → ((0,y) ∈ K ↔ y ∈ Icc (-g.b/3) U)

namespace Band
variable {g : Shape} (h : Band g)

theorem cutoff :
    ∃ e > (0:ℝ), e < 3/10*h.U^2 ∧ ∀ z ∈ h.K, g.weight z ∈ Icc 0 e → 0 < g.motion z.1 z.2 := by
  let bad := {z : Point | 0 ≤ g.weight z} ∩ {z : Point | g.motion z.1 z.2 ≤ 0}
  have hb : IsClosed bad := by
    have hm : Continuous (fun z : Point => g.motion z.1 z.2) := by
      unfold motion ax ay P Q; fun_prop
    exact (isClosed_le continuous_const g.cw).inter (isClosed_le hm continuous_const)
  obtain ⟨r,hr,hmin⟩ := (h.compact.inter_right hb).exists_forall_le'
    g.cw.continuousOn (a := 0) (by
      rintro z ⟨hz,hw,hv⟩
      exact lt_of_le_of_ne hw fun he => hv.not_gt (g.tangent (h.sub hz).1 (h.away _ hz) he.symm))
  obtain ⟨e,he,he'⟩ := exists_between (lt_min hr
    (show 0 < 3/10*h.U^2 from mul_pos (by norm_num) (sq_pos_of_ne_zero h.interval.2.ne)))
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he'
  exact ⟨e,he,he₂,fun z hz hw => lt_of_not_ge fun hh =>
    (hw.2.trans_lt he₁).not_ge (hmin z ⟨hz,hw.1,hh⟩)⟩

end Band
end Shape

end Charts.Chen
end PositiveCycles
