/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ChartDet
public import PositiveCycles.ClassicalBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # The nonreal intersection pair stays nonreal for fixed-endpoint perturbations -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts
open Examples

/-- On the first axis both components vanish at 0 and 1. Cancel
the common factor y(y−1) by taking the indicated linear combination. -/
def denom (g : Field) : ℝ := g.Q.yy*g.P.xy - g.P.yy*g.Q.xy
def intercept (g : Field) := (g.P.yy*g.Q.x - g.Q.yy*g.P.x) / denom g
def gradient (g : Field) := (g.P.yy*g.Q.xx - g.Q.yy*g.P.xx) / denom g

def lead (g : Field) := g.P.xx + g.P.xy*gradient g + g.P.yy*(gradient g)^2
def middle (g : Field) :=
  g.P.x + g.P.y*gradient g + g.P.xy*intercept g + 2*g.P.yy*intercept g*gradient g
def base (g : Field) := g.P.c + g.P.y*intercept g + g.P.yy*(intercept g)^2
def discriminant (g : Field) := (middle g)^2 - 4*lead g*base g

theorem base_values (a : Data) :
    denom a.field = a.M ∧ discriminant a.field = a.disc := by
  have hd : denom a.field = a.M := by simp [denom, Data.field]
  have he : intercept a.field = a.k := by rw [intercept, hd]; simp [Data.field, Data.k]
  have hg : gradient a.field = a.h := by rw [gradient, hd]; simp [Data.field, Data.h]
  refine ⟨hd, ?_⟩
  simp only [discriminant, lead, middle, base, he, hg]
  simp only [Data.field, Data.disc,
    Data.c₂, Data.c₁, Data.c₀]
  ring

theorem local_signs {a : Data} (ha : Family a) :
    ∀ᶠ g in 𝓝 a.field, g.P.yy ≠ 0 ∧ denom g ≠ 0 ∧ discriminant g < 0 := by
  have hd : Continuous denom := by unfold denom; fun_prop
  have hn : denom a.field ≠ 0 := by rw [(base_values a).1]; exact (zero_lt_one.trans ha.parameters.1).ne'
  have hk : ContinuousAt intercept a.field := by
    unfold intercept
    exact ContinuousAt.div (by fun_prop) hd.continuousAt hn
  have hh : ContinuousAt gradient a.field := by
    unfold gradient
    exact ContinuousAt.div (by fun_prop) hd.continuousAt hn
  have hc : ContinuousAt discriminant a.field := by
    have h₂ : ContinuousAt lead a.field := continuous_P_xx.continuousAt.add
      (continuous_P_xy.continuousAt.mul hh) |>.add (continuous_P_yy.continuousAt.mul (hh.pow 2))
    have h₁ : ContinuousAt middle a.field := ((continuous_P_x.continuousAt.add
      (continuous_P_y.continuousAt.mul hh)).add (continuous_P_xy.continuousAt.mul hk)).add
      ((((continuousAt_const (y := (2:ℝ))).mul continuous_P_yy.continuousAt).mul hk).mul hh)
    have h₀ : ContinuousAt base a.field := (continuous_P_c.continuousAt.add
      (continuous_P_y.continuousAt.mul hk)).add (continuous_P_yy.continuousAt.mul (hk.pow 2))
    exact (h₁.pow 2).sub (((continuousAt_const (y := (4:ℝ))).mul h₂).mul h₀)
  exact (continuous_P_yy.continuousAt.eventually_ne (show a.field.P.yy ≠ 0 from one_ne_zero)).and
    ((hd.continuousAt.eventually_ne hn).and
      (hc.eventually (gt_mem_nhds (by rw [(base_values a).2]; exact ha.negative))))

variable {g : Field}

theorem combination (h₀ : Equilibrium g 0) (h₁ : Equilibrium g (0,1))
    (hn : denom g ≠ 0) (z : Point) :
    g.P.yy*g.Q.eval z - g.Q.yy*g.P.eval z =
      z.1 * denom g * (intercept g + gradient g*z.1 - z.2) := by
  have hp : g.P.eval 0 = 0 := congrArg Prod.fst h₀
  have hq : g.Q.eval 0 = 0 := congrArg Prod.snd h₀
  have hp' : g.P.eval (0,1) = 0 := congrArg Prod.fst h₁
  have hq' : g.Q.eval (0,1) = 0 := congrArg Prod.snd h₁
  simp [Quad.eval] at hp hq hp' hq'
  simp only [Quad.eval, intercept, gradient, hp, hq]
  field_simp
  unfold denom
  linear_combination z.2*g.P.yy*hq' - z.2*g.Q.yy*hp' - z.2*g.P.yy*hq + z.2*g.Q.yy*hp

theorem restricted (g : Field) (x : ℝ) :
    g.P.eval (x,intercept g + gradient g*x) = lead g*x^2 + middle g*x + base g := by
  unfold Quad.eval lead middle base
  simp only
  ring

theorem only_pair (h₀ : Equilibrium g 0) (h₁ : Equilibrium g (0,1))
    (hy : g.P.yy ≠ 0) (hn : denom g ≠ 0) (hd : discriminant g < 0)
    (z : Point) (hz : Equilibrium g z) : z = 0 ∨ z = (0,1) := by
  have hp : g.P.eval z = 0 := congrArg Prod.fst hz
  have hq : g.Q.eval z = 0 := congrArg Prod.snd hz
  have h := combination h₀ h₁ hn z
  rw [hp, hq, mul_zero, mul_zero, sub_zero] at h
  rcases mul_eq_zero.mp h.symm with hx | ht
  · have hx' := (mul_eq_zero.mp hx).resolve_right hn
    have hb : g.P.eval 0 = 0 := congrArg Prod.fst h₀
    have he : g.P.eval (0,1) = 0 := congrArg Prod.fst h₁
    simp [Quad.eval, hx'] at hb he hp
    have hy' : g.P.yy * (z.2 * (z.2-1)) = 0 := by
      linear_combination hp - z.2*he + (z.2-1)*hb
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hy').resolve_left hy) with h | h
    · exact Or.inl (Prod.ext hx' h)
    · exact Or.inr (Prod.ext hx' (sub_eq_zero.mp h))
  · have he : z = (z.1, intercept g + gradient g*z.1) := Prod.ext rfl (sub_eq_zero.mp ht).symm
    rw [he, restricted] at hp
    unfold discriminant at hd
    linarith [sq_nonneg (2*lead g*z.1+middle g), congrArg (fun t => 4*lead g*t) hp]

end Charts
end PositiveCycles
