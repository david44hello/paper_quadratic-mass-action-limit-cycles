/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Origin.Caps
public import PositiveCycles.Origin.Criterion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A polynomial test for the exterior multiplier on a missed-section cycle -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Origin

open PositiveCycles.Charts.Small

open Real

def Exterior (z : Point) :=
  1/10^12 < Small.ρ z ∧ z.2 < 19/500 ∧ z.2 < 99/2500+(13/200)*z.1

theorem necessary {C : Orbit} (hc : C ∈ Nest song.field 0) (hm : ¬ HasHit C)
    {z : Point} (hz : z ∈ C) : Exterior z :=
  ⟨(outside hc hm hz).1,height hc hz,west_cap hc hz⟩

theorem negative_axis {C : Orbit} (h : Inside C 0) :
    ∃ y < (0:ℝ), ((0:ℝ),y) ∈ C := by
  obtain ⟨t,ht,he⟩ := h.hit (0,-1) (by simp)
  have ht' := ht.lt_of_ne (fun e => h.1 (by simpa [← e] using he))
  exact ⟨-t,neg_neg_of_pos ht',by simpa using he⟩

def weightedValue (a : ℝ) (H : Point → ℝ) (γ : ℝ → Point) (t : ℝ) :=
  exp (-(logMultiplier song.field γ t)/a)*H (γ t)

theorem multiplier_test {a : ℝ} (ha : 0 < a) (H D : Point → ℝ)
    (hd : ∀ γ : ℝ → Point, ∀ t, HasDerivAt γ (song.field.eval (γ t)) t →
      HasDerivAt (H ∘ γ) (D (γ t)) t)
    (hb : ∀ y < (0:ℝ), 0 < H (0,y))
    (hp : ∀ z, Exterior z → 0 < H z * song.field.trace z - a*D z)
    {γ : ℝ → Point} {T : ℝ} (h : PeriodicSolution song.field γ T)
    (hn : range γ ∈ Nest song.field 0) (hm : ¬ HasHit (range γ)) :
    0 < logMultiplier song.field γ T := by
  have hu : StrictAnti (weightedValue a H γ) := by
    apply strictAnti_of_deriv_neg
    intro t
    have h₁ := (((Examples.Isolation.trace_deriv h t).neg.div_const a).exp).mul
      (hd _ t (h.2.2.1 t))
    have h₂ : HasDerivAt (weightedValue a H γ)
        (-(exp (-(logMultiplier song.field γ t)/a)/a) *
          (H (γ t) * song.field.trace (γ t) - a*D (γ t))) t := by
      convert h₁ using 1
      · rfl
      simp only [Function.comp_apply,Pi.neg_apply]
      field_simp
      ring
    rw [h₂.deriv]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (exp_pos _) ha))
      (hp _ (necessary hn hm (mem_range_self t)))
  obtain ⟨y,hy,t,ht⟩ := negative_axis hn.2.2
  have hl := hu (lt_add_of_pos_right t h.1)
  rw [weightedValue,weightedValue,h.2.1 t,ht,Examples.Isolation.period_sum h,
    mul_lt_mul_iff_left₀ (hb y hy),exp_lt_exp,div_lt_div_iff_of_pos_right ha] at hl
  linarith

end Charts.Origin
end PositiveCycles
