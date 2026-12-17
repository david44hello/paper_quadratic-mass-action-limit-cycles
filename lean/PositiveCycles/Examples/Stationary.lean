/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Minimum
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Ring

/-! # Stationarity in each time parameter of the minimizing pair -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Isolation

open Set Filter Topology

variable {F : Field} {γ η : ℝ → Point} {T t s : ℝ} {y : Point}

theorem square_deriv {w : Point} (h : HasDerivAt γ w t) :
    HasDerivAt (square ∘ γ) (2*inner₂ (γ t) w) t := by
  have hx := vel_fst h
  have hy := vel_snd h
  convert (hx.mul hx).add (hy.mul hy) using 1
  · rfl
  unfold inner₂
  ring

theorem cost_deriv (h : PeriodicSolution F γ T) (t : ℝ) (y : Point) :
    HasDerivAt (fun u => cost (lift F γ T u) y)
      (2*Real.exp (phase F γ T t) * (growth F (meanTrace F γ T) (γ t) * square (y-γ t) -
        square (F.eval (γ t))*inner₂ (y-γ t) (F.eval (γ t)))) t := by
  have hd := square_deriv ((h.2.2.1 t).const_sub y)
  convert (weight_deriv h t).mul hd using 1
  · rfl
  simp only [Function.comp_apply,inner₂,weight,Prod.fst_neg,Prod.snd_neg]
  ring

theorem stationary_first (h : PeriodicSolution F γ T)
    (hm : ∀ u, cost (lift F γ T t) y ≤ cost (lift F γ T u) y) :
    growth F (meanTrace F γ T) (γ t) * square (y-γ t) -
      square (F.eval (γ t))*inner₂ (y-γ t) (F.eval (γ t)) = 0 := by
  have hmin : IsLocalMin (fun u => cost (lift F γ T u) y) t := Eventually.of_forall hm
  have he := hmin.hasDerivAt_eq_zero (cost_deriv h t y)
  exact (mul_eq_zero.mp he).resolve_left (mul_pos (by norm_num) (Real.exp_pos _)).ne'

theorem stationary_second (h : PeriodicSolution F γ T) (hd : HasDerivAt η (F.eval (η s)) s)
    (hm : ∀ u, cost (lift F γ T t) (η s) ≤ cost (lift F γ T t) (η u)) :
    inner₂ (η s-γ t) (F.eval (η s)) = 0 := by
  have hmin : IsLocalMin (fun u => cost (lift F γ T t) (η u)) s := Eventually.of_forall hm
  have he := hmin.hasDerivAt_eq_zero
    ((square_deriv (hd.sub_const (γ t))).const_mul (weight F γ T t))
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (weight_pos h t).ne')).resolve_left
    (by norm_num)

end Isolation

open Set Isolation

/-- Nonzero mean divergence isolates a periodic image of a quadratic field. -/
theorem multiplier_isolation : MultiplierIsolation := by
  intro F γ T h hn
  have ha : meanTrace F γ T ≠ 0 := div_ne_zero hn h.1.ne'
  refine ⟨⟨γ,T,h,rfl⟩,neighborhood F (meanTrace F γ T) (range (lift F γ T)),
    open_neighborhood _ _ (compact_lift h),covered h ha,?_⟩
  intro D hd hu
  by_contra hne
  obtain ⟨t,y,hy,hgap,hm⟩ := min_pair h hd hu
  have ho : PeriodicOrbit F (range γ) := ⟨γ,T,h,rfl⟩
  have hdiff : y ≠ γ t := fun he =>
    Set.disjoint_left.mp (hd.disjoint ho hne) hy (he.symm ▸ mem_range_self t)
  obtain ⟨η,hη,hr,hdη⟩ := hd.rebase hy
  have hs := stationary_second (s := 0) (t := t) h (hdη 0) (by
    intro u
    rw [hη]
    exact hm t (η u) (hr ▸ mem_range_self u))
  rw [hη] at hs
  exact hgap (stationary_gap hdiff (stationary_first h (fun u => hm u y hy)) hs)

end PositiveCycles.Examples
