/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Origin.Angular
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A weighted monotonicity criterion outside the small disk -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Origin

open PositiveCycles.Charts.Small

open Real Examples

def Region (z : Point) : Prop :=
  1/10^12 < Small.ρ z ∧ 0 < w z ∧ z.2 < 1/24 + z.1/30 ∧ 0 < spin z

variable {C : Orbit} {z : Point} {γ : ℝ → Point} {t a : ℝ} {H D : Point → ℝ}

theorem outside (hc : C ∈ Nest song.field 0) (hn : ¬ HasHit C) (hz : z ∈ C) :
    Region z :=
  ⟨lt_of_not_ge fun h => hn (enters hc.1.1 hz h), w_pos hc hz, below hc hz, spin_pos hc hz⟩

def dw (z : Point) := (song.field.eval z).1-song.M*(song.field.eval z).2

theorem w_deriv (hd : HasDerivAt γ (song.field.eval (γ t)) t) :
    HasDerivAt (w ∘ γ) (dw (γ t)) t :=
  ((vel_fst hd).const_add 1).sub ((vel_snd hd).const_mul song.M)

def weighted (a : ℝ) (H : Point → ℝ) (z : Point) := exp (-a * log (w z))*H z

theorem weighted_deriv (a : ℝ) (h : 0 < w (γ t))
    (hd : HasDerivAt γ (song.field.eval (γ t)) t)
    (he : HasDerivAt (H ∘ γ) (D (γ t)) t) :
    HasDerivAt (weighted a H ∘ γ)
      (exp (-a * log (w (γ t))) / w (γ t) *
        (w (γ t)*D (γ t) - a*dw (γ t)*H (γ t))) t := by
  convert ((((w_deriv hd).log h.ne').const_mul (-a)).exp).mul he using 1
  · rfl
  simp only [Function.comp_apply]
  field_simp
  ring

theorem criterion (a : ℝ) (H D : Point → ℝ)
    (hd : ∀ γ : ℝ → Point, ∀ t, HasDerivAt γ (song.field.eval (γ t)) t →
      HasDerivAt (H ∘ γ) (D (γ t)) t)
    (hp : ∀ z, Region z → 0 < w z*D z - a*dw z*H z)
    (hc : C ∈ Nest song.field 0) : HasHit C := by
  by_contra hn
  obtain ⟨γ,T,hγ,rfl⟩ := hc.1.1
  have hz (t : ℝ) := outside hc hn (mem_range_self t)
  have hu (t : ℝ) := weighted_deriv a (hz t).2.1 (hγ.2.2.1 t) (hd γ t (hγ.2.2.1 t))
  have hm : StrictMono (weighted a H ∘ γ) := by
    apply strictMono_of_hasDerivAt_pos hu
    intro t
    exact mul_pos (div_pos (exp_pos _) (hz t).2.1) (hp _ (hz t))
  exact (hm hγ.1).ne (congrArg (weighted a H) (by simpa using (hγ.2.1 0).symm))

end Charts.Origin
end PositiveCycles
