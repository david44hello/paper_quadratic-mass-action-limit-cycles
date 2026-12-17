/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The damping line has a root on every periodic image -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Examples

variable {f : Field} {a : ℝ} {S : Orbit}

theorem drift (hn : Normal f) {z : ℝ → Point} {t : ℝ}
    (hx : 0 < a*(z t).1) (hd : HasDerivAt z (f.eval (z t)) t) :
    HasDerivAt (energy f a ∘ z) (weight f (z t).1 * damping f (z t).1 * (z t).2^2) t := by
  convert energy_deriv hn hx hd using 1
  have hne := right_ne_zero_of_mul hx.ne'
  simp only [cross,Field.eval,hn _]
  field_simp
  ring

theorem root (hn : Normal f) (hs : PeriodicOrbit f S) (hp : ∀ z ∈ S, 0 < a*z.1) :
    ∃ z ∈ S, damping f z.1 = 0 := by
  have hc : IsPreconnected S := by
    obtain ⟨γ,T,h,rfl⟩ := hs
    exact isPreconnected_range h.continuous
  by_contra! h
  obtain ⟨k,hk⟩ : ∃ k : ℝ, ∀ z ∈ S, 0 < k * damping f z.1 := by
    by_cases hh : ∀ z ∈ S, 0 < damping f z.1
    · exact ⟨1,fun z hz => by simpa using hh z hz⟩
    push Not at hh
    obtain ⟨x,hx,hx'⟩ := hh
    refine ⟨-1,fun y hy => ?_⟩
    rw [neg_one_mul,neg_pos]
    by_contra! hy'
    have hcont : Continuous (fun z : Point => damping f z.1) := by unfold damping; fun_prop
    obtain ⟨z,hz,he⟩ := hc.intermediate_value hx hy hcont.continuousOn (mem_Icc.mpr ⟨hx',hy'⟩)
    exact h z hz he
  apply ChordZero.not_flat (l := ⟨0,1,0⟩) hs (Or.inr one_ne_zero)
  obtain ⟨γ,T,hγ,rfl⟩ := hs
  let D := fun t => k * (weight f (γ t).1 * damping f (γ t).1 * (γ t).2^2)
  let E := fun t => k * energy f a (γ t)
  have he : Function.Periodic E T := hγ.2.1.comp (fun z => k * energy f a z)
  have hd (t) : HasDerivAt E (D t) t :=
    (drift hn (hp _ (mem_range_self t)) (hγ.2.2.1 t)).const_mul _
  have hm (t) : 0 < k * (weight f (γ t).1 * damping f (γ t).1) := by
    rw [mul_left_comm]
    exact mul_pos (weight_pos _ _) (hk _ (mem_range_self t))
  have hu (t) : 0 ≤ D t := by
    unfold D
    rw [← mul_assoc]
    exact mul_nonneg (hm t).le (sq_nonneg _)
  rintro _ ⟨t,rfl⟩
  have hh := Cherkas.periodic_mono hγ.1 he hd hu t
  unfold D at hh
  rw [← mul_assoc] at hh
  have hz := sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left (hm t).ne')
  simp [Line.eval,Line.linear,hz]

end InvariantBranch
end PositiveCycles
