/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.SpinLog
public import PositiveCycles.Finiteness.SpinRates
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Uniform bounds on one traversal in the original time variable -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Spin
open Set Filter Topology Plane Focal Real

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

variable {w v : Point} {γ : ℝ → Point} {t T : ℝ}

open Coverage

theorem time_direction (ho : Oriented f C z γ T) :
    ∃ η, PeriodicSolution f η T ∧ range η = C ∧ ∀ s ∈ Ioo 0 T, η s ≠ η 0 := by
  obtain ⟨ht,hper,hC,hj,⟨σ,hs,hd⟩,_⟩ := ho
  have hfirst (s : ℝ) (h : s ∈ Ioo 0 T) : γ s ≠ γ 0 :=
    fun he => h.1.ne' (hj ⟨h.1.le,h.2⟩ ⟨le_rfl,ht⟩ he)
  have hm : T/2 ∈ Ioo 0 T := ⟨half_pos ht,half_lt_self ht⟩
  rcases hs with rfl | rfl
  · exact ⟨γ,⟨ht,hper,fun t => by simpa using (hd t).1,_,_,hfirst _ hm⟩,hC,hfirst⟩
  let η := fun t => γ (0-t)
  have he (s : ℝ) (h : s ∈ Ioo 0 T) : η s ≠ η 0 := by
    have hu : T-s ∈ Ioo 0 T := ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩
    intro he
    apply hfirst _ hu
    rw [show T-s = 0-s+T by ring,hper]
    simpa only [η,sub_zero] using he
  refine ⟨η,⟨ht,hper.const_sub 0,?_,_,_,he _ hm⟩,?_,he⟩
  · intro t
    simpa [Function.comp_def,η] using
      (hd (0-t)).1.scomp t ((hasDerivAt_id' t).const_sub 0)
  · rw [← hC]
    ext u
    exact ⟨fun ⟨s,h⟩ => ⟨0-s,h⟩,fun ⟨s,h⟩ => ⟨0-s,by simpa [η] using h⟩⟩

theorem traversal {w : Point} (hc : C ∈ Nest f z) (hw : w ∈ C) :
    ∃ (γ : ℝ → Point) (T : ℝ), PeriodicSolution f γ T ∧ range γ = C ∧ γ 0 = w ∧
      InjOn γ (Ico 0 T) ∧ ∃ y ∈ C, |rate f z y| * T = 2 * π := by
  obtain ⟨g,T,ho⟩ := oriented_contour hc.1.1 hc.2
  obtain ⟨η,hη,hC,he⟩ := time_direction ho
  obtain ⟨u,rfl⟩ := (show w ∈ range η from hC.symm ▸ hw)
  obtain ⟨hγ,hr⟩ := Section.shifted hη u
  refine ⟨_,_,hγ,hr.trans hC,by simp,least_injective ?_,one_rate ho⟩
  intro s hs t ht
  have hp := Examples.ChordZero.equal_shift hγ ht
  apply he _ hs
  simpa only [neg_add_cancel,show -u+s+u = s by ring] using hp (-u)

theorem periods (hf : Canonical f p q) (hz : z = p ∨ z = q)
    (ho : Occupied f z) (hb : 0 < f.Q.xy) (he : Balance.atZero f ≠ Balance.atInfinity f) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ C ∈ Nest f z, ∀ w ∈ C,
      ∃ (γ : ℝ → Point) (T : ℝ), T ∈ Icc b B ∧ PeriodicSolution f γ T ∧
        range γ = C ∧ γ 0 = w ∧ InjOn γ (Ico 0 T) := by
  obtain ⟨K,hk,hm,hs,hsub⟩ := Envelope.compact_nest hf hz ho hb he
  have hr (w) (hw : w ∈ K) (hw' : Equilibrium f w) : w = z := by
    have hx := hs w hw
    rcases hf.only w hw' with rfl | rfl <;> rcases hz with rfl | rfl
    · rfl
    · exact False.elim ((mul_neg_of_pos_of_neg hf.ordered.2 hf.ordered.1).not_ge hx.le)
    · exact False.elim ((mul_neg_of_neg_of_pos hf.ordered.1 hf.ordered.2).not_ge hx.le)
    · rfl
  obtain ⟨D,hD⟩ := ho
  obtain ⟨m,M,h₁,h₂,hv⟩ := rates hk hm (Examples.enclosed_focus hD.1.1 hD.2) hr
  refine ⟨2*π/M,2*π/m,div_pos two_pi_pos h₂,div_pos two_pi_pos h₁,?_⟩
  intro C hc w hw
  obtain ⟨g,T,hg,hC,h₀,hj,y,hy,ht⟩ := traversal hc hw
  have hh := hv C hc (hsub C hc) y hy
  refine ⟨g,T,?_,hg,hC,h₀,hj⟩
  rw [mem_Icc,div_le_iff₀ h₂,le_div_iff₀ h₁,← ht,mul_comm _ T]
  exact ⟨mul_le_mul_of_nonneg_left hh.2 hg.1.le,mul_le_mul_of_nonneg_left hh.1 hg.1.le⟩

end PositiveCycles.Spin
