/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Side
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The restoring factor is positive on the entire horizontal projection -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Examples

variable {f : Field} {C : Orbit} {a : ℝ}

theorem ends (hn : Normal f) (hc : PeriodicOrbit f C) :
    ∃ l r : ℝ, (l,0) ∈ C ∧ (r,0) ∈ C ∧ l < r ∧ ∀ z ∈ C, z.1 ∈ Icc l r := by
  obtain ⟨p,hp,hmin⟩ := hc.compact.exists_isMinOn hc.nonempty continuous_fst.continuousOn
  obtain ⟨q,hq,hmax⟩ := hc.compact.exists_isMaxOn hc.nonempty continuous_fst.continuousOn
  have h₁ : p.2 = 0 := by
    obtain ⟨γ,hγ,hr,hd⟩ := hc.rebase hp
    have hm : IsLocalMin (fun t => (γ t).1) 0 := by
      refine Eventually.of_forall fun t => ?_
      dsimp only
      rw [hγ]
      exact hmin (hr ▸ mem_range_self t)
    have hh : f.P.eval (γ 0) = 0 := hm.hasDerivAt_eq_zero (vel_fst (hd 0))
    rw [hγ,hn] at hh
    exact (mul_eq_zero.mp hh).resolve_left (avoids hn hc hp)
  have h₂ : q.2 = 0 := by
    obtain ⟨γ,hγ,hr,hd⟩ := hc.rebase hq
    have hm : IsLocalMax (fun t => (γ t).1) 0 := by
      refine Eventually.of_forall fun t => ?_
      dsimp only
      rw [hγ]
      exact hmax (hr ▸ mem_range_self t)
    have hh : f.P.eval (γ 0) = 0 := hm.hasDerivAt_eq_zero (vel_fst (hd 0))
    rw [hγ,hn] at hh
    exact (mul_eq_zero.mp hh).resolve_left (avoids hn hc hq)
  refine ⟨p.1,q.1,by rwa [← h₁,Prod.mk.eta],by rwa [← h₂,Prod.mk.eta],?_,
    fun _ hz => ⟨hmin hz,hmax hz⟩⟩
  refine (hmin hq).lt_of_ne fun he => ?_
  apply ChordZero.not_flat (l := ⟨1,0,-p.1⟩) hc (Or.inl one_ne_zero)
  intro z hz
  have ha := le_antisymm ((hmax hz).trans he.ge) (hmin hz)
  simp [Line.eval,Line.linear,ha]

theorem base_zero (he : Equilibrium f (a,0)) : base f a = 0 := by
  have h : f.Q.eval (a,0) = 0 := congrArg Prod.snd he
  simpa [Quad.eval,base] using h

theorem rest_ne (hn : Normal f) (hc : C ∈ Nest f (a,0)) {z : Point} (hz : z ∈ C) :
    rest f a z.1 ≠ 0 := by
  intro h
  have ha : a ≠ 0 := (axis hn hc).1
  have h₁ := (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr ha)
  have he : Equilibrium f (z.1,0) := by
    refine Prod.ext (by change f.P.eval _ = 0; rw [hn]; simp) ?_
    change f.Q.eval (z.1,0) = 0
    have h₂ := base_zero hc.2.1
    unfold base at h₂
    simp only [Quad.eval]
    linear_combination h₂ + (z.1-a)*h₁
  obtain ⟨l,r,hl,hr,hlr,hh⟩ := ends hn hc.1.1
  have hpos := sub_pos.mpr hlr
  let t := (z.1-l)/(r-l)
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (hh z hz).1) hpos.le,
      (div_le_one hpos).mpr (by linarith only [(hh z hz).2])⟩
  have heq : (l,0) + t • ((r,0)-(l,0) : Point) = (z.1,0) := by
    ext <;> simp [t,hpos.ne']
  have hi := chord_interior hc.1.1 hl hr ht (heq.symm ▸ he)
  rw [heq] at hi
  have h₃ := (unique_focus hc.1.1).1.unique (show Surrounds f C (z.1,0) from ⟨he,hi⟩) hc.2
  have h₄ : z.1 = a := congrArg Prod.fst h₃
  rw [h₄] at h
  exact (positive_rest hn hc).ne' h

theorem rest_pos (hn : Normal f) (hc : C ∈ Nest f (a,0)) {z : Point} (hz : z ∈ C) :
    0 < rest f a z.1 := by
  obtain ⟨t,_,ht⟩ := hc.2.2.hit (0,1) (by simp)
  have hpos : 0 < rest f a (((a,0) : Point)+t • ((0,1) : Point)).1 := by
    simpa using positive_rest hn hc
  have hp : IsPreconnected C := by
    obtain ⟨γ,T,hγ,rfl⟩ := hc.1.1
    exact isPreconnected_range hγ.continuous
  by_contra! hle
  obtain ⟨w,hw,he⟩ := hp.intermediate_value hz ht
    (show Continuous (fun z : Point => rest f a z.1) by unfold rest; fun_prop).continuousOn
    (show 0 ∈ Icc _ _ from ⟨hle,hpos.le⟩)
  exact rest_ne hn hc hw he

end InvariantBranch
end PositiveCycles
