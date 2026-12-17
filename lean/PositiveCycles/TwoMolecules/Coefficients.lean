/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.TwoMolecules.Weight
public import PositiveCycles.Examples.Action
public import PositiveCycles.Four.Nonisolation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Signs forced by the product bound and the conservative case -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace TwoMolecules

open Examples

theorem nonpos {l : List ℝ} (h : ∀ x ∈ l, x ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons]
    exact add_nonpos (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

theorem pure {N : Network} (hN : Admissible N) (hp : ∀ a ∈ N, a.k + a.l ≤ 2) :
    (massAction N).P.xx ≤ 0 ∧ (massAction N).Q.yy ≤ 0 := by
  constructor
  · change coeff N Reaction.dx 2 0 ≤ 0
    apply nonpos
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    split
    · rename_i hh
      have hk : a.k ≤ a.i := by have := hp a ha; omega
      exact mul_nonpos_of_nonneg_of_nonpos (hN _ ha).1.le
        (sub_nonpos.mpr (Nat.cast_le.mpr hk))
    exact le_rfl
  · change coeff N Reaction.dy 0 2 ≤ 0
    apply nonpos
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    split
    · rename_i hh
      have hk : a.l ≤ a.j := by have := hp a ha; omega
      exact mul_nonpos_of_nonneg_of_nonpos (hN _ ha).1.le
        (sub_nonpos.mpr (Nat.cast_le.mpr hk))
    exact le_rfl

def Flat (f : Field) : Prop :=
  f.P.c = 0 ∧ f.P.y = 0 ∧ f.P.yy = 0 ∧ f.P.xx = 0 ∧
  f.Q.c = 0 ∧ f.Q.x = 0 ∧ f.Q.xx = 0 ∧ f.Q.yy = 0

variable {f : Field} {C : Orbit}

theorem flat_of_nonneg (h : Kinetic f) (ha : f.P.xx ≤ 0) (hb : f.Q.yy ≤ 0)
    {z : Point} (hz : Positive z) (he : 0 ≤ u z * f.trace z - du z (f.eval z)) : Flat f := by
  obtain ⟨hc,hy,hd,hc',hx,hd'⟩ := h
  obtain ⟨hu,hv⟩ := hz
  have h₁ := mul_nonneg hc hv.le
  have h₂ := mul_nonneg hy (sq_nonneg z.2)
  have h₃ := mul_nonneg hd (pow_nonneg hv.le 3)
  have h₄ := mul_nonpos_of_nonpos_of_nonneg ha (mul_nonneg (sq_nonneg z.1) hv.le)
  have h₅ := mul_nonneg hc' hu.le
  have h₆ := mul_nonneg hx (sq_nonneg z.1)
  have h₇ := mul_nonneg hd' (pow_nonneg hu.le 3)
  have h₈ := mul_nonpos_of_nonpos_of_nonneg hb (mul_nonneg hu.le (sq_nonneg z.2))
  simp only [u,du,Field.eval,Field.trace,Quad.dx,Quad.dy,Quad.eval] at he
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> by_contra hn
  · linarith [mul_pos (hc.lt_of_ne (Ne.symm hn)) hv]
  · linarith [mul_pos (hy.lt_of_ne (Ne.symm hn)) (sq_pos_of_pos hv)]
  · linarith [mul_pos (hd.lt_of_ne (Ne.symm hn)) (pow_pos hv 3)]
  · linarith [mul_neg_of_neg_of_pos (ha.lt_of_ne hn) (mul_pos (sq_pos_of_pos hu) hv)]
  · linarith [mul_pos (hc'.lt_of_ne (Ne.symm hn)) hu]
  · linarith [mul_pos (hx.lt_of_ne (Ne.symm hn)) (sq_pos_of_pos hu)]
  · linarith [mul_pos (hd'.lt_of_ne (Ne.symm hn)) (pow_pos hu 3)]
  · linarith [mul_neg_of_neg_of_pos (hb.lt_of_ne hn) (mul_pos hu (sq_pos_of_pos hv))]

def conserved (f : Field) (z : Point) :=
  f.P.x * Real.log z.2 + f.P.xy*z.2 - (f.Q.y * Real.log z.1 + f.Q.xy*z.1)

theorem integral (hf : Flat f) : Four.Transverse f {z | Positive z} (conserved f) := by
  intro γ t v hz hd
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hf
  obtain ⟨hx,hy⟩ := show Positive (γ t) from hz
  have hdx := vel_fst hd
  have hdy := vel_snd hd
  refine ⟨_,inv_ne_zero (mul_pos hx hy).ne',?_⟩
  convert! ((((hdy.log hy.ne').const_mul f.P.x).add (hdy.const_mul f.P.xy)).sub
    (((hdx.log hx.ne').const_mul f.Q.y).add (hdx.const_mul f.Q.xy))) using 1
  simp only [cross,Field.eval,Quad.eval,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  field_simp
  ring

theorem conservative_case (hf : Flat f) (hc : PositiveCycle f C) : False := by
  obtain ⟨p,hp⟩ := enclosed hc.1.1
  have ho : IsOpen {z | Positive z} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  exact (integral hf).impossible ho (show C ∈ Nest f p from ⟨hc.1,hp⟩) hc.2

end TwoMolecules
end PositiveCycles
