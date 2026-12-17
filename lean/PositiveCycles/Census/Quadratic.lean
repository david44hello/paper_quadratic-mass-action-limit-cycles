/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Single
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # A binary quadratic on a positive cone -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

structure Form where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Form

def F (m : Form) (x y : ℝ) := m.a*x^2 + m.b*x*y + m.c*y^2
def Zero (m : Form) := m.a = 0 ∧ m.b = 0 ∧ m.c = 0
def Plus (m : Form) := 0 ≤ m.a ∧ 0 ≤ m.b ∧ 0 ≤ m.c
def Minus (m : Form) := m.a ≤ 0 ∧ m.b ≤ 0 ∧ m.c ≤ 0
def Mixed (m : Form) := ¬ m.Plus ∧ ¬ m.Minus ∧ m.a*m.c ≤ 0

def neg (m : Form) : Form := ⟨-m.a,-m.b,-m.c⟩

variable {m : Form} {x y a b c : ℝ}

theorem at_neg (m : Form) (x y : ℝ) : m.neg.F x y = -m.F x y := by
  unfold F neg
  dsimp
  ring

theorem nonzero (hn : ¬m.Zero) (hu : m.Plus ∨ m.Minus) (hx : 0 < x) (hy : 0 < y) :
    m.F x y ≠ 0 := by
  intro he
  apply hn
  have ha := sq_pos_of_pos hx
  have hb := mul_pos hx hy
  have hc := sq_pos_of_pos hy
  unfold F at he
  rw [mul_assoc m.b] at he
  rcases hu with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
  · have h := mul_nonneg h₁ ha.le
    have k := mul_nonneg h₂ hb.le
    have j := mul_nonneg h₃ hc.le
    exact ⟨(mul_eq_zero.mp (by linarith : m.a*x^2 = 0)).resolve_right ha.ne',
      (mul_eq_zero.mp (by linarith : m.b*(x*y) = 0)).resolve_right hb.ne',
      (mul_eq_zero.mp (by linarith : m.c*y^2 = 0)).resolve_right hc.ne'⟩
  · have h := mul_nonpos_of_nonpos_of_nonneg h₁ ha.le
    have k := mul_nonpos_of_nonpos_of_nonneg h₂ hb.le
    have j := mul_nonpos_of_nonpos_of_nonneg h₃ hc.le
    exact ⟨(mul_eq_zero.mp (by linarith : m.a*x^2 = 0)).resolve_right ha.ne',
      (mul_eq_zero.mp (by linarith : m.b*(x*y) = 0)).resolve_right hb.ne',
      (mul_eq_zero.mp (by linarith : m.c*y^2 = 0)).resolve_right hc.ne'⟩

theorem boundary {f : ℝ → ℝ} (h : Continuous f) (hp : ∀ t, 0 < t → 0 ≤ f t) : 0 ≤ f 0 :=
  le_of_tendsto_of_tendsto tendsto_const_nhds
    ((h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_mem_nhdsWithin.mono fun t ht => hp t ht)

theorem plus_of (hc : m.a*m.c ≤ 0) (hp : ∀ x y, 0 < x → 0 < y → 0 ≤ m.F x y) : m.Plus := by
  have ha : 0 ≤ m.a := by
    simpa [F] using boundary (f := fun t => m.F 1 t) (by unfold F; fun_prop)
      (fun t ht => hp 1 t one_pos ht)
  have hb : 0 ≤ m.c := by
    simpa [F] using boundary (f := fun t => m.F t 1) (by unfold F; fun_prop)
      (fun t ht => hp t 1 ht one_pos)
  refine ⟨ha,?_,hb⟩
  rcases mul_eq_zero.mp (le_antisymm hc (mul_nonneg ha hb)) with he|he
  · have h (t) (ht : 0 < t) : 0 ≤ m.b+m.c*t := by
      apply nonneg_of_mul_nonneg_right _ ht
      have hu := hp 1 t one_pos ht
      rw [F,he] at hu
      linarith only [hu]
    simpa using boundary (f := fun t => m.b+m.c*t) (by fun_prop) h
  · have h (t) (ht : 0 < t) : 0 ≤ m.b+m.a*t := by
      apply nonneg_of_mul_nonneg_right _ ht
      have hu := hp t 1 ht one_pos
      rw [F,he] at hu
      linarith only [hu]
    simpa using boundary (f := fun t => m.b+m.a*t) (by fun_prop) h

end Form

end Census
end PositiveCycles
