/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.LogPaths
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Argument changes on three paths

The first two paths are traversed forward and the third in reverse.
A single closed curve is included by taking the last two paths constant.
Each of the three logarithms may start at any lift of its own endpoint.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Real
open scoped unitInterval ComplexConjugate

structure Circuit where
  b : C(I, Point)
  d : C(I, Point)
  l : C(I, Point)
  start : b 0 = l 0
  corner : b 1 = d 0
  finish : d 1 = l 1

namespace Circuit

def jump (g : C(I, ℂ)) : ℂ := g 1 - g 0

def Change (c : Circuit) (u : Point → ℂ) (a : ℝ) : Prop :=
  ∃ b d l : C(I, ℂ), (∀ t, Complex.exp (b t) = u (c.b t)) ∧
    (∀ t, Complex.exp (d t) = u (c.d t)) ∧ (∀ t, Complex.exp (l t) = u (c.l t)) ∧
    (jump b + jump d - jump l).im = a

def trace (c : Circuit) := range c.b ∪ range c.d ∪ range c.l

variable {c : Circuit} {u v : Point → ℂ} {a r : ℝ}

theorem Change.ne (h : c.Change u a) {z : Point} (hz : z ∈ c.trace) : u z ≠ 0 := by
  obtain ⟨b,d,l,hb,hd,hl,_⟩ := h
  rcases hz with (⟨t,rfl⟩ | ⟨t,rfl⟩) | ⟨t,rfl⟩
  · exact (hb t).symm.trans_ne (Complex.exp_ne_zero _)
  · exact (hd t).symm.trans_ne (Complex.exp_ne_zero _)
  · exact (hl t).symm.trans_ne (Complex.exp_ne_zero _)

theorem jump_eq {g k : C(I, ℂ)} {w : I → ℂ} (hg : ∀ t, Complex.exp (g t) = w t)
    (hk : ∀ t, Complex.exp (k t) = w t) : jump g = jump k :=
  increment_eq g.continuous k.continuous (fun t => (hg t).trans (hk t).symm) 0 1

theorem Change.unique (h : c.Change u a) (h' : c.Change u r) : a = r := by
  obtain ⟨b,d,l,hb,hd,hl,rfl⟩ := h
  obtain ⟨b',d',l',hb',hd',hl',rfl⟩ := h'
  rw [jump_eq hb hb', jump_eq hd hd', jump_eq hl hl']

theorem Change.integral (h : c.Change u a) : ∃ n : ℤ, a = (n:ℝ) * (2*π) := by
  obtain ⟨b,d,l,hb,hd,hl,rfl⟩ := h
  have he : Complex.exp (jump b + jump d - jump l) = Complex.exp 0 := by
    have hx : u (c.b 0) ≠ 0 := (hb 0).symm.trans_ne (Complex.exp_ne_zero _)
    have hy : u (c.d 0) ≠ 0 := (hd 0).symm.trans_ne (Complex.exp_ne_zero _)
    have hz : u (c.l 1) ≠ 0 := (hl 1).symm.trans_ne (Complex.exp_ne_zero _)
    simp only [jump, Complex.exp_sub, Complex.exp_add, Complex.exp_zero, hb, hd, hl,
      ← c.start, c.corner, c.finish]
    field_simp
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  exact ⟨n, by rw [hn]; simp⟩

theorem Change.mul (h : c.Change u a) (h' : c.Change v r) :
    c.Change (fun z => u z * v z) (a+r) := by
  obtain ⟨b,d,l,hb,hd,hl,rfl⟩ := h
  obtain ⟨b',d',l',hb',hd',hl',rfl⟩ := h'
  refine ⟨b+b', d+d', l+l', ?_, ?_, ?_, ?_⟩
  · intro t; simp only [ContinuousMap.add_apply, Complex.exp_add, hb, hb']
  · intro t; simp only [ContinuousMap.add_apply, Complex.exp_add, hd, hd']
  · intro t; simp only [ContinuousMap.add_apply, Complex.exp_add, hl, hl']
  · simp only [jump, ContinuousMap.add_apply, Complex.sub_im, Complex.add_im]
    ring

end Circuit

end Coverage
end PositiveCycles
