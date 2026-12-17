/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Nonzero
public import PositiveCycles.Cherkas.Graphs
public import PositiveCycles.Crossings
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Tracing either branch upwards by the choice of time direction -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

open Examples

def heights (f : Field) (C : Orbit) := (fun p : Point => p.2 + primitive f p.1) '' C

def point (f : Field) (x y : ℝ) : Point := (x,y-primitive f x)

/-- The sign is positive on the traversal used for the left branch.
Reversing time lets us trace the right branch upwards as well. -/
structure Loop (f : Field) (a s : ℝ) (C : Orbit) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  T : ℝ
  period : 0 < T
  sign : s = 1 ∨ s = -1
  px : Function.Periodic x T
  py : Function.Periodic y T
  side : ∀ t, 0 < a*x t
  dx : ∀ t, HasDerivAt x (s*(y t-primitive f (x t))) t
  dy : ∀ t, HasDerivAt y (-s*force f (x t)) t
  onCurve : ∀ t, point f (x t) (y t) ∈ C
  image : range y = heights f C
  regular : ∀ t, x t = a → y t ≠ primitive f a
  atZero : ∀ t, force f (x t) = 0 → x t = a
  restoring : ∀ t, x t ≠ a → 0 < (x t-a)*force f (x t)

variable {f : Field} {a s : ℝ} {C : Orbit}

theorem loop {p q : Point} (hf : Regular f p q) (ha : a = p.1 ∨ a = q.1)
    (hc : Circuit (damp f) (force f) a C) (hs : s = 1 ∨ s = -1) :
    Nonempty (Loop f a s C) := by
  obtain ⟨z,T,hT,hp,rfl,hside,hd,hvar⟩ := hc
  let τ := fun t : ℝ => s*t
  let X := fun t => (z t).1
  let Y := fun t => (z t).2 + primitive f (z t).1
  have hτ (t : ℝ) : HasDerivAt τ s t := by
    simpa only [mul_one] using! (hasDerivAt_id' t).const_mul s
  have he (t : ℝ) : z (τ (t + T)) = z (τ t) := by
    rcases hs with h|h
    · simp [τ,h,hp t]
    · simp only [τ,h,neg_one_mul,neg_add]
      rw [← sub_eq_add_neg,hp.sub_eq]
  have dh (t : ℝ) : HasDerivAt Y (-force f (X t)) t := by
    have h₁ := (primitive_deriv hf.1 (right_ne_zero_of_mul (hside t).ne')).comp t
      (vel_fst (hd t))
    convert! (vel_snd (hd t)).add h₁ using 1
    simp only [X]
    ring
  have hzero := (restoring hf.1 ha).2
  refine ⟨⟨X ∘ τ,Y ∘ τ,T,hT,hs,fun t => congrArg Prod.fst (he t),
    fun t => congrArg (fun p : Point => p.2+primitive f p.1) (he t),fun t => hside _,
    ?_,?_,?_,?_,?_,?_,fun t hn => hzero _ (hside _) hn⟩⟩
  · intro t
    convert! (vel_fst (hd (τ t))).comp t (hτ t) using 1
    simp only [Function.comp_apply,X,Y]
    ring
  · intro t
    convert! (dh (τ t)).comp t (hτ t) using 1
    simp only [Function.comp_apply]
    ring
  · intro t
    simp [point,X,Y]
  · have ho : Function.Surjective τ := fun y => ⟨s*y, by rcases hs with h|h <;> simp [τ,h]⟩
    rw [ho.range_comp,heights,← range_comp]
    rfl
  · intro t hx hh
    exact focus_avoided hf ha hT hp hside hd hvar (τ t) hx
      (by change (z (τ t)).2 + primitive f (X (τ t)) = _ at hh
          rw [show X (τ t) = a from hx] at hh
          linarith)
  · intro t h
    by_contra hn
    exact (hzero _ (hside (τ t)) hn).ne' (by rw [show force f (z (τ t)).1 = 0 from h,mul_zero])

end Cherkas
end PositiveCycles
