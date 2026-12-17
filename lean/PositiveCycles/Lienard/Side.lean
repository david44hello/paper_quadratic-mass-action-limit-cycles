/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lienard.Weight
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith

/-! # One side of a Liénard system, oriented upwards -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard
open Real

structure Side where
  A : ℝ → ℝ
  B : ℝ → ℝ
  l : ℝ
  u : ℝ
  σ : ℝ
  left : l < 0
  right : 0 < u
  smoothA : ContDiffOn ℝ 1 A (Ioo l u)
  smoothB : ContDiffOn ℝ 1 B (Ioo l u)
  atA : A 0 = 1
  atB : B 0 = 0
  pos : ∀ x ∈ Ioo 0 u, 0 < B x
  initial : σ * deriv A 0 < 0
  ordered : StrictMonoOn (fun x => σ * ratio A B x) (Ioo 0 u)

structure Arc (L : Side) where
  x : ℝ → ℝ
  z : ℝ → ℝ
  r : ℝ → ℝ
  a : ℝ
  b : ℝ
  length : a < b
  start : x a = 0
  finish : x b = 0
  bottom : z a < 0
  top : 0 < z b
  strip : ∀ t ∈ Ioo a b, x t ∈ Ioo 0 L.u
  speed : ∀ t, 0 < r t
  cont : Continuous r
  dx : ∀ t, HasDerivAt x (r t * (L.A (x t) - exp (z t))) t
  dz : ∀ t, HasDerivAt z (r t * L.B (x t)) t

namespace Side
variable (L : Side) {x y : ℝ}

def G := prim 0 L.B
def p := ratio L.A L.B
def R (c x : ℝ) := L.A x - 1 - c * L.G x
def q (c x : ℝ) := deriv L.A x - c * L.B x

theorem zero : (0:ℝ) ∈ Ioo L.l L.u := ⟨L.left,L.right⟩

theorem domain (hx : x ∈ Ioo 0 L.u) : x ∈ Ioo L.l L.u := ⟨L.left.trans hx.1,hx.2⟩

theorem dA (hx : x ∈ Ioo L.l L.u) : HasDerivAt L.A (deriv L.A x) x :=
  (L.smoothA.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
    |>.hasDerivAt

theorem dG (hx : x ∈ Ioo L.l L.u) : HasDerivAt L.G (L.B x) x := by
  have hc := L.smoothB.continuousOn
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (ordConnected_Ioo.uIcc_subset L.zero hx)).intervalIntegrable
      (μ := MeasureTheory.volume))
    (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hc.continuousAt (isOpen_Ioo.mem_nhds hx))

theorem dR (c : ℝ) (hx : x ∈ Ioo L.l L.u) : HasDerivAt (L.R c) (L.q c x) x :=
  ((L.dA hx).sub_const 1).sub ((L.dG hx).const_mul c)

theorem q_eq (c : ℝ) (hx : x ∈ Ioo 0 L.u) : L.q c x = (L.p x - c) * L.B x := by
  rw [q, p, ratio, sub_mul, div_mul_cancel₀ _ (L.pos x hx).ne']

theorem ordered_p : StrictMonoOn (fun x => L.σ * L.p x) (Ioo 0 L.u) := L.ordered

theorem q_left (hx : x ∈ Ioo 0 L.u) (hy : y ∈ Ioo 0 L.u) (h : x < y) :
    L.σ * L.q (L.p y) x < 0 := by
  rw [L.q_eq _ hx, ← mul_assoc, mul_sub]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr (L.ordered_p hx hy h)) (L.pos _ hx)

theorem q_right (hx : x ∈ Ioo 0 L.u) (hy : y ∈ Ioo 0 L.u) (h : x < y) :
    0 < L.σ * L.q (L.p x) y := by
  rw [L.q_eq _ hy, ← mul_assoc, mul_sub]
  exact mul_pos (sub_pos.mpr (L.ordered_p hx hy h)) (L.pos _ hy)

theorem minimum (hx : x ∈ Ioo 0 L.u) (hy : y ∈ Ioo 0 L.u) (hne : x ≠ y) :
    L.σ * L.R (L.p x) x < L.σ * L.R (L.p x) y := by
  have hc : ContinuousOn (fun s => L.σ * L.R (L.p x) s) (Ioo 0 L.u) :=
    fun t ht => ((L.dR _ (L.domain ht)).const_mul L.σ).continuousAt.continuousWithinAt
  rcases hne.lt_or_gt with he|he
  · refine rise (f := fun s => L.σ * L.R (L.p x) s) he (hc.mono (ordConnected_Ioo.out hx hy)) ?_
    intro t ht
    have hm : t ∈ Ioo 0 L.u := ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩
    exact ⟨_, L.q_right hx hm ht.1, (L.dR _ (L.domain hm)).const_mul _⟩
  · refine fall (f := fun s => L.σ * L.R (L.p x) s) he (hc.mono (ordConnected_Ioo.out hy hx)) ?_
    intro t ht
    have hm : t ∈ Ioo 0 L.u := ⟨hy.1.trans ht.1,ht.2.trans hx.2⟩
    exact ⟨_, L.q_left hm hx ht.2, (L.dR _ (L.domain hm)).const_mul _⟩

theorem tangent (c : ℝ) (hx : x ∈ Ioo 0 L.u) (hy : y ∈ Ioo 0 L.u) (hne : x ≠ y) :
    0 < L.σ * (L.R c y - L.R c x - (L.p x - c) * (L.G y - L.G x)) := by
  have h := L.minimum hx hy hne
  unfold R at h ⊢
  linarith only [h]

end Side

namespace Arc
variable {L : Side} (f : Arc L) {t : ℝ}

theorem inside (ht : t ∈ Icc f.a f.b) : f.x t ∈ Ioo L.l L.u := by
  rcases ht.1.eq_or_lt with he|ha
  · rw [← he,f.start]; exact L.zero
  rcases ht.2.eq_or_lt with he|hb
  · rw [he,f.finish]; exact L.zero
  exact L.domain (f.strip _ ⟨ha,hb⟩)

theorem cx : Continuous f.x := continuous_iff_continuousAt.mpr fun t => (f.dx t).continuousAt
theorem cz : Continuous f.z := continuous_iff_continuousAt.mpr fun t => (f.dz t).continuousAt

theorem increasing : StrictMonoOn f.z (Icc f.a f.b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) f.cz.continuousOn ?_
  intro s hs
  rw [interior_Icc] at hs
  rw [(f.dz s).deriv]
  exact mul_pos (f.speed s) (L.pos _ (f.strip s hs))

/-- The second arc is strictly outside the first at all shared heights. -/
structure Nested (g : Arc L) : Prop where
  low : g.z g.a < f.z f.a
  high : f.z f.b < g.z g.b
  order : ∀ t ∈ Icc f.a f.b, ∀ s ∈ Icc g.a g.b, f.z t = g.z s → f.x t < g.x s

end Arc

/-- Two nested arcs on each side with matching lower and upper heights. -/
def Matched : Prop :=
  ∃ (L M : Side) (f g : Arc L) (h i : Arc M),
    L.σ = 1 ∧ M.σ = -1 ∧ f.Nested g ∧ h.Nested i ∧
    f.z f.a = h.z h.a ∧ f.z f.b = h.z h.b ∧
    g.z g.a = i.z i.a ∧ g.z g.b = i.z i.b

end Lienard
end PositiveCycles
