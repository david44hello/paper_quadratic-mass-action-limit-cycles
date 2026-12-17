/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Journey
public import PositiveCycles.InvariantBranch.Radius
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Orienting the same periodic image for each of its two radii -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Comparison

structure Loop (m : Model) (S : Orbit) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  rate : ℝ → ℝ
  T : ℝ
  σ : ℝ
  sign : σ = 1 ∨ σ = -1
  positive : ∀ t, 0 < σ * rate t
  period : 0 < T
  px : Function.Periodic x T
  py : Function.Periodic y T
  dx : ∀ t, HasDerivAt x (rate t * (y t + m.A (x t))) t
  dy : ∀ t, HasDerivAt y (-rate t * m.B (x t)) t
  image : range (fun t => (x t,y t)) = S
  regular : ∀ t, x t = 1 → y t ≠ 0
  pos : ∀ t, 0 < x t
  good : ∀ t, 0 < m.h (x t)

def radial (e : ℝ) (z : Point) : Point := (e*(z.1-1),z.2)

variable {m : Model} {e : ℝ} {S D : Orbit}

theorem radial_height (e : ℝ) (S : Orbit) : Prod.snd '' (radial e '' S) = Prod.snd '' S := by
  rw [image_image]
  rfl

theorem radial_disjoint (he : e ≠ 0) (hd : Disjoint S D) :
    Disjoint (radial e '' S) (radial e '' D) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,h⟩
  have h₁ : b.1-1 = a.1-1 := mul_left_cancel₀ he (congrArg Prod.fst h)
  have h₂ := congrArg Prod.snd h
  have heq : b = a := Prod.ext (by linarith only [h₁]) h₂
  exact disjoint_left.mp hd ha (heq ▸ hb)

namespace Loop

variable (g : Loop m S)

theorem mem (t : ℝ) : (g.x t,g.y t) ∈ S := by
  have h : (g.x t,g.y t) ∈ range (fun u => (g.x u,g.y u)) := ⟨t,rfl⟩
  rwa [g.image] at h

include g in
theorem compact : IsCompact S := by
  rw [← g.image]
  exact (show Function.Periodic (fun t => (g.x t,g.y t)) g.T from fun t =>
    Prod.ext (g.px t) (g.py t)).compact_of_continuous g.period.ne'
    (continuous_iff_continuousAt.mpr fun t =>
      (g.dx t).continuousAt.prodMk (g.dy t).continuousAt)

include g in
theorem valid {z : Point} (hz : z ∈ S) : 0 < z.1 ∧ 0 < m.h z.1 := by
  rw [← g.image] at hz
  obtain ⟨t,rfl⟩ := hz
  exact ⟨g.pos t,g.good t⟩

include g in
theorem journey (d : Radius m e) (he : e = 1 ∨ e = -1)
    (hb : ∀ z ∈ S, (radial e z).1 ≤ d.M) : Nonempty (Journey d.wing (radial e '' S)) := by
  let a := -e*g.σ
  let τ := fun t => a*t
  let X := fun t => e*(g.x (τ t)-1)
  let Y := fun t => g.y (τ t)
  have ha : a = 1 ∨ a = -1 := by
    rcases he with h|h <;> rcases g.sign with k|k <;> norm_num [a,h,k]
  have inv (t : ℝ) : 1+e*X t = g.x (τ t) := by
    unfold X
    rcases he with h|h <;> rw [h] <;> ring
  have per {F : ℝ → ℝ} (hf : Function.Periodic F g.T) (t : ℝ) :
      F (τ (t+g.T)) = F (τ t) := by
    rcases ha with h|h
    · simpa only [τ,h,one_mul] using hf t
    simp only [τ,h,neg_one_mul,neg_add]
    rw [← sub_eq_add_neg,hf.sub_eq]
  have hτ (t : ℝ) : HasDerivAt τ a t := by
    simpa only [mul_one] using! (hasDerivAt_id' t).const_mul a
  refine ⟨⟨X,Y,fun t => g.σ*g.rate (τ t),g.T,fun t => g.positive _,g.period,
    fun t => by unfold X; rw [per g.px],fun t => per g.py t,?_,?_,
    fun t => ⟨_,g.mem (τ t),rfl⟩,?_,?_,?_,fun t => hb _ (g.mem (τ t))⟩⟩
  · intro t
    change HasDerivAt X (-(g.σ*g.rate (τ t))*(Y t + m.A (1+e*X t))) t
    rw [inv]
    convert! ((((g.dx (τ t)).comp t (hτ t)).sub_const 1).const_mul e) using 1
    unfold Y a
    rcases he with h|h <;> rw [h] <;> ring
  · intro t
    change HasDerivAt Y (g.σ*g.rate (τ t)*(e*m.B (1+e*X t))) t
    rw [inv]
    convert! (g.dy (τ t)).comp t (hτ t) using 1
    unfold a
    ring
  · have ho : Function.Surjective τ := fun t => ⟨a*t,by rcases ha with h|h <;> simp [τ,h]⟩
    rw [radial_height,← g.image,← range_comp]
    exact ho.range_comp g.y
  · intro t h
    apply g.regular (τ t)
    rw [← inv,h,mul_zero,add_zero]
  · intro t h
    change e*m.B (1+e*X t) = 0 at h
    rw [inv] at h
    by_contra hn
    have hu : g.x (τ t)-1 ≠ 0 :=
      fun heq => hn (show e*(g.x (τ t)-1) = 0 by rw [heq,mul_zero])
    exact mul_ne_zero d.ne (div_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (m.wp _).ne') hu) (g.good _).ne')
      (g.pos _).ne') h

end Loop

end InvariantBranch
end PositiveCycles
