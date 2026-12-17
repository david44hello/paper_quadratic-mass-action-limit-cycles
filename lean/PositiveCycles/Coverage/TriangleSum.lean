/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.SideSigns
public import PositiveCycles.Coverage.InteriorTurn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-! # Index additivity for the coordinate triangle

The three oriented changes of a radius each have magnitude less than pi.
At least one is positive. All three are positive exactly in the strict
interior. Integrality thus leaves one full turn inside and zero outside.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Real Slices Circuit Triangle
open scoped unitInterval Classical

theorem turn_count {a b d : ℝ} {n : ℤ} (ha : |a| < π) (hb : |b| < π)
    (hd : |d| < π) (hp : 0 < a ∨ 0 < b ∨ 0 < d) (he : a+b+d = n*(2*π)) :
    a+b+d = if 0 < a ∧ 0 < b ∧ 0 < d then 2*π else 0 := by
  obtain ⟨a₀,a₁⟩ := abs_lt.mp ha
  obtain ⟨b₀,b₁⟩ := abs_lt.mp hb
  obtain ⟨d₀,d₁⟩ := abs_lt.mp hd
  have hlo : -(2*π) < a+b+d := by rcases hp with h | h | h <;> linarith
  have hne : 0 ≤ n := by
    by_contra! hn
    have hn' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right hn' two_pi_pos.le]
  have hle : n ≤ 1 := by
    by_contra! hn
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith [mul_le_mul_of_nonneg_right hn' two_pi_pos.le, pi_pos]
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · norm_num at he
    split
    · rename_i h
      linarith [h.1,h.2.1,h.2.2]
    · exact he
  · simp only [Int.cast_one, one_mul] at he
    have hh : 0 < a ∧ 0 < b ∧ 0 < d := by
      exact ⟨by linarith, by linarith, by linarith⟩
    rw [ite_eq_left hh]; exact he

theorem edge_lift {p : Point} (u : C(I,Point)) (h : p ∉ range u) :
    ∃ g : C(I,ℂ), ∀ t, Complex.exp (g t) = radius p (u t) := by
  refine log_path (plane_continuous.comp (u.continuous.sub continuous_const)) ?_
  exact fun t => plane_sub_ne (fun e => h ⟨t,e⟩)

theorem triangle_radius {p : Point} {R : ℝ} (hr : 0 < R)
    (hp : p ∉ (boundaryPath R).trace) :
    (boundaryPath R).Change (radius p) (if triangleInterior R p then 2*π else 0) := by
  obtain ⟨b,hb⟩ := edge_lift (p := p) (boundaryPath R).b (fun h => hp (.inl (.inl h)))
  obtain ⟨d,hd⟩ := edge_lift (p := p) (boundaryPath R).d (fun h => hp (.inl (.inr h)))
  obtain ⟨l,hl⟩ := edge_lift (p := p) (boundaryPath R).l (fun h => hp (.inr h))
  have h : (boundaryPath R).Change (radius p) ( (jump b).im + (jump d).im + -(jump l).im) :=
    ⟨b,d,l,hb,hd,hl,by simp [sub_eq_add_neg]⟩
  obtain ⟨n,hn⟩ := h.integral
  obtain ⟨ba,bs⟩ := bottom_sign (p := p) hr hb
  obtain ⟨da,ds⟩ := diagonal_sign (p := p) hr hd
  obtain ⟨la,ls⟩ := left_sign (p := p) hr hl
  have hpos : 0 < (jump b).im ∨ 0 < (jump d).im ∨ 0 < -(jump l).im := by
    rw [bs, ds, ls]
    by_contra! hu
    linarith [hu.1,hu.2.1,hu.2.2]
  have he : (0 < (jump b).im ∧ 0 < (jump d).im ∧ 0 < -(jump l).im) ↔ triangleInterior R p := by
    rw [bs, ds, ls, triangleInterior, Positive]
    tauto
  rwa [turn_count ba da la hpos hn, if_congr he rfl rfl] at h

variable {f : Field} {E : Finset Point}

theorem triangle_sum (hE : ∀ z, Equilibrium f z ↔ z ∈ E)
    (hs : ∀ z ∈ E, f.det z ≠ 0) {R : ℝ} (hr : 0 < R)
    (hd : Triangle.Regular f R) {n : ℤ} (hw : Triangle.Winds f R n) :
    (n:ℝ) = ∑ p ∈ E, if triangleInterior R p then Real.sign (f.det p) else 0 := by
  apply Circuit.index_sum (P := triangleInterior R) hE hs (boundary_change hw)
  intro p hp
  apply triangle_radius hr
  have h := (hE p).mpr hp
  rintro ((⟨t,rfl⟩ | ⟨t,rfl⟩) | ⟨t,rfl⟩)
  · exact hd.1 t h
  · exact hd.2.1 t h
  · exact hd.2.2 t h

end Coverage
end PositiveCycles
