/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.SingleTurn
public import PositiveCycles.Coverage.Traverse

/-! # One counterclockwise traversal of a periodic image

Start on the rightward ray. In the chosen orientation both endpoint
crossings are upward. Ray uniqueness and injectivity on one half-open
period rule out any intermediate crossing.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Slices

def Oriented (f : Field) (C : Orbit) (p : Point) (γ : ℝ → Point) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧ range γ = C ∧ InjOn γ (Ico 0 T) ∧
  (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ t, HasDerivAt γ (σ • f.eval (γ t)) t ∧ 0 < cross (γ t - p) (σ • f.eval (γ t))) ∧
  OneTurn (fun t => Slices.plane (γ t - p)) T

variable {f : Field} {C : Orbit} {p : Point}

theorem oriented_contour (hc : PeriodicOrbit f C) (hp : Surrounds f C p) :
    ∃ γ T, Oriented f C p γ T := by
  have hv : (1,0) ≠ (0:Point) := by simp
  obtain ⟨r, ⟨hr, hx⟩, hu⟩ := ray_unique hc hp hv
  obtain ⟨γ, T, ht, hper, he, hj, h₀, σ, hs, hd⟩ := pass hc hp hx
  refine ⟨γ, T, ht, hper, he, hj, ⟨σ, hs, hd⟩, ?_⟩
  have hγ : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t => (hd t).1.continuousAt
  let u := fun t => plane (γ t - p)
  have hmem (t : ℝ) : γ t ∈ C := he ▸ mem_range_self _
  have hne (t : ℝ) : u t ≠ 0 := by
    intro h
    have hp' : γ t - p = 0 := plane_injective (show plane (γ t - p) = plane 0 from h)
    exact hp.2.1 (sub_eq_zero.mp hp' ▸ hmem t)
  have hT : γ T = γ 0 := by simpa using hper 0
  have ha : γ 0 - p = (r, 0) := by rw [h₀, add_sub_cancel_left]; simp
  have hup (t : ℝ) (h : γ t = γ 0) : Up (fun t => (u t).im) t := by
    have hz : γ t - p = (r,0) := by rw [h, ha]
    have hy := (hd t).2
    rw [hz] at hy
    simp only [cross, zero_mul, sub_zero] at hy
    apply up_of_pos (Examples.vel_snd ((hd t).1.sub_const p))
    · exact congrArg Prod.snd hz
    · exact pos_of_mul_pos_right hy hr.le
  refine turn_of_crossing (u := u) ht (plane_continuous.comp (hγ.sub continuous_const)) hne
    (by unfold u; rw [hT]) (by unfold u; rw [ha]; exact hr)
    (by unfold u; rw [ha]; rfl) (hup 0 rfl) (hup T hT) ?_
  intro t h hit zero
  have hz : γ t = p + (u t).re • ((1,0):Point) := by
    have eq : γ t - p = (u t).re • ((1,0):Point) := by
      change (γ t-p).2 = 0 at zero
      simp [u, plane, Prod.ext_iff, zero]
    rw [← eq, add_sub_cancel]
  have eq := hu (u t).re ⟨hit, hz ▸ hmem t⟩
  rw [eq, ← h₀] at hz
  exact h.1.ne' (hj ⟨h.1.le, h.2⟩ ⟨le_rfl, ht⟩ hz)

end Coverage
end PositiveCycles
