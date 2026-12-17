/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.NormalLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A chord passes through an equilibrium only inside the orbit -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace ChordZero

open Set

variable {G : Field} {S : Orbit} {p v : Point}

theorem lin_ne (hs : PeriodicOrbit G S) (he : Equilibrium G p) (hv : v ≠ 0)
    (hx : ∃ x ∈ S, (line p v).eval x = 0) : lin G p v ≠ 0 := by
  intro h₀
  by_cases hq : quad G v = 0
  · apply no_invariant_line hs (line_proper p hv) hx
    intro z hz
    obtain ⟨t,rfl⟩ := along_line hv hz
    rw [line_velocity he,h₀,hq]
    ring
  have hpos (z : Point) (hz : z ∈ S) (hl : (line p v).eval z = 0) :
      0 < quad G v * (line p v).linear (G.eval z) := by
    obtain ⟨t,rfl⟩ := along_line hv hl
    have ht : t ≠ 0 := by
      intro ht
      rw [ht,zero_smul,add_zero] at hz
      exact hs.regular hz he
    rw [line_velocity he,h₀,zero_add]
    convert sq_pos_of_ne_zero (mul_ne_zero hq ht) using 1
    ring
  obtain ⟨γ,T,hγ,rfl⟩ := hs
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := hx
  let l := line p v
  obtain ⟨⟨r,hr,hr'⟩,s,hs,hs'⟩ := Slices.both_signs
    (l.continuous_eval.comp hγ.continuous) (hγ.2.1.comp l.eval) hγ.1 hu
    (fun t => l.derivative (hγ.2.2.1 t))
    (fun t ht => (mul_ne_zero_iff.mp (hpos _ (mem_range_self t) ht).ne').2)
  have ha : quad G v < 0 := neg_of_mul_pos_left (hpos _ (mem_range_self r) hr) hr'.le
  exact ha.not_gt (pos_of_mul_pos_left (hpos _ (mem_range_self s) hs) hs'.le)

theorem inside_ray (hs : PeriodicOrbit G S) (he : Equilibrium G p) (hv : v ≠ 0)
    (ha : 0 ≤ lin G p v * quad G v) (hx : ∃ t > (0:ℝ), p+t • v ∈ S) : Inside S p := by
  obtain ⟨t,ht,hx⟩ := hx
  have h₁ := lin_ne hs he hv ⟨_,hx,on_line p v t⟩
  obtain ⟨σ,hσ,hσ'⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ*lin G p v := by
    rcases h₁.lt_or_gt with h|h
    · exact ⟨-1,Or.inr rfl,by linarith⟩
    · exact ⟨1,Or.inl rfl,by linarith⟩
  refine Slices.left_ray (line_proper p hv) hs hσ (fun h => hs.regular h he)
    (by simpa using on_line p v 0) ⟨_,hx,on_line p v t,?_⟩ ?_
  · exact sub_pos.mp ((axis_offset p v t).symm ▸ mul_pos ht (length_pos hv))
  intro z _ hz hlt
  obtain ⟨r,rfl⟩ := along_line hv hz
  have hr := pos_of_mul_pos_left ((axis_offset p v r).symm ▸ sub_pos.mpr hlt) (length_pos hv).le
  rw [line_velocity he]
  have hh : 0 < lin G p v * (lin G p v + r * quad G v) := by
    linarith [sq_pos_of_ne_zero h₁,mul_nonneg hr.le ha]
  apply pos_of_mul_pos_right _ (sq_nonneg (lin G p v))
  convert mul_pos (mul_pos hσ' hr) hh using 1
  ring

end ChordZero

end PositiveCycles.Examples
