/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Cherkas.Full
import Mathlib.Tactic.Linarith

/-! # Nested height graphs from disjoint Liénard circuits -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Cherkas

variable {f : Field} {a : ℝ}

theorem nested_of_order {l h L H : ℝ} {C D : Orbit} {x z X Z : ℝ → ℝ}
    (hx : Branch f a 1 C l h x) (hz : Branch f a (-1) C l h z)
    (hX : Branch f a 1 D L H X) (hZ : Branch f a (-1) D L H Z)
    (hd : Disjoint C D) (hl : L < l) : Nested f a := by
  obtain ⟨hh,hl'⟩ := hx.ordered hX one_ne_zero hd hl
  obtain ⟨_,hr'⟩ := hz.ordered hZ (neg_ne_zero.mpr one_ne_zero) hd hl
  refine ⟨l,h,L,H,x,z,X,Z,oval hx hz,oval hX hZ,hl,hh,?_⟩
  intro y hy
  have h₁ := hl' _ hy
  have h₂ := hr' _ hy
  unfold Branch.w at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

/-- The two ovals have strictly nested height intervals. At every height
of the smaller oval the other branches lie strictly farther out. -/
theorem nested {p q : Point} (hf : Regular f p q) (ha : a = p.1 ∨ a = q.1)
    (ht : Two (damp f) (force f) a) : Nested f a := by
  obtain ⟨C,D,hc,hd,hn⟩ := ht
  obtain ⟨l,h,x,z,hx,hz⟩ := both_branches hf ha hc
  obtain ⟨L,H,X,Z,hX,hZ⟩ := both_branches hf ha hd
  rcases lt_trichotomy L l with hl|hl|hl
  · exact nested_of_order hx hz hX hZ hn hl
  · subst L
    have hu := hx.path _ (left_mem_Icc.mpr hx.length.le)
    have hv := hX.path _ (left_mem_Icc.mpr hX.length.le)
    rw [hx.start] at hu
    rw [hX.start] at hv
    exact (disjoint_left.mp hn hu hv).elim
  · exact nested_of_order hX hZ hx hz hn.symm hl

end Cherkas
end PositiveCycles
