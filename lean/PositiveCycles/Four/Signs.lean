/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination

/-! # Two disjoint intervals rule out a square times an affine factor -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

/-- Strict signs at two points, in either order. -/
def BothSigns (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∃ x ∈ I, f x < 0) ∧ ∃ y ∈ I, 0 < f y

variable {f : ℝ → ℝ} {I K : Set ℝ} {a b r : ℝ}

theorem BothSigns.of_square (h : BothSigns f I)
    (hf : ∀ x, f x = (x-r)^2*(a*x+b)) :
    BothSigns (fun x => a*x+b) I := by
  obtain ⟨⟨x,hx,hn⟩,y,hy,hp⟩ := h
  rw [hf] at hn hp
  exact ⟨⟨x,hx,neg_of_mul_neg_right hn (sq_nonneg _)⟩,
    y,hy,pos_of_mul_pos_right hp (sq_nonneg _)⟩

theorem affine_root (hi : IsPreconnected I) (h : BothSigns (fun x => a*x+b) I) :
    ∃ z ∈ I, a*z+b = 0 := by
  obtain ⟨⟨x,hx,hn⟩,y,hy,hp⟩ := h
  have hc : Continuous (fun x : ℝ => a*x+b) := by fun_prop
  exact hi.intermediate_value hx hy hc.continuousOn ⟨hn.le,hp.le⟩

theorem no_square_affine (hi : IsPreconnected I) (hk : IsPreconnected K)
    (hd : Disjoint I K) (hf : BothSigns f I) (hg : BothSigns f K)
    (he : ∀ x, f x = (x-r)^2*(a*x+b)) : False := by
  have hu := hf.of_square he
  obtain ⟨u,huI,hu0⟩ := affine_root hi hu
  obtain ⟨v,hvK,hv0⟩ := affine_root hk (hg.of_square he)
  have huv : u ≠ v := fun huv => Set.disjoint_left.mp hd huI (huv.symm ▸ hvK)
  have ha := (mul_eq_zero.mp (show a*(u-v) = 0 by
    linear_combination hu0 - hv0)).resolve_right (sub_ne_zero.mpr huv)
  obtain ⟨x,_,hn⟩ := hu.1
  simp [ha] at hu0 hn
  exact hn.ne hu0

end Four
end PositiveCycles
