/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Facing

/-! # Reduction to the comparison of two pairs of radial graphs -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

open Cherkas

def Exclusion : Prop :=
  ∀ {C : ℝ} {A B : Wing C} {u v β l h L H : ℝ} {x z X Z : ℝ → ℝ},
    Facing A B u v β → Layers A l h L H x X → Layers B l h L H z Z → False

theorem oriented_pair (ex : Exclusion) {f : Field} {a l h L H : ℝ}
    {x z X Z : ℝ → ℝ} (d : Aim f a)
    (hx : Graph f a l h x) (hz : Graph f a l h z)
    (hX : Graph f a L H X) (hZ : Graph f a L H Z) (hl : L < l) (hh : h < H)
    (px : ∀ y ∈ Ioo l h, 0 < -δ f a*(x y-a)) (pz : ∀ y ∈ Ioo l h, 0 < δ f a*(z y-a))
    (pX : ∀ y ∈ Ioo L H, 0 < -δ f a*(X y-a)) (pZ : ∀ y ∈ Ioo L H, 0 < δ f a*(Z y-a))
    (ox : ∀ y ∈ Icc l h, 0 < -δ f a*(X y-x y))
    (oz : ∀ y ∈ Icc l h, 0 < δ f a*(Z y-z y)) : False := by
  obtain ⟨_,r₁,h₁⟩ := lift_layers d (neg_ne_zero.mpr d.dir) hx hX hl hh px pX ox
  obtain ⟨_,r₂,h₂⟩ := lift_layers d d.dir hz hZ hl hh pz pZ oz
  obtain ⟨_,hr⟩ := facing d r₁ r₂
  exact ex hr h₁ h₂

theorem unique_of_exclusion (ex : Exclusion) {f : Field} {p q : Point} {a : ℝ}
    (hf : Regular f p q) (ha : a = p.1 ∨ a = q.1)
    (hs : Levels.Selected f a) : ¬ Nested f a := by
  have d := aim hf ha hs
  rintro ⟨l,h,L,H,x,z,X,Z,g,G,hl,hh,hn⟩
  rcases d.dir.lt_or_gt with hd|hd
  · have hp := neg_pos.mpr hd
    exact oriented_pair ex d g.right g.left G.right G.left hl hh
      (fun y hy => mul_pos hp (sub_pos.mpr (g.gt y hy)))
      (fun y hy => mul_pos_of_neg_of_neg hd (sub_neg.mpr (g.lt y hy)))
      (fun y hy => mul_pos hp (sub_pos.mpr (G.gt y hy)))
      (fun y hy => mul_pos_of_neg_of_neg hd (sub_neg.mpr (G.lt y hy)))
      (fun y hy => mul_pos hp (sub_pos.mpr (hn y hy).2))
      (fun y hy => mul_pos_of_neg_of_neg hd (sub_neg.mpr (hn y hy).1))
  · have hp := neg_lt_zero.mpr hd
    exact oriented_pair ex d g.left g.right G.left G.right hl hh
      (fun y hy => mul_pos_of_neg_of_neg hp (sub_neg.mpr (g.lt y hy)))
      (fun y hy => mul_pos hd (sub_pos.mpr (g.gt y hy)))
      (fun y hy => mul_pos_of_neg_of_neg hp (sub_neg.mpr (G.lt y hy)))
      (fun y hy => mul_pos hd (sub_pos.mpr (G.gt y hy)))
      (fun y hy => mul_pos_of_neg_of_neg hp (sub_neg.mpr (hn y hy).1))
      (fun y hy => mul_pos hd (sub_pos.mpr (hn y hy).2))

theorem comparison_of_exclusion (ex : Exclusion) : Cherkas.Comparison := by
  intro f p q hf hp hq
  have hl := nested hf (Or.inl rfl) hp
  have hr := nested hf (Or.inr rfl) hq
  obtain ⟨a,ha,hs⟩ := Levels.select hf (Balance.occupied hf hl hr)
  apply unique_of_exclusion ex hf ha hs
  rcases ha with rfl'|rfl'
  · rwa [rfl']
  · rwa [rfl']

end Comparison
end PositiveCycles
