/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Balance.Difference

/-! # A matched pair of either potential order on each oval -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Balance

open Cherkas

variable {f : Field} {p q : Point} {a l h : ℝ} {x z : ℝ → ℝ}

theorem matched (hf : Regular f p q) (ha : a = p.1 ∨ a = q.1)
    (o : Oval f a l h x z) {k : ℝ} (hk : k ≠ 0) :
    ∃ u v : ℝ, 0 < a*u ∧ 0 < a*v ∧ u < a ∧ a < v ∧
      primitive f u = primitive f v ∧ 0 < k*(potential f a v - potential f a u) := by
  have hl := o.left.low.trans o.left.high
  have hc : ContinuousOn (difference f a k x z) (Icc l h) :=
    continuousOn_const.mul ((continuous_potential o.right).sub (continuous_potential o.left))
  have hb : difference f a k x z l = 0 := by simp [difference,o.left.start,o.right.start]
  have ht : difference f a k x z h = 0 := by simp [difference,o.left.finish,o.right.finish]
  have hs : (∀ᶠ y in 𝓝[>] l, 0 < rate f k x z y) ∨ (∀ᶠ y in 𝓝[<] h, rate f k x z y < 0) := by
    rcases (mul_ne_zero hk (damp_ne hf ha)).lt_or_gt with hn|hp
    · right
      have he : ∀ᶠ y in 𝓝[<] h, 0 < rate f (-k) x z y :=
        end_sign hf ha o (right_mem_Icc.mpr hl.le) o.left.finish o.right.finish
          nhdsWithin_le_nhds (Ioo_mem_nhdsLT hl) (by rw [neg_mul]; exact neg_pos.mpr hn)
      simpa only [rate,neg_mul,neg_pos] using he
    · exact Or.inl (end_sign hf ha o (left_mem_Icc.mpr hl.le) o.left.start o.right.start
        nhdsWithin_le_nhds (Ioo_mem_nhdsGT hl) hp)
  obtain ⟨y,hy,he,hp⟩ := peak hl hc (derivative hf ha o k) hb ht hs
  have hy' := Ioo_subset_Icc_self hy
  exact ⟨x y,z y,o.left.side y hy',o.right.side y hy',o.lt y hy,o.gt y hy,
    (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hk)).symm,hp⟩

end Balance
end PositiveCycles
