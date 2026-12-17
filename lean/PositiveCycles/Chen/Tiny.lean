/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Band
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Two small isolated images with separated section intervals -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

namespace Energy

theorem forward {l h : ℝ} (hl : SmallRadius l) (hh : SmallRadius h)
    (ha : Rising l) (hb : Falling h) : Direction near.field 1 l h := by
  refine ⟨Or.inl rfl,near.vertical,near.raw,?_⟩
  intro γ hd hz
  exact ⟨_,along hd,fun he => rise hl hz he ha,fun he => fall hh hz he hb⟩

theorem backward {l h : ℝ} (hl : SmallRadius l) (hh : SmallRadius h)
    (ha : Falling l) (hb : Rising h) : Direction (reverseField near.field) (-1) l h := by
  refine ⟨Or.inr rfl,?_,?_,?_⟩
  · intro y
    rw [reverse_eval,Prod.snd_neg,near.vertical,neg_zero]
  · intro z
    rw [← near.raw]
    simp only [spin,reverse_eval,Prod.fst_neg,Prod.snd_neg]
    ring
  · intro γ hd hz
    exact ⟨_,backwards hd,fun he => neg_pos.mpr (fall hl hz he ha),
      fun he => neg_neg_of_pos (rise hh hz he hb)⟩

end Energy

/-- The image meets the negative ray in exactly one point. -/
def Marked (D : Orbit) (y : ℝ) :=
  LimitCycle near.field D ∧ (0,y) ∈ D ∧ ∀ t : ℝ, t < 0 → (0,t) ∈ D → t = y

open Energy

theorem first :
    ∃ D : Orbit, ∃ y ∈ Ioc (-(1/10^23):ℝ) (-(1/10^40)), Marked D y := by
  have hl : SmallRadius (1/10^40) := by norm_num [SmallRadius]
  have hh : SmallRadius (1/10^23) := by norm_num [SmallRadius]
  have hd := forward hl hh (by norm_num [Rising,u,v]) (by norm_num [Falling,u,v])
  obtain ⟨D,hD,y,hy,hx,he⟩ := (localTrap hl hh (by norm_num) hd).isolated
  exact ⟨D,y,hy,hD,hx,he⟩

theorem second :
    ∃ D : Orbit, ∃ y ∈ Ioc (-(1/10^12):ℝ) (-(1/10^21)), Marked D y := by
  have hl : SmallRadius (1/10^21) := by norm_num [SmallRadius]
  have hh : SmallRadius (1/10^12) := by norm_num [SmallRadius]
  have hd := backward hl hh (by norm_num [Falling,u,v]) (by norm_num [Rising,u,v])
  obtain ⟨D,hD,y,hy,hx,he⟩ := (localTrap hl hh (by norm_num) hd).isolated
  exact ⟨D,y,hy,limit_reverse.mp hD,hx,he⟩

end Charts.Chen
end PositiveCycles
