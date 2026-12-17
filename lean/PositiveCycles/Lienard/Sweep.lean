/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lienard.Decrease
public import PositiveCycles.Lienard.Match
public import PositiveCycles.Lienard.Cut

/-! # Comparing the flux at the ends of a matched path -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard
open Real

namespace Arc
variable {L : Side} (f g : Arc L) {u v p q r s : ℝ} {x y b : ℝ → ℝ}

def Drops (x y : ℝ → ℝ) (t s : ℝ) : Prop :=
  ∃ d e, HasDerivAt x d t ∧ HasDerivAt y e s ∧ e ≠ 0 ∧
    ∀ j : ℝ, e * j = d → f.first g t s + f.second g t s * j < 0

theorem path (huv : u < v) (ha : Icc u v ⊆ Icc f.a f.b)
    (hb : Icc p q ⊆ Icc g.a g.b) (h : Sync u v p q x y b)
    (hd : ∀ t ∈ Ioo u v, ∀ s ∈ Icc p q, y s = x t → f.Drops g x y t s) :
    f.P g v (b v) < f.P g u (b u) := by
  refine fall (f := fun t => f.P g t (b t)) huv
    (f.P_cont g h.cont ha (fun _ ht => hb (h.into ht))) ?_
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have hs := h.into ht'
  obtain ⟨d,e,hx,hy,hn,hl⟩ := hd t ht _ hs (h.eq t ht')
  obtain ⟨j,hj,he⟩ := h.derivative ht hx hy hn
  exact ⟨_,hl j he,f.P_path g hj (ha ht') (hb hs)⟩

theorem sweep (huv : u < v) (ha : Icc u v ⊆ Icc f.a f.b)
    (hb : Icc p q ⊆ Icc g.a g.b)
    (hx : ContinuousOn x (Icc u v)) (hy : ContinuousOn y (Icc p q))
    (hi : InjOn y (Icc p q))
    (he : ∀ t ∈ Icc u v, ∃ s ∈ Icc p q, y s = x t)
    (hr : r ∈ Icc p q) (hr' : y r = x u)
    (hs : s ∈ Icc p q) (hs' : y s = x v)
    (hd : ∀ t ∈ Ioo u v, ∀ s ∈ Icc p q, y s = x t → f.Drops g x y t s) :
    f.P g v s < f.P g u r := by
  obtain ⟨b,h⟩ := sync_exists hx hy hi he
  have hl := f.path g huv ha hb h hd
  have hu := left_mem_Icc.mpr huv.le
  have hv := right_mem_Icc.mpr huv.le
  rwa [hi (h.into hu) hr ((h.eq u hu).trans hr'.symm),
    hi (h.into hv) hs ((h.eq v hv).trans hs'.symm)] at hl

theorem sub_open (h : Icc u v ⊆ Icc p q) {t : ℝ} (ht : t ∈ Ioo u v) : t ∈ Ioo p q :=
  ⟨(h (left_mem_Icc.mpr (ht.1.trans ht.2).le)).1.trans_lt ht.1,
   ht.2.trans_le (h (right_mem_Icc.mpr (ht.1.trans ht.2).le)).2⟩

end Arc

end Lienard
end PositiveCycles
