/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Lienard.Weight
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic.Choose

/-! # Synchronizing scalar coordinates on two compact time intervals -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard
open Real

structure Sync (u v p q : ℝ) (x y b : ℝ → ℝ) : Prop where
  cont : ContinuousOn b (Icc u v)
  into : MapsTo b (Icc u v) (Icc p q)
  eq : ∀ t ∈ Icc u v, y (b t) = x t

variable {u v p q : ℝ} {x y b : ℝ → ℝ}

theorem sync_exists (hx : ContinuousOn x (Icc u v)) (hy : ContinuousOn y (Icc p q))
    (hi : InjOn y (Icc p q)) (he : ∀ t ∈ Icc u v, ∃ s ∈ Icc p q, y s = x t) :
    ∃ b, Sync u v p q x y b := by
  choose! b hb heq using he
  refine ⟨b, ?_, fun t ht => hb t ht, heq⟩
  intro t ht
  rw [ContinuousWithinAt, tendsto_nhds]
  intro U hU ho
  have hc := (isCompact_Icc.inter_right hU.isClosed_compl).image_of_continuousOn
    (hy.mono inter_subset_left)
  have hn : x t ∈ (y '' (Icc p q \ U))ᶜ := by
    rintro ⟨s,hs,hs'⟩
    exact hs.2 ((hi hs.1 (hb t ht) (hs'.trans (heq t ht).symm)).symm ▸ ho)
  filter_upwards [(hx t ht).eventually (hc.isClosed.isOpen_compl.mem_nhds hn),
    self_mem_nhdsWithin] with r hr hr'
  exact Classical.byContradiction fun h => hr ⟨b r,⟨hb r hr',h⟩,heq r hr'⟩

theorem Sync.derivative (h : Sync u v p q x y b) {t dx dy : ℝ} (ht : t ∈ Ioo u v)
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy (b t)) (hne : dy ≠ 0) :
    ∃ e, HasDerivAt b e t ∧ dy * e = dx := by
  have hn := Icc_mem_nhds ht.1 ht.2
  have he : y ∘ b =ᶠ[𝓝 t] x := by filter_upwards [hn] with s hs using h.eq s hs
  exact ⟨_,HasDerivAt.of_comp_left (h.cont.continuousAt hn) hy hx hne he,
    mul_div_cancel₀ _ hne⟩

end Lienard
end PositiveCycles
