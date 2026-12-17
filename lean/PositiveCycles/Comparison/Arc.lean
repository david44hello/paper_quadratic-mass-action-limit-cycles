/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Motion
public import PositiveCycles.Turns.Data
import Mathlib.Tactic.FieldSimp

/-! # Changing from radius to increasing primitive level -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

open Turns (half)
variable {C lo hi β l h r s t u v : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}
variable {m n b σ : ℝ} {y w : ℝ → ℝ}

namespace Climb
variable (d : Climb W u)
include d

theorem inverse_le (hb : b ∈ Icc u W.M) (ht : t ∈ Icc 0 (W.A b)) :
    d.inv t ∈ Icc 0 b := by
  have h := d.lift hb
  have ht' := Icc_subset_Icc_right h.2 ht
  exact ⟨(d.sub (d.back.into ht')).1,(d.inc.monotoneOn ht' h ht.2).trans_eq (d.undo hb)⟩

theorem inverse_lt (hb : b ∈ Icc u W.M) (ht : t ∈ Ico 0 (W.A b)) : d.inv t < b :=
  (d.inc ⟨ht.1,ht.2.le.trans (d.lift hb).2⟩ (d.lift hb) ht.2).trans_eq (d.undo hb)

theorem positive_on {T : ℝ} (hT : 0 < T) (ht : b ≤ W.A W.M) :
    Turns.Positive d.k T b :=
  ⟨d.continuous.mono (Icc_subset_Icc hT.le ht),
    fun _ hs => d.positive ⟨hT.trans_le hs.1,hs.2.trans ht⟩⟩

theorem inverse_deriv (ht : t ∈ Ioo 0 (W.A W.M)) :
    HasDerivAt d.inv (W.D (d.inv t))⁻¹ t := by
  have hi := d.back.into (Ioo_subset_Icc_self ht)
  have hn := (d.pos _ hi).ne'
  obtain ⟨e,he,he'⟩ := d.back.derivative ht (hasDerivAt_id t) (W.dA _ (d.sub hi)) hn
  have h : e = (W.D (d.inv t))⁻¹ := by
    apply mul_left_cancel₀ hn
    rwa [mul_inv_cancel₀ hn]
  rwa [← h]

theorem branch (q : Motion W b σ w) (hb : u ≤ b) {T : ℝ}
    (hT : 0 ≤ T) (hm : T < W.A b) : Turns.Wing σ d.k T (W.A b) (w ∘ d.inv) := by
  have h := d.lift ⟨hb,q.extent.2⟩
  have sub : Icc T (W.A b) ⊆ Icc 0 (W.A b) := Icc_subset_Icc_left hT
  refine ⟨q.sign,hm,?_,?_,?_,?_⟩
  · exact q.cont.comp (d.back.cont.mono (Icc_subset_Icc hT h.2))
      (fun _ ht => d.inverse_le ⟨hb,q.extent.2⟩ (sub ht))
  · intro t ht
    have hh := d.inverse_le ⟨hb,q.extent.2⟩ (sub (Ico_subset_Icc_self ht))
    exact q.positive _ ⟨hh.1,d.inverse_lt ⟨hb,q.extent.2⟩ ⟨hT.trans ht.1,ht.2⟩⟩
  · rw [Function.comp_apply,d.undo ⟨hb,q.extent.2⟩,q.stop]
  · intro t ht
    have hr : t ∈ Ioo 0 (W.A W.M) := ⟨hT.trans_lt ht.1,ht.2.trans_le h.2⟩
    have hn := (d.pos _ (d.back.into (Ioo_subset_Icc_self hr))).ne'
    have hh : d.inv t ∈ Ioo 0 b := ⟨(d.inside ⟨hr.1,hr.2.le⟩).1,
      d.inverse_lt ⟨hb,q.extent.2⟩ ⟨hr.1.le,ht.2⟩⟩
    convert! (q.deriv _ hh).comp t (d.inverse_deriv hr) using 1
    simp only [Function.comp_apply,k,Wing.k]
    field_simp

theorem arc (p : Turn W l h x m) (hb : u ≤ x m) {T : ℝ}
    (hT : 0 ≤ T) (hm : T < W.A (x m)) :
    Turns.Arc d.k T (W.A (x m)) (p.U ∘ d.inv) (p.V ∘ d.inv) :=
  Turns.arc (d.branch p.motionU hb hT hm) (d.branch p.motionV hb hT hm)

end Climb

end Comparison
end PositiveCycles
