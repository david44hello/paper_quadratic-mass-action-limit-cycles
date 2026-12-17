/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Comparison.Speed
import Mathlib.Tactic.Linarith

/-! # Positive speed profiles and strict nesting at each shared radius -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Comparison

variable {C lo hi β l h r s t u v : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}
variable {m n b σ : ℝ} {y w : ℝ → ℝ}
namespace Turn

variable (p : Turn W l h x m)
include p

theorem motionU : Motion W (x m) 1 p.U := by
  refine ⟨p.extent,.inl rfl,?_,fun _ => p.U_pos,?_,?_,?_⟩
  · exact (p.hi.cont.add continuousOn_const).add (W.cA.mono (Icc_subset_Icc_right p.extent.2))
  · rw [U,p.joint.2]
    exact p.zero
  · intro t ht
    rw [one_mul]
    exact p.derivU ht
  · intro r hr s hs h he
    rw [U,U,he]
    exact add_lt_add_left (add_lt_add_left (p.upper_anti hr hs h) _) _

theorem motionV : Motion W (x m) (-1) p.V := by
  refine ⟨p.extent,.inr rfl,?_,fun _ => p.V_pos,?_,?_,?_⟩
  · exact ((p.lo.cont.add continuousOn_const).add
      (W.cA.mono (Icc_subset_Icc_right p.extent.2))).neg
  · rw [V,p.joint.1,neg_eq_zero]
    exact p.zero
  · intro t ht
    rw [neg_one_mul]
    exact p.derivV ht
  · intro r hr s hs h he
    rw [V,V,he,neg_lt_neg_iff]
    exact add_lt_add_left (add_lt_add_left (p.lower_mono hr hs h) _) _

theorem band_speed (ht : t ∈ Icc l h) (hr : r ∈ Icc 0 (x m)) :
    r ≤ x t ↔ -p.V r ≤ t+C+W.A r ∧ t+C+W.A r ≤ p.U r := by
  rw [p.band ht hr,U,V,neg_neg]
  simp

end Turn

namespace Layers

variable {a b : ℝ} (d : Layers W l h a b x y)
    (p : Turn W l h x m) (q : Turn W a b y n)
include d p q

theorem extent : x m < y n :=
  (d.strict m (Ioo_subset_Icc_self p.inside)).trans_le
    (q.max ⟨(d.low.trans p.inside.1).le,(p.inside.2.trans d.high).le⟩)

theorem wider (hr : r ∈ Icc 0 (x m)) : p.U r < q.U r ∧ p.V r < q.V r := by
  have hsub := Icc_subset_Icc d.low.le d.high.le
  have hr' := Icc_subset_Icc_right (d.extent p q).le hr
  have hu : p.upper r ∈ Icc l h := Icc_subset_Icc_left p.inside.1.le (p.hi.into hr)
  have hv : p.lower r ∈ Icc l h := Icc_subset_Icc_right p.inside.2.le (p.lo.into hr)
  have h₁ := (q.strict_band (hsub hu) hr' ((p.xhi hr).symm.trans_lt (d.strict _ hu))).2
  have h₂ := (q.strict_band (hsub hv) hr' ((p.xlo hr).symm.trans_lt (d.strict _ hv))).1
  simp only [Turn.U,Turn.V,neg_lt_neg_iff,add_lt_add_iff_right]
  exact ⟨h₁,h₂⟩

end Layers

end Comparison
end PositiveCycles
