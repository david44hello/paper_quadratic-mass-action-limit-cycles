/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.SharedTerms
import Mathlib.Tactic.Linarith

/-! # Reconstruction of the normalized field from the axis data -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Charts Four

variable {g : Field} {a b : ℝ}

theorem reconstruct (ha : a < 0) (hb : 0 < b)
    (h₀ : g.eval 0 = (1,1)) (hl : Occupied g (a,0)) (hr : Occupied g (b,0))
    (hv : ∀ t, g.P.eval (0,t) = g.Q.eval (0,t)) :
    ∃ m : Shared, g = m.field ∧ a = m.u₁ ∧ b = m.u₂ := by
  have hp := hl.focus_direct
  have hq := hr.focus_direct
  have hd : 0 < g.det (a,0) := by linarith [hp.2, sq_nonneg (g.trace (a,0))]
  have hc : g.P.c = 1 ∧ g.Q.c = 1 := by simpa [Field.eval, Quad.eval] using h₀
  obtain ⟨hx,ht⟩ := horizontal_terms (P := g.P) ha hb hc.1
    (congrArg Prod.fst hp.1) (congrArg Prod.fst hq.1)
  obtain ⟨hx',ht'⟩ := horizontal_terms (P := g.Q) ha hb hc.2
    (congrArg Prod.snd hp.1) (congrArg Prod.snd hq.1)
  obtain ⟨hy,hy'⟩ := vertical_terms hv
  have ho := mixed_order ha hb hx hx' ht ht' hy hd
  let m : Shared := ⟨a,b,g.P.xy,g.Q.xy,g.P.y,g.P.yy,ha,hb,ho⟩
  refine ⟨m,?_,rfl,rfl⟩
  apply Plane.fields_equal
  intro z
  simp only [m, Shared.field, Shared.component, Field.eval, Quad.eval, hc.1,hc.2,hx,hx',
    ht,ht',hy,hy']

variable {f : Field} {p q w : Point} {I : Isocline f p q} {L : Change}

theorem Axes.axis_occupied (h : Axes I L w) {z : Point} (hz : Occupied f z)
    (hl : I.through.eval z = 0) :
    Occupied (pull L w 1 f) (((frame L w).symm z).1,0) := by
  obtain ⟨A,hA⟩ := hz
  rw [← (h.chord z).mpr hl, Prod.mk.eta]
  exact ⟨_,pull_nest L w f hA⟩

theorem shared_form (I : Isocline f p q) (hne : p ≠ q) (hp : Occupied f p) (hq : Occupied f q) :
    ∃ L w m, Normalized I L w m := by
  obtain ⟨L,w,h⟩ := axes_exist I hne hp hq
  have hv := fun t : ℝ => h.same_components (0,t) (Or.inl rfl)
  have hp' := h.axis_occupied hp I.left
  have hq' := h.axis_occupied hq I.right
  have ap := (h.chord p).mpr I.left
  have aq := (h.chord q).mpr I.right
  rcases mul_neg_iff.mp h.opposite_sides with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · obtain ⟨m,he,ha,hb⟩ := reconstruct h₂ h₁ h.at_zero hq' hp' hv
    exact ⟨L,w,m,h.between,h.chord,h.cut,he,Or.inr ⟨Prod.ext ha aq,Prod.ext hb ap⟩⟩
  · obtain ⟨m,he,ha,hb⟩ := reconstruct h₁ h₂ h.at_zero hp' hq' hv
    exact ⟨L,w,m,h.between,h.chord,h.cut,he,Or.inl ⟨Prod.ext ha ap,Prod.ext hb aq⟩⟩

end Coverage
end PositiveCycles
