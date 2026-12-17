/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Rescale
public import PositiveCycles.Examples.Eliminate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The exceptional four-source network cannot have two positive foci -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

variable {G : Field} {z w : Point}

def Exceptional (G : Field) : Prop :=
  absent G Quad.xx ∧ absent G Quad.y ∧
  Single 0 0 G.P.c G.Q.c ∧ Single 1 0 G.P.x G.Q.x ∧
  Single 0 2 G.P.yy G.Q.yy ∧ Single 1 1 G.P.xy G.Q.xy

theorem negative_coefficient (hk : Kinetic G) (hz : Positive z) (he : Equilibrium G z)
    (hx : absent G Quad.xx) (hm : 0 < minor₀ G) :
    G.P.x < 0 ∨ G.P.xy < 0 := by
  by_contra! h
  obtain ⟨ha,hy,hc,he',-⟩ := hk
  obtain ⟨hb,hd⟩ := h
  have hxz := hz.1
  have hyz := hz.2
  have hp : G.P.eval z = 0 := congrArg Prod.fst he
  rw [Quad.eval,hx.1] at hp
  have h₀ : G.P.c = 0 := by
    apply le_antisymm _ ha
    linarith [mul_nonneg hb hxz.le,mul_nonneg hy hyz.le,
      mul_nonneg (mul_nonneg hd hxz.le) hyz.le,mul_nonneg hc (sq_nonneg z.2)]
  rw [minor₀,h₀,zero_mul] at hm
  linarith [mul_nonneg he' hb]

theorem exceptional_impossible (h : Exceptional G) (hk : Kinetic G)
    (hz : Positive z) (hw : Positive w) (hne : z ≠ w) (hf : Focus G z) (hg : Focus G w) :
    False := by
  obtain ⟨hx,hy,hu,hv,hc,hd⟩ := h
  have h₁ := eliminate hx hy hf.1 (focus_det_pos hf)
  have h₂ := eliminate hx hy hg.1 (focus_det_pos hg)
  have hne' := vertical_distinct hx hne hf.1 hg.1 (focus_det_pos hf)
  have hgap : Excess (minor₀ G) (minor₁ G) (minor₂ G) (minor₃ G) := by
    rcases hne'.lt_or_gt with hlt|hgt
    · exact cubic_obstruction hz.2 hw.2 hlt h₁ h₂
    · exact cubic_obstruction hw.2 hz.2 hgt h₂ h₁
  exact vector_bound hu hv hc hd (negative_coefficient hk hz hf.1 hx hgap.1) hgap

theorem exceptional_swapped (h : Exceptional G.exchange) (hk : Kinetic G)
    (hz : Positive z) (hw : Positive w) (hne : z ≠ w) (hf : Focus G z) (hg : Focus G w) :
    False := by
  have hk' : Kinetic G.exchange := by
    obtain ⟨a,b,c,d,e,f⟩ := hk
    exact ⟨d,e,f,a,b,c⟩
  have swap_focus (x : Point) (h : Focus G x) : Focus G.exchange x.swap := by
    constructor
    · rw [Equilibrium,Field.exchange_eval,Prod.swap_swap,show G.eval x = 0 from h.1]
      rfl
    · rw [Field.exchange_trace,Field.exchange_det,Prod.swap_swap]
      exact h.2
  exact exceptional_impossible h hk' (z := z.swap) (w := w.swap)
    ⟨hz.2,hz.1⟩ ⟨hw.2,hw.1⟩ (Prod.swap_injective.ne hne) (swap_focus z hf) (swap_focus w hg)

end PositiveCycles.Examples
