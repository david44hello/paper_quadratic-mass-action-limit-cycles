/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Pivot
public import PositiveCycles.Examples.Exceptional

/-! # The possible supports of at most four reactions -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

variable {G : Field} {N : Network}

theorem SameSign.no_incident (h : SameSign G) (hy : absent G Quad.y)
    (hs : absent G Quad.yy) : False := h.pivot.no_second hy hs

private theorem count_patterns {a b c d e f : ℕ} (hs : a+b+c+d+e+f ≤ 4)
    (hm : e ≠ 0) (h₁ : a = 0 → b ≠ 0) (h₂ : a = 0 → c ≠ 0)
    (h₃ : a = 0 → d ≠ 0) (h₄ : a = 0 → f ≠ 0)
    (h₅ : b = 0 → c ≠ 0) (h₆ : b = 0 → d ≠ 0)
    (h₇ : c = 0 → f ≠ 0) (h₈ : d = 0 → f ≠ 0) :
    (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 0 ∧ e = 1 ∧ f = 1) ∨
    (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 0) := by
  have ha : a ≠ 0 := by
    intro h
    specialize h₁ h
    specialize h₂ h
    specialize h₃ h
    specialize h₄ h
    clear h₅ h₆ h₇ h₈
    omega
  clear h₁ h₂ h₃ h₄
  by_cases hb : b = 0
  · specialize h₅ hb
    specialize h₆ hb
    clear h₇ h₈
    right
    omega
  clear h₅ h₆
  left
  by_cases hc : c = 0
  · specialize h₇ hc
    clear h₈
    omega
  clear h₇
  have hd : d = 0 := by clear h₈; omega
  specialize h₈ hd
  omega

/-- Once the mixed term is present, only the two exceptional patterns
can escape the affine determinant obstruction. -/
theorem remaining_patterns (ha : Admissible N) (hl : N.length ≤ 4)
    (hs : SameSign (massAction N)) (hm : ¬ absent (massAction N) Quad.xy) :
    (uses 0 0 N = 1 ∧ uses 1 0 N = 1 ∧ uses 0 1 N = 0 ∧
      uses 2 0 N = 0 ∧ uses 1 1 N = 1 ∧ uses 0 2 N = 1) ∨
    (uses 0 0 N = 1 ∧ uses 1 0 N = 0 ∧ uses 0 1 N = 1 ∧
      uses 2 0 N = 1 ∧ uses 1 1 N = 1 ∧ uses 0 2 N = 0) := by
  have h₀ : uses 0 0 N = 0 → absent (massAction N) Quad.c := fun he =>
    ⟨unused he Reaction.dx,unused he Reaction.dy⟩
  have hx : uses 1 0 N = 0 → absent (massAction N) Quad.x := fun he =>
    ⟨unused he Reaction.dx,unused he Reaction.dy⟩
  have hy : uses 0 1 N = 0 → absent (massAction N) Quad.y := fun he =>
    ⟨unused he Reaction.dx,unused he Reaction.dy⟩
  have hxx : uses 2 0 N = 0 → absent (massAction N) Quad.xx := fun he =>
    ⟨unused he Reaction.dx,unused he Reaction.dy⟩
  have hyy : uses 0 2 N = 0 → absent (massAction N) Quad.yy := fun he =>
    ⟨unused he Reaction.dx,unused he Reaction.dy⟩
  have hxy : uses 1 1 N ≠ 0 := fun he => hm ⟨unused he Reaction.dx,unused he Reaction.dy⟩
  have h₁ : uses 0 0 N = 0 → uses 1 0 N ≠ 0 := fun hc h =>
    hs.pivot.swap.no_incident (And.symm (hx h)) (And.symm (h₀ hc))
  have h₂ : uses 0 0 N = 0 → uses 0 1 N ≠ 0 := fun hc h =>
    hs.swap.pivot.swap.no_incident (hy h) (h₀ hc)
  have h₃ : uses 0 0 N = 0 → uses 2 0 N ≠ 0 := fun hc h =>
    hs.swap.pivot.no_squares (And.symm (h₀ hc)) (And.symm (hxx h))
  have h₄ : uses 0 0 N = 0 → uses 0 2 N ≠ 0 := fun hc h =>
    hs.pivot.no_squares (h₀ hc) (hyy h)
  have h₅ : uses 1 0 N = 0 → uses 0 1 N ≠ 0 := fun h h' =>
    hs.pivot.swap.no_linear_mixed (And.symm (hx h)) (And.symm (hy h'))
  have h₆ : uses 1 0 N = 0 → uses 2 0 N ≠ 0 := fun h h' =>
    hs.swap.no_incident (And.symm (hx h)) (And.symm (hxx h'))
  have h₇ : uses 0 1 N = 0 → uses 0 2 N ≠ 0 := fun h h' =>
    hs.no_incident (hy h) (hyy h')
  have h₈ : uses 2 0 N = 0 → uses 0 2 N ≠ 0 := fun h h' =>
    hs.no_squares (hxx h) (hyy h')
  exact count_patterns ((count_all ha).trans_le hl) hxy h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈

theorem foci_lower (N : Network) (ha : Admissible N) (hb : SmallProducts N)
    {z w : Point} (hz : Positive z) (hw : Positive w) (hne : z ≠ w)
    (hf : Focus (massAction N) z) (hg : Focus (massAction N) w) : 5 ≤ N.length := by
  have hk := kinetic_massAction ha
  have hs : SameSign (massAction N) :=
    ⟨z,w,hz,hw,hne,hf.1,hg.1,mul_pos (focus_det_pos hf) (focus_det_pos hg)⟩
  by_contra! hlen
  rcases remaining_patterns ha (by omega) hs (no_mixed hk hz hf) with
    ⟨hc,hx,hy,hxx,hxy,hyy⟩|⟨hc,hx,hy,hxx,hxy,hyy⟩
  · apply exceptional_impossible _ hk hz hw hne hf hg
    exact ⟨⟨unused hxx Reaction.dx,unused hxx Reaction.dy⟩,
      ⟨unused hy Reaction.dx,unused hy Reaction.dy⟩,
      single_source ha hb hc,single_source ha hb hx,
      single_source ha hb hyy,single_source ha hb hxy⟩
  · apply exceptional_swapped _ hk hz hw hne hf hg
    exact ⟨⟨unused hyy Reaction.dy,unused hyy Reaction.dx⟩,
      ⟨unused hx Reaction.dy,unused hx Reaction.dx⟩,
      (single_source ha hb hc).swap,(single_source ha hb hy).swap,
      (single_source ha hb hxx).swap,(single_source ha hb hxy).swap⟩

end PositiveCycles.Examples
