/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Weighted
import Mathlib.Tactic.Ring

/-! # One multiplier works at every parameter, even under weak face signs -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Weighted

variable {f : Field} {a b h c : ℝ} {p q : Point} {m : Line}

def Works (h c : ℝ) (m : Line) (p q : Point) (f : Field) : Prop :=
  ∀ t, Approximable (move h c m t f) p q

theorem closed (h c : ℝ) (m : Line) (p q : Point) :
    IsClosed {g | Works h c m p q g} := by
  unfold Works
  rw [ofPred_forall]
  exact isClosed_iInter fun t => isClosed_closure.preimage (move_continuous h c m t)

theorem weak_choice (H : Chord f a b h c) (hf : Faces f)
    (ha : 0 < a) (hc : 0 ≤ c) (hp : 0 < h*a+c) (hq : 0 < h*b+c)
    (dp : 0 < f.det (axis h c a)) (dq : 0 < f.det (axis h c b)) :
    ∃ m : Line, (∀ z, Positive z → 0 < m.eval z) ∧
      Works h c m (axis h c a) (axis h c b) f := by
  let p := axis h c a
  let q := axis h c b
  have hs := (closed h c unit p q).union
    ((closed h c horizontal p q).union (closed h c vertical p q))
  have hmem : f ∈ {g | Works h c unit p q g} ∪
      ({g | Works h c horizontal p q g} ∪ {g | Works h c vertical p q g}) := by
    have h₀ := correction_zero (p := p) (q := q) ⟨ha,hp⟩ ⟨ha.trans H.ordered,hq⟩
    apply hs.mem_of_tendsto (pencil_tendsto f (correction p q))
    filter_upwards [pencil_det_pos dp (correction p q),pencil_det_pos dq (correction p q),
      self_mem_nhdsWithin] with t hp' hq' ht
    have hg : Chord (pencil f (correction p q) t) a b h c :=
      ⟨H.ordered,H.left.pencil_eq h₀.1 t,H.right.pencil_eq h₀.2 t⟩
    exact compatible hg (correct_faces hf p q ht) ha hc hp hq hp' hq'
  rcases hmem with h₁ | h₂ | h₃
  · exact ⟨unit,fun z _ => by simp [Line.eval,Line.linear,unit],h₁⟩
  · exact ⟨horizontal,fun z hz => by simpa [Line.eval,Line.linear,horizontal] using hz.1,h₂⟩
  · exact ⟨vertical,fun z hz => by simpa [Line.eval,Line.linear,vertical] using hz.2,h₃⟩

/-- A perturbation parallel to the isocline direction, weighted by a
strictly positive multiplier on the quadrant, that keeps the pair
approximable at every real parameter. -/
structure Choice (f : Field) (p q : Point) where
  I : Isocline f p q
  H : Field
  M : Point → ℝ
  pos : ∀ z, Positive z → 0 < M z
  eval : ∀ z, H.eval z = M z • I.perturbation.eval z
  approx : ∀ t, Approximable (pencil f H t) p q

theorem ordered (hp : Positive p) (hq : Positive q) (hf : Faces f)
    (h₁ : p.1 < q.1) (h₂ : p.1*q.2 ≤ p.2*q.1)
    (ep : Equilibrium f p) (eq : Equilibrium f q) (dp : 0 < f.det p) (dq : 0 < f.det q) :
    Nonempty (Choice f p q) := by
  obtain ⟨h,c,hc,hpa,hqa⟩ := line_coords h₁ h₂
  have H : Chord f p.1 q.1 h c := ⟨h₁,by rwa [hpa],by rwa [hqa]⟩
  have hy : 0 < h*p.1+c := (congrArg Prod.snd hpa).trans_gt hp.2
  have hz : 0 < h*q.1+c := (congrArg Prod.snd hqa).trans_gt hq.2
  obtain ⟨m,hm,hw⟩ := weak_choice H hf hp.1 hc hy hz (by rwa [hpa]) (by rwa [hqa])
  rw [hpa,hqa] at hw
  obtain ⟨hl,hr⟩ := H.separates (by rwa [hpa]) (by rwa [hqa])
  rw [hpa] at hl
  rw [hqa] at hr
  let I : Isocline f p q :=
    ⟨(f.P.top (1,h), f.Q.top (1,h)),offset h c,(second f h c).negate,
      by
        intro he
        have hA : f.P.top (1,h) = 0 := congrArg Prod.fst he
        have hB : f.Q.top (1,h) = 0 := congrArg Prod.snd he
        simp [second, Line.eval, Line.linear,hA,hB] at hl,
      Or.inr one_ne_zero,hpa ▸ offset_axis h c p.1,hqa ▸ offset_axis h c q.1,
      by rw [Line.negate_eval]; exact neg_pos.mpr hl,
      by rw [Line.negate_eval]; exact neg_neg_of_pos hr,
      fun z => by
        rw [Line.negate_eval,mul_neg,← H.factor]
        simp only [cross,Field.eval]
        ring⟩
  refine ⟨⟨I,direction h c m f,m.eval,hm,?_,hw⟩⟩
  intro z
  rw [Isocline.perturbation,Line.multiple_eval]
  exact Prod.ext (formula _ _ _ _ _) (formula _ _ _ _ _)

end Weighted
end PositiveCycles
