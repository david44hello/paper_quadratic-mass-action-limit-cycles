/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Strictify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Four simple equilibria near a field with two positive foci -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

variable {f : Field} {p q : Point}

theorem equilibrium_exchange (f : Field) (z : Point) :
    Equilibrium f.exchange z ↔ Equilibrium f z.swap := by
  simp only [Equilibrium, Field.exchange_eval, Prod.ext_iff, Prod.fst_swap, Prod.snd_swap,
    Prod.fst_zero, Prod.snd_zero, and_comm]

theorem FourSimple.exchange (h : FourSimple f) : FourSimple f.exchange := by
  classical
  obtain ⟨⟨E, hE, he⟩, hd⟩ := h
  refine ⟨⟨E.image Prod.swap, ?_, ?_⟩, ?_⟩
  · have hi : Function.Injective (Prod.swap : Point → Point) :=
      Function.LeftInverse.injective (fun z => Prod.swap_swap z)
    rwa [Finset.card_image_of_injective E hi]
  · intro z
    rw [equilibrium_exchange, he, Finset.mem_image]
    constructor
    · exact fun hz => ⟨z.swap, hz, Prod.swap_swap z⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  · intro z hz
    rw [Field.exchange_det]
    exact hd _ ((equilibrium_exchange f z).mp hz)

theorem Approximable.exchange (h : Approximable f p q) :
    Approximable f.exchange p.swap q.swap := by
  unfold Approximable at *
  apply closure_mono _ (mem_closure_image continuous_exchange.continuousAt h)
  rintro _ ⟨g, ⟨hg, hp, hq⟩, rfl⟩
  exact ⟨hg.exchange, (equilibrium_exchange _ _).mpr hp, (equilibrium_exchange _ _).mpr hq⟩

theorem Approximable.symm (h : Approximable f p q) : Approximable f q p := by
  unfold Approximable at *
  refine closure_mono ?_ h
  intro g hg
  exact ⟨hg.1, hg.2.2, hg.2.1⟩

theorem coord_order (hp : Positive p) (hq : Positive q) (hne : p ≠ q) :
    (p.1 < q.1 ∧ p.1*q.2 ≤ p.2*q.1) ∨
    (q.1 < p.1 ∧ q.1*p.2 ≤ q.2*p.1) ∨
    (p.2 < q.2 ∧ p.2*q.1 ≤ p.1*q.2) ∨
    (q.2 < p.2 ∧ q.2*p.1 ≤ q.1*p.2) := by
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · rcases le_or_gt (p.1*q.2) (p.2*q.1) with hd | hd
    · exact Or.inl ⟨h, hd⟩
    · right; right; left
      exact ⟨lt_of_mul_lt_mul_left (by linarith [mul_lt_mul_of_pos_left h hp.2] :
        p.1*p.2 < p.1*q.2) hp.1.le, hd.le⟩
  · rcases lt_or_gt_of_ne (show p.2 ≠ q.2 from fun h' => hne (Prod.ext h h')) with h' | h'
    · right; right; left
      exact ⟨h', by rw [h]; linarith [mul_lt_mul_of_pos_left h' hq.1]⟩
    · right; right; right
      exact ⟨h', by rw [h]; linarith [mul_lt_mul_of_pos_left h' hq.1]⟩
  · rcases le_or_gt (q.1*p.2) (q.2*p.1) with hd | hd
    · exact Or.inr (Or.inl ⟨h, hd⟩)
    · right; right; right
      exact ⟨lt_of_mul_lt_mul_left (by linarith [mul_lt_mul_of_pos_left h hq.2] :
        q.1*q.2 < q.1*p.2) hq.1.le, hd.le⟩

theorem line_coords (h₁ : p.1 < q.1) (h₂ : p.1*q.2 ≤ p.2*q.1) :
    ∃ h c : ℝ, 0 ≤ c ∧ axis h c p.1 = p ∧ axis h c q.1 = q := by
  let h := (q.2-p.2) / (q.1-p.1)
  let c := p.2 - h*p.1
  have hd := sub_pos.mpr h₁
  have he : h * (q.1-p.1) = q.2-p.2 := div_mul_cancel₀ _ hd.ne'
  have hc : 0 ≤ c := by
    apply nonneg_of_mul_nonneg_right _ hd
    unfold c
    linarith [congrArg (fun t => p.1*t) he]
  exact ⟨h, c, hc, Prod.ext rfl (show h*p.1+c = p.2 by unfold c; ring),
    Prod.ext rfl (show h*q.1+c = q.2 by unfold c; linarith)⟩

theorem ordered_approx (hf : Faces f) (hp : Positive p) (hq : Positive q)
    (h₁ : p.1 < q.1) (h₂ : p.1*q.2 ≤ p.2*q.1)
    (ep : Equilibrium f p) (eq : Equilibrium f q) (dp : 0 < f.det p) (dq : 0 < f.det q) :
    Approximable f p q := by
  apply approx_of_strict hf hp hq ep eq dp dq
  intro g hg hgp hgq hgdp hgdq
  obtain ⟨h, c, hc, hpa, hqa⟩ := line_coords h₁ h₂
  have H : Chord g p.1 q.1 h c := ⟨h₁, by rwa [hpa], by rwa [hqa]⟩
  have hy : 0 < h*p.1+c := (congrArg Prod.snd hpa).trans_gt hp.2
  have hz : 0 < h*q.1+c := (congrArg Prod.snd hqa).trans_gt hq.2
  simpa only [hpa, hqa] using H.strict_approx hg hp.1 hc hy hz
    (by rwa [hpa]) (by rwa [hqa])

/-- The approximation needs only the two positive Jacobian determinants. -/
theorem approximate_positive_det (hf : Faces f) (hp : Positive p) (hq : Positive q)
    (hne : p ≠ q) (ep : Equilibrium f p) (eq : Equilibrium f q)
    (dp : 0 < f.det p) (dq : 0 < f.det q) : Approximable f p q := by
  have hf' : Faces f.exchange :=
    ⟨fun t ht => by simpa [Field.exchange] using hf.2 t ht,
     fun t ht => by simpa [Field.exchange] using hf.1 t ht⟩
  have hp' : Positive p.swap := ⟨hp.2, hp.1⟩
  have hq' : Positive q.swap := ⟨hq.2, hq.1⟩
  have ep' := (equilibrium_exchange f p.swap).mpr ep
  have eq' := (equilibrium_exchange f q.swap).mpr eq
  have dp' : 0 < f.exchange.det p.swap := by rwa [Field.exchange_det, Prod.swap_swap]
  have dq' : 0 < f.exchange.det q.swap := by rwa [Field.exchange_det, Prod.swap_swap]
  rcases coord_order hp hq hne with h | h | h | h
  · exact ordered_approx hf hp hq h.1 h.2 ep eq dp dq
  · exact (ordered_approx hf hq hp h.1 h.2 eq ep dq dp).symm
  · exact (ordered_approx hf' hp' hq' h.1 h.2 ep' eq' dp' dq').exchange
  · exact (ordered_approx hf' hq' hp' h.1 h.2 eq' ep' dq' dp').symm.exchange

/-- The four-equilibrium approximation retaining the two foci. -/
theorem approximate_four (f : Field) (p q : Point) (hf : Faces f)
    (hp : Positive p) (hq : Positive q) (hne : p ≠ q)
    (hfp : Focus f p) (hfq : Focus f q) : Approximable f p q := by
  exact approximate_positive_det hf hp hq hne hfp.1 hfq.1
    (by nlinarith [hfp.2]) (by nlinarith [hfq.2])

end PositiveCycles
