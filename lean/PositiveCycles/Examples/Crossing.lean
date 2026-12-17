/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Dependence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # A fixed point on the compact graph of a first return -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Turn

open Set

theorem fixed_on_graph {a b T : ℝ} (hab : a ≤ b) {θ r : ℝ × ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc a b ×ˢ Icc 0 T))
    (hr : ContinuousOn r (Icc a b ×ˢ Icc 0 T))
    (hex : ∀ u ∈ Icc a b, ∃ t ∈ Icc 0 T, θ (u,t) = 2*Real.pi)
    (hu : ∀ u ∈ Icc a b, InjOn (fun t => θ (u,t)) (Icc 0 T))
    (hs : ∀ u ∈ Icc a b, ∀ t ∈ Icc 0 T, θ (u,t) = 2*Real.pi → r (u,t) ∈ Icc a b) :
    ∃ u ∈ Icc a b, ∃ t ∈ Icc 0 T, θ (u,t) = 2*Real.pi ∧ r (u,t) = u := by
  let D := (Icc a b ×ˢ Icc 0 T) ∩ θ ⁻¹' {2*Real.pi}
  have hd : IsCompact D := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (hθ.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_singleton)
    inter_subset_left
  let δ := fun x : ℝ × ℝ => r x - x.1
  have hδ : ContinuousOn δ D := (hr.sub continuous_fst.continuousOn).mono inter_subset_left
  let project := fun s : Set ℝ => Prod.fst '' (D ∩ δ ⁻¹' s)
  have hc (s : Set ℝ) (h : IsClosed s) : IsClosed (project s) :=
    ((hd.of_isClosed_subset (hδ.preimage_isClosed_of_isClosed hd.isClosed h)
      inter_subset_left).image continuous_fst).isClosed
  have hi : Icc a b ⊆ project (Ici 0) ∪ project (Iic 0) := by
    intro x hx
    obtain ⟨t,ht,he⟩ := hex x hx
    rcases le_total x (r (x,t)) with h|h
    · exact Or.inl ⟨(x,t),⟨⟨⟨hx,ht⟩,he⟩,sub_nonneg.mpr h⟩,rfl⟩
    · exact Or.inr ⟨(x,t),⟨⟨⟨hx,ht⟩,he⟩,sub_nonpos.mpr h⟩,rfl⟩
  have hl := left_mem_Icc.mpr hab
  have hright := right_mem_Icc.mpr hab
  obtain ⟨s,hsa,hse⟩ := hex a hl
  obtain ⟨t,htb,hte⟩ := hex b hright
  have hp : (Icc a b ∩ project (Ici 0)).Nonempty :=
    ⟨a,hl,(a,s),⟨⟨⟨hl,hsa⟩,hse⟩,sub_nonneg.mpr (hs _ hl _ hsa hse).1⟩,rfl⟩
  have hn : (Icc a b ∩ project (Iic 0)).Nonempty :=
    ⟨b,hright,(b,t),⟨⟨⟨hright,htb⟩,hte⟩,sub_nonpos.mpr (hs _ hright _ htb hte).2⟩,rfl⟩
  obtain ⟨x,hx,⟨⟨u,s⟩,⟨⟨⟨_,hs'⟩,h₁⟩,h₂⟩,hux⟩,⟨⟨v,t⟩,⟨⟨⟨_,ht'⟩,h₃⟩,h₄⟩,hvx⟩⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc _ _ (hc _ isClosed_Ici)
      (hc _ isClosed_Iic) hi hp hn
  change u = x at hux
  change v = x at hvx
  subst u v
  have hst : s = t := hu x hx hs' ht' ((show θ (x,s) = 2*Real.pi from h₁).trans
    (show θ (x,t) = 2*Real.pi from h₃).symm)
  subst t
  exact ⟨x,hx,s,hs',h₁,le_antisymm (sub_nonpos.mp h₄) (sub_nonneg.mp h₂)⟩

end Turn

end PositiveCycles.Examples
