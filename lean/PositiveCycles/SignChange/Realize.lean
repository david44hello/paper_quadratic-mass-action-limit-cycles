/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.SignChange.Definitions

/-! # The nearby orbit surrounds the original point even if the equilibrium moves -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace SignChange

open Section Coverage

variable {f g : Field} {p : Point} {V U : Orbit} {γ : ℝ → Point} {τ : Params → ℝ}
  {r R T : ℝ}

theorem realize_near (h : PeriodicSolution f γ T)
    (hn : (f.eval (γ 0)).2 < 0) (hshort : ∀ s ∈ Ioo 0 T, γ s ≠ γ 0)
    (ht : Timing f γ T τ) (hr : 0 < r) (hl : r < R)
    (hall : ∀ᶠ g in 𝓝 f, ∀ s ∈ Icc (-r) r, Good (γ 0) τ R U g s)
    (hi : ∀ᶠ g in 𝓝 f, ∀ D, PeriodicOrbit g D → D ⊆ U → Inside D p)
    (ho : IsOpen V) (hv : range γ ⊆ V) :
    ∀ᶠ y : Field × ℝ in 𝓝 (f,0), IsolatedZero (delta (γ 0) τ y.1) y.2 →
      ∃ A, LimitCycle y.1 A ∧ A ⊆ V ∧ Inside A p ∧
        ∀ t ∈ Ioo (-r) r, point (γ 0) t ∈ A ↔ t = y.2 := by
  obtain ⟨B,hB,hh⟩ := good_near ht h hshort hn ho hv
  have hf : Tendsto (@Prod.fst Field ℝ) (𝓝 (f,0)) (𝓝 f) := continuousAt_fst
  have hs : Tendsto (@Prod.snd Field ℝ) (𝓝 (f,0)) (𝓝 (0:ℝ)) := continuousAt_snd
  filter_upwards [hf.eventually hall,hf.eventually hi,hh,
    hs.eventually (Ioo_mem_nhds (neg_neg_of_pos hr) hr),
    hs.eventually (Ioo_mem_nhds (neg_neg_of_pos hB) hB)] with y hg hinside hgood hy hy' hz
  have ha := hg y.2 (Ioo_subset_Icc_self hy)
  obtain ⟨A,hA,hU,hsec⟩ := ha.hit.closed hz.1 ha.down
  obtain ⟨D,hD,hV,hd⟩ := hgood.hit.closed hz.1 hgood.down
  have hsmall := Ioo_subset_Ioo (neg_le_neg hl.le) hl.le
  have heq : A = D := by
    by_contra hne
    exact disjoint_left.mp (hA.disjoint hD hne) ((hsec _ (hsmall hy)).mpr rfl)
      ((hd _ hy').mpr rfl)
  obtain ⟨hc,hm⟩ := monotone_return hg
  have hu (t) (ht : t ∈ Ioo (-r) r) := hsec t (hsmall ht)
  refine ⟨A,?_,heq.symm ▸ hV,hinside A hA hU,hu⟩
  exact isolated_image hA hy isOpen_Ioo hz ha.down hu hc hm
    (fun u h' _ => (hg u (Ioo_subset_Icc_self h')).hit.hit)

theorem old_turn {A : Orbit} (h : PeriodicOrbit g A) (hp : Inside A p) :
    ∃ q γ T, Surrounds g A q ∧ Oriented g A q γ T ∧
      OneTurn (fun t => Slices.plane (γ t - p)) T := by
  obtain ⟨q,hq,_⟩ := (unique_focus h).1
  obtain ⟨γ,T,ho⟩ := oriented_contour h hq
  exact ⟨q,γ,T,hq,ho,interior_turn h hq ho hp⟩

end SignChange
end PositiveCycles
