/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.WeightSign
public import PositiveCycles.ReturnTheorem
public import PositiveCycles.PlaneBounds
import Mathlib.Tactic.Linarith

/-! # Prescribing two signs while retaining the four-equilibrium approximation -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Weighted

variable {f : Field} {a b h c : ℝ} {p q : Point} {m : Line}

def NearFour (f : Field) (p q : Point) :=
  f ∈ closure {g | FourReal g ∧ Equilibrium g p ∧ Equilibrium g q}

def Keeps (f : Field) (p : Point) :=
  ∀ᶠ g in 𝓝 f, Equilibrium g p → Occupied g p

theorem near_four (h : Approximable f p q) : NearFour f p q := by
  unfold NearFour
  unfold Approximable at h
  refine closure_mono ?_ h
  exact fun _ hg => ⟨hg.1.1,hg.2⟩

theorem rotated (h : Approximable f p q) (a : Bool) (t : ℝ) :
    NearFour (pencil f (spinFor f a) t) p q := by
  change NearFour (turn a t f) p q
  unfold NearFour
  unfold Approximable at h
  have he := mem_closure_image (continuous_turn a t).continuousAt h
  refine closure_mono ?_ he
  rintro _ ⟨k,⟨hk,hp,hq⟩,rfl⟩
  exact ⟨turn_four a t hk.1,(turn_zero a t k p).mpr hp,(turn_zero a t k q).mpr hq⟩

theorem prescribed (d : Choice f p q) (hf : Faces f) (hp : Positive p) (hq : Positive q)
    {C D : Orbit} (hc : C ∈ Nest f p) (hd : D ∈ Nest f q) (u v : Bool) :
    ∃ H : Field, Pushes f H C u ∧ Pushes f H D v ∧
      ∀ t, NearFour (pencil f H t) p q := by
  have h₀ : Approximable f p q := by simpa using d.approx 0
  have hh := d.left hf hp hc
  have hk := d.right hf hq hd
  cases u <;> cases v
  · exact ⟨_,spin_pushes hc.1 false,spin_pushes hd.1 false,rotated h₀ false⟩
  · exact ⟨opposite d.H,by simpa [Pushes] using hh,hk,
      fun t => near_four (opposite_approx d.approx t)⟩
  · exact ⟨d.H,hh,hk,fun t => near_four (d.approx t)⟩
  · exact ⟨_,spin_pushes hc.1 true,spin_pushes hd.1 true,rotated h₀ true⟩

theorem arrange_pair (hp : ¬ (Nest f p).Subsingleton) :
    ∃ C ∈ Nest f p, ∃ u : Bool, Splits f C p u := by
  rcases pair_or_split return_theory hp with h | h
  · obtain ⟨C,hc,_⟩ := Set.not_subsingleton_iff.mp hp
    refine ⟨C,hc,true,fun H _ => ?_⟩
    exact (pencil_tendsto f H).eventually (eventually_eventually_nhds.mpr h)
  · exact h

theorem arrange_one (hq : Occupied f q) :
    ∃ D ∈ Nest f q, ∃ v : Bool, ∀ H, Pushes f H D v →
      ∀ᶠ t : ℝ in 𝓝[>] 0, Keeps (pencil f H t) q := by
  obtain ⟨D,hd⟩ := hq
  obtain ⟨W⟩ := return_theory f D q univ hd isOpen_univ (subset_univ _)
  refine ⟨D,hd,?_⟩
  rcases W.dichotomy with h | ⟨v,hv⟩
  · have hk : Keeps f q := by
      filter_upwards [h] with g hg
      intro he
      obtain ⟨C,hc,_⟩ := hg he
      exact ⟨C,hc⟩
    exact ⟨true,fun H _ => (pencil_tendsto f H).eventually (eventually_eventually_nhds.mpr hk)⟩
  · refine ⟨v,fun H hh => ?_⟩
    filter_upwards [hv H hh] with t ht
    filter_upwards [ht] with g hg
    intro he
    obtain ⟨C,hc,_⟩ := Set.not_subsingleton_iff.mp (hg he)
    exact ⟨C,hc⟩

theorem exclude (both : FourBound) (hne : p ≠ q) (h : NearFour f p q)
    (hp : PairPersists f p) (hq : Keeps f q) : False := by
  obtain ⟨g,⟨hg,ep,eq⟩,h₁,h₂⟩ :=
    ((mem_closure_iff_frequently.mp h).and_eventually (hp.and hq)).exists
  obtain ⟨C,hc,_⟩ := Set.not_subsingleton_iff.mp (h₁ ep)
  exact h₁ ep (both g p q hg hne ⟨C,hc⟩ (h₂ eq))

/-- In fact the entire nest at either positive focus is a singleton.
Choose the perturbation before the approximation even for simultaneous splitting. -/
theorem singleton (both : FourBound) (hf : Faces f) (hp : Positive p) (hq : Positive q)
    (hne : p ≠ q) (ha : Occupied f p) (hb : Occupied f q) :
    (Nest f p).Subsingleton := by
  obtain ⟨d⟩ := choose hp hq hf hne ha.focus_direct.1 hb.focus_direct.1
    (by nlinarith [ha.focus_direct.2]) (by nlinarith [hb.focus_direct.2])
  by_contra h
  obtain ⟨C,hc,u,hu⟩ := arrange_pair h
  obtain ⟨D,hd,v,hv⟩ := arrange_one hb
  obtain ⟨H,h₁,h₂,hnear⟩ := prescribed d hf hp hq hc hd u v
  obtain ⟨t,ht₁,ht₂⟩ := ((hu H h₁).and (hv H h₂)).exists
  exact exclude both hne (hnear t) ht₁ ht₂

end Weighted
end PositiveCycles
