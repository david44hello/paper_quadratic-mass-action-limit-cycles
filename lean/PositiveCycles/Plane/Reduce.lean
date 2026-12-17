/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane.Axes

/-! # From a putative pair of double nests to two simultaneously persistent pairs -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Plane

open Charts Four Weighted

def PersistentExclusion : Prop :=
  ∀ f : Field, Equilibrium f 0 → Equilibrium f e₂ →
    PairPersists f 0 → PairPersists f e₂ → False

theorem persistent {f : Field} (hp : ¬(Nest f 0).Subsingleton)
    (hq : ¬(Nest f e₂).Subsingleton) :
    ∃ g, Equilibrium g 0 ∧ Equilibrium g e₂ ∧ PairPersists g 0 ∧ PairPersists g e₂ := by
  obtain ⟨C,hc,a,ha⟩ := arrange_pair hp
  obtain ⟨D,hd,b,hb⟩ := arrange_pair hq
  obtain ⟨I⟩ := normalized_isocline (f := f) ⟨C,hc⟩ ⟨D,hd⟩
  obtain ⟨H,h₀,h₁,h₂,h₃⟩ := independent I C hc D hd a b
  obtain ⟨t,ht,ht'⟩ := ((ha H h₂).and (hb H h₃)).exists
  exact ⟨pencil f H t,hc.2.1.pencil_eq h₀ t,hd.2.1.pencil_eq h₁ t,ht,ht'⟩

theorem pull_pair (L : Change) (p : Point) {f : Field} {q : Point}
    (h : ¬(Nest f q).Subsingleton) :
    ¬(Nest (pull L p 1 f) ((frame L p).symm q)).Subsingleton := by
  intro hn
  apply h
  intro C hc D hd
  exact (image_injective.mpr (frame L p).symm.injective)
    (hn (pull_nest L p f hc) (pull_nest L p f hd))

theorem reduce (ex : PersistentExclusion) : PlaneBound := by
  intro f p q hpq
  by_contra h
  obtain ⟨hp,hq⟩ := not_or.mp h
  obtain ⟨L,hL⟩ := axis_change (q-p) (sub_ne_zero.mpr hpq.symm)
  have h₀ := pull_pair L p hp
  have h₁ := pull_pair L p hq
  have he : (frame L p).symm p = 0 := by rw [frame_back,sub_self,map_zero]
  have he' : (frame L p).symm q = e₂ := by rw [frame_back,← hL,LinearEquiv.symm_apply_apply]
  rw [he] at h₀
  rw [he'] at h₁
  obtain ⟨g,eg,eg',hg,hg'⟩ := persistent h₀ h₁
  exact ex g eg eg' hg hg'

theorem away {f : Field} (hp : PairPersists f 0) (hq : PairPersists f e₂) :
    ¬ NearFour f 0 e₂ := by
  intro hn
  have he : (0:Point) ≠ e₂ := fun hh => (zero_ne_one : (0:ℝ) ≠ 1) (congrArg Prod.snd hh)
  refine exclude four_bound he hn hp ?_
  filter_upwards [hq] with g hg
  intro h
  obtain ⟨C,hc,_⟩ := Set.not_subsingleton_iff.mp (hg h)
  exact ⟨C,hc⟩

end Plane
end PositiveCycles
