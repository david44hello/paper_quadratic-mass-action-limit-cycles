/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.AngleSplit
public import PositiveCycles.Coverage.ThinRing
public import PositiveCycles.Shifted

/-! # Sign-changing images that can be continued in fresh neighborhoods -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open SignChange Shifted

def Continuing (g : Field) (A : Orbit) :=
  ∃ (f : Field) (p : Point) (C U : Orbit) (W : ReturnWindow f C p U) (s : ℝ),
    s ∈ Ioo (-W.r) W.r ∧ Changes (W.D g) s ∧ Realizes W g univ s A ∧ PersistsAt W g s A

def Configuration (g : Field) (A B D : Orbit) : Prop :=
  LimitCycle g A ∧ LimitCycle g B ∧ LimitCycle g D ∧
  (Within A B ∨ Within B A) ∧ Disjoint (InteriorOf A) (InteriorOf D) ∧
    Disjoint (InteriorOf B) (InteriorOf D)

def Narrow (A U : Orbit) := ∃ p ε, 0 < ε ∧ ε < 1 ∧ RingAbout A U p ε

variable {f : Field} {p q : Point} {C D E : Orbit}

variable {g : Field} {U A : Orbit} {W : ReturnWindow f C p U}

/-- A zero in an open subinterval of genuine analytic first returns
with both endpoint signs recorded. -/
def SignedAt (k : Field) (V B : Orbit) : Prop :=
  ∃ (f : Field) (p : Point) (C U : Orbit) (W : ReturnWindow f C p U) (a b : ℝ),
    Icc a b ⊆ Ioo (-W.r) W.r ∧ W.D k a * W.D k b < 0 ∧
    AnalyticOnNhd ℝ (W.D k) (Icc a b) ∧
    (∀ t ∈ Icc a b, FirstReturn k W.x W.v W.R t (W.D k t)) ∧
    ∃ t ∈ Ioo a b, Changes (W.D k) t ∧ Realizes W k V t B

theorem Continuing.near (h : Continuing g A) {V : Orbit} (ho : IsOpen V) (hv : A ⊆ V) :
    ∀ᶠ k in 𝓝 g, ∃ B, LimitCycle k B ∧ B ⊆ V ∧ SignedAt k V B := by
  obtain ⟨f,p,C,U,W,s,_,_,_,hp⟩ := h
  obtain ⟨a,b,_,_,_,_,hi,_,hh⟩ := hp V ho hv 1 one_pos
  filter_upwards [hh] with k hk
  obtain ⟨_,_,hprod,ha,hf,t,ht,hc,B,hB⟩ := hk
  exact ⟨B,hB.1,hB.2.1,f,p,C,U,W,a,b,hi,hprod,ha,hf,t,ht,hc,hB⟩

theorem dichotomy (W : ReturnWindow f C p U) : Changes (W.D f) 0 ∨ Semi (W.D f) 0 := by
  have ha := W.returns.self_of_nhds.1
  have hm : (0:ℝ) ∈ Ioo (-W.r) W.r := ⟨neg_neg_of_pos W.positive, W.positive⟩
  have hi := isolated_of_analytic ha W.endpoints.1 hm W.fixed
  obtain ⟨n,_,_,he,ho⟩ := SignChange.order (ha _ (Ioo_subset_Icc_self hm)) hi
  by_cases h : Even n
  · exact Or.inr (he.mpr h)
  · exact Or.inl (ho.mpr (Nat.not_even_iff_odd.mp h))

theorem base_continues (hc : C ∈ Nest f p) (hw : Controlled W) (hz : Changes (W.D f) 0) :
    Continuing f C := by
  have hm : (0:ℝ) ∈ Ioo (-W.r) W.r := ⟨neg_neg_of_pos W.positive, W.positive⟩
  obtain ⟨A,ha⟩ := (hw.2 univ isOpen_univ (subset_univ _)).self_of_nhds hz.1
  have hx : W.x ∈ A := by simpa [SectionPoint] using (ha.2.2.2.1 0 hm).mpr rfl
  have he : C = A := by
    by_contra hn
    exact Set.disjoint_left.mp (hc.1.1.disjoint ha.1.1 hn) W.onCycle hx
  subst A
  obtain ⟨δ,hδ,h⟩ := (Shifted.shifted hw).self_of_nhds
  exact ⟨f,p,C,U,W,0,hm,hz,ha,h 0 ⟨neg_neg_of_pos hδ,hδ⟩ hz C ha⟩

end Coverage
end PositiveCycles
