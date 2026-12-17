/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.AfterAngle

/-! # A fixed angle with three persistent sign changes -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open SignChange Shifted

variable {f g : Field} {p q : Point} {C D E U A : Orbit} {W : ReturnWindow f C p U}

theorem stabilize (hpq : p ≠ q) (hc : C ∈ Nest f p) (hd : D ∈ Nest f p)
    (hcd : C ≠ D) (he : E ∈ Nest f q) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, |θ| < ε ∧ ∃ A B F, Configuration (rotated θ f) A B F ∧
      Continuing (rotated θ f) A ∧ Continuing (rotated θ f) B ∧ Continuing (rotated θ f) F := by
  obtain ⟨W,hW⟩ := window hc isOpen_univ (subset_univ C)
  obtain ⟨X,hX⟩ := window hd isOpen_univ (subset_univ D)
  obtain ⟨Y,hY⟩ := window he isOpen_univ (subset_univ E)
  have hn : ¬(Nest f p).Subsingleton := fun h => hcd (h hc hd)
  have hy := (SignChange.singleton hpq hn he hY).2.2
  have hs := keep_single he hY hy
  rcases dichotomy W with hw | hw
  · rcases dichotomy X with hx | hx
    · refine ⟨0,by simpa using hε,C,D,E,?_⟩
      rw [rotated_zero]
      exact ⟨assemble hpq hc hd hcd he,base_continues hc hW hw,base_continues hd hX hx,
        base_continues he hY hy⟩
    · exact split_triple hpq hd hX hx hs hε
  · exact split_triple hpq hc hW hw hs hε

theorem different_within (hc : PeriodicOrbit f C) (h : Within C D) : C ≠ D := by
  rintro rfl
  exact within_order hc hc h h

theorem different_apart (hc : PeriodicOrbit f C)
    (h : Disjoint (InteriorOf C) (InteriorOf D)) : C ≠ D := by
  rintro rfl
  obtain ⟨p,hp⟩ := (unique_focus hc).1.exists
  exact Set.disjoint_left.mp h hp.2 hp.2

theorem Configuration.distinct (h : Configuration f C D E) : C ≠ D ∧ C ≠ E ∧ D ≠ E := by
  obtain ⟨hc,hd,_,hn,h₁,h₂⟩ := h
  refine ⟨?_,different_apart hc.1 h₁,different_apart hd.1 h₂⟩
  exact hn.elim (different_within hc.1) (fun h => (different_within hd.1 h).symm)

theorem impossible_four (h : Configuration f C D E) (h4 : FourReal f) : False := by
  have hne := h.distinct.1
  obtain ⟨hc,hd,he,hn,hce,_⟩ := h
  obtain ⟨x,hx⟩ := (unique_focus hc.1).1.exists
  obtain ⟨y,hy⟩ := (unique_focus hd.1).1.exists
  obtain ⟨z,hz⟩ := (unique_focus he.1).1.exists
  have c : C ∈ Nest f x := ⟨hc,hx⟩
  have d : D ∈ Nest f y := ⟨hd,hy⟩
  have e : E ∈ Nest f z := ⟨he,hz⟩
  have hxy : x = y := hn.elim (same_point c d) (fun h' => (same_point d c h').symm)
  subst y
  exact hne (four_bound f x z h4 ((separate_iff c e).mp hce) ⟨C,c⟩ ⟨E,e⟩ c d)

theorem Configuration.transfer {B F : Orbit} (h : Configuration f C D E)
    (ha : LimitCycle g A) (hb : LimitCycle g B) (hf : LimitCycle g F)
    (hab : SameArrangement C D A B) (haf : SameArrangement C E A F)
    (hbf : SameArrangement D E B F) : Configuration g A B F := by
  obtain ⟨_,_,_,hn,hce,hde⟩ := h
  exact ⟨ha,hb,hf,hn.imp hab.1.mp hab.2.1.mp,haf.2.2.mp hce,hbf.2.2.mp hde⟩

end Coverage
end PositiveCycles
