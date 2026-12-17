/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Pairing.Leg
import Mathlib.Topology.Order.Compact

/-! # Matched nested arcs from disjoint loops on the two sides -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard.Pairing

open Real

variable {L M : Side}

theorem Loop.full (f : Loop L) :
    ∃ g : Arc L, Traced g f.image ∧ IsLeast (range f.z) (lo g) ∧
      IsGreatest (range f.z) (hi g) := by
  have hk := f.periodicZ.compact_of_continuous f.period.ne' f.cz
  obtain ⟨_,⟨a,rfl⟩,hl⟩ := hk.exists_isLeast (range_nonempty _)
  obtain ⟨_,⟨b,rfl⟩,hh⟩ := hk.exists_isGreatest (range_nonempty _)
  obtain ⟨g,hg,hg'⟩ := f.from_low (a := a) (fun t => hl (mem_range_self t))
  obtain ⟨i,hi',hi₀⟩ := f.to_high (b := b) (fun t => hh (mem_range_self t))
  have lo_le : lo g ≤ lo i := by
    obtain ⟨u,hu⟩ := hi' _ (left_mem_Icc.mpr i.length.le)
    rw [hg']
    exact hl ⟨u,congrArg Prod.snd hu⟩
  have hi_le : hi g ≤ hi i := by
    obtain ⟨u,hu⟩ := hg _ (right_mem_Icc.mpr g.length.le)
    rw [hi₀]
    exact hh ⟨u,congrArg Prod.snd hu⟩
  obtain ⟨k,hk',hk₁,hk₂⟩ := bridge hg hi' lo_le hi_le
  rw [hg'] at hk₁
  rw [hi₀] at hk₂
  exact ⟨k,hk',hk₁.symm ▸ (show IsLeast (range f.z) (f.z a) from ⟨mem_range_self _,hl⟩),
    hk₂.symm ▸ (show IsGreatest (range f.z) (f.z b) from ⟨mem_range_self _,hh⟩)⟩

theorem apart_of_disjoint {f g : Arc L} {S T : Set Point} (hd : Disjoint S T)
    (hf : Traced f S) (hg : Traced g T) : Apart f g := by
  intro t ht u hu hz hx
  have hm := hf t ht
  rw [hz,hx] at hm
  exact disjoint_left.mp hd hm (hg u hu)

theorem Apart.symm {f g : Arc L} (h : Apart f g) : Apart g f :=
  fun s hs t ht he => (h t ht s hs he.symm).symm

def Opposing (L M : Side) : Prop := (L.σ = 1 ∧ M.σ = -1) ∨ (M.σ = 1 ∧ L.σ = -1)

theorem matched_of_arcs {f g : Arc L} {i j : Arc M} (ho : Opposing L M)
    (ha : Apart f g) (hb : Apart i j) (hf : lo f = lo i) (hg : lo g = lo j)
    (hi : hi f = hi i) (hj : Pairing.hi g = Pairing.hi j) : Matched := by
  rcases lt_trichotomy (lo g) (lo f) with h|h|h
  · have hu := nested ha h
    have hv := nested hb (hg.symm.trans_lt (h.trans_eq hf))
    rcases ho with hσ|hσ
    · exact ⟨L,M,f,g,i,j,hσ.1,hσ.2,hu,hv,hf,hi,hg,hj⟩
    · exact ⟨M,L,i,j,f,g,hσ.1,hσ.2,hv,hu,hf.symm,hi.symm,hg.symm,hj.symm⟩
  · exact (ha _ (left_mem_Icc.mpr f.length.le) _ (left_mem_Icc.mpr g.length.le)
      h.symm (f.start.trans g.start.symm)).elim
  · have hu := nested ha.symm h
    have hv := nested hb.symm (hf.symm.trans_lt (h.trans_eq hg))
    rcases ho with hσ|hσ
    · exact ⟨L,M,g,f,j,i,hσ.1,hσ.2,hu,hv,hg,hj,hf,hi⟩
    · exact ⟨M,L,j,i,g,f,hσ.1,hσ.2,hv,hu,hg.symm,hj.symm,hf.symm,hi.symm⟩

theorem matched_of_loops (ho : Opposing L M) (f g : Loop L) (i j : Loop M)
    (ha : Disjoint f.image g.image) (hb : Disjoint i.image j.image)
    (hf : range f.z = range i.z) (hg : range g.z = range j.z) : Matched := by
  obtain ⟨F,hF,hF₁,hF₂⟩ := f.full
  obtain ⟨G,hG,hG₁,hG₂⟩ := g.full
  obtain ⟨I,hI,hI₁,hI₂⟩ := i.full
  obtain ⟨J,hJ,hJ₁,hJ₂⟩ := j.full
  rw [hf] at hF₁ hF₂
  rw [hg] at hG₁ hG₂
  exact matched_of_arcs ho (apart_of_disjoint ha hF hG) (apart_of_disjoint hb hI hJ)
    (hF₁.unique hI₁) (hG₁.unique hJ₁) (hF₂.unique hI₂) (hG₂.unique hJ₂)

end Lienard.Pairing
end PositiveCycles
