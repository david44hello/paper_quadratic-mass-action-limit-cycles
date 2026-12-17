/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.IsolatedImage
public import PositiveCycles.EnclosureStable
import PositiveCycles.Examples.Repeat

/-! # First returns, confinement and isolation -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Section
open Examples LocalFlow
open scoped ContDiff
variable {f g : Field} {C D : Orbit} {γ : ℝ → Point} {x p : Point} {s r t T : ℝ}

variable {R d : ℝ} {U V : Set Point}

def ReturnsIn (g : Field) (x : Point) (R s d : ℝ) (V : Set Point) :=
  ∃ (b : ℝ) (η : ℝ → Point), 0 < b ∧ Turn.Segment g.eval (point x s) b η ∧
    η b = point x (s+d) ∧ |s+d| < R ∧
    (∀ t ∈ Ioo 0 b, ∀ u ∈ Ioo (-R) R, η t ≠ point x u) ∧
    MapsTo η (Icc 0 b) V

theorem ReturnsIn.first (h : ReturnsIn g x R s d V) :
    FirstReturn g x (1,0) R s d := by
  obtain ⟨b,η,hb,hh,he,hu,hfirst,_⟩ := h
  simp only [FirstReturn, point_eq]
  exact ⟨b,η,hb,hh.1,he,hu,hh.2,hfirst⟩

theorem ReturnsIn.hit (h : ReturnsIn g x R s d V) (hd : PeriodicOrbit g D)
    (hx : point x s ∈ D) : point x (s+d) ∈ D := by
  obtain ⟨b,η,hb,hh,he,_⟩ := h
  rw [← he, ← ((Arc.positive hb.le).mpr hh).value]
  exact flow_mem hd hx b

theorem ReturnsIn.closed (h : ReturnsIn g x R s d V) (hz : d = 0)
    (hn : (g.eval (point x s)).2 ≠ 0) :
    ∃ D, PeriodicOrbit g D ∧ D ⊆ V ∧ ∀ u ∈ Ioo (-R) R, point x u ∈ D ↔ u = s := by
  obtain ⟨b,η,hb,hh,he,_,hfirst,hV⟩ := h
  rw [hz, add_zero] at he
  have hne : g.eval (point x s) ≠ 0 := fun e => hn (congrArg Prod.snd e)
  obtain ⟨ζ,hζ,hinit,hsub⟩ := Turn.repeat_segment hb hh he hne
  refine ⟨_,⟨ζ,b,hζ,rfl⟩,hsub.trans (image_subset_iff.mpr hV),?_⟩
  intro u hu
  constructor
  · intro hh'
    obtain ⟨t,ht,heq⟩ := hsub hh'
    rcases ht.1.eq_or_lt with rfl | ht₀
    · exact point_inj x (heq.symm.trans hh.1)
    rcases ht.2.eq_or_lt with rfl | ht₁
    · exact point_inj x (heq.symm.trans he)
    exact (hfirst t ⟨ht₀,ht₁⟩ u hu heq).elim
  · rintro rfl
    exact ⟨0,hinit⟩

theorem realize {d : ℝ → ℝ} (hs : s ∈ Ioo (-r) r) (hr : r < R)
    (hu : V ⊆ U) (hp : Equilibrium g p)
    (hinside : ∀ D, PeriodicOrbit g D → D ⊆ V → Inside D p)
    (hh : ∀ u ∈ Icc (-r) r, ReturnsIn g x R u (d u) V)
    (ht : ∀ u ∈ Icc (-r) r, (g.eval (point x u)).2 ≠ 0)
    (hc : ContinuousOn (fun u => u+d u) (Ioo (-r) r))
    (hm : MonotoneOn (fun u => u+d u) (Ioo (-r) r)) (hz : IsolatedZero d s) :
    ∃ A ∈ Nest g p, A ⊆ U ∧ ∀ t ∈ Ioo (-r) r, SectionPoint x (1,0) t ∈ A ↔ t = s := by
  have hs' := Ioo_subset_Icc_self hs
  obtain ⟨D,hd,hdv,hD⟩ := (hh _ hs').closed hz.1 (ht _ hs')
  have hsmall := Ioo_subset_Ioo (neg_le_neg hr.le) hr.le
  have hi := isolated_image hd hs isOpen_Ioo hz (ht _ hs') (fun u h => hD u (hsmall h))
    hc hm (fun u h _ => (hh u (Ioo_subset_Icc_self h)).hit)
  simp only [point_eq]
  exact ⟨D,⟨hi,hp,hinside _ hd hdv⟩,hdv.trans hu,fun u h => hD u (hsmall h)⟩

end Section
end PositiveCycles
