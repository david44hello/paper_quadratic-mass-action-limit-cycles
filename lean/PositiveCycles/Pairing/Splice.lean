/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Pairing.Join
public import PositiveCycles.Pairing.Nesting
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-! # Splicing two arcs of the same trajectory between its extreme heights -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Lienard.Pairing

open Real

variable {L : Side} {f g : Arc L} {S : Set Point} {s t : ℝ}

def Traced (f : Arc L) (S : Set Point) : Prop :=
  ∀ t ∈ times f, (f.x t,f.z t) ∈ S

theorem splice (hf : Traced f S) (hg : Traced g S) (hs : s ∈ Ioo f.a f.b)
    (ht : t ∈ Ioo g.a g.b) (hx : f.x s = g.x t) (hz : f.z s = g.z t) :
    ∃ h : Arc L, Traced h S ∧ lo h = lo f ∧ hi h = hi g := by
  let c := f.r s/g.r t
  have hc : 0 < c := div_pos (f.speed s) (g.speed t)
  have hr : f.r s = c*g.r t := (div_mul_cancel₀ _ (g.speed t).ne').symm
  let b := s+(g.b-t)/c
  let τ := fun v => t+c*(v-s)
  have hb : s < b := lt_add_of_pos_right _ (div_pos (sub_pos.mpr ht.2) hc)
  have he : τ b = g.b := by
    unfold τ b
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hc.ne',add_sub_cancel]
  have hm : StrictMono τ := fun v w hvw =>
    add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hvw s) hc) _
  have hstart : τ s = t := by simp [τ]
  let X := joinAt s f.x (g.x ∘ τ)
  let Z := joinAt s f.z (g.z ∘ τ)
  let R := joinAt s f.r (fun v => c*g.r (τ v))
  have hz₀ : Z f.a = lo f := ite_eq_left hs.1.le
  have hz₁ : Z b = hi g := by simp only [Z,joinAt,ite_eq_right hb.not_ge,Function.comp_apply,he,hi]
  have ha : X f.a = 0 := by simp only [X,joinAt,ite_eq_left hs.1.le,f.start]
  have hd : X b = 0 := by simp only [X,joinAt,ite_eq_right hb.not_ge,Function.comp_apply,he,g.finish]
  have hi' (v) (hv : v ∈ Ioo f.a b) : X v ∈ Ioo 0 L.u := by
    by_cases hv' : v ≤ s
    · rw [show X v = f.x v from ite_eq_left hv']
      exact f.strip v ⟨hv.1,hv'.trans_lt hs.2⟩
    rw [show X v = g.x (τ v) from ite_eq_right hv']
    exact g.strip _ ⟨ht.1.trans (hstart.symm.trans_lt (hm (not_le.mp hv'))),(hm hv.2).trans_eq he⟩
  have hc' : Continuous R :=
    f.cont.if_le (continuous_const.mul (g.cont.comp (by unfold τ; fun_prop)))
      continuous_id continuous_const (by intro v hv; change v = s at hv; rw [hv,hstart,hr])
  have hr' (v) : 0 < R v := by
    unfold R joinAt
    split
    · exact f.speed _
    · exact mul_pos hc (g.speed _)
  let h : Arc L := ⟨X,Z,R,f.a,b,hs.1.trans hb,ha,hd,hz₀.trans_lt f.bottom,
    g.top.trans_eq hz₁.symm,hi',hr',hc',
    joined_motion (P := fun u w => L.A u - exp w) f.dx g.dx hx hx hz hr,
    joined_motion (P := fun u _ => L.B u) f.dz g.dz hz hx hz hr⟩
  refine ⟨h,?_,hz₀,hz₁⟩
  intro v hv
  change v ∈ Icc f.a b at hv
  change (X v,Z v) ∈ S
  by_cases hvs : v ≤ s
  · simp only [X,Z,joinAt,ite_eq_left hvs]
    exact hf _ ⟨hv.1,hvs.trans hs.2.le⟩
  simp only [X,Z,joinAt,ite_eq_right hvs,Function.comp_apply]
  exact hg _ ⟨(ht.1.trans (hstart.symm.trans_lt (hm (not_le.mp hvs)))).le,
    (hm.monotone hv.2).trans_eq he⟩

theorem bridge (hf : Traced f S) (hg : Traced g S) (hl : lo f ≤ lo g) (hh : hi f ≤ hi g) :
    ∃ h : Arc L, Traced h S ∧ lo h = lo f ∧ hi h = hi g := by
  rcases hl.eq_or_lt with h|h
  · exact ⟨g,hg,h.symm,rfl⟩
  rcases hh.eq_or_lt with e|e
  · exact ⟨f,hf,rfl,e⟩
  obtain ⟨t,ht,s,hs,hz,hx⟩ := interlace h e
  exact splice hf hg hs ht hx.symm hz.symm

end Lienard.Pairing
end PositiveCycles
