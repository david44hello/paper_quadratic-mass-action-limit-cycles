/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Far
public import PositiveCycles.Origin.Wedge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Confinement of every cycle at the second focus -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Outer

open Examples

def center : Point := (0,1)

def wedge (z : Point) : Prop :=
  1/24 < z.2 ∧ 1/24 + z.1/30 < z.2 ∧ 1 + z.1 < song.M*z.2

variable {D : Orbit} {z : Point}

theorem upper_hit (h : D ∈ Nest song.field center) :
    ∃ y > (1:ℝ), (0,y) ∈ D := by
  obtain ⟨t,ht,he⟩ := h.2.2.hit (0,1) (by simp)
  have hp := ht.lt_of_ne (fun hh => h.2.2.1 (by simpa only [← hh,zero_smul,add_zero] using he))
  exact ⟨1+t,lt_add_of_pos_right _ hp,by simpa [center,Prod.mk_add_mk] using he⟩

theorem above (h : D ∈ Nest song.field center) (hz : z ∈ D) : 1/24+z.1/30 < z.2 := by
  obtain ⟨y,hy,hh⟩ := upper_hit h
  have hp : 0 < Origin.inclined.eval (0,y) := by
    simp only [Origin.inclined,Line.eval,Line.linear]; linarith
  suffices 0 < Origin.inclined.eval z by
    simp only [Origin.inclined,Line.eval,Line.linear] at this; linarith
  by_contra! hn
  obtain ⟨γ,T,hγ,rfl⟩ := h.1.1
  obtain ⟨s,hs⟩ := hh
  obtain ⟨t,rfl⟩ := hz
  have hc := Origin.inclined.continuous_eval.comp hγ.continuous
  obtain ⟨u,hu⟩ := intermediate_value_univ t s hc (mem_Icc.mpr ⟨hn,by rw [Function.comp_apply,hs]; exact hp.le⟩)
  exact Slices.no_up hc (hγ.2.1.comp Origin.inclined.eval) hγ.1 hu fun v hv =>
    Slices.up_of_pos (Origin.inclined.derivative (hγ.2.2.1 v)) hv (Origin.strict_cut _ hv)

theorem side (h : D ∈ Nest song.field center) (hz : z ∈ D) : 1+z.1 < song.M*z.2 := by
  obtain ⟨y,hy,hh⟩ := upper_hit h
  have hn : (nullcline song).eval (0,y) < 0 := by
    simp only [nullcline,Line.eval,Line.linear]
    have hm : 1 < song.M := by linarith [Far.bounds.2.2.2.2.1]
    simp only [song] at hm ⊢
    nlinarith
  have hl : (nullcline song).eval z < 0 :=
    lt_of_not_ge fun hh' => hn.not_gt (same_side song_family h.1.1 hz hh
      (hh'.lt_of_ne (misses_line song_family h.1.1 _ hz).symm))
  simp only [nullcline,Line.eval,Line.linear,song] at hl ⊢
  linarith

theorem lower_hit (h : D ∈ Nest song.field center) :
    ∃ y ∈ Ioo (1/24:ℝ) 1, (0,y) ∈ D := by
  obtain ⟨t,ht,he⟩ := h.2.2.hit (0,-1) (by simp)
  have hp := ht.lt_of_ne (fun hh => h.2.2.1 (by simpa only [← hh,zero_smul,add_zero] using he))
  have hx : (0,1-t) ∈ D := by simpa [center,Prod.mk_add_mk,sub_eq_add_neg] using he
  exact ⟨1-t,⟨by simpa using above h hx,sub_lt_self _ hp⟩,hx⟩

theorem in_wedge (h : D ∈ Nest song.field center) (hz : z ∈ D) : wedge z := by
  refine ⟨?_,above h hz,side h hz⟩
  obtain ⟨p,hp,hmin⟩ := h.1.1.compact.exists_isMinOn h.1.1.nonempty continuous_snd.continuousOn
  obtain ⟨γ,h₀,hr,hd⟩ := h.1.1.rebase hp
  have hl : IsLocalMin (fun t => (γ t).2) 0 := Eventually.of_forall fun t => by
    change (γ 0).2 ≤ (γ t).2
    rw [h₀]
    exact hmin (show γ t ∈ D by rw [← hr]; exact mem_range_self _)
  have he := hl.hasDerivAt_eq_zero (vel_snd (hd 0))
  rw [h₀,Far.field] at he
  have he' : p.1 * (1+p.1-song.M*p.2) = 0 := he
  have hx := (mul_eq_zero.mp he').resolve_right (sub_neg.mpr (side h hp)).ne
  have hh := above h hp
  rw [hx,zero_div,add_zero] at hh
  exact hh.trans_le (hmin hz)

theorem W_pos (h : D ∈ Nest song.field center) (hz : z ∈ D) : 0 < Far.W z := by
  obtain ⟨y,hy,hh⟩ := upper_hit h
  have hw : 0 < Far.W (0,y) := by
    convert mul_pos (zero_lt_one.trans hy) (sq_pos_of_ne_zero (sub_pos.mpr hy).ne') using 1
    simp only [Far.W,Far.angle,Far.P,Far.Q]
    ring
  have ha (p : Point) (hp : p ∈ D) : 1/30 ≤ p.2 ∧ 0 < Far.energy p.1 (p.2-1) := by
    have hn : p-center ≠ 0 := sub_ne_zero.mpr fun he => h.2.2.1 (he ▸ hp)
    have he := Collar.square_pos hn
    simp only [center,Prod.fst_sub,Prod.snd_sub,sub_zero] at he
    exact ⟨by linarith [(in_wedge h hp).1],(half_pos he).trans_le (Far.lower _ _)⟩
  obtain ⟨γ,T,hγ,rfl⟩ := h.1.1
  obtain ⟨s,hs⟩ := hh
  obtain ⟨t,rfl⟩ := hz
  have hc := Far.cW.comp hγ.continuous
  by_contra! hn
  obtain ⟨u,hu⟩ := intermediate_value_univ t s hc (mem_Icc.mpr ⟨hn,by rw [Function.comp_apply,hs]; exact hw.le⟩)
  have hn' : ∀ v, (Far.W ∘ γ) v = 0 → Slices.Up (Far.W ∘ γ) v := by
    intro v hv
    obtain ⟨hy',he⟩ := ha _ (mem_range_self v)
    have hd := (hγ.2.2.1 (0+v)).comp_add_const 0 v
    have hd' := Far.angle_deriv (γ := fun w => γ (w+v)) hd
    rw [← sub_self v] at hd'
    have he' := hd'.comp_sub_const v v
    simp only [sub_self,zero_add,sub_add_cancel] at he'
    exact Slices.up_of_pos he' hv (Far.tangent hy' he hv)
  exact Slices.no_up hc (hγ.2.1.comp Far.W) hγ.1 hu hn'

end Charts.Outer
end PositiveCycles
