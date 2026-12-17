/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Shifted.Hit
public import PositiveCycles.Shifted.Near
import Mathlib.Algebra.Order.ToIntervalMod

/-! # A unique hit turns a confined arc into the whole periodic image -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Shifted

open SignChange LocalFlow

variable {f g : Field} {C U A V : Orbit} {p z : Point} {s : ℝ} {W : ReturnWindow f C p U}

theorem based (h : PeriodicOrbit g A) (hz : z ∈ A) :
    ∃ γ T, PeriodicSolution g γ T ∧ range γ = A ∧ z = γ 0 := by
  obtain ⟨η,T,hη,rfl⟩ := h
  obtain ⟨a,rfl⟩ := hz
  obtain ⟨hh,he⟩ := Section.shifted hη a
  exact ⟨_,T,hh,he,by simp⟩

theorem realized_subset (h : Realizes W g univ s A) (hs : s ∈ Ioo (-W.r) W.r)
    (hit : Hit W.x W.v W.r s g V) : A ⊆ V := by
  have hu := h.2.2.2.1
  obtain ⟨γ,T,hγ,rfl,he⟩ := based h.1.1 ((hu s hs).mpr rfl)
  obtain ⟨b,hb,hm,u,hu',hh⟩ := hit
  rw [he,reference hγ] at hh
  have hus : u = s := (hu u hu').mp ⟨b,hh⟩
  rw [hus,he] at hh
  have hp := Examples.ChordZero.equal_shift hγ (t := 0) (s := b)
    (by rw [zero_add]; exact hh)
  rintro _ ⟨t,rfl⟩
  let a := toIcoMod hb 0 t
  have ht : a ∈ Icc (0:ℝ) b := Ico_subset_Icc_self (toIcoMod_mem_Ico' hb t)
  have ha : γ a = γ t := hp.sub_zsmul_eq _
  have hm' := hm ht
  rw [he,reference hγ,ha] at hm'
  exact hm'

theorem Near.confine (hn : Near W g s) (ha : Realizes W g univ s A)
    (ho : IsOpen V) (hv : A ⊆ V) :
    ∀ᶠ y : Field × ℝ in 𝓝 (g,s), IsolatedZero (W.D y.1) y.2 →
      ∃ B, Realizes W y.1 V y.2 B := by
  obtain ⟨γ,T,hγ,hr,he⟩ := based ha.1.1 ((ha.2.2.2.1 s hn.1).mpr rfl)
  have hh := hits hγ he hn.2.1 hn.1 ho (hr.subset.trans hv)
  have hi : ∀ᶠ y : Field × ℝ in 𝓝 (g,s), y.2 ∈ Ioo (-W.r) W.r :=
    continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hn.1)
  filter_upwards [hh,hi,hn.2.2.2.2] with y hy hm hreal hz
  obtain ⟨B,hB⟩ := hreal hz
  exact ⟨B,hB.1,realized_subset hB hm hy,hB.2.2⟩

end Shifted
end PositiveCycles
