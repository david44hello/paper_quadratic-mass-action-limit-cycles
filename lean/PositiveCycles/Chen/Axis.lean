/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Chen.Closed
public import PositiveCycles.Unique
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Uniqueness of a section hit in either time direction -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Chen

open Examples

namespace Trap

variable {f : Field} (h : Trap f) {D : Orbit} {u v : ℝ}

def normal (z : Point) := (-h.s*(f.eval z).2,h.s*(f.eval z).1)

theorem normal_cont : Continuous h.normal := by
  unfold normal Field.eval Quad.eval
  fun_prop

theorem transverse (hc : PeriodicOrbit f D) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ D, z + r • h.normal z ∉ D := by
  apply Collar.uniform hc h.normal_cont
  intro z hz
  have he : cross (f.eval z) (h.normal z) = h.s*((f.eval z).1^2+(f.eval z).2^2) := by
    simp only [cross,normal]
    ring
  rw [he]
  refine mul_ne_zero ?_ (Collar.square_pos (hc.regular hz)).ne'
  rcases h.sign with e|e <;> rw [e] <;> norm_num

def slope (y : ℝ) := h.s*(f.eval (0,y)).1

theorem shift_down (r y : ℝ) :
    ((0,y) : Point) + r • h.normal (0,y) = (0,y+r*h.slope y) := by
  ext <;> simp [normal,slope,h.vertical]

theorem slope_neg (hy : u < 0) (hz : (0,u) ∈ h.K) : h.slope u < 0 := by
  have hp := h.wpos _ hz
  simp only [spin,zero_mul,sub_zero] at hp
  exact neg_of_mul_pos_right (show 0 < u*h.slope u by unfold slope; linarith) hy.le

theorem down_inside (hc : PeriodicOrbit f D) (hs : D ⊆ h.K)
    (hu : (0,u) ∈ D) (hv : (0,v) ∉ D) (hv' : u < v) (hv₀ : v < 0) :
    Inside D (0,v) := by
  refine Slices.left_ray (l := ⟨-1,0,0⟩) (Or.inl (neg_ne_zero.mpr one_ne_zero)) hc
    h.sign hv (by simp [Line.eval,Line.linear])
    ⟨(0,u),hu,by simp [Line.eval,Line.linear],by simpa [Slices.axis] using hv'⟩ ?_
  rintro ⟨x,y⟩ hy he hl
  simp [Line.eval,Line.linear] at he
  subst x
  have h₂ : y < v := by simpa [Slices.axis] using hl
  simpa [Line.linear,slope] using neg_pos.mpr (h.slope_neg (h₂.trans hv₀) (hs hy))

theorem lowest (hc : PeriodicOrbit f D) (hs : D ⊆ h.K)
    (hu : (0,u) ∈ D) (hu' : u < 0) :
    ∀ y : ℝ, (0,y) ∈ D → u ≤ y := by
  have hk := hc.compact.inter_right (isClosed_eq continuous_fst (continuous_const (y := (0:ℝ))))
  obtain ⟨⟨x,a⟩,⟨ha,hx⟩,hm⟩ := hk.exists_isMinOn
    ⟨(0,u),hu,rfl⟩ continuous_snd.continuousOn
  change x = 0 at hx
  subst x
  have hmin (y : ℝ) (hy : (0,y) ∈ D) : a ≤ y := hm (show (0,y) ∈ _ from ⟨hy,rfl⟩)
  suffices a = u from this ▸ hmin
  by_contra hne
  have halt := (hmin u hu).lt_of_ne hne
  have hd : ∀ᶠ r in 𝓝 (0:ℝ), a < u + r*h.slope u :=
    (show Continuous (fun r : ℝ => u + r*h.slope u) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using halt : a < u + 0*h.slope u))
  obtain ⟨r,hr,hr',hr₀⟩ := ((h.transverse hc).and
    ((hd.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  change 0 < r at hr₀
  have hnu := hr (0,u) hu
  rw [h.shift_down] at hnu
  have hi : Inside D (((0,u) : Point) + r • h.normal (0,u)) := by
    rw [h.shift_down]
    apply h.down_inside hc hs ha hnu hr'
    exact (add_lt_of_neg_right u (mul_neg_of_pos_of_neg hr₀ (h.slope_neg hu' (hs hu)))).trans hu'
  have hi' := Collar.side_constant hc h.normal_cont hr hu ha hi
  rw [h.shift_down] at hi'
  obtain ⟨b,hb,hb'⟩ := hi'.hit (0,-1) (by simp)
  have hz : (0,a+r*h.slope a-b) ∈ D := by simpa [Prod.mk_add_mk,sub_eq_add_neg] using hb'
  have hneg := mul_neg_of_pos_of_neg hr₀ (h.slope_neg (halt.trans hu') (hs ha))
  linarith only [hb,hneg,hmin _ hz]

end Trap

end Charts.Chen
end PositiveCycles
