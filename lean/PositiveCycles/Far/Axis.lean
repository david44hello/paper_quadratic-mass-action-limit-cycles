/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Far.Closed
public import PositiveCycles.Far.Open
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Only one hit on the downward ray inside the trapping region -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Far

open Examples

variable {D : Orbit} {u v : ℝ}

def normal (z : Point) : Point := (-(song.field.eval z).2,(song.field.eval z).1)

theorem transverse (hc : PeriodicOrbit song.field D) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ D, z + r • normal z ∉ D := by
  apply Collar.uniform hc (by unfold normal Field.eval Quad.eval; fun_prop)
  intro z hz
  have h := Collar.square_pos (hc.regular hz)
  simpa [cross,normal,sq] using h.ne'

theorem shift_down (r y : ℝ) :
    ((0,y) : Point) + r • normal (0,y) = (0,y + r*(y*(y-1))) := by
  rw [normal,field]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,P,Q] <;> ring

theorem down_inside (hc : PeriodicOrbit song.field D) (hs : D ⊆ region)
    (hu : (0,u) ∈ D) (hv : (0,v) ∉ D) (h : u < v) (hv' : v < 1) :
    Inside D (0,v) := by
  refine Slices.left_ray (l := ⟨-1,0,0⟩) (Or.inl (neg_ne_zero.mpr one_ne_zero)) hc
    (Or.inl rfl) hv (by simp [Line.eval,Line.linear])
    ⟨(0,u),hu,by simp [Line.eval,Line.linear],by simpa [Slices.axis] using h⟩ ?_
  rintro ⟨x,y⟩ hy he hl
  simp [Line.eval,Line.linear] at he
  subst x
  have h₁ : 1/30 ≤ y := (hs hy).1
  have h₂ : y < v := by simpa [Slices.axis] using hl
  rw [field]
  simp [Line.linear,P]
  nlinarith [mul_neg_of_pos_of_neg (show 0 < y by linarith) (sub_neg.mpr (h₂.trans hv'))]

theorem lowest (hc : PeriodicOrbit song.field D) (hs : D ⊆ region)
    (hu : (0,u) ∈ D) (hu' : u < 1) :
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
  have hp : 1/30 ≤ a := (hs ha).1
  have hd : ∀ᶠ r in 𝓝 (0:ℝ), a < u + r*(u*(u-1)) :=
    (show Continuous (fun r : ℝ => u + r*(u*(u-1))) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using halt : a < u + 0*(u*(u-1))))
  obtain ⟨r,hr,hr',hr₀⟩ := ((transverse hc).and
    ((hd.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  change 0 < r at hr₀
  have hnu := hr (0,u) hu
  rw [shift_down] at hnu
  have hi : Inside D (((0,u) : Point) + r • normal (0,u)) := by
    rw [shift_down]
    apply down_inside hc hs ha hnu hr'
    exact (add_lt_of_neg_right u (mul_neg_of_pos_of_neg hr₀
      (mul_neg_of_pos_of_neg (show 0 < u by linarith) (sub_neg.mpr hu')))).trans hu'
  have hi' := Collar.side_constant hc (N := normal)
    (by unfold normal Field.eval Quad.eval; fun_prop) hr hu ha hi
  rw [shift_down] at hi'
  obtain ⟨b,hb,hb'⟩ := hi'.hit (0,-1) (by simp)
  have hz : (0,a+r*(a*(a-1))-b) ∈ D := by
    simpa [Prod.mk_add_mk,sub_eq_add_neg] using hb'
  have hneg := mul_neg_of_pos_of_neg hr₀ (mul_neg_of_pos_of_neg (show 0 < a by linarith)
    (show a-1 < 0 by linarith))
  linarith only [hb,hneg,hmin _ hz]

end Charts.Far
end PositiveCycles
