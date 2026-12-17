/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Outer
public import PositiveCycles.Local
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A single positive horizontal intersection of a Songling orbit -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.ReturnOrigin

open Examples

def ray (s : ℝ) : Point := (s,0)
def width (z : Point) := z.2^2 + max 0 (-z.1)
def normal (z : Point) := ((song.field.eval z).2,-width z * (song.field.eval z).1)

theorem normal_cont : Continuous normal := by
  unfold normal width Field.eval Quad.eval
  fun_prop

theorem at_hit (u : ℝ) : (song.field.eval (ray u)).2 = u*(1+u) := by
  rw [Far.field]
  simp [ray,Far.Q]

theorem hit_pos {u : ℝ} (hu : 0 < u) : 0 < (song.field.eval (ray u)).2 := by
  rw [at_hit]
  exact mul_pos hu (by linarith)

variable {D : Orbit} {u v : ℝ}

theorem off (hc : PeriodicOrbit song.field D) : (0:Point) ∉ D :=
  fun h => hc.regular h (by rw [Far.field]; simp [Far.P,Far.Q])

theorem transverse (hc : PeriodicOrbit song.field D) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ D, z + r • normal z ∉ D := by
  apply Collar.uniform hc normal_cont
  intro z hz
  have hw : 0 ≤ width z := add_nonneg (sq_nonneg _) (le_max_left _ _)
  have he : cross (song.field.eval z) (normal z) =
      -(width z * (song.field.eval z).1^2 + (song.field.eval z).2^2) := by
    simp only [cross,normal]; ring
  rw [he,neg_ne_zero]
  by_cases hn : (song.field.eval z).2 = 0
  · have hx : (song.field.eval z).1 ≠ 0 := fun h => hc.regular hz (Prod.ext h hn)
    have hp : 0 < width z := by
      by_contra! hh
      unfold width at hh
      have hy : z.2 = 0 := by nlinarith [le_max_left (0:ℝ) (-z.1)]
      have hz' : 0 ≤ z.1 := by linarith [sq_nonneg z.2,le_max_right (0:ℝ) (-z.1)]
      have hpos := hz'.lt_of_ne (fun he => off hc ((show z = 0 from Prod.ext he.symm hy) ▸ hz))
      exact (hit_pos hpos).ne' (by rwa [show ray z.1 = z from Prod.ext rfl hy.symm])
    exact (add_pos_of_pos_of_nonneg (mul_pos hp (sq_pos_of_ne_zero hx)) (sq_nonneg _)).ne'
  exact (add_pos_of_nonneg_of_pos (mul_nonneg hw (sq_nonneg _)) (sq_pos_of_ne_zero hn)).ne'

theorem displace (hu : 0 < u) (r : ℝ) :
    ray u + r • normal (ray u) = ray (u+r*(u*(1+u))) := by
  rw [normal,at_hit]
  ext <;> simp [width,ray,max_eq_left (neg_nonpos.mpr hu.le)]

theorem left_of (hc : PeriodicOrbit song.field D) (hu : ray u ∈ D)
    (hv : ray v ∉ D) (hv' : 0 ≤ v) (h : v < u) : Inside D (ray v) := by
  refine Slices.left_ray (l := ⟨0,-1,0⟩) (Or.inr (neg_ne_zero.mpr one_ne_zero)) hc
    (Or.inr rfl) hv (by simp [Line.eval,Line.linear,ray])
    ⟨_,hu,by simp [Line.eval,Line.linear,ray],by simpa [Slices.axis,ray] using h⟩ ?_
  rintro ⟨x,y⟩ _ he hl
  simp [Line.eval,Line.linear] at he
  subst y
  have hx : v < x := by simpa [Slices.axis,ray] using hl
  simpa [Line.linear,ray] using hit_pos (hv'.trans_lt hx)

theorem surrounds (hc : PeriodicOrbit song.field D) (hu : ray u ∈ D) (hp : 0 < u) :
    Surrounds song.field D 0 := by
  refine ⟨by rw [Equilibrium,Far.field]; simp [Far.P,Far.Q],?_⟩
  exact left_of hc hu (off hc) le_rfl hp

theorem largest (hc : PeriodicOrbit song.field D) (hu : ray u ∈ D) (hu' : 0 < u) :
    ∀ y : ℝ, ray y ∈ D → y ≤ u := by
  have hk := hc.compact.inter_right (isClosed_eq continuous_snd (continuous_const (y := (0:ℝ))))
  obtain ⟨⟨a,y⟩,⟨ha,hy⟩,hm⟩ := hk.exists_isMaxOn
    ⟨ray u,hu,rfl⟩ continuous_fst.continuousOn
  change y = 0 at hy
  subst y
  have hmax (v : ℝ) (hv : ray v ∈ D) : v ≤ a := hm (show ray v ∈ _ from ⟨hv,rfl⟩)
  suffices a = u from this ▸ hmax
  by_contra hne
  have hlt := (hmax u hu).lt_of_ne (Ne.symm hne)
  have hp := hu'.trans hlt
  have hd : ∀ᶠ r in 𝓝 (0:ℝ), u + r*(u*(1+u)) < a :=
    (show Continuous (fun r : ℝ => u + r*(u*(1+u))) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hlt : u + 0*(u*(1+u)) < a))
  obtain ⟨r,hr,hr',hr₀⟩ := ((transverse hc).and
    ((hd.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  change 0 < r at hr₀
  have hnu := hr _ hu
  rw [displace hu'] at hnu
  have hi : Inside D (ray u + r • normal (ray u)) := by
    rw [displace hu']
    exact left_of hc (u := a) ha hnu (by positivity) hr'
  have hi' := Collar.side_constant hc normal_cont hr hu (show ray a ∈ D from ha) hi
  rw [displace hp] at hi'
  obtain ⟨b,hb,hb'⟩ := hi'.hit (1,0) (by simp)
  have hz : ray (a+r*(a*(1+a))+b) ∈ D := by simpa [ray,Prod.mk_add_mk] using hb'
  linarith only [hb,show 0 < r*(a*(1+a)) by positivity,hmax _ hz]

theorem single (hc : PeriodicOrbit song.field D) (hu : ray u ∈ D) (hv : ray v ∈ D)
    (hu' : 0 < u) (hv' : 0 < v) : u = v :=
  le_antisymm (largest hc hv hv' u hu) (largest hc hu hu' v hv)

end Charts.ReturnOrigin
end PositiveCycles
