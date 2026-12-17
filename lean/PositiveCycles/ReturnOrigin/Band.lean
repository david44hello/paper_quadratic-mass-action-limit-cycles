/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ReturnOrigin.Continuation
public import PositiveCycles.Origin.Angular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The horizontal interval between the two orbits -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.ReturnOrigin

open Examples PositiveCycles.Charts.Small

def start : ℝ := 1/10^6
theorem spos : 0 < start := by norm_num [start]
theorem initial : start ∈ starts := by norm_num [start,starts]

variable {C D : Orbit} {z : Point}

theorem radial_identity (u : ℝ) (z : Point) :
    Origin.spin (u • z) = u^2*((1-u)*Origin.linear z + u*Origin.spin z) := by
  simp only [Origin.spin,Origin.linear,Far.field,Far.P,Far.Q,cross,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  ring

theorem spin_fill (hc : C ∈ Nest song.field 0) (hz : z ∈ fill C) (hn : z ≠ 0) :
    0 < Origin.spin z := by
  rcases hz with h|h
  · exact Origin.spin_pos hc h
  obtain ⟨u,hu,hh⟩ := radial h hn
  have hp := Origin.spin_pos hc hh
  rw [radial_identity] at hp
  have hl : 0 < Origin.linear z := by
    by_cases hx : z.1 = 0
    · have hy : z.2 ≠ 0 := fun he => hn (Prod.ext hx he)
      simpa [Origin.linear,hx] using sq_pos_of_ne_zero hy
    exact Origin.linear_pos hx
  have hv := pos_of_mul_pos_right hp (sq_nonneg _)
  exact pos_of_mul_pos_right (show 0 < u * Origin.spin z by
    linarith only [hv,mul_neg_of_neg_of_pos (sub_neg.mpr hu) hl]) (zero_le_one.trans hu.le)

theorem inner_orbit : ∃ D : Orbit, PeriodicOrbit song.field D ∧ Inside D 0 ∧
    ∃ u ∈ Ioo 0 start, ray u ∈ D := by
  obtain ⟨h₁,h₂,_⟩ := sign_data
  obtain ⟨u,hu,hs,hz⟩ := isolated_between (by norm_num [starts]) (by norm_num [starts])
    (by norm_num) (mul_neg_of_neg_of_pos h₁ h₂)
  obtain ⟨D,hd,hh⟩ := periodic_at hs (sub_eq_zero.mp hz.1)
  have hp : ray u ∈ D := (hh u hs).mpr rfl
  exact ⟨D,hd,(surrounds hd hp hs.1).2,u,⟨hs.1,hu.2.trans (by norm_num [start])⟩,hp⟩

structure RingBand (b : ℝ) where
  C : Orbit
  D : Orbit
  outer : C ∈ Nest song.field 0
  upper : ray b ∈ C
  long : start < b
  inner : PeriodicOrbit song.field D
  around : Inside D 0
  low : ∃ u ∈ Ioo 0 start, ray u ∈ D

namespace RingBand

variable {b : ℝ} (g : RingBand b)
def K := band g.C g.D

theorem compact : IsCompact g.K := compact_band g.outer g.inner

theorem safe : Stable song.field.eval g.K :=
  fun {_ _ _} => stays g.outer.1.1 g.inner

theorem ne (hz : z ∈ g.K) : z ≠ 0 := fun he => hz.2 (he.symm ▸ g.around)

theorem radius (hz : z ∈ g.K) : 0 < Small.ρ z := Collar.square_pos (g.ne hz)

theorem positive (z : Point) (hz : z ∈ g.K) : 0 < speed z :=
  div_pos (spin_fill g.outer hz.1 (g.ne hz)) (g.radius hz)

theorem smooth (z : Point) (hz : z ∈ g.K) : ContDiffAt ℝ 1 speed z := by
  have ha : ContDiff ℝ 1 (fun p : Point => cross p (song.field.eval p)) := by
    unfold cross Field.eval Quad.eval; fun_prop
  have hb : ContDiff ℝ 1 Small.ρ := by unfold Small.ρ Small.R; fun_prop
  exact ha.contDiffAt.div hb.contDiffAt (g.radius hz).ne'

theorem interval {s : ℝ} (hs : s ∈ Icc start b) : ray s ∈ g.K := by
  have hp := spos.trans_le hs.1
  constructor
  · by_cases hm : ray s ∈ g.C
    · exact Or.inl hm
    exact Or.inr (left_of g.outer.1.1 g.upper hm hp.le
      (hs.2.lt_of_ne (fun he => hm (he.symm ▸ g.upper))))
  intro h
  obtain ⟨t,ht,hh⟩ := (show Inside g.D (ray s) from h).hit (1,0) (by simp)
  have he : ray (s+t) ∈ g.D := by simpa [ray,Prod.mk_add_mk] using hh
  obtain ⟨u,hu,hm⟩ := g.low
  linarith [largest g.inner hm hu.1 _ he,hu.2,hs.1]

end RingBand

end Charts.ReturnOrigin
end PositiveCycles
