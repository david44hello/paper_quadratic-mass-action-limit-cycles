/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ReturnOrigin.First
public import PositiveCycles.ReturnOrigin.Slope
import Mathlib.Tactic.NormNum

/-! # Excluding additional origin cycles by their return slopes

The argument selects the first zero of a continuous displacement,
starting at a point where it is positive. The local analytic return
also covers a zero at the right endpoint. Nonisolation there would
force earlier zeros. Thus a multiplier sign restricted to isolated
images suffices.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts
open ReturnOrigin

theorem ReturnOrigin.Trip.isolated {b : ℝ} {g : RingBand b} (f : Trip g)
    {u : ℝ} (hu : u ∈ Ioc start b) (hp : ∀ v ∈ Ico start u, 0 < f.disp v)
    {D : Orbit} (hd : PeriodicOrbit song.field D) (hx : ray u ∈ D) :
    LimitCycle song.field D := by
  by_contra hn
  have hc : Continuous ray := by unfold ray; fun_prop
  have hh := (hc.tendsto u).eventually (Far.open_orbit hd hn hx)
  obtain ⟨v,⟨E,hE,he⟩,hv⟩ := ((hh.filter_mono nhdsWithin_le_nhds).and
    (Ico_mem_nhdsLT hu.1)).exists
  exact (hp v hv).ne' (f.zero ⟨hv.1,hv.2.le.trans hu.2⟩ hE he)

theorem song_origin_of_multiplier
    (hm : ∀ {γ : ℝ → Point} {T : ℝ}, PeriodicSolution song.field γ T →
      range γ ∈ Nest song.field 0 → ¬ Origin.HasHit (range γ) →
      0 < logMultiplier song.field γ T)
    {C : Orbit} (hc : C ∈ Nest song.field 0) :
    ∃ x ∈ Ioo (0 : ℝ) (2/10^6), (x,0) ∈ C := by
  by_contra hn
  obtain ⟨b,hb,hx⟩ := Origin.horizontal hc.2.2
  have hl : start < b := by
    apply lt_of_lt_of_le (show start < 2/10^6 by norm_num [start])
    exact le_of_not_gt fun h => hn ⟨b,⟨hb,h⟩,hx⟩
  obtain ⟨D,hd,hi,hlo⟩ := inner_orbit
  let g : RingBand b := ⟨C,D,hc,hx,hl,hd,hi,hlo⟩
  obtain ⟨f⟩ := trip g
  obtain ⟨u,hu,hz,hp⟩ := f.earliest
  obtain ⟨γ,hγ,h₀⟩ := f.loop (Ioc_subset_Icc_self hu) hz
  have hD : PeriodicOrbit song.field (range γ) := ⟨γ,_,hγ,rfl⟩
  have hh : ray u ∈ range γ := ⟨0,h₀⟩
  have hs := surrounds hD hh (spos.trans hu.1)
  have hsign := hm hγ ⟨f.isolated hu hp hD hh,hs⟩ (f.misses hu hz hD hh)
  obtain ⟨F,he,heq,hder⟩ := f.local_slope hu hz hγ h₀
  have hup := Slices.up_of_pos hder he (sub_pos.mpr (Real.one_lt_exp_iff.mpr hsign))
  obtain ⟨v,hv,hv',hiv⟩ := (hup.1.and (heq.and (Ico_mem_nhdsLT hu.1))).exists
  exact (hp v hiv).not_gt (hv' ▸ hv)

end Charts
end PositiveCycles
