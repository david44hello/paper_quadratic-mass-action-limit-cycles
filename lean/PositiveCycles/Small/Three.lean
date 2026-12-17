/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Small.Cycles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Three distinct images and their positive vertical section hits -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Small

open Real

theorem vertical_hit {C : Orbit} {s : ℝ} (hs : s ∈ starts)
    (hc : PeriodicOrbit song.field C) (hx : (s,0) ∈ C) :
    ∃ y ∈ Ioo (0:ℝ) (1/1000), (0,y) ∈ C := by
  obtain ⟨γ,h⟩ := segment hs
  have ht := (hit hs).1
  have he := (hit_iff hs h ht).mp (hit hs)
  obtain ⟨u,hu,ha⟩ := intermediate_value_Ioo ht.1.le
    ((angle_cont hs h).mono (Icc_subset_Icc_right ht.2.le))
    (show π/2 ∈ Ioo (θ γ 0) (θ γ (time s)) by
      rw [angle_start,he]
      exact ⟨half_pos pi_pos,by linarith [pi_pos]⟩)
  have hu' : u ∈ Icc (0:ℝ) 8 := ⟨hu.1.le,(hu.2.trans ht.2).le⟩
  obtain ⟨hx',hy⟩ := polar hs h hu'
  rw [ha,cos_pi_div_two,mul_zero] at hx'
  rw [ha,sin_pi_div_two,mul_one] at hy
  have hb := confinement hs h hu' hu'.2
  have hp := positive hs hb
  have hl : sqrt (ρ (γ u)) < 1/1000 := by
    have hh := sqrt_lt_sqrt hp.le (hb.2.trans_lt (small hs))
    rw [sqrt_sq (by norm_num : (0:ℝ) ≤ 1/10^5)] at hh
    exact hh.trans (by norm_num)
  refine ⟨_,⟨sqrt_pos.mpr hp,hl⟩,?_⟩
  have hz : path s u ∈ C := Section.flow_mem hc hx u
  rw [follows h hu',show γ u = (0,sqrt (ρ (γ u))) from Prod.ext hx' hy] at hz
  exact hz

theorem zeros :
    ∃ v : Fin 3 → ℝ, Function.Injective v ∧
      ∀ i, v i ∈ starts ∧ IsolatedZero displacement (v i) := by
  obtain ⟨ha,hb,hc,hd⟩ := sign_data
  obtain ⟨x,hx,hsx,hzx⟩ := isolated_between (by norm_num [starts]) (by norm_num [starts])
    (by norm_num) (mul_neg_of_neg_of_pos ha hb)
  obtain ⟨y,hy,hsy,hzy⟩ := isolated_between (by norm_num [starts]) (by norm_num [starts])
    (by norm_num) (mul_neg_of_pos_of_neg hb hc)
  obtain ⟨z,hz,hsz,hzz⟩ := isolated_between (by norm_num [starts]) (by norm_num [starts])
    (by norm_num) (mul_neg_of_neg_of_pos hc hd)
  have hxy := hx.2.trans hy.1
  have hyz := hy.2.trans hz.1
  have hxz := hxy.trans hyz
  refine ⟨![x,y,z],?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [hxy.ne,hxy.ne',hyz.ne,hyz.ne',hxz.ne,hxz.ne'] at hij ⊢
  · intro i
    fin_cases i
    · exact ⟨hsx,hzx⟩
    · exact ⟨hsy,hzy⟩
    · exact ⟨hsz,hzz⟩

end Charts.Small
end PositiveCycles
