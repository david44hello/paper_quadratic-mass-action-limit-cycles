/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Nearby
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # A strictly better lower increment for every interior match -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

open Real

variable {T m M t b c s : ℝ} {k u v U V : ℝ → ℝ}

variable {I J i j m' n n' : ℝ} {l r : ℝ → ℝ}
  {L : Family l T I} {R : Family r T J}

theorem cutoff (m : ℝ) (hm : T < m) {η : ℝ} (hη : 0 < η) (c : ℝ) :
    ∃ b ∈ Ioo T m, ∀ᶠ x in 𝓝 m, 8/c*√(x-b) < η := by
  have h : Continuous (fun t => 8/c*√(m-t)) := by fun_prop
  have hh : ∀ᶠ t in 𝓝 m, 8/c*√(m-t) < η :=
    h.continuousAt.eventually (gt_mem_nhds (by simpa using hη : 8/c*√(m-m) < η))
  obtain ⟨b,⟨hb,hb'⟩,hb''⟩ := (((hh.and (lt_mem_nhds hm)).filter_mono
    (nhdsWithin_le_nhds (s := Iio m))).and self_mem_nhdsWithin).exists
  have hc : Continuous (fun t => 8/c*√(t-b)) := by fun_prop
  exact ⟨b,⟨hb',hb''⟩,hc.continuousAt.eventually (gt_mem_nhds hb)⟩

theorem lower_increment {X : Jump l T I} {Y : Jump r T J}
    (he : X.f.u0 X.j-X.f.u0 X.i = Y.f.u0 Y.j-Y.f.u0 Y.i)
    (hs : X.S T < Y.S T) :
    X.f.v0 X.j-X.f.v0 X.i < Y.f.v0 Y.j-Y.f.v0 Y.i := by
  have hd : X.D T = Y.D T := he
  rw [Jump.S,Jump.S,hd,sub_lt_sub_iff_right] at hs
  exact (log_lt_log_iff (X.ep (left_mem_Icc.mpr X.low.le))
    (Y.ep (left_mem_Icc.mpr Y.low.le))).mp hs

theorem Coupled.improve (d : Coupled L R)
    (hm : m ∈ Ioo T I) (hn : n ∈ Ioo T J) (hlt : m < n) :
    ∃ m' ∈ Ioc m I, ∃ n' ∈ Ioc n J, L.u0 m'-L.u0 m = R.u0 n'-R.u0 n ∧
      L.v0 m'-L.v0 m < R.v0 n'-R.v0 n := by
  have hp := d.pos.trans hm.1
  obtain ⟨K,hK,hk⟩ := R.bounded
  have hρ := (one_lt_div hp).mpr hlt
  have hη : 0 < (n/m*T-T)/K := div_pos
    (sub_pos.mpr (lt_mul_of_one_lt_left d.pos hρ)) hK
  obtain ⟨b,hb,hh⟩ := cutoff _ hm.1 hη L.c
  have hb' : n/m*b < n := by
    convert mul_lt_mul_of_pos_left hb.2 (zero_lt_one.trans hρ) using 1
    exact (div_mul_cancel₀ _ hp.ne').symm
  have he : ∀ᶠ x in 𝓝 n, x/m*b < n :=
    (show Continuous (fun x => x/m*b) by fun_prop).continuousAt.eventually (gt_mem_nhds hb')
  obtain ⟨m',hx,n',hy,hx',hy',hu⟩ := matched L R hm hn hh he
  let X : Jump l T I := ⟨L,m,m',hm.1,hx.1,hx.2⟩
  let Y : Jump r T J := ⟨R,n,n',hn.1,hy.1,hy.2⟩
  have hd := div_lt_div_of_pos_right hy.1 hp
  refine ⟨m',hx,n',hy,hu,lower_increment (X := X) (Y := Y) hu ?_⟩
  refine strict_slope d hK hk (hρ.trans hd) (div_mul_cancel₀ _ hp.ne')
    hb.1.le hb.2.le hy' ?_
  exact hx'.trans (div_lt_div_of_pos_right
    (show n/m*T-T < n'/m*T-T by linarith only [mul_lt_mul_of_pos_right hd d.pos]) hK)

end Turns
end PositiveCycles
