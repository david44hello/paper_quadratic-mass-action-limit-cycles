/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.OrbitFacts
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A periodic logarithm on unbounded complementary components

A sufficiently small translation changes a compact nonvanishing loop
by multiplication by a loop in the slit plane. Therefore admitting a
continuous periodic logarithm is constant on each component.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Slices

variable {f : Field} {C : Orbit} {γ : ℝ → Point} {T : ℝ} {p q : Point}

def plane (z : Point) : ℂ := ⟨z.1, z.2⟩

theorem plane_injective : Function.Injective plane :=
  fun _ _ e => Prod.ext (congrArg Complex.re e) (congrArg Complex.im e)

theorem plane_continuous : Continuous plane := by
  have he : plane = fun z : Point => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I := by
    funext z
    apply Complex.ext <;> simp [plane]
  rw [he]
  fun_prop

theorem norm_le (p : Point) : ‖p‖ ≤ ‖plane p‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (Complex.abs_re_le_norm (plane p)) (Complex.abs_im_le_norm (plane p))

def LogLoop (u : ℝ → ℂ) (T : ℝ) : Prop :=
  ∃ g : ℝ → ℂ, Continuous g ∧ Function.Periodic g T ∧ ∀ t, Complex.exp (g t) = u t

theorem LogLoop.const {c : ℂ} (hc : c ≠ 0) : LogLoop (fun _ => c) T :=
  ⟨_, continuous_const, fun _ => rfl, fun _ => Complex.exp_log hc⟩

theorem LogLoop.mul {u v : ℝ → ℂ} (hu : LogLoop u T) (hv : LogLoop v T) :
    LogLoop (fun t => u t * v t) T := by
  obtain ⟨g, hg, pg, eg⟩ := hu
  obtain ⟨k, hk, pk, ek⟩ := hv
  exact ⟨fun t => g t + k t, hg.add hk, fun t => by simp only [pg t, pk t],
    fun t => by rw [Complex.exp_add, eg, ek]⟩

theorem LogLoop.close_iff {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (pu : Function.Periodic u T) (pv : Function.Periodic v T)
    (h : ∀ t, ‖v t - u t‖ < ‖u t‖) : LogLoop u T ↔ LogLoop v T := by
  have hn (t) : u t ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (h t))
  have hs (t) : v t / u t ∈ Complex.slitPlane := by
    have he : v t / u t = 1 + (v t - u t) / u t := by rw [sub_div, div_self (hn t)]; ring
    rw [he]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hn t))]
    exact h t
  have hc := (hv.div hu hn).clog hs
  have he (t) := Complex.exp_log (Complex.slitPlane_ne_zero (hs t))
  constructor
  · rintro ⟨g, hg, pg, eg⟩
    refine ⟨fun t => Complex.log (v t / u t) + g t, hc.add hg,
      fun t => by simp only [pu t, pv t, pg t], fun t => ?_⟩
    rw [Complex.exp_add, he, eg, div_mul_cancel₀ _ (hn t)]
  · rintro ⟨g, hg, pg, eg⟩
    refine ⟨fun t => g t - Complex.log (v t / u t), hg.sub hc,
      fun t => by simp only [pu t, pv t, pg t], fun t => ?_⟩
    have hvt : v t ≠ 0 := (eg t) ▸ Complex.exp_ne_zero _
    rw [Complex.exp_sub, he, eg, div_div_eq_mul_div]
    field_simp

def admits (γ : ℝ → Point) (T : ℝ) (p : Point) :=
  LogLoop (fun t => plane (γ t) - plane p) T

theorem locally (hg : PeriodicSolution f γ T) (hp : p ∉ range γ) :
    ∀ᶠ q in 𝓝 p, admits γ T p ↔ admits γ T q := by
  obtain ⟨x, hx, hmin⟩ := hg.compact.exists_isMinOn (range_nonempty _)
    (show Continuous (fun z => ‖plane z - plane p‖) from
      (plane_continuous.sub continuous_const).norm).continuousOn
  have hpos : 0 < ‖plane x - plane p‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hp (plane_injective h ▸ hx))
  have hh : Continuous (fun q => ‖plane p - plane q‖) :=
    (continuous_const.sub plane_continuous).norm
  filter_upwards [hh.continuousAt.eventually (gt_mem_nhds
    (by simpa using hpos : ‖plane p - plane p‖ < ‖plane x - plane p‖))] with q hq
  refine LogLoop.close_iff ((plane_continuous.comp hg.continuous).sub continuous_const)
    ((plane_continuous.comp hg.continuous).sub continuous_const)
    (fun t => by simp [hg.2.1 t]) (fun t => by simp [hg.2.1 t]) ?_
  intro t
  rw [sub_sub_sub_cancel_left]
  exact lt_of_lt_of_le hq (hmin (mem_range_self t))

theorem inside_of_no_log (hg : PeriodicSolution f γ T) (hp : p ∉ range γ)
    (h : ¬ admits γ T p) : Inside (range γ) p := by
  obtain ⟨R, hR⟩ := hg.compact.exists_bound_of_continuousOn plane_continuous.continuousOn
  refine ⟨hp, R, fun q hq => ?_⟩
  have hev : admits γ T p ↔ admits γ T q := by
    refine isPreconnected_connectedComponentIn.induction₂
      (fun u v => admits γ T u ↔ admits γ T v) ?_
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
      (mem_connectedComponentIn hp) hq
    exact fun _ hx => (locally hg (connectedComponentIn_subset _ _ hx)).filter_mono nhdsWithin_le_nhds
  by_contra! hlt
  have hb := hlt.trans_le (norm_le q)
  have hn : plane q ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt
    ((norm_nonneg (plane (γ 0))).trans (hR (γ 0) (mem_range_self _))) hb)
  apply h
  apply hev.mpr
  refine (LogLoop.close_iff (u := fun _ => -plane q) continuous_const
    ((plane_continuous.comp hg.continuous).sub continuous_const)
    (fun _ => rfl) (fun t => by simp [hg.2.1 t]) ?_).mp (LogLoop.const (neg_ne_zero.mpr hn))
  intro t
  simpa using (hR (γ t) (mem_range_self _)).trans_lt hb

end Slices
end PositiveCycles
