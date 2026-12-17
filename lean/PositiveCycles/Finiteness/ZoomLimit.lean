/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.ZoomScale
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Propagating the analytic flow at a limiting radius with bounded scaled images -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Magnify
open Set Filter Topology Plane Spin LocalFlow
open scoped ContDiff

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

variable {w v : Point} {γ : ℝ → Point} {t T : ℝ}

variable {r : ℝ}
theorem time_in (hf : Equilibrium f z) (d : Accumulation f z) (n : ℕ) :
    path f z (d.r n) (d.time n) = up := by
  obtain ⟨g,hg,h₀,_⟩ := d.images n
  exact scaled_return hf (d.pos n) hg h₀

theorem tendsto_input (f : Field) (z : Point) (d : Accumulation f z)
    {t : ℝ} {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => ((scaled f z (d.r n)).coeffs,up,s n))
      atTop (𝓝 ((scaled f z d.base).coeffs,up,t)) :=
  (((smooth_coeffs f z).continuous.tendsto _).comp d.r_lim).prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds hs)

theorem reach (f : Field) (z : Point) (d : Accumulation f z) :
    Ready ((scaled f z d.base).coeffs,up,d.period) := by
  let c := (scaled f z d.base).coeffs
  obtain ⟨R,hR⟩ := d.bounded
  let K := Metric.closedBall (0:Point) R
  have hk : IsCompact K := isCompact_closedBall _ _
  have inside (s) (hs : s ∈ Icc (0:ℝ) d.period) (h : Ready (c,up,s)) :
      flow (ofCoeffs c) up s ∈ K := by
    have hlim := h.1.continuousAt.tendsto.comp
      (tendsto_input f z d (s := fun _ => s) tendsto_const_nhds)
    exact hk.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun n =>
      mem_closedBall_zero_iff.mpr (hR n s hs))
  have hstep : ∃ b > (0:ℝ), ∀ s ∈ Ioc 0 b, ∀ y ∈ K, Ready (c,y,s) := by
    apply mem_nhdsGT_iff_exists_Ioc_subset.mp
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    apply hk.eventually_forall_of_forall_eventually (x₀ := (0:ℝ))
      (P := fun s x => Ready (c,x,s))
    intro x _
    have hc : Continuous (fun q : ℝ × Point => (c,q.2,q.1)) := by fun_prop
    exact (hc.tendsto (0,x)).eventually (short_time c x).eventually
  obtain ⟨b,hb,hstep⟩ := hstep
  obtain ⟨n,hn⟩ := exists_nat_gt (d.period/b)
  suffices hall : ∀ m : ℕ, ∀ s ∈ Icc (0:ℝ) d.period, s ≤ m*b → Ready (c,up,s) from
    hall n _ (right_mem_Icc.mpr d.duration.le) ((div_lt_iff₀ hb).mp hn).le
  intro m
  induction m with
  | zero =>
    intro s hs hu
    have he : s = 0 := le_antisymm (by simpa using hu) hs.1
    subst s
    exact short_time _ _
  | succ m ih =>
    intro s hs hu
    rcases le_or_gt s (m*b) with hle|hlt
    · exact ih s hs hle
    have hm : 0 ≤ (m:ℝ)*b := by positivity
    have hx : m*b ∈ Icc (0:ℝ) d.period := ⟨hm,hlt.le.trans hs.2⟩
    have hprior := ih _ hx le_rfl
    refine patch hm hlt hprior (hstep _ ⟨sub_pos.mpr hlt,?_⟩ _ (inside _ hx hprior))
    rw [Nat.cast_succ,add_mul,one_mul] at hu
    linarith only [hu]

theorem at_limit (hf : Canonical f p q) (hz : z = p ∨ z = q)
    (d : Accumulation f z) :
    ∃ γ, PeriodicSolution (scaled f z d.base) γ d.period ∧ γ 0 = up := by
  have h := reach f z d
  have he : path f z d.base d.period = up := by
    have hl := h.1.continuousAt.tendsto.comp (tendsto_input f z d d.t_lim)
    exact tendsto_nhds_unique hl (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (time_in (fixed hf hz) d n).symm))
  obtain ⟨γ,hγ⟩ := h.2.self_of_nhds
  have he' : γ d.period = up := hγ.value.symm.trans he
  have hn : (scaled f z d.base).eval up ≠ 0 := by
    intro hz'
    exact transversality hf hz d.base (by rw [hz']; simp [cross])
  obtain ⟨η,hη,h₀,_⟩ := Examples.Turn.repeat_segment d.duration
    ((Arc.positive d.duration.le).mp hγ) he' hn
  exact ⟨η,hη,h₀⟩

end PositiveCycles.Magnify
