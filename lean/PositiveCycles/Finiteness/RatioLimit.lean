/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Endpoint slopes in logarithmic coordinates -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Profiles
open Set Filter Topology Plane Cherkas Escape GraphFrame Real

variable {f : Field} {p q z : Point} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

def X (a t : ℝ) := a * exp t
def G (f : Field) (a t : ℝ) := potential f a (X a t)
def V (f : Field) (a t : ℝ) := W4 f (X a t)*(H f (X a t))^2
def D (f : Field) (a t : ℝ) := W2 f (X a t)*H f (X a t)
def U (f : Field) (a t : ℝ) := radius f a (X a t)
def slopeAt (f : Field) (a t : ℝ) := -D f a t*U f a t / V f a t

theorem derivative_order {F G f' g' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt F (f' t) t) (hg : ∀ t, HasDerivAt G (g' t) t)
    (h : ∀ᶠ t in atTop, f' t ≤ g' t) :
    ∃ C, ∀ᶠ t in atTop, F t + C ≤ G t := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  refine ⟨G T-F T,?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  have hc : Continuous (fun u => G u-F u) :=
    continuous_iff_continuousAt.mpr fun u => ((hg u).sub (hf u)).continuousAt
  have hm : MonotoneOn (fun u => G u-F u) (Icc T t) := by
    apply Turns.inc hc.continuousOn
    intro u hu
    exact ⟨_,sub_nonneg.mpr (hT u hu.1.le),(hg u).sub (hf u)⟩
  have hh := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  linarith only [hh]

theorem quotient_top {F G f' g' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, HasDerivAt F (f' t) t) (hg : ∀ t, HasDerivAt G (g' t) t)
    (hp : ∀ t, 0 < g' t) (hG : Tendsto G atTop atTop)
    (h : Tendsto (fun t => f' t/g' t) atTop (𝓝 c)) :
    Tendsto (fun t => F t/G t) atTop (𝓝 c) := by
  have hd (k t : ℝ) : HasDerivAt (fun u => k*G u) (k*g' t) t := (hg t).const_mul k
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨k,hk,hk'⟩ := exists_between ha
    have hl := (h.eventually (lt_mem_nhds hk')).mono
      fun t ht => ((lt_div_iff₀ (hp t)).mp ht).le
    obtain ⟨C,hC⟩ := derivative_order (hd k) hf hl
    have hn := (hG.const_div_atTop C).eventually
      (lt_mem_nhds (sub_neg.mpr hk))
    filter_upwards [hC,hn,hG.eventually (eventually_gt_atTop 0)] with t ht hs hp
    exact (lt_div_iff₀ hp).mpr (by linarith only [ht,(lt_div_iff₀ hp).mp hs])
  intro b hb
  obtain ⟨k,hk,hk'⟩ := exists_between hb
  have hu := (h.eventually (gt_mem_nhds hk)).mono
    fun t ht => ((div_lt_iff₀ (hp t)).mp ht).le
  obtain ⟨C,hC⟩ := derivative_order hf (hd k) hu
  have hn := (hG.const_div_atTop C).eventually (lt_mem_nhds (sub_neg.mpr hk'))
  filter_upwards [hC,hn,hG.eventually (eventually_gt_atTop 0)] with t ht hs hp
  exact (div_lt_iff₀ hp).mpr (by linarith only [ht,(lt_div_iff₀ hp).mp hs])

theorem quotient_bot {F G f' g' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, HasDerivAt F (f' t) t) (hg : ∀ t, HasDerivAt G (g' t) t)
    (hp : ∀ t, g' t < 0) (hG : Tendsto G atBot atTop)
    (h : Tendsto (fun t => f' t/g' t) atBot (𝓝 c)) :
    Tendsto (fun t => F t/G t) atBot (𝓝 c) := by
  have hd (t : ℝ) : HasDerivAt (fun u => F (-u)) (-(f' (-t))) t := by
    simpa [Function.comp_def] using (hf (-t)).comp t (hasDerivAt_id' t).neg
  have he (t : ℝ) : HasDerivAt (fun u => G (-u)) (-(g' (-t))) t := by
    simpa [Function.comp_def] using (hg (-t)).comp t (hasDerivAt_id' t).neg
  have hr := quotient_top hd he (fun t => neg_pos.mpr (hp (-t)))
    (hG.comp tendsto_neg_atTop_atBot) (c := c)
    (by simpa [Function.comp_def] using h.comp tendsto_neg_atTop_atBot)
  simpa [Function.comp_def] using hr.comp tendsto_neg_atBot_atTop

end PositiveCycles.Profiles
