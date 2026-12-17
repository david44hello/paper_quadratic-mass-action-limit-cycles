/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ReturnOrigin.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A continuous return time for trajectories between two periodic images -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.ReturnOrigin

open Examples Turn
open PositiveCycles.Charts.Small

variable {f : Point → Point} {ω : Point → ℝ} {S : Set Point} {T : ℝ}

theorem enough (hS : IsCompact S) (hne : S.Nonempty) (ho : ContinuousOn ω S)
    (hp : ∀ z ∈ S, 0 < ω z) :
    ∃ T ≥ (8:ℝ), ∀ L : Turn.Family f ω S T, ∀ z ∈ S,
      (∃ t ∈ Icc 0 T, angle ω (L.flow z) T t = 2*Real.pi) ∧
        InjOn (angle ω (L.flow z) T) (Icc 0 T) := by
  obtain ⟨w,hw,hm⟩ := hS.exists_isMinOn hne ho
  let T := 2*Real.pi/ω w + 8
  have hω := hp w hw
  have hT : 8 ≤ T := le_add_of_nonneg_left (div_pos (by positivity) hω).le
  have ht : 0 < T := by linarith
  refine ⟨T,hT,fun L z hz => ?_⟩
  have hd := (L.segment z hz).angle_deriv ho (L.stays z hz)
  have hc : ContinuousOn (angle ω (L.flow z) T) (Icc 0 T) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hder (t : ℝ) (ht : t ∈ interior (Icc 0 T)) : ω w ≤ deriv (angle ω (L.flow z) T) t := by
    rw [(hd t (interior_subset ht)).deriv]
    exact hm (L.stays z hz (interior_subset ht))
  have hu := strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) T) hc (fun t ht => hω.trans_le (hder t ht))
  have hl := (convex_Icc (0:ℝ) T).mul_sub_le_image_sub_of_le_deriv hc
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) hder
    0 (left_mem_Icc.mpr ht.le) T (right_mem_Icc.mpr ht.le) ht.le
  have he : 2*Real.pi ≤ ω w*T := by
    unfold T
    rw [mul_add,mul_div_cancel₀ _ hω.ne']
    linarith
  rw [angle_zero,sub_zero,sub_zero] at hl
  refine ⟨intermediate_value_Icc ht.le hc ?_,hu.injOn⟩
  rw [angle_zero]
  exact ⟨by positivity,he.trans hl⟩

variable {b : ℝ}

structure Trip (g : RingBand b) where
  T : ℝ
  long : 8 ≤ T
  L : Turn.Family song.field.eval speed g.K T
  time : ℝ → ℝ
  bound : ∀ s ∈ Icc start b, time s ∈ Icc 0 T
  full : ∀ s ∈ Icc start b, Turn.angle speed (L.flow (ray s)) T (time s) = 2*Real.pi
  unique : ∀ s ∈ Icc start b, InjOn (Turn.angle speed (L.flow (ray s)) T) (Icc 0 T)
  cont : ContinuousOn time (Icc start b)

theorem trip (g : RingBand b) : Nonempty (Trip g) := by
  have hc : ContinuousOn speed g.K :=
    fun z hz => (g.smooth z hz).continuousAt.continuousWithinAt
  have hn := g.interval (left_mem_Icc.mpr g.long.le)
  obtain ⟨T,htT,hturn⟩ := enough (f := song.field.eval) g.compact ⟨_,hn⟩ hc g.positive
  obtain ⟨L⟩ := family song.field.smooth g.smooth g.compact g.safe T
  choose! time ht he using fun u (hu : u ∈ Icc start b) => (hturn L _ (g.interval hu)).1
  refine ⟨⟨T,htT,L,time,ht,he,fun u hu => (hturn L _ (g.interval hu)).2,
    Outer.of_compact_graph ?_⟩⟩
  let box := Icc start b ×ˢ Icc 0 T
  let angleAt := fun z : Point => Turn.angle speed (L.flow (ray z.1)) T z.2
  have hk : IsCompact box := isCompact_Icc.prod isCompact_Icc
  let F := fun z : Point => (ray z.1,z.2)
  have hd : Continuous F := by unfold F ray; fun_prop
  have hm : MapsTo F box (g.K ×ˢ Icc 0 T) := fun _ hz => ⟨g.interval hz.1,hz.2⟩
  have hθ : ContinuousOn angleAt box := (L.cont.comp hd.continuousOn hm).snd
  have hgraph : IsCompact {z ∈ box | angleAt z = 2*Real.pi} :=
    hk.of_isClosed_subset (hk.isClosed.isClosed_eq hθ continuousOn_const) (fun _ h => h.1)
  convert hgraph using 1
  ext ⟨u,t⟩
  constructor
  · rintro ⟨hu,ht'⟩
    change t = time u at ht'
    subst t
    exact ⟨⟨hu,ht _ hu⟩,he _ hu⟩
  · rintro ⟨⟨hu,hu'⟩,he'⟩
    exact ⟨hu,(hturn L _ (g.interval hu)).2 hu' (ht _ hu) (he'.trans (he _ hu).symm)⟩

end Charts.ReturnOrigin
end PositiveCycles
