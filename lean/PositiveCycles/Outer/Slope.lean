/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Outer.Flight
public import PositiveCycles.TimeCorrection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

/-! # Derivative of the return displacement at any closed turn -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Outer

open Examples Far LocalFlow Real
open scoped ContDiff

def track (z : Point) := flow song.field (ray z.1) z.2

theorem normal_speed {s : ℝ} (hs : s ∈ Ioo (1/24:ℝ) 1) :
    (song.field.eval (ray s)).1 < 0 := by
  rw [ray,field]
  simp only [P]
  linarith only [mul_neg_of_pos_of_neg (show 0 < s by linarith [hs.1]) (sub_neg.mpr hs.2)]

namespace Flight
variable {h : Trap} (f : Flight h) {s : ℝ} {γ : ℝ → Point}

theorem stop (hs : s ∈ sectionSet h) :
    Turn.Segment song.field.eval (ray s) (f.time s) (f.L.flow (ray s)) := by
  have hg := f.L.segment _ (h.ray hs)
  exact ⟨hg.1,fun t ht => hg.2 t (Icc_subset_Icc_right (f.bound s hs).2 ht)⟩

theorem terminal (hs : s ∈ sectionSet h) : track (s,f.time s) = ray (f.ret s) :=
  ((Arc.positive (f.positive hs).le).mpr (f.stop hs)).value.trans (f.endpoint hs)

theorem loop (hs : s ∈ Ioo (1/24) h.upper) (hz : f.disp s = 0) :
    ∃ γ, PeriodicSolution song.field γ (f.time s) ∧ γ 0 = ray s ∧
      range γ ⊆ S h.d h.e := by
  have hi : s ∈ sectionSet h := Ioo_subset_Icc_self hs
  have he : f.L.flow (ray s) (f.time s) = ray s :=
    (f.endpoint hi).trans (congrArg ray (sub_eq_zero.mp hz).symm)
  have hn : song.field.eval (ray s) ≠ 0 :=
    fun e => (normal_speed ⟨hs.1,hs.2.trans h.interval.2⟩).ne (congrArg Prod.fst e)
  obtain ⟨η,hη,h₀,hr⟩ := Turn.repeat_segment (f.positive hi) (f.stop hi) he hn
  exact ⟨η,hη,h₀,hr.trans ((f.stop hi).stays (compact_S _ _) h.inward (h.ray hi)).image_subset⟩

theorem smooth_track (hγ : PeriodicSolution song.field γ (f.time s)) (h₀ : γ 0 = ray s) :
    ContDiffAt ℝ ω track (s,f.time s) := by
  let k := fun q : Point => (song.field.coeffs,ray q.1,q.2)
  have hc : ContDiff ℝ ω k := by unfold k ray; fun_prop
  have hd := (propagated hγ _ hγ.1.le).1
  rw [h₀] at hd
  exact hd.comp (s,f.time s) (f := k) hc.contDiffAt

theorem end_deriv (hγ : PeriodicSolution song.field γ (f.time s)) (h₀ : γ 0 = ray s) :
    HasDerivAt (fun t => track (s,t)) (song.field.eval (ray s)) (f.time s) := by
  have he : γ (f.time s) = ray s := by simpa only [zero_add,h₀] using hγ.2.1 0
  have hh : (fun t => track (s,t)) = γ := by
    funext t
    change flow song.field (ray s) t = _
    rw [← h₀,reference hγ]
  rw [hh]
  simpa only [he] using hγ.2.2.1 (f.time s)

theorem smooth_time (hs : s ∈ Ioo (1/24) h.upper)
    (hγ : PeriodicSolution song.field γ (f.time s)) (h₀ : γ 0 = ray s) :
    ContDiffAt ℝ ω f.time s := by
  have hn := (normal_speed (s := s) ⟨hs.1,hs.2.trans h.interval.2⟩).ne
  obtain ⟨τ,_,hsmooth,_,hu⟩ := Section.implicit_time (f.smooth_track hγ h₀).fst
    (vel_fst (f.end_deriv hγ h₀)) hn
  have hh : ContinuousAt (fun y => (y,f.time y)) s :=
    continuousAt_id.prodMk (f.cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
  apply hsmooth.congr_of_eventuallyEq
  filter_upwards [hh.eventually hu,Icc_mem_nhds hs.1 hs.2] with t ht hm
  exact (ht.mp (by rw [f.terminal hm,f.terminal (Ioo_subset_Icc_self hs)]; rfl)).symm

theorem slope (hs : s ∈ Ioo (1/24) h.upper)
    (hγ : PeriodicSolution song.field γ (f.time s)) (h₀ : γ 0 = ray s) :
    HasDerivAt f.disp (1-exp (logMultiplier song.field γ (f.time s))) s := by
  let A := fderiv ℝ track (s,f.time s)
  have hd : HasFDerivAt track A (s,f.time s) :=
    ((f.smooth_track hγ h₀).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨w,he,hw⟩ := terminal_section hγ (Section.Timing.canonical hγ) (0,1)
  rw [h₀] at he hw
  have h₁ : A (1,0) = w := by
    have ha := ((hasDerivAt_id' (0:ℝ)).const_add s).prodMk (hasDerivAt_const 0 (f.time s))
    have hb : HasDerivAt (fun t => track (s+t,f.time s)) (A (1,0)) 0 :=
      hd.comp_hasDerivAt_of_eq (0:ℝ) ha (by simp)
    apply hb.unique
    simpa [SectionPoint,ray,track,Prod.mk_add_mk] using hw
  have h₂ : A (0,1) = song.field.eval (ray s) := by
    have hh : HasDerivAt (fun t => track (s,t)) (A (0,1)) (f.time s) :=
      hd.comp_hasDerivAt_of_eq (f.time s)
        ((hasDerivAt_const (f.time s) s).prodMk (hasDerivAt_id' (f.time s))) rfl
    exact hh.unique (f.end_deriv hγ h₀)
  let b := deriv f.time s
  have hb : HasDerivAt f.time b s :=
    ((f.smooth_time hs hγ h₀).differentiableAt (by simp)).hasDerivAt
  have hj : HasDerivAt (fun t => track (t,f.time t)) (A (1,b)) s :=
    hd.comp_hasDerivAt_of_eq s ((hasDerivAt_id' s).prodMk hb) rfl
  let k := (A (1,b)).2
  have hk : HasDerivAt f.ret k s := by
    apply (vel_snd hj).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
    exact (congrArg Prod.snd (f.terminal ht)).symm
  have hf : HasDerivAt (fun t => track (t,f.time t)) (0,k) s := by
    apply ((hasDerivAt_const s (0:ℝ)).prodMk hk).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
    exact f.terminal ht
  have hl := hf.unique hj
  rw [show ((1,b) : Point) = (1,0) + b • ((0,1) : Point) by simp,
    map_add,map_smul,h₁,h₂] at hl
  have hh := congrArg (cross (song.field.eval (ray s))) hl
  have heq : k = exp (logMultiplier song.field γ (f.time s)) := by
    apply mul_right_cancel₀ (normal_speed (s := s) ⟨hs.1,hs.2.trans h.interval.2⟩).ne
    simp only [cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hh he
    linarith only [hh,he]
  rw [← heq]
  exact (hasDerivAt_id' s).sub hk

end Flight

end Charts.Outer
end PositiveCycles
