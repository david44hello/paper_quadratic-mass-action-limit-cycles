/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Outer.Enlarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! # Continuous one-turn times on the entire lower section -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Outer

open Examples Turn Far

theorem of_compact_graph {f : ℝ → ℝ} {I : Set ℝ}
    (hc : IsCompact {z : Point | z.1 ∈ I ∧ z.2 = f z.1}) : ContinuousOn f I := by
  intro x hx
  rw [ContinuousWithinAt,tendsto_nhds]
  intro U ho hu
  have hs := (hc.inter_right (ho.isClosed_compl.preimage continuous_snd)).image continuous_fst
  have hn : x ∈ (Prod.fst '' ({z : Point | z.1 ∈ I ∧ z.2 = f z.1} ∩ Prod.snd ⁻¹' Uᶜ))ᶜ := by
    rintro ⟨⟨t,y⟩,⟨⟨_,he⟩,hy⟩,rfl⟩
    exact hy (he.symm ▸ hu)
  filter_upwards [(hs.isClosed.isOpen_compl.mem_nhds hn :
    _ ∈ 𝓝 x) |> mem_nhdsWithin_of_mem_nhds,self_mem_nhdsWithin] with y hy hy'
  exact Classical.byContradiction fun h => hy ⟨(y,f y),⟨⟨hy',rfl⟩,h⟩,rfl⟩

def sectionSet (h : Trap) := Icc (1/24 : ℝ) h.upper
def ray (s : ℝ) : Point := (0,s)

structure Flight (h : Trap) where
  T : ℝ
  L : Turn.Family song.field.eval omega (S h.d h.e) T
  time : ℝ → ℝ
  bound : ∀ s ∈ sectionSet h, time s ∈ Icc 0 T
  full : ∀ s ∈ sectionSet h, Turn.angle omega (L.flow (ray s)) T (time s) = 2*Real.pi
  cont : ContinuousOn time (sectionSet h)

theorem flight (h : Trap) : Nonempty (Flight h) := by
  have hc : ContinuousOn omega (S h.d h.e) :=
    fun z hz => (h.smooth z hz).continuousAt.continuousWithinAt
  have hn := h.ray (left_mem_Icc.mpr h.interval.1.le)
  obtain ⟨T,-,hturn⟩ := long_enough (f := song.field.eval) (compact_S h.d h.e) ⟨_,hn⟩ hc h.speed
  obtain ⟨L⟩ := exists_family song.field.smooth h.smooth (compact_S h.d h.e) h.inward T
  choose! time ht he using fun u (hu : u ∈ sectionSet h) => (hturn L _ (h.ray hu)).1
  refine ⟨⟨T,L,time,ht,he,of_compact_graph ?_⟩⟩
  let box := sectionSet h ×ˢ Icc 0 T
  let θ := fun z : Point => Turn.angle omega (L.flow (ray z.1)) T z.2
  have hk : IsCompact box := isCompact_Icc.prod isCompact_Icc
  let start := fun z : Point => (ray z.1,z.2)
  have hd : Continuous start := by unfold start ray; fun_prop
  have hm : MapsTo start box (S h.d h.e ×ˢ Icc 0 T) := fun _ hz => ⟨h.ray hz.1,hz.2⟩
  have hθ : ContinuousOn θ box := (L.cont.comp hd.continuousOn hm).snd
  have hgraph : IsCompact {z ∈ box | θ z = 2*Real.pi} :=
    hk.of_isClosed_subset (hk.isClosed.isClosed_eq hθ continuousOn_const) (fun _ h => h.1)
  convert hgraph using 1
  ext ⟨u,t⟩
  constructor
  · rintro ⟨hu,ht'⟩
    change t = time u at ht'
    subst t
    exact ⟨⟨hu,ht _ hu⟩,he _ hu⟩
  · rintro ⟨⟨hu,hu'⟩,he'⟩
    exact ⟨hu,(hturn L _ (h.ray hu)).2 hu' (ht _ hu) (he'.trans (he _ hu).symm)⟩

namespace Flight
variable {h : Trap} (f : Flight h) {s : ℝ}

def ret (u : ℝ) := (f.L.flow (ray u) (f.time u)).2
def disp (u : ℝ) := u - f.ret u

theorem endpoint (hs : s ∈ sectionSet h) : f.L.flow (ray s) (f.time s) = ray (f.ret s) :=
  Prod.ext (h.back f.L (hs.2.trans_lt h.interval.2) (h.ray hs) (f.bound _ hs) (f.full _ hs)).2 rfl

theorem positive (hs : s ∈ sectionSet h) : 0 < f.time s := by
  rcases (f.bound _ hs).1.eq_or_lt with he|he
  · have hh := f.full _ hs
    rw [← he,angle_zero] at hh
    linarith [Real.pi_pos]
  exact he

theorem continuous : ContinuousOn f.disp (sectionSet h) := by
  have hc : ContinuousOn (fun u => (ray u,f.time u)) (sectionSet h) :=
    (show Continuous ray by unfold ray; fun_prop).continuousOn.prodMk f.cont
  have hm : MapsTo (fun u => (ray u,f.time u)) (sectionSet h)
      (S h.d h.e ×ˢ Icc 0 f.T) := fun u hu => ⟨h.ray hu,f.bound _ hu⟩
  exact continuousOn_id.sub (f.L.cont.comp hc hm).fst.snd

theorem zero (hs : s ∈ h.hits) : f.disp s = 0 := by
  have hh := h.returns f.L hs (f.bound _ hs.1) (f.full _ hs.1)
  exact sub_eq_zero.mpr (congrArg Prod.snd hh).symm

end Flight

end Charts.Outer
end PositiveCycles
