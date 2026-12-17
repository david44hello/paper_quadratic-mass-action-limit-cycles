/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Improve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # A maximum on the compact set of equal upper increments -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

open Real

variable {T m M t b c s : ℝ} {k u v U V : ℝ → ℝ}

variable {I J i j m' n n' : ℝ} {l r : ℝ → ℝ}
  {L : Family l T I} {R : Family r T J}

theorem Coupled.finish (d : Coupled L R) (ht : T < i)
    (hi : i < I) (hj : j < J) (hij : i < j)
    (hu : L.u0 I-L.u0 i < R.u0 J-R.u0 j) : L.v0 I-L.v0 i ≤ R.v0 J-R.v0 j := by
  let box := Icc i I ×ˢ Icc j J
  let S := {p ∈ box | L.u0 p.1 - L.u0 i = R.u0 p.2 - R.u0 j}
  have hl : MapsTo Prod.fst box (Ioc T I) := fun _ h => ⟨ht.trans_le h.1.1,h.1.2⟩
  have hr : MapsTo Prod.snd box (Ioc T J) := fun _ h => ⟨ht.trans_le (hij.le.trans h.2.1),h.2.2⟩
  have hk : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have he : IsCompact S := by
    apply hk.of_isClosed_subset _ (fun _ h => h.1)
    exact hk.isClosed.isClosed_eq ((L.cu.comp continuous_fst.continuousOn hl).sub continuousOn_const)
      ((R.cu.comp continuous_snd.continuousOn hr).sub continuousOn_const)
  have hc : ContinuousOn (fun p : ℝ × ℝ => R.v0 p.2 - L.v0 p.1) S :=
    ((R.cv.comp continuous_snd.continuousOn hr).sub
      (L.cv.comp continuous_fst.continuousOn hl)).mono (fun _ h => h.1)
  have h₀ : (i,j) ∈ S := ⟨⟨left_mem_Icc.mpr hi.le,left_mem_Icc.mpr hj.le⟩,by simp⟩
  obtain ⟨⟨m,n⟩,⟨⟨hm,hn⟩,heq⟩,hmax⟩ := he.exists_isMaxOn ⟨_,h₀⟩ hc
  change m ∈ Icc i I at hm
  change n ∈ Icc j J at hn
  change L.u0 m-L.u0 i = R.u0 n-R.u0 j at heq
  have hm' := ht.trans_le hm.1
  have hn' := (ht.trans hij).trans_le hn.1
  have ha := L.mono_u.monotoneOn ⟨hm',hm.2⟩ ⟨ht.trans hi,le_rfl⟩ hm.2
  have hlt : n < J := hn.2.lt_of_ne (by intro e; rw [e] at heq; linarith)
  rcases hm.2.eq_or_lt with e|e
  · have hb : R.v0 j-L.v0 i ≤ R.v0 n-L.v0 m := hmax h₀
    have hv := R.mono_v.monotoneOn ⟨hn',hn.2⟩ ⟨hn'.trans hlt,le_rfl⟩ hn.2
    rw [e] at hb
    linarith only [hb,hv]
  obtain ⟨x,hx,y,hy,h₁,h₂⟩ := d.improve ⟨hm',e⟩ ⟨hn',hlt⟩
    (d.match_order hij ht hm hn heq)
  have hs : (x,y) ∈ S := by
    refine ⟨⟨⟨hm.1.trans hx.1.le,hx.2⟩,⟨hn.1.trans hy.1.le,hy.2⟩⟩,?_⟩
    change L.u0 x-L.u0 i = R.u0 y-R.u0 j
    linarith only [heq,h₁]
  have hh : R.v0 y-L.v0 x ≤ R.v0 n-L.v0 m := hmax hs
  linarith only [h₂,hh]

end Turns
end PositiveCycles
