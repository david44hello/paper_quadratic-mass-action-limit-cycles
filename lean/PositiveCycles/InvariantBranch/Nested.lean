/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Passage
import Mathlib.Tactic.Linarith

/-! # The outer arc comparison rules out two nested pairs of branches -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Comparison Lienard

variable {C β l h r s t u v : ℝ} {L R W : Wing C} {x z : ℝ → ℝ}
variable {m n b σ : ℝ} {y w : ℝ → ℝ}
variable {B T : ℝ} {X Y Z : ℝ → ℝ}
variable {i j I J : ℝ} {d : Junction L R β u T}

namespace Passage
variable (hij : Passage d i j)
include hij

theorem left_max : L.A i ≤ L.A L.M := (d.left.lift (Ioc_subset_Icc_self hij.left)).2

theorem right_max : R.A j ≤ R.A R.M := (d.right.lift (Ioc_subset_Icc_self hij.right)).2

theorem overlap : ∀ t ∈ Icc T (L.A i), t ≤ R.A j → d.right.k t ≤ d.left.k t :=
  fun _ ht h => d.k_le ht.1 (ht.2.trans hij.left_max) (h.trans hij.right_max)

/-- Under the opposite order of turns, the right speed is bounded by
the left over the entire common interval, including the cut and the tip. -/
theorem bounded (hx : Motion L i σ x) (hz : Motion R j σ z)
    (he : x 0 = z 0) (h : R.A j ≤ L.A i) (ht : t ∈ Icc 0 (R.A j)) :
    z (d.right.inv t) ≤ x (d.left.inv t) := by
  rcases le_total t T with hab|hab
  · exact hij.speed_le hx hz he ⟨ht.1,hab⟩
  have hL := d.left.branch hx hij.left.1.le d.first.1.le hij.beforeL
  have hR := d.right.branch hz hij.right.1.le d.first.1.le hij.beforeR
  obtain ⟨s⟩ := Turns.strip (d.left.positive_on d.first.1 hij.left_max) hij.beforeL
  exact Turns.wing_le hR hL h (fun _ hr => hij.overlap _ ⟨hr.1,hr.2.trans h⟩ hr.2)
    s le_rfl ⟨hab,ht.2⟩

end Passage

namespace Turn
variable (p : Turn L l h x m) (q : Turn R l h z n)
include p q

theorem contained (hh : Passage d (x m) (z n)) (hle : R.A (z n) ≤ L.A (x m))
    (ht : t ∈ Ioo l h) : R.A (z t) ≤ L.A (x t) := by
  rcases le_or_gt (R.A (z t)) 0 with he|he
  · exact he.trans (d.facing.toBend.left_pos (p.leg.inside _ ht)).le
  have ht' := Ioo_subset_Icc_self ht
  have hz := q.leg.maps ht'
  have hr : z t ∈ Icc u R.M := ⟨(d.past hz he).le,hz.2⟩
  have ha : R.A (z t) ∈ Icc 0 (R.A (z n)) :=
    ⟨he.le,d.right.strict.monotoneOn hr (Ioc_subset_Icc_self hh.right) (q.max ht')⟩
  have h₁ := hh.bounded p.motionU q.motionU (p.sameU q) hle ha
  have h₂ := hh.bounded p.motionV q.motionV (p.sameV q) hle ha
  rw [d.right.undo hr] at h₁ h₂
  have h₃ := d.left.inverse_le (Ioc_subset_Icc_self hh.left)
    (show R.A (z t) ∈ Icc 0 (L.A (x m)) from ⟨he.le,ha.2.trans hle⟩)
  have h₄ := d.left.apply (show R.A (z t) ∈ Icc 0 (L.A L.M) from
    ⟨he.le,ha.2.trans (hle.trans hh.left_max)⟩)
  have hband := (q.band_speed ht' ⟨hz.1,q.max ht'⟩).mp le_rfl
  have hle := (p.band_speed ht' h₃).mpr (by
    rw [h₄]
    exact ⟨(neg_le_neg h₂).trans hband.1,hband.2.trans h₁⟩)
  exact h₄.symm.trans_le (d.left.strict.monotoneOn
    ⟨h₃.1,h₃.2.trans hh.left.2⟩ (p.leg.maps ht') hle)

theorem farther (hh : Passage d (x m) (z n)) : L.A (x m) < R.A (z n) := by
  by_contra! hbad
  let F := fun t => L.G (x t) - R.G (z t)
  have hc : ContinuousOn F (Icc l h) :=
    (L.cG.comp p.leg.cont p.leg.maps).sub (R.cG.comp q.leg.cont q.leg.maps)
  have hm : AntitoneOn F (Icc l h) := by
    refine Turns.dec hc ?_
    intro t ht
    refine ⟨_,?_,(p.leg.change _ ht).sub (q.leg.change _ ht)⟩
    linarith only [contained p q hh hbad ht]
  obtain ⟨y,hy,_,hg⟩ := d.facing.toBend.meeting p.leg q.leg
  have he := hm (left_mem_Icc.mpr p.leg.length.le) (Ioo_subset_Icc_self hy) hy.1.le
  simp only [F,p.leg.start,q.leg.start,L.atG,R.atG,sub_self,sub_nonpos] at he
  exact hg.not_ge he

end Turn

theorem Criterion.exclusion {a c : ℝ} (f : Criterion L R β)
    (hx : Layers L l h a c x X) (hz : Layers R l h a c z Z) : False := by
  obtain ⟨u,T,d,t,ht,hl,hr⟩ := f.cut hx.inner hz.inner
  obtain ⟨m,p⟩ := hx.inner.turning
  obtain ⟨n,q⟩ := hz.inner.turning
  obtain ⟨M,P⟩ := hx.outer.turning
  obtain ⟨N,Q⟩ := hz.outer.turning
  have h₁ := d.reaches p q ht hl hr
  have hm := hx.extent p P
  have hn := hz.extent q Q
  have h₂ := h₁.larger P.extent Q.extent hm hn
  obtain ⟨hL,hR⟩ := h₁.rise P.extent Q.extent hm hn
  have hT := d.first.1
  have hu := h₁.upper_gap (hx.spreadU p P) (hz.spreadU q Q) (p.sameU q) (P.sameU Q)
  have hv := h₁.lower_gap (hx.spreadV p P) (hz.spreadV q Q) (p.sameV q) (P.sameV Q)
  apply hv.not_ge
  exact Turns.compare hT hL hR (Turn.farther p q h₁)
    (d.left.positive_on hT h₂.left_max) (d.right.positive_on hT h₂.right_max)
    h₂.overlap (d.decreasing.mono (Icc_subset_Icc_right h₂.right_max))
    (d.left.arc p h₁.left.1.le hT.le h₁.beforeL)
    (d.left.arc P h₂.left.1.le hT.le h₂.beforeL)
    (d.right.arc q h₁.right.1.le hT.le h₁.beforeR)
    (d.right.arc Q h₂.right.1.le hT.le h₂.beforeR) hu

end InvariantBranch
end PositiveCycles
