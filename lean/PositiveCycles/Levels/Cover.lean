/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Levels.Window
public import PositiveCycles.Levels.Last
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A negative point cannot cross the focus without covering it -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Levels

open Cherkas Balance

variable {f : Field} {p q : Point} {a c x y : ℝ}

theorem middle_of_ne (hc : c ∈ Set.uIcc (atZero f) (atInfinity f))
    (h₀ : c ≠ atZero f) (h₁ : c ≠ atInfinity f) : Middle f c := by
  rw [mem_uIcc] at hc
  rcases hc with h|h
  · exact mem_uIoo_of_lt (h.1.lt_of_ne h₀.symm) (h.2.lt_of_ne h₁)
  · exact mem_uIoo_of_gt (h.1.lt_of_ne h₁.symm) (h.2.lt_of_ne h₀)

theorem straddle (hf : Regular f p q) (hs : OccupiedSides f) (ha : a ≠ 0)
    (ho : Outward f a) (hc : c ∈ Set.uIcc (atZero f) (atInfinity f))
    (hx : 0 < a*x) (hl : a*x < a*a) (hx' : P f c x < 0)
    (hy : 0 < a*y) (hr : a*a < a*y) (hy' : P f c y < 0) : P f c a < 0 := by
  have hp := mul_self_pos.mpr ha
  by_cases h₀ : c = atZero f
  · subst c
    exact inward hf hs a hp hy hr hy'
  by_cases h₁ : c = atInfinity f
  · subst c
    exact ho hx hp hl hx'
  obtain ⟨w⟩ := window hf hs ha (middle_of_ne hc h₀ h₁)
  obtain ⟨hxl,hxr⟩ := (w.negative_iff hx).mp hx'
  obtain ⟨hyl,hyr⟩ := (w.negative_iff hy).mp hy'
  rw [w.negative_iff hp]
  rcases ha.lt_or_gt with h|h
  · have hu : a < x := lt_of_not_ge fun he => hl.not_ge (mul_le_mul_of_nonpos_left he h.le)
    have hv : y < a := lt_of_not_ge fun he => hr.not_ge (mul_le_mul_of_nonpos_left he h.le)
    exact ⟨hyl.trans hv,hu.trans hxr⟩
  · exact ⟨hxl.trans (lt_of_mul_lt_mul_left hl h.le),(lt_of_mul_lt_mul_left hr h.le).trans hyr⟩

def witness (f : Field) (a : ℝ) (U : Set ℝ) : Set ℝ :=
  {c | ∃ x ∈ U, 0 < a*x ∧ P f c x < 0}

theorem witness_open (f : Field) (a : ℝ) (U : Set ℝ) : IsOpen (witness f a U) := by
  rw [isOpen_iff_mem_nhds]
  rintro c ⟨x,hx,hs,hn⟩
  have hh : Continuous (fun b => P f b x) := by unfold P level; fun_prop
  exact mem_of_superset (hh.continuousAt.preimage_mem_nhds (gt_mem_nhds hn))
    (fun _ h => ⟨x,hx,hs,h⟩)

theorem focus_neg (hf : Regular f p q) (hs : OccupiedSides f)
    (ha : a = p.1 ∨ a = q.1) (ho : Outward f a) (d : ℝ) : P f d a < 0 := by
  have hn := focus_ne hf.1 ha
  have hp := mul_self_pos.mpr hn
  have take := sample hs (span_ne hf hs) hn
  let U := {x | a*x < a*a}
  let V := {x | a*a < a*x}
  by_contra! h
  have hm (c : ℝ) : 0 ≤ P f c a := h.trans_eq (focus_eq hf ha d c)
  have ne (c x : ℝ) (hx : P f c x < 0) : a*x ≠ a*a := by
    intro he
    rw [mul_left_cancel₀ hn he] at hx
    exact hx.not_ge (hm c)
  have hu : (Set.uIcc (atZero f) (atInfinity f) ∩ witness f a U).Nonempty := by
    obtain ⟨x,hx,he⟩ := take (atZero f)
    have ht := (ne _ _ he).lt_or_gt.resolve_right fun ht =>
      (inward hf hs a hp hx ht he).not_ge (hm _)
    exact ⟨_,left_mem_uIcc,x,ht,hx,he⟩
  have hv : (Set.uIcc (atZero f) (atInfinity f) ∩ witness f a V).Nonempty := by
    obtain ⟨x,hx,he⟩ := take (atInfinity f)
    have ht := (ne _ _ he).lt_or_gt.resolve_left fun ht => (ho hx hp ht he).not_ge (hm _)
    exact ⟨_,right_mem_uIcc,x,ht,hx,he⟩
  have cover : Set.uIcc (atZero f) (atInfinity f) ⊆ witness f a U ∪ witness f a V := by
    intro c _
    obtain ⟨x,hx,he⟩ := take c
    exact (ne _ _ he).lt_or_gt.imp (fun hl => ⟨x,hl,hx,he⟩) (fun hr => ⟨x,hr,hx,he⟩)
  obtain ⟨c,hc,⟨x,hl,hx,hx'⟩,y,hr,hy,hy'⟩ := isPreconnected_uIcc _ _
    (witness_open f a U) (witness_open f a V) cover hu hv
  exact (straddle hf hs hn ho hc hx hl hx' hy hr hy').not_ge (hm c)

end Levels
end PositiveCycles
