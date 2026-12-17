/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Counts
public import PositiveCycles.InvariantBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # One nest with at least two cycles and a second occupied nest -/

@[expose] public section
noncomputable section
namespace PositiveCycles.ExactFrame
open Set Filter Topology Charts Four Plane

variable {f : Field} {p q : Point} {m : Form} {u : ℝ}

structure Loaded (m : Form) : Prop where
  many : ¬ (Nest m.field 0).Subsingleton
  other : Occupied m.field e₂

theorem distinct : (0:Point) ≠ e₂ := fun h => zero_ne_one (congrArg Prod.snd h : (0:ℝ) = 1)

namespace Loaded

variable (d : Loaded m)
include d

theorem first : Occupied m.field 0 := by
  obtain ⟨C,hc,_⟩ := Set.not_subsingleton_iff.mp d.many
  exact ⟨C,hc⟩

theorem axis : Axial m.field := axial d.first.focus_direct d.other.focus_direct

theorem stable : Weighted.Keeps m.field e₂ := by
  obtain ⟨I⟩ := normalized_isocline d.first d.other
  exact second_persists Coverage.unrestricted return_theory distinct
    (independent I) d.many d.other

theorem away_four : ¬ Weighted.NearFour m.field 0 e₂ := by
  intro hh
  obtain ⟨C,hc,s,hs⟩ := Weighted.arrange_pair d.many
  obtain ⟨t,hp,hq⟩ := ((hs _ (spin_pushes hc.1 s)).and
    ((pencil_tendsto m.field (spinFor m.field s)).eventually
      (eventually_eventually_nhds.mpr d.stable))).exists
  have near : Weighted.NearFour (turn s t m.field) 0 e₂ := by
    have hr := mem_closure_image (continuous_turn s t).continuousAt
      (show m.field ∈ closure {g | FourReal g ∧ Equilibrium g 0 ∧ Equilibrium g e₂} from hh)
    refine closure_mono ?_ hr
    rintro _ ⟨g,⟨hg,hg₀,hg₁⟩,rfl⟩
    exact ⟨turn_four s t hg,(turn_zero _ _ _ _).mpr hg₀,(turn_zero _ _ _ _).mpr hg₁⟩
  exact Weighted.exclude four_bound distinct near hp hq

theorem disc : discriminant m.field < 0 := lt_of_not_ge (fun h => d.away_four (d.axis.near h))

theorem leading : lead m.field * m.field.P.yy < 0 := by
  have hd := d.disc
  have h : 0 < lead m.field * base m.field := by
    unfold discriminant at hd
    linarith only [hd,sq_nonneg (middle m.field)]
  have he : lead m.field * m.field.P.yy * (base m.field)^2 < 0 := by
    convert mul_neg_of_pos_of_neg h d.axis.sign using 1
    ring
  exact neg_of_mul_neg_left he (sq_nonneg _)

theorem transverse : m.field.Q.yy ≠ gradient m.field * m.field.P.yy := by
  intro he
  let l : Line := ⟨gradient m.field,-1,intercept m.field⟩
  have hI : InvariantBranch.Invariant m.field l := by
    intro z hz
    have hc := combination d.axis.left d.axis.right d.axis.positive.ne' z
    rw [show intercept m.field + gradient m.field*z.1 - z.2 = 0 by
      simp only [l,Line.eval,Line.linear] at hz
      linarith only [hz], mul_zero,he] at hc
    apply mul_left_cancel₀ d.axis.normal
    simp only [l,Line.linear,Field.eval]
    linarith only [hc]
  have no := InvariantBranch.line_bound (l := l) (Or.inr (neg_ne_zero.mpr one_ne_zero)) hI
  exact d.many (fun _ ha _ hb => no ha.1 hb.1)

end Loaded

end PositiveCycles.ExactFrame
