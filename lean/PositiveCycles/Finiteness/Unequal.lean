/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Nudge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The two levels are distinct for the unperturbed chart -/

@[expose] public section
noncomputable section
namespace PositiveCycles.ExactFrame
open Set Filter Topology Charts Four Plane

variable {f : Field} {p q : Point} {m : Form} {u : ℝ}

theorem exact_top (s : Raw m u) :
    Balance.atInfinity s.system =
      (linearFactor m u)^2 / ((1-m.J u/K m u)*(-squareFactor m u)) := by
  rw [Balance.atInfinity,s.xy,s.yy,s.xx,mul_pow]
  rw [show (1-m.J u/K m u)*(-((scaleX m u)^2*squareFactor m u)) =
    (scaleX m u)^2*((1-m.J u/K m u)*(-squareFactor m u)) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 s.scale_ne)

theorem unchanged {t : ℝ} (s : Raw m u) (v : Raw (nudge m t) u) :
    Balance.atZero s.system = Balance.atZero v.system ∧
    Balance.atInfinity s.system = Balance.atInfinity v.system := by
  constructor
  · rw [Balance.atZero,Balance.atZero,s.yy,v.yy]
    rfl
  · rw [exact_top s,exact_top v]
    rfl

theorem separated_regular (hf : Cherkas.Regular f p q)
    (hp : Occupied f p) (hq : Occupied f q) : Balance.atZero f ≠ Balance.atInfinity f := by
  obtain ⟨C,hC⟩ := hp
  obtain ⟨D,hD⟩ := hq
  obtain ⟨_,_,_,_,ha,hb⟩ := Cherkas.both_branches hf (Or.inl rfl) (Cherkas.circuit hf.1 hC)
  obtain ⟨_,_,_,_,hc,hd⟩ := Cherkas.both_branches hf (Or.inr rfl) (Cherkas.circuit hf.1 hD)
  have o := Cherkas.oval ha hb
  have r := Cherkas.oval hc hd
  apply Balance.endpoints_ne hf
  intro c
  obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := Balance.changes hf (Or.inl rfl) o c
  obtain ⟨⟨z,hz,hz'⟩,w,hw,hw'⟩ := Balance.changes hf (Or.inr rfl) r c
  have hl := hf.1.ordered.1.le
  have hr := hf.1.ordered.2.le
  exact ⟨⟨⟨x,neg_of_mul_pos_right hx hl,hx'⟩,y,neg_of_mul_pos_right hy hl,hy'⟩,
    ⟨z,pos_of_mul_pos_right hz hr,hz'⟩,w,pos_of_mul_pos_right hw hr,hw'⟩


theorem separated_strong (d : Loaded m) (s : Selected m u)
    (hp : m.field.trace 0 ≠ 0) (hq : m.field.trace e₂ ≠ 0) :
    Balance.atZero s.system ≠ Balance.atInfinity s.system := by
  have h₁ : s.system.trace (s.map 0) ≠ 0 := ((raw s).trace 0).trans_ne hp
  have h₂ : s.system.trace (s.map e₂) ≠ 0 := ((raw s).trace e₂).trans_ne hq
  have ha : Occupied s.system (s.map 0) := (raw s).occupied d.first
  have hb : Occupied s.system (s.map e₂) := (raw s).occupied d.other
  have ht : 0 < s.system.Q.xy := raw_mixed d (raw s)
  rcases s.normalized with H | H
  · exact separated_regular ⟨H,ht,h₁,h₂⟩ ha hb
  exact separated_regular ⟨H,ht,h₂,h₁⟩ hb ha

theorem level_separation (hp : ¬ (Nest m.field 0).Subsingleton)
    (hq : Occupied m.field e₂) (s : Selected m u) :
    0 < s.system.Q.xy ∧ Balance.atZero s.system ≠ Balance.atInfinity s.system := by
  let d : Loaded m := ⟨hp,hq⟩
  refine ⟨raw_mixed d (raw s),?_⟩
  obtain ⟨t,dt,h₁,h₂⟩ := d.shift
  let v : Selected (nudge m t) u :=
    ⟨dt.axis,dt.disc,dt.leading,s.root,s.radial,s.simple,s.transverse,
      dt.first.focus_direct,dt.other.focus_direct⟩
  have he := unchanged (raw s) (raw v)
  exact fun hh => separated_strong dt v h₁ h₂ (he.1.symm.trans (hh.trans he.2))

end PositiveCycles.ExactFrame
