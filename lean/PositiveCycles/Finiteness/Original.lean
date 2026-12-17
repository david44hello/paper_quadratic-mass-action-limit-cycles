/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Unequal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # An injection from full-plane cycles into one fixed canonical system -/

@[expose] public section
noncomputable section
namespace PositiveCycles.ExactFrame
open Set Filter Topology Charts Four Plane

variable {f : Field} {p q : Point} {m : Form} {u : ℝ}

theorem axial_frame (d : Loaded m) :
    ∃ (g : Field) (l r : Point) (e : Point ≃ₜ Point), Canonical g l r ∧
      Occupied g l ∧ Occupied g r ∧ 0 < g.Q.xy ∧ Balance.atZero g ≠ Balance.atInfinity g ∧
      ∀ C : Orbit, LimitCycle m.field C → LimitCycle g (e '' C) := by
  obtain ⟨w,s⟩ := original_direction d.many d.other
  have ha : Occupied s.system (s.map 0) := (raw s).occupied d.first
  have hb : Occupied s.system (s.map e₂) := (raw s).occupied d.other
  obtain ⟨h₁,h₂⟩ := level_separation d.many d.other s
  have hf (C : Orbit) (hc : LimitCycle m.field C) : LimitCycle s.system (s.map '' C) := by
    obtain ⟨p,hp,_⟩ := (unique_focus hc.1).1
    exact ((raw s).nest (show C ∈ Nest m.field p from ⟨hc,hp⟩)).1
  rcases s.normalized with H|H
  · exact ⟨_,_,_,s.map,H,ha,hb,h₁,h₂,hf⟩
  exact ⟨_,_,_,s.map,H,hb,ha,h₁,h₂,hf⟩

theorem original_frame (hne : p ≠ q) (hp : ¬ (Nest f p).Subsingleton) (hq : Occupied f q) :
    ∃ (g : Field) (l r : Point) (e : Point ≃ₜ Point), Canonical g l r ∧
      Occupied g l ∧ Occupied g r ∧ 0 < g.Q.xy ∧ Balance.atZero g ≠ Balance.atInfinity g ∧
      ∀ C : Orbit, LimitCycle f C → LimitCycle g (e '' C) := by
  obtain ⟨L,hL⟩ := axis_change (q-p) (sub_ne_zero.mpr hne.symm)
  have h₀ := Plane.pull_pair L p hp
  obtain ⟨D,hD⟩ := hq
  have h₁ := pull_nest L p f hD
  have he : (frame L p).symm p = 0 := by rw [frame_back,sub_self,map_zero]
  have he' : (frame L p).symm q = e₂ := by rw [frame_back,← hL,LinearEquiv.symm_apply_apply]
  rw [he] at h₀
  rw [he'] at h₁
  obtain ⟨_,hc,_⟩ := Set.not_subsingleton_iff.mp h₀
  obtain ⟨m,hm⟩ := of_zeros hc.2.1 h₁.2.1
  rw [← hm] at h₀ h₁
  obtain ⟨g,l,r,e,hg,hl,hr,hmix,hlev,himg⟩ := axial_frame (m := m) ⟨h₀,_,h₁⟩
  refine ⟨g,l,r,(frame L p).symm.trans e,hg,hl,hr,hmix,hlev,?_⟩
  intro C hC
  have h := Examples.cycle_image (go_back L p f) (go_forward L p f) hC
  rw [← hm] at h
  change LimitCycle g ((fun x => e ((frame L p).symm x)) '' C)
  rw [← Set.image_image]
  exact himg _ h

end PositiveCycles.ExactFrame
