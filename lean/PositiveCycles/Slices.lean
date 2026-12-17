/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ChordGap
import Mathlib.Tactic.Linarith

/-! # A transverse cut has an interior chord with opposite crossings -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Slices

variable {f : Field} {C : Orbit} {γ : ℝ → Point} {T : ℝ} {p q : Point}

theorem signs (hc : PeriodicOrbit f C) (hp : Inside C p) {l : Line}
    (hl : l.proper) (hpos : 0 < l.eval p) (hneg : ∃ z ∈ C, l.eval z ≤ 0)
    (ht : ∀ z ∈ C, l.eval z = 0 → l.linear (f.eval z) ≠ 0) :
    (∃ x ∈ C ∩ {z | l.eval z = 0}, l.linear (f.eval x) < 0) ∧
      ∃ y ∈ C ∩ {z | l.eval z = 0}, 0 < l.linear (f.eval y) := by
  obtain ⟨γ, T, hg, rfl⟩ := hc
  have hd : l.dir ≠ 0 := by
    intro he
    have hh : l.b = 0 ∧ l.a = 0 := by simpa [Line.dir, Prod.ext_iff] using he
    exact hl.elim (fun h => h hh.2) (fun h => h hh.1)
  obtain ⟨s, _, ⟨t, he⟩⟩ := hp.hit l.dir hd
  have hpos' : 0 < l.eval (γ t) := by rw [he, l.eval_step, l.linear_dir, mul_zero, add_zero]; exact hpos
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := hneg
  have hu := l.continuous_eval.comp hg.continuous
  obtain ⟨x, hx⟩ := intermediate_value_univ r t hu (show (0 : ℝ) ∈ Icc _ _ from ⟨hr, hpos'.le⟩)
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ :=
    both_signs hu (hg.2.1.comp l.eval) hg.1 hx
      (fun u => l.derivative (hg.2.2.1 u)) (fun u => ht (γ u) (mem_range_self _))
  exact ⟨⟨_, ⟨mem_range_self a, ha⟩, ha'⟩, _, ⟨mem_range_self b, hb⟩, hb'⟩

end Slices

/-- A proof of the entire transverse-cut property for the orbit definition
used here. Neither simplicity of a parametrization nor a Jordan theorem is required. -/
theorem jordan_slices : JordanSlices := by
  intro f C p l hc hp hl hpos hneg ht
  have hk := hc.1.compact.inter_right (isClosed_eq l.continuous_eval (continuous_const (y := 0)))
  obtain ⟨hm, hp'⟩ := Slices.signs hc.1 hp hl hpos hneg ht
  have ha : Continuous (Slices.axis l) := by unfold Slices.axis; fun_prop
  have hb : Continuous (fun z => l.linear (f.eval z)) := by unfold Line.linear Field.eval Quad.eval; fun_prop
  obtain ⟨σ, x, y, hσ, ⟨hx, hx'⟩, ⟨hy, hy'⟩, h₁, h₂, hxy, hz'⟩ :=
    Slices.gap hk ha hb (fun _ ha _ hb => Slices.axis_inj hl ha.2 hb.2)
      (fun z hz => ht z hz.1 hz.2) hm hp'
  have h := Slices.chord_inside hc.1 hl hσ hx hx' hy' hxy (fun z hz he => hz' z ⟨hz, he⟩)
  rcases hσ with rfl | rfl
  · refine ⟨y, hy, x, hx, hy', hx', by simpa using h₂, by simpa using h₁, ?_⟩
    intro t ht
    have he := h (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rwa [sub_sub_cancel, add_comm] at he
  · exact ⟨x, hx, y, hy, hx', hy', by simpa using h₁, by simpa using h₂, h⟩

end PositiveCycles
