/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Identity
public import PositiveCycles.Four.Nonisolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Every cubic comparison takes both signs on a limit cycle projection -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

open Real

namespace Band

variable {m : Form} {p : Point} {l r u : ℝ}

variable {c : ℝ} {z : Point} {S : Orbit}

def zone (p : Point) (l r : ℝ) := {z : Point | 0 < p.1*z.1 ∧ slope z ∈ Ioo l r}

theorem zone_open (p : Point) (l r : ℝ) : IsOpen (zone p l r) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hx : z.1 ≠ 0 := (mul_ne_zero_iff.mp hz.1.ne').2
  have hc : ContinuousAt slope z := continuousAt_snd.div continuousAt_fst hx
  exact inter_mem ((continuousAt_const.mul continuousAt_fst) (lt_mem_nhds hz.1))
    (hc (isOpen_Ioo.mem_nhds hz.2))

theorem energy_transverse (h : Band m p l r) (ht : m.test c = fun _ => 0)
    (hz : z ∈ zone p l r) (v : Point) :
    m.denergy p c z v =
      (exp (-c*m.height p z) / (m.rate p (slope z) * z.1^2)) * cross (m.field.eval z) v := by
  have hx := (mul_ne_zero_iff.mp hz.1.ne').2
  have hr := h.rate_ne hz.2
  have ha := m.area (m.field.eval z) v hx
  rw [h.du hz.1 hz.2,h.dz hx hz.2] at ha
  have hf := h.all_flat ht _ hz.2
  unfold Form.drift at hf
  rw [Form.denergy]
  have he : exp (m.height p z) - 1 - c*m.G p (slope z) =
      -(m.F p (slope z) - exp (m.height p z)) := by linear_combination hf
  rw [he]
  field_simp at ha ⊢
  linear_combination ha

theorem transverse (h : Band m p l r) (ht : m.test c = fun _ => 0) :
    Transverse m.field (zone p l r) (m.energy p c) := by
  intro γ t v hz hd
  have hx := (mul_ne_zero_iff.mp hz.1.ne').2
  have he := h.energy_deriv c hd hx hz.2
  rw [h.energy_transverse ht hz] at he
  exact ⟨_,div_ne_zero (exp_pos _).ne' (mul_ne_zero (h.rate_ne hz.2) (pow_ne_zero _ hx)),he⟩

theorem signs (h : Band m p l r) (hs : S ∈ Nest m.field p)
    (hi : proj S ⊆ Ioo l r) (c : ℝ) : BothSigns (m.test c) (proj S) := by
  by_contra hn
  have he := h.transverse (h.test_identically_zero hs hi hn)
  exact he.impossible (zone_open p l r) hs (fun z hz =>
    ⟨Form.half_plane hs h.off _ hz,hi ⟨z,hz,rfl⟩⟩)

end Band

end Four
end PositiveCycles
