/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Trapping
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith

/-! # Uniform persistence of the trapping and trace inequalities -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

open Filter Set Topology

def energySlope (z w : Point) :=
  energyU (toLocal z).1 (toLocal z).2 * w.1 +
    energyV (toLocal z).1 (toLocal z).2 * (2*w.1-w.2)

def potentialSlope (z w : Point) :=
  (12+72*(toLocal z).1)*w.1 + 6*(2*w.1-w.2)

/-- Each boundary sign is required only at the corresponding level. -/
def StrictBounds (z w : Point) (d : ℝ) : Prop :=
  w ≠ 0 ∧ (E z = μ/32 → energySlope z w < 0) ∧
    (E z = μ/16 → 0 < energySlope z w) ∧ μ/3 < d - potentialSlope z w

theorem strict_base (z : Point) (hz : z ∈ K) :
    StrictBounds z (baseField.eval z) (baseField.trace z) := by
  have he : energySlope z (baseField.eval z) = energyRate (toLocal z).1 (toLocal z).2 := by
    rw [energySlope,(local_equations z).2,(local_equations z).1,energyRate,energy_direction]
  have hp : potentialSlope z (baseField.eval z) = correction z := by
    rw [potentialSlope,(local_equations z).2,(local_equations z).1,correction]
  rw [StrictBounds,he,hp]
  exact ⟨no_zero z hz,inner_rate _ _ hz.2.2,outer_rate _ _ hz.2.2,trace_gap hz⟩

variable {X : Type*} [TopologicalSpace X]

theorem level_persists {f g : X → ℝ} {x : X} {a : ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : f x = a → 0 < g x) :
    ∀ᶠ y in 𝓝 x, f y = a → 0 < g y := by
  by_cases hx : f x = a
  · exact (hg.continuousAt.eventually (lt_mem_nhds (h hx))).mono fun _ hy _ => hy
  · exact (hf.continuousAt.eventually (compl_singleton_mem_nhds hx)).mono
      fun _ hy h' => False.elim (hy h')

theorem strict_persists {z w : X → Point} {d : X → ℝ} {x : X}
    (hz : Continuous z) (hw : Continuous w) (hd : Continuous d)
    (h : StrictBounds (z x) (w x) (d x)) :
    ∀ᶠ y in 𝓝 x, StrictBounds (z y) (w y) (d y) := by
  have he : Continuous fun y => energySlope (z y) (w y) := by
    unfold energySlope energyU energyV toLocal
    fun_prop
  have hp : Continuous fun y => d y - potentialSlope (z y) (w y) := by
    unfold potentialSlope toLocal
    fun_prop
  have hi := level_persists (a := μ/32) (continuous_E.comp hz) he.neg
    (x := x) (fun hy => neg_pos.mpr (h.2.1 hy))
  have ho := level_persists (continuous_E.comp hz) he (x := x) h.2.2.1
  filter_upwards [hw.continuousAt.eventually (compl_singleton_mem_nhds h.1),hi,ho,
    hp.continuousAt.eventually (lt_mem_nhds h.2.2.2)] with y h₀ h₁ h₂ h₃
  exact ⟨h₀,fun hy => neg_pos.mp (h₁ hy),h₂,h₃⟩

theorem uniform_strict {v : X → Point → Point} {d : X → Point → ℝ} {x : X}
    (hv : Continuous (Function.uncurry v)) (hd : Continuous (Function.uncurry d))
    (hv₀ : ∀ z, v x z = baseField.eval z) (hd₀ : ∀ z, d x z = baseField.trace z) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ K, StrictBounds z (v y z) (d y z) := by
  apply compact_K.eventually_forall_of_forall_eventually
  intro z hz
  apply strict_persists continuous_snd hv hd
  change StrictBounds z (v x z) (d x z)
  rw [hv₀,hd₀]
  exact strict_base z hz

end PositiveCycles.Examples
