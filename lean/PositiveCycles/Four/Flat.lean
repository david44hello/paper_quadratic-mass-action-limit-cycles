/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Drift
import Mathlib.Tactic.Ring

/-! # Periodicity forces equality on the entire projected interval -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

open Real

namespace Band

variable {m : Form} {p : Point} {l r u : ℝ}

variable {S : Orbit} {c d : ℝ}

theorem drift_zero (h : Band m p l r) (hs : S ∈ Nest m.field p) (hi : proj S ⊆ Ioo l r)
    (hd : d ≠ 0) (hn : ∀ x ∈ proj S, 0 ≤ d*m.test c x) (hu : u ∈ proj S) :
    m.drift p c u = 0 := by
  obtain ⟨γ,P,hγ,rfl⟩ := hs.1.1
  let k := d*p.1*m.rate p (slope p)
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero hd h.off) (h.rate_ne h.mem)
  have hx (t : ℝ) := Form.half_plane hs h.off _ (mem_range_self t)
  have hz (t : ℝ) : slope (γ t) ∈ proj (range γ) := ⟨_,mem_range_self t,rfl⟩
  let E := fun t => k*m.energy p c (γ t)
  let D := fun t => k*m.denergy p c (γ t) (m.field.eval (γ t))
  have hper : Function.Periodic E P := hγ.2.1.comp (fun z => k*m.energy p c z)
  have he (t) : HasDerivAt E (D t) t :=
    (h.energy_deriv c (hγ.2.2.1 t) (mul_ne_zero_iff.mp (hx t).ne').2 (hi (hz t))).const_mul k
  have hp (t) : 0 ≤ D t := by
    unfold D k
    rw [h.energy_flow c (hx t) (hi (hz t))]
    convert mul_nonneg (mul_pos (exp_pos (-c*m.height p (γ t)))
      (h.clock_sign (hi (hz t)))).le (h.drift_product hs hi hn (hz t)) using 1
    ring
  obtain ⟨_,⟨t,rfl⟩,rfl⟩ := hu
  by_cases ha : slope (γ t) = slope p
  · rw [ha,h.drift_base]
  have hg := (mul_ne_zero_iff.mp (h.restores_g (hi (hz t)) ha).ne').2
  have h₀ := (mul_eq_zero.mp (periodic_zero hγ.1 hper he hp t)).resolve_left hk
  rw [h.energy_flow c (hx t) (hi (hz t))] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left
    (mul_ne_zero (mul_ne_zero (exp_pos _).ne' (h.rate_ne (hi (hz t)))) hg)

theorem flat_of_missing_sign (h : Band m p l r) (hs : S ∈ Nest m.field p)
    (hi : proj S ⊆ Ioo l r) (hn : ¬ BothSigns (m.test c) (proj S)) :
    ∀ x ∈ proj S, m.drift p c x = 0 := by
  by_cases hneg : ∃ x ∈ proj S, m.test c x < 0
  · have hh : ¬ ∃ x ∈ proj S, 0 < m.test c x := fun hp => hn ⟨hneg,hp⟩
    push Not at hh
    exact fun _ hx => h.drift_zero hs hi (neg_ne_zero.mpr one_ne_zero)
      (fun y hy => by simpa using hh y hy) hx
  push Not at hneg
  exact fun _ hx => h.drift_zero hs hi one_ne_zero (fun y hy => by simpa using hneg y hy) hx

end Band

end Four
end PositiveCycles
