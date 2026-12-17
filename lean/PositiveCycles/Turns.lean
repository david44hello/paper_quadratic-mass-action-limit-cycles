/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Turns.Maximum

/-! # A comparison of two pairs of truncated arcs -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Turns

/-- All coefficient data are restricted to the given compact strips.
Ordering of the coefficients is used only on their overlap. -/
theorem compare {T i I j J : ℝ} {kL kR u v U V w z W Z : ℝ → ℝ}
    (hT : 0 < T) (hi : i < I) (hj : j < J) (hij : i < j)
    (hL : Positive kL T I) (hR : Positive kR T J)
    (hk : ∀ t ∈ Icc T I, t ≤ J → kR t ≤ kL t)
    (hr : AntitoneOn (fun t => kR t / t) (Icc T J))
    (li : Arc kL T i u v) (lo : Arc kL T I U V)
    (ri : Arc kR T j w z) (ro : Arc kR T J W Z)
    (hu : half U T - half u T < half W T - half w T) :
    half V T - half v T ≤ half Z T - half z T := by
  obtain ⟨L⟩ := family hL lo.length
  obtain ⟨R⟩ := family hR ro.length
  have d : Coupled L R := ⟨hT,hk,hr⟩
  obtain ⟨hli,hli'⟩ := L.agrees li hi.le
  obtain ⟨hlo,hlo'⟩ := L.agrees lo le_rfl
  obtain ⟨hri,hri'⟩ := R.agrees ri hj.le
  obtain ⟨hro,hro'⟩ := R.agrees ro le_rfl
  rw [← hlo',← hli',← hro',← hri']
  exact d.finish li.length hi hj hij (by rwa [hlo,hli,hro,hri])

end Turns
end PositiveCycles
