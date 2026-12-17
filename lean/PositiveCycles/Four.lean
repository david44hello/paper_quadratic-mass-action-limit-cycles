/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Four.Curve
public import PositiveCycles.Four.Both

/-! # The unrestricted four-equilibrium bound from the Liénard comparison -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Four

theorem normalized_of_comparison (h : Lienard.Comparison) : Normalized := by
  intro m p q hp hq hpq _ hv S hs T ht
  obtain ⟨V,hv⟩ := hv
  obtain ⟨l,r,hb,hi,hj⟩ := common_band hs ht hv hp hq hpq
  obtain ⟨l',r',hb',hk,_⟩ := common_band hv hv hs hq hp hpq.symm
  have hsigns : m.TwoIntervals (proj S) (proj V) :=
    ⟨proj_connected hs hp,proj_connected hv hq,Form.separated hs hv hp hq hpq,
      fun c => ⟨hb.signs hs hi c,hb'.signs hv hk c⟩⟩
  exact hb.unique h hsigns hs ht hi hj

end Four

/-- The two additional equilibria determine a normalization axis. Both
occupied nests then supply the sign changes needed in the comparison. -/
theorem four_bound_of_comparison (h : Lienard.Comparison) : FourBound :=
  Four.normalize (Four.normalized_of_comparison h)

end PositiveCycles
