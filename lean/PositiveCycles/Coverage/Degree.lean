/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coprime.Periodic
public import PositiveCycles.Examples.Realization
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Periodic images for fields of arbitrary degree

These definitions use the complete vector field. In particular
the mass-action sum includes the terms of degree three. Isolation
is preserved by changing speed on an open half-plane.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

namespace Degree

open Examples

def Periodic (F : Point → Point) (C : Orbit) : Prop :=
  ∃ (γ : ℝ → Point) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
    (∀ t, HasDerivAt γ (F (γ t)) t) ∧ (∃ s t, γ s ≠ γ t) ∧ range γ = C

def Isolated (F : Point → Point) (C : Orbit) : Prop :=
  Periodic F C ∧ ∃ U : Orbit, IsOpen U ∧ C ⊆ U ∧
    ∀ D, Periodic F D → D ⊆ U → D = C

def Around (F : Point → Point) (C : Orbit) (p : Point) : Prop :=
  Isolated F C ∧ (∀ z ∈ C, Positive z) ∧ F p = 0 ∧ Inside C p ∧
    ∀ z, F z = 0 → Inside C z → z = p

def Split (F : Point → Point) : Prop :=
  ∃ (p q : Point) (C : Fin 3 → Orbit) (D : Orbit),
    p ≠ q ∧ Positive p ∧ Positive q ∧ Function.Injective C ∧
    (∀ i, C i ≠ D) ∧ (∀ i, Around F (C i) p) ∧ Around F D q

def multiplied (f : Field) (z : Point) := z.1 • f.eval z

def action (N : Network) (z : Point) := (N.map (fun a => contribution a z)).sum

def Three (N : Network) := ∀ a ∈ N, 0 < a.rate ∧ a.i + a.j ≤ 3

private theorem quadratic (f : Field) (C : Orbit) : Periodic f.eval C ↔ PeriodicOrbit f C := by
  constructor
  · rintro ⟨γ,T,ht,hp,hd,hn,he⟩
    exact ⟨γ,T,⟨ht,hp,hd,hn⟩,he⟩
  · rintro ⟨γ,T,⟨ht,hp,hd,hn⟩,he⟩
    exact ⟨γ,T,ht,hp,hd,hn,he⟩

theorem as_quadratic (f : Field) (C : Orbit) :
    Isolated f.eval C ↔ LimitCycle f C := by
  simp only [Isolated,LimitCycle,quadratic]

private theorem transfer {F G : Point → Point} {C : Orbit} {w : Point → ℝ}
    (h : Periodic F C) (hc : ContinuousOn w C)
    (hp : ∀ z ∈ C, 0 < w z) (he : ∀ z ∈ C, G z = w z • F z) :
    Periodic G C := by
  obtain ⟨γ,T,ht,per,hd,hn,rfl⟩ := h
  have hγ : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hw := hc.comp_continuous hγ (fun t => mem_range_self t)
  obtain ⟨P,hP,e,he'⟩ := Cherkas.time_change ht hw (fun t => hp _ (mem_range_self t))
    (per.comp w)
  refine ⟨γ ∘ e,P,hP,?_,?_,?_,?_⟩
  · intro t
    simp only [Function.comp_apply,(he' t).1,per _]
  · intro t
    rw [Function.comp_apply,he _ (mem_range_self _)]
    exact (hd (e t)).scomp t (he' t).2
  · obtain ⟨s,t,hst⟩ := hn
    exact ⟨e.symm s,e.symm t,by simpa using hst⟩
  · rw [range_comp,e.surjective.range_eq,image_univ]

private theorem speed (f : Field) {C : Orbit} (hp : ∀ z ∈ C, 0 < z.1) :
    Periodic (multiplied f) C ↔ Periodic f.eval C := by
  constructor
  · intro h
    apply transfer (w := fun z => z.1⁻¹) h
      (continuous_fst.continuousOn.inv₀ (fun z hz => (hp z hz).ne'))
      (fun z hz => inv_pos.mpr (hp z hz))
    intro z hz
    rw [multiplied,inv_smul_smul₀ (hp z hz).ne']
  · exact fun h => transfer (w := Prod.fst) h continuous_fst.continuousOn hp (fun _ _ => rfl)

private theorem restrict {F G : Point → Point} {C : Orbit} (hp : ∀ z ∈ C, 0 < z.1)
    (he : ∀ D : Orbit, (∀ z ∈ D, 0 < z.1) → (Periodic F D ↔ Periodic G D))
    (h : Isolated F C) : Isolated G C := by
  obtain ⟨hc,U,hu,hsub,hiso⟩ := h
  refine ⟨(he C hp).mp hc,U ∩ {z : Point | 0 < z.1},
    hu.inter (isOpen_lt continuous_const continuous_fst),fun z hz => ⟨hsub hz,hp z hz⟩,?_⟩
  intro D hd hD
  exact hiso D ((he D (fun _ hz => (hD hz).2)).mpr hd) (fun _ hz => (hD hz).1)

theorem preserve (f : Field) {C : Orbit} (hp : ∀ z ∈ C, Positive z) :
    Isolated (multiplied f) C ↔ LimitCycle f C := by
  have hx : ∀ z ∈ C, 0 < z.1 := fun z hz => (hp z hz).1
  rw [← as_quadratic]
  exact ⟨restrict hx (fun _ => speed f),restrict hx (fun _ h => (speed f h).symm)⟩

end Degree

end Coverage
end PositiveCycles
