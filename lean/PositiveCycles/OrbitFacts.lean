/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Definitions
import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Compact periodic images, uniqueness and separation -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

variable {f : Field} {C D : Orbit} {γ η : ℝ → Point} {T : ℝ}

theorem PeriodicSolution.continuous (h : PeriodicSolution f γ T) : Continuous γ :=
  continuous_iff_continuousAt.mpr fun t => (h.2.2.1 t).continuousAt

theorem PeriodicSolution.compact (h : PeriodicSolution f γ T) : IsCompact (range γ) :=
  h.2.1.compact_of_continuous h.1.ne' h.continuous

theorem PeriodicOrbit.compact (h : PeriodicOrbit f C) : IsCompact C := by
  obtain ⟨γ, T, hγ, rfl⟩ := h
  exact hγ.compact

theorem PeriodicOrbit.nonempty (h : PeriodicOrbit f C) : C.Nonempty := by
  obtain ⟨γ, T, hγ, rfl⟩ := h
  exact range_nonempty _

theorem Field.smooth (f : Field) : ContDiff ℝ 1 f.eval := by
  unfold Field.eval Quad.eval
  fun_prop

theorem unique_compact_solution (hc : IsCompact (range γ)) (hd : IsCompact (range η))
    (hγ : ∀ t, HasDerivAt γ (f.eval (γ t)) t) (hη : ∀ t, HasDerivAt η (f.eval (η t)) t)
    {s : ℝ} (he : γ s = η s) : γ = η := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (hc.union hd)
    f.smooth.locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_univ (v := fun _ => f.eval) (s := fun _ => range γ ∪ range η)
    (fun _ => hK) (fun t => ⟨hγ t, Or.inl (mem_range_self _)⟩)
    (fun t => ⟨hη t, Or.inr (mem_range_self _)⟩) he

theorem PeriodicOrbit.regular (h : PeriodicOrbit f C) {p : Point} (hp : p ∈ C) :
    f.eval p ≠ 0 := by
  intro hz
  obtain ⟨γ, T, hγ, rfl⟩ := h
  obtain ⟨s, rfl⟩ := hp
  let η := fun _ : ℝ => γ s
  have hc : IsCompact (range η) := by simp [η]
  have hd (t : ℝ) : HasDerivAt η (f.eval (η t)) t := by
    change HasDerivAt (fun _ => γ s) (f.eval (γ s)) t
    rw [hz]
    exact hasDerivAt_const _ _
  have he := unique_compact_solution hγ.compact hc hγ.2.2.1 hd (s := s) rfl
  obtain ⟨a, b, hab⟩ := hγ.2.2.2
  exact hab ((congrFun he a).trans (congrFun he b).symm)

theorem PeriodicOrbit.rebase (h : PeriodicOrbit f C) {p : Point} (hp : p ∈ C) :
    ∃ γ : ℝ → Point, γ 0 = p ∧ range γ = C ∧ ∀ t, HasDerivAt γ (f.eval (γ t)) t := by
  obtain ⟨γ, T, hγ, rfl⟩ := h
  obtain ⟨s, rfl⟩ := hp
  refine ⟨fun t => γ (t+s), by simp, ?_, fun t => (hγ.2.2.1 (t+s)).comp_add_const t s⟩
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t+s, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t-s, by simp⟩

theorem PeriodicOrbit.disjoint (hc : PeriodicOrbit f C) (hd : PeriodicOrbit f D)
    (hne : C ≠ D) : Disjoint C D := by
  rw [Set.disjoint_left]
  intro z hz hw
  obtain ⟨γ, hγ, hC, hg⟩ := hc.rebase hz
  obtain ⟨η, hη, hD, hh⟩ := hd.rebase hw
  have he := unique_compact_solution (hC.symm ▸ hc.compact) (hD.symm ▸ hd.compact)
    hg hh (hγ.trans hη.symm)
  exact hne (hC.symm.trans ((congrArg Set.range he).trans hD))

theorem PeriodicOrbit.separate (hc : PeriodicOrbit f C) (hd : PeriodicOrbit f D)
    (hne : C ≠ D) : ∃ U V : Set Point, IsOpen U ∧ IsOpen V ∧ C ⊆ U ∧ D ⊆ V ∧ Disjoint U V :=
  normal_separation hc.compact.isClosed hd.compact.isClosed (hc.disjoint hd hne)

end PositiveCycles
