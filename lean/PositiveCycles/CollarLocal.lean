/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Invariant
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Ring

/-! # Local exclusion of parallel secants by Rolle's theorem -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Collar

variable {f : Field} {C : Orbit} {γ : ℝ → Point} {T : ℝ} {N : Point → Point}

theorem projection_inj (hg : PeriodicSolution f γ T) (n : Point) {a b : ℝ}
    (hn : ∀ t ∈ Ioo a b, cross (f.eval (γ t)) n ≠ 0) :
    InjOn (fun t => cross (γ t) n) (Ioo a b) := by
  let l : Line := ⟨n.2, -n.1, 0⟩
  have he (z) : l.eval z = cross z n := by simp [l, Line.eval, Line.linear, cross]; ring
  have hd (z) : l.linear z = cross z n := by simp [l, Line.linear, cross]; ring
  have h (s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
      (hst : s < t) (hc : cross (γ s) n = cross (γ t) n) : False := by
    have hh : l.eval (γ s) = l.eval (γ t) := by rw [he, he, hc]
    obtain ⟨u, hu, hz⟩ := exists_hasDerivAt_eq_zero hst
      (l.continuous_eval.comp hg.continuous).continuousOn hh
      (fun t _ => l.derivative (hg.2.2.1 t))
    exact hn u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩ ((hd _).symm.trans hz)
  intro s hs t ht hc
  exact le_antisymm (le_of_not_gt fun hst => h t s ht hs hst hc.symm)
    (le_of_not_gt fun hst => h s t hs ht hst hc)

theorem local_sep (hg : PeriodicSolution f γ T) (hN : Continuous N) (s : ℝ)
    (hn : cross (f.eval (γ s)) (N (γ s)) ≠ 0) :
    ∃ U ∈ 𝓝 s, ∀ u ∈ U, ∀ v ∈ U, ∀ r : ℝ, r ≠ 0 → γ u + r • N (γ u) ≠ γ v := by
  have hc := hg.continuous
  have hcont : Continuous (fun x : ℝ × ℝ => cross (f.eval (γ x.1)) (N (γ x.2))) := by
    simp only [cross, Field.eval, Quad.eval]
    fun_prop
  obtain ⟨U, hu, V, hv, hsub⟩ := mem_nhds_prod_iff.mp
    (show {x : ℝ × ℝ | cross (f.eval (γ x.1)) (N (γ x.2)) ≠ 0} ∈ 𝓝 (s,s)
      from hcont.continuousAt.eventually_ne hn)
  obtain ⟨a, b, hs, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hu hv)
  refine ⟨Ioo a b, Ioo_mem_nhds hs.1 hs.2, ?_⟩
  intro u hu' v hv' r hr he
  have hneq (t) (ht : t ∈ Ioo a b) : cross (f.eval (γ t)) (N (γ u)) ≠ 0 :=
    hsub (a := (t,u)) ⟨(hab ht).1, (hab hu').2⟩
  have hsame : u = v := by
    apply projection_inj hg _ hneq hu' hv'
    change cross (γ u) (N (γ u)) = cross (γ v) (N (γ u))
    rw [← he]
    simp [cross]
    ring
  subst v
  have hz := (smul_eq_zero.mp (add_eq_left.mp he)).resolve_left hr
  exact hneq u hu' (by rw [hz]; simp [cross])

theorem translate_time (hg : PeriodicSolution f γ T) {s t : ℝ} (he : γ s = γ t) (u : ℝ) :
    γ (u+(s-t)) = γ u := by
  let η := fun r => γ (r+(s-t))
  have hr : range η = range γ := by
    ext z
    constructor
    · rintro ⟨r,rfl⟩
      exact mem_range_self _
    · rintro ⟨r,rfl⟩
      exact ⟨r-(s-t), by simp [η]⟩
  have hd (r : ℝ) : HasDerivAt η (f.eval (η r)) r :=
    (hg.2.2.1 (r+(s-t))).comp_add_const r _
  have hh : η t = γ t := by simpa [η] using he
  exact congrFun (unique_compact_solution (hr.symm ▸ hg.compact) hg.compact hd hg.2.2.1 hh) u

end Collar
end PositiveCycles
