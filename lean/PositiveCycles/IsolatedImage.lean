/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.SectionHit
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Isolated section zeros give isolated periodic images -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Section
open Examples LocalFlow
open scoped ContDiff
variable {f g : Field} {C D : Orbit} {γ : ℝ → Point} {x p : Point} {s r t T : ℝ}

open Metric

/-- A compact invariant set for an increasing continuous real function
contains a fixed point. No interval hypothesis on the set is needed. -/
theorem compact_fixed {K : Set ℝ} {P : ℝ → ℝ} (hk : IsCompact K) (hne : K.Nonempty)
    (hc : ContinuousOn P K) (hm : MonotoneOn P K) (hp : MapsTo P K K) :
    ∃ t ∈ K, P t = t := by
  obtain ⟨u,hu,hmin⟩ := hk.exists_isLeast hne
  have hs : IsCompact {s ∈ K | s ≤ P s} :=
    hk.of_isClosed_subset (hk.isClosed.isClosed_le continuousOn_id hc) (fun _ h => h.1)
  obtain ⟨m,⟨hm',hle⟩,hmax⟩ := hs.exists_isGreatest ⟨u,hu,hmin (hp hu)⟩
  exact ⟨m,hm',le_antisymm (hmax ⟨hp hm',hm hm' (hp hm') hle⟩) hle⟩

theorem isolated_image {d : ℝ → ℝ} {I : Set ℝ} (hc : PeriodicOrbit f C)
    (hs : s ∈ I) (ho : IsOpen I) (he : IsolatedZero d s)
    (htr : (f.eval (point x s)).2 ≠ 0)
    (hh : ∀ t ∈ I, point x t ∈ C ↔ t = s)
    (hcont : ContinuousOn (fun t => t+d t) I)
    (hmono : MonotoneOn (fun t => t+d t) I)
    (hret : ∀ t ∈ I, ∀ D, PeriodicOrbit f D → point x t ∈ D → point x (t+d t) ∈ D) :
    LimitCycle f C := by
  let P (t : ℝ) := t+d t
  have hf : P s = s := by simp [P,he.1]
  have huniq : ∀ᶠ t in 𝓝 s, P t = t → t = s := by
    filter_upwards [eventually_nhdsWithin_iff.mp he.2] with t ht h
    by_contra hn
    exact ht hn (add_eq_left.mp h)
  obtain ⟨a,ha,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ho.mem_nhds hs) huniq)
  have hPc : ContinuousAt P s := hcont.continuousAt (ho.mem_nhds hs)
  have ht : P ⁻¹' closedBall s a ∈ 𝓝 s :=
    hPc.preimage_mem_nhds (by rw [hf]; exact closedBall_mem_nhds _ ha)
  obtain ⟨b,hb,hin⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (closedBall_mem_nhds s ha) ht)
  have hsmall {t} (ht : t ∈ closedBall s b) : t ∈ I := (hsub (hin ht).1).1
  let B := point x '' (closedBall s a ∩ (ball s b)ᶜ)
  have hB : IsCompact B :=
    ((isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl).image (continuous_point x)
  have hx := (hh s hs).mpr rfl
  obtain ⟨V,hV,hcv,hits⟩ := hit_tube hc hx htr (closedBall_mem_nhds s hb)
  have hmiss : C ⊆ Bᶜ := by
    rintro _ hy ⟨t,⟨hta,htb⟩,rfl⟩
    exact htb (((hh t (hsub hta).1).mp hy).symm ▸ mem_ball_self hb)
  refine ⟨hc,V ∩ Bᶜ,hV.inter hB.isClosed.isOpen_compl,subset_inter hcv hmiss,?_⟩
  intro D hd hdV
  let K := closedBall s b ∩ (point x ⁻¹' D)
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (hd.compact.isClosed.preimage (continuous_point x))
  obtain ⟨u,hu,hu'⟩ := hits D hd (hdV.trans inter_subset_left)
  have hm : K ⊆ I := fun _ h => hsmall h.1
  have hmap : MapsTo P K K := by
    intro t htk
    have hnext : point x (P t) ∈ D := hret t (hm htk) D hd htk.2
    refine ⟨ball_subset_closedBall ?_,hnext⟩
    by_contra hbad
    exact (hdV hnext).2 ⟨P t,⟨(hin htk.1).2,hbad⟩,rfl⟩
  obtain ⟨v,hv,heq⟩ := compact_fixed hk ⟨u,hu,hu'⟩ (hcont.mono hm) (hmono.mono hm) hmap
  have hvs : v = s := (hsub (hin hv.1).1).2 heq
  subst v
  by_contra hne
  exact disjoint_left.mp (hd.disjoint hc hne) hv.2 hx

end Section
end PositiveCycles
