/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.OrbitFacts
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

/-! # Continuation inside a compact trapping region -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

namespace Turn

open Set Filter Topology Metric

def Inward (f : Point → Point) (S : Set Point) : Prop :=
  ∀ γ : ℝ → Point, γ 0 ∈ S → HasDerivAt γ (f (γ 0)) 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ S

def Segment (f : Point → Point) (x : Point) (T : ℝ) (γ : ℝ → Point) : Prop :=
  γ 0 = x ∧ ∀ t ∈ Icc (0:ℝ) T, HasDerivAt γ (f (γ t)) t

variable {f : Point → Point} {S : Set Point} {γ η : ℝ → Point} {T U : ℝ} {x : Point}

theorem Segment.cont (h : Segment f x T γ) : ContinuousOn γ (Icc 0 T) :=
  fun t ht => (h.2 t ht).continuousAt.continuousWithinAt

theorem Segment.stays (h : Segment f x T γ) (hs : IsCompact S) (hi : Inward f S) (hx : x ∈ S) :
    MapsTo γ (Icc 0 T) S := by
  have hc : IsClosed (γ ⁻¹' S ∩ Icc 0 T) := by
    rw [inter_comm]
    exact h.cont.preimage_isClosed_of_isClosed isClosed_Icc hs.isClosed
  apply hc.Icc_subset_of_forall_mem_nhdsWithin (show 0 ∈ γ ⁻¹' S by simpa [h.1])
  rintro t ⟨ht,ht'⟩
  have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ (s+t) ∈ S := by
    apply hi (fun s => γ (s+t)) (by simpa using (show γ t ∈ S from ht))
    apply HasDerivAt.comp_add_const
    rw [zero_add]
    exact h.2 _ (Ico_subset_Icc_self ht')
  have htend : Tendsto (fun s => s-t) (𝓝[>] t) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · have hh : Tendsto (fun s : ℝ => s-t) (𝓝 t) (𝓝 (t-t)) :=
        (continuous_id.sub continuous_const).tendsto t
      rw [sub_self] at hh
      exact hh.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr hs
  filter_upwards [htend.eventually he] with s hs
  simpa using hs

theorem short (hf : ContDiff ℝ 1 f) (hs : IsCompact S) :
    ∃ b > (0:ℝ), ∀ x ∈ S, ∃ γ, Segment f x b γ := by
  have he : ∀ᶠ b in 𝓝 (0:ℝ), ∀ x ∈ S, ∃ γ, Segment f x b γ := by
    apply hs.eventually_forall_of_forall_eventually
    intro x _
    obtain ⟨r,hr,ε,hε,h⟩ :=
      (hf.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    have h₁ : ∀ᶠ z : ℝ × Point in 𝓝 (0,x), z.1 < ε :=
      (continuous_fst.tendsto (0,x)).eventually (gt_mem_nhds hε)
    have h₂ : ∀ᶠ z : ℝ × Point in 𝓝 (0,x), z.2 ∈ closedBall x r :=
      (continuous_snd.tendsto (0,x)).eventually (closedBall_mem_nhds x hr)
    filter_upwards [h₁,h₂] with z hz hy
    obtain ⟨γ,hγ,hd⟩ := h z.2 hy
    exact ⟨γ,hγ,fun t ht => hd t ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  exact (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists

theorem glue (hT : 0 ≤ T) (hU : 0 ≤ U) (hg : Segment f x T γ)
    (hh : Segment f (γ T) U η) : ∃ α, Segment f x (T+U) α := by
  let α := fun s => if s ≤ T then γ s else η (s-T)
  refine ⟨α,by simp [α,hT,hg.1],fun t ht => ?_⟩
  rcases lt_trichotomy t T with h|rfl|h
  · have he : α =ᶠ[𝓝 t] γ := by
      filter_upwards [gt_mem_nhds h] with u hu
      exact ite_eq_left hu.le
    rw [he.eq_of_nhds]
    exact (hg.2 t ⟨ht.1,h.le⟩).congr_of_eventuallyEq he
  · have hd₁ := hg.2 t (right_mem_Icc.mpr hT)
    have hd₂ := HasDerivAt.comp_sub_const t t (show HasDerivAt η (f (γ t)) (t-t) by
      rw [sub_self]
      exact hh.1 ▸ hh.2 0 (left_mem_Icc.mpr hU))
    have hl : HasDerivWithinAt α (f (γ t)) (Iic t) t :=
      hd₁.hasDerivWithinAt.congr_of_mem (fun _ hu => ite_eq_left hu) le_rfl
    have hr : HasDerivWithinAt α (f (γ t)) (Ici t) t := by
      apply hd₂.hasDerivWithinAt.congr_of_mem _ le_rfl
      intro u hu
      rcases (show t ≤ u from hu).eq_or_lt with rfl|h
      · simp [α,hh.1]
      · exact ite_eq_right h.not_ge
    have hd := hl.union hr
    rw [Iic_union_Ici,hasDerivWithinAt_univ] at hd
    simpa only [show α t = γ t from ite_eq_left le_rfl] using hd
  · have he : α =ᶠ[𝓝 t] (fun s => η (s-T)) := by
      filter_upwards [lt_mem_nhds h] with u hu
      exact ite_eq_right hu.not_ge
    rw [he.eq_of_nhds]
    exact ((hh.2 (t-T) ⟨by linarith,by linarith [ht.2]⟩).comp_sub_const t T).congr_of_eventuallyEq he

theorem exists_segment (hf : ContDiff ℝ 1 f) (hs : IsCompact S) (hi : Inward f S)
    (hx : x ∈ S) (T : ℝ) : ∃ γ, Segment f x T γ := by
  obtain ⟨b,hb,hstep⟩ := short hf hs
  have hall (n : ℕ) : ∃ γ, Segment f x (n*b) γ := by
    induction n with
    | zero =>
      obtain ⟨γ,hγ⟩ := hstep x hx
      rw [Nat.cast_zero,zero_mul]
      exact ⟨γ,hγ.1,fun t ht => hγ.2 t (Icc_subset_Icc_right hb.le ht)⟩
    | succ n ih =>
      obtain ⟨γ,hγ⟩ := ih
      have hp : 0 ≤ (n:ℝ)*b := by positivity
      obtain ⟨η,hη⟩ := hstep _ (hγ.stays hs hi hx (right_mem_Icc.mpr hp))
      rw [Nat.cast_succ,add_mul,one_mul]
      exact glue hp hb.le hγ hη
  obtain ⟨n,hn⟩ := exists_nat_gt (T/b)
  obtain ⟨γ,hγ⟩ := hall n
  exact ⟨γ,hγ.1,fun t ht => hγ.2 t (Icc_subset_Icc_right ((div_lt_iff₀ hb).mp hn).le ht)⟩

end Turn

end PositiveCycles.Examples
