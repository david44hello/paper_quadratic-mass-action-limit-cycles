/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Original
public import PositiveCycles.Finiteness.Tops
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # From actual occupied nests to two ordered families of height graphs -/

@[expose] public section
noncomputable section
namespace PositiveCycles.GraphFrame
open Set Filter Topology Plane Cherkas Escape

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

def radius (f : Field) (a x : ℝ) := Real.sqrt (2*potential f a x)

def Matches (f : Field) (a s : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ x, 0 < a*x → 0 < s*(a-x) →
    φ (radius f a x) = primitive f a - primitive f x

def tops (f : Field) (z : Point) : Set ℝ :=
  {L | ∃ C ∈ Nest f z, IsLeast (heights f (chart f '' C)) (primitive f z.1 - L)}

open Real
open Examples (vel_fst vel_snd)
variable {T : ℝ}
theorem potential_nonneg {x : ℝ} (hf : Canonical f p q) (ha : a = p.1 ∨ a = q.1)
    (hx : 0 < a*x) : 0 ≤ potential f a x := by
  obtain ⟨hg,hs⟩ := restoring hf ha
  unfold potential
  rcases le_total a x with h|h
  · apply intervalIntegral.integral_nonneg h
    intro t ht
    rcases ht.1.eq_or_lt with rfl|hh
    · exact hg.ge
    exact (pos_of_mul_pos_right (hs t (segment_side hx (by rwa [uIcc_of_le h])) hh.ne')
      (sub_nonneg.mpr hh.le)).le
  · rw [intervalIntegral.integral_symm,neg_nonneg]
    rw [← neg_nonneg,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg h
    intro t ht
    rcases ht.2.eq_or_lt with rfl|hh
    · exact neg_nonneg.mpr hg.le
    exact neg_nonneg.mpr (neg_of_mul_pos_right
      (hs t (segment_side hx (by rwa [uIcc_of_ge h])) hh.ne) (sub_nonpos.mpr hh.le)).le

theorem focus_avoided (hf : Canonical f p q) (ha : a = p.1 ∨ a = q.1)
    {z : ℝ → Point} (hT : 0 < T) (hp : Function.Periodic z T)
    (hx : ∀ t, 0 < a*(z t).1)
    (hd : ∀ t, HasDerivAt z ((z t).2,-force f (z t).1 - damp f (z t).1*(z t).2) t)
    (hne : ∃ s t, (z s).1 ≠ (z t).1) (t : ℝ) (ht : (z t).1 = a) : (z t).2 ≠ 0 := by
  have hc := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have hk := hp.compact_of_continuous hT.ne' hc
  have hdamp : ContinuousOn (fun y : Point => damp f y.1) (range z) := by
    rintro _ ⟨s,rfl⟩
    exact ((damp_cont f (right_ne_zero_of_mul (hx s).ne')).comp
      continuous_fst.continuousAt).continuousWithinAt
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hdamp
  have hm (s : ℝ) : |damp f (z s).1| ≤ M := by
    simpa [Real.norm_eq_abs] using hM (z s) (mem_range_self _)
  have hm0 := (abs_nonneg _).trans (hm t)
  let A (s : ℝ) := exp (-(2*M)*s)*energy f a (z s)
  have ha' : Antitone A := by
    have hder (s : ℝ) : HasDerivAt A
        (exp (-(2*M)*s)*(-(2*M)*energy f a (z s) - damp f (z s).1*(z s).2^2)) s := by
      convert! (((hasDerivAt_id' s).const_mul (-(2*M))).exp).mul
        (energy_deriv (hx s) (hd s)) using 1
      simp only [Function.comp_apply]
      ring
    apply antitone_of_deriv_nonpos (fun s => (hder s).differentiableAt)
    intro s
    rw [(hder s).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    unfold energy
    linarith only [mul_nonneg hm0 (GraphFrame.potential_nonneg hf ha (hx s)),
      mul_le_mul_of_nonneg_right (abs_le.mp (hm s)).1 (sq_nonneg (z s).2)]
  intro he
  have hz : A t = 0 := by simp [A,energy,potential,ht,he]
  have hv (s : ℝ) : (z s).2 = 0 := by
    have hmem : z s ∈ z '' Icc t (t+T) := by
      rw [← uIcc_of_le (le_add_of_nonneg_right hT.le),hp.image_uIcc hT.ne' t]
      exact mem_range_self _
    obtain ⟨b,hb,heq⟩ := hmem
    have hh : energy f a (z b) ≤ 0 := nonpos_of_mul_nonpos_right
      ((ha' hb.1).trans_eq hz : A b ≤ 0) (exp_pos _)
    rw [← heq]
    unfold energy at hh
    nlinarith only [hh,GraphFrame.potential_nonneg hf ha (hx b)]
  obtain ⟨s,b,hne'⟩ := hne
  exact hne' (is_const_of_deriv_eq_zero (f := fun u => (z u).1)
    (fun r => (vel_fst (hd r)).differentiableAt)
    (fun r => (vel_fst (hd r)).deriv.trans (hv r)) s b)

theorem loop (hf : Canonical f p q) (ha : a = p.1 ∨ a = q.1)
    (hc : Circuit (damp f) (force f) a C) (hs : s = 1 ∨ s = -1) :
    Nonempty (Loop f a s C) := by
  obtain ⟨z,T,hT,hp,rfl,hside,hd,hvar⟩ := hc
  let τ := fun t : ℝ => s*t
  let X := fun t => (z t).1
  let Y := fun t => (z t).2 + primitive f (z t).1
  have hτ (t : ℝ) : HasDerivAt τ s t := by
    simpa only [mul_one] using! (hasDerivAt_id' t).const_mul s
  have he (t : ℝ) : z (τ (t + T)) = z (τ t) := by
    rcases hs with h|h
    · simp [τ,h,hp t]
    · simp only [τ,h,neg_one_mul,neg_add]
      rw [← sub_eq_add_neg,hp.sub_eq]
  have dh (t : ℝ) : HasDerivAt Y (-force f (X t)) t := by
    have h₁ := (primitive_deriv hf (right_ne_zero_of_mul (hside t).ne')).comp t
      (vel_fst (hd t))
    convert! (vel_snd (hd t)).add h₁ using 1
    simp only [X]
    ring
  have hzero := (restoring hf ha).2
  refine ⟨⟨X ∘ τ,Y ∘ τ,T,hT,hs,fun t => congrArg Prod.fst (he t),
    fun t => congrArg (fun p : Point => p.2+primitive f p.1) (he t),fun t => hside _,
    ?_,?_,?_,?_,?_,?_,fun t hn => hzero _ (hside _) hn⟩⟩
  · intro t
    convert! (vel_fst (hd (τ t))).comp t (hτ t) using 1
    simp only [Function.comp_apply,X,Y]
    ring
  · intro t
    convert! (dh (τ t)).comp t (hτ t) using 1
    simp only [Function.comp_apply]
    ring
  · intro t
    simp [point,X,Y]
  · have ho : Function.Surjective τ := fun y => ⟨s*y, by rcases hs with h|h <;> simp [τ,h]⟩
    rw [ho.range_comp,heights,← range_comp]
    rfl
  · intro t hx hh
    exact GraphFrame.focus_avoided hf ha hT hp hside hd hvar (τ t) hx
      (by change (z (τ t)).2 + primitive f (X (τ t)) = _ at hh
          rw [show X (τ t) = a from hx] at hh
          linarith)
  · intro t h
    by_contra hn
    exact (hzero _ (hside (τ t)) hn).ne' (by rw [show force f (z (τ t)).1 = 0 from h,mul_zero])

theorem both_branches (hf : Canonical f p q) (ha : a = p.1 ∨ a = q.1)
    (hc : Circuit (damp f) (force f) a C) :
    ∃ l h x z, Branch f a 1 C l h x ∧ Branch f a (-1) C l h z ∧
      IsLeast (heights f C) l ∧ IsGreatest (heights f C) h := by
  obtain ⟨g⟩ := GraphFrame.loop hf ha hc (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = -1)
  obtain ⟨G⟩ := GraphFrame.loop hf ha hc (Or.inr rfl : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1)
  obtain ⟨l,h,x,hx,hl,hh⟩ := g.full
  obtain ⟨L,H,z,hz,hL,hH⟩ := G.full
  rw [hL.unique hl,hH.unique hh] at hz
  exact ⟨l,h,x,z,hx,hz,hl,hh⟩


end PositiveCycles.GraphFrame
