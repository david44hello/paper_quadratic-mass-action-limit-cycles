/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Geometry
public import PositiveCycles.OrbitFacts
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Strict positivity along a periodic solution under weak inward face signs -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

open Real

/-- A scalar inequality on the open interval controls even the last point. -/
theorem exponential_bound {u v : ℝ → ℝ} {x y L : ℝ} (hxy : x ≤ y)
    (hd : ∀ t, HasDerivAt u (v t) t) (h : ∀ t ∈ Ioo x y, 0 ≤ v t + L*u t) :
    u x * exp (L*x) ≤ u y * exp (L*y) := by
  let w (t : ℝ) := u t * exp (L*t)
  have hw (t) : HasDerivAt w ((v t + L*u t) * exp (L*t)) t := by
    convert (hd t).mul (((hasDerivAt_id' t).const_mul L).exp) using 1
    ring
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y) hc.continuousOn
    (fun t _ => (hw t).hasDerivWithinAt)
    (fun t ht => mul_nonneg (h t (by rwa [interior_Icc] at ht)) (exp_pos _).le)
  exact hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy

theorem stays_positive {u v r : ℝ → ℝ} {x y : ℝ} (hx : 0 < u x) (hxy : x ≤ y)
    (hd : ∀ t, HasDerivAt u (v t) t) (hr : Continuous r)
    (hh : ∀ t ∈ Ioo x y, 0 < u t ∧ r t * u t ≤ v t) : 0 < u y := by
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := x) (b := y)).exists_bound_of_continuousOn hr.continuousOn
  have h : ∀ t ∈ Ioo x y, 0 ≤ v t + L*u t := by
    intro t ht
    have he : -L ≤ r t := (abs_le.mp (by simpa using hL t (Ioo_subset_Icc_self ht))).1
    linarith [(hh t ht).2, mul_le_mul_of_nonneg_right he (hh t ht).1.le]
  exact pos_of_mul_pos_left ((mul_pos hx (exp_pos _)).trans_le
    (exponential_bound hxy hd h)) (exp_pos _).le

variable {f : Field} {γ : ℝ → Point} {T : ℝ}

theorem positive_on_segment (hf : Faces f) (hg : PeriodicSolution f γ T)
    {x y : ℝ} (hx : Positive (γ x)) (hxy : x ≤ y) : Positive (γ y) := by
  have hc := hg.continuous
  have hopen : IsOpen {t | Positive (γ t)} :=
    (isOpen_lt continuous_const hc.fst).inter (isOpen_lt continuous_const hc.snd)
  by_contra hn
  obtain ⟨z, ⟨hz, hnz⟩, hmin⟩ :=
    (isCompact_Icc.inter_right hopen.isClosed_compl).exists_isLeast
      (show (Icc x y ∩ {t | Positive (γ t)}ᶜ).Nonempty from ⟨y, right_mem_Icc.mpr hxy, hn⟩)
  have hpos (t) (ht : t ∈ Ioo x z) : Positive (γ t) := by
    by_contra h
    exact ht.2.not_ge (hmin ⟨⟨ht.1.le, ht.2.le.trans hz.2⟩, h⟩)
  apply hnz
  constructor
  · let r := fun t => f.P.x + f.P.xx*(γ t).1 + f.P.xy*(γ t).2
    refine stays_positive (u := fun t => (γ t).1) (v := fun t => f.P.eval (γ t))
      (r := r) hx.1 hz.1
      (fun t => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hg.2.2.1 t))
      (by unfold r; fun_prop) ?_
    intro t ht
    refine ⟨(hpos t ht).1, ?_⟩
    have hb := hf.1 _ (hpos t ht).2.le
    simp only [r, Quad.eval] at hb ⊢
    linarith
  · let r := fun t => f.Q.y + f.Q.xy*(γ t).1 + f.Q.yy*(γ t).2
    refine stays_positive (u := fun t => (γ t).2) (v := fun t => f.Q.eval (γ t))
      (r := r) hx.2 hz.1
      (fun t => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hg.2.2.1 t))
      (by unfold r; fun_prop) ?_
    intro t ht
    refine ⟨(hpos t ht).2, ?_⟩
    have hb := hf.2 _ (hpos t ht).1.le
    simp only [r, Quad.eval] at hb ⊢
    linarith

theorem positive_forward (hf : Faces f) (hg : PeriodicSolution f γ T)
    {x : ℝ} (hx : Positive (γ x)) : ∀ y, Positive (γ y) := by
  intro y
  obtain ⟨n, hn⟩ := exists_nat_gt ((x-y)/T)
  have ht : x ≤ y + n*T := by linarith [(div_lt_iff₀ hg.1).mp hn]
  rw [← hg.2.1.nat_mul n y]
  exact positive_on_segment hf hg hx ht

/-- A single point in the open quadrant suffices. -/
theorem positive_orbit {C : Orbit} (hf : Faces f) (ho : PeriodicOrbit f C)
    {p : Point} (hp : p ∈ C) (hpos : Positive p) : ∀ z ∈ C, Positive z := by
  obtain ⟨γ, T, hg, rfl⟩ := ho
  obtain ⟨t, rfl⟩ := hp
  rintro _ ⟨s, rfl⟩
  exact positive_forward hf hg hpos s

theorem positive_of_inside {C : Orbit} (hf : Faces f) (hc : LimitCycle f C)
    {p : Point} (hp : Inside C p) (hpos : Positive p) : PositiveCycle f C := by
  obtain ⟨t, ht, h⟩ := hp.hit (1,0) (by simp)
  refine ⟨hc, positive_orbit hf hc.1 h ?_⟩
  simpa [Positive] using And.intro (add_pos_of_pos_of_nonneg hpos.1 ht) hpos.2

end PositiveCycles
