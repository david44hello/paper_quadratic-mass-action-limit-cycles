/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Outer.Slope
public import PositiveCycles.Local.Uniqueness
public import PositiveCycles.Examples.Weight
import PositiveCycles.Lienard.Weight
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A sufficient sign condition for uniqueness at the second focus -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Outer

open Examples Far Real

def area (z : Point) : Prop :=
  1/24 < z.2 ∧ 1/24 + z.1/30 < z.2 ∧ 1 + z.1 < 25*z.2 ∧ z ≠ center

def Certificate (H : Point → ℝ) : Prop :=
  (∀ u ∈ Ioo (1/24:ℝ) 1, 0 < H (ray u)) ∧
  ∀ (γ : ℝ → Point) (t : ℝ), area (γ t) → HasDerivAt γ (song.field.eval (γ t)) t →
    ∃ d, HasDerivAt (H ∘ γ) d t ∧ 22/25 * song.field.trace (γ t) * H (γ t) < d

variable {γ : ℝ → Point} {T s : ℝ} {H : Point → ℝ}

theorem permitted (hγ : PeriodicSolution song.field γ T)
    (h₀ : γ 0 = ray s) (hs : s ∈ Ioo (1/24:ℝ) 1) (t : ℝ) : area (γ t) := by
  have hc : PeriodicOrbit song.field (range γ) := ⟨γ,T,hγ,rfl⟩
  have hn : (nullcline song).eval (γ 0) < 0 := by
    rw [h₀]
    simp only [nullcline,Line.eval,Line.linear,ray]
    have hm : 24 < song.M := by norm_num [song]
    have hh := mul_lt_mul_of_pos_left hs.1 (by linarith : 0 < song.M)
    change 1*0 + -song.M*s + 1 < 0
    linarith
  have hl (u : ℝ) : 1+(γ u).1 < song.M*(γ u).2 := by
    have hh : (nullcline song).eval (γ u) < 0 :=
      lt_of_not_ge fun he => hn.not_gt (same_side song_family hc (mem_range_self u)
        (mem_range_self 0) (he.lt_of_ne (misses_line song_family hc _ (mem_range_self u)).symm))
    simp only [nullcline,Line.eval,Line.linear,song] at hh ⊢
    linarith
  have ht (u : ℝ) : 1/24+(γ u).1/30 < (γ u).2 := by
    have hp : 0 < Origin.inclined.eval (γ 0) := by
      rw [h₀]
      simp only [Origin.inclined,Line.eval,Line.linear,ray]; linarith [hs.1]
    suffices 0 < Origin.inclined.eval (γ u) by
      simp only [Origin.inclined,Line.eval,Line.linear] at this; linarith
    by_contra! hh
    have h := Origin.inclined.continuous_eval.comp hγ.continuous
    obtain ⟨v,hv⟩ := intermediate_value_univ u 0 h (mem_Icc.mpr ⟨hh,hp.le⟩)
    exact Slices.no_up h (hγ.2.1.comp Origin.inclined.eval) hγ.1 hv fun w hw =>
      Slices.up_of_pos (Origin.inclined.derivative (hγ.2.2.1 w)) hw (Origin.strict_cut _ hw)
  have hy : 1/24 < (γ t).2 := by
    obtain ⟨_,⟨u,rfl⟩,hm⟩ := hc.compact.exists_isMinOn hc.nonempty continuous_snd.continuousOn
    have hi : IsLocalMin (fun r => (γ r).2) u := Eventually.of_forall fun r => hm (mem_range_self r)
    have he := hi.hasDerivAt_eq_zero (vel_snd (hγ.2.2.1 u))
    rw [Far.field] at he
    have he' : (γ u).1*(1+(γ u).1-song.M*(γ u).2) = 0 := he
    have hx := (mul_eq_zero.mp he').resolve_right (sub_neg.mpr (hl u)).ne
    have h := ht u
    rw [hx,zero_div,add_zero] at h
    exact h.trans_le (hm (mem_range_self t))
  have hm : song.M < 25 := by norm_num [song]
  refine ⟨hy,ht _,(hl t).trans (mul_lt_mul_of_pos_right hm (by linarith)),?_⟩
  intro he
  apply hc.regular (mem_range_self t)
  rw [he,Far.field]
  simp [center,P,Q]

theorem negative (h : Certificate H) (hγ : PeriodicSolution song.field γ T)
    (h₀ : γ 0 = ray s) (hs : s ∈ Ioo (1/24:ℝ) 1) :
    logMultiplier song.field γ T < 0 := by
  let A := fun t => exp (-(22/25)*logMultiplier song.field γ t) * H (γ t)
  have ha (t : ℝ) : ∃ d > 0, HasDerivAt A d t := by
    obtain ⟨d,hd,hpos⟩ := h.2 γ t (permitted hγ h₀ hs t) (hγ.2.2.1 t)
    have he := (((Isolation.trace_deriv hγ t).const_mul (-(22/25))).exp).mul hd
    refine ⟨_,?_,he⟩
    simp only [Function.comp_apply]
    linarith only [mul_pos (exp_pos (-(22/25)*logMultiplier song.field γ t))
      (sub_pos.mpr hpos)]
  have hc : Continuous A := continuous_iff_continuousAt.mpr fun t => (ha t).choose_spec.2.continuousAt
  have ho := Lienard.rise hγ.1 hc.continuousOn (fun t _ => ha t)
  have hT : γ T = ray s := by simpa only [zero_add,h₀] using hγ.2.1 0
  have hz : logMultiplier song.field γ 0 = 0 := by simp [logMultiplier]
  change exp (-(22/25)*logMultiplier song.field γ 0) * H (γ 0) <
      exp (-(22/25)*logMultiplier song.field γ T) * H (γ T) at ho
  rw [hz,h₀,hT,mul_zero,exp_zero,mul_lt_mul_iff_left₀ (h.1 s hs),one_lt_exp_iff] at ho
  linarith

theorem unique (h : Certificate H) : (Nest song.field center).Subsingleton := by
  intro C hc D hd
  obtain ⟨s,hs,hcs⟩ := lower_hit hc
  obtain ⟨t,ht,hdt⟩ := lower_hit hd
  obtain ⟨w,hw⟩ := enlarge (max_lt hs.2 ht.2)
  obtain ⟨f⟩ := flight w
  have hu : s ∈ Ioo (1/24) w.upper := ⟨hs.1,(max_lt_iff.mp hw).1⟩
  have hv : t ∈ Ioo (1/24) w.upper := ⟨ht.1,(max_lt_iff.mp hw).2⟩
  have he : s = t := by
    refine Local.unique_up ordConnected_Ioo (f.continuous.mono Ioo_subset_Icc_self) ?_ hu hv
      (f.zero ⟨Ioo_subset_Icc_self hu,C,hc.1.1,hcs⟩)
      (f.zero ⟨Ioo_subset_Icc_self hv,D,hd.1.1,hdt⟩)
    intro u hh hz
    obtain ⟨η,hη,h₀,_⟩ := f.loop hh hz
    apply Slices.up_of_pos (f.slope hh hη h₀) hz
    exact sub_pos.mpr (exp_lt_one_iff.mpr (negative h hη h₀
      ⟨hh.1,hh.2.trans w.interval.2⟩))
  by_contra hne
  exact disjoint_left.mp (hc.1.1.disjoint hd.1.1 hne) hcs (he.symm ▸ hdt)

end Charts.Outer
end PositiveCycles
