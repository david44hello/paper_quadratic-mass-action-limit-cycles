/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Far.Region
public import PositiveCycles.Far.Rotation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A small excluded oval around the unstable focus -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Far

open Examples Turn

def E (z : Point) := energy z.1 (z.2-1)

def U (x v : ℝ) := 2*(song.M - 1)*x + trace*v
def V (x v : ℝ) := trace*x + 2*v
def slope (x v : ℝ) := U x v * P x (v+1) + V x v * Q x (v+1)

theorem cE : Continuous E := by unfold E energy; fun_prop

theorem Eslope {γ : ℝ → Point} (hd : HasDerivAt γ (song.field.eval (γ 0)) 0) :
    HasDerivAt (E ∘ γ) (slope (γ 0).1 ((γ 0).2-1)) 0 := by
  rw [field] at hd
  have hx := vel_fst hd
  have hv := (vel_snd hd).sub_const 1
  convert! (((hx.pow 2).const_mul (song.M-1)).add
    ((hx.const_mul (song.c+song.lam)).mul hv)).add (hv.pow 2) using 1
  simp only [slope,U,V,trace,sub_add_cancel]
  norm_num
  ring

def c1 (z : Point) := -10*U z.1 (z.2-1) + V z.1 (z.2-1)
def c2 (z : Point) := song.c*U z.1 (z.2-1) - song.M*V z.1 (z.2-1)
def c3 (z : Point) := U z.1 (z.2-1)

theorem expansion (z : Point) :
    slope z.1 (z.2-1) = trace * E z + c1 z*z.1^2 +
      c2 z*z.1*(z.2-1) + c3 z*(z.2-1)^2 := by
  unfold slope c1 c2 c3 E energy U V trace P Q
  ring

def small : Set Point := {z | |c1 z| < 1/2 ∧ |c2 z| < 1/2 ∧ |c3 z| < 1/2}

theorem open_small : IsOpen small := by
  unfold small
  simp only [ofPred_and]
  unfold c1 c2 c3 U V
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))

theorem zero_small (z : Point) (hz : E z ≤ 0) : z ∈ small := by
  have h := (lower z.1 (z.2-1)).trans hz
  have hx : z.1 = 0 := by nlinarith [sq_nonneg (z.2-1)]
  have hy : z.2 = 1 := by nlinarith
  simp [small,c1,c2,c3,U,V,hx,hy]

theorem quadratic_error {u v w : ℝ} (hw : |w| < 1/2) :
    -(u^2 + v^2)/4 ≤ w*u*v := by
  rcases le_total 0 (u*v) with h|h
  · linarith only [mul_le_mul_of_nonneg_right (abs_lt.mp hw).1.le h,sq_nonneg (u-v)]
  · linarith only [mul_le_mul_of_nonpos_right (abs_lt.mp hw).2.le h,sq_nonneg (u+v)]

theorem increasing_small (z : Point) (hz : z ∈ small) (he : 0 < E z) :
    0 < slope z.1 (z.2-1) := by
  obtain ⟨h₁,h₂,h₃⟩ := hz
  have ha : (z.1^2 + (z.2-1)^2)/2 ≤ E z := lower _ _
  rw [expansion]
  linarith only [ha,he,mul_lt_mul_of_pos_right trace_bounds.1 he,
    mul_le_mul_of_nonneg_right (abs_lt.mp h₁).1.le (sq_nonneg z.1),
    quadratic_error (u := z.1) (v := z.2-1) h₂,
    mul_le_mul_of_nonneg_right (abs_lt.mp h₃).1.le (sq_nonneg (z.2-1))]

def band (d : ℝ) := region ∩ {z | d ≤ E z}

theorem compact_band (d : ℝ) : IsCompact (band d) :=
  compact_region.inter_right (isClosed_le continuous_const cE)

theorem inner_level :
    ∃ d ∈ Ioo (0:ℝ) (1/4), Turn.Inward song.field.eval (band d) := by
  obtain ⟨r,hr,hmin⟩ := (compact_region.inter_right open_small.isClosed_compl).exists_forall_le'
    cE.continuousOn (a := 0) (fun z hz => lt_of_not_ge fun h => hz.2 (zero_small z h))
  obtain ⟨d,hd,hb⟩ := exists_between (lt_min hr (by norm_num : (0:ℝ) < 1/4))
  refine ⟨d,⟨hd,(lt_min_iff.mp hb).2⟩,?_⟩
  rintro γ ⟨hγ,he⟩ h
  have hg := inward_region γ hγ h
  have hh := positive_right ((Eslope h).sub_const d) (sub_nonneg.mpr he) (by
    intro hz
    have heq : E (γ 0) = d := sub_eq_zero.mp hz
    refine increasing_small _ ?_ (heq.symm ▸ hd)
    exact Classical.byContradiction fun hn =>
      (lt_min_iff.mp hb).1.not_ge ((hmin (γ 0) ⟨hγ,hn⟩).trans_eq heq))
  filter_upwards [hg,hh] with t ht h'
  exact ⟨ht,sub_nonneg.mp h'.le⟩

end Charts.Far
end PositiveCycles
