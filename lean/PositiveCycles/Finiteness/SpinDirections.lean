/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.SpinCritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Normalize at the compact set of possible extrema, including all limiting directions -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Spin
open Set Filter Topology Plane Focal Real

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

variable {w v : Point} {γ : ℝ → Point} {t T : ℝ}

open Examples.ChordZero Metric

def lifted (f : Field) (z : Point) (u : Point × Point) :=
  -(lin f z u.2 + ‖u.1-z‖ * quad f u.2) / radiusSq u.2

def directions (f : Field) (z : Point) (K : Set Point) :=
  (K ×ˢ sphere (0:Point) 1) ∩
    ({u : Point × Point | u.1-z = ‖u.1-z‖ • u.2} ∩ {u | critical f z u.1 = 0})

variable {K : Set Point} {u : Point × Point}

theorem lift_eq (hf : Equilibrium f z) (hn : w ≠ z)
    (hv : w-z = ‖w-z‖ • v) : lifted f z (w,v) = rate f z w := by
  let r := ‖w-z‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)
  have h : z + r • v = w := by rw [← show w-z = r • v from hv,add_sub_cancel]
  have hc : cross (w-z) (f.eval w) = r^2 * (-(lin f z v + r * quad f v)) := by
    have he := line_velocity hf v r
    rw [h] at he
    rw [show w-z = r • v from hv]
    simp only [line,Line.linear,cross,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at he ⊢
    linear_combination -r * he
  have hs : radiusSq (w-z) = r^2 * radiusSq v := by
    rw [show w-z = r • v from hv]
    simp only [radiusSq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [rate,hc,hs,mul_div_mul_left _ _ (pow_ne_zero 2 hr)]
  rfl

theorem compact_dirs (hk : IsCompact K) (f : Field) (z : Point) :
    IsCompact (directions f z K) := by
  have hd : Continuous (fun u : Point × Point => u.1-z) := by fun_prop
  exact (hk.prod (isCompact_sphere _ _)).inter_right
    ((isClosed_eq hd (hd.norm.smul continuous_snd)).inter
      (isClosed_eq ((critical_cont f z).comp continuous_fst) continuous_const))

theorem dir_ne (hu : u ∈ directions f z K) : u.2 ≠ 0 := by
  have he := mem_sphere_zero_iff_norm.mp hu.1.2
  intro h
  simp [h] at he

theorem lift_cont (f : Field) (z : Point) (K : Set Point) :
    ContinuousOn (lifted f z) (directions f z K) := by
  apply ContinuousOn.div
  · unfold lin quad Quad.slope Quad.top
    fun_prop
  · unfold radiusSq
    fun_prop
  exact fun _ hu => (radiusSq_pos (dir_ne hu)).ne'

theorem lift_ne (hf : Focus f z) (hr : ∀ w ∈ K, Equilibrium f w → w = z)
    (hu : u ∈ directions f z K) : lifted f z u ≠ 0 := by
  by_cases hh : u.1 = z
  · have hv := dir_ne hu
    have he : lifted f z u = PositiveCycles.angular f z u.2 / radiusSq u.2 := by
      simp only [lifted,hh,sub_self,norm_zero,zero_mul,add_zero,lin,PositiveCycles.angular,cross]
      ring
    rw [he]
    exact div_ne_zero (right_ne_zero_of_mul (hf.angular_sign hv).ne') (radiusSq_pos hv).ne'
  rw [← Prod.eta u, lift_eq hf.1 hh hu.2.1]
  exact no_stop hf hh (fun he => hh (hr _ hu.1.1 he)) hu.2.2

theorem dir_mem (hw : w ∈ K) (hn : w ≠ z) (hc : critical f z w = 0) :
    (w,‖w-z‖⁻¹ • (w-z)) ∈ directions f z K := by
  have h := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)
  refine ⟨⟨hw,mem_sphere_zero_iff_norm.mpr ?_⟩,?_,hc⟩
  · rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ h]
  · exact (smul_inv_smul₀ h _).symm

end PositiveCycles.Spin
