/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Majorants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise bounds on the energy annulus -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

variable {u v r : ℝ}

theorem mu_pos : 0 < μ := by norm_num [μ]
theorem R_pos : 0 < R := by norm_num [R]

theorem coords (hr : 0 ≤ r) (h : rSq u v ≤ r^2) : |u| ≤ r ∧ |v| ≤ 2*r := by
  unfold rSq at h
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg u,sq_nonneg v]

theorem normalize_local (h₀ : 0 < rSq u v) (h : rSq u v ≤ R^2) :
    ∃ x y r, u = r*x ∧ v = r*y ∧ |x| ≤ 1 ∧ |y| ≤ 2 ∧ |r| ≤ R ∧ rSq (r*x) (r*y) = r^2 := by
  let r := Real.sqrt (rSq u v)
  have hr : 0 < r := Real.sqrt_pos.mpr h₀
  have he : r^2 = rSq u v := Real.sq_sqrt h₀.le
  have hR : r ≤ R := by nlinarith [R_pos]
  obtain ⟨hu,hv⟩ := coords hr.le he.ge
  have hu' : r * (u/r) = u := mul_div_cancel₀ u hr.ne'
  have hv' : r * (v/r) = v := mul_div_cancel₀ v hr.ne'
  refine ⟨u/r,v/r,r,hu'.symm,hv'.symm,?_,?_,by rwa [abs_of_pos hr],?_⟩
  · rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
    exact hu
  · rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
    exact hv
  · rw [hu',hv',he]

theorem estimates (u v : ℝ) (h₀ : 0 < rSq u v) (h : rSq u v ≤ R^2) :
    |energy u v-rSq u v| < rSq u v/1000 ∧
    1999*rSq u v/1000 < directional energy u v u v ∧
    |energyRate u v+μ*rSq u v-24*(rSq u v)^2| < μ*rSq u v/20 ∧
    199*rSq u v/100 < angularNumerator u v := by
  obtain ⟨x,y,r,rfl,rfl,hx,hy,hr,he⟩ := normalize_local h₀ h
  rw [he] at h₀
  have mul {x c : ℝ} (h : |x| < c) : |r^2*x| < r^2*c := by
    rw [abs_mul,abs_of_pos h₀]
    exact mul_lt_mul_of_pos_left h h₀
  refine ⟨?_,?_,?_,?_⟩
  · rw [energy_scale,he]
    linarith only [mul (Bounds.energy_bound hx hy hr)]
  · linarith only [he,radial_scale x y r,(abs_lt.mp (mul (Bounds.radial_bound hx hy hr))).1]
  · rw [rate_scale,he]
    linarith only [mul (Bounds.rate_bound hx hy hr)]
  · linarith only [he,angular_scale x y r,(abs_lt.mp (mul (Bounds.angular_bound hx hy hr))).1]

theorem rim_energy (u v : ℝ) (he : rSq u v = R^2) : μ/16 < energy u v := by
  have h := (abs_lt.mp (estimates u v (he.symm ▸ sq_pos_of_pos R_pos) he.le).1).1
  unfold R μ at *
  linarith

theorem AnnulusUV.pos (h : AnnulusUV u v) : 0 < rSq u v := by
  by_contra! hz
  unfold rSq at hz
  have hu : u = 0 := by nlinarith [sq_nonneg v]
  have hv : v = 0 := by nlinarith [sq_nonneg u]
  have hlow := h.1
  norm_num [hu,hv,energy,rSq,μ] at hlow

theorem AnnulusUV.sandwich (h : AnnulusUV u v) :
    1000*energy u v/1001 ≤ rSq u v ∧ rSq u v ≤ 1000*energy u v/999 := by
  have he := abs_lt.mp (estimates u v h.pos h.2.2).1
  constructor <;> linarith

theorem inner_rate (u v : ℝ) (hR : rSq u v ≤ R^2) (he : energy u v = μ/32) :
    energyRate u v < 0 := by
  have h : AnnulusUV u v := ⟨he.ge,by linarith [mu_pos],hR⟩
  have hl := (abs_lt.mp (estimates u v h.pos hR).2.2.1).2
  have hm : 24*rSq u v < 19*μ/20 := by linarith [h.sandwich.2,mu_pos]
  linarith only [hl,mul_lt_mul_of_pos_right hm h.pos]

theorem outer_rate (u v : ℝ) (hR : rSq u v ≤ R^2) (he : energy u v = μ/16) :
    0 < energyRate u v := by
  have h : AnnulusUV u v := ⟨by linarith [mu_pos],he.le,hR⟩
  have hl := (abs_lt.mp (estimates u v h.pos hR).2.2.1).1
  have hm : 21*μ/20 < 24*rSq u v := by linarith [h.sandwich.1,mu_pos]
  linarith only [hl,mul_lt_mul_of_pos_right hm h.pos]

theorem divergence_lower (u v : ℝ) (h : AnnulusUV u v) : μ/3 < modifiedDiv u v := by
  obtain ⟨hx,hy⟩ := coords R_pos.le h.2.2
  linarith [(abs_lt.mp (Bounds.div_bound hx hy)).1,h.sandwich.1,h.1,mu_pos]

theorem radius_enclosure (u v : ℝ) (h : AnnulusUV u v) :
    17/10^8 < Real.sqrt (rSq u v) ∧ Real.sqrt (rSq u v) < 26/10^8 := by
  obtain ⟨h₁,h₂⟩ := h.sandwich
  have h₃ := h.1
  have h₄ := h.2.1
  unfold μ at h₃ h₄
  have hh := Real.sq_sqrt h.pos.le
  constructor <;> nlinarith [Real.sqrt_nonneg (rSq u v)]

theorem annulus_coords {z : Point} (h : Annulus z) :
    |z.1-1| ≤ R ∧ |2*z.1-z.2| ≤ 2*R := coords R_pos.le h.2.2

theorem separated (z : Point) (h : Annulus z) :
    Positive z ∧ Positive (reflect z) ∧ ¬Annulus (reflect z) := by
  obtain ⟨hx,hy⟩ := annulus_coords h
  rw [abs_le] at hx hy
  unfold R at hx hy
  refine ⟨⟨by linarith,by linarith⟩,⟨?_,?_⟩,?_⟩
  · simp only [reflect]; linarith
  · simp only [reflect]; linarith
  · intro h'
    have hx' := (abs_le.mp (annulus_coords h').1).2
    simp only [reflect,R] at hx'
    linarith

theorem energy_bounds : EnergyBounds :=
  ⟨estimates,rim_energy,inner_rate,outer_rate,divergence_lower,radius_enclosure,separated⟩

end PositiveCycles.Examples
