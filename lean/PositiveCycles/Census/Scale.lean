/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Primitive
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Positive column rescaling preserves rank and kernel and fixes a primitive table -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

variable {d e : Diagram}

theorem Rays.active_eq (h : Rays d e) : active d = active e := by
  ext i
  obtain ⟨k,hk,he⟩ := h i
  simp [active_ne,he,hk.ne']

theorem Rays.rank (h : Rays d e) (hr : RankTwo d) : RankTwo e := by
  obtain ⟨i,j,hn⟩ := hr
  obtain ⟨a,ha,he⟩ := h i
  obtain ⟨b,hb,hf⟩ := h j
  refine ⟨i,j,?_⟩
  rw [he,hf]
  convert mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hn using 1
  simp only [cross,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem Rays.kernel (h : Rays d e) (hr : Kernel e) : Kernel d := by
  choose k hk he using h
  obtain ⟨r,hr,hu⟩ := hr
  refine ⟨fun i => r i*k i,fun i => mul_pos (hr i) (hk i),?_⟩
  simpa only [he,smul_smul] using hu

theorem Rays.transfer (h : Rays d e) (hd : Eligible d) (hp : Primitive e) : Eligible e :=
  ⟨⟨h.active_eq ▸ hd.1.1,hp.small⟩,h.rank hd.2.1,h.reverse.kernel hd.2.2⟩

theorem Rays.unique (h : Rays d e) (hd : Primitive d) (he : Primitive e) : d = e := by
  funext i
  by_cases hi : i ∈ active d
  · have hj : i ∈ active e := h.active_eq ▸ hi
    obtain ⟨a,ha,heq⟩ := h i
    have hv : real (reaction i (e i)) = a • real (reaction i (d i)) := by
      rwa [real_reaction,real_reaction]
    by_contra hn
    rcases unique_direction i _ (hd.mem hi) _ (he.mem hj) hn with h₁|h₁
    · have hh : (det (reaction i (d i)) (reaction i (e i)) : ℝ) ≠ 0 := by exact_mod_cast h₁
      apply hh
      rw [real_det,hv]
      simp only [cross,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    · let u := real (reaction i (d i))
      have hh : (dot (reaction i (d i)) (reaction i (e i)) : ℝ) < 0 := by exact_mod_cast h₁
      have hp : u.1*(real (reaction i (e i))).1 + u.2*(real (reaction i (e i))).2 < 0 := by
        simpa only [u,real,dot,Int.cast_add,Int.cast_mul] using hh
      rw [hv] at hp
      change u.1*(a*u.1)+u.2*(a*u.2) < 0 at hp
      linarith only [hp,mul_nonneg ha.le (add_nonneg (sq_nonneg u.1) (sq_nonneg u.2))]
  have hj : i ∉ active e := h.active_eq ▸ hi
  exact (not_not.mp (mt active_iff.mpr hi)).trans (not_not.mp (mt active_iff.mpr hj)).symm

end Census
end PositiveCycles
