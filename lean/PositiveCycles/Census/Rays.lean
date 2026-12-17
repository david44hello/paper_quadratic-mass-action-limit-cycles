/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Cone
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Two boundary rays span the full cone of positive fluxes -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

namespace Table

def Full (d : Table) := ∃ i j, cross (d.v i) (d.v j) ≠ 0

structure Ends (d : Table) (l r : Flux) : Prop where
  full : d.Full
  left : d.act l = 0
  right : d.act r = 0
  nonneg : ∀ i, 0 ≤ l i ∧ 0 ≤ r i ∧ 0 < l i + r i
  first : ∃ i, r i = 0
  last : ∃ j, l j = 0

variable {d : Table} {l r : Flux}

theorem unit (d : Table) (i : Fin 4) : d.act (fun j => if j = i then 1 else 0) = d.v i := by
  simp [act,ite_smul]

theorem onto (hd : d.Full) : Function.Surjective d.act := by
  obtain ⟨i,j,h⟩ := hd
  intro z
  let a := cross z (d.v j) / cross (d.v i) (d.v j)
  let b := cross (d.v i) z / cross (d.v i) (d.v j)
  refine ⟨a • (fun k => if k = i then (1:ℝ) else 0) +
    b • (fun k => if k = j then (1:ℝ) else 0),?_⟩
  rw [map_add,map_smul,map_smul,unit,unit]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,a,b] <;> field_simp <;> unfold cross <;> ring

def record (d : Table) (i j : Fin 4) : Flux →ₗ[ℝ] Point × Point where
  toFun q := (d.act q,q i,q j)
  map_add' := by intros; simp [Prod.mk_add_mk]
  map_smul' := by intros; simp [Prod.smul_mk]

theorem Ends.coordinates (h : d.Ends l r) {i j : Fin 4} (hi : r i = 0) (hj : l j = 0)
    (h₁ : 0 < l i) (h₂ : 0 < r j) : Function.Injective (d.record i j) := by
  have he : Module.finrank ℝ Flux = Module.finrank ℝ (Point × Point) := by
    simp [Flux,Point,Module.finrank_prod]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr
  rintro ⟨v,x,y⟩
  obtain ⟨q,hq⟩ := onto h.full v
  refine ⟨q + mix l r ((x-q i)/l i) ((y-q j)/r j),?_⟩
  simp [record,mix,h.left,h.right,hq,hi,hj,h₁.ne',h₂.ne']

theorem Ends.cone (h : d.Ends l r) : d.Cone l r := by
  obtain ⟨i,hi⟩ := h.first
  obtain ⟨j,hj⟩ := h.last
  have h₁ : 0 < l i := by simpa [hi] using (h.nonneg i).2.2
  have h₂ : 0 < r j := by simpa [hj] using (h.nonneg j).2.2
  intro q
  constructor
  · rintro ⟨hq,he⟩
    refine ⟨q i/l i,q j/r j,div_pos (hq i) h₁,div_pos (hq j) h₂,?_⟩
    apply h.coordinates hi hj h₁ h₂
    simp [record,mix,h.left,h.right,he,hi,hj,h₁.ne',h₂.ne']
  rintro ⟨x,y,hx,hy,rfl⟩
  refine ⟨?_,by simp [mix,h.left,h.right]⟩
  intro k
  obtain ⟨hl,hr,hp⟩ := h.nonneg k
  simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases hl.eq_or_lt with he|he
  · rw [← he,zero_add] at hp
    exact add_pos_of_nonneg_of_pos (mul_nonneg hx.le hl) (mul_pos hy hp)
  exact add_pos_of_pos_of_nonneg (mul_pos hx he) (mul_nonneg hy.le hr)

end Table

end Census
end PositiveCycles
