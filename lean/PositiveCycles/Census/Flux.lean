/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Functional
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # The equilibrium flux and the two scaled Jacobian columns -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

/-- The four columns can be put in any common order. -/
structure Table where
  v : Fin 4 → Point
  X : Flux
  Y : Flux

def Bright (q : Flux) := ∀ i, 0 < q i

namespace Table

variable (d : Table) {q : Flux}

def act : Flux →ₗ[ℝ] Point where
  toFun q := ∑ i, q i • d.v i
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum,smul_smul]

def Q (q : Flux) := cross (d.act (q*d.X)) (d.act (q*d.Y))

def Good (q : Flux) := Bright q ∧ d.act q = 0
def HasRegular := ∃ q, d.Good q ∧ d.Q q ≠ 0
def HasSingular := ∃ q, d.Good q ∧ d.Q q = 0

def affine : Params →ₗ[ℝ] Flux where
  toFun p := fun i => p.1 + p.2.1*d.X i + p.2.2*d.Y i
  map_add' := by intro p q; ext i; simp; ring
  map_smul' := by intro c p; ext i; simp; ring

theorem expand (p : Params) (q : Flux) :
    q*d.affine p = p.1 • q + p.2.1 • (q*d.X) + p.2.2 • (q*d.Y) := by
  ext i
  simp [affine]
  ring

theorem independent {x y : Point} {b c : ℝ} (hh : cross x y ≠ 0)
    (he : b • x + c • y = 0) : b = 0 ∧ c = 0 := by
  have h₁ : b*x.1+c*y.1 = 0 := congrArg Prod.fst he
  have h₂ : b*x.2+c*y.2 = 0 := congrArg Prod.snd he
  constructor <;> apply mul_left_cancel₀ hh <;> rw [mul_zero,cross]
  · linear_combination y.2*h₁ - y.1*h₂
  · linear_combination x.1*h₂ - x.2*h₁

theorem constant (hq : d.Good q) (hn : d.Q q ≠ 0) {p : Params}
    (ha : d.act (q*d.affine p) = 0) : p.2 = 0 := by
  rw [d.expand,map_add,map_add,map_smul,map_smul,map_smul,hq.2,smul_zero,zero_add] at ha
  obtain ⟨h₁,h₂⟩ := independent hn ha
  exact Prod.ext h₁ h₂

theorem affine_injective (h : d.HasRegular) : Function.Injective d.affine := by
  obtain ⟨q,hq,hn⟩ := h
  have zero (p : Params) (hp : d.affine p = 0) : p = 0 := by
    have hv := d.constant hq hn (p := p) (by rw [hp,mul_zero,map_zero])
    have he := congrFun hp 0
    exact Prod.ext (by simpa [affine,hv] using he) hv
  intro p r he
  exact sub_eq_zero.mp (zero _ (by rw [map_sub,he,sub_self]))

end Table

end Census
end PositiveCycles
