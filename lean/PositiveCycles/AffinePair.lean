/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coefficient
public import PositiveCycles.Charts
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Pullback of quadratic fields under an affine change of variables -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts
open Examples

@[fun_prop] theorem continuous_P_c : Continuous (fun f : Field => f.P.c) :=
  (continuous_apply (0 : Fin 6)).comp coeffs_continuous.fst

@[fun_prop] theorem continuous_P_x : Continuous (fun f : Field => f.P.x) :=
  (continuous_apply (1 : Fin 6)).comp coeffs_continuous.fst

@[fun_prop] theorem continuous_P_y : Continuous (fun f : Field => f.P.y) :=
  (continuous_apply (2 : Fin 6)).comp coeffs_continuous.fst

@[fun_prop] theorem continuous_P_xx : Continuous (fun f : Field => f.P.xx) :=
  (continuous_apply (3 : Fin 6)).comp coeffs_continuous.fst

@[fun_prop] theorem continuous_P_xy : Continuous (fun f : Field => f.P.xy) :=
  (continuous_apply (4 : Fin 6)).comp coeffs_continuous.fst

@[fun_prop] theorem continuous_P_yy : Continuous (fun f : Field => f.P.yy) :=
  (continuous_apply (5 : Fin 6)).comp coeffs_continuous.fst

@[fun_prop] theorem continuous_Q_c : Continuous (fun f : Field => f.Q.c) :=
  (continuous_apply (0 : Fin 6)).comp coeffs_continuous.snd

@[fun_prop] theorem continuous_Q_x : Continuous (fun f : Field => f.Q.x) :=
  (continuous_apply (1 : Fin 6)).comp coeffs_continuous.snd

@[fun_prop] theorem continuous_Q_y : Continuous (fun f : Field => f.Q.y) :=
  (continuous_apply (2 : Fin 6)).comp coeffs_continuous.snd

@[fun_prop] theorem continuous_Q_xx : Continuous (fun f : Field => f.Q.xx) :=
  (continuous_apply (3 : Fin 6)).comp coeffs_continuous.snd

@[fun_prop] theorem continuous_Q_xy : Continuous (fun f : Field => f.Q.xy) :=
  (continuous_apply (4 : Fin 6)).comp coeffs_continuous.snd

@[fun_prop] theorem continuous_Q_yy : Continuous (fun f : Field => f.Q.yy) :=
  (continuous_apply (5 : Fin 6)).comp coeffs_continuous.snd

def recover (u : Point → ℝ) : Quad :=
  ⟨u 0, (u (1,0) - u (-1,0))/2, (u (0,1) - u (0,-1))/2,
    (u (1,0) + u (-1,0))/2 - u 0, u (1,1) - u (1,0) - u (0,1) + u 0,
    (u (0,1) + u (0,-1))/2 - u 0⟩

theorem recover_eval (q : Quad) : recover q.eval = q := by
  cases q
  simp only [recover, Quad.eval, Prod.fst_zero, Prod.snd_zero, Quad.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

def sample (u : Point → Point) : Field :=
  ⟨recover (fun z => (u z).1), recover (fun z => (u z).2)⟩

theorem sample_eval (f : Field) : sample f.eval = f := by
  change Field.mk (recover f.P.eval) (recover f.Q.eval) = f
  rw [recover_eval, recover_eval]

theorem continuous_sample (u : Field → Point → Point) (hu : ∀ z, Continuous (fun f => u f z)) :
    Continuous (fun f => sample (u f)) := by
  apply continuous_induced_rng.mpr
  apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;>
    fin_cases i <;> simp [sample, Quad.coeffs, recover] <;> fun_prop

abbrev Change := Point ≃ₗ[ℝ] Point

def e₁ : Point := (1,0)
def e₂ : Point := (0,1)

theorem expand (L : Change) (z : Point) : L z = z.1 • L e₁ + z.2 • L e₂ := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp [e₁, e₂]

def substQuad (q : Quad) (w u v : Point) : Quad :=
  ⟨q.eval w, q.slope w u, q.slope w v, q.top u, q.top (u+v) - q.top u - q.top v, q.top v⟩

theorem eval_subst (q : Quad) (w : Point) (L : Change) (z : Point) :
    (substQuad q w (L e₁) (L e₂)).eval z = q.eval (w + L z) := by
  rw [expand L z]
  simp only [substQuad, Quad.eval, Quad.slope, Quad.top, Quad.dx, Quad.dy, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem recover_combo (a b : ℝ) (p q : Quad) (z : Point) :
    (recover (fun t => a * p.eval t + b * q.eval t)).eval z = a * p.eval z + b * q.eval z := by
  let r : Quad := ⟨a*p.c+b*q.c, a*p.x+b*q.x, a*p.y+b*q.y,
    a*p.xx+b*q.xx, a*p.xy+b*q.xy, a*p.yy+b*q.yy⟩
  have he : (fun t => a*p.eval t + b*q.eval t) = r.eval := by
    funext t
    simp [r, Quad.eval]
    ring
  rw [he, recover_eval, ← he]

def pull (L : Change) (w : Point) (s : ℝ) (g : Field) :=
  sample (fun z => s • L.symm (g.eval (w + L z)))

theorem pull_eval (L : Change) (w : Point) (s : ℝ) (g : Field) (z : Point) :
    (pull L w s g).eval z = s • L.symm (g.eval (w + L z)) := by
  let p := substQuad g.P w (L e₁) (L e₂)
  let q := substQuad g.Q w (L e₁) (L e₂)
  have he (t : Point) : s • L.symm (g.eval (w + L t)) =
      ((s*(L.symm e₁).1) * p.eval t + (s*(L.symm e₂).1) * q.eval t,
       (s*(L.symm e₁).2) * p.eval t + (s*(L.symm e₂).2) * q.eval t) := by
    rw [expand L.symm]
    ext <;> simp [p, q, eval_subst, Field.eval] <;> ring
  simp only [pull, sample, he]
  exact Prod.ext (recover_combo _ _ p q z) (recover_combo _ _ p q z)

theorem pull_continuous (L : Change) (w : Point) (s : ℝ) : Continuous (pull L w s) := by
  apply continuous_sample
  intro z
  have he : Continuous (fun g : Field => g.eval (w + L z)) := by unfold Field.eval Quad.eval; fun_prop
  exact (continuous_const (y := s)).smul (L.symm.toLinearMap.continuous_of_finiteDimensional.comp he)

theorem pull_inward {f g : Field} {L : Change} {w : Point} {s : ℝ} (h : Inward f g L w s) :
    pull L w s g = f := by
  have he : (fun z => s • L.symm (g.eval (w + L z))) = f.eval := by
    funext z
    rw [h.2.2, map_smul, LinearEquiv.symm_apply_apply, smul_smul,
      show s*s = 1 from by rcases h.2.1 with rfl | rfl <;> norm_num, one_smul]
  rw [pull, he, sample_eval]

end Charts
end PositiveCycles
