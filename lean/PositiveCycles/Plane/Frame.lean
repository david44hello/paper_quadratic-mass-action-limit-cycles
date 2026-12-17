/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane.Coordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The affine map giving the first equation x′ = 1 + xy -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Plane

open Charts Four

def basis (u c r k : ℝ) (hc : c ≠ 0) (hk : k ≠ 0) : Change where
  toFun z := ((z.2-u*z.1)/c,k*z.1+r*(z.2-u*z.1))
  invFun z := ((z.2-r*(c*z.1))/k,c*z.1+u*((z.2-r*(c*z.1))/k))
  map_add' := by intro z w; ext <;> simp <;> ring
  map_smul' := by intro t z; ext <;> simp <;> ring
  left_inv := by intro z; ext <;> dsimp <;> field_simp <;> ring
  right_inv := by intro z; ext <;> dsimp <;> field_simp <;> ring

def origin (m : Form) (u : ℝ) : Point :=
  (-interceptX m u / scaleX m u,R m u * (interceptX m u - 1))

theorem w_rate (m : Form) (u : ℝ) (z : Point) :
    (m.field.eval z).2 - u*(m.field.eval z).1 =
      (m.A u + K m u * (z.2-u*z.1))*z.1 + R m u * (z.2-u*z.1)*(z.2-u*z.1-1) -
        m.B u * z.1^2 := by
  simp only [Form.field,Field.eval,Quad.eval,K,R,Form.A,Form.B,Form.B',Form.C,Form.J]
  ring

namespace Selected

variable {m : Form} {u : ℝ} (s : Selected m u)

def L := basis u (scaleX m u) (R m u) (K m u) s.scale_ne s.regular
def map := frame s.L (origin m u)
def system := push s.L (origin m u) m.field

theorem map_eq (z : Point) :
    s.map z = ((z.2-u*z.1-interceptX m u)/scaleX m u,
      K m u*z.1+R m u*(z.2-u*z.1+interceptX m u-1)) := by
  change origin m u + s.L z = _
  ext <;> simp [origin,L,basis] <;> ring

theorem eval_eq (z : Point) : s.system.eval (s.map z) = s.L (m.field.eval z) :=
  push_eval _ _ _ _

theorem first : s.system.P = ⟨1,0,0,0,1,0⟩ := by
  let P : Quad := ⟨1,0,0,0,1,0⟩
  have he : s.system.P.eval = P.eval := by
    funext z
    obtain ⟨w,rfl⟩ := s.map.surjective z
    have h := congrArg Prod.fst (s.eval_eq w)
    change s.system.P.eval (s.map w) = ((m.field.eval w).2-u*(m.field.eval w).1)/scaleX m u at h
    rw [h,w_rate,s.root,zero_mul,sub_zero,s.map_eq]
    simp [P,Quad.eval]
    have hb : K m u * interceptX m u = -m.A u := mul_div_cancel₀ _ s.regular
    have hc := s.scale_ne
    field_simp
    rw [scaleX]
    linear_combination w.1 * hb
  exact (recover_eval _).symm.trans ((congrArg recover he).trans (recover_eval P))

end Selected

end Plane
end PositiveCycles
