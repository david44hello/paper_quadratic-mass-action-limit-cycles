/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Plane.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Parameters of the Cherkas map -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Plane

open Charts Four

/-- In w = y − ux, the coefficient of x in w′ is m.A u + K w. -/
def K (m : Form) (u : ℝ) := m.J u - m.B' u

def R (m : Form) (u : ℝ) := m.b02 - u*m.a02

/-- The conditions used in the coordinate change. -/
structure Selected (m : Form) (u : ℝ) : Prop where
  data : Axial m.field
  disc : discriminant m.field < 0
  lead_neg : lead m.field * m.field.P.yy < 0
  root : m.B u = 0
  radial : m.a02 * m.J u < 0
  simple : 0 < m.a02 * m.B' u
  transverse : R m u ≠ 0
  left : Focus m.field 0
  right : Focus m.field e₂

variable {m : Form} {u : ℝ}

/-- The angular linearization has the same strict sign on any two directions. -/
theorem same_angles {f : Field} {p a b : Point} (hp : Focus f p) (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < angular f p a * angular f p b := by
  have he : 0 < (f.Q.dx p)^2 * (angular f p a * angular f p b) := by
    convert mul_pos (hp.angular_sign ha) (hp.angular_sign hb) using 1
    ring
  exact pos_of_mul_pos_right he (sq_nonneg _)

namespace Selected

theorem signed (s : Selected m u) : m.a02 * K m u < 0 := by
  rw [K,mul_sub]
  exact sub_neg.mpr (s.radial.trans s.simple)

theorem regular (s : Selected m u) : K m u ≠ 0 := right_ne_zero_of_mul s.signed.ne

theorem fraction (s : Selected m u) : m.J u / K m u ∈ Ioo (0:ℝ) 1 := by
  have ha : m.a02 ≠ 0 := s.data.normal
  rw [← mul_div_mul_left _ _ ha]
  refine ⟨div_pos_of_neg_of_neg s.radial s.signed,(div_lt_one_of_neg s.signed).mpr ?_⟩
  rw [K,mul_sub]
  exact sub_lt_self _ s.simple

theorem endpoints (s : Selected m u) :
    0 < m.a02 * m.A u ∧ m.a02 * (m.A u + K m u) < 0 := by
  have he : e₂ ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h : (1:ℝ) = 0)
  have hv : ((1,u) : Point) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h : (1:ℝ) = 0)
  have hx := same_angles s.left he hv
  have hy := same_angles s.right he hv
  simp only [angular,cross,Quad.slope,Quad.dx,Quad.dy,Form.field,e₂,Prod.fst_zero,
    Prod.snd_zero] at hx hy
  simp only [K,Form.A,Form.C,Form.B',Form.J]
  constructor <;> linarith only [hx,hy]

end Selected

def interceptX (m : Form) (u : ℝ) := -m.A u / K m u

def scaleX (m : Form) (u : ℝ) :=
  R m u * interceptX m u * (interceptX m u - 1)

theorem Selected.between (s : Selected m u) : interceptX m u ∈ Ioo (0:ℝ) 1 := by
  have ha : m.a02 ≠ 0 := s.data.normal
  rw [interceptX,← mul_div_mul_left _ _ ha,mul_neg]
  refine ⟨div_pos_of_neg_of_neg (neg_neg_of_pos s.endpoints.1) s.signed,
    (div_lt_one_of_neg s.signed).mpr ?_⟩
  linarith only [s.endpoints.2]

theorem Selected.scale_ne (s : Selected m u) : scaleX m u ≠ 0 :=
  mul_ne_zero (mul_ne_zero s.transverse s.between.1.ne') (sub_ne_zero.mpr s.between.2.ne)

end Plane
end PositiveCycles
