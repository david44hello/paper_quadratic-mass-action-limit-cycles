/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The affine chart up to and including the triple-root case -/

@[expose] public section
noncomputable section
namespace PositiveCycles.ExactFrame
open Set Filter Topology Charts Four Plane

variable {f : Field} {p q : Point} {m : Form} {u : ℝ}

/-- The first equation can be normalized also for a multiple angular root. -/
structure Raw (m : Form) (u : ℝ) : Prop where
  left : Focus m.field 0
  right : Focus m.field e₂
  root : m.B u = 0
  radial : m.a02*m.J u < 0
  signed : m.a02*K m u < 0
  transverse : R m u ≠ 0

theorem raw (s : Selected m u) : Raw m u :=
  ⟨s.left,s.right,s.root,s.radial,s.signed,s.transverse⟩

namespace Raw

variable (s : Raw m u)

theorem regular (s : Raw m u) : K m u ≠ 0 := right_ne_zero_of_mul s.signed.ne

theorem endpoints (s : Raw m u) :
    0 < m.a02 * m.A u ∧ m.a02 * (m.A u + K m u) < 0 := by
  have he : e₂ ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h : (1:ℝ) = 0)
  have hv : ((1,u) : Point) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h : (1:ℝ) = 0)
  have hx := same_angles s.left he hv
  have hy := same_angles s.right he hv
  simp only [angular,cross,Quad.slope,Quad.dx,Quad.dy,Form.field,e₂,Prod.fst_zero,
    Prod.snd_zero] at hx hy
  simp only [K,Form.A,Form.C,Form.B',Form.J]
  constructor <;> linarith only [hx,hy]

theorem between (s : Raw m u) : interceptX m u ∈ Ioo (0:ℝ) 1 := by
  have ha : m.a02 ≠ 0 := left_ne_zero_of_mul s.radial.ne
  rw [interceptX,← mul_div_mul_left _ _ ha,mul_neg]
  refine ⟨div_pos_of_neg_of_neg (neg_neg_of_pos s.endpoints.1) s.signed,
    (div_lt_one_of_neg s.signed).mpr ?_⟩
  linarith only [s.endpoints.2]

theorem scale_ne (s : Raw m u) : scaleX m u ≠ 0 :=
  mul_ne_zero (mul_ne_zero s.transverse s.between.1.ne') (sub_ne_zero.mpr s.between.2.ne)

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

theorem sides : (s.map 0).1 * (s.map e₂).1 < 0 := by
  rw [s.map_eq,s.map_eq]
  simp only [e₂,Prod.fst_zero,Prod.snd_zero,mul_zero,sub_zero,zero_sub,div_mul_div_comm]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr s.between.1)
    (sub_pos.mpr s.between.2)) (mul_self_pos.mpr s.scale_ne)

theorem top_eq (v : Point) :
    s.system.Q.top (s.L v) - (R m u * scaleX m u)*s.system.P.top (s.L v) =
      K m u * m.field.P.top v := by
  apply top_of_difference (w := origin m u)
  intro t
  let z := t • v
  have hz : origin m u + t • s.L v = s.map z := by rw [← map_smul]; rfl
  rw [hz,zero_add]
  change (s.system.eval (s.map z)).2 - (R m u * scaleX m u) * (s.system.eval (s.map z)).1 =
    K m u * (m.field.eval z).1
  rw [s.eval_eq]
  change K m u * _ + R m u * _ - R m u * scaleX m u * (_ / scaleX m u) = _
  rw [mul_assoc (R m u) (scaleX m u),mul_div_cancel₀ _ s.scale_ne,add_sub_cancel_right]

theorem yy : s.system.Q.yy = m.J u / K m u := by
  have h := s.top_eq (1,u)
  have he : s.L (1,u) = (0,K m u) := by ext <;> simp [L,basis]
  rw [he,s.first] at h
  have eq : s.system.Q.yy * (K m u)^2 = K m u * m.J u := by
    simpa [Quad.top,Form.field,Form.J] using h
  have hr : s.system.Q.yy = m.J u / K m u := by
    apply (eq_div_iff s.regular).mpr
    apply mul_left_cancel₀ s.regular
    linarith only [eq]
  exact hr

theorem power : 0 < s.system.Q.yy := by
  have ha := left_ne_zero_of_mul s.radial.ne
  rw [s.yy,← mul_div_mul_left _ _ ha]
  exact div_pos_of_neg_of_neg s.radial s.signed

theorem nest {p : Point} {C : Orbit} (h : C ∈ Nest m.field p) :
    s.map '' C ∈ Nest s.system (s.map p) := by
  have hh := pull_nest s.L.symm (s.L.symm (-(origin m u))) _ h
  have he : (frame s.L.symm (s.L.symm (-(origin m u)))).symm = s.map := by
    ext z : 1
    rw [frame_back,LinearEquiv.symm_symm,map_sub,LinearEquiv.apply_symm_apply,sub_neg_eq_add,add_comm]
    rfl
  rwa [he] at hh

theorem occupied {p : Point} (h : Occupied m.field p) : Occupied s.system (s.map p) := by
  obtain ⟨C,hc⟩ := h
  exact ⟨_,s.nest hc⟩

end Raw

end PositiveCycles.ExactFrame
