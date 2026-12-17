/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.AffinePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A uniform margin on both coordinate faces -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

open Charts

def inward : Quad := ⟨1,0,0,1,0,1⟩
def inflate (f : Field) (t : ℝ) := pencil f ⟨inward,inward⟩ t

theorem inflate_eval (f : Field) (t : ℝ) (z : Point) :
    (inflate f t).eval z = f.eval z + (t*(1+z.1^2+z.2^2)) • ((1,1):Point) := by
  rw [inflate,eval_pencil]
  ext <;> simp [Field.eval,inward,Quad.eval]

theorem inflate_limit (f : Field) : Tendsto (inflate f) (𝓝[>] 0) (𝓝 f) :=
  pencil_tendsto _ _

theorem inward_bound {f : Field} (hf : Faces f) {t : ℝ} (_ht : 0 < t)
    (s : ℝ) (hs : 0 ≤ s) :
    t*(1+s^2) ≤ (inflate f t).P.eval (0,s) ∧
    t*(1+s^2) ≤ (inflate f t).Q.eval (s,0) := by
  have hp : inward.eval (0,s) = 1+s^2 := by simp [inward,Quad.eval]
  have hq : inward.eval (s,0) = 1+s^2 := by simp [inward,Quad.eval]
  simp only [inflate,pencil,Quad.eval_pencil,hp,hq]
  exact ⟨le_add_of_nonneg_left (hf.1 s hs),le_add_of_nonneg_left (hf.2 s hs)⟩

theorem margin {a b c A B C t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (h : t*(1+s^2) ≤ a+b*s+c*s^2)
    (ha : a-t/4 < A) (hb : b-t/4 < B) (hc : c-t/4 < C) :
    t/2*(1+s^2) ≤ A+B*s+C*s^2 := by
  have he : s ≤ 1+s^2 := by linarith [sq_nonneg (s-1/2)]
  linarith only [h,ha,mul_le_mul_of_nonneg_right hb.le hs,
    mul_le_mul_of_nonneg_right hc.le (sq_nonneg s),mul_le_mul_of_nonneg_left he ht.le]

theorem open_faces {f : Field} (hf : Faces f) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ g in 𝓝 (inflate f t), ∀ s : ℝ, 0 ≤ s →
      t/2*(1+s^2) ≤ g.P.eval (0,s) ∧ t/2*(1+s^2) ≤ g.Q.eval (s,0) := by
  have small {u : Field → ℝ} (hu : Continuous u) :
      ∀ᶠ g in 𝓝 (inflate f t), u (inflate f t)-t/4 < u g :=
    hu.continuousAt.eventually (lt_mem_nhds (sub_lt_self _ (by positivity)))
  filter_upwards [small continuous_P_c,small continuous_P_y,small continuous_P_yy,
    small continuous_Q_c,small continuous_Q_x,small continuous_Q_xx] with g ha hb hc hd he hi
  intro s hs
  obtain ⟨hp,hq⟩ := inward_bound hf ht s hs
  simp only [Quad.eval,mul_zero,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0)] at hp hq ⊢
  exact ⟨margin ht hs hp ha hb hc,margin ht hs hq hd he hi⟩

end Coverage
end PositiveCycles
