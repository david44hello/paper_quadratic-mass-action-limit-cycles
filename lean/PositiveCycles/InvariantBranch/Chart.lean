/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.InvariantBranch.Restoring
public import PositiveCycles.InvariantBranch.Disjoint
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # From a change of variables to a Liénard loop with a signed rate -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace InvariantBranch

open Examples

def Model.vertical (m : Model) (x y : ℝ) :=
  -(x-1)*m.h x + (x-m.b)*y - m.α*y^2

structure Chart (f : Field) (a : ℝ) where
  m : Model
  X : Point → ℝ
  Y : Point → ℝ
  r : Point → ℝ
  pos : ∀ z : Point, 0 < a*z.1 → 0 < X z
  good : ∀ z : Point, 0 < a*z.1 → 0 < rest f a z.1 → 0 < m.h (X z)
  sign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z : Point, 0 < a*z.1 → 0 < σ*r z
  inj : ∀ z w : Point, 0 < a*z.1 → 0 < a*w.1 → X z = X w → Y z = Y w → z = w
  x0 : X (a,0) = 1
  y0 : Y (a,0) = 0
  motion : ∀ {γ : ℝ → Point} {t : ℝ}, 0 < a*(γ t).1 → HasDerivAt γ (f.eval (γ t)) t →
    HasDerivAt (X ∘ γ) (r (γ t) * (X (γ t)*Y (γ t))) t ∧
    HasDerivAt (Y ∘ γ) (r (γ t) * m.vertical (X (γ t)) (Y (γ t))) t

namespace Chart

variable {f : Field} {a : ℝ} {C D : Orbit} (d : Chart f a)

def height (z : Point) := d.m.w (d.X z)*d.Y z - d.m.A (d.X z)
def point (z : Point) : Point := (d.X z,d.height z)
def speed (z : Point) := d.r z*d.X z/d.m.w (d.X z)

theorem injective {z w : Point} (hz : 0 < a*z.1) (hw : 0 < a*w.1)
    (he : d.point z = d.point w) : z = w := by
  have hx : d.X z = d.X w := congrArg Prod.fst he
  have hy : d.height z = d.height w := congrArg Prod.snd he
  unfold height at hy
  rw [hx] at hy
  exact d.inj z w hz hw hx (mul_left_cancel₀ (d.m.wp _).ne' (sub_left_inj.mp hy))

theorem equations {γ : ℝ → Point} {t : ℝ} (hz : 0 < a*(γ t).1)
    (hd : HasDerivAt γ (f.eval (γ t)) t) :
    HasDerivAt (d.X ∘ γ) (d.speed (γ t)*(d.height (γ t) + d.m.A (d.X (γ t)))) t ∧
    HasDerivAt (d.height ∘ γ) (-d.speed (γ t)*d.m.B (d.X (γ t))) t := by
  obtain ⟨hx,hy⟩ := d.motion hz hd
  have hu := d.pos _ hz
  have hw := (d.m.wp (d.X (γ t))).ne'
  constructor
  · convert hx using 1
    rw [height,sub_add_cancel,speed]
    field_simp
  · convert! (((d.m.dw hu).comp t hx).mul hy).sub ((d.m.dA hu).comp t hx) using 1
    simp only [speed,Model.vertical,Model.B,Model.D,Function.comp_apply]
    field_simp
    ring

theorem loop (hn : Normal f) (hc : C ∈ Nest f (a,0)) :
    Nonempty (Loop d.m (d.point '' C)) := by
  obtain ⟨σ,hσ,hsg⟩ := d.sign
  obtain ⟨γ,T,hγ,rfl⟩ := hc.1.1
  have h (t) : 0 < a*(γ t).1 := side hn hc _ (mem_range_self t)
  have hx (t) := d.pos _ (h t)
  refine ⟨⟨d.X ∘ γ,d.height ∘ γ,d.speed ∘ γ,T,σ,hσ,?_,hγ.1,hγ.2.1.comp d.X,
    hγ.2.1.comp d.height,fun t => (d.equations (h t) (hγ.2.2.1 t)).1,
    fun t => (d.equations (h t) (hγ.2.2.1 t)).2,?_,?_,hx,
    fun t => d.good _ (h t) (rest_pos hn hc (mem_range_self t))⟩⟩
  · intro t
    simp only [Function.comp_apply,speed,← mul_div_assoc,← mul_assoc]
    exact div_pos (mul_pos (hsg _ (h t)) (hx t)) (d.m.wp _)
  · change range (d.point ∘ γ) = _
    rw [range_comp]
  · intro t he he'
    have ha : a ≠ 0 := (axis hn hc).1
    have hp : d.height (a,0) = 0 := by simp [height,d.x0,d.y0,Model.A]
    have heq : d.point (γ t) = d.point (a,0) :=
      Prod.ext (he.trans d.x0.symm) (he'.trans hp.symm)
    exact hc.2.2.1 ⟨t,d.injective (h t) (mul_self_pos.mpr ha) heq⟩

include d in
theorem unique (hn : Normal f) (hc : C ∈ Nest f (a,0)) (hd : D ∈ Nest f (a,0)) : C = D := by
  by_contra hne
  have ha : a ≠ 0 := (axis hn hc).1
  have hp := d.good (a,0) (mul_self_pos.mpr ha) (positive_rest hn hc)
  rw [d.x0] at hp
  obtain ⟨g⟩ := d.loop hn hc
  obtain ⟨G⟩ := d.loop hn hd
  apply g.impossible G hp
  refine disjoint_left.mpr ?_
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  have h := d.injective (side hn hd _ hw) (side hn hc _ hz) he
  exact disjoint_left.mp (hc.1.1.disjoint hd.1.1 hne) hz (h ▸ hw)

end Chart

end InvariantBranch
end PositiveCycles
