/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Intersections
public import PositiveCycles.Coefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing a degree drop on the second line -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

/-- A multiple of the square of the line through the two prescribed zeros. -/
def lineSquare (A h c : ℝ) : Quad :=
  ⟨A*c^2, 2*A*c*h, -2*A*c, A*h^2, -2*A*h, A⟩

def bump (f : Field) (h c : ℝ) : Field :=
  ⟨lineSquare (f.P.top (1,h)) h c, lineSquare (f.Q.top (1,h)) h c⟩

theorem lineSquare_eval (A h c : ℝ) (z : Point) :
    (lineSquare A h c).eval z = A * ((offset h c).eval z)^2 := by
  simp only [lineSquare, Quad.eval, offset, Line.eval, Line.linear]
  ring

theorem lineSquare_top (A h c : ℝ) (z : Point) :
    (lineSquare A h c).top z = A * (z.2 - h*z.1)^2 := by
  simp only [lineSquare, Quad.top]
  ring

theorem unchanged_leading (p : Quad) (h c s : ℝ) :
    (p.pencil (lineSquare (p.top (1,h)) h c) s).top (1,h) = p.top (1,h) := by
  rw [Quad.top_pencil, lineSquare_top]
  simp

theorem bump_second (f : Field) (h c s : ℝ) :
    second (pencil f (bump f h c) s) h c = second f h c := by
  simp only [second, pencil, bump, unchanged_leading]
  simp only [Quad.pencil, lineSquare]
  congr 1 <;> ring

variable {f : Field} {a b h c : ℝ}

theorem bump_fix {t : ℝ} (hz : Equilibrium f (axis h c t)) (s : ℝ) :
    Equilibrium (pencil f (bump f h c) s) (axis h c t) := by
  unfold Equilibrium at *
  rw [eval_pencil, hz]
  simp [bump, Field.eval, lineSquare_eval]

theorem Chord.strict_approx (H : Chord f a b h c) (hf : StrictFaces f)
    (ha : 0 < a) (hc : 0 ≤ c) (hp : 0 < h*a+c) (hq : 0 < h*b+c)
    (h₁ : 0 < f.det (axis h c a)) (h₂ : 0 < f.det (axis h c b)) :
    Approximable f (axis h c a) (axis h c b) := by
  let l := second f h c
  have hA := H.positive_leading hf ha hc
  obtain ⟨hl, hr⟩ := H.separates h₁ h₂
  obtain ⟨hs, t, ht, he⟩ := axis_intersection H.ordered hl hr
  by_cases hd : f.P.top l.dir ≠ 0
  · exact subset_closure (show f ∈ {g : Field | FourSimple g ∧ Equilibrium g (axis h c a) ∧
      Equilibrium g (axis h c b)} from
        ⟨H.four_simple rfl hA hs hl hr ht he hd (H.opening hf ha hc hp hq rfl hl hr), H.left, H.right⟩)
  have hz := not_ne_iff.mp hd
  apply mem_closure_of_tendsto (pencil_tendsto f (bump f h c))
  filter_upwards [self_mem_nhdsWithin] with s hpos
  change 0 < s at hpos
  let g := pencil f (bump f h c) s
  have Hg : Chord g a b h c := ⟨H.ordered, bump_fix H.left s, bump_fix H.right s⟩
  have hA' : 0 < g.P.top (1,h) := by
    simpa only [g, pencil, bump, unchanged_leading] using hA
  have hlead : 0 < g.P.top l.dir := by
    change 0 < (f.P.pencil (lineSquare (f.P.top (1,h)) h c) s).top l.dir
    rw [Quad.top_pencil, hz, zero_add, lineSquare_top]
    apply mul_pos hpos
    apply mul_pos hA
    apply sq_pos_of_pos
    change 0 < l.a - h * -l.b
    rw [mul_neg, sub_neg_eq_add]
    exact hs
  exact ⟨Hg.four_simple (bump_second f h c s).symm hA' hs hl hr ht he hlead.ne'
    (Or.inl hlead), Hg.left, Hg.right⟩

end PositiveCycles
