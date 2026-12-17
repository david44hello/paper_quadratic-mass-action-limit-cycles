/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Located
public import PositiveCycles.Distribution
public import PositiveCycles.AffinePair
import Mathlib.Tactic.Ring

/-! # Quadratic perturbations along a fixed isocline direction -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Weighted

variable {f : Field} {a b h c : ℝ} {p q : Point} {m : Line}

def unit : Line := ⟨0,0,1⟩
def horizontal : Line := ⟨1,0,0⟩
def vertical : Line := ⟨0,1,0⟩

def term (h c : ℝ) (m : Line) (A : ℝ) : Quad :=
  ⟨-A*c*m.c, -A*(h*m.c+c*m.a), A*(m.c-c*m.b), -A*h*m.a, A*(m.a-h*m.b), A*m.b⟩

def direction (h c : ℝ) (m : Line) (f : Field) : Field :=
  ⟨term h c m (f.P.top (1,h)),term h c m (f.Q.top (1,h))⟩

def move (h c : ℝ) (m : Line) (t : ℝ) (f : Field) :=
  pencil f (direction h c m f) t

theorem formula (h c : ℝ) (m : Line) (A : ℝ) (z : Point) :
    (term h c m A).eval z = m.eval z * ((offset h c).eval z * A) := by
  simp only [term, Quad.eval, Line.eval, Line.linear, offset]
  ring

theorem unchanged (h c : ℝ) (m : Line) (P : Quad) (t : ℝ) :
    (P.pencil (term h c m (P.top (1,h))) t).top (1,h) = P.top (1,h) := by
  rw [Quad.top_pencil]
  simp only [term,Quad.top]
  ring

theorem same_line (h c : ℝ) (m : Line) (f : Field) (t : ℝ) :
    second (move h c m t f) h c = second f h c := by
  simp only [second,move,pencil,direction,unchanged]
  simp only [Quad.pencil,term]
  congr 1 <;> ring

theorem move_chord (H : Chord f a b h c) (m : Line) (t : ℝ) :
    Chord (move h c m t f) a b h c := by
  have he (s : ℝ) : (move h c m t f).eval (axis h c s) = f.eval (axis h c s) := by
    simp [move,pencil,direction,Field.eval,formula]
  exact ⟨H.ordered,(he a).trans H.left,(he b).trans H.right⟩

theorem move_continuous (h c : ℝ) (m : Line) (t : ℝ) : Continuous (move h c m t) := by
  have he : (move h c m t) = (fun f => Charts.sample ((move h c m t f).eval)) :=
    funext fun _ => (Charts.sample_eval _).symm
  rw [he]
  apply Charts.continuous_sample
  intro z
  simp only [move,pencil,direction,Field.eval,Quad.top,Quad.eval]
  fun_prop

theorem compatible (H : Chord f a b h c) (hf : StrictFaces f)
    (ha : 0 < a) (hc : 0 ≤ c) (hp : 0 < h*a+c) (hq : 0 < h*b+c)
    (dp : 0 < f.det (axis h c a)) (dq : 0 < f.det (axis h c b)) :
    (∀ t, Approximable (move h c unit t f) (axis h c a) (axis h c b)) ∨
    (∀ t, Approximable (move h c horizontal t f) (axis h c a) (axis h c b)) ∨
    (∀ t, Approximable (move h c vertical t f) (axis h c a) (axis h c b)) := by
  obtain ⟨hl,hr⟩ := H.separates dp dq
  have hA := H.positive_leading hf ha hc
  have hgood (m : Line) (t : ℝ) (hw :
      0 < (move h c m t f).P.top (second f h c).dir ∨
        ∃ z, (second f h c).eval z = 0 ∧ 0 < (move h c m t f).P.eval z) :
      Approximable (move h c m t f) (axis h c a) (axis h c b) := by
    apply (move_chord H m t).approx_opening
    · simpa only [move,pencil,direction,unchanged] using hA
    · rwa [same_line]
    · rwa [same_line]
    · rwa [same_line]
  rcases H.opening_location hf ha hc hp hq rfl hl hr with h₁ | ⟨y,hy,h₂⟩ | ⟨x,hx,h₃⟩
  · left
    intro t
    apply hgood
    left
    simp only [move,pencil,direction,Quad.top_pencil]
    simpa [term,unit,Quad.top] using h₁
  · right; left
    intro t
    apply hgood
    exact Or.inr ⟨_,hy,by simpa [move,pencil,direction,formula,horizontal,Line.eval,Line.linear] using h₂⟩
  · right; right
    intro t
    apply hgood
    exact Or.inr ⟨_,hx,by simpa [move,pencil,direction,formula,vertical,Line.eval,Line.linear] using h₃⟩

end Weighted
end PositiveCycles
