/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.SharedZeros
import Mathlib.Tactic.Ring

/-! # Independent first-return signs in the normalized coordinates

On the left the common linear term has negative determinant. On
the right it has positive determinant. The mixed term has positive
determinant off the axes on both sides. Each sign holds for all
sufficiently small positive steps along the chosen direction.
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

namespace Shared

variable {m : Shared} {C D U V : Orbit} {H : Field} {u : ℝ}

private theorem rotates (hc : C ∈ Nest m.field (u,0)) (k : Point → ℝ)
    (hk : ∀ z ∈ C, 0 < k z)
    (he : ∀ z, cross (m.field.eval z) (H.eval z) = k z * z.2^2) :
    Rotates m.field H C := by
  let l : Line := ⟨0,1,0⟩
  have he' (z : Point) : l.eval z = z.2 := by simp [l, Line.eval, Line.linear]
  obtain ⟨z,hz,hv⟩ := hc.2.2.off_line (l := l) (Or.inr one_ne_zero) (he' _)
  rw [he'] at hv
  simp only [Rotates, he]
  exact ⟨fun x hx => mul_nonneg (hk x hx).le (sq_nonneg _),
    z,hz,mul_pos (hk z hz) (sq_pos_of_ne_zero hv)⟩

private theorem same (hc : C ∈ Nest m.field (u,0)) (hu : ∀ z ∈ C, z.1 ≠ 0) :
    Rotates m.field mixed C :=
  rotates hc (fun z => (m.a-m.b)*z.1^2)
    (fun z hz => mul_pos (sub_pos.mpr m.greater) (sq_pos_of_ne_zero (hu z hz)))
    (fun z => (m.determinants z.1 z.2).1)

private theorem fixed (hh : Allowed H) (r : ℝ) : Equilibrium H (r,0) := by
  rcases hh with rfl | rfl | rfl | rfl <;>
    simp [Equilibrium, mixed, vertical, Field.eval, Quad.eval, opposite, Quad.negate]

theorem choices (hc : C ∈ Nest m.field (m.u₁,0)) (hd : D ∈ Nest m.field (m.u₂,0))
    (s t : Bool) : ∃ H, Allowed H ∧ Equilibrium H (m.u₁,0) ∧ Equilibrium H (m.u₂,0) ∧
      Pushes m.field H C s ∧ Pushes m.field H D t := by
  obtain ⟨hl,hr⟩ := misses hc hd
  have h₁ := same hc (fun z hz => (hl z hz).ne)
  have h₂ := same hd (fun z hz => (hr z hz).ne')
  have h₃ : Rotates m.field (opposite vertical) C := by
    apply rotates hc (fun z => -((m.a-m.b)*z.1))
      (fun z hz => neg_pos.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr m.greater) (hl z hz)))
    intro z
    have hn (w y : Point) : cross w (-y) = -cross w y := by
      simp [cross]
      ring
    rw [opposite_eval, hn, neg_mul]
    exact congrArg Neg.neg (m.determinants z.1 z.2).2
  have h₄ : Rotates m.field vertical D :=
    rotates hd (fun z => (m.a-m.b)*z.1)
      (fun z hz => mul_pos (sub_pos.mpr m.greater) (hr z hz))
      (fun z => (m.determinants z.1 z.2).2)
  suffices ∃ H, Allowed H ∧ Pushes m.field H C s ∧ Pushes m.field H D t by
    obtain ⟨H,hh,hc',hd'⟩ := this
    exact ⟨H,hh,fixed hh _,fixed hh _,hc',hd'⟩
  cases s <;> cases t
  · exact ⟨opposite mixed, Or.inr (Or.inl rfl),
      by simpa [Pushes] using h₁, by simpa [Pushes] using h₂⟩
  · exact ⟨vertical, Or.inr (Or.inr (Or.inl rfl)), h₃,h₄⟩
  · exact ⟨opposite vertical, Or.inr (Or.inr (Or.inr rfl)), h₃,
      by simpa [Pushes] using h₄⟩
  · exact ⟨mixed, Or.inl rfl,h₁,h₂⟩

private theorem center {p : Point} {s : Bool}
    (W : ReturnWindow m.field C p U) (hh : Pushes m.field H C s) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Signed s (W.D (pencil m.field H r) 0) := by
  cases s
  · exact W.center_neg (h := H) hh
  · exact W.center_pos (h := H) hh

theorem displacements (hc : C ∈ Nest m.field (m.u₁,0)) (hd : D ∈ Nest m.field (m.u₂,0))
    (W : ReturnWindow m.field C (m.u₁,0) U) (X : ReturnWindow m.field D (m.u₂,0) V)
    (s t : Bool) : ∃ H, Allowed H ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      Signed s (W.D (pencil m.field H r) 0) ∧ Signed t (X.D (pencil m.field H r) 0) := by
  obtain ⟨H,hh,_,_,hx,hy⟩ := choices hc hd s t
  exact ⟨H,hh,(center W hx).and (center X hy)⟩

end Shared

end Coverage
end PositiveCycles
