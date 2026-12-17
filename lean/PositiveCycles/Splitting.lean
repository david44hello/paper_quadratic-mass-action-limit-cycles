/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Windows
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First-return sign tests and simultaneous local persistence -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

def Quad.negate (p : Quad) : Quad := ⟨-p.c, -p.x, -p.y, -p.xx, -p.xy, -p.yy⟩
def opposite (h : Field) : Field := ⟨h.P.negate, h.Q.negate⟩

@[simp] theorem opposite_opposite (h : Field) : opposite (opposite h) = h := by
  simp [opposite, Quad.negate]

@[simp] theorem opposite_eval (h : Field) (z : Point) : (opposite h).eval z = -h.eval z := by
  ext <;> simp [Field.eval, Quad.eval, opposite, Quad.negate] <;> ring

@[simp] theorem opposite_pencil (f h : Field) (t : ℝ) :
    pencil f (opposite h) (-t) = pencil f h t := by
  simp [pencil, opposite, Quad.pencil, Quad.negate]

def Pushes (f h : Field) (C : Orbit) (s : Bool) : Prop :=
  if s then Rotates f h C else Rotates f (opposite h) C

def Splits (f : Field) (C : Orbit) (p : Point) (s : Bool) : Prop :=
  ∀ h : Field, Pushes f h C s → ∀ᶠ t : ℝ in 𝓝[>] 0, PairPersists (pencil f h t) p

variable {f h : Field} {C U : Orbit} {p : Point}

theorem eventually_signed {D : ℝ → ℝ} {a : ℝ} (hD : HasDerivAt D a 0)
    (hz : D 0 = 0) (ha : 0 < a) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < D t := by
  filter_upwards [hD.tendsto_slope_zero_right.eventually (lt_mem_nhds ha),
    self_mem_nhdsWithin] with t ht ht₀
  change 0 < t⁻¹ • (D (0+t) - D 0) at ht
  rw [zero_add, hz, sub_zero, smul_eq_mul] at ht
  exact pos_of_mul_pos_right ht (inv_nonneg.mpr (show 0 < t from ht₀).le)

namespace ReturnWindow
variable (W : ReturnWindow f C p U)

theorem center_pos (hh : Rotates f h C) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < W.D (pencil f h t) 0 := by
  obtain ⟨a, ha, hD⟩ := W.variation h hh
  exact eventually_signed hD (by simpa using W.fixed) ha

theorem center_neg (hh : Rotates f (opposite h) C) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, W.D (pencil f h t) 0 < 0 := by
  obtain ⟨a, ha, hD⟩ := W.variation (opposite h) hh
  have he : HasDerivAt (fun t => -W.D (pencil f h t) 0) a 0 := by
    have hn : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).fun_neg
    have hd := hD.scomp_of_eq 0 hn (neg_zero.symm)
    simpa [Function.comp_def, smul_eq_mul] using hd.fun_neg
  simpa only [neg_pos] using eventually_signed he (by simp [W.fixed]) ha

theorem left_negative (hl : W.D f (-W.r) < 0) (hr : W.D f W.r < 0) :
    Splits f C p true := by
  intro H hh
  have he := pencil_tendsto f H
  filter_upwards [he.eventually W.two, he.eventually (W.endpoint_continuous.1.eventually
    (gt_mem_nhds hl)), he.eventually (W.endpoint_continuous.2.eventually (gt_mem_nhds hr)),
    W.center_pos (h := H) hh] with t ht hl' hr' hc
  exact ht (mul_neg_of_neg_of_pos hl' hc) (mul_neg_of_pos_of_neg hc hr')

theorem left_positive (hl : 0 < W.D f (-W.r)) (hr : 0 < W.D f W.r) :
    Splits f C p false := by
  intro H hh
  have he := pencil_tendsto f H
  filter_upwards [he.eventually W.two, he.eventually (W.endpoint_continuous.1.eventually
    (lt_mem_nhds hl)), he.eventually (W.endpoint_continuous.2.eventually (lt_mem_nhds hr)),
    W.center_neg (h := H) hh] with t ht hl' hr' hc
  exact ht (mul_neg_of_pos_of_neg hl' hc) (mul_neg_of_neg_of_pos hc hr')

include W in
theorem dichotomy : PersistsIn f p U ∨ ∃ s, Splits f C p s := by
  rcases lt_or_gt_of_ne W.endpoints.1 with hl | hl <;>
    rcases lt_or_gt_of_ne W.endpoints.2 with hr | hr
  · exact Or.inr ⟨true, W.left_negative hl hr⟩
  · exact Or.inl (W.one (mul_neg_of_neg_of_pos hl hr))
  · exact Or.inl (W.one (mul_neg_of_pos_of_neg hl hr))
  · exact Or.inr ⟨false, W.left_positive hl hr⟩

end ReturnWindow

theorem pair_or_split (r : ReturnTheory) (hn : ¬(Nest f p).Subsingleton) :
    PairPersists f p ∨ ∃ C ∈ Nest f p, ∃ s, Splits f C p s := by
  obtain ⟨C, hC, D, hD, hne⟩ := Set.not_subsingleton_iff.mp hn
  obtain ⟨U, V, hu, hv, hcu, hdv, huv⟩ := hC.1.1.separate hD.1.1 hne
  obtain ⟨w⟩ := r f C p U hC hu hcu
  obtain ⟨w'⟩ := r f D p V hD hv hdv
  rcases w.dichotomy with hc | hc
  · rcases w'.dichotomy with hd | hd
    · exact Or.inl (hc.pair hd huv)
    · exact Or.inr ⟨D, hD, hd⟩
  · exact Or.inr ⟨C, hC, hc⟩

end PositiveCycles
