/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Bounded height for the full collection of nested ovals -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Escape
open Real Set Filter Topology Turns

variable {φ ψ : ℝ → ℝ} {p q : ℝ} {S : Set ℝ}
    {b : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    {x X : ℝ → ℝ} {h j H L N K t W α m : ℝ}

theorem Slope.lower_bound (f : Slope φ p) (hp : 0 < p) :
    ∃ C, ∀ s ≥ (0:ℝ), -C ≤ φ s := by
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((f.limit.eventually (lt_mem_nhds hp)).and (eventually_ge_atTop (0:ℝ)))
  have ht := (hT T le_rfl).2
  obtain ⟨z,_,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht)
    (f.on_interval (le_refl 0))
  refine ⟨-φ z, fun s hs => ?_⟩
  rw [neg_neg]
  rcases le_total s T with h|h
  · exact hm ⟨hs,h⟩
  apply le_trans (hm (right_mem_Icc.mpr ht))
  have hu := f.lower (fun t hi => (hT t hi).1.le) ht (le_refl T) h
  linarith only [hu]

theorem Full.bottom_bound (f : Full φ h L x) {C r : ℝ}
    (hc : ∀ s ≥ (0:ℝ), -C ≤ φ s) (hw : 0 < W) (hr : 0 < r)
    (hi : Above φ W r) (hl : W < L) :
    h ≤ C + √((W+C)^2 + (r*W)^2) := by
  have hk := (neg_neg_of_pos f.bottom).trans hw
  have hu := (f.part hk.le).cap hw hr hi (left_mem_Icc.mpr hl.le)
  have he := (sq_le_sq₀ (f.nonneg W ⟨hk.le,hl.le⟩) (mul_pos hr hw).le).mpr hu
  have hm : MonotoneOn (fun w => half x w + C*w + w^2/2) (Icc (-h) L) := by
    apply Turns.inc ((f.ch.add (continuousOn_const.mul continuousOn_id)).add
      ((continuousOn_id.pow 2).div_const 2))
    intro w h'
    refine ⟨_,?_,((f.slope _ h').add ((hasDerivAt_id' w).const_mul C)).add
      (((hasDerivAt_id' w).pow 2).div_const 2)⟩
    have hz := hc _ (f.nonneg w (Ioo_subset_Icc_self h'))
    norm_num
    linarith only [hz]
  have hh := hm (left_mem_Icc.mpr (hk.trans hl).le) (show W ∈ Icc (-h) L from
    ⟨hk.le,hl.le⟩) hk.le
  simp only [f.zero,zero_add] at hh
  unfold half at hh
  have hu' : (h-C)^2 ≤ (W+C)^2 + (r*W)^2 := by linarith only [hh,he]
  have ht := (le_abs_self (h-C)).trans ((sqrt_sq_eq_abs _).symm.trans_le (sqrt_le_sqrt hu'))
  linarith only [ht]

theorem bounded_ovals (f : Slope φ p) (g : Slope ψ q)
    (hp : 2 < p) (hq : q < p) (hu : Stack φ S b u) (hv : Stack ψ S b v) :
    BddAbove S := by
  obtain ⟨W₀,ρ,_,_,_,_,_,c,_,hi,_⟩ := controls f g hp hq
  obtain ⟨C,hc⟩ := f.lower_bound (by linarith only [hp])
  let H := C + √((W₀+C)^2 + (ρ*W₀)^2)
  by_contra hn
  apply hn
  apply bounded_of_comparable f g hp hq
  intro W hw
  obtain ⟨R,hR,h⟩ : ∃ R ∈ S, max W W₀ < R := by
    by_contra! h
    exact hn ⟨max W W₀, fun _ hs => h _ hs⟩
  obtain ⟨hr,hr'⟩ := max_lt_iff.mp h
  have hH (L : ℝ) (hl : L ∈ S) (h : R < L) : b L ≤ H :=
    (hu.full _ hl).bottom_bound hc c.pos c.rho hi (hr'.trans h)
  obtain ⟨A,_,ha⟩ := stack_gap f hu hw hR hr hH
  obtain ⟨_,B,hb⟩ := stack_gap g hv hw hR hr hH
  refine ⟨A-B,R,?_⟩
  intro L hl N hn' ht ho
  refine ⟨u L,u N,v L,v N,hu.cut hl hn' ho hw,hv.cut hl hn' ho hw,?_⟩
  linarith only [(ha L hl N hn' ht ho).1,(hb L hl N hn' ht ho).2]

end PositiveCycles.Escape
