/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Coverage.Degree
public import PositiveCycles.Coverage.SongChart
public import PositiveCycles.Four.Pull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Placing the four Songling images inside the open quadrant

The coordinate change is X = x + A and Y = x + y + 100A.
One sufficiently large translation works for all four compact images.
The first component points outwards at (0,99A).
-/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Coverage

namespace Degree

open Examples

variable {f : Field}

open Charts Four

def shear : Charts.Change where
  toFun z := (z.1,z.2-z.1)
  invFun z := (z.1,z.2+z.1)
  map_add' := by intros; ext <;> simp; ring
  map_smul' := by intros; ext <;> simp; ring
  left_inv := by intro z; simp
  right_inv := by intro z; simp

def shift (A : ℝ) : Point := (-A,-99*A)
def place (A : ℝ) := (frame shear (shift A)).symm
def model (A : ℝ) := pull shear (shift A) 1 song.field

theorem place_eval (A : ℝ) (z : Point) :
    place A z = (z.1+A,z.1+z.2+100*A) := by
  rw [place,frame_back]
  change ((z-shift A).1,(z-shift A).2+(z-shift A).1) = _
  ext <;> simp [shift]
  ring

theorem model_eval (A X Y : ℝ) :
    (model A).eval (X,Y) =
      let u := song.field.eval (X-A,Y-X-99*A)
      (u.1,u.2+u.1) := by
  have he : shift A + shear (X,Y) = (X-A,Y-X-99*A) := by
    change ((-A,-99*A) : Point) + (X,Y-X) = _
    ext <;> simp <;> ring
  rw [model,pull_eval,he,one_smul]
  rfl

theorem outside {A : ℝ} (hA : 1 < A) : ¬ Faces (model A) := by
  intro hf
  have hx : 0 ≤ ((model A).eval (0,99*A)).1 := hf.1 _ (by linarith)
  rw [model_eval,zero_sub,sub_zero,sub_self] at hx
  have he : song.field.P.eval (-A,0) = -A*(song.lam+10*A) := by
    simp [Data.field,Quad.eval,song]
    ring
  have ht : -1 < song.lam := by norm_num [song]
  exact (mul_neg_of_neg_of_pos (by linarith : -A < 0) (by linarith : 0 < song.lam+10*A)).not_ge
    (he ▸ (show 0 ≤ song.field.P.eval (-A,0) from hx))

private theorem place_all {C : Orbit} (hc : IsCompact C) :
    ∀ᶠ A in atTop, ∀ z ∈ place A '' C, Positive z := by
  have h : Continuous (fun z : Point => max (-z.1) (-(z.1+z.2))) := by fun_prop
  obtain ⟨B,hB⟩ := hc.bddAbove_image h.continuousOn
  filter_upwards [eventually_gt_atTop B, eventually_gt_atTop (0:ℝ)] with A ha ha'
  rintro _ ⟨x,hx,rfl⟩
  have hb : max (-x.1) (-(x.1+x.2)) ≤ B := hB (mem_image_of_mem _ hx)
  rw [place_eval]
  exact ⟨by linarith [(max_le_iff.mp hb).1], by linarith [(max_le_iff.mp hb).2]⟩

private theorem placed {C : Orbit} {p : Point} (hc : C ∈ Nest song.field p) :
    ∀ᶠ A in atTop, Around (model A).eval (place A '' C) (place A p) := by
  filter_upwards [place_all hc.1.1.compact] with A ha
  have h : place A '' C ∈ Nest (model A) (place A p) := pull_nest shear (shift A) song.field hc
  exact ⟨(as_quadratic _ _).mpr h.1,ha,h.2.1,h.2.2,
    fun z he hi => (unique_focus h.1.1).1.unique ⟨he,hi⟩ h.2⟩

theorem three_one : ∀ᶠ A in atTop, Split (model A).eval := by
  obtain ⟨C,D,hi,hn,hc,hd,_⟩ := song_distribution
  have h₁ : ∀ᶠ A in atTop, ∀ i, Around (model A).eval (place A '' C i) (place A 0) :=
    eventually_all.mpr fun i => placed (hc i)
  filter_upwards [h₁,placed hd] with A hA hD
  have hinj : Function.Injective (fun S : Orbit => place A '' S) :=
    Set.image_injective.mpr (place A).injective
  have hC := hA 0
  exact ⟨_,_,fun i => place A '' C i,place A '' D,
    (place A).injective.ne (show (0:Point) ≠ (0,1) by simp [Prod.ext_iff]),
    hC.2.2.2.1.positive hC.2.1,hD.2.2.2.1.positive hD.2.1,hinj.comp hi,
    fun i => hinj.ne (hn i),hA,hD⟩

theorem no_faces :
    ∃ f : Field, ¬ Faces f ∧ Split f.eval := by
  obtain ⟨A,ha,hs⟩ := ((eventually_gt_atTop (1:ℝ)).and three_one).exists
  exact ⟨model A,outside ha,hs⟩

end Degree

end Coverage
end PositiveCycles
