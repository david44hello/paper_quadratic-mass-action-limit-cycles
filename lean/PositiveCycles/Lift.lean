/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Triangle

/-! # Existence and uniqueness of the integer winding on a triangle -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Triangle
open scoped unitInterval
open Real

variable {f : Field} {R : ℝ} {n : ℤ}

@[simp] theorem value_re (f : Field) (p : Point) : (value f p).re = f.P.eval p := by
  simp [value]

@[simp] theorem value_im (f : Field) (p : Point) : (value f p).im = f.Q.eval p := by
  simp [value]

theorem nonzero {p : Point} (h : ¬ Equilibrium f p) : value f p ≠ 0 := by
  intro e
  apply h
  exact Prod.ext (by simpa [Field.eval] using congrArg Complex.re e)
    (by simpa [Field.eval] using congrArg Complex.im e)

theorem branch_exists {p : I → Point} (hp : Continuous p) (h : ∀ t, ¬ Equilibrium f (p t))
    {a : ℂ} (ha : Complex.exp a = value f (p 0)) : ∃ g, Branch f p a g := by
  have hv : Continuous (fun t => value f (p t)) := by unfold value Quad.eval; fun_prop
  let path : C(I, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨_, nonzero (h t)⟩, hv.subtype_mk _⟩
  obtain ⟨g, he, hg⟩ := Complex.isCoveringMap_exp.exists_path_lifts path a (Subtype.ext ha.symm)
  exact ⟨g, hg, fun t => congrArg Subtype.val (congrFun he t)⟩

theorem Branch.unique {p : I → Point} {a : ℂ} {g k : C(I, ℂ)}
    (hg : Branch f p a g) (hk : Branch f p a k) : g = k := by
  apply DFunLike.coe_injective
  refine Complex.isCoveringMap_exp.eq_of_comp_eq g.continuous k.continuous ?_ 0
    (hg.1.trans hk.1.symm)
  exact funext fun t => Subtype.ext ((hg.2 t).trans (hk.2 t).symm)

theorem Winds.unique {m : ℤ} (hn : Winds f R n) (hm : Winds f R m) : n = m := by
  obtain ⟨b, d, l, hb, hd, hl, he⟩ := hn
  obtain ⟨b', d', l', hb', hd', hl', he'⟩ := hm
  obtain rfl := hb.unique hb'
  obtain rfl := hd.unique hd'
  obtain rfl := hl.unique hl'
  have eq : (n : ℝ) * (2 * π) = (m : ℝ) * (2 * π) := add_left_cancel (he.symm.trans he')
  exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' eq

theorem winds_unique (f : Field) (R : ℝ) (h : Regular f R) : ∃! n, Winds f R n := by
  have hx : bottom R 0 = 0 := by simp [bottom]
  have hy : left R 0 = 0 := by simp [left]
  have hi : diagonal R 0 = bottom R 1 := by simp [diagonal, bottom]
  have hj : diagonal R 1 = left R 1 := by ext <;> simp [diagonal, left]
  have ho := Complex.exp_log (nonzero (show ¬ Equilibrium f 0 from hx ▸ h.1 0))
  obtain ⟨b, hb⟩ := branch_exists (by unfold bottom; fun_prop) h.1 (hx.symm ▸ ho :
    Complex.exp (Complex.log (value f 0)) = value f (bottom R 0))
  obtain ⟨d, hd⟩ := branch_exists (by unfold diagonal; fun_prop) h.2.1
    (show Complex.exp (b 1) = value f (diagonal R 0) by rw [hi, hb.2])
  obtain ⟨l, hl⟩ := branch_exists (by unfold left; fun_prop) h.2.2
    (show Complex.exp (Complex.log (value f 0)) = value f (left R 0) by rw [hy, ho])
  have he : Complex.exp (d 1) = Complex.exp (l 1) := by rw [hd.2, hl.2, hj]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hw : Winds f R n := ⟨b, d, l, hb, hd, hl, by rw [hn]; simp⟩
  exact ⟨n, hw, fun _ hw' => hw'.unique hw⟩

end Triangle
end PositiveCycles
