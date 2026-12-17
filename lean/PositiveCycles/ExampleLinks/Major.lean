/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Majorants
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The finite coefficient majorant after division by a power of the radius -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace ExampleLinks

open Examples

abbrev Terms := List ((ℕ × ℕ) × ℝ)
def value (L : Terms) (u v : ℝ) :=
  (L.map (fun a => a.2*u^a.1.1*v^a.1.2)).sum
def major (L : Terms) (h : ℕ) (b : ℝ) :=
  (L.map (fun a => |a.2| * 2^a.1.2*b^(a.1.1+a.1.2-h))).sum
def Collected (F : ℝ → ℝ → ℝ) (h : ℕ) (bound : ℝ) :=
  ∃ L : Terms, (L.map Prod.fst).Nodup ∧ (∀ a ∈ L, h ≤ a.1.1+a.1.2) ∧
    (∀ u v, F u v = value L u v) ∧ major L h R < bound

theorem monomial {i j h : ℕ} {u v r b : ℝ} (hd : h ≤ i+j)
    (hr : 0 < r) (hb : r ≤ b) (hu : |u| ≤ r) (hv : |v| ≤ 2*r) (a : ℝ) :
    |a*u^i*v^j| ≤ |a| * 2^j*b^(i+j-h)*r^h := by
  calc
    _ ≤ |a| * r^i*(2*r)^j :=
      Bounds.mul (Bounds.mul (Bounds.const _) (Bounds.pow hu i)) (Bounds.pow hv j)
    _ = |a| * 2^j*r^(i+j-h)*r^h := by
      rw [mul_pow,mul_assoc (|a| * _),← pow_add,Nat.sub_add_cancel hd,pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hb _) (by positivity)) (by positivity)

theorem major_bound {L : Terms} {h : ℕ} {u v r b : ℝ}
    (hl : ∀ a ∈ L, h ≤ a.1.1+a.1.2) (hr : 0 < r) (hb : r ≤ b)
    (hu : |u| ≤ r) (hv : |v| ≤ 2*r) :
    |value L u v| / r^h ≤ major L h b := by
  rw [div_le_iff₀ (pow_pos hr h)]
  induction L with
  | nil => simp [value,major]
  | cons a L ih =>
    have hm := monomial (hl a List.mem_cons_self) hr hb hu hv a.2
    have ht := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    simp only [value,major,List.map_cons,List.sum_cons,add_mul]
    exact (abs_add_le _ _).trans (add_le_add hm ht)

end ExampleLinks
end PositiveCycles
