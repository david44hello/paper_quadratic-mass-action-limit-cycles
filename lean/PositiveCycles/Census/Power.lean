/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Flux
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Expanding a field and its scaled derivatives over the six possible sources -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

def X (i : Site) : ℝ := (source i).1
def Y (i : Site) : ℝ := (source i).2
def power (z : Point) (i : Site) := z.1^(source i).1*z.2^(source i).2

def expand (f : Field) (u : Site → ℝ) := ∑ i, u i • coeffAt f i

theorem power_pos {z : Point} (hz : Positive z) (i : Site) : 0 < power z i :=
  mul_pos (pow_pos hz.1 _) (pow_pos hz.2 _)

theorem power_one (i : Site) : power (1,1) i = 1 := by simp [power]

theorem unroll {M : Type} [AddCommMonoid M] (f : Site → M) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  simp [Site,Fin.sum_univ_succ]

theorem expanded (f : Field) (z : Point) : expand f (power z) = f.eval z := by
  rw [expand,unroll]
  ext <;> norm_num [coeffAt,Quad.coeffs,Field.eval,Quad.eval,power,source] <;> ring

theorem scaledX (f : Field) (z : Point) :
    expand f (power z * X) = (z.1*f.P.dx z,z.1*f.Q.dx z) := by
  rw [expand,unroll]
  ext <;> norm_num [coeffAt,Quad.coeffs,Quad.dx,power,X,source] <;> ring

theorem scaledY (f : Field) (z : Point) :
    expand f (power z * Y) = (z.2*f.P.dy z,z.2*f.Q.dy z) := by
  rw [expand,unroll]
  ext <;> norm_num [coeffAt,Quad.coeffs,Quad.dy,power,Y,source] <;> ring

theorem jacobian (f : Field) (z : Point) :
    cross (expand f (power z * X)) (expand f (power z * Y)) = z.1*z.2*f.det z := by
  rw [scaledX,scaledY]
  simp only [cross,Field.det]
  ring

end Census
end PositiveCycles
