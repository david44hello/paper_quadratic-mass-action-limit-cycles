/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Examples.Derivatives
import Mathlib.Tactic.Ring

/-! # Cancellation in the normalized polynomial remainders -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Examples

def cubic (x y : ℝ) : ℝ := -(32/3)*x^3-6*x*y^2-7/3*y^3
def quartic (x y : ℝ) : ℝ := 24*x^4+12*x^3*y+30*x*y^3+3/2*y^4

def errEnergy (x y r : ℝ) : ℝ :=
  μ/2*(x^2-x*y) + r*cubic x y + r^2*quartic x y

def errRadial (x y r : ℝ) : ℝ :=
  μ*(x^2-x*y) + 3*r*cubic x y + 4*r^2*quartic x y

def quadraticV (x y : ℝ) : ℝ := -(8*x^2)+12*x*y-6*y^2
def fourthU (x y : ℝ) : ℝ := 96*x^3+36*x^2*y+30*y^3
def fourthV (x y : ℝ) : ℝ := 12*x^3+90*x*y^2+6*y^3

def errRate (x y r : ℝ) : ℝ :=
  r^3 * (fourthU x y*y^2+fourthV x y*quadraticV x y) +
  μ*r*((x-(1/2)*y)*y^2 - (1/2)*x*quadraticV x y - 2*x*y*(x-y)) +
  μ*(-(μ/2)*x+r*(-(12*x*y)-7*y^2)+r^2*fourthV x y)*(x-y)*(1-2*r*x)

def errAngular (x y r : ℝ) : ℝ :=
  r*(x*quadraticV x y-y^3) + μ*x*(x-y)*(1-2*r*x)

theorem energy_scale (x y r : ℝ) :
    energy (r*x) (r*y) - rSq (r*x) (r*y) = r^2 * errEnergy x y r := by
  unfold energy errEnergy cubic quartic
  ring

theorem radial_scale (x y r : ℝ) :
    directional energy (r*x) (r*y) (r*x) (r*y) - 2*rSq (r*x) (r*y) = r^2 * errRadial x y r := by
  rw [energy_direction]
  unfold energyU energyV rSq errRadial cubic quartic
  ring

theorem rate_scale (x y r : ℝ) :
    energyRate (r*x) (r*y) + μ*rSq (r*x) (r*y) - 24*(rSq (r*x) (r*y))^2 =
      r^2 * errRate x y r := by
  rw [energyRate,energy_direction]
  unfold energyU energyV du dv rSq errRate fourthU fourthV quadraticV
  ring

theorem angular_scale (x y r : ℝ) :
    angularNumerator (r*x) (r*y) - 2*rSq (r*x) (r*y) = r^2 * errAngular x y r := by
  unfold angularNumerator du dv rSq errAngular quadraticV
  ring

end PositiveCycles.Examples
