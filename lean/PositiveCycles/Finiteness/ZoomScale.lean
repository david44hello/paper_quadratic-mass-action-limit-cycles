/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.SpinPeriod
public import PositiveCycles.Examples.Repeat
public import PositiveCycles.Coverage.SectionTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # A fixed transverse section even at the linearization -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Magnify
open Set Filter Topology Plane Spin LocalFlow
open scoped ContDiff

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

variable {w v : Point} {γ : ℝ → Point} {t T : ℝ}

def up : Point := (0,1)

def resize (P : Quad) (z : Point) (r : ℝ) : Quad :=
  ⟨0,P.dx z,P.dy z,r*P.xx,r*P.xy,r*P.yy⟩

def scaled (f : Field) (z : Point) (r : ℝ) : Field :=
  ⟨resize f.P z r,resize f.Q z r⟩

def path (f : Field) (z : Point) (r : ℝ) :=
  flow (scaled f z r) up

structure Accumulation (f : Field) (z : Point) where
  r : ℕ → ℝ
  time : ℕ → ℝ
  base : ℝ
  period : ℝ
  distinct : Function.Injective r
  pos : ∀ n, 0 < r n
  r_lim : Tendsto r atTop (𝓝 base)
  t_lim : Tendsto time atTop (𝓝 period)
  duration : 0 < period
  images : ∀ n, ∃ γ, PeriodicSolution f γ (time n) ∧ γ 0 = z + r n • up ∧
    range γ ∈ Nest f z
  bounded : ∃ R : ℝ, ∀ n, ∀ t ∈ Icc (0:ℝ) period, ‖path f z (r n) t‖ ≤ R

variable {r : ℝ}

theorem up_ne : up ≠ 0 := by simp [up]

theorem smooth_coeffs (f : Field) (z : Point) :
    ContDiff ℝ ω (fun r => (scaled f z r).coeffs) := by
  apply ContDiff.prodMk
  all_goals
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [Quad.coeffs,scaled,resize] <;> fun_prop

theorem transversality (hf : Canonical f p q) (hz : z = p ∨ z = q) (r : ℝ) :
    cross ((scaled f z r).eval up) up ≠ 0 := by
  have h : z.1 ≠ 0 := Cherkas.focus_ne hf (GraphFrame.at_focus hz)
  simpa [cross,scaled,resize,Field.eval,up,Quad.eval,Quad.dy,hf.first] using h

theorem fixed (hf : Canonical f p q) (hz : z = p ∨ z = q) : Equilibrium f z := by
  rcases hz with rfl|rfl
  · exact hf.left
  exact hf.right

theorem rescale (hf : Equilibrium f z) (r : ℝ) (w : Point) :
    f.eval (z + r • w) = r • (scaled f z r).eval w := by
  have eq (P : Quad) (he : P.eval z = 0) :
      P.eval (z+r • w) = r * (resize P z r).eval w := by
    rw [Quad.along,he]
    simp only [Quad.top,Quad.slope,resize,Quad.eval]
    ring
  exact Prod.ext (eq _ (congrArg Prod.fst hf)) (eq _ (congrArg Prod.snd hf))

theorem recover (hf : Equilibrium f z) (hr : 0 < r)
    (hγ : PeriodicSolution f γ T) (h₀ : γ 0 = z + r • up) (t : ℝ) :
    z + r • path f z r t = γ t := by
  let η := fun t => r⁻¹ • (γ t-z)
  have hη (s : ℝ) : z + r • η s = γ s := by
    simp [η, smul_inv_smul₀ hr.ne']
  have he : Arc (scaled f z r) up t η := by
    refine ⟨by simp [η,h₀,inv_smul_smul₀ hr.ne'],?_⟩
    intro s _
    have hs := ((hγ.2.2.1 s).sub_const z).const_smul r⁻¹
    have ha := rescale hf r (η s)
    rw [hη] at ha
    rw [ha,inv_smul_smul₀ hr.ne'] at hs
    exact hs
  rw [path,he.value,hη]

theorem scaled_return (hf : Equilibrium f z) (hr : 0 < r)
    (hγ : PeriodicSolution f γ T) (h₀ : γ 0 = z + r • up) :
    path f z r T = up := by
  have hl := recover hf hr hγ h₀ T
  rw [show γ T = γ 0 by simpa using hγ.2.1 0,h₀] at hl
  exact smul_right_injective Point hr.ne' (add_left_cancel hl)

end PositiveCycles.Magnify
