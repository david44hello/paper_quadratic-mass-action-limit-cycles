/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Definitions
public import Mathlib.Analysis.Complex.Basic

/-! # Projectively finite and transverse complex intersections of a real quadratic pair -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Conics

abbrev Z := ℂ × ℂ
def eval (p : Quad) (z : Z) : ℂ :=
  p.c + p.x*z.1 + p.y*z.2 + p.xx*z.1^2 + p.xy*z.1*z.2 + p.yy*z.2^2
def top (p : Quad) (z : Z) : ℂ := p.xx*z.1^2 + p.xy*z.1*z.2 + p.yy*z.2^2
def dx (p : Quad) (z : Z) : ℂ := p.x + 2*p.xx*z.1 + p.xy*z.2
def dy (p : Quad) (z : Z) : ℂ := p.y + p.xy*z.1 + 2*p.yy*z.2
def common (f : Field) (z : Z) := eval f.P z = 0 ∧ eval f.Q z = 0
def jac (f : Field) (z : Z) := dx f.P z * dy f.Q z - dy f.P z * dx f.Q z
def NoInfinity (f : Field) : Prop := ∀ z, top f.P z = 0 → top f.Q z = 0 → z = 0
def Transverse (f : Field) : Prop := ∀ z, common f z → jac f z ≠ 0
def Four (f : Field) : Prop :=
  ∃ E : Finset Z, E.card = 4 ∧ ∀ z, common f z ↔ z ∈ E
def examplePair : Field := ⟨⟨-1,0,0,1,0,0⟩,⟨-1,0,0,0,0,1⟩⟩

end Conics

structure Generic (f : Field) : Prop where
  infinity : Conics.NoInfinity f
  transverse : Conics.Transverse f
  four : Conics.Four f

end PositiveCycles
