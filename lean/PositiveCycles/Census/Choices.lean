/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Test

/-! # Finite representatives for each nonzero oriented reaction direction -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

abbrev Sites := Block Site
abbrev Products := Block Complex

def choices : Site → List Complex := ![
  [(1,0),(0,1),(1,1),(2,1),(1,2)],
  [(0,0),(0,1),(2,0),(1,1),(0,2),(2,1),(0,3)],
  [(0,0),(1,0),(2,0),(1,1),(0,2),(3,0),(1,2)],
  [(1,0),(0,1),(1,1),(3,0),(2,1),(1,2),(0,3)],
  [(0,0),(1,0),(0,1),(2,0),(0,2),(3,0),(2,1),(1,2),(0,3)],
  [(1,0),(0,1),(1,1),(3,0),(2,1),(1,2),(0,3)]]

def supports : List Sites := [
  ⟨0,1,2,3⟩,⟨0,1,2,4⟩,⟨0,1,2,5⟩,⟨0,1,3,4⟩,⟨0,1,3,5⟩,
  ⟨0,1,4,5⟩,⟨0,2,3,4⟩,⟨0,2,3,5⟩,⟨0,2,4,5⟩,⟨0,3,4,5⟩,
  ⟨1,2,3,4⟩,⟨1,2,3,5⟩,⟨1,2,4,5⟩,⟨1,3,4,5⟩,⟨2,3,4,5⟩]

def reaction (i : Site) (p : Complex) : Z :=
  ((p.1:ℤ)-(source i).1,(p.2:ℤ)-(source i).2)

def data (s : Sites) (p : Products) : Data :=
  ⟨s.zip reaction p,s.map fun i => ((source i).1:ℤ),s.map fun i => ((source i).2:ℤ)⟩

def diagram (s : Sites) (p : Products) : Diagram := fun i =>
  if i = s.a then p.a else if i = s.b then p.b else if i = s.c then p.c
  else if i = s.d then p.d else source i

def number (i : Complex) : ℕ := 4*i.1 + i.2
def code (d : Diagram) : ℕ :=
  number (d 0) + 16*(number (d 1) + 16*(number (d 2) + 16*(number (d 3) +
    16*(number (d 4) + 16*number (d 5)))))

def selected (d : Diagram) : Bool := decide (code d ≤ code (exchange d))

def judge (s : Sites) (p : Products) : Label :=
  if selected (diagram s p) then test (data s p) else .reject

end Census
end PositiveCycles
