/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.ExampleLinks.Major
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact collected terms of the five polynomial remainders -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace ExampleLinks

open Examples

def energyTerms : Terms :=
  [((2,0),μ/2),((1,1),-μ/2),
   ((3,0),-32/3),((1,2),-6),((0,3),-7/3),
   ((4,0),24),((3,1),12),((1,3),30),((0,4),3/2)]

theorem energy_collected :
    Collected (fun u v => energy u v - rSq u v) 2 (1/1000) := by
  refine ⟨energyTerms,?_,?_,?_,?_⟩
  · norm_num [energyTerms,List.nodup_cons]
  · simp [energyTerms]
  · intro u v
    unfold energy
    simp only [value,energyTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · norm_num [major,energyTerms,μ,R]

def radialTerms : Terms :=
  [((2,0),μ),((1,1),-μ),
   ((3,0),-32),((1,2),-18),((0,3),-7),
   ((4,0),96),((3,1),48),((1,3),120),((0,4),6)]

theorem radial_collected :
    Collected (fun u v => directional energy u v u v - 2*rSq u v) 2 (1/1000) := by
  refine ⟨radialTerms,?_,?_,?_,?_⟩
  · norm_num [radialTerms,List.nodup_cons]
  · simp [radialTerms]
  · intro u v
    dsimp only
    rw [energy_direction]
    unfold energyU energyV rSq
    simp only [value,radialTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · norm_num [major,radialTerms,μ,R]

def rateTerms : Terms :=
  [((2,0),-μ^2/2),((1,1),μ^2/2),
   ((3,0),4*μ+μ^2),((2,1),-20*μ-μ^2),((1,2),11*μ),((0,3),13*μ/2),
   ((4,0),12*μ),((3,1),12*μ),((2,2),80*μ),((1,3),-98*μ),((0,4),-6*μ),
   ((5,0),-96-24*μ),((4,1),144+24*μ),((3,2),-696-180*μ),
   ((2,3),1068+168*μ),((1,4),-468+12*μ),((0,5),-6)]

set_option maxHeartbeats 800000 in
theorem rate_collected :
    Collected (fun u v => energyRate u v + μ*rSq u v - 24*(rSq u v)^2) 2 (μ/20) := by
  refine ⟨rateTerms,?_,?_,?_,?_⟩
  · norm_num [rateTerms,List.nodup_cons]
  · simp [rateTerms]
  · intro u v
    dsimp only
    rw [energyRate,energy_direction]
    unfold energyU energyV du dv rSq
    simp only [value,rateTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · norm_num [major,rateTerms,μ,R]

def angularTerms : Terms :=
  [((2,0),μ),((1,1),-μ),
   ((3,0),-8-2*μ),((2,1),12+2*μ),((1,2),-6),((0,3),-1)]

theorem angular_collected :
    Collected (fun u v => angularNumerator u v - 2*rSq u v) 2 (1/100) := by
  refine ⟨angularTerms,?_,?_,?_,?_⟩
  · norm_num [angularTerms,List.nodup_cons]
  · simp [angularTerms]
  · intro u v
    unfold angularNumerator du dv rSq
    simp only [value,angularTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · norm_num [major,angularTerms,μ,R]

def divergenceTerms : Terms :=
  [((1,0),-4*μ),((0,1),6*μ),((2,0),12*μ),((1,1),-12*μ),((1,2),-72)]

theorem divergence_collected :
    Collected (fun u v => modifiedDiv u v + μ - 48*rSq u v) 0 (μ/20) := by
  refine ⟨divergenceTerms,?_,?_,?_,?_⟩
  · norm_num [divergenceTerms,List.nodup_cons]
  · simp [divergenceTerms]
  · intro u v
    dsimp only
    rw [divergence_identity]
    simp only [value,divergenceTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · norm_num [major,divergenceTerms,μ,R]

theorem collected_sums :
    Collected (fun u v => energy u v - rSq u v) 2 (1/1000) ∧
    Collected (fun u v => directional energy u v u v - 2*rSq u v) 2 (1/1000) ∧
    Collected (fun u v => energyRate u v + μ*rSq u v - 24*(rSq u v)^2) 2 (μ/20) ∧
    Collected (fun u v => angularNumerator u v - 2*rSq u v) 2 (1/100) ∧
    Collected (fun u v => modifiedDiv u v + μ - 48*rSq u v) 0 (μ/20) :=
  ⟨energy_collected,radial_collected,rate_collected,angular_collected,divergence_collected⟩

end ExampleLinks
end PositiveCycles
