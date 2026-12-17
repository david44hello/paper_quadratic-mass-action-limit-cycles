/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Origin.Partition

/-! # A degree-ten homogeneous polynomial with the two reserves removed -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Charts.Origin

open PositiveCycles.Charts.Small

def B6 (X Y : ℝ) :=
  79348313858984*Y^6
    - 386157481630987*X*Y^5
    + 173752961643312*X^2*Y^4
    + 2052621644059726*X^3*Y^3
    + 1155303444978793*X^4*Y^2
    - 422240952787684*X^5*Y
    + 118584404816907*X^6

def B7 (X Y : ℝ) :=
  -79091090495331*Y^7
    + 386901161156146*X*Y^6
    - 265197078082705*X^2*Y^5
    - 1489006992842040*X^3*Y^4
    + 666324123861473*X^4*Y^3
    + 1006911578916518*X^5*Y^2
    - 1097036342189637*X^6*Y
    + 223584259408850*X^7

def B8 (X Y : ℝ) :=
  3980294089800*Y^8
    + 47651817375473*X*Y^7
    + 205595460297687*X^2*Y^6
    - 787461535889907*X^3*Y^5
    - 1809754407506238*X^4*Y^4
    + 183921214415742*X^5*Y^3
    + 1138620904757942*X^6*Y^2
    - 766751953817410*X^7*Y
    + 168517130183106*X^8

def B9 (X Y : ℝ) :=
  -3297518940*Y^9
    + 964526500*X*Y^8
    - 10954276239961*X^2*Y^7
    - 97357950944923*X^3*Y^6
    - 400642297248808*X^4*Y^5
    - 576064900309905*X^5*Y^4
    + 2606969009434*X^6*Y^3
    + 444313164832649*X^7*Y^2
    - 221338636905541*X^8*Y
    + 32811057153207*X^9

def B10 (X Y : ℝ) :=
  450803940*Y^10
    - 146515000*X*Y^9
    + 20286579160*X^2*Y^8
    - 1758173760*X^3*Y^7
    + 94670834300*X^4*Y^6
    - 18125644439*X^5*Y^5
    + 22503442681*X^6*Y^4
    - 146092958619*X^7*Y^3
    + 26763316203218*X^8*Y^2
    - 17864719254524*X^9*Y
    + 3585040607038*X^10

def high (X Y W : ℝ) :=
  B6 X Y*W^4 + B7 X Y*W^3 + B8 X Y*W^2 + B9 X Y*W + B10 X Y

end Charts.Origin
end PositiveCycles
