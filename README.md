# Three or more positive limit cycles in a planar quadratic mass-action system surround the same equilibrium

Dave Goel · Version 1.91 · December 11, 2026

[Read the paper](paper/Goel_limit_cycles_v1.91.pdf) · [LaTeX source](paper/Goel_limit_cycles_v1.91.tex)

How can the limit cycles of a planar quadratic mass-action system be distributed among its equilibria? We prove that if cycles in the open positive quadrant surround two different equilibria, exactly one surrounds each, even when the cycles are nonhyperbolic. Thus any three or more positive limit cycles surround the same equilibrium. Building on Zegeling's distribution theorems for quadratic fields, we obtain the result from the signs of the vector field on the axes, without prescribing the number of equilibria. We give rigorous enclosures for the two cycles of an eleven-reaction network with rational rates and show that eight reactions suffice for one positive cycle around each of two equilibria.

## Reproducing the calculations

Download the [verification archive](supplement/quadratic-kinetics-companion-v1.1.tar.gz) and its [SHA-256 checksum](supplement/quadratic-kinetics-companion-v1.1.tar.gz.sha256) into the same directory. Run the commands below with Python 3.10 or newer, assertions enabled and SymPy installed.

```sh
sha256sum -c quadratic-kinetics-companion-v1.1.tar.gz.sha256
tar -xzf quadratic-kinetics-companion-v1.1.tar.gz
cd quadratic-kinetics-companion-v1.1
python3 replay.py
```

The replay checks 16 file digests and compares the outputs of five programs against the recorded results. For just the exact checks, use `python3 replay.py --exact-only`. The supplement covers the eleven-reaction example. Section 5.2 of the paper gives the eight-reaction construction. The numerical survey is exploratory.

Copyright © 2026 Dave Goel. All rights reserved.
