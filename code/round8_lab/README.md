# round8_lab

Computations for Part VIII of `paper/manuscript.pdf` (Section 20). Notation: a ring has inner and outer radius R − w and R, N turns, gap p, λ = wN/R; ψ is the offset of the second arm.

Requirements: `numpy`, `mpmath`, `sympy`, `python-flint`; for the `s4_*` scripts and `s2_hairpin.py finder` also the exact square finder (`cargo build --release` in `code/square_finder`). Run each script in this directory; `../round7_lab` must be there. "Certified" means ball arithmetic (Arb) with at least 128 bits. Every certified script starts with controls (circle, ellipse, 42-gon) and has controls that must fail; it prints `PASS` or `FAIL` and returns 0 only if everything passed.

## Stage 2: round rings

| script | modes | what it shows | method |
|---|---|---|---|
| `s2_free.py` | `range N s0 λ1 λ2`, `map`, `large`, `controls` | two arms of constant speed have **no** square of any size: ψ = π: N = 8, λ in [0.001, 1.7839]; N = 12, [0.05, 1.849]. ψ = π/2, N = 8: [0.001, 0.9428]. ψ = 2π/3, N = 8: [0.05, 0.6686] | certified |
| `s2_diag.py` | – | windows for squares with two vertices on each of two turns (used by `s2_lib.py`) | certified |
| `s2_squares.py` | `thresholds`, `special` | first squares as λ grows, for six offsets; offsets with squares at tiny λ | squares certified, ends of windows floating point |
| `s2_hairpin.py` | `radial`, `shapes`, `finder`, `laws` | every tested way to join the two arms, or to leave the ring, gives a square with a vertex on the joining arc | squares certified; `laws` floating point |
| `s2_law.py` | `junction`, `free` | a change of the speed creates squares at the junction; no squares for a second law with fixed κ | certified |
| `s2_stack.py` | `exclude`, `cross`, `arcs` | rings with ratio of radii ≥ 3 and w ≤ 0.195 R share no square; critical ratio 1 + √2; squares below it | certified |
| `s2_sweep.py` | `sweep`, `real`, `refuse` | N turns of both arms of Fermat's double spiral replaced by two radial bridges: for five pairs (n0, N) and **every** angle of a full turn there is a square with one vertex on a bridge, although the spiral has none | certified, Krawczyk with parameter |
| `s2_turnback.py` | – | test of the construction in the proof of Theorem 20.22 with random joining paths | floating point |
| `s2_twoarm.py` | – | test of the identities and the expansion in the proof of Theorem 20.25 | 60 digits, not certified |

## Stage 3: turns that are not round

| script | modes | what it shows | method |
|---|---|---|---|
| `s3_parallel.py` | `law`, `squares`, `kill`, `second`, `rounded` | squares between parallel turns of an ellipse, two rounded rectangles and a fourfold curve, down to p = 10^(−5); a slope for which two turns do not suffice | squares certified, `law` and `kill` floating point |
| `s3_parallel_cas.py` | – | the expansion of the defect (a check; the proof is by hand) | computer algebra |
| `s3_parallel_gap.py` | – | gaps that change from turn to turn | floating point scan |
| `s3b_theorem.py` | `cases`, `refuse`, `limits` | **no** square on thin rings around a curve that is not a circle, for 13 shapes and growth rates of the gap, each for **all** N at once under a bound for pN² that depends on the case (between 3/40 and 150) (**used in the proof** of Proposition 20.37) | certified |
| `s3b_direct.py` | `main`, `part`, `controls` | the same for single arms with N = 3, 4, 6, 8 turns, without the reduction (109, 219, 622, 1349 patterns of turns) | certified, 160 bits |
| `s3b_exist.py` | `scan`, `certify`, `other` | which squares appear when pN² grows, and for gaps that violate the hypotheses | `scan` floating point, squares certified |
| `s3c_rough.py` | `controls`, `squares`, `limit i j`, `refute seed` | dense homothetic spirals with rough shapes (Weierstrass series with exponent ≤ ½, Takagi type, notches, with and without symmetry): squares for partial sums; for 28 of 28 shapes a certificate for the full series, every pitch 0 < p ≤ p\* and every arm with enough turns; random shapes | certified, 160 bits; the search in `squares` is floating point. Independent check of a special case of Theorem 20.50 |

## Stage 4: conformal against polygonal pruning

| script | modes | what it shows | method |
|---|---|---|---|
| `s4_controls.py` | – | the Riemann map against known formulas (disc, ellipse, rectangle); negative controls | Arb, 200 bits and more |
| `s4_levels.py` | `map`, `depth`, `identity`, `layers`, `fjord`, `cache E` | level curves of the Riemann map of a body with three linked coils; the identity of Theorem 20.2 in integer arithmetic for 12 arcs; it fails when a tiny coil is inserted in the collar | exact for polygons, map certified |
| `s4_spectrum.py` | see the file | all squares of inscribed polygons of the truncated curves and of the level curves, with their actions: squares with action > 0.01 of the area: 62/62, 181/181, 453/451, 686/682 (truncation/level curve) at 1 − ρ = 10^(−100), …, 10^(−220) | exact enumeration for the polygons; Krawczyk on the smooth curves, for the level curves only for a part of the squares |

Run `s4_controls.py` first, then `s4_levels.py cache 100` and so on (results are cached in `S4_OUT`). The long runs (`s3b_direct.py` with N = 6, 8; `s2_free.py range` with N = 12; `s4_*`) can be split into parts of about a minute.

## What is not certified

- "None found" is never a proof: `s2_squares.py`, `s2_hairpin.py laws`, `s3_parallel_gap.py`, `s3b_exist.py scan`, `s2_turnback.py`.
- Some floating-point tolerances of `s4_levels.py` were relaxed after the first run; the file says which. The numbers above do not depend on them.
- `s4_spectrum.py`: for the level curves only a part of the squares of the polygons is certified on the curve itself.
- `s3b_theorem.py limits` was not run in its final form.

## Errors found on the way

- `s2_sweep.py` first rounded the midpoints of the intervals of angles, so gaps of about 10^(−15) between them were not covered, although the program said "every angle". A referee found this. Repaired and rerun; the families changed, the result did not.
- `x ** 2` is NaN in python-flint for balls that contain 0. In `s3b_lib.py` it led to a refusal, not to a false exclusion. All maxima now raise an error on NaN, and a control checks that 22 of 22 corrupted runs are refused.
- Newton's method in double precision finds false squares on thin rings (the obstruction has size p⁴). Only certified squares are counted.
