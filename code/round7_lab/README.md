# round7_lab

Computations for Part VII of `paper/manuscript.pdf` (Section 19). Notation: a ring has inner and outer radius R − w and R, N turns, pitch p = w/N, and λ = wN/R.

Requirements: `numpy`, `mpmath`, `sympy`, `python-flint`; for `controls.py`, `exp1_persist.py`, `exp4_ring.py` and `exp5_slope.py` also the exact square finder (`cargo build --release` in `code/square_finder`). Run each script in this directory. Every script starts with controls (circle, ellipse, 42-gon with s_max/r = 0.1547, or known negative cases), prints `PASS` or `FAIL`, and returns 0 only if everything passed.

| script | modes | what it shows | method | time |
|---|---|---|---|---|
| `chord_lemma.py` | – | expansion behind Lemma 19.7 (**used in the proof**) | computer algebra | 7 s |
| `rigid_det.py` | – | the determinant in Theorem 18.10(1) (a check, the proof is by hand) | computer algebra | 5 s |
| `controls.py`, `exp23_controls.py` | – | tools and controls | intervals (mpmath, Arb) | 2 s |
| `exp1_spiral.py` | `dense`, `critical`, `all` | 150 tiny squares whose actions converge to prescribed values for α = ¼, ⅓, down to size 2^(−40); 32 for α = ½ | Krawczyk, ≥ 240 bits | 36 s |
| `exp1_persist.py` | – | 170 polygons with coils at the vertices of a square: a square with nearly the old action always survives | exact enumeration | 30 s |
| `exp2_lemma.py` | – | explicit form of Lemma 19.7: 0 < ζ ≤ s/4, 0 < s ≤ 0.35 | Arb | 2 s |
| `exp2_ring.py` | – | the ring R = 1, N = 10, w = 0.01 has **no** square of any size | branch and bound, 128 bits | 3 s |
| `exp2_phase.py` | `free N [λ₁ λ₂]`, `squares`, `gaps`, `map` | no squares for all λ in [0.05, 1.988] (N = 8), [0.05, 1.9947] (N = 12), [0.4, 1.9975] (N = 16), [1.9, 1.9995] (N = 32); squares at λ = 2 − 0.49/N², N = 8 … 256; for fixed N not every λ > 2 has squares | branch and bound; Krawczyk; `map` floating point | 5–55 s |
| `exp2_exit.py` | `free`, `fermat`, `exits`, `corridor` | ring with accelerating exit: no square; squares on all radial, tangential and zigzag exits tested; random exits against the corridor of Proposition 19.10 (there D = ⌊(N−1)/2⌋; the program tests ⌊N/2⌋ and ⌊N/2⌋ − 1) | the same | 6 s |
| `exp2_fourfold.py` | `small`, `tiny`, `centred`, `shape` | fourfold rings, ε = 0.05, 0.2, 0.4: small squares between neighbouring turns at every tested λ from 0.01 to 2; ε = 2.4·10^(−12) is already enough for N = 10, p = 10^(−3) | Krawczyk | 2–25 s |
| `exp3_fractal.py` | `closed`, `many`, `fixed`, `small` | shapes with K = 1 … 8 scales, β = 0.6, 0.8: all 80 tested rings have a certified square | Krawczyk | 3–40 s |
| `exp3_peaks.py` | – | limit K = ∞: a valley with floor smaller than the base of the peak (**used in the proof** of Corollary 19.22(2)) | ball arithmetic (Arb), adaptive | 1 s |
| `exp4_ring.py` | `ring`, `tight`, `mouth`, `all` | a thin ring inside the 42-gon: s_max/diam does not fall below 0.0204; small squares with large action | exact enumeration | up to 2 min |
| `exp5_slope.py` | `certified`, `spiral`, `hybrid`, `all` | families of rectangles near θ = π/2 and their slopes | Krawczyk; `spiral`, `hybrid` floating point | 20 s |

`exp2_free.py` and `exp3_shape.py` are libraries.

## What is not certified

- "None found" is never a proof: the centred fourfold squares below the predicted λ, the closed fractal shapes with small slope, ε = 2.2·10^(−12).
- `map`, and the families followed in `exp5_slope.py`.
- Not run: N = 16 with λ < 0.4 (too slow), λ < 0.05, and level curves of a Riemann map in Experiment 4.

## Errors found on the way

- `exp3_peaks.py` first used double precision with an estimated rounding constant and was called certified. A referee objected. The numbers were right, but the program now uses ball arithmetic throughout.
- Double-precision Newton iteration accepts thousands of false squares on thin rings. Only certified squares are counted.
- Squares of polygons with all vertices on the ring are mostly artefacts of the corners: their number grows with the number of corners per turn.
- `exp3_fractal.py fixed` had wrong start values at first and missed the squares (0, −3, 0, +3).
- The lower bound in `many` was at first the prediction for the outer radius. Squares can appear a little earlier because the radius is smaller inside. It is now 0.9 (1 − w/R) times the prediction.
