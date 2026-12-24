# round9_lab

Computations for round 9: exits from thick round packets (`s1_*`) and scaling of thin rings that are not round (`s2_scaling.py`).

Requirements: `numpy`, `scipy`, `sympy`, `python-flint`, `matplotlib` (one mode); for `s1_gate.py` the exact square finder (`cargo build --release` in `code/square_finder`). `../round7_lab` and `../round8_lab` must be there. "Certified" means Arb balls (160 bits in `s1_*`, 192 bits in `s2_scaling.py`) with Newton's method and Krawczyk's test: the box contains exactly one square, its side is positive, and all parameters lie strictly inside their ranges. Every script runs controls first (circle, ellipse, 42-gon) and prints `PASS` or `FAIL`; `s1_paths.py figure` has none. Output files go to the directory `S1_OUT` (default: `s1_out` in the system directory for temporary files).

Notation: F_N = {s e^{i s²}, |s| ≤ R₀}, R₀² = T = 2πN (c = 1), ρ = |z|², x = ρ/T − 1, W = arg z − ρ mod π. The end of an arm is (x, W) = (0, 0); Fermat's continuation is W = 0. "3+1 square": three vertices on the packet, one on the exit.

| script | modes | what it shows | certified | not certified |
|---|---|---|---|---|
| `s1_lib.py` | library | packets, exits, the search `hits` for all 3+1 squares (grid in two parameters, all sizes at once), certificates | – | completeness of `hits`; for N = 1, 2, 5 the numbers were the same for four grid sizes |
| `s1_curves.py` | library | barrier curves W(ρ) of F_N, gaps between them, limit law of the gap at W = 0 | – | everything |
| `s1_identity.py` | – | W(z₄) = arg((1−w)/(1+w)) and tan W(z₄) = ∓(ρ₄−ρ₂)(ρ₃−ρ₁)/((ρ₁+ρ₃)√(4ρ₁ρ₃−(ρ₄−ρ₂)²)) | computer algebra; balls on 119 certified squares; the formula changed by 1% is refused 119 times | – |
| `s1_paths.py` | `strip N`, `stats N`, `compare`, `explicit [N]`, `figure` | which exits avoid the locus: how far the phase can leave W = 0, the number x\* up to which the channel is closed, the two loopholes | – | everything; `strip` only over-estimates the free set (up to rounding and interpolation), `explicit` relies on `hits` |
| `s1_exits.py` | `certify N`, `count N`, `small`, `pitch [N ..]` | 27 exits (straight, circular, elliptic, spirals of other pitch) and 4 closed completions, N = 5, 10, 20, 50 | `certify`: 852 squares, at least two on each of the 27 exits for each N; at least one on the first piece of each closed completion | the numbers in `count`, the thresholds in `small`, `pitch` |
| `s1_refute.py` | `leave N`, `close N`, `free N` | simulated annealing for an exit without 3+1 squares | – | everything; a positive minimum proves nothing |
| `s1_laws.py` | `exits N law .. [off=pi]`, `channel N law off`, `pitch N [law ..]` | annuli 1/2 ≤ \|z\| ≤ 1 with other pitch laws, offsets π, 2π/3, π/2, and one arm | up to three squares per exit in `exits` | the numbers; `channel` joins gaps of neighbouring circles if they overlap, a heuristic |
| `s1_gate.py` | `family N`, `double N M`, `anneal N s` | largest square of closed curves F_N + completion | exact for the polygon | the step from the smooth curve to the polygon (two resolutions are compared in `family`) |
| `s2_scaling.py` | `area`, `law`, `slope`, `exit`, `enter`, `other` | thin rings that are not round: area of the scaled arm; first squares near the predicted value of pN²; squares on arms with changing gaps, on exit paths, on arms that enter a ring; other shapes | the area; every square listed | "no crossing" in `exit` and `enter`; in `slope` W²ω/(ℓσ) lies between 2 and 13, the theorem speaks about values from 70 on; the iteration in the proof of the entry theorem and its constants are not tested (see the header) |

Running times: most modes take less than a minute. Longer: `s1_paths.py stats 20`, `stats 50`, `compare`, `explicit 10`, `s1_exits.py certify 50`, `count 10`, `s1_gate.py family 5` (1 to 2 minutes), `s1_laws.py exits 3 law` (10 seconds to 2.5 minutes per law), `exits 6 affine off=pi` (10 minutes or more), `pitch 3` with all six laws (5 minutes).

## Controls that must fail

- `s1_exits.py certify`: a box moved by 1000 radii is refused on every exit. On Fermat's continuation the search finds nothing (N = 5: x ≤ 0.9; N = 10: 0.27; N = 20: 0.027; N = 50: 0.0018), and no start taken from the spiral of pitch 1.01 can be certified there.
- `s1_paths.py explicit`: a path that drifts off W = 0 meets squares.
- `s1_gate.py`: the 42-gon gives s_max/diam = 0.02041 and s_max/inradius = 0.15038.

## Remarks

- The number 0.1547 of the manuscript is s_max divided by the radius of the largest disc about 0, not s_max/diam (which is 0.0204 for that polygon).
- "None found" is never a proof.
- `s1_curves.py` loses the parts of barrier curves with |W| near π/2 (|v| close to |m|). For N = 1, 2 this matters, so x\* is only a lower bound there.
- A polygon inscribed in F_N has squares although F_N has none, if it has too few vertices per turn. The rows of `double` with a small distance and a large square can be such artefacts.

## Errors found on the way

- The first version of the search took the speed of s e^{is²} to be 2s instead of 2s², so the grid was too coarse and squares were missed. The numbers changed with the grid; now they do not.
- The control "shifted box" first used a fixed radius 10⁻⁷, too large for N = 20 and 50, and reported a failure although the squares were certified. It now uses the certified radius.
- In `s1_refute.py leave` the spline could overshoot the allowed range of x, where the channel is open; it then found curves with only one square (N = 2). The range is now enforced, and the smallest number found is 4.
