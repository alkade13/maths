# theta_index_lab

Computations for Part IV of `paper/manuscript.pdf` (Section 16) and for the audit `paper/hugelmeyer_audit.md` (Proposition 13.11).

| script | what it shows | method | control | time |
|---|---|---|---|---|
| `spectrum.py` | which rectangles occur in the square sink: every side ratio in [1/50, 50] outside three open windows, with exact end points (Proposition 16.7) | rational arithmetic, Sturm sequences | the end points come out symmetric under r → 1/r, as they must | 20 s |
| `theta_index.py` | no rectangles inside the windows; W_r = 1, 1, −2 there; W_r = 0 for coils in a line; the number of θ-rectangles of closed polygons is even for θ ≠ 90° | branch and bound with a safety margin; W in rational arithmetic; the scan over all angles is floating point | a range that contains rectangles must not be certified; the ellipse has 2; W = 0 for a line | 50 s |
| `coil_sink.py` | the sink stays square-free with arbitrary insertions in discs of radius 0.02 or 0.03 on its edges, and W stays 1 (Theorem 16.2); a square on each of a set of random arcs that cross a round ring (Theorem 16.3) | branch and bound; floating point for W with coils and for the rings | larger discs must not be certified; mirror image has W = −1 | 20 s |
| `hugelmeyer_paths.py` | seven relation avoiding logarithmic paths with odd winding, and the area identity | stand-alone, integer interval arithmetic (440 bits) | a path with winding 0, 0 | 10 s |
| `figures.py` | `visuals/sink_theta_index.*`, `visuals/sink_coils.*` | – | – | 15 s |

`fastgerm.py` (self-similar germs in numpy) and `certify.py` (branch and bound) are modules.

```bash
pip install numpy scipy mpmath matplotlib
python3 spectrum.py
python3 theta_index.py
python3 coil_sink.py
python3 hugelmeyer_paths.py
python3 figures.py
```

The first four print `PASS` or `FAIL` for every check and write to `data/`. `theta_index.py` uses `../square_sink_lab/germ.py`.

The branch and bound works in double precision and accepts a box only with a margin of 1e-10, far above the rounding errors. The square-freeness of the sink, with the coils on its first arm, does not depend on it: that is proved in Lean (`formal/SinkFree.lean`), as is the number of squares that a cut sets free (`formal/SinkCount.lean`).
