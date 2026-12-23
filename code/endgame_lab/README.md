# endgame_lab

Computations for Part V of `paper/manuscript.pdf` (Section 17).

| script | what it shows | method | control | time |
|---|---|---|---|---|
| `action_bound.py` | the action bound of Theorem 17.1 on 59 curves φ(circle); the guess (π/8)·width² is **not** a bound | all squares of a fine polygon, exactly; c(φ) by a grid and descent | three times the bound must be violated; linear maps with known action | 6 s |
| `shortcut.py` | Case (i), Proposition 17.7: a tiny square of index +1 follows every shortcut in Fermat's coil; none for the coil of Theorem 9.2 | Krawczyk test in interval arithmetic; the search for *other* small squares is floating point | a box without a root must be rejected | 10 s |
| `coils.py` | coils onto a circle, a fourfold curve, an ellipse, an oval, and with an oscillating gap; swept area | exact finder on polygons, then Newton's method | ellipse, oval and oscillating gap must have large squares | 45 s |
| `gap_threshold.py` | an extremal gap between curved strands needs a margin, about 0.007 κκ′ (Theorem 17.11) | 50-digit floating point; the exact counterexample is the Lean theorem `margin_needed` | symmetric strands have a square for every margin | 5 s |
| `resonance.py` | near-resonant deep coils have real squares (Theorem 17.13); the resonant ladder in Z[ζ₈] (Proposition 17.14) | floating point for the first, integers for the second | a large mismatch gives no squares | 7 s |
| `figures.py` | `visuals/endgame.*` | – | – | 3 s |

`common.py` calls the exact square finder. Build it once:

```bash
cd ../square_finder && cargo build --release
```

```bash
pip install numpy mpmath matplotlib
python3 action_bound.py
python3 shortcut.py
python3 coils.py
python3 gap_threshold.py
python3 resonance.py
python3 figures.py
```

The first five print `PASS` or `FAIL` for every check and write to `data/`.
Only `shortcut.py` (existence and index of the squares) and the second part of `resonance.py` support statements in the paper. The others are illustrations or attempts to falsify a theorem.
