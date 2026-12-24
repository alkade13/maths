# round6_lab

Computations for Part VI of `paper/manuscript.pdf` (Section 18). Squares are certified with Krawczyk's test in interval arithmetic (`cert.py`); a certified box contains exactly one square with nearby vertices on the given arcs.

| script | what it shows | method | controls | time |
|---|---|---|---|---|
| `chain.py` | the infinite chain of linked coils has no square between coils (Lemma 18.7, Theorem 18.8); 56 orbits of the Round 5 arrangement contain triples linked with the bad point | exact arithmetic for the discs, interval arithmetic for the angles and all inequalities of the proof | shortening one coil alone, or equal phases, must give certified squares | 2 s |
| `fermat_cap.py` | regular (Fermat) coils in exact resonance always have a square through an end cap (Theorem 18.5, Corollary 18.6): 120/120 for the chain square, 252/252 for 21 squares of the Round 5 arrangement | random phases and depths, certified squares | other coils too short, or detuned radii: 0/164 | 5 s |
| `dense_strands.py` | the determinant of Theorem 18.10; certified squares on arms with elliptic, fourfold, asymmetric and alternating turns, 24 to 96 turns, constant and shrinking gaps | exact polynomial arithmetic; Newton, then Krawczyk | Fermat's spiral and the logarithmic spiral: 0 squares; a box without a root must be rejected | 15 s |
| `figures.py` | `visuals/round6.*` | – | – | 5 s |

```bash
pip install numpy mpmath matplotlib
```

```bash
python3 chain.py
```

```bash
python3 fermat_cap.py
```

```bash
python3 dense_strands.py
```

Each script prints `PASS` or `FAIL` for every check and once at the end.

**What is proof and what is not.** `chain.py`, parts 1 and 2, is part of the proof of Theorem 18.8. The first line of `dense_strands.py` is a check of Theorem 18.10(1); the proof is by hand since Round 7. A certified square is a proof that this one curve has a square. That a search finds nothing (the controls) is no proof that there is no square; for Fermat's spiral this is Theorem 9.1 (Lean).
