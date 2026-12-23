# Non-Liouville-regular laboratory

Exact experiments on curves whose limit is **not** Liouville regular (plus regular controls).

| file | purpose |
|---|---|
| `families.py` | the curve families, Tiers 1–3, stage by stage |
| `run.py` | enumerates *all* inscribed squares of every stage with the exact Rust finder; side, Liouville action, distance to the singular set; writes `data/stages.csv`, `data/scatter_*.csv` |
| `certify.py` | certificates that the *limit* curves inscribe macroscopic squares (`data/certs/*.json`) |
| `pinch_spirals.py` | adversarial test: spirals placed on the vertices of the largest square of the best pinching polygon |
| `coil_scan.py` | squares on smooth two-armed Fermat coils, certified by an interval Newton (Krawczyk) test (needs `mpmath`) |
| `squarefree_coil.py` | high-precision search on the coils of the square-free coil theorem, with a positive control (needs `mpmath`) |
| `figures.py` | `visuals/nonlr_*.{png,svg}` |

```bash
(cd ../square_finder && cargo build --release)
python3 run.py            # about 1 minute on 4 cores
python3 certify.py && python3 ../verify_certificate.py data/certs/*.json
python3 pinch_spirals.py
pip install mpmath && python3 coil_scan.py && python3 squarefree_coil.py
python3 figures.py
```

Every listed action is an exact rational number, converted to a float only for output. Floating point is used to
*select* which squares are listed in the scatter files and which small square has the largest action. The scatter files
hold the 200 largest squares, the 100 small squares of largest action, and a random sample of 1500; `stages.csv` counts all of them.

**Polygon counts do not transfer to smooth spirals.** `coil_scan.py` shows coils whose polygons have thousands of small squares while
the smooth coil has none (opposite Fermat arms, a theorem). The counts in `stages.csv` are exact for the stage polygons. They say something about
the limit curves of `families.py` only for squares on edges that are never modified later; this is what `certify.py` uses.
