# Non-Liouville-regular laboratory

Exact experiments on curves whose limit is **not** Liouville regular (plus regular controls).

| file | purpose |
|---|---|
| `families.py` | the curve families, Tiers 1–3, stage by stage |
| `run.py` | enumerates *all* inscribed squares of every stage with the exact Rust finder; side, Liouville action, distance to the singular set; writes `data/stages.csv`, `data/scatter_*.csv` |
| `certify.py` | certificates that the *limit* curves inscribe macroscopic squares (`data/certs/*.json`) |
| `pinch_spirals.py` | adversarial test: spirals placed on the vertices of the largest square of the best pinching polygon |
| `figures.py` | `visuals/nonlr_*.{png,svg}` |

```bash
(cd ../square_finder && cargo build --release)
python3 run.py            # about 1 minute on 4 cores
python3 certify.py && python3 ../verify_certificate.py data/certs/*.json
python3 pinch_spirals.py
python3 figures.py
```

Every listed action is an exact rational number, converted to a float only for output. Floating point is used to
*select* which squares are listed in the scatter files and which small square has the largest action. The scatter files
hold the 200 largest squares, the 100 small squares of largest action, and a random sample of 1500; `stages.csv` counts all of them.
