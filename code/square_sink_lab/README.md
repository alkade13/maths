# Square-sink laboratory

Computations for Part III of `paper/manuscript.pdf` (Sections 13–15). How many squares disappear in an isolated bad point when
the curve is cut off there, and which rectangles exist near the right angle?

| file | what it decides | method | control |
|---|---|---|---|
| `verify_coil.py` | small squares on the coil of Theorem 9.2, for **all** T at once, with corners and tip | interval branch and bound | six planted squares must be found |
| `germ.py` | library: index W and all rectangles of a self-similar polygonal germ | exact rational arithmetic | – |
| `sinks.py` | square sinks: germs that are simple, square-free and have W = ±1 (Theorem 13.8) | exact | symmetric germ must have W = 0 |
| `local_index.py` | squares near the cut, by type and sign, for several caps; coils in a line; action counts (Remark 13.3) | exact enumeration | sum of signs must be −W |
| `phase_diagram.py` | W for smooth logarithmic spirals | floating point | symmetry ψ → 2π − ψ |
| `hugelmeyer_path.py` | logarithmic relation avoiding path with odd winding (Proposition 13.11) | interval arithmetic | a path with winding 0 |
| `fermat_rectangles.py` | Fermat's spiral inscribes a rectangle of every shape but the square (Theorem 14.1) | Krawczyk test, interval arithmetic | must stop at the square |
| `pinch_sink.py` | coils and sinks in the best pinching polygon; annealing with a sink (Section 15) | exact enumeration | same run without a germ |
| `figures.py` | `visuals/sink_*.{png,svg}` | – | – |

```bash
(cd ../square_finder && cargo build --release)
pip install numpy scipy mpmath matplotlib
python3 verify_coil.py && python3 local_index.py && python3 sinks.py && python3 hugelmeyer_path.py && python3 fermat_rectangles.py
python3 phase_diagram.py
python3 pinch_sink.py        # about 3 minutes; add a number of seconds per annealing run to change this
python3 figures.py
```

The five scripts in the first line end with `PASS` or `FAIL`. Together they take about one minute on 4 cores. The annealing in `pinch_sink.py` stops on a time
budget, so its results differ between machines; everything else is reproducible. `data/pinch_best_42.txt` is the best pinching polygon found by the
control run (check it with `python3 ../verify_certificate.py --polygon data/pinch_best_42.txt`).

Some side ratios in `data/sinks.json` are marked `undecided`: there the germ has rectangles on the path that is used to compute W. They are not used in the paper.
