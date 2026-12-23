# Inscribed squares: summary

**Toeplitz's conjecture is not resolved here, in either direction.** No square-free curve was found and no proof for
all Jordan curves. The full text is `manuscript.tex` (compiled: `manuscript.pdf`).

## Starting point

The intermediate targets in the project brief had already been claimed when this work started, mostly in 2026 preprints
that I read but did not verify independently:

| target | claimed in |
|---|---|
| rectifiable and locally monotone curves | Asano–Ike, arXiv 2412.21057 |
| finite p-variation, p < 2 | Li–Pan 2609.04918; Asano–Ike 2609.11598 |
| all quasicircles | Asano–Ike 2609.11598 |
| two Lipschitz graphs, constant < 1+√2 | Greene–Lobb 2407.07798 |
| C⁰-tubes around smooth curves | Matschke 1001.0186; Chambers 2203.02613 |

What is left is the curves that are not "Liouville regular", so the work aims there.

## Results, by strength of evidence

**(a) Checked by Lean 4** (`formal/`, no `sorry`, standard axioms only)
- Squares that do not shrink survive uniform limits; hence Toeplitz follows if every Jordan curve has approximants with non-collapsing squares.
- The geometry behind the constants √2 and 3 of Theorem A.
- Squares around a disc of radius r have side ≥ √2·r, or ≥ 2r if the centre is on an edge.
- Theorem B, with Brouwer's theorem as an explicit hypothesis (it is not in Mathlib).

**(b) Proved on paper, not formalised**
- **Theorem A.** If at one scale ε ≤ 1/2 every arc γ[t,t+ε] has diameter ≤ √2 × its chord, γ inscribes a square of explicitly bounded size. Nothing is assumed below scale ε. This sharpens a criterion of Matschke.
- **Gap theorem.** A finite check on one polygon forces a square in every closed curve of an explicit C⁰-tube.
- **Theorem B and corollary.** A transversal square survives perturbations up to an explicit radius. So a construction whose later steps are smaller than that radius cannot produce a counterexample.
- **Theorem C, conditional on Greene–Lobb.** A curve of area A and diameter 2R inscribes a square if A > πR²/2 + 2Λ. Here Λ measures signed area concentrating at points; Λ = 0 characterises Liouville regular curves.

**(c) Certified by exact arithmetic** (`code/verify_certificate.py`, Python standard library only)
- Every Jordan curve within 0.00486·diam of a 768-edge Koch snowflake has a square of side ≥ 0.4078·diam. Three more snowflake tubes are certified.
- Two double spirals that are not Liouville regular have squares of side ≥ 0.598 and ≥ 0.916.
- A 42-vertex polygon encloses a unit disc, and its largest inscribed square has side 0.18404.

**(d) Open or numerical only**
- The conjecture itself.
- Whether the largest square can be arbitrarily small relative to the inradius. The search kept improving with more vertices, but I could not prove it. In the shape found, shrinking the squares to zero also pinches the curve to a point, so its limit is not a Jordan curve.

Novelty: Theorem A refines Matschke, the certificates make standard degree arguments effective, and Theorem C builds on
Greene–Lobb. I did not do an exhaustive novelty search. None of this has been refereed.

## Reproduce

```sh
cd code/square_finder && cargo test --release && cargo build --release
cd ../curve_lab && python3 validate.py && python3 run_lab.py 4
python3 ../verify_certificate.py data/certs/*.json     # about 35 s
python3 figures.py                                     # needs matplotlib and numpy
cd ../../formal && lake exe cache get && lake build
```

`turning.py` and `make_certs.py` regenerate the turning table and the certificates. `collect_pinch.sh` repeats the pinching search
(about 15 min; annealing stops on a time budget, so results vary between machines).
