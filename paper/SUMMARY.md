# Inscribed squares: summary

**Toeplitz's conjecture is not resolved here, in either direction.** No square-free Jordan curve was found and no proof for
all Jordan curves. The full text is `manuscript.tex` (compiled: `manuscript.pdf`). `liouville_boundary.md` describes the class of curves that Part II is about.

# Part II: curves that are not Liouville regular

Liouville regular (LR) curves inscribe squares by recent preprints. Outside this class short arcs may wind so often that they carry a fixed amount of area.

## Main results

1. **Spiral arms have squares (positive theorem beyond LR).** If a Jordan curve contains a monotone spiral arm of infinite length, it inscribes a square. Nothing is assumed about the rest of the curve. This includes every monotone spiral that is not LR.
   A finite version holds: an arm that first loses radius fast, then stays nearly flat for long, and later loses radius again contains a square. *Checked in Lean, with the classical Leray–Schauder theorem as an explicit hypothesis.*
2. **Winding alone does not make squares.** Fermat's spiral ±√(cu)·e^{iu} contains no square, for any number of turns. *Checked in Lean.*
3. **Square-free arcs that are not LR.** Coils with arbitrarily many turns can be inserted into a straight line without creating a square. The arc can fail to be LR at one point, or at every point of a Cantor set. *Proved on paper.*
4. **Consequence.** There are non-LR Jordan curves whose approximants have area concentrating at a point, while all their squares stay large. So looking for squares near the bad points cannot prove the conjecture. A proof must use the whole curve.
5. **Necessary conditions for collapse** (Theorem 10.2). If γ has no square, then along every approximation all squares shrink to points. γ has measure zero and no spiral arm as in 1. *Conditional on Asano–Ike:* γ is not LR, short arcs of diameter d wind at least c/d² times, and squares of action ≥ ε collapse at points where area ≥ ε/2 concentrates.
6. **Conditional positive result.** If the concentrated area stays below ε/2 for a suitable approximation, γ inscribes a square. The constant ε is not explicit.

## Verdict by tier

| tier | positive | negative | open |
|---|---|---|---|
| 1: isolated bad points | monotone spiral arms | square-free non-LR arcs exist | curves whose bad points carry only coils |
| 2: measure zero, large bad set | the same, if one such arm occurs | square-free arcs with a Cantor set of bad points | coil-only curves; curves that are bad everywhere |
| 3: positive measure | all of them (Lebesgue density, known) | – | – |

## Evidence

- **(a) Lean** (`formal/NonLiouville.lean`, no `sorry`, standard axioms): results 1 and 2, and "all squares shrink to points" from 5.
- **(b) Paper proofs, not formalised:** results 3 and 4, the winding criterion (Theorem 7.3), the unconditional rest of 5.
- **(b′) Conditional on preprints I did not verify:** the marked parts of 5, and 6.
- **(c) Exact computation** (`code/non_liouville_lab`): all squares of every stage of seven families. The largest square never decays (0.42–0.57 × diameter in the five families with spirals or coils). For these five the *limit curves* have certified squares. Near the bad points the small squares gain action with depth.
- **(d) Diagnostics only:** the high-precision search that found no square on the coils of result 3 (its control run did find the expected ones).

A caution from the computation: polygonal models of smooth coils can have thousands of small squares that the smooth coil does not have.

## Sharpest remaining obstruction

A Jordan curve, smooth off **one** point, at which square-free coils of radius R → 0 with about c/R² turns accumulate. There may be no square near the bad point, and the known invariant cannot tell the collapsed square from a real one when the concentrated area is at least ε/2.

# Part I: one-scale criteria, certificates, pinching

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
cd ../non_liouville_lab                                # Part II; see its README
python3 run.py && python3 certify.py && python3 ../verify_certificate.py data/certs/*.json
python3 pinch_spirals.py && python3 coil_scan.py && python3 squarefree_coil.py && python3 figures.py   # needs mpmath
cd ../../formal && lake exe cache get && lake build
```

`turning.py` and `make_certs.py` regenerate the turning table and the certificates. `collect_pinch.sh` repeats the pinching search
(about 15 min; annealing stops on a time budget, so results vary between machines).
