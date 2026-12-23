# Inscribed squares: summary

**Toeplitz's conjecture is not resolved here, in either direction.** No square-free Jordan curve was found and no proof for
all Jordan curves. The full text is `manuscript.tex` (compiled: `manuscript.pdf`). `liouville_boundary.md` describes the class of curves that Parts II and III are about.

# Part III: cutting off a bad point

Part II found square-free coils near bad points and asked for a global argument. Part III asks how many squares can disappear in one isolated bad point.

**A correction first.** Part II named separated square-free coils at one point as the sharpest obstruction. That was wrong. Such curves inscribe squares, by a short argument I had missed (Theorem 13.6).

## Main results

1. **Theorem 9.2 is now verified in Lean**, with all corners and the tip, for every number of turns. No error was found. The Lean theorem is stronger: the coil has no rectangle with side ratio between 3/5 and 5/3.
2. **A local index exists** (Theorem 13.1). Cut a square-free bad point off at a small radius with any arc. The parity of the number of new squares, for each of three types, does not depend on the arc or the radius. An integer W computed on the germ gives this parity. If the curve has no square, the W of all bad points add up to an odd number.
3. **Case 1: a new positive theorem beyond LR** (Corollary 13.5, unconditional). A curve that is C¹ (corners allowed) off finitely many points has a square if each of these points looks like a corner at one arbitrarily small scale, or has a symmetry that exchanges the arms or reflects each of them, or carries an infinite monotone arm. No bound on the concentrated area is needed.
4. **Case 2: square sinks exist** (Theorem 13.8, exact arithmetic). A polygonal logarithmic spiral, with arms at 143°, is square-free and has W = 1. However it is cut off, an odd number of squares appears and collapses into the point.
   - An even number of equal sinks still forces a square.
   - For a single sink, parity, signs and ℤ/4-equivariant degree all fail: on a closed curve the obstruction group is only ℤ/2.
   - Counting squares of positive action fails too, since that number depends on the cap.
   - This sink has finite length, so Asano–Ike gives a square. Non-LR sinks exist as well; those I can build have squares, conditionally on Asano–Ike.
5. **Rectangles near 90°.** Fermat's spiral inscribes a rectangle of every shape except the square (partly computer-assisted). As the angle tends to 90° its rectangles grow and move outwards. The coil of Theorem 9.2 has none for angles between 61.93° and 118.07°. So rectangles do not slip into these points at 90°: either there is a square, or no rectangle with angle near 90° is left on the curve (Proposition 14.3).
6. **Hugelmeyer's spiral conjectures.** Theorems 9.1 and 9.2 refute none of the three versions. The hypothesis that separates them is relation avoidance between *all* pairs of scales on an infinite path. But the proof that the conjecture implies the case of finitely many singular points has a gap: three explicit logarithmic paths, certified in interval arithmetic, contradict its last step (Proposition 13.11). This disproves neither the conjecture nor the theorem.
7. **Pinching with sinks.** In 78 exact enumerations the largest square does not shrink as the cut-off radius goes to 0. A single sink did not help the optimiser: best value 0.160, against 0.155 without a sink. The latter is a new record (before: 0.184, as multiples of the enclosed radius).

## Evidence for Part III

| label | what |
|---|---|
| (a) Lean | the coil theorem and its rectangle version; the excision principle; the counting step for sinks; the exchange of types under symmetry |
| (b) paper proofs | the local index and its independence of the cap; results 3 and the first half of Proposition 14.3; insertion theorem |
| (b′) conditional | squares on curves with sinks (Asano–Ike); the spectral part of Proposition 14.3 (Greene–Lobb) |
| (c) exact or interval arithmetic | the sinks; the paths in 6; the rectangles in 5 for side ratios up to 0.83 and part of the rest; all counts in 7 |
| (d) floating point | the phase diagram of W for smooth spirals |

## Sharpest remaining obstruction

One isolated bad point with **odd index** that is neither flat nor symmetric at any small scale, and whose concentrated area cannot be excised. I know no example and no way to exclude one.

# Part II: curves that are not Liouville regular

Liouville regular (LR) curves inscribe squares by recent preprints. Outside this class short arcs may wind so often that they carry a fixed amount of area.

## Main results

1. **Spiral arms have squares (positive theorem beyond LR).** If a Jordan curve contains a monotone spiral arm of infinite length, it inscribes a square. Nothing is assumed about the rest of the curve. This includes every monotone spiral that is not LR.
   A finite version holds: an arm that first loses radius fast, then stays nearly flat for long, and later loses radius again contains a square. *Checked in Lean, with the classical Leray–Schauder theorem as an explicit hypothesis.*
2. **Winding alone does not make squares.** Fermat's spiral ±√(cu)·e^{iu} contains no square, for any number of turns. *Checked in Lean.*
3. **Square-free arcs that are not LR.** Coils with arbitrarily many turns can be inserted into a straight line without creating a square. The arc can fail to be LR at one point, or at every point of a Cantor set. *The coils: Lean. The arcs: proved on paper.*
4. **Consequence.** There are non-LR Jordan curves whose approximants have area concentrating at a point, while all their squares stay large. So looking for squares near the bad points cannot prove the conjecture. A proof must use the whole curve.
5. **Necessary conditions for collapse** (Theorem 10.2). If γ has no square, then along every approximation all squares shrink to points. γ has measure zero and no spiral arm as in 1. *Conditional on Asano–Ike:* γ is not LR, short arcs of diameter d wind at least c/d² times, and squares of action ≥ ε collapse at points where area ≥ ε/2 concentrates.
6. **Conditional positive result.** If the concentrated area stays below ε/2 for a suitable approximation, γ inscribes a square. The constant ε is not explicit.

## Verdict by tier

| tier | positive | negative | open |
|---|---|---|---|
| 1: isolated bad points | monotone spiral arms | square-free non-LR arcs exist | nested or non-separated coils; a single odd sink (Part III) |
| 2: measure zero, large bad set | the same, if one such arm occurs | square-free arcs with a Cantor set of bad points | coils that are not separated; curves that are bad everywhere |
| 3: positive measure | all of them (Lebesgue density, known) | – | – |

## Evidence

- **(a) Lean** (`formal/NonLiouville.lean`, no `sorry`, standard axioms): results 1 and 2, and "all squares shrink to points" from 5.
- **(b) Paper proofs, not formalised:** the arcs in 3, result 4, the winding criterion (Theorem 7.3), the unconditional rest of 5.
- **(b′) Conditional on preprints I did not verify:** the marked parts of 5, and 6.
- **(c) Exact computation** (`code/non_liouville_lab`): all squares of every stage of seven families. The largest square never decays (0.42–0.57 × diameter in the five families with spirals or coils). For these five the *limit curves* have certified squares. Near the bad points the small squares gain action with depth.
- **(d) Diagnostics only:** the high-precision search that found no square on the coils of result 3 (its control run did find the expected ones).

A caution from the computation: polygonal models of smooth coils can have thousands of small squares that the smooth coil does not have.

The obstruction named here originally (separated square-free coils at one point) is resolved in Part III.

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
- A 42-vertex polygon encloses a unit disc, and its largest inscribed square has side 0.18404 (Part III: 0.1547).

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
cd ../square_sink_lab                                  # Part III; see its README
python3 verify_coil.py && python3 local_index.py && python3 sinks.py && python3 hugelmeyer_path.py && python3 fermat_rectangles.py
python3 phase_diagram.py && python3 pinch_sink.py && python3 figures.py
cd ../../formal && lake exe cache get && lake build
```

`turning.py` and `make_certs.py` regenerate the turning table and the certificates. `collect_pinch.sh` repeats the pinching search
(about 15 min; annealing stops on a time budget, so results vary between machines).
