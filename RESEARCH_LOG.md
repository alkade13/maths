# Research log: inscribed squares

Chronological. Labels (a)–(d) are those of `paper/SUMMARY.md`.

## 1. Literature check
Read Matschke 1001.0186, Tao 1611.07441, Cantarella–Denne–McCleary 1402.6174, Chambers 2203.02613, Greene–Lobb 2005.09193, 2404.05179, 2407.07798, 2604.17116,
Asano–Ike 2412.21057 and 2609.11598, Li–Pan 2609.04918, Barber 2604.27717, Morales-Fuentes–Villanueva-Segovia 2609.25574, Valerio 2610.21076.
- The brief's milestones (rectifiable, quasicircles, Lipschitz) are already claimed there. "Lipschitz constant 1" is no longer the barrier; 1+√2 is.
- **Decision:** work on curves that are not Liouville regular, and on quantitative statements.

## 2. Exact square finder (`code/square_finder`)
- For each quadruple of edges, "is a square" is a linear system; solved exactly in 128-bit integers. One-parameter families are detected and clipped exactly.
- Unit tests: 6 pass, including pruned = unpruned enumeration on 60 random polygons, and the parity law (positively traversed ccw squares: odd).
- Classical cases (`curve_lab/validate.py`, `data/validation.csv`), all as expected:

| case | squares | largest side vs. formula |
|---|---|---|
| unit circle, 401-gon | 401 | relative error 2e-5 (√2) |
| octagon with exact 4-fold symmetry | families only | exact (√20) |
| ellipse 1:0.6 and 1:0.02 | 1 and 1 | 2e-5 |
| acute / obtuse triangle | 3 / 1 | < 1e-7 |
| triangle of height 1e-3 | 1 | 1e-5 |
| quadrilateral of height 1e-4 | 1 + sliding family | 1e-4 |

- Independent Python enumeration (`verify_certificate.py --polygon`) gives the same rational s_max² on six polygons.

## 3. Curve families (`curve_lab/run_lab.py`, `data/lab.csv`)
- Koch-type snowflakes, random quasicircles, double spirals, Lipschitz graphs, depth 0–4. The number of squares explodes (221,771 for one spiral); the largest stays macroscopic.
- Lesson: local complexity alone does not pinch squares.
- Fixed on the way: two quasicircle samples were not simple; the simplicity test caught them and the seed was changed. The Lipschitz L=1 sample at depth 0 has an even count (2) and the L=5 sample at depth 4 has degenerate families: non-generic polygons, where the parity law need not hold.

## 4. Track A
- **One-scale criterion (Theorem A).** Matschke's special trapezoids have diagonal² = a²+ab, so a diameter/chord bound of √2 at one scale excludes them.
  *Failure mode:* with the metric definition alone, crossed quadrilaterals (a²−ab) break the constant. Fixing convexity and orientation repairs it. The first Lean definition also admitted rhombi at k=1; equal diagonals were added.
- *Where it stops:* double spirals need constant ≈ 3.6 (floating point).
- **Certificates.** One-scale and gap certificates for snowflakes, robust-square certificates for spirals.
  *Failure mode:* gap certificates were found only for flat snowflakes (h=0.05 at depth 2, h=0.1 at depth 3). None was found for h=0.05 d1, h=0.1 d2, h=0.15 d3, h=0.2 d3, or the classical Koch curve d1–d3: squares of nearly every size exist within the tube. The one-scale criterion covers classical Koch instead.
- **Liouville defect (Theorem C).** Greene–Lobb use bounded length only to bound the area swept by three tiny arcs. Allowing that area to be ≤ Λ gives A > πR²/2 + 2Λ. Depends on their theory.

## 5. Track B: pinching (`src/bin/pinch.rs`, `data/pinch.csv`)
Minimise s_max over polygons enclosing the unit disc.
1. Free runs stall at 1.4144–1.4173. **Explanation:** a square around the centre has side ≥ √2, and removing the last one requires passing a square of side ≥ 2 (Proposition 7.1).
2. Runs with no central square go on: 1.106 → 0.683 → 0.367 → **0.184** (42 vertices, exact, 13 squares). No plateau.
3. **Shape:** three fat lobes on a small hub. Sending s_max to 0 sends the hub to a point, so the limit is a wedge of circles, not a Jordan curve. Fed back to Track A: injectivity at a fixed scale has to enter any quantitative bound, as in Theorem A.
4. Attempts to prove that s_max/inradius can tend to 0, all unsuccessful:
   - *Lobes without squares:* impossible, since each closed lobe is itself a Jordan curve with squares.
   - *Lobes whose only square touches the common corner:* 1500 random right-angled lobes suggested they do not exist; the optimiser then found one, and a search found 118. So the belief was wrong.
   - *Assembling such lobes into a wedge:* about 45,000 combinations and one local-search run per set-up (55 s) failed; cross-lobe squares always remained.
   - *Shrinking the hub of the best polygon by a radial map:* the largest square jumps from 0.18 to 2.5.

## 6. Formalisation
- Lean 4.37.1, Mathlib v4.37.1. `lake build` succeeds; no `sorry`; `#print axioms` on all 21 theorems shows only `propext`, `Classical.choice`, `Quot.sound`.
- Not formalised: the parity argument of Theorem A, the gap theorem, all of Theorem C, correctness of the programs.
- Built against a Mathlib compiled from source, since the binary cache host was unreachable. `lake exe cache get` was therefore not tested.

## 7. Weak points to check first
1. Theorem A, step 1: genericity at the two boundary faces is quoted from multijet transversality, not written out.
2. Theorem C: relies on three properties of the spectral invariant and on the computation in Lemma 5.1 of 2404.05179; Example 6.4 is argued briefly.
3. The verifier is independent of the Rust finder but has the same author.

## 8. Next directions
1. **Trapezoids at every scale.** A square-free curve inscribes a special trapezoid of every size ε ≤ 1/2. Follow the resulting one-parameter family and look for a contradiction, or search for polygons with this property over a long range of scales.
2. **Wedge of lobes.** Port the search to Rust with cross-lobe squares as the objective, and use four or more lobes; success proves that the inradius alone never controls squares.
3. **Signed defect.** Replace Λ by a signed version for in-and-out coils; compute the action of tiny squares on explicit coils.
4. **Tubes for non-regular centres.** Run the gap certificate on spirals truncated at several depths.
5. **Formalise the parity step** of Theorem A for polygons, where transversality is linear algebra.
