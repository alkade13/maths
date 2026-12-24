# Round 9, referee M: Theorem "twisted strands" (thm:twist, 20.28) and its corollary (cor:hairpin, 20.29)

Object: `paper/manuscript.tex` at commit 4ad78c2, lines 2510-2595; the summaries at the same commit. Independent check in a clean context; no earlier referee report was read. **No error was found in the proof of the theorem or of the corollary, and no FATAL item.** All gaps are in wording: places that describe the results claim slightly more than is proved, or use "winds"/"turns" where only the range of arg z is bounded.

## 1. Verdicts: mathematics

| Item | Verdict | What was checked |
|---|---|---|
| Definitions used (A(R,w), cone, opening, variation = max - min of a lift), `eq:kite`, `eq:kiteid` | PASS | multiplied out, signs correct |
| Statement of 20.28 | PASS | hypotheses are complete; w ≤ R/300, both openings ≤ 1/2 and strict separation are all stated and all used |
| Step 0 (three arcs, g > 0, g ≥ ω) | PASS | strict separation gives g > (width of the omitted arc) ≥ ω, also for ω₂ = ω₃ and for ω = 0 |
| Input `thm:kitecentre` with its proof | PASS | constants 2.6Rw > 2wR, 1/4+1.69-2·0.99² < 0, 1.42² > 2; the proof uses only paths, and v₁, v₃ come from *different* arcs, as Step 1 claims |
| Step 1 (alignment, arcsin 2w < 0.007) | PASS | p is in C(J) because abs(p) = 1/2 is in the range of (a) |
| Step 2 (arcs k, e; `eq:twends`; abs(x) < 1.41; `eq:twcross`) | PASS | 1/2+1/2+2τ+0.007 = 1.407; k may return to abs(z) < 1/2 or to 0, κ is not used there |
| Step 3, kite geometry | PASS | 1.0034·sin 1.41 = 0.9905 < 1; 3π/4+0.45 = 2.81 < π |
| Step 3, claim (Tietze, Poincaré–Miranda in dimension 4) | PASS | G is closed because Ψ ≠ 0 on Z; the corner (0,b₀) is covered by N; N has to be taken as an interval of the boundary with Φ₂ < 0 also on its closure, which is possible |
| Step 4 (fullness, m(G), n(G)) | PASS | missed sets are relatively open; m > 0 since 0 is not in B°; n > 0 since a > 0 on G over B° |
| Step 5 (`eq:twlevel`, `eq:twangle`) | PASS | 2(1-8w) > 1.94; from ε sin x small and abs(x) < 1.41 one gets x small; (X+ω)/(X-ω) ≤ 1+2ω/g ≤ 3; 3/1.9 < 1.6 |
| Step 6 (finite descent) | PASS | each second step changes abs(e)² by ≥ g > 0; sum of h ≤ 6w in both cases; the values stay in [1-8w, 1+8w]; 9.6w = 0.032 < τ; all b stay in B° |
| Step 7 (cases (i)–(iv), signs of e and k) | PASS | the case list is exhaustive; each start point and each step was checked, also m(G₁) = m(G₂), n(G₁) = n(G₂); the last pair (G₁^ε, G₂^ε) needs only `eq:twlevel`, which has no sign condition |
| Edge: small winding | PASS | (b) requires a range ≥ 4π on each of four arcs; nothing is claimed below that |
| Edge: equal radii | PASS | excluded by the strict inequality in (b), which is needed (sign of Ψ at v₀ = 0, and g > 0) |
| Edge: arcs that touch abs(z) = R-w or R | PASS | all inequalities in the ring are used in closed form |
| Edge: degenerate square, repeated vertices, S not injective | PASS | v₁, v₃ have different moduli, so v₀ ≠ v₂ and the four points are distinct |
| Edge: orientation of S, of the arcs, order of the σ_j | PASS | the pieces of the arcs are only used with θ from β-π to β+π |
| 20.29 (1) | PASS | an isolated ring gives K, Σ, E as in the theorem, since (√2-1)R-2w < R/2 and γ_i stops at the first point on abs(z) = 1.42R |
| 20.29 (2), bound 16π | PASS | variation is subadditive, V-3(4π+η) = 4π+η; strict monotonicity gives strict separation after shortening |
| 20.29 (2), bound 9πR² | PASS | 8πR²+16πwR ≤ 8.06πR² |
| 20.29, last claim (twisted radial segment) | PASS | two arcs forward, two back; the direct theorem applies |
| Σ R_k² < ∞ for disjoint rings, no concentrated area | PASS | from R_{k+1} < R_k/260 and (2) |
| Introductory paragraph, size of the squares | PASS | correct for exactly radial ends, which is what the paragraph is about; not for general cones, where Step 1 or the test gives squares of side ≥ 0.49R also for equal directions |

## 2. Verdicts: descriptions of the result

| Item | Verdict |
|---|---|
| Table 1 row, HANDOFF items "Round thin rings", "Lean", "Specialist review" | PASS |
| Remark 20.18 (`rem:left`) | PASS (with "variation" as defined in the section) |
| G1. abstract, (xxv) | GAP (wording) |
| G2. paragraph "What this changes", sentence and item (a) | GAP (wording) |
| G3. Table 11 (`tab:eight`), row on monotone radius | GAP (wording) |
| G4. open problem (O2'), "at most eight turns" | GAP (wording) |
| G5. SUMMARY.md, item 3 | GAP (wording) |
| G6. SUMMARY.md, table row 2 | GAP (small overclaim) |
| G7. HANDOFF.md, "always gives a square" | GAP (missing hypothesis) |

**Common reason for G2–G5.** "Variation" is max - min. The corollary bounds the *range* of arg z by 16π, not the number of turns run through. An arm with strictly increasing radius that goes forward and back by 1.9 turns a hundred times has range < 4π. It has no arc with variation 4π at all, so the theorem says nothing about it. The area bound 9πR² does cover it, so "no concentrated area" stands.

**Second point.** The corollary needs *strictly* monotone abs(z); the summaries say "monotone". For merely monotone abs(z) the same proof gives 22π instead of 16π: an arc of Σ_i with constant abs(z) is an injective path on a circle, so it has variation < 2π, and at most three such arcs have to be dropped at the cuts. So the area statement holds in both cases, the number eight is proved only for strict monotonicity.

### Replacement texts

**G1** (abstract). The cones are needed for R/2 ≤ abs(z) ≤ R and up to 1.42R, which is not "just inside and just outside". Replace

> A strand from a point of the curve that stays in cones of opening $\le\frac12$ just inside and just outside a thin ring, and contains in the ring four radially separated arcs of two turns each, contains a square, whatever its net winding is.

by

> Let a strand start at a point of the curve, cross a thin round ring of radius $R$ around it and end at distance $1.42R$. If it stays in cones of opening $\le\frac12$ before the ring, from distance $\frac R2$ on, and after it, and contains in the ring four radially separated arcs of two turns each, then it contains a square, whatever its net winding is.

**G2** (paragraph "What this changes"). Replace "only if each of them winds a bounded number of times" by

> only if $\arg z$ has variation at most $16\pi$ along each arm in each of them. (The arm can still run forward and back many times within this range; the bound for the area includes this.)

In the first sentence replace "in which $|z|$ is monotone along the arms" by "in which $|z|$ is strictly monotone along the arms and $\arg z$ has large variation", and "no germ of large winding made of" by "no germ made of". Replace item (a) by

> \item[(a)] rings with many turns, but at most three radially separated double turns on each arm. If $\arg z$ has variation $>16\pi$ along the arm, then $|z|$ is not strictly monotone on it, and the turns are not round on the scale of their distance. The other possibility is an arm that runs forward and back many times with variation $\le16\pi$; if $|z|$ is strictly monotone on it, it carries no concentrated area;

**G3** (`tab:eight`). Replace the first column by

> isolated ring, $|z|$ strictly monotone along an arm, range of $\arg z$ more than $8$ turns, cones of opening $\le\frac12$

**G4** (O2'). Replace "An isolated thin round ring with monotone radius around a point of a square-free curve, with cones of opening $\le\frac12$, has at most eight turns on each arm (Corollary~\ref{cor:hairpin}). Is this also true if the turns are not radially separated?" by

> In an isolated thin round ring around a point of a square-free curve, with cones of opening $\le\frac12$ and strictly monotone radius, $\arg z$ has a range of at most eight turns on each arm (Corollary~\ref{cor:hairpin}). Is there such a bound if the turns are not radially separated?

**G5** (SUMMARY.md, item 3). Replace "an arm on which |z| is monotone winds at most 8 turns, forward and back. So such rings carry no concentrated area." by

> the angle along an arm on which |z| is strictly monotone has a range of at most 8 turns (it may still run forward and back within this range). So such rings carry no concentrated area.

**G6** (SUMMARY.md, table, row 2). Up to eight turns no square is proved, so "closed" is too much. Replace "isolated rings with monotone radius and cones of opening ≤ ½ closed" by

> isolated rings with strictly monotone radius and cones of opening ≤ ½: squares if the angle has a range of more than 8 turns, and no concentrated area in any case

**G7** (HANDOFF.md). Replace "a radial segment that is twisted in a thin ring, with increasing radius, forward by more than four turns and back always gives a square (Corollary 20.29)" by

> a segment from a point of the curve that is radial up to a thin ring (w ≤ R/300), is twisted in it with strictly increasing radius forward by more than four turns and back, and is radial again up to 1.42R, always gives a square (Corollary 20.29)

## 3. Attempt to refute the theorem numerically

Floating point, one process, 16 s. w = 1/300, 150 random strands: four consecutive legs of exactly 4π with random signs, a fifth leg to the exit direction, increasing radius, leg widths random, spread over three decades, or geometric in either direction; exit direction equal or opposite to the entrance, in part of the cases shifted by up to 0.4; ends radial or oscillating in cones of opening < 0.48. Only the pairs of arcs from Step 0 were searched, with v₀ on the first and v₂ on the last part of S. The separation is weak here (consecutive legs share an end point).

- Squares found in 150 of 150 cases. Diagonals from 6.6·10⁻⁴ to 1.41 for equal directions (up to the shift), from 1.41 to 2.00 for opposite ones.
- Control: a second program run rebuilt 100 strands as dense polylines and measured the distance of all four vertices from them: at most 8·10⁻⁵ w, and at most 5·10⁻⁶ of the diagonal.

So there is no sign of a counterexample. This is evidence only, not a certificate, and it covers only increasing radius; strands with back-running radius were checked by the proof alone.
