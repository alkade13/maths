# Round 8, referee L: Theorem "all continuous shapes" (thm:allcont)

Object: `paper/manuscript.tex` at commit 168d3ee. Independent check, written before any other report on this theorem was read. The task was to refute the theorem. **I did not find an error in the proof.** All repairs below concern the text around it.

## 1. Verdicts

| Item | Verdict |
|---|---|
| Lemma `lem:propag` (propagation) | PASS |
| thm:allcont, Step 1 (coordinates, `eq:kappa`) | PASS |
| thm:allcont, Step 2 (N, w, eps, minimal pairs) | PASS |
| thm:allcont, Step 3 (`eq:regular`, reflection) | PASS |
| thm:allcont, Step 4 (degree, Z^-, Z^+, fourth vertex) | PASS |
| thm:allcont, Step 5 (new pair, contradiction) | PASS |
| remark on stable squares, `eq:packet` | PASS |
| `thm:strip` (statement; short proof redone; Lean statement read) | PASS |
| `thm:rigid` (1), (2) and `eq:detexact` | PASS |
| `lem:measrigid` | PASS |
| `lem:tangents` | PASS |
| `thm:allshapes` (1), (2), (3), also on an arc J | PASS |
| numerical test, H not monotone on the minimal pairs | no conflict; squares found |
| abstract (xxvii), `tab:seven`, `tab:eight`, status table | PASS |
| `rem:roughleft` | GAP (text only): G1, G2, G3 |
| outlook, item "Dense packets" | GAP (text only): G4 |

No FATAL item. No GAP in a proof.

## 2. Proof of thm:allcont, line by line

**Step 1.** v_1-v_2=i(v_3-v_2) gives the system rho_1 cos a + rho_3 sin b = 1, -rho_1 sin a + rho_3 cos b = 1 with determinant cos(a-b); its solution is the one in the text. v_3=v_2 happens only for alpha=beta=0, so beta != 0 is enough. For alpha=0: v_0=e^{is_2}(1-T+iT), and U'=(1+T^2)/((1-T)^2+T^2). kappa >= |T| is equivalent to |T|+2T^2 <= 1, true for |T|<=1/2. The integral of kappa is between beta^2/2 and 2beta^2. On a grid of beta in [-1/4,0): kappa/|T| in [1.37,2.00] and (U-beta)/beta^2 in [0.78,1.00]. v_0 != 0 in the whole range of alpha, beta. C is absolute and is fixed before N.

**Step 2.** beta in [-3w,-w] gives w <= |T| <= kappa <= 2 tan(3w) <= 7w. The negation of "-H-S theta is nonincreasing" gives a pair of direction minus with a climb; the signs are right. If H-S theta or -H-S theta were nonincreasing on one J_i, H would have bounded variation there, so the lemma applies. Minimal pairs exist by compactness. lambda/delta -> 0: the points where H first reaches H(a)+i delta give the disjoint pairs, and floor(x) >= x/2 for x >= 1.

**Step 3.** The sum of the decrements is at most 4C (2N/eps)(2N Lambda(delta_0)) = 16 C N^2 Lambda(delta_0)/eps <= 0.08 delta_0 < delta_0/2. The second condition follows from 100 C Lambda(delta_0) <= eps delta_0/(2N^2) <= delta_0/2. All delta_n stay in [delta_0/2, delta_0], where failure is assumed, so the iteration is legitimate, and Sigma(delta_0/2)>0 gives the contradiction. Arbitrarily small delta are obtained, so the later conditions C l <= w^2/8 and delta <= log(1+tau)/10 can be added.

*Order of choices:* C, then N (so w, eps), then delta_0, then delta (so l). No circle.

*Reflection.* z -> conj z changes g(theta) into g(-theta). conj S_n conj is again a similarity, the reflected curve is square-free and satisfies `eq:packet`. The sign sigma of a pair changes and a' goes to the left half. The table of the numbers lambda is only permuted. It is harmless that sigma changes, because Steps 4 and 5 treat both signs.

**Step 4.** ell(e^rho v_k)-c_k = rho+e_k-h_k is correct.
- *No monotonicity is used.* Only 0 <= h_k <= delta on the interval, with the values 0 and delta at the ends, is needed. This follows from minimality: a value above H(a)+delta or below H(a) inside gives a shorter pair.
- *Boundary.* On Z: rho=h_k-e_k lies in [-Cl, delta+Cl], so the faces rho=-2Cl and rho=delta+2Cl are never met. Some s_k is an end point. If h_k=0 there, then rho <= Cl; if h_k=delta, then rho >= delta-Cl. As delta >= 100Cl, Z^- and Z^+ are disjoint, and `eq:lowhigh` holds for all three k, also for those s_k that are in the interior. So low and high points are controlled although the zero set in the box may be complicated.
- *Fourth vertex.* H near A(s) enters only through the continuous function Q. If max Q on Z^- were less than min Q on Z^+, c_0 slightly above max Q on Z^- is a value of Q on the closed box, and the homotopy to rho-delta/2 needs only the signs on Z^- and Z^+. So nothing about H near the fourth vertex has to be known.
- *Homotopy of the other three.* The convex combinations keep the bounds [0,delta] and [-Cl,Cl], and the end values 0 and delta. The final map is affine, triangular, with one zero inside. Degree +-1.
- *Levels.* The spread is at most (0.04+0.1+0.103) log(1+tau) < log(1+tau). One constant added to rho moves all four levels by the same amount.
- `eq:newpair` holds even with 3Cl instead of 4Cl.

**Step 5.** The three uses of `eq:regular`: (i) lower bound l_x-eps l for |Delta_k|, k=1,2, and for the two pieces (a,s_k^+), (s_k^-,b) in the reversed case (monotonicity of lambda passes from 2Cl to 4Cl); (ii) lower bound (1-eps)l for |Delta_3| and exclusion of the reversed case; (iii) the final contradiction in J_j. All three are used for the right arc and direction. The case l_x <= eps l is allowed: the inequalities are then weak but true. |Delta_1-Delta_2| <= 4 eps l holds in all four cases (eps l, 2 eps l, or l_x+2 eps l <= 4 eps l).
The identity A^+-A^- = d_1A (Delta_1-Delta_2)+kappa Delta_2+(1-kappa)Delta_3+R is correct because the partial derivatives add up to 1; R <= 2Cl^2 since both s^+ and s^- are within l of (a,a,a'). The upper factor is 1-kappa+kappa/6+kappa/12+kappa/12 = 1-2kappa/3 <= 1-kappa/2; the lower one is positive. Position: A^+- lies in [a'+3w^2/8, a'+w/4+w^2/8], inside J_j because a' is in the left half. kappa/2 >= w/2 > eps. Contradiction to `eq:regular` as stated.

I looked for the usual hidden faults and found none: dependence of N on delta, use of a pair that is minimal in the wrong arc, a sign error in kappa Delta_2 (it has the helpful sign exactly because x has the direction -sigma), and loss of Z^+ (its absence is itself excluded by the degree).

**Lemma lem:propag.** The small square with arg v_0=0 and the other arguments negative exists: v_k=m(1+i^k i t), arguments t,0,-t,0 up to t^2, then rotate. The level functions of the three vertices are nu-functionals with the same nu; Re nu(dm+i^k dd), k=1,2,3, are independent (a_1+a_2+a_3=0 and i a_1-a_2-i a_3=0 force a=0), uniformly after scaling of dd. So w=0 is exactly the curve {v(t)}, and the degree on B is +-1. In the line case a radial direction e at angle 0 would make g unbounded. If J is the circle minus one point the argument is the same. The end uses thm:allshapes(3), see G2.

## 3. The chain

- **Stable squares.** An arc that winds twice in a thin neighbourhood contains, for every interval I shorter than 2 pi, a cross-cut of the sector over I. Equal levels are harmless, since a function f_k is chosen for each k. Non-degeneracy over the closed B gives four different vertices. "Infinitely many n, the same n for all four levels" is what `eq:packet` says.
- **thm:strip.** Being a square is four real linear equations. With M the invertible matrix in the tangential coordinates they read x+M^{-1}M'y=0, and Poincare-Miranda gives a zero if |M^{-1}M'y| <= a. Two disjoint consecutive arcs exclude the point square. K does not depend on a. The Lean statement is the same (it asks this of the arcs 0 and 1). I did not run Lean.
- **eq:detexact** was compared with a numerical determinant at 4 random sets of directions: ratio 1 up to 2e-15.
- **lem:measrigid.** (a) The passage to z=m+d is a linear change of variables, so "almost all" is kept. (b) Step 1: A and B are continuous because translations are continuous in L^1 and |E|=1; |A+2i| is bounded by a mean over the disc of radius 3r. (c) Step 2: the series is sum 4^{-j}2^{j+2}=8 and the radii stay below 2R. (d) Step 3: the substitution is right; the kernel depends on z also through E, with the regularity of E, which is enough. (e) Step 4: v_1, v_2, v_3 are in the disc B(w,rho) by the first order gain 1.25 a rho against O(a^2); the rigid field satisfies `eq:Elin` with A != 0. U without p is connected. Correct.
- **lem:tangents.** The infinite derivative is treated correctly. Only the parts of the arcs near the vertices are used, so the lemma is local in theta.
- **thm:allshapes(1),(2) on an arc J.** Only squares with all vertices over J are used, and the curve is only needed near these vertices. So (2) holds on J for a curve that satisfies `eq:packet` on the circle, with nothing assumed about H off J. The passage from "H'=R at every point with a tangent" to "no infinite derivative on J'" is what makes the theorem of de la Vallee Poussin work: for continuous F of bounded variation, the singular part of the measure lives on the set where F'=+-infinity. H-P is continuous, P is smooth on J', and the statement is applied on compact parts. The use is right. The null set argument for H'=+infinity needs only outer measure. Correct.
- **(3).** Correct.

## 4. Attempt at a numerical conflict

H(theta)=sum_{k<K} 0.02*0.6^k cos(20000 q^k theta+phi_k), random phases, on the spiral r=exp(H(theta)-p theta), p=1e-6 and 1e-7. This is a truncated Weierstrass series with slowly decaying amplitudes, and its terms have maximal slopes 400(0.6q)^k. I computed the shortest pairs x, y of height delta on a grid, with H **not monotone** on them: H decreases on 32 to 42 per cent of the interval, and falls back by up to 0.38 delta. I followed the zero set of the first three equations from (a,a,a',0) through the box, took c_0 between the values of Q at its ends, rounded the four levels to turns of the spiral, and solved for the square by Newton's method.

| q, K, delta, distance of arcs | cases (phases, direction) | result |
|---|---|---|
| 6, 3, 0.045, 0.10 | 2 | path goes from low to high; squares on both spirals |
| 5, 4, 0.038, 0.06 | 4 | the same |

In all 6 cases Q is larger at the high end by 0.020 to 0.046, that is, the new pair would be shorter and lower, as Step 5 says; the measured (A^+-A^-)/l agrees with the formula (for example 0.7804 and 0.7800). In 12 of 12 runs a square was found inside the box B, with one vertex on each chosen turn, residual below 1e-13 and relative side 0.06 to 0.10. In two cases the first run turned back to its start; this was a too large step of my path tracer, and with a step 10 times smaller the path went to the high end. For these H the theorem's mechanism works although neither x nor y is a monotone piece. This is floating point evidence, not a proof. (arcs of length w > 1/100 were used, so the constants of Step 2 were not tested literally.)

## 5. Text: repairs

**G1 (`rem:roughleft`, size of the squares).** The text says of the other results that their squares "are arbitrarily small there". This is false for thm:lip and for the proof of thm:peaks given in Part VII: these squares are close to centred ones, so they have the size of the packet. Replace

> We keep these results: part (2) of Theorem~\ref{thm:allshapes} is used in the proof, and the others say more about the squares, which are arbitrarily small there.

by

> We keep these results: parts (2) and (3) of Theorem~\ref{thm:allshapes} are used in the proof, and Theorem~\ref{thm:blowup} and Corollaries~\ref{cor:onepoint}, \ref{cor:zyg} and~\ref{cor:lacunary} say more about the squares, which are arbitrarily small there. (The squares in the proofs of Theorems~\ref{thm:lip} and~\ref{thm:peaks} are close to centred ones.)

**G2 (same sentence).** The proof uses part (3) of thm:allshapes as well (last line of the proof of lem:propag). Included in the text above.

**G3 (`rem:roughleft`, list of what is not covered).** Two limits of the hypothesis are missing: g has to be continuous, and the levels have to fill an interval. Turns with radial segments (g with jumps) are limits of nested homothetic curves and are not covered. In the last paragraph replace "(c) Round packets, which need not contain squares." by

> (c) Round packets, which need not contain squares. (d) Homothetic layers that contain radial segments, that is, functions $g$ with jumps.

**G4 (outlook, item "Dense packets").** The sentence before speaks of blocks from Proposition prop:blocks, which are not known to satisfy `eq:packet`. Replace "If these packets are homothetic with a continuous shape, the shape is a circle (Theorem~\ref{thm:allcont})" by

> If such packets are homothetic in the sense of \eqref{eq:packet}, with a continuous shape, the shape is a circle (Theorem~\ref{thm:allcont})

**Optional.** In Step 1 write "|s_1-s_2|,|s_3-s_2|<\frac14" where the set of squares is called open.

The abstract item (xxvii), the rows in `tab:seven` and `tab:eight` ("every continuous g: round"), and the status row (paper proof, uses thm:strip and de la Vallee Poussin) claim what is proved. The outlook does not claim that layers of a square-free curve are homothetic. The comment after the proof (new length about (1-kappa)l-kappa l_x, correction with derivative -kappa) is correct.

## 6. Not checked

- The Lean files were not compiled; only the statement of `thin_strip` was read.
- The book of Saks was not opened; the theorem was used as I know it.
- Propositions prop:secondblow, prop:climbs, Corollaries cor:zyg, cor:lacunary, Theorems thm:blowup(2), thm:peaks, thm:lipfol: only read where the text around thm:allcont refers to them.
- Steps 0 to 3 of thm:lip (not used by thm:allcont; only its remark on stable squares is).
- thm:rigid(3) and the programs of the repository.

Scripts: `/tmp/claude-0/s/701019664840/scratchpad/r8/refL/t.py`, `t2.py`, `d.py`.

*Added after the verdicts were written:* I then looked at the verdict table and the first part of the report of referee K. It reaches the same conclusion on the proof (no FATAL item). I changed no verdict.
