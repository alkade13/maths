# Round 8, referee G: twisted strands (r8/p5/twist.tex)

24 Dec. Independent audit; the author's notes were read only after my own check of the proof. All proof steps were checked by hand; the numerics are floating point (own code, no author script imported).

| Item | Verdict |
|---|---|
| thm:twist | **PASS** as [ii]. No gap found. Four clarifications (G1-G4) |
| cor:hairpin | **PASS** as [ii]. Title and "What this changes" claim more than is proved (G5-G7) |
| thm:hairpin | **PASS** as [ii]. One clash of notation (G8) |
| rem:left and the paragraph after prop:unwind | must be changed; texts in G9, G10 |

No FATAL, no GAP. The statement that a radial segment twisted by more than 8 pi forward and back always gives a square is correct.

## 1. thm:twist, line by line

- **eq:kite, eq:kiteid.** Recomputed: sqrt2 v1 = e^{-i pi/4}(v2+i v0), sqrt2 v3 = e^{i pi/4}(v2-i v0), |v1|^2-|v3|^2 = 2 v0 x v2. Correct.
- **Step 0.** In both cases one arc with omega_j >= omega lies strictly between B and A or C, so min_C-max_A > omega+omega_j. Hence g > omega_j >= omega and g > 0, also if omega=0. This is the only place where *four* arcs are used. With three arcs g>0 still holds, but omega/g is not bounded, and then (eq:twangle) has no constant.
- **Step 1.** thm:kitecentre is stated for a Jordan curve; its proof uses only the paths L, E, sigma', sigma''. It puts v1 on sigma' and v3 on sigma'', so on two different arcs. |p|=1/2 gives the angle arcsin 2w. Correct.
- **Step 2.** The points k(1), e(1) exist because 4 pi > 1/2+2 tau. kappa is continuous on the closed set |k|>=1/2 (J is one interval), alpha on all of [0,1]. (eq:twends) follows from K in |z|<=1, E in |z|>=1-w. |x| <= 1/2+1/2+2/5+0.007 = 1.407. Correct.
- **Step 3, signs.** 1.0034 sin 1.41 = 0.9905 < 1, so Re(1 +- i v0/v2) > 0, and the two arguments lie within 3pi/4+0.45 = 2.81 < pi. This is where the openings <= 1/2 are used; the opening 1 allowed for isolated rings would give |x| up to 2.4 and the step fails. A variation >= 4 pi contains a full window [beta-pi, beta+pi] mod 2 pi, whatever the back-running. For a=0: delta Psi = -(|Y|^2-|X|^2) < 0 for both values of delta. For b=0: Phi_2 >= 0.0164.
- **Step 3, Poincare-Miranda.** The four sides in cyclic order are {b=0} (Phi_2>0), {a=a0} and {b=b0} without N (Psi*>0), N (Phi_2<0), {a=0} without N (Psi*<0). They are paired correctly. The corner (0,b0), where the sign of Psi is not known, is inside N, where Phi_2<0 holds for *all* t1,t3 because 2-4w < 2(1-w)^2. The other two critical corners lie on {b=0}, where only Phi_2 matters. The two closed sets where the sign of Psi* is prescribed are disjoint because a0>0 and N is open; on Z they agree in sign with delta Psi; so Tietze applies. A common zero lies in Z with Psi=0. Correct.
- **Step 4.** The missed sets are relatively open, their infima are positive and not missed, and compactness of G gives the bound b<=m(G) for every a0. Correct. m(G) may lie outside B°; this is harmless (G3).
- **Step 5.** Recomputed: g <= h <= 4w; 2|k||e| >= 2(1-8w) >= 1.946; eps x1 <= u/1.9; (X-y)/(X+y) <= (X+omega)/(X-omega) <= 1+2 omega/g <= 3; 3/1.9 = 1.579 < 1.6. The signs for G_1^eps and G_2^{-eps} are right (delta varsigma = eps, and delta(|sigma'|^2-|sigma''|^2) = |Y|^2-|X|^2 for both delta).
- **Step 6.** Down: |e|^2 falls by >= g in every second step but is >= (1-w)^2; no angles are used, so all sign pairs are allowed. Up: the sums telescope to <= 6w, the drift is <= 9.6w = 0.032 < tau = 0.2, and all four moduli stay in the window 1 +- 8w up to and including the step where the chain leaves the ring. There (eq:twends) puts the angle in the cone, a contradiction. Both versions (start b=1 in G_1^eps with sign of e; start a=1 in G_2^{-eps} with sign of k) are correct.
- **Step 7.** The four cases are exhaustive given Step 4. In every case the first b is in B° (|e|^2 <= 1+2w), all a are > 0, and the next point exists. For equal signs one pair suffices. For different signs the pairs (eps,-eps) and (-eps,eps) force (iii) and (iv), so G_1^eps is a-full and G_2^eps is b-full, and (i) for the pair (eps,eps) gives an infinite down chain. Correct.
- **Non-degeneracy.** v1 and v3 are on radially separated arcs, so v1 != v3 and v0 != v2. All four points are on S. Injectivity is not needed.

**Examples by hand.**
- Law of Gamma_T, d(t)=kappa^(2^t), radius c -+ d. Let D = d(2 pi). There is a small kite: v0 on K at level -(kappa+s) with s = D(1-|d'(0)|/2) > 0, v2 on the exit at angle about D/2, v3 one turn deeper (level -D), v1 two turns deeper (level negligible). So the fastest known law does not help. Gamma_T itself has no strand from 0, so there is no conflict with thm:O.
- Fermat arm: K has many turns in [R/2,R], so (a) fails. If it is cut to a thin ring with radial ends, the net angle is >= 16 pi and thm:cross already gives a square.
- Twist that unwinds at larger radius: this is the standard case; the order of the arcs plays no role.
- Net angle pi: v0 is close to -v2 and v1, v3 are close to -+i v2. The square has side about sqrt2 R. It is not small.

## 2. cor:hairpin

- (1) gamma_i = K_i, Sigma_i, E_i satisfies all hypotheses: E_i stays in |z| <= 1.42R because gamma_i stops at the first point there, and (I) controls K_i already from (sqrt2-1)R-2w = 0.408R < R/2. The passage from opening 1 to 1/2 is a *hypothesis* of the corollary, not a consequence.
- (2) max-min is subadditive over consecutive arcs, so the rest has variation >= V-3(4pi+eta) = 4pi+eta. After shortening, strict monotonicity gives strict separation. Area: 8 pi R^2 + 8 pi * 2wR <= 8.06 pi R^2 <= 9 pi R^2. Correct.
- Last claim: correct (two arcs forward, two back). The arm is any arc from 0 to |z|=1.42R; nothing is needed about the other arm.
- Sigma_i needs nothing more than strict monotonicity of |z| for (2).

## 3. thm:hairpin (doubling)

Correct. Macroscopic squares: compactness, for a sequence eps_j -> 0, so "for all small eps" is justified; the threshold depends on X. No transversality is needed. Small squares: three vertices on one strand, or all four, are impossible because the magnified limit would lie on one line, or have three collinear vertices; opposite pairs on parallel lines are impossible; so 2+2 with adjacent pairs and h = (2 s_*+o(1)) eps. Alternating sum: t0-t1+t2-t3 = eps[(s1-s0)+(s2-s3)] = +-(1+o(1)) h^2/s_*. Taylor: D^2 t = -kappa/(1-t kappa) X' x X', and cos^2 is equal in both diagonals in the limit, so the other side is o(h^2). The tip (two rays) and the end s=L (X prolonged) are covered. My own check with a curve of changing curvature: defect*s/h^2 in [-1.117,-0.932] for eps=0.01 and [-1.031,-0.979] for eps=0.003, as predicted (-1).

## 4. Numerical attack (own code: scratchpad r8/refg/attack.py, quad.py, run3.py, few.py)

Strands in coordinates (arg z, |z|^2-1): four deep arcs of 4 pi in disjoint radius intervals (thickness ratios up to e^9), random order, 40% with back-running; radius laws linear, exponential, double exponential, random monotone, power, non-monotone; random mouths. Search for v0 on k, v2 on e, v1 and v3 on different deep arcs: scan and bisection, then a quad-tree search.

| Test | N | strands without a kite |
|---|---|---|
| 4 arcs, w/R=1/300, random cones up to 0.5 | 40 | 0 |
| 4 arcs, w/R=1/1000, random cones | 150 | 0 |
| 4 arcs, w/R=1/300, exactly radial ends, exit angle 0 | 140 | 0 |
| 4 arcs, w/R=1/300, exactly radial ends, exit angle pi | 102 | 0 |
| 4 arcs, w/R=1/3000, radial ends, exit angle 0 | 74 | 0 |
| 3 arcs, exit angle 0 | 102 | 0 |
| 2 arcs, exit angle 0 | 76 | 0 |
| 1 arc of two turns | 146 | 0 |
| 1 arc of one turn | 90 | 36 |

My first solver (a fixed-point iteration) reported 2 misses in 150 (seeds 18, 29). Both were failures of that solver: the quad-tree finds the squares (residual 3e-12, side 0.0044 and 0.0047). It was then used as a fallback in all rows of the table where the first solver found nothing. (Two early control runs with 1 and 2 arcs that used the first solver alone reported 34 of 120 and 35 of 100 strands without a kite; they are superseded by the rows below 3 arcs. Two early runs were cut off by the time limit and are not counted.)

Few turns, |z| strictly increasing, radial ends, v1 and v3 on any turn including the mouths: 0.6 turns forward and back: 4 of 7 without a kite; 0.9 turns: 6 of 10; **1.2 turns: 0 of 555; 2.2 turns: 0 of 337.** So the constant 8 pi seems far from optimal; the threshold may be near one turn. No certificate, and "no kite" does not mean square-free, since only squares of kite type were searched.

## 5. Consistency

- thm:cross needs a net angle >= 11 and no separated turns; thm:twist needs separated turns and no net angle. No conflict.
- thm:rings (1)-(4), cor:tworings: compatible, and stay true.
- thm:F, thm:O, thm:phase(2) and the free continuation after thm:free: none contains a strand from 0 through a thin ring with cones on both sides.
- prop:unwind stays true, but the text after it describes a case that no longer exists for monotone radius (G10).

## Findings with replacement texts

**G1 (introduction of the subsection, wrong in one case).** The kites are small only if entry and exit have about the same direction. Replace "The squares are small kites: ... which lie between them." by

> The squares have two opposite vertices $v_0,v_2$ on the strand, near the place where it begins to wind up and near the place where it has unwound, and $v_1,v_3$ on two deeper turns. If the strand leaves the ring in the direction in which it entered, these squares are small, of size $O(w)$. If it leaves in the opposite direction, their side is about $\sqrt2R$.

**G2 (Step 1).** After "By Theorem~\ref{thm:kitecentre}" insert

> (its proof uses only the four paths, not that they are on a Jordan curve, and it gives $v_1\in\sigma'$, $v_3\in\sigma''$)

**G3 (Step 4 and Step 7(iii)).** After "so $m(G)$ is not one of them" insert "(it need not be in $B^\circ$)". In (iii), after "and this $b$ is not missed by $G_2$" insert "and is in $B^\circ$ as in (i)".

**G4 (Step 3, Tietze).** Replace "By Tietze's theorem there is a continuous function" by

> Choose $N$ relatively open. The sets $\{a=0\}\setminus N$ and $(\{a=a_0\}\cup\{b=b_0\})\setminus N$ are compact and disjoint, and over them $\delta\Psi$ has on $Z$ the signs $-$ and $+$. So by Tietze's theorem, applied first over these two sets and then on $Q$, there is a continuous function

**G5 (title of cor:hairpin).** "isolated rings carry no concentrated area" is proved only for monotone radius. Replace by

> [isolated rings with monotone radius carry no concentrated area; \bII]

**G6 ("What this changes").** Replace the first sentence by

> The expectation stated in earlier versions of Remark~\ref{rem:left} is refuted, and with it the plan to build a germ of large winding from nested isolated rings in which $|z|$ is monotone along the arms.

In the next sentence insert "(with cones of opening $\le\frac12$)" after "infinitely many isolated rings $A(R_k,w_k)$". Replace item (b) by

> \item[(b)] arms whose directions just below or just above the ring vary by more than $\frac12$. This contains all thick packets.

**G7 (few turns, understated).** The theorem leaves open everything up to $8\pi$, that is four turns, not "one or two". Replace the two sentences "We do not know whether a radial segment ... no concentrated area." by

> For a radial segment that is twisted forward and back by at most $8\pi$ nothing is proved. In floating point we found kites in all of $892$ random examples with $1.2$ or $2.2$ turns, and examples without kites for $0.6$ and $0.9$ turns, so the constant is probably far from optimal. This matters less, since a bounded number of turns carries no concentrated area.

**G8 (thm:hairpin).** $s_0$ is used for the length of the straight part and for the coordinate of $v_0$. In the statement and at the tip write $X(s)=s$ for $0\le s\le l_0$.

**G9 (rem:left, new wording).** In the first paragraph replace everything from "We have no theorem against this configuration." up to "since the discs are nested." by

> If the openings of the cones are at most $\frac12$, there is one more restriction: by Corollary~\ref{cor:hairpin} no arm contains in the ring four radially separated arcs of two turns each. In particular a radial segment that is twisted in the ring, with increasing radius, forward by more than $8\pi$ and back again gives a square, however fast its radii converge. (We had expected the opposite.) So if $|z|$ is monotone along the arms in the ring, they wind there by at most $16\pi$, and rings of this kind carry no concentrated area at $0$. What is left are rings with many turns that are not radially separated.

This refers forward to cor:hairpin; that is fine in LaTeX. The second paragraph ("Rings that are not isolated are not covered ...") stays.

**G10 (text after prop:unwind).** Replace from "In the case that is left in Remark~\ref{rem:left} the net angle" up to "But again it gives only necessary conditions." by

> For the rings left in Remark~\ref{rem:left} the net angle of the arms is bounded, so no twist with a large $|N_k|$ straightens them. A twist with $N_k=0$ that turns the middle of the ring forward straightens only arms along which $|z|$ is monotone, and by Corollary~\ref{cor:hairpin} these wind by at most $16\pi$ if the cones have openings $\le\frac12$.

**G11 (what remains open, one sentence).**

> \textbf{Open:} can a square-free Jordan curve have, around one of its points $0$, infinitely many thin round rings $A(R_k,w_k)$, $w_k\le\frac1{300}R_k$, $R_k\to0$, in which the arms wind by angles that tend to $\infty$, if either no arm contains four radially separated arcs of two turns each in the ring, or the directions of an arm just inside or just outside the ring, in $\frac12R_k\le|z|\le1.42R_k$, vary by more than $\frac12$?

## Compilation

Inserted after rem:left into a copy of the manuscript (scratchpad only): compiles, no undefined reference from twist.tex. (`tab:eight` is undefined in the manuscript itself, independently of this text.) In twist.tex the sentence before the theorem, "Remark~\ref{rem:left} expects that ...", must be changed together with G9, for example to "One could expect that a radial segment which is twisted forward and back in a thin ring can be square-free, if its radii converge fast enough."

## Not checked

- No certified (interval) computation of a kite, and no run of the exact polygon finder.
- The few-turn statistics are floating point and cover only squares of kite type.
