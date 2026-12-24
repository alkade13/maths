# Round 9, referee P: transit arcs (`t1.tex`, `t3.tex`)

Objects: `t1.tex` (md5 43ab5ed0...) and `t3.tex` (md5 819a4ba7...) of 24 December. Independent check in a clean context; I wrote none of it and did not read the author's notes. `lem:cx-square` and `lem:cx-four` of `part1.tex` were taken as proved; I checked that their hypotheses hold wherever they are used.

**No FATAL item.** All theorems, corollaries and lemmas of `t1.tex` are correct as stated, with correct constants. One proof there needs a more exact sentence (G3). In `t3.tex` there are two real but easily repaired gaps: a wrong prolongation of F in Prop. `tr-class`(1) (G1), and a missing hypothesis in Cor. `tr-K` (G2). The other gaps are wording.

## 1. Verdicts

| Statement | Verdict | Remark |
|---|---|---|
| `lem:tr-sign` | PASS | Z is compact and avoids the boundary by (i); (ii), (iii) of `lem:cx-four` are not used |
| `def:tr-mon`, 0-increasing = graph, properties of F, f, `eq:tr-Ff` | PASS | `eq:tr-Ff` only for u >= alpha+omega; this matters in G1 |
| Pattern `eq:tr-L` | PASS | all identities between L_1, L_2, l, l', W recomputed |
| `lem:tr-growth` | PASS | |
| `thm:tr-A` | PASS | first-failure argument correct, see 2; clarify which Z is meant in (c), G4 |
| `cor:tr-packet` | PASS | also for non-integer K |
| Sentence after `cor:tr-packet` | GAP (wording) | G5 |
| `cor:tr-ring` and the sentence after it | PASS | |
| `thm:tr-in` | GAP (two sentences of the proof) | G3; the statement is correct |
| `cor:tr-packetin` | PASS | |
| `thm:tr-C`, Steps 1-5, (1), (2) | PASS | all term counts recomputed, see 2 |
| "turns of any shape" before `thm:tr-C` | GAP (wording) | G6 |
| `prop:tr-class`(1), first direction | PASS | |
| `prop:tr-class`(1), converse | GAP (proof wrong as written, statement true) | G1 |
| `prop:tr-class`(2) | PASS | |
| `prop:tr-class`(3) | GAP (wording) | G7 |
| Text after `prop:tr-class` | GAP (wording) | G8 |
| `cor:tr-K` | GAP (missing hypothesis) | G2; also conditional on `thm:tr-B`, `cor:tr-J1`, which I did not audit |
| `rem:tr-limits`(1) | GAP (wording) | G9 |
| `rem:tr-limits`(2), (3) | PASS | (3): the conclusions then hold up to tau'-omega of the shortened path |

## 2. The delicate points

**First failure in `thm:tr-A`.**
- *Hypothesis (i)* holds for the part from t_s on, and for every shorter part [t_s,t]: alpha+2pi(A+B)+beta < u_s = min theta_0, and theta_k(1)+nu_k = tau+nu_k > tau+beta. The three lower paths are always the whole path, so the shortening does no harm.
- *Several points of the path at one level.* `eq:tr-C2` at level u needs only *one* time t with level u and *one* point of Z over it with E <= 0. The bound F(u-omega) <= f(u) <= rho_0 holds for every point of level u. So neither the choice of the time nor the choice of the branch of Z matters.
- *The sign.* No connected family is used. `lem:tr-sign`(2) gives, over every t, a point with E<0 as soon as E != 0 on Z over [t_s,t] and all points over t_s have E<0. The second condition holds at all points over t_s, because `eq:tr-Eup` holds at every point of level u_s.
- *The ratio.* It is proved only from levels <= u*, and the inequality at u* itself comes from a limit (Z is compact). This is not circular. If s* = t_s, the argument needs `eq:tr-Eup` only.
- *Steps of the growth lemma.* The starting points w are in the allowed range [v_0-L_1, v*-L_1]. The last step may go beyond v*-L_1, which is harmless, since F is nondecreasing. The value is 1.3442 <= 1.345; then 2-1/1.345 = 1.2566 < 1.26, and |xi| <= 0.386.
- *Point squares* are excluded by nu_1 != nu_2 and injectivity.
- *(3)* holds at every time after t_s with level >= u_0, because there is a point with E<0 over every such time.

**`cor:tr-packet`.** A >= 497(K+1)C (400 is used), S_{j+1}-S_j <= 0.00252 Ap (0.003), eta <= 0.0188, B <= 1.018A+..., delta <= 0.0051. All levels used are in the packet. X/1.26 >= 1.269 b, so v_X-L_1 is beyond the packet. 1.9(N/(401H)-1) >= N/(220H) needs N/H >= 9900, which holds.

**`cor:tr-ring`.** u_s-l = u_1'+l' >= u_1, and u_s > alpha+W. In (c) the levels of the points 0, 1, 3 are >= u_1+omega, so rho >= F(u_1). Correct.

**`thm:tr-in`.** The step costs at most 2(eta+delta)P_0, because y <= P_0. The sum is 7(eta+delta)P_0 against x_* = 16(eta+delta)P_0, so |xi| <= 0.490 < 1/2. Three steps are enough for eta <= 1/2. x_* > 0, as L_2 > L_1.

**`cor:tr-packetin`.** eta Q <= 0.0089, D Q/b <= 0.0051, x_* <= 0.226 b/Q. The hypothesis on the level tau-omega-2 pi N gives w_2 <= tau-omega-L_1.

**`thm:tr-C`.**
- *Step 1.* Lipschitz constant 2 * 1.146 * 0.525 * 2.7 = 3.249; with slope 1/10 this is a contraction with factor 0.325, and [alpha,tau]^3 is mapped into itself.
- *Step 2.* The identity follows from sum(-1)^k = sum(-i)^k = 0. The first vertex z_0(u) of that square is not on the arc unless E=0, and this is taken into account.
- *`eq:tr-Phi`.* The lower bound has A-1 positive and B+2 negative terms, the upper bound A+1 positive and B-2 negative terms.
- *Step 3.* 0.01286 > 0.01 and |xi| <= 0.2103 < 1/4.
- *Step 4.* The surplus of n_0 is (A-B-3)-(A-B+3) = -6, that is 6n_0 as in the text. The coefficient of CA is at most 4.0023 (4.003 is used). The result is N <= 14560 CA, against N >= 20000 CA(1+t).
- *Step 5.* Again 6n_0. The factor of y(w) is (2(B+2)-(A-2))/A = 1+2(B-A+3)/A. D/n_0 is even <= 1.1e-4 (1/2100 is used). q <= 0.00246 < 1/400 and (1+q)^3(1+D/n_0) <= 1.0079 < 1.01. At u* one has |xi| = 1/4 by continuity, so u = u* is allowed, and Step 3 then gives the strict inequality.
- *(1)* ln 2/ln 1.0025 = 277.6. *(2)* 1.25 e^{0.0255} = 1.2823.

**Hypotheses can be satisfied, no contradiction to known examples.** The Fermat spiral rho = c theta has no squares and satisfies all hypotheses:

| Statement | Example (rho = c theta, or rho = c(Theta-theta) inwards) |
|---|---|
| `thm:tr-A` | omega=0, A=100, B=101: eta = 0.0126; (a) is l <= l', that is 3 beta <= 2 pi; (b) for u_0 >= 41 W |
| `cor:tr-packet` | K=0, C=1, lambda = 2 pi N, N = 4e5 (then t<=1, H<=2) |
| `cor:tr-ring` | u_1 = u_1'+l', u_0 = u_1'+l+l', sigma F(u_0) between c l and c(l+l')/2; needs l <= l' and u_0 large |
| `thm:tr-in` | A=100, B=101, u_0 with P_0 = 1.3e5 c: eta+delta < 1/32 |
| `cor:tr-packetin` | b = 8 pi N c, a = 6 pi N c, x = 3 pi N c, Q = 8/3, N = 5e6, continued until rho is small |
| `thm:tr-C` | lambda = 2 pi N, C=1, t close to 1, N = 4.1e9 |

The conclusions are true for it (rho needs rho/(4 pi c) turns to double). Doubly exponential coils are not contradicted: their increments per turn grow by a factor which is not bounded over N turns, so C and hence H are too large for the packet corollaries; in a tight inner ring (a) of `thm:tr-A` fails.

## 3. Gaps and replacement text

**G1 (`prop:tr-class`(1), converse).** With "prolonged by constants" the function is Phi = F(alpha) below alpha, and Phi(theta-omega) <= rho can fail for theta < alpha+omega, where `eq:tr-Ff` says nothing. Counterexample: omega = 2 pi and the graph rho = 100+theta-3 sin(pi theta/5) for 0 <= theta <= 5, rho = 100+theta afterwards. It is omega-increasing, but rho < F(alpha) = 100 for small theta > 0 (by up to 0.93). Replace the sentence "Conversely take ... by \eqref{eq:tr-Ff}." by:

> Conversely let $\Phi=F$ on $[\alpha,\tau]$, $\Phi=F(\tau)$ on $(\tau,\infty)$ and $\Phi=\min\rho$ on $(-\infty,\alpha)$. This is nondecreasing, and $\rho(t)\le F(\theta(t))\le\Phi(\theta(t)+\omega)$. If $\theta(t)\ge\alpha+\omega$, then $\Phi(\theta(t)-\omega)\le f(\theta(t))\le\rho(t)$ by \eqref{eq:tr-Ff}, and if $\theta(t)<\alpha+\omega$, then $\Phi(\theta(t)-\omega)=\min\rho\le\rho(t)$.

**G2 (`cor:tr-K`).** A path that runs back by at most K turns need not begin at its smallest level or end at its largest one, but `def:tr-mon` and `prop:tr-class` need this. Replace the first sentence by:

> Let $\Lambda$ be an injective path with $\theta(0)=\min\theta$ and $\theta(1)=\max\theta$, on which $|z|$ does not decrease and which runs back by at most $K$ turns, that is, $\theta(t)\ge\theta(s)-2\pi K$ for $s<t$.

and add at the end:

> (Without the condition on the ends take the part of $\Lambda$ from the last time with the smallest level up to the next time with the largest level, if there is one.)

**G3 (`thm:tr-in`, proof).** (a) "up to a time before the first later time at which ..." is not exact: the set of the bad times can be open, and then the time at which the last good level is reached is not before its infimum. Replace "Let $\Lambda_0$ be ... $<x_*$." by:

> Let $\Lambda_0$ be $\Lambda$ on $[t_s,t_e]$, where $t_s$ is the last time with level $u_0$ and $t_e>t_s$ is any time such that $G(\theta(t)-2\pi A+\beta)\ge x_*$ on $[t_s,t_e]$. (Given $w$ as in the theorem, $w>u_0-\omega-L_1$, let $t_e$ be the first time after $t_s$ with level $w+2\pi A-\beta$; since $G$ is nonincreasing, $G(w)\ge x_*$ implies this condition. For $w=u_0-\omega-L_1$ the first claim is $y(w+\frac12L_1)\le y(v_0)=D$.)

(b) "start slightly below inf{w: G(w)<2x}" is impossible if this infimum is the left end u_0-omega-L_1. Add:

> (If the infimum is $u_0-\omega-L_1$, start there; $G\ge2x$ at this point by hypothesis.)

**G4 (`thm:tr-A`, (c); optional).** Z depends on the choice of Lambda_0, which is fixed only in the proof. Add after (c):

> Here $\Lambda_0$ is the part of $\Lambda$ after the last time with level $u_s$.

**G5 (sentence after `cor:tr-packet`).** The bound N/(220H) does not tend to infinity if t grows like N (packet with fixed inner end a). The sentence is true for fixed C, after passing to the outer half of the packet. Replace the first sentence by:

> So, for fixed $C$ and $K$, the number of turns between $\frac X2$ and $X$ tends to infinity with $N$, uniformly in $X$. (If $\bar t>1$, use the corollary for the outer $N'=\lfloor N/2\rfloor$ turns of the packet: there $F\ge a+(N-N')p\geq N'p$, so $\bar t'\le1$, and $b$ is the same.)

**G6 (before `thm:tr-C`).** With |P'| <= P/10 the quotient of two values of P on one turn is at most about e^{pi/10} = 1.37 (1.17 for the radius), up to the pitch. So "turns of any shape" says too much. Replace the first sentence by:

> For graphs of small slope, $|P'|\le\frac1{10}P$, the turns need not be close to circles.

**G7 (`prop:tr-class`(3)).** The condition on the "truncated intervals" should be written out. Replace the condition by:

> $\max_{I_0}P\le\min_{I_\omega}P$ for all $\theta$ in the domain with $\theta+\omega\le\max\theta$, where $I_0$ and $I_\omega$ are the parts of $[\theta,\theta+2\pi]$ and $[\theta+\omega,\theta+\omega+2\pi]$ in the domain of $P$

**G8 (text after `prop:tr-class`).** K counts turns everywhere else, here it is an angle, and Phi must have an inverse. Replace "for example packets with $|\theta-\Phi^{-1}(\rho)|\le K$" by "for example packets with $|\theta-\Phi^{-1}(\rho)|\le c$, $\Phi$ continuous and strictly increasing".

**G9 (`rem:tr-limits`(1)).** The factor 1+sqrt 2 and the relation to the power law are heuristic: the recursion w_n = 2w_{n-1}+w_{n-2} for the error bound, not a statement about paths. Replace "In the worst case it is multiplied by $1+\sqrt2$ in $A$ turns, which is the reason for the power law" by "In this estimate the error can be multiplied by $1+\sqrt2$ in $A$ turns (recursion $w_n=2w_{n-1}+w_{n-2}$); this is the heuristic reason for the power law".

## 4. Numerical attempts to refute

Scripts in the scratchpad, `r9/refP/` (`a.py`, `c.py`, `d.py`, `d2.py`); double precision, not certified.

- *Growth.* 400 random starts continued with equality in `eq:tr-C`. No violation; the largest quotient of the two sides of (2) was 0.9988.
- *Explicit arcs, pattern (3,4).* Fermat spiral: E<0 everywhere, no zero in 100 turns. The packet followed by faster growth, rho = exp(exp(0.003 theta)), and a Fermat packet with a radial exit all have a zero of E, and there the four points form a square with error below 1e-11. For the radial exit this happens already at 1.0043 times the last rho. All this agrees with `thm:tr-A`.
- *A path that is not a graph.* It runs back 2.2-2.3 turns in the corridor, with radial pieces, pattern (1,2). I computed all points of Z over 226 and 1027 times: 1 to 27 points, signed number always 1, no violation of `eq:tr-Eup` or `eq:tr-C2`. With fast growth afterwards the sign changes, as it should.
- *`thm:tr-C`.* For P = (300+theta)exp(0.05 sin theta+0.02 cos(2 theta+1)), slope 0.088, pattern (6,7): Phi' = E up to the discretisation error (1.5e-3, with |E| up to 6.6), and both sides of `eq:tr-Phi` hold. The observed Lipschitz constant of (b_k) in 2 million samples is 1.48 (3.25 is used). The constants of Steps 4 and 5 were checked for even A from 40000 to 400000.
- *Corollaries.* The integer constants of `cor:tr-packet` and `cor:tr-packetin` were checked for C from 1 to e^12, K from 0 to 1000 (also not integer) and several t, Q. All inequalities hold.

No counterexample to any statement was found, apart from the one in G1, which concerns the proof only.

## 5. Not checked

- (First pass) `t2.tex` and `t4.tex`, in particular `thm:tr-B`, `thm:tr-D`, `cor:tr-J1`; see the second pass below. So `cor:tr-K` is checked only as far as "the path is omega-increasing", and the first paragraph of `t3.tex` only for the results of `t1.tex`.
- The proofs of `lem:cx-square`, `lem:cx-four` and `lem:cx-tube`, and `thm:S`, `thm:ring` (only cited for comparison).
- The theorems at their real size (N of order 1e5 to 1e9); the numerical tests use small patterns. No interval arithmetic.
- The interlocking hooks of `rem:tr-limits`(1) were only considered by hand (a spiral along nested copies of one closed curve that runs back by half a turn); this is plausible and not used in any proof.

# Second pass: `cor:tr-J3`, `rem:tr-graph`, new sentences in `t2.tex`

Objects: `me/t2.tex` (md5 aeed7339...) and `me/t4.tex` (md5 2e1908c7...) of 24 December, 19:36. I wrote none of these proofs.

**No FATAL item. `cor:tr-J3` is correct as stated; it need not be withdrawn or weakened.** Two GAPs, both elsewhere and short: a false word in the proof of `rem:tr-graph` (S1) and a missing justification after `thm:tr-D` (S2).

| Item | Verdict | Remark |
|---|---|---|
| `cor:tr-J3` | PASS | details below; optional additions S3 |
| Claim (*) in its proof | PASS | |
| Text after `cor:tr-J3` | PASS | agrees with `cor:arc`, where the ordered distance tends to 0 |
| `thm:tr-B`, as used here | PASS | read completely, constants recomputed |
| `lem:tr-few`, `cor:tr-J2`, as used here | PASS | |
| `thm:tr-D` | PASS | read more quickly; `cor:tr-J3` does not need it |
| New sentences after `thm:tr-D` | GAP (justification) | S2; the claim is true |
| `rem:tr-graph`, statement | PASS | |
| `rem:tr-graph`, proof | GAP (one wrong word) | S1; the argument survives |
| New text of (R1) | PASS | |

## `cor:tr-J3`: the points asked for

**(a) The centres.** Only x_k not in Lambda_k is used, and this is part of the definition of an arc about x_k. Then d_k > 0, as Lambda_k is compact. x_k may lie on the rest of gamma. If all x_k are equal to x, the argument is even shorter: the final subarc of Lambda_k would be within 1.01 r_j of x, but dist(x, Lambda_k) = d_k > 100 r_j. Convergence of the x_k is not used.

**(b) Which arc contains which.** Let s_k be the parameter of the inner end of Lambda_k on the circle.
- Lambda_k has diameter >= sqrt X - r_k, so its parameter interval has length >= delta > 0, with delta independent of k. (Uniform continuity of gamma.)
- I_k is connected and has diameter <= 2r_k. By uniform continuity of the inverse map its parameter set has small diameter, so it is a short interval, never the long complementary one.
- After the choice of the direction and of a subsequence with s_k convergent, both s_j, s_k and the lengths of I_j, I_k are within delta/4 for j, k >= k_0. If Lambda_k begins first, then I_j lies in the first delta/2 of Lambda_k, so I_j is contained *completely*. No partial inclusion is possible. That Lambda_k may be nearly all of gamma plays no role.
- The order of choice is correct: first k (large: k_0, a/(pi r_k^2) >= 2, and (2*10^5 A+1) r_k^2 <= a/2), then d_k, then j. The case that I_j is in Lambda_k is impossible for all such j: I_j contains points of Lambda_k and is within r_j of x_j, so |x_j-x_k| >= 98 r_j, and (*) limits I_j to less than two turns about x_j, against a/(pi r_j^2).

**(c) Claim (*).** Let I be in a closed disc D about y with x_k not in its interior. The disc is convex, so there is a closed half plane H containing D with x_k on its boundary line. I is connected and avoids x_k, so its directions from x_k, lifted continuously, stay in one interval of length pi. In that interval equal directions mean equal levels. If the argument about y changes by at least 4 pi (net change), it takes each direction at least twice, at different points, since the arc is injective. For the direction y-x_k both points are y+s(y-x_k), s>0, and have the same direction from x_k. So they have the same level but are different points, which a graph over theta does not allow. The claim needs only that Lambda_k is a graph, no monotonicity. y not in I holds in all three applications (x_j or x_k is not on its own arc).

**(d) Area with multiplicity.** I_k is a graph with theta and P monotone, hence rectifiable. The swept area about x_k is exactly (1/2) int (z-x_k) x dz, counted with multiplicity: theta increases, and there is no cancellation. I_k lies also on Lambda_j, which is a graph with the same direction and increasing level, so the swept area about x_j is (1/2) int (z-x_j) x dz over the same arc. The difference is *exactly* (1/2)(x_k-x_j) x (z_end-z_start), of size <= (1/2) r_k (2 r_k) = r_k^2, whatever the number N of windings is. So "at least a-r_k^2" is right. (Numerical check with 40 turns and 200 centres: largest change 0.22 r_k^2.)

**(e) Last step.**
- `cor:tr-J2`(1) fails for Lambda_j with r=r_j as soon as 5*10^4 A r_j^2 < a. In case (2) the slow level u_0 can be taken as the largest one (its proof does this; the set of slow levels is closed and does not contain tau), and sqrt(1.02) < 1.01.
- Above u_0 use `thm:tr-B`(1) with u_1 decreasing to u_0 and r^2 = 4 r_k^2 <= X/2. This gives (1/2)*9*10^4 A*4r_k^2 = 1.8*10^5 A r_k^2.
- A depends only on n(gamma, sqrt(2X)), not on j, k.
- The part of I_k with levels <= u_0 about x_j is a subarc. It sweeps >= a/2 within 1.01 r_j, so it makes at least a/(2 pi (1.01 r_j)^2) turns about x_j. It lies on Lambda_k, and x_k is not in the disc, since d_k > 100 r_j. This contradicts (*).
- P need not be strictly monotone. P constant on more than one turn is excluded by injectivity, and nothing else is used.

I also tried to build a counterexample: rings of sizes r_1 >> r_2 >> ... on successive pieces of one curve, each with the same fixed exit. The exit of the inner ring would have to follow the whole outer ring, whose turns are around the other centre or are not a graph about it. This is exactly what the proof excludes. If the exits may end at distances sqrt(X_k) -> 0, the example of `cor:arc` exists; there delta -> 0, and (b) fails, as it should.

## Gaps and replacement text

**S1 (`rem:tr-graph`, proof).** The two rays are not perpendicular. The inner piece reaches the corner with P'(T) = kappa |ln kappa| ln 2 > 0, and the angle is 90.9 degrees. Only "two different rays" is true, and it is enough. Replace "In the limit the vertices are on two perpendicular rays from $0$. These contain no four vertices of a square, so" by:

> In the limit the vertices are on two rays from $0$ that are not on one line. These contain no four vertices of a square: each ray contains at most two of them, so each contains exactly two and $0$ is not a vertex; if these are adjacent, the rays are parallel, and if they are opposite, the diagonals meet at an interior point of both, but the rays meet only at $0$. So

The rest is correct: the four vertices converge to one point different from 0 on one ray, so all are on one piece, whose chords are nearly parallel by C^1 convergence. The hypotheses of `thm:tr-D` hold for X=2.1, A=1000 once T > 3.2*10^12: P(alpha') <= 1.01 < 0.49*2.1.

**S2 (sentences after `thm:tr-D`).** The first two sentences are correct (at most three turns between alpha and u_0-2 pi n_1). The third one, "the inner half of a ring of N >= 4n_0 turns", includes these innermost turns, and it includes numbers N for which the theorem says nothing (4n_0 is about 1.1*10^7 for A=1000, while the theorem needs about 5*10^11 turns). It is true, but needs a reason. Replace "In particular ... $c=c(A)>0$." by:

> In particular the inner half of the turns between the levels $\alpha+3$ and $u_0$, if their number is $N\ge4n_0$, is in an annulus of relative width $\exp(-c\,2^{cN})$, $c=c(A)>0$. (For $N<n_0+5\cdot10^8A+3$ this holds for small $c$, since the whole ring has relative width $\le0.0091$. For larger $N$ the theorem gives it, except for the innermost turns. There $P(\alpha'-l)-P(\alpha'-L)\le P(\alpha')-P(\alpha'-l)$ by Theorem \ref{thm:tr-B}(2), with $\alpha'-L<\alpha+3$, and the right side is already estimated, as $\alpha'-l\ge\alpha+6\pi$.)

**S3 (optional).** In the proof of `cor:tr-J3` "the area that it sweeps about x_j is at least a-r_k^2" may get the reason: "(the two areas $\frac12\int(z-x)\times dz$ differ by $\frac12(x_k-x_j)\times(z_1-z_0)$, where $z_0,z_1$ are the end points of $I_k$)". And in "Consequence" of `t4.tex`, "uses only the packet and its exit" should read "uses only one packet and its exit", because `cor:tr-J3` does exclude concentrated area by comparing infinitely many arcs of one curve.

## Not checked in this pass

`thm:tr-geo`, `rem:tr-radial`, `cor:tr-J1` and (R2)-(R4) beyond reading; the proof of `thm:O`; `lem:tr-two` only as a citation in `thm:tr-D`. No numerical search for squares on the graphs of `rem:tr-graph`.
