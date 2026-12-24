# Round 8, referee I: the statements added after reports D-H, check of the repairs, experiments

- **Date:** 24 December 2026. **Referee:** an AI with a clean context, not an author. **Not a human specialist, and no substitute for one.**
- **Reviewed:** a snapshot of `paper/manuscript.tex` (3064 lines, marker `%%TABLE8%%` still in place), Section `sec:eight`. Labels are given, not line numbers.
- **Severity.** *FATAL*: false statement or a proof that cannot be saved. *GAP*: a sentence is false or not proved as it stands; exact repair given. *MINOR*: wording.
- **Status:** complete. No FATAL finding. No numbered statement and no proof has to be changed. Five sentences outside the proofs are GAP (I1-I5).

## 1. Verdicts

| item | verdict | remarks |
|---|---|---|
| A1 `cor:zyg` and the sentence after it | **PASS** | I9 optional |
| A2 `prop:secondblow`, its example, the sentence on abs(s) log(1/abs(s)) | **PASS** | I10 wording |
| A3 `prop:offset` and the paragraph after it | **PASS** | I6: say for which path the condition on T is meant if Delta < 0 |
| A4 `cor:wN` | **PASS** | |
| A4 criterion before the proof of `prop:nonroundgen` | **PASS** | I11 optional |
| A5 first step (N < h) of the proof of `thm:twoarm`; `thm:phase`(2) follows | **PASS** | |
| B repairs of D, E, F, G, H | all required ones present and correctly transcribed | GAPs I1, I2 (the texts themselves), MINOR I7, I8 |
| C "Experiments" | **GAP** (three sentences) | the other numbers agree with the notes; overclaims I3, I4, I5; MINOR I12 |

## 2. Findings with replacement texts

### GAP

**I1. Paragraph "What this changes", first sentence.** "There is no germ of large winding made of nested isolated rings in which |z| is monotone along the arms" has neither the hypothesis "square-free" nor the condition on the cones. `cor:hairpin` needs both. Replace the sentence by
```latex
By Corollary~\ref{cor:hairpin} a square-free curve has no germ of large winding made of nested isolated rings with cones of opening $\le\frac12$ in which $|z|$ is monotone along the arms.
```

**I2. `rem:roughleft`, kinds (a) and (b) are not complementary.** `thm:blowup`(2) also allows blow-ups c log|s-s*| on intervals I that are not the whole line. A shape whose blow-ups are all affine or logarithms, with at least one logarithm, is neither in (a) nor in (b), and nothing excludes it. Replace "(a) All blow-ups in Theorem~\ref{thm:blowup} are affine, and all those in Proposition~\ref{prop:secondblow} are polynomials. The first is so if $|H(\theta+s)+H(\theta-s)-2H(\theta)|\le C|s|$ for $H=\log g$." by
```latex
(a) All blow-ups in Theorem~\ref{thm:blowup} are affine, or logarithms as in part (2) of that theorem, and all those in Proposition~\ref{prop:secondblow} are polynomials of degree at most $2$. If $|H(\theta+s)+H(\theta-s)-2H(\theta)|\le C|s|$ for $H=\log g$, all blow-ups in Theorem~\ref{thm:blowup} are affine.
```
The next sentence ("By Corollary~\ref{cor:zyg} the left side is then not $o(s)$ uniformly") stays.

**I3. Experiments, "Thin rings that are not round", last sentence.** Report E has no run of centred squares at pN^2 = 0.5, N = 12. What it has: no square of either kind for (N, pN^2) = (6, .06), (12, .12), (20, .20), (30, .30); no *small* square for (12, .50). Replace by
```latex
A referee's independent search in floating point found no square for $q=-\frac12$, $N\le30$ and $pN^2\le0.3$ (four arms), no small square for $N=12$, $pN^2=0.5$, and squares for $N=12$, $pN^2=0.9$.
```

**I4. Experiments, "Conformal pruning" (b), first sentence.** The exact enumeration is for *polygons with vertices on the curves*. For the curves themselves only samples were certified (f2/notes.md, section 3). Replace "All squares of both kinds of curves were enumerated." by
```latex
All squares of inscribed polygons of both kinds of curves were enumerated in exact arithmetic (for the level curves only a part of them was then certified on the curve itself).
```

**I5. Experiments, "Two arms in a round ring".** "The first value with a square decreases to $0$ if $\psi/2\pi$ approaches a point of $\frac14\Z$ without being very close to it" is an extrapolation from a few offsets together with a heuristic (f1/notes.md, sections 0, 1), but it stands between certified statements without a mark. Replace "The first value with a square decreases to $0$ if $\psi/2\pi$ approaches a point of $\frac14\Z$ without being very close to it (for $\psi$ near $\pi$, $N=8$ and $\lambda=\frac1{10},\frac12$ an error of about $\lambda/16N^2$ creates a square, and half of it does not)" by
```latex
For $\psi/2\pi=\frac25,\frac9{20},\frac15$ the first value is about $0.40$, $0.20$, $0.44$ ($N=8$); by a heuristic argument it tends to $0$ if $\psi/2\pi$ approaches a point of $\frac14\Z$ without being very close to it (for $\psi$ near $\pi$, $N=8$ and $\lambda=\frac1{10},\frac12$ an error of about $\lambda/16N^2$ in $\psi/2\pi$ creates a square, and half of it does not)
```
In the same item "of total length $0.0014$" must be "$0.0015$": the five windows in f1/notes.md have the lengths 0.000010, 0.000139, 0.000276, 0.000433, 0.000624, sum 0.00148.

### MINOR

**I6. `prop:offset`, last sentence of (2).** The numbers omega are not the same for the reversed path; if one uses the old ones, the condition on T is too weak. Replace "If $\Delta\le-\frac\pi2$, reverse $q$ and exchange the arms." by
```latex
If $\Delta\le-\frac\pi2$, reverse $q$ and exchange the arms; the condition on $T$ is then needed for the reversed path, that is, with $\omega_-+\Delta$ and $\omega_+-\Delta$ in place of $\omega_-$ and $\omega_+$.
```
Also the first sentence of the subsection: "in radians in Theorem \ref{thm:turnback} and Proposition \ref{prop:offset}".

**I7. Text after `thm:parallel`.** "for a growth by $\frac12p^2$ this is proved, for any number of turns, in Proposition~\ref{prop:nonroundfree}": there the gap *decreases* by p^2/2 per turn (tau = px - p^2x^2/4, g(x+1)-g(x) = -p^2/2). Replace by "for a change by $-\frac12p^2$ this is proved, ...".

**I8. Two places in the neighbourhood of the repairs.**
- Title of the subsection "Two arms: no squares on the arms, ...": the first half is proved only for opposite arms (`thm:twoarm`); at other offsets the arms can have squares. Report F asked for "Two opposite arms". As `prop:offset` is now in the subsection, use
```latex
\subsection*{Two arms: no squares on opposite arms, squares on every return arm that winds little}
```
- `rem:left`, last sentence of the first paragraph. It should agree with item (b) of "What this changes". Replace "What is left are rings with many turns that are not radially separated." by "What is left are rings with many turns that are not radially separated, and rings whose cones have larger openings."

**I9 (optional). `cor:zyg`, the case e_j = O(2^{-j/4}).** Campanato's theorem is used correctly (exponent 5/4, not an integer, polynomials of degree <= 2). A reference is missing, for this and for Whitney's inequality. For Campanato no citation is needed, since `thm:allshapes`(3) needs only a tangent everywhere:
```latex
If $e_j=O(2^{-j/4})$, the best approximations on $[\theta-2^{-j},\theta+2^{-j}]$ for consecutive $j$ have slopes at $\theta$ that differ by $O(2^{-j/4})$, and second derivatives of size $O(2^{3j/4})$. So $H$ is differentiable at every $\theta$, and $r=g(\theta)$ is a circle by Theorem~\ref{thm:allshapes}(3).
```
For "differentiable almost nowhere" in the sentence after the corollary cite A. Zygmund, *Trigonometric Series*, Ch. V, §6 (I quote the theorem number (6.4) from memory; please check): if the derivative exists at a point, the formally differentiated series is summable there; for a lacunary series with sum a_n^2 = infinity this happens only on a null set.

**I10. Sentence after `cor:onepoint`.** "The same proof" is the one for b < 1, not the one for b = 1, although A_+ != -A_- is the condition of b = 1. Better:
```latex
The proof for $b<1$, with $\omega_n=r_n\log\frac1{r_n}$ and $h=A_\pm|s|$, also works if $|s|^b$ is replaced by $|s|\log\frac1{|s|}$ and $A_+\ne-A_-$. So shapes like Takagi's function are excluded.
```

**I11 (optional). Criterion before the proof of `prop:nonroundgen`.** Say where the bound of the second derivative comes from. After "as in the localisation below and $W=0$" insert
```latex
(the segments between $z\pm\delta e_j$ have distance at most $\delta\le x_0$ from $\Gamma$, and there $t$ is smooth and $|D^2t|\le\frac1{\varrho_0-2x_0}$, because $\Gamma$ is convex)
```

**I12. Experiments, small points.**
- "All have controls with a known answer (circle, ellipse, $42$-gon)": not all. `s2_sweep.py`, `s3_parallel_gap.py`, `s3_parallel_cas.py` do not call these controls (they have others), and the conformal programs use disc, ellipse, rectangle. Write "They have controls with a known answer (for example circle, ellipse, $42$-gon) and controls that must fail."
- "each for all $N$ at once": add "under a bound for $pN^2$ that depends on the case (between $\frac3{40}$ and $150$)". "A second program that does not use the reduction": add "except for the localisation".
- "of side between $0.09$ and $1.5$" in the item on the sweep: the sizes are printed in floating point. Add "(sizes in floating point)". The numbers themselves are right (I ran `s2_sweep.py sweep`: PASS, 5 of 5, sides 0.09 to 1.49, one single family for (n0, N) = (6,1) and (6,3)).
- "For $\Gamma_T$ there are none." Add "found, in agreement with Theorem~\ref{thm:O}".

### Seen in passing in the text that is being edited (not audited)
- Introduction, (xxviii): "The action of infinitely many linked coils is *always* in dense packets, of the transit arcs or of single coils". `prop:where`(2) needs that every single coil is a Liouville regular arc (D1). Insert "if each single coil is Liouville regular, for example of finite length". The same in Section `sec:open`, *Infinite linkage*: "In every case the area ..." -> "If the single coils have finite length, the area ...".
- Introduction, (xxv): "So isolated thin rings with monotone radius carry no concentrated area": add "(and cones of opening $\le\frac12$)".

## 3. Part A, line by line

### `cor:zyg`
- *Definitions.* The radii are 2^{-j} <= 1, so all intervals have length <= 2 < 2 pi. The intervals never cover the circle; no problem arises. E is continuous in theta, so the maxima exist. Whitney (k = 2) bounds the distance to *affine* functions, hence also to degree <= 2; e_j -> 0. Right.
- *Choice of N.* If e_j is not O(2^{-j/4}), then e_M > 2^{-M/4} for infinitely many M. e_j is bounded, so e_j 2^{-|j-M|/2} -> 0 and the maximum over j >= 0 exists. (eq:zygsel): first part by the triangle inequality, second from the value at j = M. With e_N <= C: |N-M| <= M/2 + C, N >= M/2 - C -> infinity, M <= 2N + C, e_N >= 2^{-M/4} >= c 2^{-N/2}. Right.
- *(eq:zygscales).* E_{N+i} = 2^{-N-i}e_{N+i} <= 2^{-i/2} omega; E_{N-m} = 2^{m-N}e_{N-m} <= 2^{3m/2} omega. Right.
- *Telescoping.* Difference of two consecutive approximations on |t| <= 2^m is <= C 2^{3m/2} omega; dividing by 4^m and 2^m gives the bounds for c and b. The best approximation at m = N is bounded by 2 max|H|, so c_N = O(2^{-2N}) = O(2^{-N/2} omega), as omega >= c 2^{-3N/2}; the sum of 2^{-m/2} converges, so c_0 = O(omega). Right. The bound for c_0 is the place where the lower bound for e_N is needed.
- *Boundedness and equicontinuity.* On |t| <= 2^m: |b_m - b_0| = O(2^{m/2} omega), c_m = O(omega), H(s_N) - a_m = O(E_{N-m}). For nested intervals with the same centre the recursions for beta_i, gamma_i are right and give beta_i, gamma_i <= C_m 2^{-i/2}. Subtracting a linear function changes no E. Arzela-Ascoli applies for N >= m, which is enough. Right.
- *Limit.* E(s_N, r) = omega, so k_N has distance exactly 1 from degree <= 2 on [-1,1], and this distance is continuous under uniform convergence. Right.
- *Hypotheses of `prop:secondblow`.* r sigma t = b_0 t, as needed. omega/(r(1+|sigma|)) <= e_N -> 0; r|sigma| = |b_0| bounded; r^3(1+|sigma|)/omega <= C r^2/omega <= C 2^{-2N+3N/2} -> 0; I = R. Right.
- *Sentence after it.* Second differences with s ~ 2^{-j}: sum_{n<j}|a_n|2^n s^2 + 4 sum_{n>=j}|a_n|2^{-n} = o(s) if a_n -> 0. Second differences of a blow-up are the limit of o(r_n)/omega_n = 0, so it is affine. Right; see I9 for the reference.

### `prop:secondblow`
- r_n sigma_n -> 0: compare two points s of I and use omega_n = o(r_n(1+|sigma_n|)). Then also omega_n -> 0. Right.
- Expansion: Re L - sigma Im L = Re[(1+i sigma)L] for L = log(1+i^k r w); the cubic term is O(r^3(1+|sigma|)) = o(omega). k is continuous as a locally uniform limit, so the change of its argument by O(r) costs o(1). Right.
- The quadratic terms cancel in the two difference equations and add up to -2r^2 Re[(1+i sigma)w^2] in the alternating sum; Im i^k w = y, x, -y, -x gives F as stated; the replacement w -> w_0 costs r^2(1+|sigma|)·omega/(r(1+|sigma|)) = r omega. Right.
- Degree: rho enters all four functions with coefficient 1, w has degree 1 on a small disc around w_0 != 0, and the alternating sum has opposite signs at phi_1, phi_2. The map is triangular up to a homotopy without zeros on the boundary, so the degree is +-1; all squares in the box are non-degenerate; the four levels are close to each other because r_n(1+|sigma_n|) + omega_n -> 0. The last step of `thm:blowup`(1) then applies for a fixed n. Right.
- The end (mollification, Jensen's equation for the derivative, limit) is right; it is local, and I is connected.
- *Example.* sin(2pi/7)+sin(4pi/7)+sin(8pi/7) = sqrt7/2 != 0, so |sigma_n| grows like n; r_n^2 n -> 0. As 2^{3n} acts trivially on 2pi/7, the rescaled function converges to the two-sided series sum over all i of 2^{-i}[cos 2^i(a+s) - cos 2^i a + (linear part for i < 0)], locally uniformly. Its second difference is the uniformly convergent series sum 2^{1-i}(cos 2^i y - 1)cos 2^i(a+phi), which is not constant. Right.
- *Sentence on |s| log(1/|s|):* omega_n = r_n log(1/r_n), r_n/omega_n -> 0, the limit is A_+-|s| on R, piecewise monotone, not affine if A_+ != -A_-. Takagi's function has A_+ = A_- at 0. Right (I10).

### `prop:offset`
- Classes: S = o_2-o_1-o_3 = pi + (s_1+s_3-s_2) psi modulo 2 pi, so (0,0,0), (0,1,0), (1,0,1) give +-pi, pi - Delta, 2 Delta - pi with psi = Delta modulo 2 pi. The larger of the last two is >= pi/3 with equality at 2pi/3, and <= Delta on [pi/2, pi). Right.
- Bounds: s_1 = 0 gives o_1 <= -3pi/2 and o_2-o_1 <= -3pi/2; s_1 = 1 occurs only for Delta >= 2pi/3, and gives o_1 <= pi/2-Delta, o_2-o_1 <= Delta-3pi/2. The smallest o_k is > -2 omega_+ - 6pi - 0.06, and T + o_k >= omega_- + 0.03. Right.
- E(0), S = -pi: t_1+t_3-T-t_2 = pi - delta > 0; E(0) >= 0. S > 0: E(0) = -2pS + (kappa/2)p^2(y_2^2-y_1^2-y_3^2) up to 0.13p; with S >= pi/3, kappa p T^2 <= 3.9: -2.094+1.95+0.13 < 0; with S = pi and 12: < 0. Right, with little room in the first case.
- E(1) in (2): T+t_2-t_1-t_3 = S - Delta + delta <= 0, Re z <= 0, Im z <= 0. Right.
- *Paragraph after it:* constant speed and lambda <= 0.3 give kappa p T^2 <= 2·2pi·0.3·1.005 = 3.79 <= 3.9. For psi in [pi/2, 3pi/2] every representative Delta has |Delta| >= pi/2; the long way for other psi has |Delta| >= 3pi/2. For 0 < Delta < pi/2 no admissible S (pi-Delta, +-pi, pi+Delta, 2Delta-pi modulo 2pi) lies in [0, Delta]. Right.
- *Numerical test* (own program, floating point): 1200 random cases (kappa, psi, omega; 400 each for return, dive, exit): T minimal, all signs as claimed, all times in [0,T], a zero of E found in every case, distance of v_2 from its arm < 1e-14.

### `cor:wN`
delta = Lambda p^2 M l/p' <= Lambda^3 l M p' (as p <= Lambda p'); |tau'| <= Lambda p <= Lambda^2 p'; delta <= eps_1 M^3 p'^2 follows from M^2 p >= Lambda C/eps_1. (N-1)p/Lambda <= 2 eps, so p <= eps Lambda and pN <= 3 Lambda eps for N >= 3; N >= K/(3 Lambda eps) >= J for small eps; sqrt(K/p) <= N is the hypothesis; C M p <= max(CJp, C sqrt(Kp)) <= eps_1. `thm:parallel`(2) allows a real number of turns. **Right.**

### Criterion before the proof of `prop:nonroundgen`
|m||d| <= sqrt2·(r_2^2-r_1^2)/4. The first inequality excludes |m| = |d|; the longer one has length >= r_1/sqrt2, so the shorter one is <= x_0. The points z +- delta e_j are on Gamma (i Gamma = Gamma; the points i^{-k}v_k for centred squares). Convexity makes t smooth up to depth varrho_0 (Blaschke) and outside. 2 delta|<e_j,n>| <= delta^2 max|D^2 t|, max_j |<e_j,n>| >= 1/sqrt2. So delta = 0 or delta >= sqrt2(varrho_0-2x_0) > x_0. **Right.** For `prop:nonroundfree`: x_0 = 0.041, varrho_0 = 0.7.

### `thm:twoarm`, N < h, and `thm:phase`(2)
p = w/N > R. Length <= w + 2 pi R N <= w(1+2 pi) = 0.073R. The direction of P' turns by 2 pi N and by the change of arctan(2 pi r/p), which is <= 2 pi w/p < 2 pi w/R; together <= 0.126. A chord has a direction in the convex cone of the tangents, so no two chords of one arm are perpendicular, and three vertices of a square on one arm are impossible. For 2+2: diameter <= sqrt2·0.073R, distance of the arms >= 1.97R. For N >= h Step 3 has p <= 1.011, as needed. **Right.**
`thm:phase`(2): w <= eta R with eta = min(1/100, eps/3) gives 3w <= eps R, so (2-eps)R <= 2R-3w, for all N > 0. P is the arm P_0. **Right:** `thm:phase`(2) is now [ii].

## 4. Part B: the repairs

I compared all replacement texts of reports D-H with the manuscript by a program (sentence by sentence, white space ignored) and read the places by hand.

| report | result |
|---|---|
| D | D1-D5, D7-D9 present, word for word. D6 is replaced by the later text of E for `rem:parallelopen`; no trace of the wrong sentence is left |
| E | E1-E4, E6, `cor:wN`, the new end of `rem:parallelopen`, the end of the proof of `prop:nonroundfree`: word for word. E5 (docstrings) and E7 (`I(a,b)`, `end`) are in the programs |
| F | F1, F2, F4, F5, F6, F8 present; F7 with a correct addition; F3: "Two arms" for "Two opposite arms", see I8. `prop:offset` is a rewritten version with a simpler choice of o_3; checked in section 3 |
| G | G1-G5, G7, G8, G10 present. G6: the first sentence was changed and now claims too much (I1). G9 present without "(We had expected the opposite.)", harmless. G11 (open question) is not in the text; its content is in the list after "What this changes". Not required |
| H | M1, W1-W3, S1, S2 word for word; M2 adapted to `prop:secondblow` and `cor:zyg`, see I2 |

- `rem:parallelopen`, the text after `cor:parallel`, the closing paragraph after `prop:where`, the text after `prop:unwind`: no contradiction with the neighbouring text. In the paragraph after `prop:nonroundfree` the numbers (pN/2 = (5/4)N^3p^2 for pN^2 = 2/5) are right.
- Still missing and only recommended: the explicit example of report C, section 4.
- The new program `code/round8_lab/s3c_rough.py` is not mentioned in "Experiments". I did not audit it.

## 5. Not checked
Steps 1-4 of `thm:twoarm`, `thm:turnback`, `thm:blowup`, `thm:parallel` (audited by other referees; I read them only as far as the new statements use them). The certified programs, except one run of `s2_sweep.py sweep`. The new Tables and the summary (being edited).

---

# Addendum: `prop:climbs` and `cor:lacunary` (fragment `r8/me/climbs.tex`, not yet in the manuscript)

Same referee, not an author of this text. Audited line by line. My program: scratchpad `r8/refi/climbs/t.py` (floating point, only a test).

## A1. Verdicts

| item | verdict |
|---|---|
| 1. `prop:climbs` | **PASS**. All constants right, with room. J1: say which part of the old proof is used |
| 2. `cor:lacunary`(1) | **PASS**. J2: the bracket at the end is badly worded |
| 3. `cor:lacunary`(2) | **PASS**. All numbers right; the margin is 0.324 - 0.235 - 0.08 = 0.009 |
| 4. Closing paragraph | claims **true**, but the reason for "all blow-ups are constant" is only a hint, and "no Hoelder exponent" is ambiguous (**GAP** J3, proof supplied). It can say more: no shape in (2) has a tangent at any point |
| 5. `rem:roughleft` | **needs a change** (J4) |

No FATAL finding. The label [ii] is justified.

## A2. `prop:climbs`, line by line
- *Angles.* i^k w = x+iy, -y+ix, -x-iy, y-ix, with imaginary parts y, x, -y, -x. And s_0-phi = phi-s_2 = y, s_1-phi = x, s_2-phi = -y, s_3-phi = -x. Right for k = 0, 1, 2, 3.
- *Constants.* |x| <= d/2, |y| <= d (phi is in the interval of length d), |w| <= 1.1181d. The second-order term is <= 1.2544d^2/(2(1-0.112)) = 0.707d^2 for d <= 1/10. So |arg v_k - s_k| <= d^2, and |Re log(1+i^k w)| <= d + 0.071d <= 1.2d. (Seen in random tests: 0.26d^2 and 1.05d.) 4e = 4.8d+4omega_0+4T, and the negation of (eq:climbs) gives D-O > 5d+4omega_0+4T >= 4e. Then O/2+e < D/2-e, so R exists.
- *Where H_0 and H_1 are evaluated.* Only at arg v_k, within d^2 of s_k, and s_k is in Q (s_0 in S). So omega_0 with Q and d^2 covers every place. |H_1| <= T is used there and once more on Q (for o). So the hypotheses on H_0, H_1 are needed only on the d^2-neighbourhood of Q; the text may keep the simpler form.
- *Signs.* s_j = u_j or v_j: |m_j-H_0(s_j)| = |H_0(v_j)-H_0(u_j)|/2 >= D/2 > R+e >= |t|+|E_j|, opposite signs at the two ends. t = +-R: |m_0-H_0(s_0)| <= O/2 < R-e. Both strict. On every face one component of the map and the same component of the affine map have the same sign, so the linear homotopy has no zero on the boundary; degree +-1. If some u_j = v_j, then D = 0 and (eq:climbs) is trivial.
- *w = 0* means x = 0 and y = 0, that is s_1 = s_3 = phi = s_2, a common point. This is excluded on the whole closed box. Two of the three intervals may be equal.
- *Levels.* Q lies in [a-d, a+2d]. The m_k are means of values of H_0 on Q (S is compact and connected). 4T < D <= o+2T gives 2T < o, so they differ by <= o+2T < 2o. o is bounded by the modulus of continuity of H at 3d_0. So d_0 depends only on H = log g and on tau. Right.
- *End of the proof of `thm:blowup`(1).* The part from "Fix such an n" on is about one box and one vector of levels. It uses: degree not 0 over the levels, levels in (0, log(1+tau)), no degenerate square over the closed box, the angles in small compact intervals J_k. Equal levels are allowed: the arcs sigma_k may then be the same arc, the f_k are still defined, and the four vertices are different because the square is not degenerate. Nothing there needs n large. Right.

**J1 (MINOR).** Replace "Now the end of the proof of Theorem~\ref{thm:blowup}(1) applies to $B$ and $(c_k)$ and gives a square on some $S_n(\gamma)$, a contradiction." by
```latex
Now the last part of the proof of Theorem~\ref{thm:blowup}(1), from ``Fix such an $n$'' on, applies to $B$ and $(c_k)$: it uses only that the degree over the levels is not $0$, that they are in $(0,\log(1+\tau))$ (some of them may be equal), and that no square over $\overline B$ is degenerate. It gives a square on some $S_n(\gamma)$, a contradiction.
```

## A3. `cor:lacunary`(1)
The intervals s_n+r_n[u_j,v_j] have no common point, their set S is s_n+r_nS, d = Lr_n = o(omega_n). In the scaled variable the d^2-neighbourhood has radius L^2 r_n -> 0. So omega_0/omega_n -> 0 by uniform convergence on a compact neighbourhood of Q in I and by the continuity of h. Division by omega_n and the limit are right. Affine h satisfy the inequality, as they must.

**J2 (MINOR).** The bracket "(If $S$ or one of the intervals reaches an end of $I$, there is nothing to change, ...)" describes a case that cannot occur. Replace it by
```latex
(The intervals and $S$ are compact subsets of the open interval $I$, so they have a compact neighbourhood in $I$.)
```

## A4. `cor:lacunary`(2)
- The phase of s_1-s_2+s_3 is psi_1-psi_2+psi_3, since the coefficients add up to 1; range +-3/5. Disjoint because 2/5 < pi/3. [u_1,v_1] = [u_3,v_3] is allowed.
- 2 sin(pi/3) sin(1/5) = 0.34410; the lower terms change by <= (1/20)(2/5) = 1/50 on [u_j,v_j] and by <= (1/20)(6/5) = 3/50 on S. 0.34410-0.02 = 0.32410 > 0.324; 1-cos(3/5)+0.06 = 0.23466 < 0.235; 4T = 0.08. Right.
- All intervals have phases in an interval of length pi/3+2/5 = 1.4472, so d <= 3/(2n_k). n_k|a_k| -> infinity gives n_k -> infinity, hence d -> 0 (so d <= d_0) and d = o(|a_k|). omega_0 <= 1.05 n_k|a_k|d^2 <= 2.4|a_k|/n_k. Right.
- T is *not* small compared with |a_k|, it is |a_k|/50, and this is what is used. If the constant 1/50 is replaced by t and 1/20 by q, the proof needs 0.344 - 0.4q > 0.1747 + 1.2q + 4t; so 1/50 and 1/20 are not optimal but nearly so for this choice of intervals.
- *Numerical test* (own program): beta = 1/2, b = 2601 (b^beta = b^{1-beta} = 51), k = 2, true angles of the vertices, the third term exact and the rest of the series replaced by +-|a_3|/50: on 200 random choices of phases and sign, 3000 points on each of the 8 faces, no wrong sign; smallest margin 0.017|a_k|.

## A5. Closing paragraph
- b^beta >= 51 and b^{1-beta} >= 21 are exactly what the geometric series need (b an integer, eps != 0). Right.
- a_k = 51^{-k}, n_k = 1000^{k^2}: the tail is exactly |a_k|/50; sum_{j<k} n_ja_j <= 1.05 n_{k-1}a_{k-1}, far below n_ka_k/20; n_ka_k -> infinity. The conditions hold for every k. Right.
- "It has no Hoelder exponent": meant is "it is not Hoelder continuous with any exponent". True: oscillation of size 51^{-k} on length 1000^{-k^2}.
- *All blow-ups are constant:* **true**, but the sentence is a hint and not a proof. Two things are missing: that the limit is continuous, so that terms of high relative frequency force a_{k+1} = o(omega_n); and that the *lower* terms give no non-constant affine limit (for other series they can). Proof in J3. It also shows that all second order blow-ups are affine.
- *`thm:allshapes`:* the shape is really not covered, and the text can say so with a proof for all shapes in (2): none of them has a tangent at any point. Hence H is not differentiable almost everywhere and has unbounded variation on every arc, and none of the hypotheses of (1), (2), (3) holds. `cor:onepoint` and `cor:zyg` do not apply either (the second differences with step pi/n_k are of size |a_k|, much larger than 1/n_k).

**J3 (GAP: incomplete reason).** Replace the closing paragraph by
```latex
The signs, the phases and the symmetry play no role in (2). For $H=\eps\sum_{k\ge1}b^{-\beta k}\cos(b^k\theta+\phi_k)$ with $\eps\ne0$ and an integer $b$ the conditions say $b^\beta\ge51$ and $b^{1-\beta}\ge21$; so for every $\beta\in(0,1)$ this shape is excluded if $b$ is large.

No shape in (2) has a tangent at any point, so Theorem~\ref{thm:allshapes} does not apply to it. For let $k$ be as in (2), and let $c|a_k|$, $|c|\le1$, be the value of the $k$-th term at $\theta$. On each of the two intervals of length $2\pi/n_k$ next to $\theta$ this term takes the values $\pm|a_k|$, and the other terms change by at most $(\frac1{25}+\frac{2\pi}{20})|a_k|<0.36\,|a_k|$. So on each side $H-H(\theta)$ takes a value $\ge(0.64-c)|a_k|$ and a value $\le(-0.64-c)|a_k|$. As $n_k|a_k|\to\infty$, there is no finite derivative at $\theta$. If the derivative were $+\infty$ or $-\infty$, then $H-H(\theta)$ would have one sign on the right and the other one on the left for large $k$. This needs $c\le-0.64$ and $c\ge0.64$.

Another example is $H=\eps\sum_{k\ge1}51^{-k}\cos(1000^{k^2}\theta+\phi_k)$, $\eps\ne0$. It is not H\"older continuous with any exponent, and all its blow-ups in the sense of Theorem~\ref{thm:blowup} are constant. For put $a_k=|\eps|51^{-k}$, $n_k=1000^{k^2}$, and let $k=k(n)$ be the smallest index with $n_kr_n\ge\frac1k$. Then $k\to\infty$, $n_{k-1}r_n\to0$ and $n_{k+1}r_n\to\infty$. At a point where the term with index $k+1$ is $\pm a_{k+1}$, the second difference of $H$ with the step $\pi/n_{k+1}$ has modulus $\ge(4-\frac4{50}-\frac{2\pi}{20})a_{k+1}>3a_{k+1}$. This step is $o(r_n)$ and the limit $h$ is continuous, so $a_{k+1}=o(\omega_n)$. Hence the sum of all terms with index $\ge k$ is at most $53a_{k+1}=o(\omega_n)$. The terms with index $<k$ change on intervals of length $O(r_n)$ by $O(n_{k-1}a_{k-1}r_n)=o(a_{k-1})=o(\omega_n)$, because $a_{k-1}=51^2a_{k+1}$. So $h$ is constant. In the same way all blow-ups in Proposition~\ref{prop:secondblow} are affine. So the theorems on blow-ups do not see this shape.
```
(Check of the numbers: the terms with index > k change by <= 2|a_k|/50; the lower ones by <= (1/20)n_k|a_k|·2pi/n_k; sum 0.3542|a_k|. a_k + a_{k+1}+... <= (1+1/50)a_k = 52.02a_{k+1}.)

## A6. `rem:roughleft` (J4, needed if the fragment is inserted)
The remark must name the new necessary condition, and its kind (a) now contains shapes that *are* excluded (the last example). After "and none is piecewise monotone, except constants, affine functions and logarithms." insert
```latex
By Proposition~\ref{prop:climbs} the inequality \eqref{eq:climbs} holds for all triples of intervals and all decompositions $H=H_0+H_1$ as there, at all small scales.
```
and replace "Two kinds of shapes are not decided by these results. (a) All blow-ups" by
```latex
A shape $g$ that satisfies all these conditions is of one of two kinds. (a) All blow-ups
```
At the end of (a), after "By Corollary~\ref{cor:zyg} the left side is then not $o(s)$ uniformly.", insert
```latex
That the blow-ups are as in (a) is not enough for the other conditions: the last shape after Corollary~\ref{cor:lacunary} has only constant ones and is excluded by Proposition~\ref{prop:climbs}.
```
In (b) replace "for which all degrees in Theorem~\ref{thm:blowup}(1) are $0$." by
```latex
for which all degrees in Theorem~\ref{thm:blowup}(1) are $0$; in particular it satisfies the inequality of Corollary~\ref{cor:lacunary}(1).
```
Optional, for consistency: in Table `tab:eight`, part 4, a row "lacunary series with large ratios, any phases & excluded & Cor.\ \ref{cor:lacunary}"; in Section `sec:open`, *Dense packets*, after "only inessential blow-ups": "and satisfies \eqref{eq:climbs}".

## A7. Not checked
`s3c_rough.py`; the author's `test.py` and `test2.py` (read, not run).

## A8. Compile check
The fragment with J1-J4 inserted before `thm:lipfol` compiles in a copy of the present manuscript: no error, no undefined reference. One display is 47 pt too wide: the estimate with 0.324 and 0.235 in the proof of `cor:lacunary`(2). Break it into two displays.
