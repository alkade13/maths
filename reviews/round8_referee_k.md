# Round 8, referee report K

Objects:

1. `allcont.tex`: Theorem `thm:allcont` (all continuous shapes) with Lemma `lem:propag`, to be inserted before `thm:lipfol`.
2. `code/round8_lab/s3c_rough.py` with the proofs of its two criteria.

The two theorems of the earlier draft `holder.tex` were withdrawn by the author while I was checking them. That review is not finished here.

**Result.** Theorem `thm:allcont` and Lemma `lem:propag` are correct as far as I can see. I found no fatal error and no step that fails. There are small gaps in wording; the exact repairs are in section 3. The older remarks and tables of the manuscript that call this question open must be changed (section 4). The certificates of `s3c_rough.py` are valid; one sign in a docstring is wrong and some printed bounds are rounded in the wrong direction.

The theorem depends on Theorem `thm:allshapes`(2),(3), and through it on Lemma `lem:measrigid`, Lemma `lem:tangents` and Theorem `thm:rigid`. I checked that the hypotheses fit and read the proof of `thm:allshapes`. I did not referee `lem:measrigid`, `thm:strip` and `thm:rigid` again.

## 1. Table of verdicts

| item | verdict |
|---|---|
| 1. Remark on stable squares, for the sets B used here | PASS |
| 1. The same remark, as a general statement | GAP G1 (hypothesis on the angles is missing) |
| 2. Lemma `lem:propag` | PASS; GAP G2 (order of choices, one line) |
| 3. Step 1, formulas, `eq:kappa`, constant C | PASS |
| 4. Step 2, arcs, both directions, lambda | PASS |
| 5. Step 3, regular height | PASS |
| choice of x, y and the reflection | PASS; GAP G3 (renumbering not said) |
| 6. Step 4, B, Z, `eq:lowhigh`, homotopies, degree, `eq:newpair` | PASS; GAP G4 (case of an empty set not said) |
| 7. Step 5, order argument, expansion, bounds, contradiction | PASS |
| 8. Remark after the proof | GAP G5 (the factor is not exactly 1-kappa) |
| "The first lemma" before `lem:propag` | GAP G6 (wording) |
| conflict with square-free examples | none |
| conflict with old remarks and tables | GAP G7 (must be rewritten) |
| `s3c_rough.py`: criterion "steps" and its code | PASS |
| `s3c_rough.py`: criterion "climbers" and its code | PASS |
| `s3c_rough.py`: docstring of `corner_certify` | GAP S1 (sign of eta) |
| `s3c_rough.py`: docstring and printed claims | GAP S2, S3, S4 (long enough spiral, rounding, precision) |

FATAL: none.

## 2. Line by line

### 2.1 Remark on stable squares

I compared it with the proofs of `thm:lip` and `thm:blowup`(1).

* On the compact boundary of B some |l(v_k)-c_k| is larger than a fixed h'. The function f_k is a signed distance from an arc sigma_k. It has the sign of l-c_k wherever |l-c_k| >= h'. So the linear homotopy has no zero on the boundary. PASS.
* Equal levels: the functions f_k are defined separately for each k. If c_j=c_k, one arc of the curve serves for both. Nothing in the argument needs different arcs. PASS.
* Two vertices at nearly the same angle: the sectors over J_0 and J_3 may overlap or be equal. Again each f_k is separate. PASS.
* A zero of (f_k(v_k)) in B is a square with its four vertices on S_n(gamma). It is non-degenerate because all squares over the closure of B are. PASS.
* What is missing: an arc that winds twice contains an arc over the interval J_k only if J_k is not too long, and l is not defined at 0. For "a bounded open set of squares" without further conditions this is not guaranteed. In the lemma and in Step 4 the squares are small compared with |m| and all angles are in a short interval, so the remark applies. GAP G1.
* Coordinates: (s,rho) -> e^rho v(s) is injective on the box and its inverse (three angles, log|v_2|) is smooth. So the degree in these coordinates is the degree on the set of squares, up to the sign. PASS.

### 2.2 Lemma `lem:propag`

* `thm:allshapes`(2) needs: H of bounded variation on compact parts of an open arc, gamma square-free with `eq:packet`, g continuous. This is given on the interior of the interval. So O is not empty. PASS.
* One curve on each component J: near each angle the curve is one of these analytic curves, and two different ones have no common arc. J is connected. PASS.
* Reflection: the mirror image of gamma is square-free and satisfies `eq:packet` for g(-theta), with the conjugated similarities. PASS.
* The small square exists. For v_k = e^{i phi}(1+i^k w), w=iy, y>0 small, the angles are phi+y, phi, phi-y, phi up to O(y^2). With arg v_0=0 the other three are close to -y, -2y, -y. PASS. It can be as small as we like.
* Case 1: l = Re((1+i kappa) log z)+const on J. The map z -> e^{(kappa+i)t}z leaves this function unchanged. PASS.
* Case 2: over J the curve is a segment of a line with direction e, so l = log dist(z, Re)+const. This is unchanged under z -> z+te. The distance is not 0 over J. PASS.
* Independence: with a=nu dm, b=nu dd the three functionals are Re a - Im b, Re a - Re b, Re a + Im b for k=1,2,3. They are independent. The error is small relative to the size of the square divided by |m|. PASS.
* (t,w) are coordinates near the family: w has rank 3 on the 4-dimensional set of squares, w=0 on the family, and the velocity of the family is not 0. PASS.
* B={t_1<t<t_2, |w|<eta}: a zero on the boundary would have w=0, t in {t_1,t_2}, where l(v_0) is not c_0. The degree is +-1. PASS.
* Levels: the four levels are close to each other because the square is small and H is uniformly continuous. The size of the square must be chosen after tau. The text says this at the end; it is better to say it at the start. GAP G2.
* End of the proof: in case 1 arg v_0(t)=t and log|v_0(t)|=const+kappa t, so H=kappa theta+const near 0. In case 2, if e were radial at angle 0, then H=-log|sin(theta-psi_0)|+const would be unbounded as theta -> 0-. So arg v_0(t) is strictly monotone and the curve is a segment near 0. In both cases 0 is in O. PASS.
* If the complement of J is one point, the argument is the same: 0 is an end of J and is not in O, and the proof shows that it is in O. What is on the other side of 0 is not used. PASS.
* If O is the whole circle, H is locally smooth, so the curve is rectifiable, and `thm:allshapes`(3) gives a circle about 0. PASS.

### 2.3 Step 1

* With v_1=r_1 e^{i alpha}, v_3=r_3 e^{i beta}, v_2=1, the condition v_1-v_2=i(v_3-v_2) is r_1 cos alpha + r_3 sin beta = 1, -r_1 sin alpha + r_3 cos beta = 1. The determinant is cos(alpha-beta), and the solution is the one in the text. It is unique, and r_1, r_3 are positive for |alpha|,|beta| <= 1/4. PASS.
* v_0 is never 0: |v_0-v_2| <= 0.69 on this set. So f_0 and A are smooth on a compact convex set, and the constant C exists. It does not depend on N, g or tau. PASS.
* Degenerate only if alpha=beta=0. PASS.
* alpha=0: v_1=1-T, v_3=1+iT, v_0=1-T+iT. dU/dT=1/(1-2T+2T^2), so U' is as stated. PASS.
* kappa=(2|T|+T^2)/(1+2|T|+2T^2). The lower bound |T| needs |T|+2T^2<=1, true for |T|<=1/2. The upper bound is clear. tan(1/4)=0.2553. PASS.
* U(beta)-beta is the integral of 1-U' from beta to 0. The bounds beta^2/2 and 2 beta^2 follow from |s|<=|tan s| and -2 log cos b <= 2b^2. PASS.
* I ran `geom.py`; it agrees: U', the sum of the partial derivatives is 1 up to 5e-10, sum |dA| <= 4.27, sum |df_k| <= 3.36, second differences <= 12.1.

### 2.4 Step 2

* beta is in [-3w,-w], and 2 tan(3w)<=7w. PASS.
* If H-S theta is nonincreasing on J_i for some S, then H is a monotone function plus a linear one and has bounded variation. The same holds for -H-S theta. The lemma excludes both on every J_i. PASS.
* From -H-S theta: there are a'<b' with H(a')-H(b')>S(b'-a'). With a=b', b=a' this is the pair for sigma=-. PASS.
* There are finitely many (i,sigma), so for small delta all sets of pairs are not empty. The minimum exists by compactness (a=b is excluded by delta>0) and is positive. It is nondecreasing in delta. PASS.
* lambda/delta -> 0: the first times at which H reaches H(a)+j delta give the disjoint intervals, and floor(x)>=x/2 for x>=1. PASS.

### 2.5 Step 3

* For delta in [delta_0/2, delta_0]: 100 C Lambda(delta) <= eps delta_0/(2N^2) <= delta. PASS.
* If the first condition fails at delta, one term of Sigma drops by more than eps Lambda and no term grows. Then Lambda>=Sigma/(2N). PASS.
* The sum of all steps is at most 16 C N^2 Lambda(delta_0)/eps <= (16/200) delta_0 < delta_0/2. So the induction stays in the interval. Sigma(delta_n) tends to 0 but is at least Sigma(delta_0/2)>0. PASS.
* There are such delta below every bound, so the later smallness conditions on l and delta can be met. PASS.

### 2.6 Choice of x and y

* H(b)-H(a)=delta exactly, and H stays between H(a) and H(b): otherwise a shorter pair exists. PASS.
* The reflection reverses the numbering of the arcs. The numbers Lambda, Sigma and `eq:regular` are symmetric in all (i,sigma), so they are preserved. In the new numbering J_{j+2} lies again at larger angles. This should be said. GAP G3. Both values of sigma can occur after the reflection, and the later steps treat both.

### 2.7 Step 4

* l(e^rho v_k)-c_k = rho+e_k-h_k and l(e^rho v_0)=Q: correct.
* On Z: rho=h_k-e_k is in [-Cl, delta+Cl], so rho is not at an end of its interval, and some s_k is. At a_k, h_k=0; at the other end h_k=delta. So rho<=Cl or rho>=delta-Cl. The two cases exclude each other because 100Cl<=delta. `eq:lowhigh` follows for all three k. PASS.
* The claim Q(s^-)>=Q(s^+). If it is false, the maximum of Q on Z^- is smaller than the minimum on Z^+. Z^- is never empty: it contains (a,a,a',0). If Z^+ were empty, any c_0 slightly larger than the maximum of Q on Z^- works; it is a value of Q, because Q grows with rho at fixed s and rho<=Cl on Z^-. So the argument is complete in all cases, and the degree +-1 is a contradiction. The text does not mention this case. GAP G4.
* First homotopy: on Z^- both functions are negative, on Z^+ both are positive. PASS.
* Second homotopy: the functions keep the ranges [-Cl,Cl] and [0,delta]; at the ends of the intervals h_k and g_k agree. So zeros of the three functions on the boundary still have rho<=Cl or rho>=delta-Cl. PASS.
* t=1: rho=delta/2 and s_k the midpoints, one zero, inside B, invertible derivative. Degree +-1. PASS.
* The levels: with L=log(1+tau), |f_k|<=4Cw<=L/50, the values of H differ by at most L/10 (A(s) is within Cl of J_j), |rho|<=delta+2Cl<=0.102L. The sum is far below L. PASS.
* Non-degenerate: s_3-s_2 is in [-3w,-w], so it is not 0. PASS.
* `eq:newpair`: f_0 changes by at most Cl because the s_j change by at most l. This even gives delta-3Cl. PASS.

### 2.8 Step 5

* The three uses of `eq:regular` are correct: H differences >= delta-4Cl (or delta-2Cl) and l=Lambda(delta).
* Order argument for k=1,2: if Delta_k points against x, the order is a, s^+, s^-, b, and H(s^+)-H(a)>=delta-2Cl, H(b)-H(s^-)>=delta-2Cl. Two disjoint pairs of direction -sigma lie in [x]. So l_x<=2 eps l. PASS.
* |Delta_1-Delta_2|<=4 eps l in the three possible cases (both along x: <=eps l; mixed: <=2l_x; both against: <=2 eps l). sigma Delta_2<=2 eps l and |Delta_2|<=l. PASS.
* k=3: 2(1-eps)l<=l is false. PASS.
* d_3A=U'(beta)=1-kappa, because s_1=s_2=a is fixed. The sum of the partial derivatives is 1. The expansion is correct; R is twice the error at the base point. PASS.
* Upper bound: 1-kappa+kappa/6+kappa/12+kappa/12 = 1-(2/3)kappa <= 1-kappa/2. Used: 4C eps=w/6<=kappa/6, eps<=1/24, 2Cl<=w^2/4<=w/12. PASS.
* Lower bound: kappa<=0.07, so the expression is positive. PASS.
* For both signs of sigma: only sigma Delta_3>0, sigma Delta_2<=2 eps l and |Delta_2|<=l are used. PASS.
* A^+ and A^- lie in J_j: their distance to the right of a' is between w^2/2-w^2/8>0 and 18w^2+w^2/8<w/2, and a' is in the left half. PASS.
* Contradiction: eps=w/(24C)<w/2<=kappa/2. PASS.

### 2.9 Attempts to break the theorem

* If H is linear (logarithmic spiral), pairs of one direction do not exist, so the proof does not start. This is right, because such leaves have no stable squares.
* The two directions are really needed: a common direction gives a new pair of the same length.
* The mechanism is of size kappa of the order w, and all errors are eps l, Cl^2. I looked for a loss of order w in the bounds and found none. The only term of order kappa besides (1-kappa)Delta_3 is kappa Delta_2, and it has the good sign or is at most 2 eps kappa l.
* Numerical test (own program, not the author's). 400 random zigzag functions H, slopes from 200 to 10^4, l from 3e-7 to 6e-6, w=1/100, both signs, l_x between 0.05 l and l, near A either a random zigzag with slopes <=S or one long climb of slope S in the direction sigma (the worst case). In all 400 cases Q(low end)<Q(high end), and in all 400 a square with side of order w was computed from complex numbers. The largest residual of the four equations is 9e-11 times delta. The length of (A^-,A^+) divided by l is 1-kappa(1+l_x/l) up to at most 0.43 kappa. The deviation comes from the size of Cl/delta, which is controlled by `eq:regular` in the proof. This tests the monotone case only, not general rough H.
* The certified squares of `s3c_rough.py` for rough shapes agree with the theorem.

### 2.10 Conflicts with other parts of the paper

* Fermat's spiral, the round spirals and `Gamma_T`: here g is constant. No conflict.
* Logarithmic spirals: kappa theta is not a function on the circle. No conflict.
* Proposition `prop:nonroundfree` and `prop:nonroundgen`: rings with wN bounded. The relative width tends to 0 when N grows, so there is no fixed tau. `eq:packet` does not hold. No conflict. The question on thin rings with a shape that is not C^2 stays open.
* Example `ex:spurious`: the packets are on the approximations and are round. No conflict.
* Example `H=eps sum 51^{-k}cos(1000^{k^2}theta+phi_k)`: excluded there as well. No conflict.
* `rem:roughleft`, the end of the text after `cor:fractal`, three table rows, (O2'), item (xxvii) of the abstract and the outlook on dense packets say that the question is open. GAP G7.

## 3. Replacement text for the gaps in `allcont.tex`

**G1.** Replace the sentence in italics by
```latex
\emph{let $B$ be a bounded open set of squares such that all squares over $\overline B$ are non-degenerate and, for each $k$, the vertices $v_k$ over $\overline B$ are not $0$ and have arguments in an open interval of length less than $2\pi$; if $c_0,\dots,c_3\in(0,\log(1+\tau))$ and $(\ell(v_k)-c_k)_k$ has no zero on $\partial B$, then its degree on $B$ is $0$.} Some of the $c_k$ may be equal, and vertices may have the same argument: the arcs and the functions $f_k$ in that proof are chosen for each $k$ separately. (The details are in the proof of Theorem~\ref{thm:blowup}(1), from ``Fix such an $n$'' on.)
```

**G2.** After "it exists, since ... for small squares." add
```latex
 It can be chosen as small as we like; we take it so small that the statement on derivatives below holds and that the numbers $\ell(v_k)$, $k=0,\dots,3$, lie in an interval of length less than $\frac12\log(1+\tau)$.
```
Replace "After scaling the square, all $c_k$ are in $(0,\log(1+\tau))$, because the square is small and $H$ is continuous." by
```latex
If $t_0$ is small, $c_0,\dots,c_3$ lie in an interval of length less than $\log(1+\tau)$, and after scaling the squares they are in $(0,\log(1+\tau))$.
```
and replace "for $|t|\le t_0$ and $k=1,2,3$ the numbers" by "for $|t|\le t_0$, with $t_0>0$ so small that $\arg v_k(t)\in J$ for $k=1,2,3$, the numbers".

**G3.** Replace "After a reflection $\theta\mapsto-\theta$, which changes $\sigma$, $a'$ is not in the right half of $J_j$." by
```latex
If $a'$ is in the right half of $J_j$, we apply the reflection $z\mapsto\bar z$ to the curve and to $g$, and reverse the numbering of the arcs. This exchanges the two directions and permutes the numbers $\lambda_i^\sigma$, so \eqref{eq:regular} and $\Lambda(\delta)$ remain the same. So we may assume that $a'$ is in the left half of $J_j$, where $\sigma$ is $+$ or $-$. As before, $J_{j+2}$ is on the right of $J_j$.
```

**G4.** Replace "Otherwise there is a number $c_0$, between two values of $Q$ on $\overline B$, with $Q<c_0$ on $Z^-$ and $Q>c_0$ on $Z^+$." by
```latex
Suppose not. $Z^-$ is not empty, since it contains $(a,a,a',0)$. As $Q(s,\varrho)-\varrho$ depends only on $s$ and $\varrho\le Cl$ on $Z^-$, the function $Q$ takes on $\overline B$ values that are larger than its maximum on $Z^-$. So there is a value $c_0$ of $Q$ on $\overline B$ with $Q<c_0$ on $Z^-$ and $Q>c_0$ on $Z^+$ (this includes the case $Z^+=\emptyset$, which is thereby excluded, too).
```

**G5.** If l_x=l, the length changes by the factor 1-2 kappa, not 1-kappa; if l_x is much smaller than l, by 1-kappa. Replace the remark after the proof by
```latex
The two directions are essential: if $x$ and $y$ had the same direction and the same length, the new pair would have this length, too, up to small errors. For opposite directions the new length is about $(1-\kappa)l-\kappa l_x$. With the linear rule $s_0=s_1-s_2+s_3$ it would be $l$. So the gain comes from the quadratic correction to this rule: three close rays determine the fourth ray of a square only up to terms of second order by the linear rule, and the derivative of the correction is $-\kappa\approx2\beta$.
```

**G6.** Replace "The first lemma says that one good arc is enough." by "The following lemma says that one good arc is enough."

## 4. Replacement text for the rest of the manuscript (G7)

**`rem:roughleft`** (whole text):
```latex
\begin{remark}[what is left]\label{rem:roughleft}
By Theorem~\ref{thm:allcont} the question which continuous shapes homothetic packets on a square-free curve can have is settled: only circles, and these occur (Fermat's spiral). Theorems~\ref{thm:lip}, \ref{thm:peaks} and \ref{thm:blowup}(2), Corollaries~\ref{cor:fractal}, \ref{cor:onepoint}, \ref{cor:zyg} and~\ref{cor:lacunary}(2) and Theorem~\ref{thm:allshapes}(3) are special cases as far as they exclude shapes on the whole circle; Theorem~\ref{thm:allshapes}(2),(3) is used in the proof. Those results remain useful because they give squares of another kind (tiny ones, at given places). Not covered are packets that are not homothetic (for foliations see Theorem~\ref{thm:lipfol}), packets whose turns are not graphs $r=\lambda g(\theta)$ with a continuous $g$, and thin rings, whose relative width tends to $0$.
\end{remark}
```
(If the author keeps `thm:blowup`(2) as a statement on functions h, delete it from this list.)

**After `cor:fractal`**: replace "Not covered are shapes that are rough at infinitely many places without such a pair, for example rough functions that are monotone at small scales; and packets that are not homothetic." by
```latex
Theorem~\ref{thm:allcont} below covers all continuous shapes, by a different argument. Not covered are packets that are not homothetic.
```

**Table row "homothetic packets of other rough shapes with only inessential squares"**: replace by
```latex
homothetic packets of any continuous shape & round & Thm.\ \ref{thm:allcont} \bII\\
```

**Table, part 4, row "other shapes: unbounded variation, ..."**: replace by
```latex
any continuous shape & round & Thm.\ \ref{thm:allcont}\\
```

**(O2')**: delete "homothetic turns of very rough shape;". The last entry of this row, on thin rings whose shape is not C^2, stays.

**Outlook, "Dense packets."**: replace the text from "If these packets are homothetic with a continuous shape" up to "without squares?" by
```latex
If these packets are homothetic with a continuous shape, the shape is a circle (Theorem~\ref{thm:allcont}).
```

**Abstract (xxvii)**: replace by
```latex
(xxvii) Dense homothetic packets on a square-free curve whose turns are close to curves $r=\lambda g(\theta)$ with a continuous function $g$ are round; no symmetry and no smoothness of $g$ is needed.
```

**Table of evidence levels**: add Lemma `lem:propag` and Theorem `thm:allcont` to the row with `thm:allshapes`. `HANDOFF.md` item 4 and the last row of the table in `RESEARCH_LOG.md` need the same change.

One small correction in the old text, proof of `prop:secondblow`: "So for every $\phi$ they have degree $1$ in $w$" should be "degree $\pm1$" (the linear part is the complex conjugate of $(1+i\sigma_n)w$, so the degree is -1). The proof does not change.

## 5. `s3c_rough.py`

These certificates are only a check of a special case of `thm:allcont`. The question is whether they are valid on their own. They are.

* **Criterion "steps".** Levels with D>delta+2eta and delta>osc+2eta exist if D-osc>4eta. The signs on opposite faces are opposite, also after errors <eta. PASS.
* **Criterion "climbers".** On the face c=0 a zero of the first three equations has H(s_j)<=alpha_j+eta, so s_j is in L_j; on c=delta it is in U_j. If H is deformed to a monotone function g_j that crosses the levels near its ends inside the end cells, the zeros on c=0 stay in L_j: |(1-t)f+tg|<=eta implies min(f,g)<=eta. In the same way max(f,g)>=delta-eta on c=delta. Then the last equation has opposite signs at the two ends. The degree is +-1. PASS.
* **Code against criterion.** The cells cover each interval; cells that cannot be decided are put in L and U; the index of the first cell sum is a_1+a_3-a_2-q; each sum of three cells has length 3q, and the code adds the two shifts; the heaps return the smallest lower bound up to 1e-14 relative. PASS.
* **Degenerate square.** w=0 only if s_1=s_2=s_3. The code refuses intervals with a common point. PASS.
* **Errors.** Angle error |w|^2/(1-|w|) (twice the needed bound) is added to all cells. The modulus error |w|/(1-|w|) is subtracted from eta. The tail is the exact geometric sum, with |prof|<=1 for all profiles, also the random ones. Cells use Arb balls and exact rational arguments. PASS.
* **All pitches and all K.** The levels of the turns have distance p, so the rounding costs p/2; the term p u costs at most p times the window. With p<=M/1.2 and tail(K_0)<M/2 the sum is at most 0.925M<M, for every smaller p, every K>=K_0 and the full series. The reserve is also enough for the rounding of the printed p*. PASS. The spiral must have enough turns; this is not printed. GAP S2.
* **Runs.** `controls`: PASS in 41 s. `limit 14 16`: PASS in 15 s, two certificates, p*=7.01e-04, K0=21 and p*=1.27e-04, K0=33.

**S1.** The sign of eta in the docstring of `corner_certify` is wrong. With `c + T + eta - H(s_0)` the value at c=0 is only known to be <eta. The code is right. Replace the two lines by
```python
    then (c - H(s_j) + alpha_j)_{j=1,2,3}, c + T - eta - H(s_0) has degree +-1 on I_1 x I_2 x I_3 x [0, delta], also after
    perturbations < eta.  (At c = 0 the last one is < -eta, at c = delta it is > eta, whenever the first three are < eta in modulus.
    Homotopy of H on I_j to a monotone function that is steep near both ends; then one equation for c.)"""
```

**S2.** In the module docstring replace "and for EVERY pitch 0 < p <= p*." by
```python
   and for EVERY pitch 0 < p <= p*, on every arm of the spiral that is long enough to contain the four turns (their number depends on p).
```
and in `mode_limit` replace the printed line by
```python
    ok = True; print("full series (K = infinity): a square for every pitch 0 < p <= p* and every number of terms K >= K0, if the arm has enough turns")
```

**S3.** The numbers printed after "<=" are rounded to the nearest value, so they can be slightly too small. The proof uses the exact ones. In `limit_shape` replace `D, "max-min" if kind else "osc_S", o, w, p, K0` by
```python
D, "max-min" if kind else "osc_S", o + .006 * abs(o), 1.06 * w, p, K0
```

**S4.** The module docstring says 128 bits; the program sets 160. Replace "(128 bits)" by "(160 bits)".

## 6. Not checked

* `lem:measrigid`, `thm:strip`, `thm:rigid` (used through `thm:allshapes`): read in part, not refereed again.
* The withdrawn theorems of `holder.tex`.
* Modes `squares` and `refute` of `s3c_rough.py`: code read, not run. The other pieces of `limit` were not run.
* No numerical test of Step 4 for an H that is not monotone on [x] and [y]; this case rests on the degree argument, which I checked by hand.
* No Lean check. As the theorem is strong, a formal proof of Steps 1 to 5 (from the lemma and the remark on stable squares) would be worth the effort; the constants are explicit and the argument is finite-dimensional.
