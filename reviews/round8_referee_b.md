# Round 8, referee B: `stage3a.tex` (parallel turns)

Object: `/tmp/claude-0/s/701019664840/scratchpad/r8/p3/stage3a.tex` (144 lines; line numbers below refer to it), to be inserted after
`rem:parallel` of `paper/manuscript.tex`. I read the author's `notes.md` only after I had checked every proof.
Own scripts (not part of the repository): `/tmp/claude-0/s/701019664840/scratchpad/r8/ref/b/t1_corrgap.py` ... `t6_noncentred.py`.

## Verdicts

| Statement | Mathematics | What has to be changed |
|---|---|---|
| lem:corrgap (1) | PASS | one sentence on uniform constants (R4) |
| lem:corrgap (2) | PASS | -- |
| lem:corrgap (3) | PASS | -- ; the sentence after it (l. 33) overclaims (R3) |
| lem:osc | PASS | -- |
| thm:parallel (1) | PASS | window in Step 2 (R5); recommended strengthening (S1): the regularity of tau' is not needed |
| thm:parallel (2) | PASS | -- |
| cor:foliation (a), (b), (c) | PASS | title (R6), double use of p |
| prop:secondorder | PASS | side of the squares (misprints) |
| rem:twoarms | PASS (formula checked) | -- |
| rem:parallelopen | GAP (wording) | which curves Gamma are open (R2), "N >= J" (R7) |
| introduction and text l. 4, l. 17 | GAP (wording) | false "if and only if" (R1); "closed", "whatever its speed" (R2) |

Nothing is FATAL. No statement contradicts a known square-free object. All attempts to break the theorem failed.

## 1. Line by line

**Conventions (l. 4).** Gamma counterclockwise, n = i e^{i phi} points inwards, d/ds(X+tn) = (1-t kappa) e^{i phi}. Reflection: for an outward arm
tau^(s) = tau(-s) has the gap -g(-s-l) > 0, and the reflected curve with the reversed parameter is counterclockwise again. Correct.
*The sentence "The turns are parallel curves of each other if and only if g is constant" is false.* If B = A + g n with g constant, B is a parallel curve of A
only where the slope tau' is constant (A: y = tau(x), B: y = tau(x) + g over a segment of Gamma are translates of each other, not parallel curves).
This is not a detail: the term -tau'^2/2 in the corrected gap is exactly this difference. See R1.

**lem:corrgap (1).** v_3 = (1-i)v_0 + i v_1, so v_3 - v_3' = (u-u')T + (r-r')iT + O(eps_0)(...): correct (|a'| <= sigma <= eps_0 is used). f(u,0) = -g(u). Unique zero in
[g/2, 2g]; r is Lipschitz with constant O(eps_0); v_2 = (1+i)v_1 - i v_0, so s_2 is strictly increasing. s_3 and s_2 stay in [u-8g,u+8g], where a and b are defined.
I° is an interval because u -+ 8g(u) is increasing for 16 eps_0 < 1. The square is not degenerate (r >= g/2) and its vertices are on the arm.
*Side.* v_3 - v_0 = i(v_1 - v_0) points to the side n on which B lies, since b > a. The sign of kappa and convexity play no role. Correct for inward arms, and by reflection for outward arms.

**lem:corrgap (2).** sum (-1)^k (m+i^k d) x (m'+i^k d') = 0 since sum(-1)^k = sum(-1)^k i^k = sum (-1)^k (-i)^k = 0; the four terms d x d' cancel. The v_k are Lipschitz in u, so the identity
can be integrated. Sign: D > 0 means that the path of v_2 is to the left of B, the loop (B forward, segment at u', path backward, segment at u) is positively oriented, so
path = B|[s_2,s_2'] + seg' - seg - area, and with E = int_A - int_B - seg we get E(u') - E(u) = -area. Correct. The segment [B(s_2),v_2] is on the normal at s_2, so the area is
int int (1-t kappa) dt ds with s = s_2 as variable; for this it is needed and proved that s_2 is strictly increasing; it is not needed that r or s_3 is monotone.
Only one direction is used (no zero of D => E strictly monotone); it holds for Lipschitz strands. (The converse can fail if D touches 0; the text does not claim it.)
Numerically: identity confirmed to 1e-4 relative (trapezoid rule) in 9 random Lipschitz examples, s_2 increasing, 0 violations of the sign rule (`t2_ident.py`).

**lem:corrgap (3).** I recomputed the whole expansion by hand. Reduction to a(u)=0: relative change O(|a(u)|) of lengths and weights; the change of the bracket times h is |a(u)|(h^3+h^2 sigma+h sigma^2), covered.
Graphs: alpha and beta are correct up to e = h^4+sigma h^3+sigma^2 h^2 (the critical combination is Y(r) - (h/2)phi^2 = Y(x) + (h/2)phi(x)^2).
E = (eta^2-q^2)/2 - int alpha + int beta(x-eta) + O(h D^2): correct, including the triangle between the normal and the vertical line. Errors, each compared with (h+sigma)(h^4+sigma^2h^2+mu h^2):
h e; (q-h)^2; eta^2 h from Y; mu(h^3+sigma h^2) from gamma; sigma(h^2+sigma h)^2 from the two short end intervals; sigma h * h(eta+|q-h|); h * sigma h * eta; (eta - I_1 - a(h))^2; h D^2. All are covered.
2E = <g>^2 - (<g>-h)^2 + h^2[...] and the square root: (mu h)^2 <= 2 sigma mu h^2, [..]^2 h and mu h [..] are covered. E > 0: yes.
Numerically (`t1_corrgap.py`, long double, random piecewise linear a, b with kinks on the scale of h, kappa piecewise constant with random signs, |kappa| <= 3, h = 0.04 ... 0.0025, sigma from 0.1h to 0.05,
that is up to 8000 h^2, mu from 0 to 2 sigma, a(u) = 0 and 0.05; 96 parameter sets, 6 samples each): |c - formula| <= 3.2 x (bound without C) throughout, uniformly in h, while |c - <g>| is up to 124 times this quantity. So the bracket is right and needed.
The rational expansion of `s3_parallel_cas.py` (E = h^2/2 + h^4(k0^2/24 - S0^2/2), D = -h^4 d/du(...)) agrees with (2) (dE/ds_2 = -D) and (3).

**lem:osc.** Triangular weight correct (total mass 1). Only M_h -> kappa in L^1 is used; the uniform limit of M_h^2 is part of the assumption by contradiction, and continuity of M_h excludes a change of sign. Correct for C^{1,1}.
V_h: the case kappa = +-k with both signs is treated correctly: the mean of kappa over [u,u+h] is continuous in u and close to k and to -k somewhere, so it vanishes somewhere; pairs (x,y) in the two outer eighths have
|x-y| >= 3h/4 and |phi(x)-phi(y)| <= kh/4, which saves (1/2h^2)(2h^2/64)(k^2h^2/2) = k^2h^2/128. Correct. Parallel curves: relative change O(|t|) of lengths and weights gives O(|t|) in V_h and M_h. Correct.

**thm:parallel (1).** *Step 1* correct (c_1 varies by O(p^3) over a period and I_1 has at most three periods; constants after replacing Gamma: eps becomes C eps, harmless). The three cases give zeta <= max(100 eps, (C eps p)^{1/2}, C p^2).
*Step 2* correct, but the window [u-9p,u+9p] can leave the arm, because I° only guarantees [u-8g(u),u+8g(u)]; see R5. S(u+l)-S(u) = (g(u+p)-g(u))/p = o(p): correct.
*Step 3* correct: y_2 - (u+h_2) = o(p^2) and there g - c = o(p^2), so the last piece contributes o(p^4)/p. The slope terms cancel: +cS^2 - cS^2. Variance of a union: correct.
Test: kappa constant, S = 0: c_1 = h + kappa^2h^3/24, 2c_1 + c_1^3kappa^2/4 = 2h + kappa^2h^3/3 = c_2. Correct.
*Constant gap* correct: all terms of (corrgap) are l-periodic, so only the error term enters c_1(u+l)-c_1(u); 9/32 > 1/4 leaves room; C' depends on Gamma only.
eps depends on Gamma, Lambda, theta only: yes, every o(1) is a function of eps, since p <= 2 eps.

**thm:parallel (2).** (eq:cj) correct: rho = O(h_*), rho mu h = O(h_*^3/j), Cov and <tau'>^2 terms O(h_*^3/j), change of the window h -> h_* costs O(delta h_*^3).
The partition argument is correct: values c_1(y_k) lie between the values at the two ends because c_1 is monotone; the last piece costs delta p * p/h for each i, together delta p. The intervals [x+il,y+il+h_*] have length < 2l, so a point is in at most two of them:
sum <= 2 Var(c_1) <= 2 delta p + O(p^2 h_*). jp^2h_* = h_*^3/j, delta p <= eps (Np)^3 <= 8 eps h_*^3. Both signs of V(y)-V(x) with x < y < x+l occur in an interval of length 2l (minimum at a, maximum at b in (a,a+l): pairs (a,b), (b,a+l)). Correct.
Domains: length of I_j° >= 3l - 16h_* >= 2l, translates by il, i < j, prolonged by 2h_*, are in I_1°. Correct.

**cor:foliation.** G_s = O(t^2), t = y - m y^2/2 + R, dR/dy = O(y^2): correct (F in C^3 is used). (b): g(x+il) = p - i m(x)p^2 + O(p^2) + O_{N_0}(p^3) with the first constant independent of N_0: correct, also for the window means, because m is Lipschitz and the window has length O(p).
First N_0, then p: correct. (c): F~ has m~ = 0, delta <= (eps + C N_0^2)p^2, and min(eps_T, eps_T N_0^3p^2) is larger if first N_0 and then 1/p is large: correct.
The arm *is* required to start on Gamma (f(alpha) = 0), and eps, N_0 depend on F; stated in the items, but not in the title (R6).

**prop:secondorder.** D^2t = -kappa/(1-t kappa) X' (x) X', d = (0,-h), so D^2t(d,d) - D^2t(id,id) = +kappa h^2: correct. tau(s_1+l)+tau(s_3+l)-2tau(u+l) = o(p^2) uses the regularity of tau' on the scale p: correct. D = h^2(kappa - q + o(1)), D continuous, margins 8p sufficient (h <= p).
Consistent with Fermat (q = kappa).

**rem:twoarms.** c + c' + (1/8)cc'(c+c')kappa^2: correct, since (h+h')^3 - h^3 - h'^3 = 3hh'(h+h'), times kappa^2/24. It is correctly marked as not a theorem.

## 2. Consistency with known square-free objects

* Round arm at constant speed, wN < 2R (thm:phase(2)): Gamma is a circle, excluded. For Gamma_k -> circle, eps(Gamma_k) -> 0 (compactness). No contradiction.
* Fermat: g(s+l)-g(s) = kappa g^2 >> eps p^3, so (1) does not apply; q = kappa, so prop:secondorder gives nothing; (2) would need Gamma not a circle.
* Logarithmic spiral: q = -1/R, constant, Gamma a circle; nothing applies. Homothetic turns of a non-round shape: the gap varies along the turn by a fixed factor, (2) does not apply, cor:homothetic does.
* thm:O: Gamma is a circle and g >= p/Lambda fails (the gaps decrease doubly exponentially).

## 3. Attempts to break the theorem (floating point, own code)

* Constant gap, rough speed (random sines with wave length 3p to 40p, amplitude Lambda p, Lambda = 0.3 ... 4), rho = 1+e cos 4t, e = 0.1, 0.3, p = 0.001 ... 0.01, 48 arms: always sign changes of D_1 and D_2 (`t3_break.py`).
* (2) with an irregular gap (relative error delta = eps N^3p^2 from place to place and turn to turn) and |tau'| <= Lambda p, N = 20, 40, 60: always sign changes of D_{N-3} (`t5_many.py`).
* **The condition |g(s+l)-g(s)| <= eps p^3 is of the right order and very strict.** Constant speed, gap growing by C p^3 per turn, 3.2 turns, all small and centred types, residuals checked (`t4_drift.py`, `t5_many.py`):
  rho = 1+0.1 cos 4t, p = 0.02 and 0.005: squares (0,0,1,1) for |C| <= 0.1, no (0,0,1,1) for |C| >= 0.3, **no square of any type for |C| = 3**. rho = 1+0.3 cos 4t, p = 0.005: only (0,0,3,3) for |C| = 10, none for C = 30.
  So at p = 0.005 a change of the gap by 7.5e-5 of itself per turn removes all squares from three turns. "Parallel" has to be taken literally. The smallest j with a square (0,0,j,j) is 2.1 to 2.3 times sqrt(C) for C = 3 ... 100, p = 0.002 and 0.0005,
  that is wN about 5|q|: exactly the scaling eps N^3p^2 of part (2). So both parts have the right order.
* q = +-0.5 and q = 2: I confirm with independent code that no type changes sign. I also checked that the test curves Gamma have only centred inscribed squares, so "all types" (small and centred) is justified for them (`t6_noncentred.py`).

## 4. Is the regularity hypothesis natural?

*Second part (gap repeats up to eps p^3).* It is a genuine restriction, sharp in order (section 3). It is stated in the theorem but not in the sentences l. 4 ("This case is closed here") and l. 17. See R2.
*First part (|tau'(s)-tau'(s')| <= eps p for |s-s'| <= p).* Natural (automatic for tau = p Theta, Theta in C^1 fixed, p small), but **not needed**. The author's notes call the case of merely Lipschitz speed open
("the averaged conditions for j = 1, 2 do not contradict each other"). They do contradict each other. Reason: with psi = phi + tau',

    Var_W(phi) + 2Cov_W(phi,tau') - <tau'>_W^2 = Var_W(psi) - <tau'^2>_W,

and <tau'^2> is additive over the two halves of W. So without any regularity c_2 = 2c + (c/4)(<psi>_{W_2} - <psi>_{W_1})^2 + o(p^3), and the difference quotient of <psi> is continuous, has a constant square, and has the integral of kappa.
I checked the identity numerically with random slopes that jump on the scale of p (`t2_ident.py`, sigma/h = 0.3 ... 10, h = 0.04 ... 0.0006: residual <= 8.8 (h+sigma)(h^3+sigma^2h), without the square term up to 2100 times this).

**(S1) Recommended strengthening of thm:parallel(1), full text.** Statement:

> (1) For all $\Lambda\ge1$, $\vartheta>0$ there is $\eps>0$ with the following property. Let $P$ be an arm near $\Gamma$ with $\omega-\alpha=(3+\vartheta)l$, $|\tau|\le\eps$, $g\ge p/\Lambda$, $|\tau'|\le\Lambda p$, and
> \begin{equation}\label{eq:regarm} |g'|\le\eps p,\qquad |g(s+l)-g(s)|\le\eps p^3 . \end{equation}
> Then $P$ contains the vertices of a square, two on one turn and two on the next turn or the next but one. In particular, if $g$ is constant, $|\tau|\le\eps$ and $|\tau'|\le\Lambda p$ are enough. If $|\tau'(s)-\tau'(s')|\le\eps p$ for $|s-s'|\le p$, the first condition in \eqref{eq:regarm} can be omitted, and if in addition $g$ is constant, $|\tau'|\le\eps$ is enough in place of $|\tau'|\le\Lambda p$.

Proof: the first paragraph, Step 1 (for the case where the first condition of eq:regarm is replaced by the regularity of tau') and the paragraph "Constant gap" stay. Steps 2 and 3 become:

> \emph{Step 2: $c_1$ is constant up to $o(p^3)$.} Now $\mu=o(p)$. Let $\psi=\varphi+\tau'$ and, for an interval $W$, \[ Q(W)=\operatorname{Var}_W(\varphi)+2\operatorname{Cov}_W(\varphi,\tau')-\langle\tau'\rangle_W^2=\operatorname{Var}_W(\psi)-\langle\tau'^2\rangle_W . \]
> For intervals whose length is between $p/2\Lambda$ and $3p$ we have $Q(W)=O(p^2)$, and $Q(W)$ changes by $o(p^3)$ if the ends of $W$ move by $o(p^2)$. Since $\varphi(s+l)=\varphi(s)+2\pi$ and $\tau'(s+l)=\tau'(s)+g'(s)$, also $Q(W+l)=Q(W)+o(p^2)$. By \eqref{eq:corrgap}
> \begin{equation}\label{eq:c1} c_1(u)=\langle g\rangle_{[u,u+g(u)]}+\tfrac12g(u)\,Q([u,u+g(u)])+o(p^3), \end{equation}
> so $c_1(u+l)-c_1(u)=o(p^3)$. As $c_1$ is monotone and the length of $I_1$ is between $2l$ and a constant, there is a constant $c$ with $c_1=c+o(p^3)$ on $I_1$. Also $g=c+o(p^2)$, because $|g(u)-\langle g\rangle_{[u,u+g(u)]}|\le\mu p$ and $Q=O(p^2)$.
>
> \emph{Step 3: $c_2$.} Let $u\in I_2$, $W_1=[u,u+c]$, $W_2=[u+c,u+2c]$, $W=W_1\cup W_2$ and $h_2=g_2(u)=2c+o(p^2)$. For $i=0,1$ divide $[u,u+h_2]$ by $y_0=u$, $y_{k+1}=y_k+g(y_k+il)$. Then $y_1=u+c+o(p^2)$ and $y_2=u+2c+o(p^2)$. By \eqref{eq:c1} at $y_0+il$ and $y_1+il$ the mean of $g(\cdot+il)$ over $[y_{k-1},y_k]$ is $c-\frac12c\,Q(W_k)+o(p^3)$, $k=1,2$. The rest between $y_2$ and $u+h_2$ has length $o(p^2)$, and there $g(\cdot+il)=c+o(p^2)$. So $\langle g(\cdot+il)\rangle_{[u,u+h_2]}=c-\frac14c[Q(W_1)+Q(W_2)]+o(p^3)$, and \eqref{eq:corrgap} for $j=2$ gives
> \[ c_2(u)=2c+c\bigl[Q(W)-\tfrac12(Q(W_1)+Q(W_2))\bigr]+o(p^3)=2c+\tfrac14c^3N(u)^2+o(p^3),\qquad N(u)=\tfrac1c\bigl(\langle\psi\rangle_{W_2}-\langle\psi\rangle_{W_1}\bigr), \]
> because $\langle\tau'^2\rangle_W$ is the mean of $\langle\tau'^2\rangle_{W_1}$ and $\langle\tau'^2\rangle_{W_2}$, and the variance of the union of two intervals of equal length is the mean of the variances plus a quarter of the square of the difference of the means. The function $N$ is continuous and bounded by a constant, and $N(u+l)=N(u)+o(1)$. So $c_2$ is $l$-periodic up to $o(p^3)$. It is monotone, and $I_2$ is longer than $l$. So $c_2$ is constant up to $o(p^3)$ on an interval $J$ of length $l$, and since $c\ge p/2\Lambda$ there is a constant $k\ge0$ with $N^2=k^2+o(1)$ on $J$. For $x<y$ in $J$, with $G(u)=\langle\psi\rangle_{[u,u+c]}$,
> \[ \int_x^yN\,du=\frac1c\Bigl(\int_y^{y+c}G-\int_x^{x+c}G\Bigr)=\varphi(y)-\varphi(x)+O(p), \]
> as $|\tau'|\le\Lambda p$. For the whole of $J$ this is $2\pi+O(p)$, so $k\ge\frac{2\pi}l-o(1)$. Hence the continuous function $N$ has no zero in $J$ if $\eps$ is small, it is positive, $N=k+o(1)$ and $k=\frac{2\pi}l+o(1)$. We get $\varphi(y)-\varphi(x)=\frac{2\pi}l(y-x)+o(1)$ for all $x<y$ in $J$. But $\varphi(s)-\frac{2\pi}ls$ is an $l$-periodic function that is not constant, because $\Gamma$ is not a circle. For small $\eps$ this is a contradiction. (For the parallel curves of $\Gamma$ the angle is the same function on the normals, and arc length and $l$ change by factors $1+O(\eps)$.)

With this proof the part of lem:osc on M_h is no longer used and can be deleted (V_h is still needed for (2)). For constant gap the same proof works for |tau'| <= eps p^{2/3}: with sigma = sup|tau'| and Gamma through P(alpha) all errors in c_1, c_2 are O(sigma^3 p),
N^2 = k^2 + O(sigma^3/p^2), and the integral of N is phi(y)-phi(x)+O(p+sigma). (Optional.)
If S1 is not adopted, Steps 2 and 3 as written are correct with R5.

## 5. Required repairs (full text)

**R1 (l. 4, false sentence).** Replace "The turns are parallel curves of each other if and only if $g$ is constant." by
> We call the turns \emph{parallel (with respect to $\Gamma$)} if $g$ is constant, that is, if each turn is obtained from the preceding one by a shift of the same length along the normals of $\Gamma$. (Where $\tau'\ne0$ varies, the turns are then not exactly parallel curves of each other; the difference is of the same order as the effect used below, and it is the reason for the terms with $\tau'$ in \eqref{eq:corrgap}.)

**R2 (l. 4 and l. 17, scope of the summary sentences).** Replace "This case is closed here." by
> This case is treated here, for thin rings, arms of more than three turns, and gaps that repeat from turn to turn up to $o(p^3)$.

Replace the first sentence after the theorem by
> So \emph{a thin ring of parallel turns that are not round has squares, whatever the speed profile $\tau'/p$ is, as long as it is bounded}: after a little more than three turns, and the gap need not be constant along the turn as long as it repeats from turn to turn up to $\eps p^3$. This condition is of the right order: if the gap grows by $Cp^3$ per turn and $C$ is large, three turns can be free of squares (Remark~\ref{rem:parallelopen}). In (2) the gap may change more if the arm has many turns.

(without S1: "... after a little more than three turns if the speed is regular on the scale of the gap, and after $J(\Gamma,\Lambda)$ turns if it is only bounded by $\Lambda p$"). Add:
> If $\Gamma$ has a transverse inscribed square, or a point that is not a vertex of an inscribed square, simple arms with two turns near $\Gamma$ have squares of the size of $\Gamma$ in any case (Theorems~\ref{thm:strip}, \ref{thm:sweep}). The new case are square-swept curves, for example those with fourfold symmetry. The squares found here have side about $p$, $2p$ or $jp$.

In rem:parallelopen replace "So thin rings that are not round, with gaps that change steadily in one direction, remain open" by
> So thin rings around square-swept curves without transverse squares that are not circles, with gaps that change steadily in one direction, remain open. The change can be very small: for the radius of curvature $1+\frac1{10}\cos4x$ a growth of the gap by $3p^3$ per turn already removes all squares from the first $3.2$ turns (floating point, $p=\frac1{50}$ and $\frac1{200}$)

(the last sentence only if the scan is added to `s3_parallel_gap.py`: `Ring(.1, .005, .015, 3.2)` and `Ring(.1, .02, .06, 3.2)`, expected "none"). The same restrictions have to appear in Table tab:seven (row "thin ring of parallel turns that are not round"), in tab:road (row O2') and in the problem (O2') of Section open.

**R3 (l. 33).** "This is the integrated form of Remark rem:parallel, which is hereby proved" is too much: the lemma proves the integrated formula, not the pointwise expansion of D. Replace the two sentences by
> If $\kappa$ and $\tau'/h$ are continuous and bounded, $g=h$ is constant and $\tau\to0$, \eqref{eq:corrgap} says $E=\frac12h^2+h^4\bigl(\frac{\kappa^2}{24}-\frac{\tau'^2}{2h^2}\bigr)+o(h^4)$. This is the integrated form of the expansion in Remark~\ref{rem:parallel}, and it is all we need.

In rem:parallel itself the last sentence should become: "So squares on two neighbouring turns are not enough; Theorem~\ref{thm:parallel} uses three."

**R4 (after eq:corrgap).** Add to the lemma: "The constants $\eps_0$, $C$ depend only on the Lipschitz constant of $\varphi$. So they can be chosen the same for all parallel curves of $\Gamma$ at distance $\le\eps_1(\Gamma)$." (Used when Gamma is replaced by the parallel curve through P(alpha).)

**R5 (l. 80, only if S1 is not adopted).** I° only guarantees [u-8g(u),u+8g(u)] in the domain. Replace "almost everywhere on the interval $[u-9p,u+9p]$" by "almost everywhere on the part of $[u-9p,u+9p]$ where $\tau$ is defined", and add before it:
"By Step 1 and $c_1=\langle g\rangle+O(p^3)$ we have $g\ge p-o(p)$ everywhere, so $[u-7p,u+7p]$ is in the domain for $u\in I_1$ and $S(u)$ is defined." (Step 1: all means of g differ by O(p^3), |g'| = o(p), and p = max g.)

**R6 (cor:foliation).** Title: "[regular families of closed curves around a curve that is not a circle; \bII]". Add: "In (b) and (c) $p$ is the increase of $f$ in one turn, and the arm starts on $\Gamma$; $N_0$ and $\eps$ depend on $F$."

**R7 (l. 143).** "by Theorem thm:parallel(2) if $wN\ge C(\Gamma)|q|$ and the ring is thin" needs "and $N\ge J$" (automatic if |q| is not small compared with p). "$|q|$ is large compared with $p$" is confirmed by section 3.

## 6. Programs

All with exit code 0 on this machine: `s3_parallel_cas.py` (1 s), `s3_parallel_gap.py` (< 100 s), `s3_parallel.py` modes circle, law, squares, second, rounded, kill (each run separately, 3 to 8 s).
* `s3_parallel_cas.py`: exact rational power series, correct; it treats Taylor polynomials of degree 2 of kappa and S, no remainder estimate, base point on Gamma. The text says so.
* `s3_parallel.py`: *certified* (Krawczyk test in Arb, uniqueness box, positive side): the squares in modes squares, second, rounded and the j = 2 squares of kill. The arms are defined with rational Fourier coefficients, so "constant speed" holds up to about 1e-15, but the gap is exactly p.
  *Floating point only*: "no sign change" for the circle, the law D_j/(jp)^4, and the arm without squares on two turns (201 points; D_1/p^4 in [-1.87e-4,-1.74e-4]). The remark says "numerically": correct.
* `s3_parallel_gap.py`: floating point only, as stated. It does not test that Newton's method converged; my own scan with a residual test (<= 1e-12) gives the same results for the cases I repeated.
* I found no error in the programs. The text l. 60 says "for p from 1/50 to 1e-5" for all shapes; for the C^{1,1} rounded rectangle only p = 1/50 and 1/500 are run. Say so.

## 7. Misprints and small points

* l. 4: "apart from tau'(s+l)=tau'(s) it is arbitrary if g is constant": also int_0^l tau' = g.
* l. 4: "if the arm runs outwards, reflect it": add "and reverse the parameter".
* l. 36: delta is used for the size of the neighbourhood and in thm:parallel(2) for the gap; alpha, beta (graphs) and alpha (start of the arm), q (abscissa) and q (prop:secondorder), m (lem:osc, cor:foliation, centre of a square) are used twice.
* l. 36 or l. 40: say that r and the v_k are Lipschitz functions of u, so that the identity can be integrated.
* l. 83: y_1, y_2 depend on i.
* l. 136: the side is about sqrt2 g(u), not sqrt2 p, if g is not nearly constant.
* l. 139: "as in (1)" should be "and satisfies the other hypotheses of (1)"; same for (2).
* Insertion into manuscript.tex compiles; no label clash, no undefined reference.
