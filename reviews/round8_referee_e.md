# Round 8, referee E: thin rings that are not round and have no square

Audited: `r8/f3/s3b_prop.tex` (prop:nonroundfree [ii-c], prop:nonroundgen [ii]), `s3b_lib.py`, `s3b_theorem.py`, `s3b_direct.py` (read, not
line by line), `s2_sweep.py`. My programs are in the scratchpad, `r8/ref/e/` (attack.py, over.py, loc.py, t1.py, sweep_fix.py).
The paper proof and the reduction were checked by hand before I read `f3/notes.md`.

| item | verdict |
|---|---|
| 1. prop:nonroundgen | **PASS**. Complete proof. Four small repairs of the text (E1-E4) |
| 2. prop:nonroundfree, reduction and program | **PASS**. The program checks exactly the inequalities that the reduction needs. One docstring is false as written for q < 0 (E5); it does not affect the proposition |
| 3. independent numerical attack | no square in the allowed range; squares appear between pN^2 = 0.5 and 0.9 (law of the authors: 0.546) |
| 4. thm:parallel, prop:secondorder, cor:foliation | **no contradiction**. rem:parallelopen must be rewritten (text below). The sentence on "thin packets" needs the bound on wN (E6) |
| 5. s2_sweep.py | **GAP**, small and repaired by two lines: "for EVERY angle" is not certified as written, because of rounding at the ends of the cells (E7). With the repair all 11 checks pass |

Nothing is fatal. The claim "there are square-free thin arms of any number of turns around curves that are not circles" stands.

## 1. prop:nonroundgen, line by line

* **Coordinates.** grad t = n, D^2t = -k/(1-tk) T⊗T, grad s = T/(1-tk), D^2s(T,n) = k/(1-tk)^2, f'(0) = 1, f''(0) = -q, and t = F + qF^2/2. Right.
* **i acts on y as y + 1/4.** 0 is not on Gamma and is inside: a map of order 4 of a circle has no fixed point. The argument along Gamma grows by 2 pi in one
  turn, so iX(s) = X(s + l/4) and not X(s + 3l/4). Right for the orientation used.
* **Localisation.** Compactness covers squares of all sizes. A limit is a point (then |d| is small) or a square on Gamma, centred by hypothesis (then |m| is small).
  Both small is impossible as 0 is not on Gamma. For |m| < |d| the points i^{-k}v_k = d + i^{-k}m have the depths of the v_k, because i Gamma = Gamma. In both cases
  the four points are z ± delta e_1, z ± delta e_2. With j = 1, 2 and max_j |<e_j,n>| >= 1/sqrt2: sqrt2 delta <= W + O(delta^2), so delta = O(W). Right.
* **One chart.** The four points used are in the ball of radius delta around z, in the embedded tube of Gamma, simply connected. So y has one branch there, also when
  |z| is of order 1. For centred squares the vertices themselves are far apart, but only the turned points are used. Right.
* **Alternating sums.** Small: A = pS. Centred: Phi(i^{-k}v_k) = p(n_k + k/4) and 0 - 1/4 + 2/4 - 3/4 = -1/2, so A = p(S + 1/2). A = O(delta^2) = O(lambda p) with
  lambda = O(W^2/p) = O(pN^2). Right. delta = 0 (centred, m = 0) is excluded by A = 0.
* **|a| != |b|.** S = 0 gives a - b = 2(n_1 - n_0), so |a^2-b^2| >= 2(|a|+|b|). Recomputed: D^2F(e1,e1) - D^2F(e2,e2) = -cos 2w (f'' + f'k/(1-tk));
  p^2(a^2-b^2) = 4 delta^2 [-(..)cos 2w + O(p) + O(delta^2)] = O(p delta^2); p^2(a^2+b^2) = 4 delta^2 (1+O(W)); so max >= sqrt2 (delta/p)(1+O(W)) and the contradiction. Right.
  Only here (and for the constant in S = 0) the hypothesis q outside [min k, max k] is used, in the form |k - q| >= const > 0. This is the same for q < 0.
* **a = b = 0.** Excluded by the second formula. Right.
* **|a| = |b| = j.** a = b gives n_0 = n_1, n_2 = n_3; a = -b gives n_1 = n_2, n_0 = n_3. So up to a cyclic renumbering as stated. The two sums are
  4h Phi_u + O(h^3) and -4h^2 Phi_uw + O(h^4), h = delta/sqrt2. Recomputed: D^2F(u,w) = sin a cos a (f'' + f'k/(1-tk)); D^2y(u,w) = k/l + O(W); together
  (p/l)(k - q) - (p/l)k = -pq/l. **Right**: the curvature cancels, and only q != 0 is used. The error O(delta^2) is O(p lambda), so |q| = O(c).
* **Uniformity in N.** N enters only through W and lambda, and p = O(W) since N >= 1. Right. N need not be an integer.
* **q < 0.** The gap decreases inwards; tau increases on the whole arm if |q|pN < 1, which holds for small c. Right.
* **Are there such Gamma?** Yes, but the text does not say it, and the paper has no statement that gives it. See E2.

### E1 (redundant hypothesis). pN <= pN^2 <= c because N >= 1. Replace
`There is $c>0$ such that for all $N\ge1$, $p>0$ with $pN\le c$ and $pN^2\le c$ the arm` by
```latex
There is $c>0$ such that for all real $N\ge1$ and $p>0$ with $pN^2\le c$ (so $pN\le c$) the arm
```

### E2 (existence). Insert after the statement of prop:nonroundgen
```latex
The hypothesis on the squares holds for every convex $\Gamma$ with $i\Gamma=\Gamma$ that is $C^2$-close to a circle around $0$. More precisely, let $r_1\le|v|\le r_2$ on $\Gamma$, let $\varrho_0$ be the smallest radius of curvature, and $x_0=\frac{r_2^2-r_1^2}{2r_1}$. If $r_2^2-r_1^2<\sqrt2\,r_1^2$ and $x_0<\sqrt2(\varrho_0-2x_0)$, all inscribed squares are centred at $0$. For let $v_k=m+i^kd$ be such a square. From $|v_0|^2-|v_2|^2=4\langle m,d\rangle$ and $|v_1|^2-|v_3|^2=4\langle m,id\rangle$ we get $|m||d|\le\frac{r_2^2-r_1^2}{2\sqrt2}$, and $|m|^2+|d|^2\ge r_1^2$. So the shorter one of $m,d$ has length $\delta\le x_0$. With $z$, $e_1$, $e_2$ as in the localisation below and $W=0$ we get $2\delta|\langle e_j,n(z)\rangle|\le\frac{\delta^2}{\varrho_0-2x_0}$ for $j=1,2$, so $\delta=0$ or $\delta\ge\sqrt2(\varrho_0-2x_0)>x_0$. Hence $\delta=0$, that is, $m=0$.
```
(For Gamma of prop:nonroundfree: r_2^2 - r_1^2 = 0.08, x_0 = 0.041, varrho_0 = 0.7.)

### E3. In "Localisation", after "So $|d|$ or $|m|$ is small if $c$ is small." insert
```latex
Not both are small, since $0\notin\Gamma$. So $z$ below is near $\Gamma$, and the ball of radius $\delta$ around $z$ is in the tube where $(y,t)$ are coordinates; there $y$ has one branch.
```

### E4. The sign of cos alpha. sin a = p/l + ... is right only if cos a > 0 (for alpha near pi it is -p/l). Replace
`Let $u$ be the direction of $v_1-v_0$, $w=iu$ and $\alpha$ the angle from $X'$ to $u$;` by
```latex
Let $u$ be the direction of $v_1-v_0$, $w=iu$ and $\alpha$ the angle from $X'$ to $u$; exchanging $(v_0,v_1)$ and $(v_2,v_3)$ we may assume $\cos\alpha\ge0$;
```
Also "$=O(\delta^2)+O(p\delta)$" can be "$=O(\delta^2)$".

## 2. prop:nonroundfree and the programs

**Reduction (header of s3b_lib.py).** I recomputed every formula.
* |m||d| <= (r2^2-r1^2)/(2 sqrt2): |4 m.d| and |4 m.(id)| are <= D = r2^2-r1^2 and (m.d)^2+(m.id)^2 = |m|^2|d|^2, so |m||d| <= sqrt2 D/4. **Right.** x0 is the right root.
* eta: sqrt2 delta <= W + delta x0/rm gives delta <= C1 W, then 2 delta|e_i.n| <= eta W. Both components of delta e1 are <= eta W/2. Right. rm covers the balls (depth <= W + 2 x0);
  the foot point is unique there because Gamma is convex and rm > 0. Depth of the centre and of the balls: TC, TB are checked by the two tests in `loc`.
* p <= pN = f(W), lambda = 2 delta^2/p <= eta^2 L0. This is where all N >= 1 are covered at once. Right.
* `integer`: |delta^2 cos 2w| <= eta^2W^2/4; terms with p and with c_4 (Lagrange remainder) as in the code. Right.
* `ab`: V, U and the test |V| W eta/sqrt U < 1 are what |a^2-b^2| >= sqrt2 sqrt(a^2+b^2) needs. Right.
* `two`: E = Y(cos^2 f''/f' + sin^2/r) + p s cos y_TT - (lam/2 sqrt2)(f''/f'+1/r) cos B3 + (lam/2) B4, with B3 = c3(e1)+c3(e2)+2 delta^2 R5, B4 = c4(e1)-c4(e2)+2 delta^2 R6. I get the same formula. Right.
* theta in [0, pi/2] is enough by symmetry; directions in [0, pi] because c_k(-e) = (-1)^k c_k(e). `jets` (ODE for the foot angle, expansion of 1/r and f) is right.

**From the proposition to the program.** q = -1/2, e = 3/10; W = tau(N) <= pN <= 1/100 and W^2 <= (pN)^2 = p pN^2 <= (2/5)p. So case 1 of CASES is exactly the proposition. **Right.**

**NaN, infinite balls.** An exclusion needs `not E.contains(0)`, `bool(x < y)` or `bool(x > 0)`; all are False or refuse on NaN and infinite balls; maxima go through `fin`. I found no way
in which such a ball is accepted. The control (22 of 22 refused) passes.

**Injective, parallel.** tau' > 0 on [0,N] (pN < 2), and (theta, t) are coordinates for t < 7/10, so P is injective. The turns are *not* "parallel" in the sense of the definition before
thm:parallel, since g is not constant: g(x) = p - p^2(2x+1)/4. They violate only |g(s+l)-g(s)| <= eps p^3 (it is p^2/2). The text says "up to the slope of the arm"; it must also say "up to the change of the gap", see E6.

**Runs.** `s3b_theorem.py cases`: PASS, 13 cases, 21 s, controls ok; case 1: |S| <= 0.200, ab 0.023, 208 boxes. `refuse`: PASS, 8 of 8 refused for the expected reason.
`s3b_direct.py main 3 1/60`: PASS, 109 of 109 types, 6792 boxes, 24 s. It shares only the localisation lemma, and that lemma is right.

### E5 (docstring of s3b_theorem.py and header of s3b_lib.py). For q < 0 "W = tau(N) <= W0" is not enough
q = -1/2, pN = 4 gives tau(N) = 0 although the arm goes to depth 1. The reduction uses p <= f(W), so tau must increase on [0,N]. In both files add after "W = tau(N)": `where 1 + q p N > 0, that is, tau increases on [0, N]`.
prop:nonroundfree is not affected (pN <= 1/100).

### Text. In the proof of prop:nonroundfree replace the last sentence by
```latex
The reduction with all constants is written out in the header of \lean{s3b\_lib.py}: with $W=\tau(N)$ we have $p\le f(W)$ and $\lambda=2\delta^2/p\le\eta^2W^2/p\le\frac25\eta^2$ with an explicit $\eta<1.01$, so $N$ does not occur any more. The terms of third and higher order, which are part of $O(p\lambda)$ above, are kept. The program \lean{s3b\_theorem.py} checks the inequalities of the four steps on closed boxes for all $\theta$, all depths in $[0,W]$ and a margin around it, all $p$ and all $\lambda$, with interval arithmetic for the derivatives of $\Phi$ up to order $6$. For $N=3$ and $p=\frac1{60}$ a second program, \lean{s3b\_direct.py}, excludes all $109$ patterns of turns without this reduction, except for the localisation.
```

## 3. Independent attack (numpy, own program, floating point)
For each x0 on a grid of the *whole* arm and each pair of turn numbers (n1, n3) in [-N,N]^2 I solve "v3 = v0 + i(v1-v0) is on turn n3" for v1 on turn n1 (a monotone equation), and then look at the level
of v2 minus the nearest integer. A square is a sign change of this defect in x0. Small and centred squares. Radius of curvature 1 + 0.3 cos 4 theta.

| q | N | pN | pN^2 | candidates small / centred | sign changes | min abs(defect)/delta^2, small | min abs(defect), centred |
|---|---|---|---|---|---|---|---|
| -1/2 | 6 | 0.01 | 0.06 | 13500 / 13800 | 0 / 0 | 0.123 | 0.47 |
| -1/2 | 12 | 0.01 | 0.12 | 110088 / 110688 | 0 / 0 | 0.122 | 0.44 |
| -1/2 | 20 | 0.01 | 0.20 | 255740 / 256240 | 0 / 0 | 0.120 | 0.41 |
| -1/2 | 30 | 0.01 | 0.30 | 863910 / 431940 | 0 / 0 | 0.097 | 0.36 |
| 1/2 | 12 | 0.01 | 0.12 | 73348 / 73744 | 0 / 0 | 0.121 | 0.47 |
| 2 | 12 | 0.01 | 0.12 | 73348 / 73744 | 0 / 0 | 0.477 | 0.46 |
| -1/2 | 12 | 0.042 | 0.50 | 110086 / - | 0 / - | 0.040 | - |
| -1/2 | 12 | 0.075 | 0.90 | 110078 / 110695 | **146** / 0 | | 0.085 |
| -1/2 | 12 | 0.133 | 1.60 | 110056 / 110705 | **480 / 442** | | |
| 0 (constant gap) | 12 | 0.01 | 0.12 | 110088 / - | **2156** | | |
| 1 (in the range of the curvature) | 12 | 0.01 | 0.12 | 110088 / - | **7040** | | |

Some of the zeros for pN^2 = 0.9 and 1.6 were refined with 40 digits (residual/p from 1e-26 to 1e-35), e.g. N = 12, p = 1/90, x = (0.8812005, 11.8838979, 11.8516521, 0.8542836), side 10.66 p. So the method finds squares where
they should be: the two-level type first (j near N), then the centred type. This agrees with the law pN^2 >= 0.546 (two levels) and 1.037 (centred). Three refinements near the largest j did not converge (double zeros or ends of the arm); I did not follow them.
Squares that are neither small nor nearly centred: on a grid of 400 x 4000 pairs of points of Gamma, |m|, |d| >= 0.05 forces a depth of modulus >= 0.07 at v2 or v3, much more than W = 0.01 can repair.

## 4. Comparison with the paper
* thm:parallel(1): needs |g(s+l)-g(s)| <= eps p^3; here it is |q|p^2. No contradiction.
* thm:parallel(2): here delta is about |q|pN, and delta <= eps N^3p^2 would mean pN^2 >= |q|/eps. No contradiction. With pN^2 = 2/5 and q = -1/2 we have delta <= pN/2 = (5/4) N^3p^2 for every N >= 40. So
  **the condition delta <= eps N^3p^2 of thm:parallel(2) has the right order for all large N**; this is worth a sentence.
* prop:secondorder: (g(s+l)-g(s))/g^2 = q(1+O(W)), so q - kappa has one sign. No contradiction. For q = 1 my scan finds these squares.
* cor:foliation: (b) needs m not constant, here m = -q. (c) needs constant speed for F~ = depth up to eps p^2; here it changes by |q|pN. No contradiction.
* thm:nonround, thm:lip: turns with |grad F| not constant, or homothetic layers that fill a fixed relative width. Here w <= 2/(5N) -> 0. No contradiction.

### E6. The sentence "thin packets of any number of turns do not force the limit curve to be round"
True for arms, but only with wN <= 2/5. Without this bound it is misleading, because thm:parallel(2) gives the converse for steady gaps (corollary below). Replace the paragraph after prop:nonroundfree by
```latex
Each turn is a parallel curve of the preceding one up to $O(p^2)$ in the gap, and the gaps on each normal of $\Gamma$ form an arithmetic progression with difference $-\frac12p^2$. The curvature of $\Gamma$ is in $[\frac{10}{13},\frac{10}7]$. So in Theorem~\ref{thm:parallel}(1) the condition $|g(s+l)-g(s)|\le\eps p^3$ cannot be replaced by $\le p^2$, and in (2) the condition $\delta\le\eps N^3p^2$ is of the right order for every large $N$: here $\delta\le\frac12pN$, which is $\frac54N^3p^2$ if $pN^2=\frac25$ and $N\ge40$. In particular an arm with an arbitrarily large number $N$ of turns in a thin ring of width $w$ does not force the ring to be round, as long as $wN\le\frac25$. This is a statement about arms in rings around a fixed curve $\Gamma$, with $w\to0$ as $N\to\infty$. It does not contradict Theorem~\ref{thm:lip}, where the layers fill a ring of fixed relative width, and it does not give a square-free Jordan curve with such packets at all scales. The same holds for every smooth fourfold symmetric curve whose inscribed squares are all centred:
```

### Optional corollary (follows from thm:parallel(2); I checked the proof). It shows that wN is the right quantity
```latex
\begin{corollary}[\bII]\label{cor:wN}
Let $\Gamma$ be as in Theorem~\ref{thm:parallel}, not a circle, and $\Lambda\ge1$. There are $K$ and $\eps>0$ such that every arm near $\Gamma$ with $N\ge3$ turns, $|\tau|\le\eps$, $\frac p\Lambda\le g\le p$, $|\tau'|\le\Lambda p$, $|g'|\le\Lambda p^2$ and $pN^2\ge K$ contains the vertices of a square.
\end{corollary}
\begin{proof}
Let $J$, $\eps_1$ be the numbers of Theorem~\ref{thm:parallel}(2) for $\Lambda^2$, and $C=\Lambda^3l$. On a part of the arm with $M$ turns let $p'$ be the largest gap, so $\frac p\Lambda\le p'\le p$. Then $g\ge(1-\delta)p'$ with $\delta=\Lambda p^2Ml/p'\le CMp'$. The theorem applies if $M\ge J$, $CMp\le\eps_1$ and $M^2p\ge K:=\Lambda C/\eps_1$. Take $M=\max(J,\sqrt{K/p})$. The depth grows by at least $\frac p\Lambda$ per turn, so $(N-1)\frac p\Lambda\le2\eps$. If $\eps$ is small, $p$ is small, and $N=pN^2/(pN)\ge K/(3\Lambda\eps)$ is large. So $M\le N$, $CMp\le\eps_1$ and $\eps\le\eps_1$.
\end{proof}
```

### New wording for rem:parallelopen
Its last part ("If q is outside ... are not covered.") is now wrong as a description of the state. Replace everything from `The condition on the gaps cannot be omitted either.` to the end of the remark by
```latex
The condition on the gaps cannot be omitted either. Let the gap grow by $qp^2$ per turn with a constant $q\ne0$; in Corollary~\ref{cor:foliation}(c) this happens with $q=-m$ if the speed is constant for $F$ and not for $\tilde F$. By Proposition~\ref{prop:secondorder} there are squares if $\min\kappa<q<\max\kappa$, and by Theorem~\ref{thm:parallel}(2) if $wN\ge C(\Gamma)|q|$, $N\ge J$ and the ring is thin. If $q$ is outside $[\min\kappa,\max\kappa]$ and $wN$ is small, there are none for fourfold symmetric curves whose inscribed squares are all centred, for any number $N$ of turns (Propositions~\ref{prop:nonroundfree}, \ref{prop:nonroundgen}). So for these arms the product $wN$ decides, up to constants that depend on $\Gamma$ and $q$. Not covered are: $q$ equal to $\min\kappa$ or $\max\kappa$; the range of $wN$ between the two constants; square-swept curves that are not fourfold symmetric, or that have inscribed squares with other centres; gaps that change by $o(p^2)$ but by more than $\eps p^3$ per turn (for the radius of curvature $1+\frac1{10}\cos4x$ a growth of the gap by $3p^3$ per turn already removes all squares from the first $3.2$ turns, floating point, $p=\frac1{50}$ and $\frac1{200}$, \lean{s3\_parallel\_gap.py}); arms with $|\tau'|\gg p$; and arms that turn back before they have made the required number of turns.
```
If the heading paragraph after thm:parallel keeps "if the gap grows by $Cp^3$ per turn and $C$ is large, three turns can be free of squares (Remark...)", mark it "(floating point)"; the certified statement is only for growth $qp^2$.

## 5. s2_sweep.py
* **System, Jacobian, derivative in phi:** recomputed, right. Pieces and their derivatives: right. The curve B(phi, N) in the docstring is what `limits` describes.
* **Krawczyk with parameter:** K = -C F0 - C R dphi + (I - C J)[-r,r], with R = J S + dF/dphi over the box. This is the correct mean value form for F(c + S dphi + z, m + dphi). K inside the open box gives exactly one
  solution for each phi of the ball `dphi`. NaN gives False. Right.
* **Limits of the pieces:** checked with balls over the whole cell, strictly inside. Right. A certified solution cannot be the degenerate square: exactly one vertex is on a bridge and the others are on the arms, and these pieces are disjoint.
* **joined:** the tight enclosure of one cell is in the uniqueness box of the next: right.
* **E7, GAP: "for EVERY angle".** `I(a, b)` takes the rounded midpoint and enlarges the radius by the factor 1 + 1e-15 only. The midpoint has an error up to 7e-15 here, so the ball misses an end of the cell: in 600 of 900
  cells of the kind used, by up to 7.1e-15. So tiny intervals of angles between the cells are not covered. Also `end = a0 + TWO` is a rounded full turn, and the loops accept `phi >= end - 1e-12`. Repair (two lines; run on a copy: 11 of 11 checks pass, 23 s):
```python
def I(a, b): return arb(a).union(arb(b))                      # contains [a, b]
end = a0 + TWO + 1e-9; phi = a0                               # in sweep(): a little more than a full turn
```
  The families found change with it (different path), so numbers quoted from the old run (families, cells, sides, turns, actions) must be taken from the new run. Do not call the old output certified for every angle.
* **real:** the 11 squares are certified (radius 1e-9), but the comparison with the removed turns uses the floating solution with a margin 1e-6. This is enough because all radii used are 1e-9; better compare with `cell.K`. The docstring says "for every phi outside
  a certified set of angles", the program shows more: for every phi of the full turn.
* **refuse:** the last control is empty: Newton converges in 0 of 3000 starts on the spiral, so Krawczyk is never called. This is consistent with thm:F but tests nothing. Call it "no candidate is found", or test Krawczyk at points where |F| is small. The shifted box and the long interval are real tests, though weak.
* Exact docstring for CERTIFIED / sweep:
```
  sweep    for (n0, N) = (3,1), (3,2), (6,1), (6,3), (12,2) and EVERY angle phi in the full turn [2 pi n0, 2 pi n0 + 2 pi] there is a square on B(phi, N) with
           exactly one vertex on a bridge.  Several connected families are needed in general; nothing is claimed for other n0, N
  real     control: 11 certified squares of the double Archimedean spiral +-(u/12) e^{iu}; for every phi of a full turn one of them has no vertex in the removed turns
```

## What I did not check
s3b_exist.py; s3b_direct.py line by line (I read it and ran N = 3; the runs for N = 4, 6, 8 were not repeated); `s3b_theorem.py limits`; the leading-order law beyond the two thresholds seen in section 3. My numerical search is floating point.
