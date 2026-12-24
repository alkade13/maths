# Round 8, referee F: two opposite arms (`r8/f1/twoarm.tex`)

Independent referee, clean context. Audited: thm:turnback (a)-(d), cor:tblaws, thm:twoarm, the remarks rem:tbcontrol and rem:twoarm. The author's notes were read only after my own check. My scripts: `/tmp/claude-0/s/701019664840/scratchpad/r8/reff/` (`tb.py`, `tb2.py`, `ta.py`, `ta2.py`, `psi.py`).

## 1. Verdicts

| item | verdict |
|---|---|
| thm:turnback, family (branches, contraction, times, vertices) | PASS |
| thm:turnback (a), (c), (d) | PASS after one missing normalisation (F1, small GAP in the statement) |
| thm:turnback (b) | PASS after F1 |
| sentence "a path that leaves A is covered by (b) or (c)" | GAP in wording: only under the hypotheses of (b), (c) (F2) |
| cor:tblaws (i), (ii), (iii) and all numbers | PASS |
| rem:tbcontrol | PASS; one sentence imprecise (F4) |
| thm:twoarm, Steps 1-4, constants | PASS; hypothesis N >= h can be dropped (F6) |
| rem:twoarm, "both theorems together" | PASS; the sharpness remark can be made more exact (F5) |
| title of the subsection | overclaims (F3) |
| consistency with thm:F, thm:O, thm:free, cor:notrap, thm:phase, thm:cross, thm:rings, rem:left | no contradiction |

No FATAL finding. The label [ii] is justified for both theorems and the corollary: no computation is used.

## 2. Findings with replacement texts

**F1 (statement, needed).** `alpha` is "a continuous argument of q" without normalisation. The proof uses alpha(0)=T in (a)-(c) and alpha(0)=0 in (d). With large omega the interval in (a) also contains T+2pi, and then the hypotheses do not say which argument is meant. Replace "$\alpha$ is a continuous argument of $q$." by

> $\alpha$ is the continuous argument of $q$ with $\alpha(0)=T$ in (a)--(c) and $\alpha(0)=0$ in (d).

and in (a) after "net angle $\Delta>0$ (an odd multiple of $\pi$)" add ", that is $\alpha(1)=T+\Delta$".

**F2 (sentence after the theorem, needed).** (b) and (c) have their own hypotheses on omega, u, T. For the same path (b) needs omega_+ >= Delta + overshoot, so a larger u and T. Replace the sentence by

> A path from $P_0(T)$ towards $P_1(T)$ that leaves $\mathcal A$ is treated by (b) or (c), applied up to its first point on $\partial\mathcal A$, if the hypotheses on $\alpha$, $u$ and $T$ hold there; what it does afterwards, for instance a walk through the core, is irrelevant.

**F3 (title).** "squares on every return arm" is false without a bound on the winding (Fermat's spiral). Replace by

> \subsection{Two opposite arms: no squares on the arms, squares on every return arm that winds little}

**F4 (rem:tbcontrol, "Sharpness").** What is shown is only that (H) is, up to 6.3 l W, the condition E(0)<=0; E may change sign inside q also if (H) fails. Replace the first sentence by

> \emph{Sharpness.} $(H_{\Delta,u})$ without the term $6.3\,\ell W$ is, up to that term, the condition $E(0)\le0$ in this family.

In "Fermat's law" replace "since $E(1)\ge0$ needs only convexity" by "by Corollary~\ref{cor:tblaws}(i) with $\kappa=0$".

**F5 (rem:twoarm, sharpness, optional).** The formula 2/(1+1/N-1/(4N^2)) is, multiplied out, exactly wN = 2R - w(1-1/(4N)) (pattern e=(0, N/2-1/4, N, N/2-1/4), a=N, b=0, N an integer). So the threshold seen numerically is about 2R-w, and the theorem loses about 2w. Replace "so $2R-3w$ is probably sharp up to a multiple of $w$ (not proved)" by

> that is $wN\approx2R-w$ ($N$ an integer); so the bound $2R-3w$ is probably too small by about $2w$ (not proved)

**F6 (thm:twoarm, optional).** N >= h is used only in Step 3 (p <= 1.011). It can be dropped. Delete it from the statement and put at the start of the proof:

> Let first $N<h$. Then $p=w/N>R$. Each arm has length $\le w(1+2\pi)<0.08R$, and the direction of $P_\sigma'$ varies by at most $2\pi\frac wR+2\pi N<0.13$. So the directions of all chords of one arm lie within an angle $0.13$, and an arm contains no three vertices of a square, since these span two perpendicular sides. If each arm contains two vertices, the square has a side or a diagonal of length $<0.08R$, so its diameter is $<0.12R$; but the arms are at distance $>1.8R$. So let $N\ge h$.

**F7 (link to thm:phase, optional).** thm:twoarm contains a proof without computation, with explicit constants, of thm:phase(2) (now [ii-c]): P_0 alone has no square if w/R <= min(1/100, eps/3) and wN <= (2-eps)R. With F6 this holds for all N. One sentence after the theorem is enough:

> In particular this proves Theorem~\ref{thm:phase}(2) without a computation, with $\eta=\min(\frac1{100},\frac\eps3)$.

**F8 (cor:tblaws(ii), wording).** Say for which case 3pi+0.03+omega_- is enough: "for (a) and (c)". The last sentence of (ii) covers (b) and (d) correctly.

## 3. Line by line

### thm:turnback
* (eq:tb0) correct: |v_k|^2 = D|1+i^{-k}z|^2.
* o_k = k pi/2 mod pi in all four cases (u = pi/2 mod pi). Times: in (a)-(c) largest <= T+omega_+-u+0.021 <= T-0.009, smallest >= 0.009; in (d) between 0.009 and T-0.009. So F is only evaluated in [0,T], for every s.
* |x_0-M| <= 2W, |Z| <= (sqrt17/4)W, D >= 0.99989, |z| <= 1.0310W, |B_k| <= 2.07W: the stated constants hold. Lipschitz constants recomputed: Z 0.5, D 1.0105, z 0.511, B_k 1.051 (times l h; claimed 0.5, 1.02, 0.52, 1.06). With l <= 1/2 the map is a contraction of the closed box into itself with factor 0.53. So v1, v3 (and t_2) are unique, defined for every position of q in A, and continuous in s.
* The square: v0=q(s), |v1|^2=F(t_1), |v3|^2=F(t_3), |v2|^2=x_1+x_3-x_0, arg v_k = t_k mod pi. At E=0 also |v2|^2=F(t_2), and t_2 = arg v_2 mod pi, so v2 is on an arm at a time in [0,T]. The parity (which arm) is free, because both arms have the same F. The side is sqrt(2D) >= 1.414, so the vertices are distinct, also where q meets the arms or itself.
* Ends: x_0=1-W gives E<=0, x_0=1+2W gives E>=0, exactly. E(0): error 3*2.1W*l = 6.3 l W, correct; the points alpha+o_k are in [0,T] too.
* E>=0 at an end on P_j(T): T+t_2-t_1-t_3 = B_2-B_1-B_3 = delta (I checked the constants o_k), sign of delta = sign of -Re z Im z, Re z<=0 as F(T)=min F, Im z<=0 as t_1>t_3. t_3' = T+t_2-t_1 is in [t_2,T]. Correct; only convexity and monotonicity are used, no error term.
* (b) starts with E>=0 and ends with E<=0; (c), (d) start with E<=0 and end with E>=0. (c) and (d) do not need convexity or monotonicity.
* u is a parameter chosen by the user (one u is enough). The conclusion needs u >= omega_+ + 0.03, so T > 2 omega_+ + pi: this is the restriction that saves Fermat's spiral.
* Negative net angle: reversing q and rotating by pi gives alpha in [T-omega_-, T+|Delta|+omega_+] again. Correct.

### cor:tblaws
* (H): the difference is -2p Delta + kappa p^2 (u(u+pi)-Delta^2/2); in (d) -2 pi p + kappa p^2(u^2+2 pi u+pi^2/2-pi T). Both recomputed, correct. 6.3 l W <= 0.1267p <= 0.13p; 2 Delta >= 6.283 > 6.13.
* kappa p T^2 <= 24 at lambda=1.9: pT^2 <= 2 pi*1.9*1.005 = 11.998 < 12. Correct, with no room to spare.
* Turns: (3pi+0.03)/2pi = 1.505, (3pi+1.53)/2pi = 1.744. Correct ("1.51", "1.75").
* (iii): E(0) <= p(-6.283+0.13+5) < 0; E(1) >= kappa p^2 u(u+pi)(0.982-0.667) > 0; 2 gamma <= p and F(t_3)-F(t_1), F(t_k)-F(T) >= 3.09p keep the signs of Re z, Im z. Correct. The same computation covers (b).

### thm:twoarm
* Classes: every square with |m|<|d| or |d|<|m|; |m|=|d| is impossible since |Z| <= 0.72h. Level vectors e_k in k/4+Z/2 or Z/2, no restriction on the arms sigma_k; so all vertices on one arm, 3+1 and 2+2 are all included. Vertices at the ends of the arms are included.
* (eq:ta1)-(eq:ta3) are exact. S = (p/4r)(a^2-b^2): from r_a^2-r_b^2 = (p^2/4)(b^2-a^2), r_a-r_b = -(p/2)S, r_a+r_b = 2r. delta has the right sign.
* Step 1: (1-h)(2-0.68h^2) > 2-3h. Correct. Uses r >= R-w and |a|,|b| <= N.
* Step 2: recomputed |I| <= 0.683h^2, |II| <= 0.22h^2, |III| <= 0.052h^2, |IV| <= 10^{-4}h^2 (claimed 0.7, 0.3, 0.06, 0.01). a_e^2-b_e^2 in Z/4. Correct. Centred squares are excluded by e_0 in Z/2, e_1 in 1/4+Z/2.
* Step 3: |z| <= 0.24|z|. Correct.
* Step 4: recomputed |z| <= 0.7105 eps; |x|,|y| <= 0.461 eps (0.47); I 1.89 (1.92); II 0.201 (0.21); III 0.101 (0.11); IV 0.001 (0.01). Total with the stated constants 1.92+2pi*0.33 = 3.9935 < 4. The contradiction needs 4 eps < 4/pi^2-1/3 = 0.07195 for A=1/2 and < 0.2320 for A>=1; 4 eps <= 0.0408. So there is a margin of a factor 1.7.
* Comparison: for N=8 the theorem covers only lambda = hN <= 0.08; the certified range is [0.001, 1.7839] and the first square 1.783931...; formula 1.78397. N=12: 1.84912 against 1.849. N=16: 1.88408 > 1.85. N=24: 1.92080 > 1.9. All consistent. The ranges quoted in rem:twoarm agree with the logs (`free_8_12*.log`, `free_12_12*.log`, `free_large.log`). For lambda near 2 the theorem speaks about N >= 197. Consistent with thm:phase (threshold 2R for one arm).

### "Both theorems together"
(202/201)^2 = 1.009975 <= 1.01. All six cases (two signs; end, dive, exit) checked with the omega's: the largest T is 4pi+1.53 = 14.096 (dive with u=3pi/2 for the sign +, exit for the sign -), and 2.25 turns are 14.137. Correct.

## 4. Consistency
* **Fermat (thm:F):** its inner join continues arm 0 with omega_+ >= T, while the theorem needs T >= 2 omega_+ + pi. No contradiction.
* **Gamma_T (thm:O):** q = J followed by the arc of B back to time T has net angle -pi and no overshoot; (H) fails since d(t_2) > d(t_1)+d(t_3). No contradiction. A dive from Gamma_T would create a square; Gamma_T does not dive.
* **thm:free, cor:notrap:** the square-free exits there wind. To reach |z|^2=1-W such an exit needs at least as much angle as the whole ring (F convex), so omega_+ >= T. They are also for one arm; for two opposite constant-speed arms with a later change of speed the author's computation finds squares at the junction (notes, section 6), which is not claimed in the text.
* **thm:cross, thm:rings, rem:left:** compatible. thm:turnback concerns two arms with exactly the same F at offset pi; the strands of rem:left enter together (offset near 0) and unwind, so omega_- is about T. rem:left stays open. For a single arm that also crosses |z|^2=(1+-1/21)m, thm:cross(i) already gives a square at net angle 11 rad (1.75 turns) without convexity; (b)-(d) are new because the outer end is free.

## 5. Independent numerical attack
* `tb.py`, `tb2.py`: v1, v3 are found by a Newton solution of the geometric equation v3-v0 = i(v1-v0) on the arms, without the formulas of the text. Random convex F (piecewise linear or quadratic, 1-5 kinks), W up to 1/100, u in {pi/2, 3pi/2, 5pi/2}, omega_+ up to u-0.03, T minimal or larger, random paths. About 1250 cases, 167 of them with (H) as an equality: a square in every case that satisfies the hypotheses (residual <= 1.5e-14, side >= 1.4142). (Three apparent failures in the first run violated F(0) <= 1+W, an error of my generator, corrected in `tb2.py`.)
* `ta2.py`: for (w/R,N) = (0.01, 197), (0.01, 150), (0.01, 20), (0.01, 5), (0.01, 1.3), (0.01, 0.55), (0.002, 997), (0.002, 3), up to 8000 random level vectors for small and for centred squares, half of them with S_e in {0, +-1/2} and many extreme: no change of sign of the alternating sum. Two-level patterns with 60 digits: the coefficient 1/(pi A)^2-1/3 is confirmed for A = 1/2, 1, 3/2, 2, 5, 50, 150 up to 5e-5 (claimed error 4 eps). Positive control N=200, lambda=2.0: squares are found; at lambda = 1.97, 1.984, 1.992 none in the random sample.
* `ta.py`, blind Newton with random starts in double precision: near two-level patterns it reports false squares with residual < 1e-13, because the obstruction has size p^4. Such lists must not be used as evidence; the 60-digit sign decides.
* These are floating-point tests, not certificates.
* The text compiles in the manuscript; all references resolve.

## 6. What it means
**Justified sentence.** Let gamma be a Jordan curve without inscribed squares that contains, up to similarity, two opposite constant-speed arms as in thm:twoarm with w <= R/202, N >= 9/4, wN <= 1.9R; then the arc of gamma that continues P_0 at its inner end must, before it first leaves A or reaches P_1(T), take an argument outside [T-3/2, T+pi+3/2] and one outside [T-pi-3/2, T+3/2]: it cannot simply turn back, dive or leave, it must wind on. The same for F with (H) (for dives: for every convex non-increasing F). It says nothing about curves without two such arms, nothing if the join winds by more than about T/2, and nothing about concentrated laws as in Gamma_T.

**The plan's question ("does the mandatory return arm force squares for generic psi?").** The text answers it only for psi = pi. The proof gives much more. This is my own addition; it is tested (1000 random cases) but not refereed by anybody else:

> \begin{proposition}[any offset; \bII]\label{prop:offset}
> Let $0<W\le\frac1{100}$, $F(t)=1+2p(T-t)+\frac\kappa2p^2(T-t)^2$ with $p>0$, $0\le\kappa\le2$, $F(0)\le1+W$, let $\psi\in\R$, $P_0(t)=\sqrt{F(t)}\,e^{it}$, $P_1(t)=\sqrt{F(t)}\,e^{i(t+\psi)}$, $0\le t\le T$. Let $q:[0,1]\to\mathcal A$ be a path from $P_0(T)$ with continuous argument $\alpha$, $\alpha(0)=T$, $\alpha\in[T-\omega_-,T+\omega_+]$, and $T\ge\omega_-+2\omega_++6\pi+0.1$.
> \begin{enumerate}
> \item[(1)] If $q$ ends on $\partial\mathcal A$ (and $\kappa pT^2\le12$ if $|q(1)|^2=1+2W$), there is a square with one vertex on $q$ and three on the single arm $P_0$.
> \item[(2)] If $q(1)=P_1(T)$, $\alpha(1)=T+\Delta$ with $\Delta\ge\frac\pi2$, and $\kappa pT^2\le3.9$, there is a square with one vertex on $q$ and three on $P_0\cup P_1$.
> \end{enumerate}
> If $\Delta\le-\frac\pi2$ in {\rm(2)}, reverse $q$ and exchange the arms.
> \end{proposition}
> \begin{proof}
> We use the family of Theorem~\ref{thm:turnback} with other $o_k$. Let $s_1,s_2,s_3\in\{0,1\}$ and $o_k\equiv\frac{k\pi}2-s_k\psi$ modulo $2\pi$. The proof there gives a square with $v_0=q(s)$ and $v_k=P_{s_k}(t_k)$, $k=1,3$, and $v_2=P_{s_2}(t_2)$ if $E(s)=0$; it needs only $o_k\le-\omega_+-0.03$ and $T+o_k\ge\omega_-+0.03$. Let $S=o_2-o_1-o_3$. Take
> $S=-\pi$ for an end with $|z|^2=1-W$ and $S=\pi$ for an end with $|z|^2=1+2W$ or $\Delta\ge\pi$, all with $s_k=0$; for $\frac\pi2\le\Delta<\pi$ (so $\Delta\equiv\psi$) take the larger of $S=\pi-\Delta$ (with $s=(0,1,0)$) and $S=2\Delta-\pi$ (with $s=(1,0,1)$). In (2) we have $\frac\pi3\le S\le\Delta$. Let $o_1$ be the largest number $\le-\omega_+-0.03$ in its class, $o_3$ the largest number $\le\min(-\omega_+-0.03,\,o_1-0.05)$ in its class, and $o_2=o_1+o_3+S$. This is in the class of $o_2$, all $o_k\le-\omega_+-0.03$, and $\min o_k\ge-2\omega_+-6\pi-0.07$.
>
> At $s=0$, $y_k=-o_k$ satisfy $y_2=y_1+y_3-S$. If $S=-\pi$, then $t_1+t_3=T+t_2+\pi-\delta>T+t_2$, and $E(0)\ge0$ by monotonicity and convexity as before. If $S>0$, then $E(0)\le-2pS+\frac\kappa2p^2(y_2^2-y_1^2-y_3^2)+0.13p\le p(-2S+\frac\kappa2pT^2+0.13)\le0$, because $S\ge\frac\pi3$ in (2) and $S=\pi$ in (1). On $\partial\mathcal A$ the signs are those of Theorem~\ref{thm:turnback}. At $s=1$ in (2), $T+t_2-t_1-t_3=S-\Delta+\delta$. Here $\delta\le0$, since $x_0=F(T)=\min F$ and $t_1>t_3$. So $t_1+t_3\ge T+t_2$, $t_2\le t_1\le T$, and $E(1)\ge0$ as before.
> \end{proof}

*Consequences.* (i) Generic psi: **yes** for every psi in [pi/2, 3pi/2] mod 2pi, whichever way the return path turns, and for every other psi if it turns the long way (|Delta| >= pi/2), for thin rings with kappa p T^2 <= 3.9 (constant speed: lambda <= 0.3) and T >= omega_- + 2 omega_+ + 6pi + 0.1. (ii) For a short turn |Delta| < pi/2 this family gives no change of sign: the possible S are pi-psi, pi, pi+psi, pi+2psi mod 2pi, and none of them is in (0,Delta]. This case (a double strand with a hairpin) is **open**; it is the situation of rem:left. (iii) By (1), a dive or an exit needs only one arm. A short warning: the ring itself may already contain squares for psi != pi, see the item "Two arms in a round ring".

If the authors do not want the proposition, they should at least write after rem:twoarm: "For arms at an offset $\psi\ne\pi$ we state nothing."

## 7. Not checked
I did not rerun the certified computations `s2_free.py` (I read the logs) and did not audit that code. The numerical statements on the first squares in rem:twoarm are floating point, as the text says.
