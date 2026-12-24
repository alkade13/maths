# Second referee report on Part VII: rough shapes, blocks, experiments, summaries

- **Date:** 24 December 2026
- **Referee:** an AI with a clean context. I wrote none of this and am not the referee of `round7_referee.md`. **Not a human specialist. This report does not replace one.**
- **Reviewed:** `paper/manuscript.tex` at commit `7e068b3`, sha256 `12426485…9bce`; `code/round7_lab/exp3_peaks.py`, sha256 `53c61ecc…f619`; the logs `r7/f1/*.txt`. Line numbers refer to that commit.
- While I worked, the branch moved to `45c652a`. I compared the two versions of the manuscript: the theorems and passages below did not change. The new items "Constant speed" and "Fourfold and fractal shapes" under Experiments and the new file `formal/RoughShapes.lean` are **not** covered here.
- **Severity.** *False*: the printed sentence is wrong. *Gap*: a specialist would not accept the step without a further argument. *Minor*: repaired by a sentence.

## Result

I could not break Theorem `thm:lip`, Theorem `thm:peaks`, Corollary `cor:fractal` or Proposition `prop:blocks`. Both main proofs are correct, with small omissions. My numerical attacks on them failed, and squares are where the theorems say.

The problems are around the theorems:
- One passage applies theorems about the curve to blocks that are only known on its approximations (B1).
- One label promises interval arithmetic that the program does not do (B2).
- One "open question" has an easy negative answer (B3).
- Two table rows claim too much (B4, B5).

## Findings that need action

**B1 (gap). `sec:open`, item 3 (line 2000), and the paragraph after `prop:blocks` (line 1805): blocks on $\gamma_n$ are treated as packets on $\gamma$.**
`prop:blocks` gives layers of arcs $\alpha_n\subset\gamma_n$, on the *approximations*. Hypothesis (eq:packet), and those of `thm:rigid` (3) and `prop:irregular`, are about arcs of $S_n(\gamma)$, that is, of the *curve*. Item 3 joins them: "the approximations … contain blocks …. If their shape has a transverse square, or if they are homothetic and …, there are squares (Theorems `thm:lip`, `thm:peaks`)."
What one gets in this way is squares on $\gamma_n$ of size about $r_n\to0$. They collapse. This contradicts nothing: by `thm:canon` tiny squares are on the $\gamma_n$ anyway. The paragraph after `prop:blocks` has the same slip ("the layers are single turns of $\gamma$").
*Why it matters:* it hides one more missing step between the blocks and the two theorems.
*Repair:* in the list "not known" add: "that $\gamma$ itself has such layers; the proposition is about $\gamma_n$". In item 3 write "If *the curve itself* has arcs close to these layers, and …". For shortest curves one may try to prove the transfer from `prop:tight` (2) (between two gaps of the annulus that $\gamma_n$ crosses, $\gamma$ crosses too). This is not written anywhere; the sentence "a dense packet on $\gamma_n$ comes from windings of $\gamma$" is not yet such a proof.

**B2 (false label; the mathematics is right). `cor:fractal` (2) is [ii-c], and the text says "interval computation" (Table `tab:statusb`, line 148; Experiments, line 1917). `exp3_peaks.py` does not use interval arithmetic.**
The label is defined as "a certified computation in rational or interval arithmetic". The program uses numpy in double precision and adds a constant `ROUND = 1e-9`. The reason given for this constant ("at most 60 terms of size ≤ 200") is not the relevant one. The main rounding error is in the *positions* of the cell centres: up to $5.6\cdot10^{-16}$, while the padding of the cells is $3\cdot10^{-16}$. So the cells need not cover the interval. The effect on $h$ is up to $8.6\cdot10^{-10}$ for $\beta=0.6$. This is below $10^{-9}$ by luck, not by proof.
*The numbers are true.* I certified them independently in ball arithmetic (python-flint, 160 bits, terms $-20\le j<40$, both tails, adaptive subdivision, a few hundred evaluations, 0.2 s). For $\beta=0.6$, height $1.8$: floor $\le0.040$, base $>0.25$. For $\beta=0.8$, height $1.5$: floor $\le0.002$, base $>0.31$. My negative controls fail as they should (floor $0.03$ for $\beta=0.6$; base $0.26$ and $0.32$). The program also passes with `ROUND = 1e-4`, so the margin is large.
*What it checks is what the corollary needs:* $h(p)\le A$, $h>A$ from distance $f$ to a point with $h>A+d$ on both sides, $h>-d$ on $|s|\le w/2$, $h(0)=0$ strict maximum, $2f<w$, roof $0$. The bound for the oscillation in a cell and both tail bounds are right.
*Repair:* replace the two evaluations by Arb balls (Arb is already used in `exp23_controls.py`). Until then write "double precision with an error bound" and do not use the label [ii-c].

**B3 (question with an easy answer). `sec:open`, item 3: "Does every continuous fourfold symmetric shape that is not round satisfy the condition of one of these theorems?" No.**
Take $H(\theta)=\log g(\theta)=|\sin2\theta|^{1/2}$. It is not Lipschitz, so `thm:lip` does not apply. Every blow-up with $r_n/\omega_n\to0$ is constant, linear, or $c\,|s+a|^{1/2}+c'$. None has both a peak and a valley, so `thm:peaks` does not apply. The text after `cor:fractal` says itself that some shapes are not covered.
This shape is *not* a candidate for a counterexample: it is smooth off the cusps, and `thm:rigid` (3) excludes it. In fact the three theorems together give more than the paper says. If $g$ is $C^3$ off finitely many points, `thm:rigid` (3) on each interval leaves only $H'=\text{const}$ or $H'=\tan(\theta-\theta_0)$. Both are bounded there, because $g$ is bounded and positive. So $H$ is Lipschitz, and by `thm:lip` $g$ is constant. **So every piecewise $C^3$ fourfold shape, with cusps allowed, is round.**
*Repair:* ask "Is every continuous fourfold shape with homothetic packets round?", and add the remark on piecewise smooth shapes.

**B4 (overclaim). Table `tab:seven`, row "exit from such a ring: no local obstruction, only a corridor" (line 1935).**
"Such a ring" is the row before it, $wN<2R$. `cor:notrap` proves an exit only for $wN\le\frac14R$. `thm:free` cannot give more than $wN<R$: after a constant-speed part of $N$ turns the left side of (b) is at least $p^2N^2$, and the right side is less than $pR$. For $R\le wN<2R$ nothing is proved. The abstract was corrected (T5), the table was not.
*Repair:* "exit from such a ring, $wN\le\frac14R$".

**B5 (contradiction between tables). Table `tab:road`, row (O2′) (line 1552): "turns that are neither homothetic nor in a $C^2$ family; parallel turns that are not round".**
This says that homothetic turns are settled. Table `tab:seven` lists "homothetic packets of other rough shapes" as open. *Round* turns are in no open row at all, although nothing in the paper excludes them (dense packets of circles; rings below the threshold with their exits). `sec:open`, item 7, does mention them.
*Repair:* "round turns; homothetic turns of rough shape outside `thm:lip` and `thm:peaks`; turns that are neither …; parallel turns …".

## Minor findings

- **m1. Table `tab:seven`, "packets of many turns: one limit shape".** `cor:packet` gives one block of about $\sqrt M$ consecutive *layers* that agree up to $\sqrt2\,\delta r$. They need not be turns, and they can be much smaller than the disc (this was the point of T2). Write "many layers: a block of consecutive ones agree up to a small fraction of the disc". The title of the corollary, "many turns have one shape", has the same problem.
- **m2. "for example fractals"** (`tab:seven`, line 1941): write "for example the fractals of Corollary `cor:fractal`". The next text says that some rough shapes are not covered.
- **m3. "a fractal shape is worse than a smooth one"** (line 1899). Smooth shapes that are not round are excluded as well. Say "is no better than".
- **m4. Paragraph after `prop:blocks`.** (a) An admissible sequence consists of smooth curves by definition (line 631); shortest curves are polygons. Say "after rounding the corners", or state the proposition for piecewise smooth curves; the proof is the same. (b) That $\gamma$ is not LR gives arcs $\alpha_n$ for *infinitely many* $n$, by `prop:reg` ($\Lambda^+>0$ for this sequence). Say so and cite it. The rest is proved: with $\eta_n\to0$ slowly, (2) gives $L_n\to\infty$ exactly when $r_n(j_n+1)\to0$ along a subsequence. The three "not known" items are honest, but one is missing (B1).
- **m5. Experiments: "Every program has controls with a known answer (circle, ellipse, pinching polygon)".** False for `exp3_peaks.py` and `chord_lemma.py`, the two programs that are used in proofs. They have other controls (self-similarity, a refused floor, a refused maximum; a wrong coefficient). Say "every experiment".
- **m6. Experiments: "there are $92$ small squares".** The log has $92$ for a ring at $0.9$ and at $0.6$ of the distance, $56$ at $0.3$, $0$ at $0.1$, and $28$ after three turns. Name the ring that is meant. "Never below $0.0204$", "$0.2$ or more", "none after two turns" and "$90$ to $92$" agree with the logs.
- **m7. Experiments: "with prescribed actions".** At the largest scales the certified action is $0.67$ for the target $1$. The error decreases like $2^{-k}$ and $2^{-k/2}$. Say "with actions that converge to prescribed values". Some of the $150$ squares have vertices on two arms.
- **m8. "They should behave like the shorter fingers"** is a guess about Riemann maps without a computation. It is marked as such; I would delete it.
- **m9. `thm:lip`, Step 0: three small omissions.** (a) $w$ must be small in terms of $\tau$ and $\psi_0$, so that some $\varrho$ puts all four levels into $(0,\log(1+\tau))$. (b) "Almost all $(\phi,x,y)$" gives the inequality only for almost every $x$; choose the $x_j$ among these. (c) The directions of $v_0,v_2$ also move with $x$; the same $L^1$ argument applies to them.
- **m10. `thm:peaks`.** Say $r_n,\omega_n>0$. That $\omega_n\to0$, which is needed for the levels, follows from the continuity of $H$, because $h$ is not constant; say it.
- **m11 (outside my task; statement read, proof not refereed). `thm:rigid`** assumes $\psi\in C^2$, but (3), Table `tab:road` and the text speak of "$C^2$ families" of curves, for which $\psi$ is only $C^1$. Say that the direction field is $C^2$ (shape $g\in C^3$).

## What I tried, by item

**A. `thm:lip`.**
- *Stable squares.* An arc that winds twice has a subarc that is a crosscut of a small polar box around $v_k(B)$. On $\partial B$ some $|\ell(v_k)-c_k|$ is bounded below, and $f_k$ has the same sign there, so the linear homotopy has no zero. The levels need not be different: one arc can serve two vertices. Correct, also for shapes that are only continuous.
- *Determinant.* $10^5$ random slopes at $w=0$: the formula is exact to $5\cdot10^{-15}$, with the right sign. $2\cdot10^5$ random cases with $10^{-6}\le|w|\le0.1$ and slopes up to vertical: error $\le4.1\,|w|$. So $C$ does not depend on the slopes. The rows agree with finite differences.
- *Limit $x\to0$, midpoint equation, continuity.* $(a,b,t)\mapsto(\frac{a+b+t}2,\frac{a-b+t}2)$ is a submersion, so null sets do no harm. $|E|=1$ gives the comparison of $E(a+t)-E(a)$ with $E(b+t)-E(b)$. The mean over $b$ tends to $0$ by continuity in $L^1$. $C'$ does not depend on $\eta$. The essential oscillation of $E$ on short intervals is small, hence a continuous representative. $E$ stays in the arc $|\arg E|\le2\psi_0<\pi$, so the logarithm is continuous, and $H=\int\tan\psi$. Correct.
- *Steps 1–3.* Both derivative rows, the determinant $1+H'^2$, uniqueness, the recombination of the four functions, the sign change of $c_1-\mu$, the area identity, and the Fourier factor $4[\nu(2\nu+1)w^2+\nu(2\nu-1)\bar w^2]$ (computer algebra) are right.
- *Actual squares.* Spiral arms $r=g(\theta)e^{-c\theta}$ over the tent shape with slopes $\pm K$, $K=0.5,1,3,10$, and $c$ from $10^{-3}$ to $10^{-6}$: squares near the centred ones in every case ($|w|<0.05$, vertices on two to four different turns), defect $10^{-9}$ or less of the side. The same with noise of the size of a third of $c$ and slopes about $0.6$. Control: none for $g=1$, with and without noise.

**B. `thm:peaks`.** Signs at the $a_k$ and $b_k$, the boundary argument, the homotopy, nondegeneracy, the directions $(\phi'+y',\phi'-x',\phi'-y',\phi'+x')$, the levels $(\alpha',\alpha',\alpha,\alpha)$ and the scaling are right. The two extrema may be far apart: the parameters stay in one compact set while $n\to\infty$. Equal heights are available, since all small heights occur at both.
$400$ random configurations with oscillating climbers: a solution in each case, signed count exactly $1$. With floor $>$ base: no solution in $400$ of $400$.
Truncated fractal shapes, $q=5$ ($\beta=0.5,0.8$) and $q=4$ ($\beta=0.6,0.8$), nine scales: a square near the predicted place on a dense spiral packet each time, $|w|\approx2$ to $3.4\,r_n$.

**C.** (1) $1-\cos v\ge0.45$ on $[1,5]$; terms with $j<0$ are $C^1$ because $\beta<1$; $5$ is odd. Right. (2) See B2.

**D. `prop:blocks`.** Both parts verified, constants included ($\int W\le\sum|U_m|$, $\frac6{\pi^2}$, the grid count, $\eta2^{-j-1}r<\eta\sqrt{|U_m|}$).

**E. `rem:lituus`.** The identity and the formula for $\mathcal A$ are right; the primitive is $\pi\log t$. The log confirms $32$ certified squares, $8$ targets at $4$ scales. "Seems to hold" is the right strength.

## Findings T1–T5 of round 3

| finding | status |
|---|---|
| T1 (abstract, homothetic packets, list of what is left) | **resolved** in the abstract. Table `tab:road` still omits round turns (B5) |
| T2 ("must have dense packets") | **resolved** by `prop:blocks`; new slip in `sec:open` item 3 (B1); see m1 |
| T3 (Table `tab:seven`) | **resolved** as far as the four points of T3 go; new: B4, m1, m2 |
| T4 (preprints) | **resolved** |
| T5 | **resolved**, except that the exit row of `tab:seven` has the old overclaim (B4) |

## Verdicts

| item | verdict |
|---|---|
| A. `thm:lip` | **PASS WITH MINOR REPAIRS** (m9) |
| B. `thm:peaks` | **PASS WITH MINOR REPAIRS** (m10) |
| C. `cor:fractal` (1) | **PASS** |
| C. `cor:fractal` (2), statement | **PASS** (certified independently) |
| C. `exp3_peaks.py` as a certificate, label [ii-c] | **FALSE** as labelled (B2; easy repair) |
| D. `prop:blocks` | **PASS** |
| D. paragraph after it | **PASS WITH MINOR REPAIRS** (m4) and B1 |
| E. `rem:lituus` | **PASS** |
| E. Experiments | **PASS WITH MINOR REPAIRS** (m5–m8) |
| F. abstract, Part VII | **PASS** |
| F. introduction, Tables `tab:status`, `tab:statusb` | **PASS WITH MINOR REPAIRS** (B2 in `tab:statusb`) |
| F. Table `tab:road` | **PASS WITH MINOR REPAIRS** (B5) |
| F. Table `tab:seven` | **FALSE** in one row (B4), minor repairs in two (m1, m2) |
| F. `sec:lean` | **PASS** as text (I did not compile or audit the Lean files) |
| F. `sec:open`, item 3 | **GAP** (B1), and a question that is already answered (B3) |

## Not checked

The Lean files (neither compiled nor read, except names); `formal/RoughShapes.lean`; the preprints; the proofs of `thm:rigid`, `prop:tight` and `thm:canon`, which I used as stated; the reruns of Experiments 1, 4 and 5 (I read the logs only). The squares in A and B are floating point solutions, not certified. Scripts (scratch, not in the repository), in the session folder `r7/referee3`: `det.py`, `climb.py`, `cert.py`, `ctl.py`, `rnd.py`, `sq.py`, `frac2.py`, `ctrl_round.py`, `misc.py`.
