# Referee report: Part VII (draft `part7.tex`, `part7b.tex`)

- **Date:** 23 December 2026
- **Referee:** an AI with a clean context, not the author. **Not a human specialist. This report does not replace one.**
- **Reviewed:** drafts for `paper/manuscript.tex`, read against the working tree at commit `18a7a93` (`manuscript.tex` sha256 `c419b91a…`)
  - `part7.tex`, sha256 `9b14534c05ec4304319f64d2885689251081c0a41d2ee4c582b1959eca5a7419`
  - `part7b.tex`, sha256 `3ba2b420b32acfecb4c045877c920e08d7854fcbf970faaa1781f3954fe1221c`
  - `code/round7_lab/chord_lemma.py`, sha256 `ceb826b6…`
- **Severity.** *False*: the printed sentence is wrong. *Gap*: a specialist would not accept the step without a further argument. *Minor*: wrong or missing, repaired by a sentence.
- "Verified" = I redid the argument by hand. "Numerics" = my own code, not the author's (list at the end).

## Verdicts

| statement | verdict | in one line |
|---|---|---|
| (sqid), `lem:multiturn` | **PASS** | verified, all constants |
| `thm:dense` | **PASS** | all orders verified; squares computed to 50 digits |
| `prop:persist` | **GAP** (repairable) | the behaviour at infinity is described wrongly (G1); the idea and the shear argument are right |
| `cor:starfalse` | **PASS**, given G1 | add $\lvert\gamma_n\rvert=0$ |
| `thm:phase` (1) | **PASS WITH MINOR REPAIRS** | arithmetic of $q$ right, interval is hit; one inequality needs $\varepsilon\le\frac12$ |
| `thm:phase` (2) | **PASS WITH MINOR REPAIRS** | the case of a very short arm is missing |
| `lem:chords` | **PASS WITH MINOR REPAIRS** | as printed the sign is wrong if $v_0v_1$ is the *inner* side |
| `thm:free` | **PASS WITH MINOR REPAIRS** | same missing case as `thm:phase` (2) |
| `cor:notrap` | **PASS** | both parts verified |
| `prop:corridor` | **GAP** (one-line repair) | for even $N$ the blocking curve does not reach depth $N$ (G2) |
| `prop:grid` | **PASS** | say that the $U_m$ are nonempty |
| `cor:packet` (1), (3) | **PASS** | |
| `cor:packet` (2) | **PASS WITH MINOR REPAIRS** | false for the literal definition of $U_m$ |
| remarks on components, needles | **PASS** | |
| `prop:few` | **PASS WITH MINOR REPAIRS** | the local use of `thm:W` is legitimate |
| `thm:jump` | **PASS** | but a sentence after it is **FALSE** (X1) |
| `prop:tight` | **PASS WITH MINOR REPAIRS** | $\gamma_n$ is even simple |
| `thm:lip` | **GAP** (repair the hypothesis) | the proof needs one $n$ for four leaves, the hypothesis does not give it (G3) |
| `prop:flat`, example function | **PASS**, conditional on the preprint GL3 | must carry the label III |
| `thm:nonround` | **PASS** | |
| `cor:homothetic` | **PASS** | |
| `rem:parallel` | formula right, conclusion **FALSE** as worded | (X3) |

Connecting text: two more false or unsupported sentences (X2, m15), some overclaims.

## Gaps

**G1. `prop:persist`, Step 3, "These are exact Lagrangian planes, linear and transverse to each other at infinity … images under Hamiltonian isotopies with compact support."**
Both claims are false. $\hat\ell_0\times\hat\ell_2$ is not linear outside a compact set: it is curved on (compact) × (line) and on (line) × (compact), and both sets are unbounded. $c_{n,0}\times c_{n,2}$ differs from it on the same unbounded sets, and the isotopy $\psi_0\times\psi_2$ has compact support in each factor but not in $\mathbb C^2$. "So $HF$ has rank 1" is drawn from this. Also $\Lambda_n$ and $\Lambda$ coincide near infinity, so $HF(\Lambda_n,\Lambda)$ is not defined before one says how to perturb there. If one cuts off at a large radius to get compact support, the planes are no longer products, and Künneth does not apply as quoted.
*Repair (I believe this is complete, but a Floer specialist should read it).*
(i) $R$ is complex linear, so use $J_0$ throughout. Fix $n$. The lines are smooth and straight outside compact sets, so all product planes, and all members of the product isotopy, have bounded geometry.
(ii) As the linear problem is invertible and the $c_{n,k}$ are at bounded distance from the tangents, $|z-z'|\ge c|z|-C_n$ for $z$ on any plane of the first family and $z'$ on any plane of the second. So all intersections stay in one ball. By the monotonicity lemma strips of bounded energy stay in a larger ball. The generators $h_0(z_0)+h_2(z_2)$ are bounded with bounded derivatives. So $HF$, continuation and products are defined, and the rank is 1.
(iii) For $HF(\Lambda_n,\Lambda)$ perturb each factor near infinity by the same small quadratic function. Everything is then split and Künneth holds. Use the unit classes in both directions.
(iv) Normalise the primitive on each line to be $0$ at both ends; this is what area $0$ is for. The shear argument then bounds the level of *each* unit by $2C'\varepsilon_n$. This is what gives $|l_n-l|\to0$. The word "spectral norm" alone hides the normalisation.
*Checked and correct:* $R$ and its symplecticity; $(z_1,z_3)=R(z_0,z_2)$ iff positive square; the action of an intersection point is $g_0+g_2-g_1-g_3$; near-solutions are globally within $C\varepsilon_n$ of $Q$; embeddedness of $c_{n,k}$; Step 1 (nearest point on $\kappa$, convergence of areas, the unknown constants cancel in the alternating sum); the vertex found lies on the part of $c_{n,k}$ that belongs to $\gamma_n$; the shear moves $c$ off the axis over $[-a,a]$ and the levels left are values of $u$.

**G2. `prop:corridor`: the curve of fourth vertices does not start at depth $\le N$.**
For $j=D$ it is at depth $2D+\frac14+pD^2/R+O(w/R)$. For even $N$, $D=N/2$, this is $N+\frac14+pD^2/R>N$. The best possible start ($t_1=0$) is still $N+pD^2/R$. Computed: $N=40$, $wN/R=1.5$: depths $40.64$ to $59.65$, claimed "$\le40$". So an arc can pass from one strip to the next in the depths $N\le y\le N+\frac14+pD^2/R$, and the conclusion does not follow. Adding the family with $D-1$ does not close the hole, as a thin channel remains between the two curves.
*Repair:* $D=\lfloor\frac{N-1}2\rfloor$. Then the curve runs from $2D+\frac14+pD^2/R\le N$ to $\ge N+D-1$. This uses $pD^2/R\le\frac{wN}{4R}\le\frac12+\varepsilon$, that is, `thm:phase` (1) for the square-free ring; say so. The rest of the proof (formula for $y_3$, $y-t$, uniqueness) is right.

**G3. `thm:lip`: quantifiers.**
The hypothesis is "for all $\lambda$ and all $h$, for infinitely many $n$, …": the set of $n$ may depend on $\lambda$. Step 2 needs *one* $n$ for which $S_n(\gamma)$ has arcs near four different leaves. The hypothesis allows that $S_n(\gamma)$ has an arc near one leaf $\lambda_n$ only, with $(\lambda_n)$ dense. Then there is no contradiction: for $\log g=0.02\cos4\theta$ a one-turn arc $\log r=\log g(\theta)-h\theta/2\pi$ has no square near the centred ones for $h=10^{-2},10^{-3},10^{-4}$ (the defect is $\approx0.5h$ for every position). So the proof does not work under the hypothesis as stated. I have no counterexample to the statement; one would need a square-free Jordan curve.
*Repair:* "for every finite set $\Lambda\subset[1,1+\tau]$ and every $h>0$ there are infinitely many $n$ such that $S_n(\gamma)$ contains such an arc for every $\lambda\in\Lambda$".
**The same defect is in the paper**, Theorem `thm:rigid` (3) ("for every compact piece $\ell$ … for infinitely many $n$"); its proof also uses four leaves for one $n$. Same repair.

## False sentences in the connecting text

**X1. After `thm:jump`: "Curves with coils of partial area $0<\sup|S_k|<\frac12\min(a^*,\pi-a^*)$ are not LR and are covered."**
Two errors. (a) If $s$ is in a coil with $S=-\sigma$ and $t$ in a coil with $S=+\sigma$ (or $S_k$ takes both signs in one coil), then $f(t)-f(s)\approx2\sigma$, so $J(t_0)=2\sigma$, and the theorem needs $\sigma<\frac14\min(\dots)$. (b) Not LR needs $\limsup_k\sup_v|S_k(v)|>0$, not $\sup>0$.
*Repair:* "with $0<\limsup_k\sup|S_k|<\frac14\min(\dots)$, or $<\frac12\min(\dots)$ if all $S_k$ have the same sign".

**X2. After `cor:starfalse`: "tiny squares of large action need turns whose law $F(t)$ is far from affine, over many turns."**
True for a square with all vertices on one arm (from $|F'|s=\pm\sum\pm g$). As a general statement it contradicts Proposition `prop:pos` of the paper: there the coil has $F=1+\kappa^{2^t}$, affine up to exponentially small terms, and the tiny square has action $a>0$ because the curve makes an excursion into the core.
*Repair:* add "on a single arm".

**X3. `rem:parallel`: "So for constant speed there are again squares between neighbouring turns, near the places where $k^2$ is extremal, unless $\Gamma$ is a circle."**
The formula $|D|=h^4(\frac1{24}|\partial_u(k^2)|+o(1))$ is right for closed parallel turns (numerics: $0.067003$ against $0.066818$ at $h=10^{-3}$, error $O(h)$). But "speed" in this subsection is $\tau'(\theta)$ for an arbitrary $C^2$ coordinate $\theta$. For an arm with slope $\sigma(s)=\tau'(\theta)\theta_s$ against the parallel curves there is a second term of the same order:
$$D=\mp h^4\,\partial_s\Bigl(\frac{k^2}{24}-\frac{\sigma^2}{2h^2}\Bigr)+o(h^4).$$
Numerics confirm it ($0.0621$ against $0.0668-0.0049$). So the zeros are at extrema of $\frac{k^2}{24}-\frac{\sigma^2}{2h^2}$, not of $k^2$. If $\theta$ is chosen with $\sigma^2/h^2=C+\frac{k^2}{12}$, the main term vanishes identically: for the ellipse with axes $1.05,1$ and $C=-0.0547$ I get $D/h^4\approx10^{-5}$ to $10^{-6}$ at $h=10^{-3}$, against $10^{-2}$ for closed turns. Then the remark gives no square.
*Repair:* say "for constant speed with respect to arc length". Also: (a) $\partial_uk^2$ needs $\Gamma\in C^3$, the standing assumption is $C^2$; (b) $|\nabla F|=1$ is needed on $U$, not only on $\Gamma$. If $|\nabla F|$ is constant on $\Gamma$ but not on nearby leaves, neither the theorem (for $\Gamma$) nor the remark applies; the theorem may apply to a nearby leaf. Otherwise the remark is honest about what is not proved.

## Minor findings

- **m1. `prop:persist`, statement.** $\mathcal A(Q)$ is not defined for $\gamma$: the paper defines it for piecewise smooth curves, and "let $f$ be a primitive" presupposes LR, which fails in the one application. Define $f(t)-f(s)$ modulo $\pi$ between accessible points by the area formula of `lem:prim` (this is what Step 1 uses), and by $\int\lambda$ on the $C^1$ arcs. Assume $|\gamma_n|=0$, as in the present versions of `thm:canon` and (⋆); otherwise the period of $f_n$ need not be $\pi$. Smooth $\hat\ell_k$; containing the arc of $\gamma$ is not needed.
- **m2. `cor:starfalse`, `thm:jump`.** Add $|\gamma_n|=0$.
- **m3. Text after `cor:starfalse`.** "This version is not weaker than the conjecture: if the conjecture is true, it is empty." The reason given proves the other direction. "Not weaker" is Corollary `cor:star`; "empty if the conjecture is true" says that it is not *stronger*. Write "is equivalent to the conjecture". The claim itself is right.
- **m4. `thm:phase` (1).** $\lfloor\sqrt{R/2p}\rfloor\le\frac N2(1-\frac\varepsilon5)$ fails for $\varepsilon=1$ ($0.816>0.8$). Say "we may assume $\varepsilon\le\frac12$". Say why $M-C\sqrt N\ge1$: $\frac Rp=\frac{NR}w\ge\frac N\eta$, so $M\gtrsim\sqrt{N/2\eta}$.
- **m5. `thm:phase` (2) and `thm:free`: $a=b=0$.** "$a=b=0$ gives $u=0$" uses that $p/R$ is small. This follows from $w\le\eta R$ only if the arm has, say, $\ge\frac14$ turn. For $N$ or $T<\frac14$ the ratio $p/R\le\eta/T$ can be large. Add: then $\rho''\le0$ makes the arc locally convex, its total turning is $\le\frac\pi2+C\eta<\pi$, and an arc through the four vertices of a square turns by at least $\pi$.
- **m6. `lem:chords`.** State that $v_0v_1$ is the outer side, $u\approx\frac s2(1-i)$. For $u\approx-\frac s2(1-i)$ the hypotheses hold and the left side changes sign. In `thm:free` the numbering with $k>0$ gives the outer side; say so. The script and my numerics confirm the expansion and the error term.
- **m7. `cor:packet`.** With $U_m=\{W\ge m\}$ taken literally ($W$ is defined off the curve), $\partial U_1$ contains all inner turns, and the key step of (2), "in $\partial U_m$ for exactly one $m$", is false. Define $U_m$ as the interior of the closure of $\{W\ge m\}$. Let the $M$ sets be nonempty (also in `prop:grid`). In (2) say that only the part of $c$ in the disc is used; $c$ itself need not be in it.
- **m8. Text before `prop:few`.** "It settles the first of the cases left in (O2): *the shape cannot keep changing if the number of turns per scale is unbounded*" is an overclaim. The corollary gives one block of $\sim\sqrt M$ consecutive levels out of $M$; between blocks the shape may change up to $2n\sim\sqrt M$ times, and, as the text itself says, $\partial U_m$ need not be a turn. "A bounded number of turns per scale carries no area" is correct, by `prop:few`, and this is what closes the first case of (O2′).
- **m9. `prop:few`, last claim.** $M_k(x_0)$ depends on $r_0$. State "for every $r_0$". For the contrapositive note that $M_k\le\frac12$ for small $k$ once $r_0$ is small, so a finite number of infinite $M_k$ does no harm.
- **m10. `prop:tight` (1).** The segments at different $x_i$ may cross. Shorten them first, so that they are disjoint; then choose $n$. "Weakly simple" can be "simple": the lift is a geodesic line, hence injective, and is the axis of the deck group. No embedding step is needed.
- **m11. `thm:lip`, Step 2.** "Infinitely many intervals of this kind": the fourth arc depends on $\lambda$, so its end could follow the interval if $\lambda$ changes with it. Use one $\lambda$: $c_3$ has period $\frac\pi2$, so there are at least $4$ up- and $4$ down-crossings of the same $\lambda$, and each of the four arc ends spoils at most one.
- **m12. `prop:flat`.** Depends on the unpublished GL3. The draft has no labels at all; the paper promises one for every statement. My reading: `prop:flat` III; `prop:persist`, `cor:starfalse`, `thm:jump` IIs, and `prop:persist` uses *more* symplectic input than (P1)–(P4) (Floer theory of non-compact planes, products, Künneth), so the description of IIs and Table 1 must be extended.
- **m13. `prop:tight`, text.** "The limit has bounded curvature" should be "finite total curvature".
- **m14. `part7b`, introduction.** "Two turns are enough": the theorem asks for three ($6\pi$), the proof uses a little more than two. "For every other regular shape a constant speed forces squares": not for parallel turns, which the theorem excludes and the remark does not settle.
- **m15. After `thm:jump`.** "with a sharp constant": sharpness is not shown. Write "with a better constant".

## Contradictions with the present paper that must be edited

`thm:nonround` contradicts no theorem. `thm:rigid`: its exceptions among closed leaves are circles, where $|\nabla F|$ is constant. `thm:gapext` (3): one gap extremum need not give a square; here $D$ changes sign because $|\nabla F|$ is periodic. `thm:fourfold`: a slower middle part is not needed for regular $C^2$ rings. Statements that are now out of date:
1. line 1335 ("What remains is one missing lemma (⋆)"), line 1533 (⋆ "open"), item 3 of the open problems (line 1593): (⋆) is false for general curves.
2. line 1484, "Two cases are not covered: arms that cross the ring at constant speed": covered for $C^2$ turns with nonconstant $|\nabla F|$.
3. line 1528, row (O2′), "passage of a non-round square-swept ring at constant speed", and item 5 of the open problems (line 1595), first question: answered (no) for $C^2$ families that are not parallel. Parallel families, irregular speed and non-$C^2$ shapes stay open.
4. row (O2′), "boundedly many turns per scale with changing shape": closed by `prop:few`, if "turns per scale" is read as $M_k$.

## What I verified, by statement

- **`lem:multiturn`:** $|W|\le\eta X/\sqrt2$, $|w|\le0.8\eta$, $|B_k|\le\eta/6$, $|\sum\pm B_k|\le\eta^2/\pi$, face signs, reconstruction of the square.
- **`thm:dense`:** $\sum\pm e_k=-(K+\frac12)$, $\sum\pm e_k^2=-2M^2+O(MK)$. Relative errors: $M/J$ (cross term), $M^3/(KJ^2)$, $K/J$, $1/K$ (terms with $\beta$, $L$), all $\to0$. Limit of the action and the sign and size of the transversality sum are right. Numerics for seven pairs $(\alpha,R)$, up to $K=5.7\cdot10^9$, $M=10^{11}$: square to $10^{-53}$, action $0.9979$ for $\alpha=\frac14$, $R=0.005$, target $1$; the formula for $\mathcal A$ agrees in all digits.
- **`thm:phase`:** $q$; the bound $8pw^2/R$ (I get $6.7$); density of the values of $q$; $q\le\frac12N^2+Ns$ also for $t_1+t_3>N$. Enumeration of all index classes: no square for $wN/R\le1.9$; squares from $2.0$ ($N=16$) and $2.2$ ($N=24$); no small squares. The "simple meaning" is right ($\frac14p^2N^2=\frac14\cdot2pR$ at $wN=2R$).
- **`thm:free`:** bound of the right side of (defect) in both cases; $|a|\ne|b|$: main term $\ge\frac\kappa2p^2A$, errors $O(p^3A^2/R)$ also for $A\sim T$; $|a|=|b|$: the intervals are disjoint and ordered, $\frac1{12}s'^2\to\frac{\pi^2}3\sigma_0^2$; all cyclic positions and $a$ or $b=0$ are covered. The small-square part uses only $\rho$ concave, $\kappa p^2\le F''\le3p^2$, $w\le\eta R$, so its use in `thm:phase` (2) without (b) is legitimate. $25$ random laws ($T\le17$) and $5$ arms of `cor:notrap`: no square.
- **`cor:notrap`:** $F'^2-4p^2F\ge0$; (b) holds with $c=1$; signs of $E$. Numerics: small squares $n=(0,1,3,2)$ at the transition for $p=0.003,0.01,0.03$.
- **`prop:grid`, `cor:packet`, needles:** counts and areas.
- **`prop:few`:** the averaging argument localises, for $p$ inside and outside; $\frac1{2\pi}(4\pi+2\pi M_k+\pi)+\frac12=M_k+3$.
- **`thm:jump`:** the bound $2J$; every other sentence about it except X1 and m15.
- **`prop:tight`:** planar simply connected flat surfaces are CAT(0); preimages of discs are locally convex also at reflex corners (a corner on the geodesic lies in the closed disc); crossing argument; (2).
- **`thm:lip`:** Lipschitz constants, spectral radius $0.809$; area identity; every small $(\phi,w)$ lies in a family; the Fourier factor (numerics for $\nu=-2,\dots,3$). Numerics: for a tent function with slope $\frac12$ the iteration converges, and $c_3$ is not constant for the two nonconstant $g$ tried.
- **`prop:flat`:** proof; the example function is increasing and subadditive ($12xy(x+y-1)\le0$ for the cubic) with slope $0$ at $\frac12$, and $\ell(x)+\ell(1-x)\ge1$, so it does not conflict with the duality stated in GL1.
- **`thm:nonround`:** exactly one zero $x(t)$, $x\asymp c$, continuity; the formula for $D$; $D^2F(u,\nabla F)=\frac12\partial_u|\nabla F|^2$; second bracket $O(\varepsilon ch+ch^2)=o(h^2)$; all $o(1)$ depend only on the $C^2$ modulus of $F,\theta$ on $U$; points of the next turn have parameters $\le\alpha+4\pi+O(\varepsilon)$, inside $[\alpha,\omega]$; the lift of $\theta$ is unambiguous as $h=O(\varepsilon)$. Numerics for $1+0.1\cos4\theta$, $e^{0.02\cos4\theta}$, an ellipse and an off-centre circle: $|D/h^2-\partial_u|\nabla F||\to0$ linearly in $c$; squares found with residual $10^{-29}$ and side $\approx$ the gap.
- **`cor:homothetic`:** $|\nabla F|=1/p$; the argument for constant $p$ is complete; scaling.

## Not checked

- The repair of G1 is a sketch from standard facts; I did not write out the Floer theory. No specialist has seen it.
- GL3 and GL1 were used as quoted; I did not verify them.
- Second half of X3's remark ("a slowly varying speed … can destroy it"): only a scaling argument.
- The new Lean files in `formal/` were not reviewed.
- Uniformity in the enumerations rests on grids of $24$ to $60$ points per class; it supports, and does not prove, absence of squares.

Scripts (scratch, not in the repository): `enum_.py`, `t_phase.py`, `t_free.py`, `t_free2.py`, `t_dense.py`, `t_chord.py`, `t_corr.py`, `t_lip.py`, `t_oneturn.py`, `t_ell.py`, `t_nonround.py`, `t_parallel.py`, `t_par2.py` in the session folder `r7/referee2`.

---

# Second round

- **Date:** 23 December 2026. Same referee (an AI, not a human specialist), same rules.
- **Reviewed:** `part7_v2.tex` (part7 and part7b combined), sha256 `051cd6caaae06023a22dd261b82985b4df995345205d2974ed428eff5c4f66e6`; Theorem `thm:rigid` (3) in the working tree of `paper/manuscript.tex`; the statements in `formal/ManyTurns.lean`, `Packets.lean`, `BoundedJump.lean`.
- I read the Lean statements and definitions. I did **not** compile them: no toolchain was available to me.

## Result

`prop:persist` now has a complete proof and I could not break it. One gap is left: the new counting argument in `thm:lip`, Step 2, uses a false claim (N1). The repair is one word in the hypothesis. The rest is minor.

## Status of the findings of round 1

| finding | status | remark |
|---|---|---|
| G1 `prop:persist`, infinity | **resolved** | new proof, see below |
| G2 `prop:corridor` | **resolved** | $D=\lfloor\frac{N-1}2\rfloor$: start $\le N-1+\frac14+0.6+O(w/R)\le N$, end $\ge N+D-1$ |
| G3 `thm:lip`, quantifiers | **resolved** | but see N1 |
| G3 for `thm:rigid` (3) | **resolved** | the proof is right as printed: one $n$ for the four pieces, which are disjoint for small $\eta$; boxes with $\delta=O(a^2)+\eta$ |
| X1 coils after `thm:jump` | **resolved** | $f(t)-f(s)\in[-(q+q'),q+q']+o(1)$ |
| X2 "far from affine" | **resolved** | |
| X3 `rem:parallel` | **resolved** | formula agrees with my computation; see N6 |
| m1 definition of $\mathcal A(Q)$, $\lvert\gamma_n\rvert=0$ | **resolved** | independent of $\sigma$ and additive, modulo $\pi$ |
| m2 | **resolved** | |
| m3 "equivalent" | **resolved** | |
| m4 `thm:phase` (1) | **partly** | $\varepsilon\le\frac12$ added. Still missing: why $M-C\sqrt N\ge1$. "$M$ is large" is not enough; one needs $M\gtrsim\sqrt{N/2\eta}$, from $\frac Rp\ge\frac N\eta$ |
| m5 short arms | **resolved** | |
| m6 `lem:chords` | **resolved** | |
| m7 $U_m$ | **resolved** | "nonempty" is in `prop:grid` only; repeat it in `cor:packet` |
| m8 overclaim on packets | **resolved** | |
| m9 `prop:few` | **partly** | quantifier right; one clause is missing: if $M_k<4^k/k^2$ for all large $k$ and one $r_0$, make $r_0$ smaller, then $M_k\le\frac12$ for the finitely many other $k$ |
| m10 `prop:tight` | **resolved** | |
| m11 `thm:lip`, choice of the interval | **not resolved** | N1 |
| m12 labels | **partly** | N2, N3 |
| m13, m14, m15 | **resolved** | |
| outdated passages of the paper | **not resolved** | N4 |

## `prop:persist`, new proof: what I tried

- **Maximum principle.** Outside a ball both planes are linear Lagrangian planes through the origin, so $\lambda=0$ on them, and the normal derivative of $|\zeta|^2$ along a holomorphic strip vanishes on the boundary. Hopf's lemma excludes maxima outside the ball, also on the boundary. The ends of a strip are intersection points, which are in the ball because $T\cap T'=0$. The moving boundaries in (H) move only in a compact set. Correct.
- **Rank and level.** Compactly supported isotopies of $T$ and $T'$ keep the rank $1$. $l$ depends only on the two submanifolds, since the primitives are fixed by the value $0$ near infinity (the complement of a compact set in a plane has one unbounded end). $l(T,T')=0$.
- **Claim in Step 4.** $\Psi DL=DL$ holds with primitives; $\Psi D\Psi^{-1}$ is generated by $h_t\circ\Psi^{-1}$, with the same maximum; two uses of (H) give $2\int\max|h_t|$. Correct. No bound for $\Psi$ is needed, which is the point.
- **Cut-offs.** Let $\Psi_0$ be cut off at $|\zeta_2|\le\varrho$ and the shear at a radius $\gg\varrho$. The support of $\Psi_0$ is in $S_0\times\{|\zeta_2|\le\varrho\}$. A point of $T_0\times T_2$ with $|\zeta_2|$ below the second radius is sheared exactly, and lands at $y=9\delta$ over $|x|\le Ca$ or stays outside $|x|\le Ca$; the others keep $|\zeta_2|>\varrho$. So $D(L)$ misses the support. For the second factor: where $\Psi_0$ is partly cut off, $|\zeta_2|\approx\varrho$ is far from $S_2$ and stays so. On the side of $L'$ the same after conjugation with $\mathcal R$; the claim does not involve the other plane. The radii must be chosen after $n$, as $\max$ of the Hamiltonian of $\psi_k$ is not bounded in $n$; the displacement is then bounded, and all intersections are in a ball where the planes are products. Correct.
- **Existence of $\psi_k$, area, embeddedness.** Two arcs in a rectangle with the same ends and zero area between them are related by a Hamiltonian diffeomorphism supported in it. The correction needs area $O(a\delta)$ and the strip offers $\sim(C-1)a\delta$ on each side. $\gamma_n$ between $p^-$ and $p^+$ stays in $|y|\le\delta$, $|x|\le a+o(1)$, the line is at $y=-2\delta$ there. Correct.
- **Step 5.** On the product region the primitive of $L_n$ is $g_0+g_2$ without a constant (go to infinity over $|x_0|,|x_2|>Ca$, where $\lambda=0$); $\mathcal R$ preserves $\lambda$. $\mathcal A(Q_n)=-l+\sum_k\pm[f_n(p_{n,k}^-)-\frac12v_k\times(p^-_{n,k}-v_k)]+O(\delta)$, and the same on $\gamma$. The unknown constant of $f_n$ cancels. $C_1,C_2,C_3$ do not depend on $n$ or $a$, so the diagonal sequence works. The case "all $z_k$ equal" is excluded because the solution is near $Q$.
- **Reduction to smooth $\gamma_n$.** Correct in the form: for every $\epsilon$ there is $\epsilon'$ such that every *smooth* curve of area $\pi$ within $\epsilon'$ of $\gamma$ has a square within $\epsilon$ of $Q$ with action within $\epsilon$; then take limits for fixed $n$. Say it like this; "passing to limits at the end" is short.
- Cosmetic: $c_{n,k}$ equals $T_k$ for $|x|\ge Ca$, not $|x|\ge2a$, after the area correction.

It rests on standard Floer theory for exact planes that are fixed near infinity. A specialist should still read it.

## New findings

**N1 (gap). `thm:lip`, Step 2: "Each of their four pairs of ends is near a vertex for $\phi$ in at most one of the intervals."**
This needs that $\phi\mapsto\arg v_k(\phi)$ is injective. With the constant $\frac12$ it is not. For $\log g$ the tent function with slopes $\pm\frac12$ and $(c_0,c_1,c_2)=(0.00024,0.00901,-0.00712)$ I find $\min\frac{d}{d\phi}\arg v_0=-0.64$ and the same for $v_2$, near the kinks. There are also cases where two different $\phi$ in one period have the same $\arg v_0$ *and* the same $c_3$. (Linear reason: with secant slopes $s_2=\frac12$, $s_1=-\frac13$ of $\log g$ at $v_2$, $v_1$ the square can move with $v_0$ fixed and all three levels kept.) So one pair of ends can spoil two intervals, the up- and the down-crossing of one period, and four pairs can spoil all eight. My suggestion m11 in round 1 has the same mistake.
*Repair:* let the arcs wind **twice** around the curve (or let $\theta$ grow by $2\pi+\delta_0$ with a fixed $\delta_0>0$). Then every direction is passed at a fixed distance from the ends, any one interval works, and the count can be deleted. For dense packets of arms this costs nothing. Everything else in the proof stands.

**N2 (minor). `prop:flat` has no label.** It depends on the preprint GL3 and must carry [iii].

**N3 (minor, honesty of labels).** [ii-s] is defined in the paper as "the proof uses the action bound of Theorem `thm:action`". `prop:persist` does not use it. It uses filtered Floer cohomology of exact planes in $\mathbb C^2$ with (S) and (H), for which only "remark (5)" is cited, a remark about compact monotone tori. Extend the definition of [ii-s], give a reference for exact Lagrangians that are linear at infinity or say that the closed-case proof applies because of the maximum principle, and add the statements of Part VII to the table of labels, which has no row for them.

**N4 (minor, but visible). The rest of the paper still contradicts Part VII.** Unchanged: "What remains is one missing lemma, (⋆)"; the rows "quiet approximation (⋆): open" and (O2′) "passage … at constant speed: open"; "Two cases are not covered" after `thm:fourfold`; items 3 and 5 of the open problems.

**N5 (minor).** `cor:packet` [i]: in Lean the function $W$ is abstract. That a winding function takes two consecutive values near each point of $c\setminus\alpha$, and that $\tilde\alpha$ has dense complement, are hypotheses. Both are standard, but the label should say so.

**N6 (minor).** `rem:parallel`: "it disappears for a suitable choice of $\sigma$" is known for the main term only. Write "its main term disappears".

## Labels against Lean

| statement | Lean | verdict |
|---|---|---|
| `lem:multiturn` [i] | `many_turn_square`: same hypotheses, weak inequalities, no monotonicity; `BrouwerBox 5` | honest |
| `thm:phase` (1) [i] | `phase_square'`: $\exists\eta>0$ for all $R,p,N$; `BrouwerBox 5` | honest |
| `thm:phase` (2) [ii-c], centred [i] | `no_centred_square`: $w\le\frac R{20}$, $w\le\frac{\varepsilon R}4$; small squares are not claimed | honest |
| `thm:free` [ii-c], centred [i] | `no_centred_square_convex` | honest |
| `prop:grid` [i] | `grid_stabilisation_hausdorff` | honest |
| `cor:packet` (1), (2) [i] | `packet_short_gaps`, $c_0=\frac1{19}$ | honest with N5 |
| `thm:jump` [ii-s], "in Lean from …" | `bounded_jump` (hypothesis `ActionBound`), `bounded_jump_canonical` (hypothesis `HasAction`, the content of `thm:canon`) | honest; that curves $\gamma_n$ come from maps of the disc is `lem:approx`, on paper |
| `thm:dense`, `prop:corridor`, `thm:nonround`, `cor:homothetic`, `prop:tight` [ii] | none | honest |
| `lem:chords`, `cor:notrap` [ii-c] | computer algebra | honest; it is an exact symbolic expansion, not interval arithmetic |
| `prop:few`, `cor:starfalse` [ii-s] | none | honest; the first claim of `prop:few` is even [ii] |
| `prop:persist` [ii-s] | none | see N3 |
| `thm:lip` [ii] | none | not before N1 is repaired |
| `prop:flat` | none | label missing (N2) |

## Final verdicts

| statement | verdict |
|---|---|
| `lem:multiturn`, `thm:dense`, `lem:chords`, `thm:free`, `cor:notrap`, `prop:corridor` | **PASS** |
| `thm:nonround`, `cor:homothetic`, `prop:grid`, `thm:jump`, `prop:tight` | **PASS** |
| `prop:persist`, `cor:starfalse` | **PASS** (N3: label and reference) |
| `thm:phase` | **PASS WITH MINOR REPAIRS** (m4, one clause) |
| `cor:packet`, `prop:few`, `rem:parallel` | **PASS WITH MINOR REPAIRS** (N5, m9, N6) |
| `thm:lip` | **GAP** (N1; repair: arcs that wind twice) |
| `prop:flat` | **PASS**, conditional on GL3; label missing |
| `thm:rigid` (3) in the paper | **PASS** as now printed |

Not checked: compilation of the Lean files; the preprints; the Taylor expansion of `rem:parallel` as a proof (numerics only). Scripts of this round: `t_inj.py` (its second part did not finish; only the monotonicity table was used), `t_inj2.py`.

---

# Third round

- **Date:** 23 December 2026. Same referee (an AI, not a human specialist), same rules.
- **Reviewed:** `paper/manuscript.tex` at commit `9c9ee2e`, sha256 `147bab4f75c6b853bc64762339d8b144c9e08228f97a158f41d40be646bb4150`: `thm:lip` as a new proof, the passages outside Part VII, and `formal/NonRoundRing.lean` against `cor:homothetic`. Lean files read, not compiled.

## Result

`thm:lip` is correct in the stronger form. N1 is repaired. `cor:homothetic` matches its Lean statement. The *theorems* are in order. The *summaries* are not: the abstract claims more than is proved (T1, T2), and Table `tab:seven` contradicts `cor:homothetic` (T3).

## `thm:lip`: PASS

- **Step 1.** The two equations and their signs are right. For $K<1$: $\log|1+z|=\operatorname{Re}z+O(|z|^2)$ and $\arg(1+z)=\operatorname{Im}z+O(|z|^2)$, with errors of Lipschitz constant $O(|z|)$; composed with $H$ this gives a contraction with constant $K+O(|w|)$ in the maximum norm. For $H\in C^1$: the determinant is $1+H'(\phi)^2+o(1)\ge\frac12$, uniformly in $\phi$, and $w=0$ solves the case $a=b=0$ by the symmetry of $H$. So the solution is unique in a ball that does not depend on $\phi$. Steep slopes do no harm.
  Numerically (own code): exactly one solution, degree $1$, for the tent function with $K=0.5$ and $0.95$, a random piecewise linear $H$ with $K=0.95$, and a smooth $H$ with $\max|H'|>4$ (150 random cases each).
- **Step 2.** The recombination of the four functions is linear with determinant $\pm1$. In $w$ the degree is $1$, $\varrho$ enters monotonically, and $c_1-\mu$ changes sign over $[\phi_1,\phi_2]$; the degree is $\pm1$. All four levels are values of the family, so they are in $(0,\log(1+\tau))$. An arc that winds twice passes every direction at angular distance $\ge\pi-\delta$ from its ends. The subarc is a crosscut of the box, and a linear homotopy on the boundary of the parameter box carries the degree over. Correct, no counting left.
- **Step 3.** Every small $(\phi,w)$ occurs: take $2a=A_0-A_2$, $2b=A_1-A_3$ and use uniqueness. For $K<1$ the family is Lipschitz in $\phi$ (contraction whose right side is Lipschitz in $\phi$), for $C^1$ it is $C^1$. So $\int v_k\times dv_k=\int r_k^2\,d\theta_k=e^{2c_k}\int g^2$, also if $\theta_k$ is not monotone, since it has degree $1$. The Fourier factor is right; at real $w$ its second-order term is $16\nu^2w^2$.
- **The $45^\circ$ remark** is right, but write "can fail" for "fails": for the tent function Step 1 holds with any $K$. It does fail for a kink with slopes $3.6$ and $-1.2$ (several small solutions, total degree $1$).

## Earlier findings

| finding | status |
|---|---|
| N1 / m11, m4, m9, m12 | **resolved** |
| N2 (label of `prop:flat`), N5, N6 | **resolved** |
| N3 ([ii-s], reference, table) | **resolved**, except one sentence in Section `sec:open` (T5) |
| N4 (passages outside Part VII) | **partly**: `eq:star`, `cor:star`, the text after `thm:fourfold`, Table `tab:road`, items 3, 4 and 7 of `sec:open` no longer say what Part VII refutes; new contradictions T1–T4 |

## New findings

**T1 (serious for the abstract). (xxii) and the last sentence of the Part VII paragraph.**
(a) "if this shape is fourfold symmetric and $C^1$, or Lipschitz with angles below $45^\circ$, it is round". `thm:lip` needs a *homothetic* packet: arcs near $r=\lambda g$ for all $\lambda$ in a fixed interval $[1,1+\tau]$. The packets of `cor:packet` are layers that are close to each other, and nothing is known about how they are arranged. So this is not proved for the packets in the sentence before.
(b) "What is left are packets whose shape is a rough curve." This contradicts Table `tab:road` and `sec:open`: linkage (O1′), thin rings with parallel turns that are not round, and round turns below the threshold are also left. Round packets are not excluded by anything in the paper.
*Repair:* "homothetic packets of a fourfold symmetric shape that is …are round"; delete or complete the list of what is left.

**T2 (gap in the connecting text). "A square-free curve must have dense packets of turns of one shape at infinitely many scales"** (abstract; the same in `sec:open`, item 3, and "The arcs in a counterexample are dense packets" after `prop:few`).
This does not follow from `prop:few` and `cor:packet`. $M_k$ is a supremum over *points*. Take a rectifiable curve with a double logarithmic spiral of fixed ratio and $4^k$ turns in a disc of radius $\frac1{10}2^{-k}$ at distance $2^{-k}$ from $x_0$, for each $k$. Then $M_k\ge4^k/k^2$, but no two consecutive turns are close compared with their size; the block in `cor:packet` (1) consists of the tiny inner turns. I should have objected to the sentence after `prop:few` in the earlier rounds.
*Repair:* use the area, not the supremum. If $\gamma$ is not LR, there are arcs in discs of radius $r\to0$ with $\int|W|\ge\epsilon$, so $\sum_m|U_m|\ge\frac\epsilon2$ for one sign. The $|U_m|$ decrease. Hence for some $j$ there are $\ge c\,\epsilon\,4^j/(r^2(j+1)^2)\to\infty$ consecutive $m$ with $4^{-j-1}<|U_m|/\pi r^2\le4^{-j}$. Then apply `prop:grid`. The error is small compared with the size of the turns if the $h$-neighbourhood of the largest layer has comparable area (part (3)); say this. Both places must also say "of measure zero", which `prop:few` assumes.

**T3 (contradiction). Table `tab:seven`.**
- Row "constant speed, thin ring of fourfold or other square-swept shape: **open**, numerical evidence only". For homothetic turns this is closed by `cor:homothetic`, [i], and Table `tab:road` says so. Only parallel and similar non-homothetic turns are open.
- Row "homothetic packets, Lipschitz fourfold shape: round": the theorem needs $C^1$ or $K<1$.
- Row "packets whose limit shape is not Lipschitz …: open": Lipschitz shapes with $K\ge1$ that are not $C^1$, and packets that are not homothetic, are open too.
- Labels: `thm:phase` (1) is [i], (2) is [ii-c]; `cor:notrap` is [ii-c]; `prop:grid` and `cor:packet` (1), (2) are [i]. The table says [ii] for all.

**T4 (contradiction). Introduction, "Which statements still depend on preprints":** "Only Theorem `thm:C` and the second paragraph of `prop:gap` … remain conditional." `prop:flat` is [iii] too.

**T5 (minor).**
- Abstract (xxi): both statements on $wN$ need a *thin* ring. "Leaving such a ring creates no square" is proved for $wN\le\frac14R$, not for all $wN<2R$.
- `sec:open`: "Theorem `thm:action` carries all statements with the label [ii-s]" is not true for `prop:persist`.
- `sec:six`, introduction: "in (O2) dense turns must be round" holds for turns that converge to a $C^2$ family; parallel turns in a thin ring are open.
- `sec:lean`: `NonVacuous.lean` proves that the image of the unit circle is not *the unit circle*; "not a circle" is not in the file. The rest of the correction about `ActionFilter.lean` is accurate: only the definition was changed.
- `sec:lean` refers to `code/round7_lab`, which is not in the repository at this commit (untracked). `chord_lemma.py`, on which the [ii-c] labels of `lem:chords`, `thm:free`, `cor:notrap` and `thm:phase` (2) depend, must be committed.
- After `cor:packet`: "the first of the cases left in (O2′), a bounded number of turns per scale" refers to an earlier version of Table `tab:road`.

## `cor:homothetic` against Lean

`homothetic_ring`: $g\in C^2$, positive, $2\pi$-periodic, not constant; $\exists\varepsilon>0$ for all $R,c,\alpha,\omega$ with $0<c$, $0\le\alpha$, $\alpha+6\pi\le\omega$, $c(1+\omega)\le\varepsilon R$; four parameters in $[\alpha,\omega]$; `IsSquare4` excludes the degenerate square. This is the first sentence of the corollary. `slow_ring_rho` is the second; the hypotheses are needed on the interval only. `slow_ring_lipschitz` has length $>4\pi$ and difference quotients, as the text says. No topological hypothesis. **The label [i] is honest.**

## Verdicts

| item | verdict |
|---|---|
| `thm:lip` | **PASS** |
| `cor:homothetic`, label [i] | **PASS** |
| `thm:phase`, `cor:packet`, `prop:few`, `rem:parallel`, `prop:flat` (conditional) | **PASS** |
| all other statements of Part VII | unchanged from round 2: **PASS** |
| label definitions, Tables `tab:status`, `tab:statusb`, `tab:road` | **PASS** |
| text around `eq:star` and `cor:star`, after `thm:fourfold` | **PASS** |
| `sec:lean` | **PASS WITH MINOR REPAIRS** (T5) |
| introduction | **PASS WITH MINOR REPAIRS** (T4) |
| Table `tab:seven` | **FALSE** in one row, repairs in three (T3) |
| abstract, Part VII | **NOT PROVED AS STATED** (T1, T2) |
| `sec:open`, item 3; last sentence after `prop:few` | **GAP** (T2) |

Not checked: compilation of Lean and of the manuscript; the preprints. Script of this round: `t_lip3.py`. The findings refer to commit `9c9ee2e`. The working tree was edited while I wrote this: Table `tab:seven` is being repaired there along the lines of T3, and a new remark `rem:lituus` and a subsection "Experiments" have appeared. I have not refereed these. The new remark refers to a label `thm:fermat` that does not exist (probably `thm:F`).
