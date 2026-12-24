# Round 8, referee H: homothetic packets of any shape, blow-ups, layers (`r8/p4/stage3b.tex`)

Status: complete. Independent check, line by line; the author's notes were read only afterwards. Programs of the referee (floating point, only as tests):
`r8/refH/t1.py` ... `t4.py` in the scratchpad. The fragment compiles at `%%SHAPES%%` in Section `sec:eight`: no label clash,
no undefined reference that comes from the fragment, no overfull line in it.

## Verdicts

| Item | Verdict |
|---|---|
| `eq:Dpsi`, `eq:Estar`, `eq:Elin`, rigid fields have D = 0 | PASS |
| `lem:measrigid` | PASS (wording W1) |
| `lem:tangents` | PASS |
| `thm:allshapes` (1), (2), (3) | PASS (citations W2) |
| `thm:blowup` (1), (2) | PASS |
| `cor:onepoint` | PASS (can be made stronger at no cost, S1) |
| `thm:lipfol` | PASS |
| `cor:parallel` | PASS as stated; the sentence after it claims too much (**M1**) |
| `rem:roughleft` | **GAP in the description of what is open (M2)**; no theorem is affected |

No fatal error. Two texts must be changed (M1, M2). The rest is wording or optional.

## Must fix

**M1. Text after `cor:parallel`.** "So dense packets of parallel turns are round, for shapes Γ without any regularity" is more than the
corollary says. The assumption of `thm:lipfol` asks for strands near (almost) *every* point of the collar. For a rough Γ the sets
{dist(z,Γ)=c} can have several components for arbitrarily small c (pockets of Γ with narrow necks). Turns that wind around Γ follow only
one of them, and then the assumption fails in the pockets. It does follow from winding turns if every level set is one closed curve,
for example for convex Γ (both sides; this already contains polygons, where the parallel curves are not C^2 and `thm:rigid`(3) does not
apply). The second sentence ("where only finitely many turns are near one curve") is also out of date: Proposition `prop:nonroundfree`
now has thin square-free rings with any number of turns. Replace the paragraph by

```latex
If every level curve $\{l=c\}$, $0<c<\tau$, is one closed curve, for example if $\Gamma$ is convex (and, in the interior, $\tau$ is at most the inradius), the assumption holds as soon as $S_n(\gamma)$ contains arcs that wind twice in small neighbourhoods of any finite number of these curves. So dense packets of parallel turns around a convex curve, such as a polygon, are round. For a general $\Gamma$ the sets $\{l=c\}$ can have several components for arbitrarily small $c$, and the assumption asks for strands near all of them. The corollary is about packets that fill an open set. It says nothing about the thin rings of Proposition~\ref{prop:nonroundfree}: there the number of turns is arbitrary, but the width of the ring is small compared with $\Gamma$, so in the limit there is one curve and no direction field on an open set. If such a ring is rescaled to width $1$, its turns become parallel lines, which are rigid.
```

**M2. `rem:roughleft`, last three sentences.** "The arguments that remain to be found concern functions h that are nowhere monotone,
whose maxima and minima are not strict, or attained on Cantor sets" is not a correct description. If H = log g is in the Zygmund class,
|H(θ+s)+H(θ-s)-2H(θ)| ≤ C|s|, then *every* blow-up in `thm:blowup` is affine: its second differences are ≤ C r_n|s|/ω_n → 0. So the
theorem gives no information, although H can be differentiable almost nowhere. Example: H = ε Σ a_n 2^{-n} cos(2^n θ) with a_n = 1
(the critical exponent β=1, which `cor:fractal`(1) does not cover), or a_n → 0 with Σ a_n² = ∞. These shapes are of type (i), have unbounded
variation, and are not excluded by anything in the fragment. Replace from "We do not know whether" to the end by

```latex
We do not know whether such $g$ exist. Two kinds of shapes are not decided by these results. (a) All blow-ups in Theorem~\ref{thm:blowup} are affine. This is so if $|H(\theta+s)+H(\theta-s)-2H(\theta)|\le C|s|$ for $H=\log g$, for example for lacunary series $H=\eps\sum_na_n2^{-n}\cos2^n\theta$ with bounded $a_n$, which are differentiable almost nowhere if $\sum a_n^2=\infty$. (b) There is a blow-up $h$ that is not piecewise monotone, for which all degrees in Theorem~\ref{thm:blowup}(1) are $0$. For functions $h$ that are nowhere monotone and whose maxima and minima are not strict we did not find four climbers with opposite signs in general, and we have no example without them.
```

If S2 below is accepted, (a) can be reduced to "all first and second order blow-ups are polynomials".

## Wording

**W1. `lem:measrigid`.** The squares must lie in U. Replace "has a neighbourhood $N$ and a number $r_N>0$ such that $D=0$" by
"has a neighbourhood $N$ and a number $r_N>0$ such that the $r_N$-neighbourhood of $N$ is in $U$ and $D=0$". The size may depend on the
point; the proof uses only this.

**W2. Saks.** I could not open the book. From secondary sources: Theorem IV.9.6 is de la Vallée Poussin's decomposition theorem (quoted
with this number in arXiv:0810.2072, which notes that Saks assumes F continuous on the set; here H-P is continuous, so this holds).
The statement "for any finite function F the set where lim |F(x+h)-F(x)|/|h| = ∞ is null" is in Ch. IX, §4 (from a search excerpt of the
text); the number (4.4) is not confirmed (archive.org is blocked here). Use "Saks, Ch. IX, §4", or make the text independent of it by

```latex
The points where the derivative of a continuous function $H$ is $+\infty$ form a null set: otherwise there are $\rho>0$ and a set $M$ of positive measure in an interval of length $\rho$ such that $H'=+\infty$ on $M$ and $H(t)-H(s)\ge t-s$ for $s\in M$, $0<t-s<\rho$. So $H$ is increasing on $M$, and extends from $M$ to a monotone function on the interval. This has a finite derivative at almost every point of $M$. At an accumulation point of $M$ this derivative would be $+\infty$, a contradiction.
```

(The same for −∞.) For Theorem IV.9.6 write "Saks, Ch.~IV, Thm.~9.6; $H-P$ is continuous".

**W3. First sentence.** In Section `sec:eight` the text is far from `eq:packet`. Begin with: "We return to the homothetic packets
\eqref{eq:packet} of Theorems~\ref{thm:lip} and \ref{thm:peaks}. The next results need no symmetry of $g$ and no smoothness."

**W4. Notation.** λ_k is i^k−1 in `lem:measrigid` and a scale in `lem:tangents`; W is a set and 1/h'; S(y) stands next to S_n; J is an arc
and a monotone piece. Not wrong, but λ_k and W should be renamed once.

## Details of the check

1. **`lem:measrigid`.** Identity: (E0−E2)(E3−E1) − 2i(E0E2−E1E3) = 4e^{iΣψ}D, and E0·A−B is the left side (by hand; `t1.py`: 20000 random
   cases, error 1e-14, also |det| = 2|D| for the 4×4 system). Everything is written in E = e^{2iψ}, so ψ may be a line field.
   *Degenerate coefficient:* A can vanish for single squares, but only the mean 𝒜 is used, and at a Lebesgue point 𝒜 ≈ −2iE(z*) ≠ 0. Correct.
   *Step 2:* e0 = e1−e2+e3+Q is right, the radii stay below 2R, the sum is 8C|h|/R. *Step 3:* i≠j in every product of B, so the
   substitution moves the second factor into K, which is as smooth as E; the gain of one derivative is genuine; two steps give C^{2,1}.
   *Step 4:* `thm:rigid`(1) gives Re((ψ_zz+2iψ_z²)d²)=0 for all d, so (2) applies on a disc. The geometry (0.375a, 0.625a, 1.375a) is right
   and all three known vertices lie in B(w,ϱ). U∖{p} is connected. The two outcomes cannot be mixed, because one field Ẽ is propagated.
   Neighbourhoods and sizes that depend on the point are sufficient.
2. **`lem:tangents`.** Needs a two-sided derivative in [−∞,∞] at the four angles only, nothing in between. In the radial case x is
   monotone in the sense needed (opposite signs on the two sides), and y=o(|x|). The boxes are disjoint, so the four subarcs are disjoint
   also if two vertices are on the same leaf; the square is not degenerate. One n is enough. Correct.
3. **`thm:allshapes`.** (1) Fubini is applied to the submersions (m,d)→m+i^k d: correct. p=0 from invariance under homotheties: correct.
   For an arbitrary point with a tangent, three vertices are chosen generic and the fourth is this point; the limit d→0 gives the
   direction: correct, also for H'=±∞. (2) Both cases are correct; in the BV case the contradiction is at points where the singular part has
   derivative ±∞, where H'=±∞, against (1). Points θ≡ψ0 cannot be in J, because H would be unbounded there. (3) κ=0 by periodicity;
   a line cannot occur, because the circle contains θ≡ψ0; mixtures cannot occur, because (1) is applied to the whole circle.
4. **`thm:blowup`.** (1) Correct. ω_n→0 is proved, not assumed; the value is not attained at degenerate squares, so excision is allowed.
   In `thm:peaks` the case α=α' is the one that needs the second alternative, and it is treated. (2) (a) correct; (b) correct: the
   step from "D_pG monotone for each p" to "G convex or concave" and the functional equation for log G' are complete; (c) correct,
   Cantor-type monotone h included; (d) correct. Constants, affine functions and c·log|s−s*| indeed have S without change of sign.
5. **`cor:onepoint`.** b<1: blow-up on ℝ, plateaus (A_+=0) allowed. b=1: D=sin(ψ0−ψ1)≠0, direct use of `thm:strip`. Correct. Nothing is needed
   at other angles, since only a small sector is used. `t2.py`: b=1/2, A_±=(1, 0.3), non-symmetric g: a square across the cusp stays on all of
   200 randomly perturbed quadruples of leaves.
6. **`thm:lipfol`, `cor:parallel`.** The hypothesis is stated honestly (it is an assumption on strands, and nothing here derives it from
   square-freeness). Rademacher, |∇l|=1 where the distance function is differentiable, connectedness of the collar for any Jordan curve,
   and "leaf stays in U, U is bounded, so leaves are circles" are correct, also if τ is at least the inradius (then U=Int Γ, l→0 at ∂U)
   and if p∈U.
7. **Known square-free objects.** Fermat's spiral (circles), logarithmic spirals and parallel lines are the rigid fields, so there is no
   contradiction. `prop:nonroundfree`: pN²≤2/5 gives width pN≤2/(5N)→0 for N→∞, so no homothetic or parallel packet of fixed width τ
   appears in the limit. Consistent.

## Optional additions (written by the referee; they need a second reader)

**S1. Stronger `cor:onepoint`, same proof.** |s|^b may be replaced by ϖ(|s|) with ϖ regularly varying at 0 of index b∈(0,1] and s/ϖ(s)→0;
then ω_n=ϖ(r_n) and h=A_±|s|^b, with A_+≠−A_− if b=1. This excludes Takagi's function: T(s)=|s|log₂(1/|s|)(1+o(1)) at s=0, so h=|s|
(`t4.py`). The author's notes list Takagi shapes as open; `thm:blowup`(2) already excludes them. Text to add after the corollary:

```latex
The same proof works if $|s|^b$ is replaced by $|s|\log\frac1{|s|}$ and $A_+\ne-A_-$. So shapes like Takagi's function are excluded.
```

**S2. Second order blow-ups.** This covers the Zygmund examples of M2.

```latex
\begin{proposition}[second order blow-ups; \bII]\label{prop:secondblow}
Let $g,H,\gamma$ be as in Theorem~\ref{thm:allshapes}, $r_n\to0$, $\omega_n>0$, $\sigma_n\in\R$ with
\[ \frac{\omega_n}{r_n(1+|\sigma_n|)}\to0,\qquad \frac{r_n^3(1+|\sigma_n|)}{\omega_n}\to0, \]
and suppose that $\omega_n^{-1}(H(s_n+r_ns)-H(s_n)-r_n\sigma_ns)\to k(s)$ locally uniformly on an open interval $I$. Then $k$ is a polynomial of degree at most $2$.
\end{proposition}
\begin{proof}
As $H$ is uniformly continuous, $r_n\sigma_n\to0$. For $v_k=e^{\varrho+i(s_n+r_n\phi)}(1+i^kr_nw)$, $w=x+iy$ in a compact set, we get
\[ \ell(v_k)=C_n(\varrho,\phi)+\operatorname{Re}\bigl[(1+i\sigma_n)(i^kr_nw-\tfrac12(-1)^kr_n^2w^2)\bigr]-\omega_nk(\phi+\operatorname{Im}i^kw)+o(\omega_n). \]
Fix $w_0=x_0+iy_0\ne0$ small. The two equations $\ell(v_0)-\ell(v_2)=2r_n\operatorname{Re}(1+i\sigma_n)w_0$ and $\ell(v_1)-\ell(v_3)=-2r_n\operatorname{Im}(1+i\sigma_n)w_0$ are, up to $O(\omega_n)$, linear in $w$. So for every $\phi$ they have degree $1$ in $w$ on a disc about $w_0$, and all solutions satisfy $|w-w_0|=O(\omega_n/(r_n(1+|\sigma_n|)))\to0$. At the solutions
\[ \sum_k(-1)^k\ell(v_k)=-2r_n^2\operatorname{Re}\bigl[(1+i\sigma_n)w_0^2\bigr]-\omega_n\bigl(F(\phi)+o(1)\bigr) \]
with $F(\phi)=k(\phi+y_0)+k(\phi-y_0)-k(\phi+x_0)-k(\phi-x_0)$, since replacing $w$ by $w_0$ in the first term costs $O(r_n\omega_n)$. If $F(\phi_1)\ne F(\phi_2)$, the four functions $\ell(v_k)$ of $(\varrho,\phi,w)$ take suitable levels $c_k$, all close to one number in $(0,\log(1+\tau))$, with degree $\pm1$ on a box over $[\phi_1,\phi_2]$ without degenerate squares, and we get a square as in Theorem~\ref{thm:blowup}(1). So $F$ is constant for all small $x_0,y_0$. This is also true for mollifications $k_\epsilon$ of $k$. Differentiate in $\phi$ and let $x_0\to0$: $k_\epsilon'(\phi+y)+k_\epsilon'(\phi-y)=2k_\epsilon'(\phi)$. So $k_\epsilon'$ is affine, and $k$ is a polynomial of degree at most $2$.
\end{proof}
For example $H=\eps\sum_{n\ge0}2^{-n}\cos2^n\theta$ is excluded for every $\eps\ne0$: take $s_n=\frac{2\pi}7$, $r_n=2^{-3n}$, $\omega_n=r_n$ and for $\sigma_n$ the slope of the sum of the first $3n$ terms, so that $|\sigma_n|\to\infty$. Here $k(\phi+y)+k(\phi-y)-2k(\phi)$ is an almost periodic function of $\phi$ that is not constant, so $k$ is not a polynomial of degree $\le2$.
```

`t3.py` (ε=1/2, 40 digits): with |σ| growing from 2.4 to 15.6 the distance |w−w0| falls from 0.68 to 0.10 and the alternating sum follows F
(range of F about 2.95; deviation modulo constants 2.6, 0.87, 0.85, 0.45). Slow, as expected from the factor 1/|σ_n|, but consistent.

## What is new, what is restated

* `thm:allshapes`(3) contains `thm:lip` and `cor:fractal`(3). New: no fourfold symmetry; BV or tangents off a countable set in place of Lipschitz
  or piecewise C^3; a local version on arcs (2); and (1), which has no counterpart before. The method (`lem:measrigid`) is new; it replaces Step 0
  of `thm:lip` and does not use the area identity.
* `thm:blowup`(1) is the mechanism of `thm:peaks` with a general square instead of a nearly centred one. New is that symmetry is not needed;
  the degree argument is the same. (2) and `cor:onepoint` are new.
* `thm:lipfol` is `thm:rigid`(3) for Lipschitz in place of C^2 foliations. For Γ∈C^3 and small τ `cor:parallel` is already contained in
  `thm:rigid`(3). New are convex curves and other Γ whose parallel curves are not C^2.

**What remains open, in one sentence.** Open are the dense homothetic packets of non-constant continuous shapes g such that log g has unbounded
variation, r=g(θ) has no tangent at uncountably many θ, log g is either not differentiable on a set of positive measure or has almost everywhere a
derivative that belongs to one rigid field, and all blow-ups of log g have degree 0 in the sense of `thm:blowup`(1) (so each of them is constant,
affine, logarithmic, or not piecewise monotone); besides these, all packets that are not homothetic and have no Lipschitz function l,
and all thin packets.
