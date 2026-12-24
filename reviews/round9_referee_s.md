# Round 9, referee S: foliations without the Lipschitz hypothesis, limits of dense layers (`foli.tex`)

Object: `foli.tex`, Sections A–D, md5 52beab6a913b…. Independent check in a clean context; I wrote none of it. Taken as given: the statements in `manuscript.tex` of `thm:strip`, `lem:measrigid`, `thm:peaks`, `prop:grid`, `cor:packet`, `prop:nonroundfree`; at every use I checked their hypotheses. I read the proofs of `thm:allshapes`, `thm:allcont`, `lem:propag`, `thm:lipfol` only to compare.

**No FATAL item.** All main theorems survive. One lemma is false as stated, and one classical step is missing a case:

- **S1.** The definition of tangent point allows cusps. For f(x) = √|x| the point over 0 is a "tangent point" with vertical direction. There `f:PL` is false: no strand near the cusp joins y ≤ -a to y ≥ a. The "iff" in `f:PL` and in the proof of `f:leaves`(2) is false too. One extra condition in the definition repairs everything.
- **S2.** `f:leaves`(2): the points where the rigid field is vertical are treated only if the graph meets them in one point. The case of infinitely many is missing, and the sentence about parallel families is wrong. Complete replacement below.
- **S3.** `f:combine`: (L) is proved only at crossing tangent points, but `f:main` assumes it at all tangent points. (2) uses `f:leaves`(1) without its differentiability hypothesis, and "the limit layers are arcs" does not follow from "w is constant on arcs". All repairable; the result becomes slightly stronger.
- **S4.** Example (ii) does not show what (G1) cites it for: its layers carry no area in Z. A corrected example below does.

## 1. Verdicts

| Item | Verdict | Remark |
|---|---|---|
| Definition of tangent point | **GAP** | S1 (cusps). Uniqueness, and the case "differentiable with ∇l ≠ 0", are correct |
| `f:band` | PASS | also with a closed ball; r must be so small that the closed disc B(z,3a) lies in U |
| Hypothesis (L), comparison with `thm:lipfol` | **GAP** (wording) | S3a: (L) is at all points of T, `thm:lipfol` only where ∇l ≠ 0 exists |
| `f:main` (1) | PASS | submersions, disjoint boxes, non-degenerate square, hypotheses of `thm:strip` and `lem:measrigid` |
| `f:main` (2) | PASS | needs (L) at z₀ and almost everywhere; see S3a |
| Cantor example | PASS | l is not constant on vertical lines, ψ is vertical a.e.; as the text says, only the a.e. argument fails. (G4) overclaims, S9 |
| `f:leaves` (1) | PASS | ACL, null sets, chain rule. The differentiability hypothesis is superfluous, S3b |
| `f:leaves` (2) | **GAP** | S1, S2. Co-countable case, de la Vallée Poussin (same quotation as in `thm:allshapes`), density in c: correct |
| `f:classes` (a) | PASS with cited facts | the quotation of Manfredi could not be verified; elementary replacement in S5 |
| `f:classes` (b) | PASS | Gehring–Lehto is quoted correctly for homeomorphisms with partial derivatives a.e. |
| `f:classes`, graphs | PASS after S1 | N is Borel (Dini derivates, joint continuity), Fubini, Lusin (N) used in the right direction; wording S5 |
| "What does not work" | PASS | the sentence on continuous W^{1,2} can be made definite, S5 |
| `(f:heights)`, order of vertices | PASS | recomputed, counterclockwise |
| `f:stable` | PASS | crossing paths in a rectangle, sign of f_k, homotopy; equal levels allowed |
| `f:PL` | **GAP** (false as stated) | S1. After the repair the proof is correct, also the opposite sides |
| `f:transl` (1), Step 1 | PASS | uses only points where f′ exists in [-∞,∞] |
| `f:transl` (1), Step 2 (propagation) | PASS | v₁,v₂,v₃ stay over J′; differentials, kernel (1,κ,0,0), degree ±1, levels in (0,τ), reflection all checked |
| `f:transl` (2) | **GAP** (small) | S6: s_n may tend to an end of I, then ω_n → 0 is not justified. Excision, degree, exact parametrisation: correct |
| "The remaining case" | **GAP** (wording) | S7: it is a heuristic; the constants 3ε do not follow |
| Section C, setting | **GAP** (wording) | S8a: equality with the winding function only off the curve |
| `f:limit` (1) | PASS | at most two jumps per square, diagonal selection, E countable, Cauchy |
| `f:limit` (2) | PASS | union of the squares at z is connected and is a neighbourhood of z |
| `f:limit` (3) | **GAP** (small) | S8b: inside/outside is well defined and monotone, the proof is correct; but w is defined only on Δ°∖Z, and the statement speaks of L_t∖Z |
| `f:limit` (4) | **GAP** (small) | S8b: measurability of Z and w is not mentioned. Reversed Fatou and both inclusions are correct |
| Summary after `f:limit` | **GAP** (overclaim) | S8c: L_t is only contained in {w=t}; "lamination by level sets" is not proved |
| Example (i) | **GAP** (normalisation, scope) | S8d |
| Example (ii) | **GAP** | S4 |
| Example (iii) | **GAP** (wording) | S8e: these are arms, not Jordan curves |
| Crossing tangent points | PASS | the sign is constant on each side; differentiable with ∇w ≠ 0 implies crossing; a cusp is never crossing |
| `f:combine` (1) | **GAP** (one false sentence) | S3c. Separation, continuum, chord, subarc: correct |
| `f:combine` (2) | **GAP** | S3a, S3b, S3d |
| Section D | **GAP** (overclaim) | S9 |

The two facts of plane topology are true and standard. (a) In a closed rectangle a path from bottom to top meets a path from left to right. (b) A compact set in a closed rectangle that separates top from bottom contains a component that meets left and right. They are not literally "equivalent" as the text says; a short proof of (b) from (a) is in S3c.

**Non-vacuity.** The hypotheses on l, f, w can be satisfied (every rigid family; f affine; w from example (i)). Hypotheses (L), (P) for a square-free *Jordan curve* are satisfiable only if square-free Jordan curves exist, as everywhere in the paper; I did not find a claim to the contrary. For arms, Fermat's spiral gives (L) for circles.

## 2. Replacement texts

### S1. Tangent points (definition)

Counterexample to the present text: f(x)=√|x|, z=(0,c). Near z the level set is |x|=(y-c)², it lies in every double cone about the vertical, so z ∈ T. The band {|l-l(z)|<η} lies in y>c-η. So for η<a no arc in it reaches y ≤ c-a, whatever (P) gives, and (L) fails for Z={z}.

Replaces "We call $z\in U$ a \emph{tangent point} … So the level set has, at $z$, a tangent line in the sense of cones; it is unique." and the parenthesis after it:

> We call $z\in U$ a \emph{tangent point} of $l$, with direction $\psi(z)$, if the following two conditions hold.
> For every $\vartheta>0$ there is $r>0$ with
> \[ L_z\cap B(z,r)\subset\{z\}\cup\{w:|y(w-z)|<\tan\vartheta\,|x(w-z)|\}, \]
> and for every $r>0$ the set $L_z\cap B(z,r)$ contains points with $x(w-z)>0$ and points with $x(w-z)<0$.
> So the level set has, at $z$, a tangent line in the sense of cones, and leaves $z$ on both sides; the line is
> unique. The second condition excludes cusps: for $l=y-\sqrt{|x|}$ the level set through $0$ lies in every cone
> about the vertical, but only on its upper side. If $l$ is differentiable at $z$ with $\nabla l(z)\neq0$, then $z$
> is a tangent point and $\psi(z)\perp\nabla l(z)$. (No implicit function theorem is needed:
> $|l(w)-l(z)|\ge\frac12|\nabla l(z)||y(w-z)|$ off a thin cone near $z$, and for small $s\ne0$ of either sign
> $l-l(z)$ changes sign on the short segment $\{x=s,\ |y|\le|s|\}$, so $L_z$ has a point on it.)

Replaces in the proof of `f:PL` "The level set through $z=(x_0,y_0)$ is the graph of $f+c$, $c=l(z)$, which gives the second sentence (if … the two sides of $x_0$).":

> The level set through $z=(x_0,y_0)$ is the graph of $f+c$, $c=l(z)$. If $f'(x_0)\in[-\infty,\infty]$ exists, the
> graph lies near $z$ in the cones about $(1,f'(x_0))$, and the points over $x>x_0$ and over $x<x_0$ lie on opposite
> sides of $z$; this also holds if $f'(x_0)=\pm\infty$, because then $f-f(x_0)$ has opposite signs on the two sides.
> Conversely let $z$ be a tangent point. If its direction is not vertical, the cone condition says that the
> difference quotients converge to the slope. If it is vertical, their moduli tend to $\infty$; by continuity
> $f-f(x_0)$ has a constant sign on each side of $x_0$, and the two signs are opposite, since the graph has points
> above and below $z$. So $f'(x_0)=+\infty$ or $-\infty$.

Replaces in the same proof "so its end points have $|x(\cdot-z)|\ge\frac32a$, with opposite signs along $\psi(z)$.":

> so its end points have $|x(\cdot-z)|\ge\frac32a$. On each of the two halves of the graph piece without $z$ the
> coordinate $x(\cdot-z)$ has no zero, so it has a constant sign, and the two signs are opposite, because $z$ is a
> tangent point.

(In the same proof "$K$ and" and "for the radius $3a$" can be deleted; K is not used.)

### S2. `f:leaves`(2), points where the field is vertical

Replaces "Suppose that near some point $z^*\in U\setminus\{p\}$, in suitable affine coordinates":

> Suppose that in a neighbourhood of some point $z^*\in U\setminus\{p\}$ that does not contain $p$, in suitable affine coordinates

Replaces "The points where $\tilde\psi$ is vertical lie on one line … (two curves of one rigid family through one point coincide).":

> It remains to show that $\tilde\psi$ is not vertical at any point of the graph. We know that $g$ has a derivative
> at almost every point, and that it is infinite only on a null set (proof of Theorem~\ref{thm:allshapes}(2)). If
> $\mathcal F$ consists of parallel lines, $\tilde\psi$ is vertical everywhere or nowhere, and the first case is
> impossible because $g'=R$ is finite almost everywhere. Otherwise the points where $\tilde\psi$ is vertical lie on
> one line $\ell$ through $p$. Let $\Phi=\{u\in I:(u,g(u))\in\ell\}$, a closed subset of $I$. \emph{$\Phi$ is
> discrete.} This is clear if $\ell$ is vertical. Otherwise $\Phi$ contains no interval, because $g$ would have a
> finite derivative there and not a vertical tangent. Let $u_0\in\Phi$. Near $(u_0,g(u_0))$ the direction
> $\tilde\psi$ is nearly vertical, so it is not the direction of $\ell$. If $\Phi$ had two points near $u_0$, there
> would be a component $(a,b)$ of the complement of $\Phi$ between them; on it $g$ is a $C^1$ solution of $g'=R(u,g)$ by
> what we have shown, and by the mean value theorem $g'$ takes the slope of $\ell$, a contradiction. \emph{$\Phi$ is
> empty.} Let $u_0\in\Phi$ and $z_0=(u_0,g(u_0))$. The two pieces of the graph next to $z_0$ are arcs of curves of
> $\mathcal F$ that end at $z_0\ne p$, so both belong to the curve $C\in\mathcal F$ through $z_0$, which has a
> vertical tangent there. If $\mathcal F$ consists of rays, $C$ is a vertical line and contains no graph. Circles and
> logarithmic spirals have non-zero curvature, so near $z_0$ the curve $C$ lies on one side of the vertical line
> through $z_0$, and there is no graph on the other side. This is a contradiction.

### S3. (L) on a subset, leaves, and `f:combine`

**S3a.** Replaces "\paragraph{Hypothesis (L).} For every finite set $Z\subset T$," :

> \paragraph{Hypothesis (L).} Let $T'\subset T$. We say that (L) holds \emph{on $T'$} if for every finite set $Z\subset T'$,

Replaces "For $l$ locally Lipschitz this is the hypothesis of Theorem~\ref{thm:lipfol}, restricted to points where $l$ is differentiable with $\nabla l\ne0$.":

> If $T'$ is not mentioned, $T'=T$. The hypothesis of Theorem~\ref{thm:lipfol} is (L) on the set $T'$ of all points
> where $l$ is differentiable with $\nabla l\ne0$.

Replaces in `f:main` "suppose that $T$ has full measure in $U$ and that $\psi$ is measurable on $T$, and assume (L).":

> suppose that $T'\subset T$ has full measure in $U$ and that $\psi$ is measurable on $T'$, and assume (L) on $T'$.

Replaces in `f:main` item (2):

> \item[(2)] $\psi(z)=\tilde\psi(z)$ at \emph{every} point $z\in T'$, $z\ne p$.

In the proof of `f:main` read T′ for T (three places). In `f:leaves` replace "Let $l$, $T$, $\psi$ and $\tilde\psi$ be as in Theorem~\ref{f:main}":

> Let $l$, $T'$, $\psi$ and $\tilde\psi$ be as in Theorem~\ref{f:main}, with $T'=T$ in {\rm(2)}

**S3b.** `f:leaves`(1) holds for all W^{1,1}_loc level functions of `f:main`. Replaces item (1):

> \item[(1)] If $l\in W^{1,1}_{\rm loc}(U)$, then $l$ is constant on every connected arc in $U\setminus\{p\}$ of a
> curve of $\mathcal F$.

Replaces in the proof "Let $N$ be the null set where $l$ is not differentiable, … So $l(F,\cdot)$ is constant for almost every $F$,":

> We show that the weak derivative $\partial_Gl=\nabla l\cdot\partial_Gz$ is $0$ almost everywhere. A function in
> $W^{1,1}_{\rm loc}$ is approximately differentiable almost everywhere, and its approximate gradient is the weak
> gradient. Let $z\in T'$ be such a point with $\psi(z)=\tilde\psi(z)$, and $\nu=\nabla l(z)$. By the cone condition
> $l-l(z)$ has no zero, hence a constant sign, on each of the two connected sets
> $\{\pm y(w-z)>\tan\vartheta\,|x(w-z)|\}\cap B(z,r)$. If $\nu$ were not orthogonal to $\psi(z)$, then for small
> $\vartheta$ the linear function $\langle\nu,w-z\rangle$ would take both signs on open subcones of one of these two
> sets, and so would $l-l(z)$, since $l(w)-l(z)=\langle\nu,w-z\rangle+o(|w-z|)$ on a set of density $1$ at $z$. So
> $\nu\perp\psi(z)=\tilde\psi(z)$. As $\partial_Gz$ has the direction $\tilde\psi$, this is the claim. So
> $l(F,\cdot)$ is absolutely continuous with derivative $0$ almost everywhere, hence constant, for almost every $F$,

**S3c.** Proof of `f:combine`(1). "Points of $X^n_t$ … have $|w_n-t|\le M_n^{-1}$ in every neighbourhood" is false: several layers can share a boundary point, and then w_n jumps by more than 1/M_n. Replaces "Points of $X^n_t$ in $\overline B(z,3a)$ have … so $|w-t|<\eta$ there,":

> Let $z'\in X^n_t\cap\overline B(z,3a)$. Arbitrarily close to $z'$ there are points of $U^n_{m_n(t)}$, where
> $w_n\ge t$, and $z'\notin U^n_{m_n(t)}$, so $w_n(z')<m_n(t)/M_n\le t+M_n^{-1}$. As $|w_n-w|<\eta/2$ near $z'$ and
> $w$ is continuous, $t-\eta/2\le w(z')\le t+M_n^{-1}+\eta/2$. So $|w-t|<\eta$ on $X^n_t\cap\overline B(z,3a)$ for
> large $n$,

Here "$|w_n-w|<\eta/2$" must hold on a neighbourhood of the closed disc; this is no loss, V is open. Replaces "Let $z$ be a crossing tangent point, $t=w(z)$, and $K$, $a$, $\eta$ as in Lemma~\ref{f:band}, with $a$ so small that $\overline B(z,3a)\subset V$ and $w_n\to w$ uniformly there":

> Let $z$ be a crossing tangent point, $t=w(z)$, $K=2$, and $a$, $\eta$ as in Lemma~\ref{f:band}, with $a$ so small
> that $\overline B(z,4a)\subset V$; $\eta$ may be replaced by any smaller number. Then $0<t<1$, because $w-t$ takes
> both signs, and $w_n\to w$ uniformly on $\overline B(z,4a)$

and "$|w_n-w|<\eta/2$ on $\overline B(z,3a)$" by "$|w_n-w|<\eta/2$ on $\overline B(z,4a)$". (With K = 1, which the text allows, the "top part" of R is only its top side.)

Replaces "(a standard fact of plane topology, equivalent to the statement used in Lemma~\ref{f:stable})":

> (a standard fact of plane topology; here is a proof. Let $X=X^n_t\cap R$, and let $S_l,S_r$ be the left and right
> sides of $R$. If no component of $X$ meets both, then $X=A\cup B$ with disjoint compact sets $A,B$,
> $A\cap S_r=\emptyset=B\cap S_l$, since components of compact sets are intersections of open and closed subsets. The
> function $\operatorname{dist}(\cdot,A\cup S_l)-\operatorname{dist}(\cdot,B\cup S_r)$ is negative on $A\cup S_l$ and
> positive on $B\cup S_r$. Approximate it by a piecewise linear function $\phi$ on $R$ with the same signs there and
> without zeros at the vertices of the triangulation. $\{\phi=0\}$ is a finite union of disjoint polygonal arcs with ends on
> $\partial R$ and closed polygons. On the bottom side $\phi$ changes sign an odd number of times, so one of the arcs
> runs from the bottom side to the top side, without meeting $X$, a contradiction)

**S3d.** Replaces `f:combine`(1) and (2):

> \item[(1)] Hypothesis (L) holds for $w$ on the set $T'$ of all crossing tangent points in $V$.
> \item[(2)] If almost every point of $V$ is a crossing tangent point and $\psi$ is measurable (for example, if $w$ is
> differentiable with $\nabla w\ne0$ a.e.\ on $V$), the conclusions of Theorem~\ref{f:main} hold on $V$ for this
> $T'$. If moreover $w\in W^{1,1}_{\rm loc}(V)$, then $w$ is constant on the connected arcs in $V\setminus\{p\}$ of the
> curves of the rigid family $\mathcal F$, and for all but countably many $t$ the set $L_t\cap V\setminus\{p\}$ is a
> union of such arcs: of parallel lines, or of concentric circles, rays or logarithmic spirals about one point.

Replaces the last sentence of the proof, "(2) is Theorems~\ref{f:main} and~\ref{f:leaves} on $V$; … at the crossing tangent points.":

> (2) The first two claims are Theorems~\ref{f:main} and~\ref{f:leaves}(1) on $V$. For the last one let $t\notin E$ be
> not the value of $w$ at a local extremum in $V$; this excludes countably many $t$, since a function on a space with
> a countable base has only countably many local maximum and minimum values. By Theorem~\ref{f:limit}(3)
> $L_t\cap V\subset\{w=t\}$. Conversely, let $z\in V$, $w(z)=t$. Arbitrarily close to $z$ there are points with $w>t$ and
> points with $w<t$. For large $n$ the first are in $U^n_{m_n(t)}$ and the second are not, so $X^n_t$ meets every
> neighbourhood of $z$, and $z\in L_t$. So $L_t\cap V=\{w=t\}\cap V$, and this set contains with a point
> $z\neq p$ the arc of $\mathcal F$ through $z$.

(Without the exceptional t the claim can fail: at a fold {w=t} the layers U^n_m may be small islands along the leaf, and L_t is then any compact part of it.)

### S4. Example (ii)

In the present example the area between the layers is in the annulus, so it shows |Z|>0 but not that area of the block goes into Z, for which (G1) cites it. Replaces the whole item (ii):

> \item[(ii)] \emph{$Z$ may carry all the area.} Let $F\subset\{|z|\le\frac14\}$ be any compact set of positive area,
> $P_n$ the set of centres of the squares of the grid of side $\frac1n$ that meet $F$, $n\ge3$, and
> \[ U^n_m=\{|z|<1\}\setminus\bigcup_{q\in P_n}\overline B\Bigl(q,\frac{1+m/M_n}{5n}\Bigr),\qquad1\le m\le M_n . \]
> These are nested regular open sets bounded by finitely many disjoint circles, and $L_t=\{|z|=1\}\cup F$ for
> \emph{all} $t$. So $Z\supset F$. As $|P_n|/n^2\to|F|$, the area between the layers with indices $s<u$ tends to
> $\frac\pi{25}\bigl((1+u)^2-(1+s)^2\bigr)|F|>0$, while $w=1$ on $\{|z|<1\}\setminus F$. So for $u<1$ this area
> is in $Z$, and the term $|Z|$ in (4) cannot be omitted. (We do not claim that such layers come from a square-free
> curve.)

### S5. `f:classes` and "What does not work"

I could not confirm from the literature that the differentiability statement is in the quoted paper (the paper exists: J. Geom. Anal. 4 (1994), 393–402). It is not needed; p = 1 is enough. Replaces "and for weakly monotone $l\in W^{1,p}_{\rm loc}$ in the plane with $p>1$ (Manfredi, … 1994).":

> and for continuous $l\in W^{1,1}_{\rm loc}(U)$ that are monotone in the sense of Lebesgue, that is, whose maximum and
> minimum over every closed disc in $U$ are attained on its boundary. For then the oscillation of $l$ over $B(z,r)$ is at
> most its oscillation over $\partial B(z,\varrho)$, hence at most $\int_{\partial B(z,\varrho)}|\nabla l|\,ds$, for
> almost every $\varrho\in(r,2r)$. Averaging over $\varrho$ gives
> $\frac1r\operatorname{osc}_{B(z,r)}l\le r^{-2}\int_{B(z,2r)}|\nabla l|\,dA$, which stays bounded as $r\to0$ at almost
> every $z$, and Stepanov's theorem applies.

Then delete "Manfredi" in the status section and in the paragraph "What does not work". Replaces "\emph{Continuous $W^{1,2}$} functions are not known to us to be differentiable almost everywhere, … is what we use.":

> \emph{Continuous $W^{1,2}$} functions need not be differentiable at any point: points have capacity $0$, so one can
> add up, over finer and finer grids of side $s_k$, Lipschitz spikes of height $4^{-k}$ with $s_k4^k\to0$ and with
> as little energy as one likes. So we use $p>2$ or monotonicity.

(In the construction choose s_k after the spikes of the generations < k, so that these change by less than 4^{-k}/10 over the distance 2s_k. All later generations together have height 4^{-k}/3.)

Replaces "For graph foliations $v=f(u,c)$ as in Theorem~\ref{f:leaves}(2) the hypotheses of Theorem~\ref{f:main} hold if":

> For graph foliations $v=f(u,c)$ as in Theorem~\ref{f:leaves}(2) the hypotheses of Theorem~\ref{f:main} other than (L) hold if

and "Then the conclusion of Theorem~\ref{f:leaves}(2) holds as soon as":

> Then, under (L), the conclusion of Theorem~\ref{f:leaves}(2) holds as soon as

### S6. `f:transl`(2)

Replaces "Suppose there are $s_n\in I$, $r_n\to0$ and $\omega_n>0$":

> Suppose there are $s_n$ in a compact subset of $I$, $r_n\to0$, $r_n>0$, and $\omega_n>0$

(Otherwise f need not be uniformly continuous near the s_n, ω_n need not tend to 0, and the levels need not fit into (0,τ).)

### S7. "The remaining case"

In `thm:allcont`, Step 5, the bounds are |Δ₁-Δ₂| ≤ 4εl and (1-ε)l ≤ σΔ₃ ≤ l. They give (1-5ε)l and (1+4ε)l, not 1±3ε. The coupling raises the height only for one of the two directions σ. Replaces "gives a new pair of length $\sigma(A^+-A^-)\in[(1-3\eps)l,(1+3\eps)l]$: no shortening. … the relative gain $l/\delta$ tends to $0$.":

> would give, heuristically, a new pair of length $\sigma(A^+-A^-)\in[(1-5\eps)l,(1+4\eps)l]$: no shortening. The only
> other terms are the couplings in \eqref{f:heights}, above all $s_3-s_1$ in $l(v_0)$. With $x$ of the opposite
> direction, and after a reflection if necessary, it raises the height of the new pair from $\delta$ to about
> $\delta+l$, or more. This contradicts minimality only if $\lambda$ grows by a factor $>1+4\eps$ when the height
> grows from $\delta$ by a multiple of $l$. Since $\lambda(\delta)/\delta\to0$, the relative gain $l/\delta$ tends to $0$, and we do
> not know how to find such heights. (This paragraph is a heuristic, not a proof that the method fails.)

Remark (no change needed): in `f:transl`(1) the second alternative is contained in the first. If f′ exists in [-∞,∞] off a countable set, Baire's theorem gives a subinterval on which f+nx or f-nx is monotone. This justifies "leaves exactly".

### S8. Section C

**S8a.** Replaces "then $M_nw_n$ is the winding function of the arc and its chord, cut off at the ends of the block.":

> then, off the arc and its chord, $M_nw_n$ is their winding function, cut off at the ends of the block. If the layers
> of the block have small area compared with $\Delta$, one can lose all area in the limit; see (G1).

**S8b.** Replaces "nonempty compact sets $L_t\subset\Delta$ for $t\in[0,1]\setminus E$, and a function $w$ with the following properties.":

> nonempty compact sets $L_t\subset\Delta$ for $t\in[0,1]\setminus E$, and a function $w:\Delta^\circ\setminus Z\to[0,1]$,
> with $Z$ as in {\rm(2)}, with the following properties.

Replaces in (3) "and $L_t\setminus Z\subset\{w=t\}$ for $t\notin E$.":

> and $L_t\cap\Delta^\circ\setminus Z\subset\{w=t\}$ for $t\notin E$.

Replaces in (4) "$|\{z\in\Delta\setminus Z:s\le w(z)\le u\}|$" by "$|\{z\in\Delta^\circ\setminus Z:s\le w(z)\le u\}|$". Insert at the beginning of the proof of (4):

> $Z$ is a Borel set: by (2) a point of $L_s\cap L_u$ is in $L_t\cap L_{t'}$ for all $t<t'$ in $\Theta\cap(s,u)$, so
> $Z$ is the countable union of the compact sets $L_t\cap L_{t'}$, $t<t'$, $t,t'\in\Theta$. And $w$ is continuous on
> $\Delta^\circ\setminus Z$.

**S8c.** L_t is in general a proper part of {w=t}. Example: U^n_m is the disc |z|<1/2 for m ≤ M_n/2, and this disc without |z| ≤ 1/2-1/n for m > M_n/2; then w = 1/2 on the whole open disc, and L_t is the circle for every t. Replaces "Hausdorff continuous off a countable set of indices, disjoint off the collision set, and given there by the levels of a continuous function $w$. It is a lamination of $\Delta^\circ\setminus\overline Z$ by level sets of a continuous function.":

> Hausdorff continuous off a countable set of indices, disjoint off the collision set, and contained there in the
> levels of a continuous function $w$. ($L_t$ can be a proper part of $\{w=t\}$, which may contain open sets.
> ``Lamination'' is used here and below only for such a family; we do not claim a local product structure.)

**S8d.** Replaces item (i):

> \item[(i)] \emph{Every continuous level function without extrema occurs, for abstract nested sets.} Let $l$ be
> continuous on $\Delta$ with $l(\Delta)=[0,1]$ and without local extrema in $\Delta^\circ$, $M_n=n-1$, and let $U^n_m$
> be the interior of the closure of $\{z\in\Delta:l(z)>m/n\}$. Then $Z\cap\Delta^\circ=\emptyset$, $w=l$ and
> $L_t\cap\Delta^\circ=\{l=t\}\cap\Delta^\circ$. For example $l$ can be an affine function of $y-f(x)$ with $f$
> continuous and nowhere differentiable; then no $L_t$ is a leaf of a Lipschitz foliation. (We do not claim that such
> layers come from a square-free curve.)

**S8e.** Replaces "The thin rings of Proposition~\ref{prop:nonroundfree} are square-free and give, after rescaling to the scale of the ring, $L_t=\Gamma^*$ for all $t$.":

> The arms in thin rings of Proposition~\ref{prop:nonroundfree} are square-free and give, for $N\to\infty$ (so that the
> width of the ring tends to $0$ while its diameter is fixed), $L_t=\Gamma^*$ for all $t$. (They are arms; no
> square-free Jordan curve with such rings is known.)

### S9. Section D

Replaces "Gap 3 is therefore reduced to the following four points, none of which is settled here.":

> The following four points remain between this and a statement about all blocks; none of them is settled here.

Replaces "thin collapse (all layers converge to one $\Gamma^*$; square-free examples exist by Proposition~\ref{prop:nonroundfree}), fat collisions (example (ii)), or a dense $Z$.":

> thin collapse (all layers converge to one $\Gamma^*$; square-free \emph{arms} of this kind exist by
> Proposition~\ref{prop:nonroundfree}), fat collisions (example (ii), for abstract nested sets), or a dense $Z$. If
> the relative areas $4^{-j_n}$ of the layers in Corollary~\ref{cor:ownlayers} tend to $0$, the limit in a disc of
> fixed relative size carries no area at all.

Replaces (G4) "the rigid direction field need not be tangent to the leaves (Cantor example in Section~A).":

> we cannot conclude that the leaves are tangent to the rigid direction field. The Cantor example in Section~A shows
> that equality of directions almost everywhere is not enough; it is excluded if (L) holds at all tangent points,
> but Theorem~\ref{f:combine} gives (L) only at crossing ones, and there may be too few tangent points.

In (G2) and in the text before (G1) "differentiable with ∇w ≠ 0 almost everywhere and lies in W^{1,1}_loc" is correct; by S3b "almost every point is a crossing tangent point, and w ∈ W^{1,1}_loc" is enough.

## 3. Not checked

- The proofs of the cited manuscript statements (`thm:strip`, `lem:measrigid`, first part of the proof of `thm:peaks`, `prop:nonroundfree`). For the last one I used only the statement.
- The original papers: Gehring–Lehto, Calderón, Stepanov, Saks IV.9.6 were compared with my knowledge of the statements, not with the texts. Manfredi: see S5.
- The heuristic paragraph at the end of Section B beyond S7; it proves nothing and nothing depends on it.
- Whether blocks of a square-free curve can produce examples like (i), (ii). The text does not claim it.
- `notes.md` was read as a guide only; its wording needs the same changes (S1, S4, S7, S9).
- The replacement texts are mine and have not been read by a second person. S2, S3b, S3d and S4 contain new arguments and should be.
