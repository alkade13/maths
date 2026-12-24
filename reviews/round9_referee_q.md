# Round 9, referee Q: convergence to a circle and structure of transit arcs (`t4.tex`, `t2.tex`)

Object: `t4.tex` and `t2.tex` as of 24 December, 17:10 (md5 365947580fff…, b5b092f7726b…). Independent check in a clean context; I wrote none of it, and I did not read `notes.md`. Taken as given: the statements of `t1.tex` (`lem:tr-sign`, `thm:tr-A`, `cor:tr-packet`, `cor:tr-ring`, `thm:tr-C`) and of `lem:cx-square`, `lem:cx-four`. At every use I checked their hypotheses.

**No FATAL item. All proofs of the lemmas and theorems are correct, with all constants.** The gaps are in the statements and the text around them. Two matter:

- **Q1.** The hypotheses of `cor:tr-J3` can never hold for infinitely many k. The corollary is true but empty. The true statement is stronger: this case does not occur (proof below). The list (R1) changes accordingly.
- **Q2.** `thm:tr-dexp` is not an example for `thm:tr-D`, because its arc is not a graph up to ρ = X. So neither the hypotheses of `thm:tr-D` nor the sentence "the form of this law is right" is covered. A short perturbation argument repairs this.

## 1. Verdicts

| Item | Verdict | Remark |
|---|---|---|
| `lem:tr-two` | PASS | signs, both sizes, scaling factor 1, prolongation, exhaustion by compact intervals. "Either … or" is not exclusive; the proof of `thm:tr-geo` is compatible with this |
| `thm:tr-geo` | PASS | all inequalities checked; squares certified, see section 3 |
| Smallest number i+n+2 (asymptotics; 21, 11, 7, 6) | PASS | recomputed |
| `rem:tr-geonum` | PASS | squares reproduced and certified; the last sentence is a sampled search, as it says |
| `thm:tr-dexp` | PASS | mirror image, monotonicity, range 1 < P ≤ 1.01 |
| Text after `thm:tr-dexp` | GAP (wording) | Q4 |
| "Can these coils be removed?" | GAP (wording) | Q5 |
| Constants before `thm:tr-B` | PASS | η ≤ 0.02203, η' ≥ 0.0179, W ≤ 12.70 A, L ≤ 2π·2.02 A for all K ≥ 0 |
| `thm:tr-B` (1), (2) | PASS | Steps 1 to 4, see section 2 |
| `thm:tr-D`, statement and proof | PASS | Steps 1 to 3, see section 2 |
| Sentence after `thm:tr-D` | GAP (false as written) | Q3 |
| `thm:tr-D`, "by Theorem `thm:tr-dexp` the form of this law is right" | GAP | Q2 |
| `rem:tr-radial` | GAP (edge case) | Q6; the argument with `thm:tr-A`(3) is correct |
| `lem:tr-few` | PASS | |
| `cor:tr-J1` (1), (2), last claim | PASS | uniform in the centre; wording Q7 |
| `cor:tr-J2` | PASS | uniform in the centre; wording Q7 |
| `cor:tr-J3` | GAP | Q1; the conclusion also forgets the two inner turns that its proof mentions |
| (R1) | GAP (overclaim) | Q1, Q8 |
| (R2), (R4) | PASS | |
| (R3) | GAP (incomplete) | Q8 |

Citations: `thm:O`, `cor:arc`, `thm:hairpin`, `cor:turns` say what is used here. `thm:trim` is reported incompletely (Q5).

## 2. The delicate points

**`thm:tr-B`, Step 1.** `thm:tr-A` with u_s = u_0 = u: α+W < α' ≤ u; u < τ because F(u) ≤ X/2 < F(τ-ω); (b) is the hypothesis of the step. v_X is attained since F is continuous from the right, and v_X ≤ τ-ω. Both uses of (1) are at levels ≥ u-ω. The contradiction needs 2L₁ > 2πA, which holds.

**Step 2.** The integration, the telescoping and the sign of h are right. (1+1/η') ≤ 61 gives 0.00872 ≤ 0.0088, and 63ε = 0.0090 ≤ 0.0091. The levels used are ≥ u₁-2l ≥ u₁-L ≥ α.

**Step 3.** Correct. For w < u₀ the inequality is known only on the half-open interval (w,u₀]; the right continuity of F is what is needed at w-L. The hypotheses of `cor:tr-ring` hold: 40/41 < 0.98, u₁-u₁' = w-u_n+2β+ω lies in (0,l'], u₁' ≥ α+3β+ω, u₁'+l+l' = u_n-2β-ω ≤ u₀, and σ = 1/100.

**Step 4.** The recursion for z is correct, also if z(u-L) < z(α'-l). The iteration uses the levels u₀-(k-1)L ≥ α', k ≤ i, as the statement says.

**`thm:tr-D`, before Step 1.** The largest slow level exists (closed, bounded set), and P₀ < X/2 strictly, so equality D₀ = εP₀ holds.

**Step 1.** For fixed θ₀ the case − is available for all i at the same time. The intervals [i-1,i+3] cover every turn at most four times. 0.1456/ε = 1019; 0.6067·7000² = 2.973·10⁷; times W this is 3.78·10⁸A < I-i₁+1. The levels stay above α₂.

**Step 2.** The four monotonicity relations and the averaging over one turn are correct; 2π·1.97 = 12.38. The sum over q uses only levels ≥ u₀-2πn₁. ΣR_{n+q}-R_{n+q+J} ≤ J R_n is correct.

**Step 3.** The second summand is ≤ P(u₀-iL)-P(α'-l) because u₀-iL ≥ α'. The start value is y_n ≤ 0.227 < 1/2. The letter i is already used for the pattern; call it i' here.

**Corollaries, uniformity.** A(γ,X) comes only from n(γ,√(2X)), which does not know the centre. γ may pass the disc many times: each statement is about one subarc, and its pieces are disjoint subarcs of γ, so the count is right. That the arc must be ordered on its *whole* part from the packet to the distance √X is contained in the hypotheses of (1), (2) of `cor:tr-J1`, but it is not said in words (Q7).

**Consistency with the paper.** No contradiction. Logarithmic spirals have ρ_* = 0, and `thm:tr-geo` needs ρ_* > 0. The coils Γ_T converge doubly exponentially. `cor:turns` bounds only the part before the last stage. In `cor:arc` the coils are ordered about p_k only up to distances O(R_k), so Q1 does not touch it.

## 3. Numerical check of `thm:tr-geo`

Own script (90 digits; Krawczyk operator with arb, 300 bits; not in the repository). For the smallest numbers (i,n) of the theorem, h₀ = 0.02 and β = 0.1, 0.25, 0.5, 1, and h₀ = 0.001, β = 0.5: the sign is + at θ₀ = 0 and − at θ₀ = -2πn, and the square in between lies on the arc and is **certified** (existence of a true zero near by). Example β = 1/2, h₀ = 1/50, ρ_* = 1, N = 7, pattern (3,4), side 1.5445471·10⁻⁴:

    θ0 = -8.3405631011249175152733365197457356336251470210656
    θ1 = -27.190118998811524194111542063407054806945105307569
    θ2 = -33.473458760696636541769036824171010382067813404848
    θ3 = -8.3407175319778716585027093900542703298957489404712

The four squares of `rem:tr-geonum` checked (β = 1/2 (1,2); β = 1 (1,2), (2,3); β = 1/4 (2,3)) are certified too. So "not certified" can be deleted there, if the script is added.

## 4. Gaps and replacement text

**Q1 (`cor:tr-J3`).** Replace the corollary and its proof by:

> \begin{corollary}[no concentrated area on ordered arcs to a fixed distance]\label{cor:tr-J3}
> Let $\gamma$ be a Jordan curve without inscribed squares, $X>0$ and $a>0$. There is $r_0>0$ such that no arc of $\gamma$ about any point $x$ as in Corollary \ref{cor:tr-J2} sweeps an area $\ge a$ in $|z-x|\le r_0$.
> \end{corollary}
> \begin{proof}
> Suppose that there are such arcs $\Lambda_k$ about $x_k$ with $r_k\to0$ in place of $r_0$. Let $I_k$ be the part of $\Lambda_k$ in $|z-x_k|\le r_k$. It is an initial part, and it makes at least $\frac{a}{\pi r_k^2}$ turns about $x_k$. The rest of $\Lambda_k$ has diameter $\ge\sqrt X-r_k$. So the length of the parameter interval of $\Lambda_k$ is bounded below, and that of $I_k$ tends to $0$. After passing to a subsequence, all $\Lambda_k$ run from the inside to the outside in the same direction of $\gamma$, and the $I_k$ converge to one point of $\gamma$. So for large $j,k$ either $I_j\subset\Lambda_k$ (if $\Lambda_k$ begins first) or $I_k\subset\Lambda_j$.
>
> (*) \emph{Let $I$ be a subarc of $\Lambda_k$ in a closed disc about $y$ with $x_k$ not in its interior. Then $I$ makes less than two turns about $y$.} Otherwise $I$ has two different points on the ray from $y$ in the direction $y-x_k$. They have the same direction from $x_k$, and the same level, since $I$ is in a half plane bounded by a line through $x_k$. But $\Lambda_k$ is a graph.
>
> Fix a large $k$, let $d_k>0$ be the distance of $x_k$ from $\Lambda_k$, and then let $j$ be so large that $r_j<\frac{d_k}{100}$. A disc of radius $1.01r_j$ about $x_j$ that contains a point of $\Lambda_k$ does not contain $x_k$. So $I_j\subset\Lambda_k$ is impossible by (*). Hence $I_k\subset\Lambda_j$. By (*), with $j$ and $k$ exchanged, $|x_j-x_k|<r_k$. So $I_k$ is in $|z-x_j|\le2r_k$, and the area that it sweeps about $x_j$ is at least $a-r_k^2$. By Corollary \ref{cor:tr-J2}(2) $\Lambda_j$ has a largest slow level $u_0$, with $|z-x_j|\le1.01r_j$ below it. By Theorem \ref{thm:tr-B}(1) with $r=2r_k$ the levels above $u_0$ sweep at most $2\cdot10^5A\,r_k^2$ in $|z-x_j|\le2r_k$. As $k$ is large, the part of $I_k$ at levels $\le u_0$ sweeps at least $\frac a2$ about $x_j$. It is in $|z-x_j|\le1.01r_j$, so it makes more than two turns about $x_j$. This contradicts (*) for $\Lambda_k$.
> \end{proof}
> So the ring of Corollary \ref{cor:tr-J2}(2) can occur on $\gamma$, but not at arbitrarily small scales with a fixed area and a fixed $X$. If the distances $\sqrt{X_k}$ up to which the arcs are ordered tend to $0$, it can occur at all scales without squares near by (Corollary \ref{cor:arc}).

(If the author prefers to keep the old text: "all of them except for at most half of them at the outer end *and two at the inner end*", and a sentence that the hypotheses are not satisfiable for infinitely many k.)

**Q2 (example for `thm:tr-B`(2) and `thm:tr-D`).** `thm:tr-D` needs a graph (K = 0) with P(τ) ≥ X > P(α')/0.49. The arc of `thm:tr-dexp` is a graph only up to P = 1.01; after that the level is constant. Add after `thm:tr-dexp`:

> \begin{remark}[graphs]\label{rem:tr-graph}
> For every $T$ and all $M\ge M_0(T)$ the graph of $P(\theta)=1+\kappa^{2^{T-\theta}}$, $0\le\theta\le T$, $P(\theta)=(1+\kappa)e^{M(\theta-T)}$, $T\le\theta\le T+\frac{\ln4}M$, contains no four vertices of a square. For large $T$ it satisfies the hypotheses of Theorem \ref{thm:tr-D} with $X=2.1$, $A=1000$.
> \emph{Proof.} Suppose there are squares $Q_M$ for a sequence $M\to\infty$. The arcs converge to $\Lambda_T$ (cut off at $|z|^2=4(1+\kappa)$), in $C^1$ on each of the two pieces. By Theorem \ref{thm:tr-dexp} the $Q_M$ shrink to a point. If all four vertices are on one of the pieces, all chords have nearly the same direction, which is false for adjacent sides. So they shrink to the corner. Magnify such that the largest distance of a vertex from the corner is $1$. In the limit the vertices are on two perpendicular rays from $0$. These contain no four vertices of a square, so the limit is a point $\ne0$, and all vertices are on one piece, a contradiction. \qed
> \end{remark}

and after `thm:tr-D` write "By Remark \ref{rem:tr-graph} the form of this law is right" instead of "By Theorem \ref{thm:tr-dexp} …". Logarithmic spirals P = e^{Mθ} with large M satisfy `thm:tr-B` without a slow level.

**Q3 (sentence after `thm:tr-D`).** As written it says that all turns but a bounded number are in an annulus of width exp(-c2^{N/J}), N being their own number. This is false: to get the factor 2^{-2^k} one has to leave out n₀+kJ outer turns. Also J depends on the arc. Replace by:

> So if one leaves out the $n_0+kJ$ outermost turns of the ring and at most three at the inner end, all other turns are in an annulus of relative width $2^{-2^k}$. Here $n_0$ depends only on $A$, and $J$ can be replaced by the bound $4.1\cdot10^8A$. In particular the inner half of a ring of $N\ge4n_0$ turns is in an annulus of relative width $\exp(-c\,2^{cN})$, $c=c(A)>0$.

**Q4 (after `thm:tr-dexp`).**
- T is an angle. "any number of turns …, also T ≥ R^{-2} turns at the scale R" → "any number of turns in a round ring, also $T/2\pi$ turns with $T\ge R^{-2}$ at the scale $R$".
- "is already a germ of the kind asked for" → "is already an embedded line of the kind asked for".
- Replace the last two sentences of "Consequence" by: "Theorem \ref{thm:tr-geo} shows that exact geometric convergence $e^{\beta\theta}$ is too slow for every $\beta$. Theorem \ref{thm:tr-D} below shows, for monotone graphs that double their $\rho$ within a bounded number of turns, that the convergence has to be at least doubly exponential, as in the example."

**Q5 ("Can these coils be removed?").**
- First list of hypotheses, replace by: "$\gamma$ is a germ at $x_0$ without squares near $x_0$; there are disjoint discs $D_k$ with centres $p_k\to x_0$ and radii $\ge2R_k$, in which $\gamma$ is exactly the coil with its two rays; $\sum R_k<\infty$; finite length outside the discs $B(p_k,2R_k)$; and the non-resonance condition \eqref{eq:NR}."
- "If another vertex is outside D_k": add "(take the largest disc $D_k$ that has a vertex on its new cap)".
- Replace "By Theorem \ref{thm:tr-D} the inner turns of every monotone transit arc without squares are very close to a circle, so the first half of the argument works" by: "Under the hypotheses of Theorem \ref{thm:tr-D} the inner turns of one strand are very close to a circle. If this holds for both strands of a coil, with the same circle, the first half of the argument works."

**Q6 (`rem:tr-radial`).** With ω > 0 the condition A ≥ 1000(K+1) fails for A = 1000. Write: "Then Theorem \ref{thm:tr-B} holds for every small $\omega>0$ if $A\ge1050$, …". The proof should also say that `cor:tr-ring` in Step 3 is used with the conclusion (3) of `thm:tr-A`, which its proof gives.

**Q7 (corollaries, wording).** Add before `cor:tr-J1`:

> In all these corollaries the arc $\Lambda$ is ordered about $x$ on its whole length, from the packet up to the distance $\sqrt X$, and $X$ does not depend on the packet. Nothing is said about arcs of $\gamma$ that pass through the packet and lose the order about $x$ before this distance. Other passages of $\gamma$ through the same disc play no role. The proofs use only that $\Lambda$ contains no four vertices of a square, not that $\gamma$ has none. If $\Lambda$ is ordered with decreasing level, apply complex conjugation.

The last but one sentence also makes the hypotheses of `cor:tr-J1`, `cor:tr-J2` satisfiable by known examples (Q2); with "γ without inscribed squares" they are conditional on a curve that is not known to exist. In `cor:tr-J2` add "continuous" before "nondecreasing". In the last claim of `cor:tr-J1`, "K, C, t̄₀ ≥ 1" is no loss, but say "(a $0$-increasing arc is also $2\pi$-increasing)".

**Q8 (list of remaining arcs).** (R1) claims too much: `thm:tr-D` gives only an *upper* bound for the width (faster convergence is not excluded), only for graphs, and only if ρ doubles within a bounded number of turns. For ω > 0 only the geometric estimate of `thm:tr-B` is proved. Replace (R1) by:

> \item[(R1)] \emph{The inner last stage.} The inner ring of an ordered arc. By Corollary \ref{cor:tr-J3} it carries no concentrated area at small scales if the arc is a graph and is ordered up to a fixed distance. If this distance tends to $0$, it is left: Theorem \ref{thm:tr-dexp} shows that it occurs without squares, with any number of turns. For monotone graphs whose $\rho$ doubles within a bounded number of turns the convergence is at least doubly exponential (Theorem \ref{thm:tr-D}); so in this case we know more about the last stage of Corollary \ref{cor:turns}. For $2\pi K$-increasing arcs, $K>0$, we have only the geometric estimate of Theorem \ref{thm:tr-B}.

Add to (R3): "Packets of uneven pitch on $2\pi K$-increasing arcs that are not graphs are covered only by Theorem \ref{thm:tr-B}; we have not stated Corollaries \ref{cor:tr-J2}, \ref{cor:tr-J3} for them."

## 5. Not checked

- The proofs in `t1.tex` and `part1.tex`; `t3.tex`.
- The proofs of `thm:O`, `thm:trim`, `thm:hairpin`, `cor:turns`, `thm:S`.
- `thm:tr-B` and `thm:tr-D` numerically: with A ≥ 1000 and more than 5·10¹¹ turns this is not possible in a direct way.
- The replacement proofs in Q1 and Q2 are mine; they need a check by somebody else.
- LaTeX: the new text was not compiled.
