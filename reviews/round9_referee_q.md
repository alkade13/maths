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

---

# Second part: `t5.tex` (shape of single round coils, the core)

Object: `r9/me/t5.tex` as of 24 December, 19:38, with the sources in the manuscript and in `r9/me/t1.tex`, `t2.tex`, `t4.tex`. I wrote none of `t5.tex`. It uses `cor:tr-J2`, `thm:tr-B`, `thm:tr-D`, whose original forms I refereed above. The remark with a steep graph (`rem:tr-graph`) is my own repair Q2; the example in T3 uses the same argument and should be checked by somebody else.

**No FATAL item. The corollary and its constants are correct for the coils that satisfy its hypotheses.** But the hypothesis p_k ∉ σ_k excludes the coil that the text names first, Fermat's spiral (T1), and the sentences after the corollary claim more than it gives (T4 to T6).

## 1. Verdicts

| Item | Verdict | Remark |
|---|---|---|
| Introductory sentences | PASS | `cor:tr-J3` indeed does not apply to shrinking discs |
| `cor:coilshape`, hypotheses | GAP | T1 (the centre may lie on the coil), T2 (meaning of the integral, {P ≤ X_k/2} not empty) |
| `cor:coilshape`, proof | PASS under T1, T2 | see section 2 |
| Can (a), (b), (c) be satisfied? | yes, but not by Γ_T with its radial rays | T3 |
| "So single coils with an even pitch … cannot carry the area, if they leave their disc within a bounded number of turns" | GAP (overclaim) | T4 |
| "like those of `thm:tr-dexp`, and those exist" | GAP | T3 |
| Does this close (O1'), item (1) | GAP (overclaim) | T5 |
| item (2) | GAP (wording) | T5 |
| item (3) | GAP (incomplete) | T5 |
| `rem:core` (i) | PASS | also the reason: (1+√2)² = 3+2√2 |
| `rem:core` (ii), "three cases" | GAP (wording) | T6 |
| `rem:core` (iii) and the last three sentences | GAP (overclaim) | T6 |

## 2. What was checked in the proof

- **m/2 → m/4.** The subarc from the first point to v_n consists of parts of Λ⁺, Λ⁻ and of the rest. On each Λ^± the angle is monotone, so the modulus of the area of a part is at most what the whole arc sweeps. By (c) everything outside |z-p_k|² ≤ X_k/4 is o(1). So one arc sweeps ≥ m/4-o(1). It does not matter if the two arcs overlap.
- **Chord term.** By (b) the arc has a point with |z-p_k|² ≤ X_k/2. So all points of D_k have distance ≤ 2 diam D_k from p_k, and the term is O((diam D_k)²). "const" is 2.
- **`cor:tr-J2`.** Its proof uses γ only through n(γ,√(2X)), and this only through `lem:tr-few`, to get \eqref{eq:tr-M}. All other steps use P(τ) ≥ X, P(α) ≤ X/2, r² ≤ X/4, A ≥ 1000 divisible by 50, and that Λ has no square. So (b) replaces the Jordan curve completely. r² = X_k/4 is allowed.
- **Case (1).** 5·10⁴A r² ≤ 1.25·10⁴A (diam D_k)² → 0, as A does not depend on k. Correct.
- **Constants.** π·1.02/4 = 0.8011 ≤ 0.81. (m/4)/(0.81X_k) = 0.308 m/X_k ≥ m/(4X_k) with room for the o(1). The number of turns tends to ∞, and n₀+5·10⁸A+3 is fixed. Correct.

## 3. Gaps and replacement text

**T1 (the centre).** The core of Fermat's spiral passes through its centre. So for such a coil p_k ∈ σ_k, and the corollary, as stated, says nothing about it. The proof does not need p_k ∉ σ_k. Replace "a point $p_k\notin\sigma_k$, a number … and two subarcs $\Lambda_k^\pm$ of $\sigma_k$" by:

> a point $p_k$, a number $0<X_k\le(\diam D_k)^2$ and two subarcs $\Lambda_k^\pm$ of $\sigma_k$ that do not contain $p_k$,

and add to (c): "(If $p_k\in\sigma_k$, the integral is over $\sigma_k\setminus\{p_k\}$.)" In the proof, after the formula for the area: "If $p_k\in\sigma_k$, leave out a small arc about $p_k$ and let it shrink to $p_k$. Its signed area tends to $0$, since $\sigma_k$ is Liouville regular."

**T2 (the integral).** `prop:where`(2) allows arcs σ_k that are only Liouville regular. That their primitive is ½∫|z-p_k|² d arg is not explained. It is clear for finite p-variation, p < 2 (Young integral), which is the case used in the paper. Replace the first sentence of the corollary by:

> Let $\gamma$, $D_k$, $\Gamma$, $\sigma_k$ and $m$ be as in Proposition \ref{prop:where}{\rm(2)}, and let every $\sigma_k$ have finite $p$-variation for some $p<2$, for example finite length.

In (a) add "$P(\alpha)\le\frac12X_k$". (Otherwise the supremum in (b) is over the empty set. The chord term in the proof needs a point with this property.) In the proof replace the bracket "(If $p_k\notin D_k$, …)" by: "(The difference is half the area of the parallelogram spanned by the end points relative to $p_k$. By (a) $\sigma_k$ has a point at a distance $<\diam D_k$ from $p_k$, so all its points are at distances $\le2\diam D_k$.)"

**T3 (examples).** Similar copies of Γ_T with their radial rays do **not** satisfy (a): there the graph ends at P = 1.01R_k², and the ray has constant level. So "like those of Theorem `thm:tr-dexp`, and those exist" does not show that the hypotheses can hold. With steep exits they can. Add after the corollary:

> \begin{remark}[examples]\label{rem:coilex}
> There are coils without squares that satisfy {\rm(a)}, {\rm(b)}, {\rm(c)} and carry any amount of area. In $\Gamma_T$ replace the two rays by the graphs $|z|^2=(1+\kappa)e^{M\psi}$, $0\le\psi\le\frac{\ln5}M$, which begin at $\pm\sqrt{1+\kappa}$ and continue the arms outwards, with the angle in the same direction as on the arms. For $M\ge M_0(T)$ the new arc $\Gamma_T^M$ has no four vertices of a square: a square on it has a vertex on a new piece, so the proof of Remark \ref{rem:tr-graph} applies, with Theorem \ref{thm:O} and two corners. Let $\sigma_k$ be similar to $\Gamma_{T_k}^{M_k}$ with the factor $R_k\to0$, in the disc of radius $\sqrt{5(1+\kappa)}\,R_k$, $T_k\ge R_k^{-2}$ and $M_k\to\infty$. Take $X_k=4.1R_k^2$. Each strand sweeps an area $\ge\frac12$ in $|z-p_k|^2\le1.01R_k^2<\frac14X_k$, the parts with $|z-p_k|^2>\frac14X_k$ sweep $O(R_k^2)$, and $\arg(z-p_k)$ is constant on the tip. Whether such coils can be in a Jordan curve without squares is the question {\rm(O1$'$)}.
> \end{remark}

(X_k = 2.1R_k², as in `rem:tr-graph`, is not enough here: (c) needs the ring below X_k/4.)

**T4 (consequence).** The sentence is false as written. "Leave the disc within a bounded number of turns" is weaker than (b) with (c). An exit to 1.5 times the radius of the packet does not double |z|² twice, and an exit that is not ordered, or is exactly radial, is not covered by (a). Correct for all three examples: under (a), (b), (c) `thm:tr-D` excludes them also in thin rings, since a constant fraction of the turns would have to lie in a doubly exponentially thin annulus. Replace the paragraph by:

> So consider coils both of whose strands, up to a part that carries no area, are ordered graphs about one centre, and that leave quickly to at least twice the outer radius of the part that carries the area: $\rho$ grows from $\frac12X_k$ to $X_k$ within a bounded number of turns, where the area is in $\rho\le\frac14X_k$. If such a coil has an even pitch (like Fermat's spiral), is logarithmic, or converges geometrically to a circle, it cannot carry the area. A strand of this kind that carries area converges at least doubly exponentially to a circle. Such coils without squares exist (Remark \ref{rem:coilex}). For exits that are exactly radial, as in $\Gamma_T$ itself, we have only the statements of Remark \ref{rem:tr-radial}.

**T5 (does this close (O1')).**
- Item (1): "They can only be excluded by trimming them" is not proved; one could also look for squares that link the coils with the rest of the curve. Finitely many coils may stay untrimmed. Replace by:

> \item[(1)] The coils that are left have no squares by themselves. So no argument that uses one coil alone excludes them. The method that we have is to trim them, all but finitely many at the same time. For similar copies of $\Gamma_T$ (with radial rays) this is Theorem \ref{thm:trim}, under its hypotheses, in particular \eqref{eq:NR}. For a general coil with doubly exponential convergence it is open whether the shortened coil has no squares.

- Item (2): `cor:chain` says that linked families exist on every such curve. It does not say that the sets to be avoided are everything, and in the known exact pattern (`thm:chain`, `cor:simul`) simultaneous trimming creates no squares between the coils. Replace by:

> \item[(2)] In resonant positions squares can follow the cap of a coil all the way around, so \eqref{eq:NR} can fail. By Corollary \ref{cor:chain} linkage across all scales does occur on a curve without squares that has such a family of discs. In the known exact pattern (Theorem \ref{thm:chain}) no square between the coils appears if they are trimmed together (Corollary \ref{cor:simul}), but squares that use the arcs between the discs can appear. The general case is open.

- Item (3): the list of what is not covered is incomplete. Replace by:

> \item[(3)] Corollary \ref{cor:coilshape} is about round coils whose strands are graphs with nondecreasing radius and leave quickly to twice the radius of the ring. Not covered are: strands that run back, for example two strands that are closed at both ends in a narrow corridor (Remark \ref{rem:cx-narrow}); exits that stay near the ring, or are radial or not ordered; coils for which every doubling of $\rho$ takes more and more turns; and turns that are not round.

**T6 (`rem:core`).** The three cases are not a complete list (the narrow corridor of `rem:cx-narrow` is a fourth, and packets with other laws are not discussed). In (ii) the source for the range that grows with N is `cor:tr-packetin`, and the last 3¾ turns are missing. In (iii) the cap is known only for Γ_T. "never stops turning … impossible in a bounded number of turns at a fixed distance" mixes two statements. The last sentence holds only for arcs that are ordered up to a fixed distance; packets in shrinking discs are not excluded by `cor:tr-packet` alone. Replace the text from "How can" on by:

> How can two arms be joined at the inner end of a round packet? We know the following. (i) \emph{The core of Fermat's spiral.} The packet $\pm\sqrt{cu}\,e^{iu}$ is continued down to $u=0$, where the arms meet at the centre. There is no square. So the inner end alone is no obstruction. Theorem \ref{thm:cx-fermat}(2) does not contradict this: it is about arms up to the outer radius $R=\sqrt{cU}$ that are joined at a distance $>R/(1+\sqrt2)$ from the centre, and in Fermat's spiral the turns go on below this distance. (ii) \emph{Any other join of a Fermat packet} with at least $3\frac34$ turns, on a curve without squares, must by the same theorem reach inside this distance, or come between the turns again, up to the last $3\frac34$ turns. If an arm goes on inwards as an ordered arc, it goes on turning, in a range of distances that grows with the number of turns (Corollary \ref{cor:tr-packetin}). (iii) \emph{Strands that converge doubly exponentially to a circle} can be joined by a cap at once in the example $\Gamma_T$; for other strands of this kind we have not proved this.
>
> The outer end is different. If an ordered arc without squares contains a packet of $N$ turns of comparable pitch, then it makes at least $c\,N$ turns between $|z|^2=\frac X2$ and $|z|^2=X$, for \emph{every} $X$ that it reaches beyond the packet (Corollary \ref{cor:tr-packet}), whatever the core is. A Jordan curve makes only a bounded number of turns at a fixed distance. So for ordered arcs that reach a fixed distance, packets of comparable pitch with $N\to\infty$ are excluded by the outer exit and not by the core (Corollary \ref{cor:tr-J1}). In discs that shrink one needs in addition a quick exit, as in (b) of Corollary \ref{cor:coilshape}.

## 4. Not checked

- The proofs of `prop:where`, `cor:chain`, `thm:chain`, `cor:cx-wide`; I used their statements.
- The example in T3 is mine. Its proof is by compactness and gives no value of M₀(T); it was not tested by an exact computation.
- LaTeX: the new text was not compiled.
