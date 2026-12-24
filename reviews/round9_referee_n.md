# Round 9, referee N: closing a round packet at its outer end (labels `cx-*`)

Object: the three LaTeX files `part1.tex`, `part2.tex`, `part3.tex` of the round 9 "exit" folder, state of 24 December, before insertion in the manuscript. Independent check in a clean context; I did not write any of it and did not read the author's notes or programs. **No FATAL item. All main theorems are correct as proved, except that `thm:cx-rough` omits a (superfluous) hypothesis of the theorem it uses (G1) and that `cor:cx-dich` has one uncovered end case (G2).** The other gaps are remarks that say more than is proved.

## 1. Verdicts

| Item | Verdict | What was checked |
|---|---|---|
| `lem:cx-square` (1)-(4) | PASS | all four moduli and arguments multiplied out; sign of δ = -arg((1+w)/(1-w)); strictness; (4) by maximising over M; 200000 random cases, no violation |
| `lem:cx-four` | PASS | see section 2 |
| `rem:cx-nondeg` | PASS | see also the simplification in G1 |
| `prop:cx-return` | PASS | (i) uses ℓ > λ+6π+β, β < π; E = c(δ-W); both sign patterns; c < 0; points of level < ℓ are on the arc because θ > ℓ on (s₀,s₁) |
| `thm:cx-fermat` (1) | PASS | odd multiple ϖ, reduction to ±π by the segment through 0 (sets {-π,π,-3π} and {π,3π,-π}); first return on A₋ (abs(W) = π) or on E (W ≤ -π/2); A₋ may be reached with any winding of E |
| `thm:cx-fermat` (2) | PASS | conjugation, c' = -c, λ = -U, inversion for ϖ. (For the conjugated path the rays are ±re^{-iU}; for the original one they are as printed; ϖ only changes sign) |
| text after `thm:cx-fermat` | PASS | |
| `rem:cx-consistent` | GAP (G3) | wording |
| `cor:cx-dich` | GAP (G2) | the case ℓ = u_in+T; all constants correct (sup of abs(δ)(ℓ-10)² found numerically: 34.99 ≤ 40) |
| `lem:cx-tube` | PASS | every constant recomputed, see section 3 |
| `thm:cx-far` and its proof | PASS | 220000^(1/3) = 60.37; the ends of E satisfy the upper bound for T ≥ 244141; β(0.1) = 0.1003 < 0.11 |
| text after `thm:cx-far` | PASS | b/125 ≥ b/130 |
| `thm:cx-corridor` | PASS | the condition "not all equal" is superfluous (G1); 0 < κ should be written |
| `cor:cx-wide` | PASS | all four patterns, G' and its distances to 0 and D; 11.18/0.95 < 11.8; 2arcsin(0.502·11.8p/Y) < 12p/Y |
| `cor:cx-annulus` | PASS | see section 4 |
| `thm:cx-rough` | GAP (G1) | (d) does not contain a hypothesis of the theorem that it uses; harmless |
| `rem:cx-narrow` | GAP (G4) | list of values correct; the sentence on the double strand needs a hypothesis |
| `rem:cx-thick` | GAP (G5) | "not the thickness" is false for `thm:cx-far` |
| `thm:cx-ring` | PASS | see section 5 |
| text after `thm:cx-ring` | GAP (G6) | exceptions and hypotheses omitted |
| `rem:cx-inner` (1) | PASS | |
| `rem:cx-inner` (2) | GAP (G7) | the thin corridor is not excluded |
| `rem:cx-inner` (3) | GAP (G8) | the list is not complete |

## 2. The degree argument (`lem:cx-four`)

- *Cut-off.* ξ·min(1,κ/abs(ξ)) is continuous (value 0 at ξ = 0), since M > 0. The b_k of the cut-off number are bounded by β everywhere, so (i) keeps all zeros of H_s in the open cube, for every s. The cut-off multiplies ξ by a positive number, so the sign of δ is not changed; this is used in `prop:cx-return` at s₀.
- *Connectedness.* Z₋, Z₊ are compact if E ≠ 0 on Z. O can be chosen with closure in [0,1]×(0,1)³ and away from Z₊. The boundary of O (relative to [0,1]×R³) then has no zeros, so deg(H_s,O_s,0) is constant: 1 at s = 0 by excision, 0 at s = 1. Correct. No connected component has to be followed.
- *End.* At E = 0 (ii) removes the cut-off, then x₂ = 2M-x₀ > 0 and the four points are z₀,…,z₃.
- *(i)-(iii) in the applications* (`prop:cx-return`, `lem:cx-tube`, `thm:cx-corridor`): verified each time. The upper end of the Λ_k is the point t* of the largest level, so θ_k(1)+ν_k ≥ max θ₀+2π > max θ₀+β (in the tube +0.27x̄). In `lem:cx-tube`, max θ₀ may be larger than the level at t_c; the proof allows this (it uses q = x(s) up to X in (ii)).
- *Vertices on the same arm, coinciding points.* A point ξ ≠ 0 gives a non-degenerate square, so four distinct points. The case ξ = 0 is excluded by injectivity in all applications.

## 3. Constants of `lem:cx-tube`

B(X) = X/200; B(T/2) = 43.75K+68.75; 13750/π = 4376.8; the interval for y has length ≥ 137 > 2π; 0.64⁴+2·0.371⁴+0.123⁴ = 0.20589; 2πS ≤ 0.00206x̄; 2·0.731⁴ = 0.57108, 0.463⁴ = 0.04596, sum - 1 = -0.176; 0.176·43.75 = 7.7, 0.176·68.75 = 12.1 > 3π. At t_c the value W₀ is exactly ±B, and x(t₂) > 0. 300000 random cases with the worst signs of W_k and b_k: max abs(ξ) = 0.780 (claimed < 0.81), ςE/c ≥ 0.055 at t_s, ςE/c ≤ -3.27 at t_c.

The symbol t₁ is used for a time and for a coordinate in the same proof. Suggestion: call the time in (a), (b) t_a.

## 4. `cor:cx-annulus`: index and signs

- A₊ has the level < u at its E'-end and > u at its E-end, so it increases towards E. A₋ starts at E with a level > u and contains u-10π, so it decreases. Correct.
- Let the second continuation on A₋ be θ+2πe, e = ±1. At θ+2πe = u+2πj the first index is j-e, in [-1,4], so abs(j) ≤ 4 is enough, and ρ = Y+jp-(D+ep). So D' = D+ep, and with ς = -1 the place of D in `cor:cx-wide` is taken by -D'. Correct.
- Check on explicit closed curves with E turning by 2πf and E' by 2π(1-f): D = fp, D' = (f-1)p.
- *Optional sharpening.* The proof gives the condition for D **and** for D+ep: each has abs ≤ (1/2+2ε)p or is within 4εp of ±p. For ε < 1/8 this leaves only D within 4εp of 0, -ep/2 or -ep. The present list also contains 3p/2 and 2p, which do not occur. For ε ≥ 1/12 the two intervals of the statement overlap, so the corollary is of interest only for smaller ε.

## 5. `thm:cx-ring`

z₃-z₀ = i(z₁-z₀), abs(L(v)) = √2·abs(v), contraction, the estimate of t(z₂), abs(τ) ≤ 2√2·τ_Γ < h₀, lower ends (3l+l/4 < 7l/2), upper ends, 5ε: all correct. The four points are not equal since y differs by about m_k l ≥ l on an injective path. Ellipse with axes 1.5 and 1: constants of the two estimates (for t(z₂) and b_k) at most 0.77 and 1.46 in 1500 random cases; 333 random corridors with random errors up to εp: 𝓔 changes its sign in all of them.

## 6. Attempts to refute; numerical tests

Own scripts, each below one minute.

1. *Fermat packets* (`thm:cx-fermat`(1)): 19 random exit arcs (corners smoothed), up to 79 % of the allowed height, running forward and back up to 6 radians, both signs of ϖ. The family was followed by continuation. In 17 cases it crossed E = 0 and gave a square with relative error < 10⁻¹²; the end values of E/c were δ > 0, δ-W < 0 (or reversed) as claimed. In two cases the numerical method failed (corner of the cut-off; divergence of Newton's method); they are no counterexamples, and I did not repeat them.
2. *Corridors* (`cor:cx-wide`): D/p = 0.7, 0.62, 1.4, -0.7, -1.4 with ς = 1 and 0.7, 0.62, 1.4, -0.7, -1.4 with ς = -1, arms perturbed by 0.02p. In all ten cases the signs of E at s₀, s₁ were as predicted and a square was found (one case needed a smaller step).
3. I looked for examples in which one hypothesis is violated by a limit case. This gave G2.

## 7. Hypotheses can be satisfied

| Statement | Example |
|---|---|
| `thm:cx-fermat`(1) | c = 1, u_in = 40, T = 15π/2, core of the spiral, E = half circle abs(z)² = U |
| `thm:cx-fermat`(2) | the same arms, E = half circle abs(z)² = u_in, outer ends joined in any way |
| `prop:cx-return`, `lem:cx-tube` | the path A₊EA₋ of the first and of the `thm:cx-far` example |
| `thm:cx-far` | c = 1, u_in = 1, T = 3·10⁵, core, E = half circle abs(z)² = b (0.016·T^(1/3) = 1.071 > 1). For this T the exit arc may go only 7 % of b-a beyond b |
| `thm:cx-corridor`, `cor:cx-wide` | p = 1, Y = 110, ρ = Y+θ/2π and Y+θ/2π-0.7, E turns by 1.4π |
| `cor:cx-annulus` | the same with E' turning by 0.6π (has a square); D = p/2, ε small, is a survivor of the list |
| `thm:cx-rough` | c = 1, u_in = 1000, K = 5, T = 10⁶ (0.98X = 1.0076·10⁶), arms ρ = θ and ρ = θ-1.4π, u = 2000, ε small |
| `thm:cx-ring` | ellipse, D = 0.7p, p small |
| `cor:cx-dich` | paths that return exist. I do not know a square-free one, so the double strand of the conclusion may be empty |

## 8. Gaps and replacement texts

**G1** (`thm:cx-corridor`, `thm:cx-rough`(d)). The theorem requires "not all m_k equal or not all σ_k equal"; (d) does not. The requirement is not needed: the four points are Λ(s) and Λ_k(t_k) on **one** injective path, with levels θ(s) and θ(s)-2πm_k, m_k ≥ 1, in the degenerate case. In `thm:cx-corridor` replace

> Let $\kappa<1$, $\beta=\beta_\kappa$, let $m_1,m_2,m_3\ge1$ be integers, not all $m_k$ equal or not all $\sigma_k$ equal, where $\sigma_1,\sigma_2,\sigma_3\in\{+,-\}$, and $m^*=\max m_k$.

by

> Let $0<\kappa<1$, $\beta=\beta_\kappa$, let $m_1,m_2,m_3\ge1$ be integers, $\sigma_1,\sigma_2,\sigma_3\in\{+,-\}$, and $m^*=\max m_k$.

and in the proof the part from "In the second case" to "So the square is not a point." by

> In the second case the level of $\Lambda_1(t_1)$ is $\theta(s)-2\pi m_1<\theta(s)$. So $\Lambda_0(s)$ and $\Lambda_1(t_1)$ belong to different parameters of the injective path $\Lambda$ and are different, a contradiction. So the square is not a point.

(The proof of `thm:cx-ring` refers to this argument; it works there with $y$ and $m_kl$.) In `thm:cx-rough`(d) replace "or they satisfy (a), (b) and the conditions on $D$ of Corollary" by

> or they satisfy, for some $p,\eps,\varsigma,D,Y$ as there, \textup{(a)}, \textup{(b)} and the conditions on $D$ of Corollary

**G2** (`cor:cx-dich`). For $\ell=u_{\rm in}+T$ the path may turn back at the end of the arc and come to the level ℓ again from below. Then θ > ℓ on (s₀,s₁) is false, and `prop:cx-return` does not apply. For ℓ < u_in+T the level is > ℓ after s₀ up to the first return, and the proof is complete. Replace

> Let $\ell\in[u_{\rm in}+7\pi,u_{\rm in}+T]$, $\ell\ge100$, and suppose that $\Lambda$ returns to the level $\ell$.

by

> Let $\ell\in[u_{\rm in}+7\pi,u_{\rm in}+T)$, $\ell\ge100$, and suppose that $\Lambda$ returns to the level $\ell$ after the arc.

and "$T\geq 7\pi$" by "$T>7\pi$".

**G3** (`rem:cx-consistent`). The full spiral shows that a square on A₊∪E∪A₋ need not exist, not that γ has none. And (1) of the theorem uses the weaker bound abs(z)² ≥ c·u_in also for ϖ and for κ. Replace the text by

> (1) The full spiral $\{\pm\sqrt{cu}\,e^{iu}:0\le u\le U\}$ has no squares (Theorem~\ref{thm:F}). Its core joins the inner ends of $A_\pm$ through $0$. So in (2) a lower bound for $|z|$ on $E$ is needed for a square on $A_+\cup E\cup A_-$; whether $\gamma$ has another square is a different question. The number $3+2\sqrt2$ is the ratio at which the circle through the vertices can pass through $0$.
>
> (2) In (1) the bound $|z|^2\ge c(u_{\rm in}+\frac{15}2\pi)$, instead of $|z|^2\ge cu_{\rm in}$, is used only to exclude that $E$ comes back along $A_+$. With the weaker bound the following is true.

**G4** (`rem:cx-narrow`). That both ends are closed in the same narrow corridor is only known if the inner end is also closed in the annulus. Replace "The case $D<\frac p2$ is the double strand: both ends of the strand are hairpins in the same narrow corridor. We do not know whether such a curve must have a square." by

> If $0<D<\frac p2$ and the inner end is closed in the annulus as well, then by Corollary \ref{cor:cx-wide} it is, up to the errors there, not the wider corridor that is closed at the inner end. So, up to these errors, $\gamma$ is a double strand: both ends of the strand are hairpins in the same narrow corridor. We do not know whether such a curve must have a square.

**G5** (`rem:cx-thick`). In `thm:cx-far` the exit arc may go up to $a+0.016\,T^{1/3}(b-a)$, which is proportional to the thickness b-a. For a thin ring with $T^{1/3}(b-a)<a$ this is less than what `thm:cx-fermat` gives. Replace

> For these the number of turns must be large (Theorem \ref{thm:cx-far}, Theorem \ref{thm:cx-rough}), and there it is the number $T$ of turns, not the thickness, that enters.

by

> For these the number of turns must be large, and the thickness enters again: in Theorem \ref{thm:cx-far} $|z|^2$ may exceed $a$ by $0.016\,T^{1/3}$ times the thickness $b-a$ of the packet (measured in $|z|^2$), and Theorem \ref{thm:cx-rough} is similar. For a thin ring this is more than Theorem \ref{thm:cx-fermat} gives only if $T^{1/3}(b-a)$ is large compared with $a$.

Also replace the title "thickness does not matter" by "thickness does not matter for exit arcs that stay near", and "Four turns are enough" by "Four turns (nearly periodic ones in Corollary \ref{cor:cx-wide}) are enough".

**G6** (text after `thm:cx-ring`). Replace the first sentence by

> So also in thin rings that are not round, if four turns have equal gaps up to $\eps p$ and $p$ is small enough (depending on $\Gamma$ and $\eps$), a corridor whose width is more than $\frac12(1+5\eps)p$ and not within $5\eps p$ of $p$ cannot be closed inside the thin ring, neither outside nor inside the packet (change the orientation of $\Gamma$ for the other end).

**G7** (`rem:cx-inner`(2)). If one corridor is very thin (D near 0 or ±p), the two corridors differ by almost p, but `cor:cx-annulus` gives no square. Replace the last sentence of (2) by

> So a packet with nearly periodic arms in an annulus of ratio $<1+\sqrt2$ (for $|z|$) that is closed in the annulus at both ends contains a square, if the curve winds around $0$, its two corridors differ by a fixed fraction of the pitch and neither of them is very thin, under the hypotheses of Corollary \ref{cor:cx-annulus}. If one corridor has width at most $4\eps p$, nothing is claimed.

**G8** (`rem:cx-inner`(3)). Missing are: corridors with abs(D) within 4εp of p (the other corridor is very thin); arcs that come back into the packet below the level u; and packets that leave the annulus outwards but do not satisfy the other hypotheses of `thm:cx-rough` (nearly Fermat, more than $2\cdot10^5(K+1)$ units of level or so). `cor:cx-dich` is about exact Fermat arms only. Replace (3) by

> (3) \emph{Which closed curves with a round packet are left?} Let a packet have two arms that are nearly periodic near one level $u$, over at least four turns. If no square is found by these results, then at every end of the packet one of the following holds: (i) the arc that joins the arms closes the narrower corridor, or the two corridors are equal up to the errors; (ii) one of the two corridors is very thin, that is, $|D|$ is within $4\eps p$ of $0$ or $p$, so that the arms form a thin double strand there (for exact Fermat arms see Corollary \ref{cor:cx-dich}); (iii) the arc comes back into the packet to levels below $u$ (above $u$ at the inner end) before it meets the other arm; (iv) it leaves the annulus of ratio $1+\sqrt2$, inwards, or outwards such that the hypotheses of Theorem \ref{thm:cx-rough} on the number of turns, on the law of the arms or on the distance are not satisfied.

## 9. Small points (no verdict)

- `thm:cx-fermat`(2), proof: write "the two rays $\{\pm re^{iU}\}$ (before the conjugation)".
- The display with ςE/c in the proof of `lem:cx-tube` is about 105 pt too wide.
- The files compile; the only undefined references are `prop:nonroundfree`, `prop:nonroundgen`, which exist in the manuscript. The two propositions are about one arm without closing arcs, as the text says; there is no contradiction (their gaps also change steadily).

## 10. Not checked

- The author's notes and programs; whether the results are new.
- Theorem `thm:F` and the two propositions cited, beyond their statements.
- `thm:cx-far` and `thm:cx-rough` on explicit curves: the number of turns is too large for my continuation. Only the constants and signs were tested.
- `thm:cx-ring` on a complete path with its closing arc; only the signs at both ends and the small squares were tested.
- Whether `cor:cx-dich` is false for ℓ = u_in+T; I found no curve, only that the proof does not cover it.
- The numerical tests are in floating point and prove nothing by themselves.
