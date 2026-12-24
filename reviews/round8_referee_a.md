# Round 8, referee A: from the approximations to the curve (`stage1.tex`)

- **Date:** 24 December 2026
- **Referee:** an AI with a clean context. I wrote none of this text. I formed my opinion before I read the author's notes. **Not a human specialist, and no substitute for one.**
- **Reviewed:** `stage1.tex`, sha256 `1858fccc…dc517` (115 lines; line numbers below refer to it), against `paper/manuscript.tex`, sha256 `80f1f0f4…d056`.
- **Severity.** *FATAL*: the statement is false or the proof cannot be saved. *GAP*: a step is missing or a hypothesis must be added; the repair is given in full. *MINOR*: one sentence repairs it.

## Verdicts

| statement | verdict | required change |
|---|---|---|
| `lem:closed` | **PASS** | none |
| `thm:transfer` (1) | **PASS** | m1 |
| `thm:transfer` (2) | **GAP (small)** | A1: assume ρ ≥ ½ |
| `cor:primitive` (1), (2) | **PASS** | m2, m3 |
| `cor:primitive` (3) | **GAP (small, in the old `lem:prim`)** | A2: make the path σ_n simple |
| `cor:primitive` (4) | **PASS** | A4: credit [AI2, Thm. 4.1] |
| `cor:ownlayers` (1) | **PASS** | |
| `cor:ownlayers` (2) | **PASS**, but it says less than it seems, and part of it is not new | A3 |
| `lem:koebe` | **PASS** | |
| `thm:scalefree` | **PASS** | A5: the sentence after it says too much |
| `ex:spurious` (a)–(d) | **PASS** | m8, m9 |

Nothing is FATAL. I could not break any statement. The main identity W_C − W_{C_ρ} = 1_S + W_q is right, and so is the equivalence "γ is LR if and only if F extends continuously" for |γ| = 0.

## Findings that need action

### A1 (GAP, small). `thm:transfer` (2), lines 21 and 25–26: ρ close to 0

The text allows 0 < ρ < 1. The interval I has length δ_ρ = log(1/ρ)/2π. For ρ < e^{−2π} ≈ 0.0019 this is more than 1. Then I covers the circle more than once, Φ is not injective on the sector over I, and the first factor in the display is not ≤ ω(ρ).

*The claim itself stays true*, but this proof does not give it. For small ρ, compare with ρ' = 0.1. Over a full turn the average of ℓ_{ρ'} is at most (log 10/2π)^{1/2}|Ω|^{1/2} ≤ 0.61|Ω|^{1/2}. The remaining part of each ray has length ≤ |Φ'(0)|·0.1/0.9² ≤ 0.07|Ω|^{1/2}. And ω(ρ) ≥ 0.99|Ω|^{1/2}. Nobody needs this case.

*Repair:* write in (2)
> "Let ρ ≥ ½, so that δ_ρ < 1. Put ω(ρ) = …"

and in the proof
> "As |I| = δ_ρ < 1, Φ is injective on the sector over I, and by Schwarz' inequality …"

### A2 (GAP, small). `lem:prim` (manuscript, line 455), used in `cor:primitive` (3), line 48

The proof of `lem:prim` follows σ to γ(t) and then the segment from γ(t) to the nearest point of γ_n. The segment can cross σ near γ(t), for example if σ spirals into γ(t). Then the path is not simple, and "the Jordan domain of γ_n[s_n,t_n] ∪ σ_n" is not defined. This is a real omission in the old lemma. It is harmless.

*Repair.* Replace the first three sentences of the proof of `lem:prim` (from "Start from an interior point" to "This gives arcs …") by:

> Let $m$ be an interior point of $\sigma$ and $x_n$ a point of $\gamma_n$ nearest to $\gamma(t)$. Then $x_n\to\gamma(t)$, and $x_n$ is the only point of $\gamma_n$ on the segment $T_n=[\gamma(t),x_n]$. Let $z_n$ be the first point of $T_n$ on $\sigma$, followed from $m$ towards $\gamma(t)$. The part of $\sigma$ from $m$ to $z_n$ and the segment $[z_n,x_n]$ form a simple path. Since $z_n\to\gamma(t)$ and $\sigma$ is an arc of finite length, the part of $\sigma$ after $z_n$ has length tending to $0$. Let $\gamma_n(t_n)$ be the first point of $\gamma_n$ on this simple path. A compact part of $\sigma$ without its ends has positive distance from $\gamma$, so $\gamma_n(t_n)\to\gamma(t)$, and $t_n\to t$ because $\gamma$ is injective. Proceed in the same way towards $\gamma(s)$. For large $n$ the two simple paths have only $m$ in common: they are parts of the arc $\sigma$, changed only close to its two different ends. Together they contain an arc $\sigma_n$ from $\gamma_n(t_n)$ to $\gamma_n(s_n)$ with interior disjoint from $\gamma_n$. The $\sigma_n$ converge to $\sigma$ as parametrised curves, and $\int_{\sigma_n}\lambda\to\int_\sigma\lambda$.

(x_n is the only point of γ_n on T_n, because the open disc around γ(t) with radius |x_n − γ(t)| contains no point of γ_n.) The rest of the proof then works: γ_n[s_n,t_n] ∪ σ_n converges uniformly as a parametrised Jordan curve to γ[s,t] ∪ σ, so 1_{W_n} → 1_W off the null set.

With this, `cor:primitive` (3) is complete. I checked the other steps:
- σ is a rectifiable arc because s, t ∈ G.
- Its interior is in Ω.
- For large n the point m is inside γ_n with winding number 1. So σ_n is a cross-cut of int γ_n, γ_n has the orientation of γ, and the sign is +.
- s_n and t_n stay in the window (t₀−δ, t₀+δ), so J ≥ osc_F.

### A3 (what `cor:ownlayers` really says). Lines 56–68

The proof is right. I checked the use of `thm:jump` and `thm:canon` (area π after scaling by factors → 1; the bound for J is symmetric in the sign; t₀ is a point where osc_F is too large; there the squares Q_n collapse). `prop:grid` is applicable, and c is absolute. Three points need a change of the text.

**(i) The second claim of (2) can be empty.** Its number is c ε η²/(r_n²(j_n+1)²) − 1, and nothing is known about j_n. If j_n ≥ const/r_n, it says nothing. The paper says this after `prop:blocks` ("unless j is at least of order 1/r_n"); the new text does not.

**(ii) A stronger statement without this defect is already in the proof.** At most 2r/h = 2^{j+2}/η of the M' indices have a chord piece longer than h. As M' ≥ c ε 4^j/(r²(j+1)²) and (j+1)²/2^j ≤ 9/4, the bad indices are a fraction ≤ 9r_n²/(cεη) → 0, *whatever j_n is*. So for almost all layers, ∂U_m is contained in γ except for segments of the chord shorter than η|U_m|^{1/2}. (Do not write "consists of subarcs of γ": for a curve that is not smooth, ∂U_m ∩ α_n is a compact set and need not be a union of subarcs.) This is the honest form of "γ itself has dense layers". It should be the statement.

**(iii) For an unspecified ε the statement already follows from Theorem `thm:W`.** Let |γ| = 0 and γ not LR. By `thm:W` and the proof of `cor:wind` there are arcs α_n of diameter d_n → 0 with ∫|Δ_{α_n}| ≥ c₀/2 over the points at distance ≤ 2d_n. For p off C the chord changes the argument by at most π, so |2πW_C(p) − Δ_{α_n}(p)| ≤ π. Hence ∫|W_C| ≥ c₁ > 0 for large n, and after a reversal ∫max(W_C,0) ≥ c₁/2. The proof of (2) uses nothing else. So "a square-free curve has, itself, blocks of arbitrarily many nested layers of comparable area" was within reach of Part II. Also (N3) of `thm:N` already says that arcs of γ itself wind ≥ c/d_n² times.

*What is new* and should be claimed:
- the explicit ε, and that the *net signed* area is large, not only ∫|W|;
- the comparison of these layers with those of γ_ρ (`thm:transfer`, `thm:scalefree`);
- the function F, the inequality J ≥ osc_F for all approximations, and the criterion (4).

In exchange (2) and (3) below are [ii], and only (1) is [ii-s].

*Repair (full text of the corollary):*

> \begin{corollary}[the layers belong to $\gamma$; (1) \bIIs, (2) and (3) \bII]\label{cor:ownlayers}
> Let $\gamma$ be a Jordan curve with $|\gamma|=0$.
> \begin{itemize}\itemsep1pt
> \item[(1)] Let $\gamma$ have area $\pi$ and no inscribed square, and $0<\eps<\frac12\min(a^*(\gamma),\pi-a^*(\gamma))$; every $\eps<\frac\pi4c(\varphi)$ is possible. There are $t_0$ and $s_n<t_n$ in $G$, $s_n,t_n\to t_0$, such that $\int W_{C(s_n,t_n)}\ge\eps$ for all $n$, or $\le-\eps$ for all $n$.
> \item[(2)] Let $\alpha_n=\gamma[s_n,t_n]$ be arcs in discs of radius $r_n\to0$ and $W=W_{C(s_n,t_n)}$ with $\int\max(W,0)\ge\eps>0$ for all $n$. (For negative values reverse the orientation.) There are an absolute constant $c>0$, integers $j_n\ge0$ and sets $I_n$ of at least $c\,\eps4^{j_n}/(r_n^2(j_n+1)^2)$ consecutive $m$ with $4^{-j_n-1}<|U_m|/\pi r_n^2\le4^{-j_n}$ for $m\in I_n$. We have $\partial U_m\subset\alpha_n\cup$ chord. Let a \emph{piece} be a component of $\partial U_m\setminus\alpha_n$. For $0<\eta<1$ all pieces of $\partial U_m$ are shorter than $\eta\sqrt{|U_m|}$ for all $m\in I_n$ except a fraction $\le Cr_n^2/(\eps\eta)$, which tends to $0$.
> \item[(3)] Among these there are at least $c\,\eps\,\eta^2/(r_n^2(j_n+1)^2)-1$ consecutive $m$ for which the $\partial U_m$ have pairwise Hausdorff distance $\le\eta\sqrt{|U_m|}$. This number tends to $\infty$ if $r_n(j_n+1)\to0$. If $j_n$ is of order $1/r_n$ or larger, that is, if the area is in extremely small layers, {\rm(3)} says nothing.
> \end{itemize}
> \end{corollary}

In the proof of (2): "∫max(W,0) = Σ|U_m| ≥ ε, and |{W ≥ m}| → 0 as m → ∞, so only finitely many U_m have area above a given positive number" (this also covers ∫max(W,0) = ∞). After "at most 2r/h of the m have a piece of length ≥ h" add: "Since 2r/h = 2^{j+2}/η and (j+1)² ≤ (9/4)2^j, this is a fraction ≤ Cr²/(εη) of I_n."

*Add after the corollary:*

> For some $\eps>0$ arcs as in {\rm(2)} exist on every curve of measure zero that is not Liouville regular; this follows from Corollary~\ref{cor:primitive}(4), and already from Theorem~\ref{thm:W}, since $|2\pi W_C-\Delta_{s,t}|\le\pi$. New are the value of $\eps$ and that the net signed area is large. The restrictions of Corollary~\ref{cor:packet} remain: a layer can have many components, it need not be one turn, it can be long and thin, and nothing is said about how the layers of a block are arranged. No square follows from this.

### A4 (credit). `cor:primitive`, `thm:transfer`: [AI2] has the uniform case

The first theorem of Section 4 of Asano–Ike, *Liouville regular Jordan curves* (`refs/2609.11598/main.tex`, label `thm:radial-tail`, in the introduction `thm:holder`): if sup_t ℓ_ρ(t) → 0, then γ is LR, with |f_s − f_r| ≤ |collar| + 2Mτ(r). The proof is the same strip between two level curves and two rays. The new points are: good rays are enough, the winding function instead of the primitive, and the converse. This must be said. (By the source it is Theorem 4.1; I did not compile the preprint to check the number.)

*Add before `cor:primitive`:*

> Asano and Ike \cite{AI2} proved that $\gamma$ is Liouville regular if $\sup_t\ell_\rho(t)\to0$, by comparing $f_\rho$ and $f_{\rho'}$ on the strip between two rays. We use the same strip. The point here is that a dense set of short rays always exists, and that it is enough.

The result also contains Theorem `thm:W`, with a shorter proof, and this is worth a sentence:

> Theorem~\ref{thm:W} follows from {\rm(4)}: if $H$ is the convex hull of $\gamma[s,t]$, then $|\int W_{C(s,t)}|\le\frac1{2\pi}\int_H|\Delta_{s,t}|\,dA+\frac12|H|$.

### A5 (overclaim). Lines 3 and 107: "these layers are layers of γ itself", "with the same layers"

`thm:scalefree` (2), (3) compares C and C_ρ for the parameters s, t *after* both ends of the arc have been cut off. The ends can carry signed area up to C'r²/η, which may be the area of very many layers. The text does not compare the layers of γ_ρ[s₀,t₀] with those of γ_ρ[s,t]. Moreover C' is about 2·10¹¹ with the constants given. So the theorem says something only for packets of about 6·10¹⁰/η full layers or more. This is legitimate for r → 0, but the reader should be told.

*Repair, line 107:*

> So let an arc of $\gamma_\rho$ in a disc of radius $r$ have signed area large compared with $r^2$, whatever $r$ and the width of the collar are. Cut off suitable ends, which carry area $O(r^2/\eta)$. The rest has the same layers as the arc of $\gamma$ over the same parameters, up to a shift of the index by one and a thin neighbourhood of one segment. (We do not compare the layers before and after the ends are cut off. The constants are very large, so this is a statement about $r\to0$ with fixed area.) By (1), …

*Line 3:* after "at every scale" add "up to a shift of the index by one and the neighbourhood of one segment. For other approximations this is false (Example~\ref{ex:spurious})."

### A6 (reference). `\cite{GH}` has no entry in the bibliography of the manuscript

It has to be added with the text: F. W. Gehring, W. K. Hayman, *An inequality in the theory of conformal mapping*, J. Math. Pures Appl. (9) 41 (1962), 353–361. The use is right: a rectifiable arc in Ω that ends at γ(t) has a preimage that ends at e^{2πit}, and the hyperbolic geodesic is at most a constant times longer. No theorem depends on it.

## Minor points

- **m1.** Line 20: the inclusions hold for subsets of ℝ² ∖ (N ∪ γ ∪ γ_ρ). A point of γ[s,t] can be in {W_{C_ρ} ≥ m}, while W_C is not defined there.
- **m2.** Line 31: osc_F has values in [0,∞], and ∞ occurs (spiral r = t^{−α}, α ≤ ½, or coils with areas → ∞). The proof of (2) covers this; say it.
- **m3.** Line 46, "by periodicity we may assume": |int γ_ρ| = |Ω| − ω(ρ)², so a shift by k periods adds an error kω(ρ)². As I₀ is compact, k is bounded. Add this.
- **m4.** Line 48: write "the ray κ_t for ρ = ½ backwards, γ_{1/2}[s,t] backwards, and κ_s".
- **m5.** Line 52: the displayed form of `thm:jump` needs "|γ| = 0 and area π". In line 57 "|γ| = 0" is automatic for a square-free curve (`prop:osgood`).
- **m6.** Lines 58–66: c is both the absolute constant and the chord. Call the chord c_n or [a,b]. In `sec:nonlr`, ω(δ) has another meaning.
- **m7.** Line 99: the bound 3h/2 is in the proof of `lem:koebe` (3), not in its statement. With the statement one gets length ≤ 3R for all R > h, so ≤ 3h, which is enough. In (2) say s₀ < t₀ < s₀+1. In (2) the claim is empty if |a₀| = C'r²/η (a = 0 is possible); it is useful for |a₀| much larger.
- **m8.** Line 112: say that the n-th polygon has its N_n turns at the n-th finger and is close to the other fingers; that the fingers are disjoint, so their areas have a finite sum; and that γ is LR by `cor:primitive` (4). "The gap" is the sector of the annulus that the finger does not enter.
- **m9.** Line 114: "homotopic in A_n up to two paths" is true for *any* κ_s if κ_t is chosen for it. So this remark has no content beyond the definition. I would delete (d) or say this.
- **m10.** Line 10: ∫N₁∫N₂ ≤ (∫|dy|)(∫|dx|) ≤ L²/2, so the same proof gives L²/8. The sharp constant is 1/(4π) (Banchoff–Pohl). Only the finiteness matters.

## What I checked, statement by statement

**`lem:closed`.** For almost every y the Banach indicatrix N₁(y) is finite and ∫N₁ is the variation of the height, ≤ L. If a ray from p is met k ≥ 1 times, the k closed-up pieces lie in the slit plane and change the argument by 0 or ±2π; for k = 0 the winding number is 0. So 2|W| ≤ N₁(y) and 2|W| ≤ N₂(x), and |W| ≤ W² as W is an integer. The constant proof is right. Second part: two loops of length ≤ 2ℓ give ≤ ℓ² each; the triangles a'ab and a'bb' have sides ℓ and D, so ½ℓD each.

**`thm:transfer`.** ∂S = κ_s + γ[s,t] − κ_t − γ_ρ[s,t] is positively oriented. The sum with q is C − C_ρ; I checked all eight terms and signs. Winding numbers of cycles are additive for continuous paths, so γ need not be rectifiable, may have positive area and may meet its chord infinitely often. The closed polar rectangle embeds because s < t < s+1. For t = s+1 the statement is replaced by F(t+1) = F(t) + |Ω|. If a ray is infinite, the hypothesis ℓ < ∞ excludes it. In (2): |Φ'| ≤ μ/(1−ρ) by Cauchy's estimate on a circle that touches the unit circle, and ρ log(1/ρ) ≤ 1−ρ.

**`cor:primitive`.** Signs of (eq:F): for the unit circle both sides are π(t−s). λ is the form used in `lem:prim`, `thm:canon`, `thm:jump`; `prop:reg` uses y dx, which differs only by an exact form and the sign. (2): both inclusions of the Painlevé–Kuratowski limit hold, and J = osc_F follows with windows δ and δ+δ_ρ. Scaling to area π does not change J. (4): each implication is proved; LR ⇒ J = 0 for the defining sequence ⇒ osc_F = 0 by (3).

**`cor:ownlayers`.** ∂U_m ⊂ C and |U_m| = |{W ≥ m}|, since C is closed and null. At a point x of the chord off α_n the function W jumps by exactly 1, also if chord ∩ α_n is infinite or has positive length, because the chord without α_n is a union of open segments. So each component is in the boundary of one U_m only. K = 2r/h removed indices give at most 2n'+K+1 blocks, and 2r/h ≤ 4·4^jη^{−2}.

**`lem:koebe`.** ¼(1−|z|²)|Φ'| ≤ d ≤ (1−|z|²)|Φ'|. ρ log(1/ρ) ≤ ½(1−ρ²) is x ≤ sinh x for x = log(1/ρ). (2): log(Λ/2e²) = 13, ∫u² ≤ 26π, 2π/13 = 0.483 < ½, √(2π)·2e¹⁵ = 1.64·10⁷ ≤ K. (3): the circle has radius ρ/(1+ρ²) ∈ [2/5,½), T has length ≤ 8.01c₀, the turning is ≤ 7.5·9/200 = 0.34 < ½, cos ½ = 0.878, so each side is ≤ 1.14R long.

**`thm:scalefree`.** "|W| ≥ 2 implies d_ρ ≤ 400r": if 400r < d_ρ(u), the arc lies in B(γ_ρ(u),R) with 2r < R ≤ d_ρ(u)/200, its tangent turns by ≤ ½, so it is a graph over its chord and |W| ≤ 1. Correct. (2): at most 16/(c₀η')² discs with length ≤ 3c₀η'r each; the four end arcs cover [s₀,t₀] if s ≥ t. (3): in the open set ℝ²∖N, a dense open part of an open set has the same closure, so the inclusions pass to U_m; the chain has 2M nonempty open sets, all in B for m ≥ 2.

**`ex:spurious`.** (a) uniform convergence with a small parameter interval for the coil; area changes by O(r_n²). (b) see the test below. (c) The two disjoint cross-cuts divide the annulus between γ_n and γ into two discs, and the one with side γ[s,t] has the side γ_n[s,t], so ∂S is right however the arcs κ turn. Then J ≤ osc_F by the comparison and J ≥ osc_F by (3).

## Attempts to break the statements

Analytic: round disc (formula eq:F), slit-like domains and channels (long rays are excluded or make N large), cusps (rays are finite), spirals with centre on γ (t₀ ∉ G, osc_F = ∞), Osgood curves (the statement is off γ; all other curves are null sets), coils whose strands are much closer than the collar (excluded by `lem:koebe` (3)). No counterexample.

Numerical, in `scratchpad/r8/ref/a` (floating point or 140-digit arithmetic, no certificates):
- `t1_closed.py`: 400 random closed polygons, max ∫W²/L² = 0.080 up to sampling error (sharp value 0.0796, claimed 0.25). 600 random cases of the second part: max of ∫|W_q|/(2ℓ²+ℓD) = 0.73.
- `t2_coil.py` (run time about 2 minutes): an explicit conformal coil with 5 turns, Φ = exp(k log((1+az)/(1−az))), 1−|a| ≈ 10^{−71}. The polygon ∂S has winding number 0 or 1 in all 48 cases (8 radii down to 1−ρ = e^{−160}, 6 pairs s,t each), as the theorem says. Off N the difference is 0 or 1. The identity itself is an identity of cycles and tests nothing when S is computed from the same polygons; the values of W_{∂S} are the real test. While ρ is small, W_{C_ρ} ≤ 1 although W_C reaches 5: the level curves enter the coil late, with rays of length up to 26. The missing layers are then in W_q, not in S, and N is the whole region.
- The same coil: shortest ray/d ≤ 1.05 (2·10⁷ claimed), longest ray/d up to 30, length of γ_ρ over δ_ρ / d ≤ 1.06 (14.8 claimed), distance to γ / distance to the next strand ≤ 0.71 (200 claimed).
- `t4_prim.py`: on the good rays |ΔF − Δf_ρ| ≤ 0.04 to 3.4, always below the bound of (2). On all rays it is up to 32. So good rays are needed.
- `t3_polygon.py`: finger with 8 forward passes: the finger and the polygon are simple, the primitive of the finger varies by 1.27πr², that of the polygon by 8.8πr².

## Significance

- **The open question of Table `tab:seven` is answered:** for conformal approximations layers on γ_ρ are layers of γ (after cutting off ends); for arbitrary approximations the answer is no, by (a) and (b). This is a real gain, because Theorems `thm:strip`, `thm:lip`, `thm:peaks` speak about arcs of γ, and squares on γ_n can collapse.
- **The best result is `cor:primitive`:** an intrinsic function F, an intrinsic form of `thm:jump`, and an intrinsic criterion for Liouville regularity that contains `thm:W` and the radial-tail criterion of [AI2].
- **`cor:ownlayers` is weaker than its title suggests** in the points (i) and (iii) of A3. The existence of many layers on γ was already implied by `thm:W`; the structure of a block (turns or not, needles, arrangement) is as unknown as before.
- No square is produced. Texts outside Section 19 must not suggest it.

## Texts elsewhere that must change with the insertion

I agree with the author's list (notes, "What must be reworded", 1–9), with two changes. In the paragraph after `prop:blocks` write "Three things are not known …" and add "That γ itself has many layers follows from Theorem `thm:W`; that they are the layers of conformal approximations is shown below." In Table `tab:seven` write "yes for conformal approximations, up to the ends of the arc; no in general", with `thm:transfer`, `thm:scalefree` [ii] and `ex:spurious`. "[ii-s]" belongs only to the value of ε.
