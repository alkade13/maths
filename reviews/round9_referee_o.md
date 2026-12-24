# Round 9, referee O: thin rings that are not round (`scale.tex`)

Object: `scale.tex` (Prop. 1 to Remark 14), `s2_scaling.py` and `out_*.txt`, as of 24 December. Independent check in a clean context; I wrote none of it. The numbers are those of the pdf: 1 area, 2 sharp law, 3 numbers, 4 coordinates, 5 tracking, 6 slope and width, 7 every law, 8 path that leaves, 9 exits, 10 not excluded, 11 entry, 12 rings that carry area, 13 collapse, 14 why open.

**No FATAL item. All main statements are correct up to the repairs below.** Two proofs have a real gap, both short to fill: the entry theorem 11 uses in Step 3 a bound that is not yet known there (G4), and Corollary 12 cuts an arm at a place where a hypothesis can be lost (G5). Theorem 6 is literally false in one degenerate case (G1). The other gaps are missing quantifiers, a missing change of base, or wording.

## 1. Verdicts

| Item | Verdict | Remark |
|---|---|---|
| Section 1, setting | PASS | n' = -κX' and the sign of κ checked; add that Γ may have either orientation (used at the inner end) |
| Prop. 1 (area) | PASS | all constants recomputed |
| Paragraph after Prop. 1 (`thm:jump`) | GAP (wording) | G8 |
| Definition of λ₁, λ₂, λ* | PASS | the maximum is positive also if κ changes sign |
| Prop. 2(a) | PASS | one inequality is slightly off, G9; signs and all fourth derivatives checked |
| Prop. 2(b), λ > λ₂ | PASS | every error term of `lem:corrgap` is O(p²), against the main term of size p^{3/2} |
| Prop. 2(b), λ > λ₁ | PASS | |
| Prop. 2, last claim (q inside the range of κ) | PASS | |
| Remark 3(1) | PASS | |
| Remark 3(2) | GAP (wording) | G10 |
| Remark 3(3) | GAP (wording) | G10 |
| Lemma 4 | PASS | all six derivative formulas and the sign of Q checked |
| Lemma 5 | PASS | contraction, self-map of the ball and continuity are correct |
| Theorem 6 | GAP (edge case, one constant) | G1, G2; the constant 70 is correct |
| Sentence "extends `cor:wN`" | GAP (wording) | G11 |
| Cor. 7 and the paragraph after it | PASS / GAP (wording) | G11 for the paragraph |
| Theorem 8 | PASS | add w > 0 (G3) |
| Cor. 9 | PASS | |
| Text after Cor. 9, inner end and "only by winding" | GAP | G3 |
| Remark 10(1), (4) | PASS | |
| Remark 10(2), (3) | GAP (wording) | G12 |
| Theorem 11, statement | PASS | the quantifier of c should be made explicit, needed for Cor. 13 (G6) |
| Theorem 11, reduction to w < u/4 | PASS | |
| Theorem 11, Step 1 | GAP | same as G4 |
| Theorem 11, Step 2 (choice of the track, choice of m) | PASS | "always h ≤ Ce" is true only at s' = s, see G4 |
| Theorem 11, Step 3 (one turn outwards, m constant) | GAP (fixable) | G4 |
| Theorem 11, Steps 4 and 5 | PASS | |
| Text after Theorem 11 ("however it is slowed down") | GAP (wording) | G7 |
| Cor. 12 | GAP (fixable) | G5 |
| Cor. 13 | GAP (constant c) | G6 |
| Section 6, table | GAP (wording) | G7 |
| Remark 14 | GAP (wording) | G12 |
| Script, modes `area`, `law`, `slope`, `exit`, `other` | PASS | G13 for two descriptions |
| Script, mode `enter` | GAP (description) | G13: it does not test the cascade |

## 2. What was checked, for the delicate points

**Prop. 2(a).** The alternating sum gives (q-κ)cos 2ψ with the right sign, and centred squares give 𝒮 ∈ p(½+ℤ). The parity argument for |a| ≠ |b| is correct. Fourth order: t₁₁₂ = -κ², t₁₁₁₂ = -3κκ_s, t₁₂₂₂ = 0, (½t²)₁₁₁₂ = t₁₁₁, and the cubic and quartic terms of f contribute nothing. y₁₂ = κy'. So α(κ-q)-pκy' together with the ε²-terms is -pqy'-⅓ε²κκ_s, as stated. With ε² = ¼p²j² this is the condition qy'+(1/12)pj²κκ_s = 0. It agrees with the independent expression from the corrected gap in (b).

**Theorem 6.** The turn m is constant on J because v₂ ∉ A and all levels near v₂ are far from the ends of the arm. The constants 2.25, 4.25, 5.75, 5.85 and 58.5 < 70 are correct. No condition on g' is used.

**Theorem 8.** The identity (diff), the bound for Q-Q' with three different error terms, and the interval 2(1-β₀)-1 to 2-(1-β₀) are correct, also for s < 0. E may cross P: then v₀ is on P and the square has four vertices on P. The track depends only on the lifted coordinates (s,t) of the point on E, so back-running is harmless.

**Theorem 11.**
- *Track.* The least admissible a gives t₂ ≤ 0 and the largest gives t₂ > 0. One step changes t₂ by at most 5G. So a exists. This uses 1/c₃ large, so that there are enough turns between s_e and β.
- *Turn index.* The upper level has depth ≥ -5G ≥ -e, so the lower one is ≥ -6G and has parameter > s_e+4l. During the motion the parameters change by at most 3l/2 downwards and l/2 upwards and stay in [s_e, β]. m can change only if v₂ meets A.
- *One turn outwards.* The signs in (t13) and (t2) are correct. Only the lower bound for t₂-t₂⁻ is needed.
- *Iteration.* The gap at most doubles while the distance doubles up to O(e²+G). The product, the sum of the e_j and the number of steps are bounded as claimed. The logarithm comes only from the terms C₄ϱ_j. The inequality u ≤ e_max+G(e_max) is correct, also for e_max < 0 in the excluded case.
- *Step 5.* On [s_b, s₀] both neighbouring gaps are counted in G(e_max). Theorem 6 applies.

**Hypotheses can be satisfied.** Γ = fourfold oval of `prop:nonroundfree`, τ = px + (q/2)p²x²:
- Theorem 6 and Cor. 7: q = -½, pN²ω large, pN ≤ cω, p → 0.
- Theorem 8: P with N turns, E its continuation by the same law, pN² ≤ 2/5; no squares, w/p ≈ N arbitrary.
- Cor. 9: the same P, E radial.
- Theorem 11: the same P with large N, continued outwards by gaps that grow by a factor e^ν per turn, up to depth -cω. Here τ'/g is bounded, and N ≥ C(ω⁻²+log N+log(1/(pN²))) holds for p = N⁻² and N large.
- Cor. 13: one quadratic square-free arm with pN = 2cω and pN² ≤ 2/5, for small c. So it is not empty, with M ≥ 2.
- Cor. 12: I did not verify an example. Sequences with R_k → 0 must have ω_k → 0 or extremely thin rings. It is correct as an implication; the text should not suggest that such sequences exist.

## 3. Numerical tests (floating point, own code)

| Test | Result |
|---|---|
| Q/(κxy) at random points, two curves | 0.998 to 1.003 at side 10⁻³ |
| Threshold of pj² for two-level squares, q = -½, 3/2, -1, 3, and y = angle or arc length | tends to λ₂ in all eight cases. At p = 10⁻⁵: 0.5476 (λ₂ = 0.5463), 1.616 (1.639), 1.0956 (1.0925), 3.170 (3.278); arc length 0.4368 (0.4332), 1.282 (1.300), 0.8703 (0.8664), 2.520 (2.599). So the factor y' is right |
| Attempt to refute Theorem 6: quadratic, geometric and random gap laws on the oval and on a curve without rotational symmetry, 30 rings each | ratio W²ω/(lσ) = 70, 30, 10: the track of the proof crosses a turn in all 180 cases. At 70 the level of v₂ varies by at least 11.9 turns. At ratio 3 some, at ratio 1 about half of the rings have no crossing on this track. So 70 is safe and the order is right |
| Attempt to refute Theorem 8: the whole component of {(s,t): v₂ between two fixed turns} that contains the start, on a grid with s up to 10 turns, two curves, three laws. This covers all paths at once | gaps slowly varying: distance from the extrapolated arm ≤ 0.97 gaps. Oscillating gaps: 5.45p after 10 turns, inside the error 2β₀p·s/l + Cp. Side/w between 0.471 and 0.524 |
| Growth step of Theorem 11: gaps G down to depth e, then rG; track chosen as in Step 2, moved by one turn | no example without a crossing for a gap > 2G. The largest gap without a crossing was 1.97G. So the factor 2 in (growth) is right and is attained approximately |

## 4. Gaps and replacement texts

**G1 (Theorem 6, σ = 0).** For σ = 0 and an arm shorter than one turn, W = 0 and W² ≥ 70lσ/ω holds. Such an arm is a short piece of a parallel curve and need not contain a square. Replace "|τ| ≤ cω and |τ'| ≤ σ, whose width" by

> $|\tau|\le c\,\omega$ and $|\tau'|\le\sigma$ with $\sigma>0$, whose width

and after "Suppose there is no square. We have $W\le2c\omega$." replace by

> Suppose there is no square. We have $|W|\le2c\omega$. So $\beta-\alpha\ge|W|/\sigma\ge70\,l/(\omega|W|)\ge1000\,l$ if $c$ is small. As the gaps are positive, $W\ge-\sigma l$. Since $|W|\ge1000\,\sigma l$, we have $W>0$.

**G2 (Theorem 6, constant).** From |S_j| ≤ l/4 one only gets |s_j-s_j'| ≤ 1.5l, not 1.25l. Replace "As $h\le CW\le\frac18l$" by

> As $h\le CW\le\frac1{32}l$ (so $|S_j|\le\frac l8$ for $j=1,2,3$)

**G3 (Theorem 8 and Cor. 9).** In Theorem 8 write "width $0<w=\tau(\beta)\le c\,\omega$". Replace "So the claim under test is true ... This turns $n$ into $-n$ and $\kappa$ into $-\kappa$, and preserves $g>0$, $\omega$ and $K$." by

> So for thin non-round rings with $w\ge C'p$ and for every exit path inside the collar $|t|\le cw$: \emph{as long as the path makes at most $c\frac wp$ turns, it can move away from the end of the ring by more than $2C$ gaps only by winding. If $g\ge(1-\beta_0)p$, it follows the extrapolated arm up to $C$ gaps and the relative error $2\beta_0+Cw$.} The same is true at the inner end. First replace $\Gamma$ by its parallel curve through the inner end point; its curvature is $\kappa/(1-t\kappa)$ at the same normals, so its oscillation is at least $\frac\omega2$, and it satisfies the conditions of Section~1 with $2K$. The gaps do not change, and the slope changes by a factor in $[\frac12,2]$. Then replace $(s,t)$ by $(-s,-t)$. This turns $n$ into $-n$ and $\kappa$ into $-\kappa$, and preserves $g>0$, $\omega$ and $K$.

**G4 (Theorem 11, Steps 1 to 3: h ≤ Ce is not known at s' = s-l).** Step 2 says "always h ≤ Ce" and Step 3 ends with "and h ≤ Ce". But for s' < s the point A(s') has depth down to -e₁-g, and g is the gap that is to be estimated. A priori only g ≤ u is known. The same in Step 1 with w. It is repaired by using the inequality twice. In Step 2 replace "always $h\le Ce$, and $|S_j|\le\frac l4$ for $j=1,2,3$" by

> we have $h\le Ce$ for $s'=s$. For all $s'\in[s-l,s]$ the depths are in $[-u,w]$, so $h\le Cu$ and $|S_j|\le\frac l4$ for $j=1,2,3$, if $c_2$ is small

and in Step 3 replace the last sentence "So $g\le2G(1+C(G+h))$, and $h\le Ce$. This is (growth)." by

> Here $h$ is the larger one of the values at $s$ and at $s-l$. We know $h\le Cu$. So the last inequality first gives $g\le3G$, if $c_2$ and $c_3$ are small, and then $\delta\le12G$. Since $h\le Ce$ at $s'=s$, it follows that $h\le C(e+G)\le Ce$ at both ends. Inserting this again we get $g\le2G(1+C(G+e))$. This is \eqref{growth}. (In Step~1 the same argument gives $g\le3p\,$, $h\le C(w+p)\le Cw$ and then $g\le2p(1+C(p+w))$.)

**G5 (Cor. 12, cutting the arm).** Theorem 11 is applied to A_k up to the inner end β' of P_k. For s in (β'-l, β'] the gap g(s) of A_k is lost by the cut. If the slope there is controlled only by this gap, hypothesis (slopegap) fails for the shorter arm. Replace the last sentence of the proof by

> Let $\beta_k'$ be the parameter of the inner end of $P_k$. We apply Theorem~\ref{enter} with $\Lambda^2$ in place of $\Lambda$ to $A_k$ on $[\alpha_k,\beta_k'-l]$. For $s\le\beta_k'-l$ the only gap that can be lost by the cut is $g(s)$ with $s>\beta_k'-2l$. Then $g(s)$ and $g(s-l)$ are both gaps inside $P_k$, so $g(s)\le\Lambda g(s-l)$, and \eqref{slopegap} holds with $\Lambda^2$. The width $w_k'$ of the shorter ring satisfies $w_k\ge w_k'\ge w_k-p_k\ge\frac12w_k$ and $w_k'/p_k\ge(N_k-2)/\Lambda$ for large $k$. So $c\frac a{R_k^2}\le C(\omega_k^{-2}+1+\log\frac1{w_k})$, and for large $k$ one of the terms $C\omega_k^{-2}$, $C\log\frac1{w_k}$ is at least a third of the left side.

In the statement, c and C depend on K and Λ through Theorem 11 for Λ².

**G6 (Theorem 11 and Cor. 13, the constant c).** In Cor. 13 the curve changes with x, and its oscillation ω_x is in [ω/2, 2ω]. The two conditions τ(β) ≤ cω and τ(α) ≤ -cω then have to be used with the constant cω/ω_x, which is not c. The proof of Theorem 11 works for every sufficiently small c, but the statement does not say so. Replace the first sentence of Theorem 11 by

> For $K,\Lambda\ge1$ there is $c_*>0$, and for every $c\in(0,c_*]$ there is $C=C(K,\Lambda,c)$, which can be taken non-increasing in $c$, with the following property.

In Cor. 13 add "with $0<c\le\frac12c_*(2K,2\Lambda)$", and in its proof after "The slope $\tau'$ changes by a factor in $[\frac12,2]$." add

> If $\omega_x\in[\frac\omega2,2\omega]$ is the oscillation of the new curvature, we use the theorem with the constant $c\omega/\omega_x\in[\frac c2,2c]$. Its conditions are $w_x\le c\omega$ and $\tau(\alpha)-\tau(s_0+xl)\le-c\omega$, and they hold.

**G7 (claims without their hypotheses).** After Theorem 11 replace "So *an arm around ... comparable gaps*, however it is slowed down." by

> So \emph{a square-free arm with monotone $\tau$ and \eqref{slopegap} around a curve that is not a circle cannot come from the distance $c\omega$ and end in a thin ring with $N\ge C(\omega^{-2}+\log\frac1w)$ comparable gaps}, whatever the gaps of its outer part are.

Table of Section 6:
- row 2: "Sharp threshold of $pN^2$ as $p\to0$ for quadratic laws with $q\notin[\min\kappa,\max\kappa]$, fourfold curves whose inscribed squares are centred";
- row 3: "$W^2\le70\,l\sigma/\omega$ on square-free arms with $|\tau|\le c\omega$, any law of the gaps";
- row 4: "Square-free curves: every path that leaves the ring stays, inside the collar of width $cw$ and for at most $cw/p$ turns, within $Cp(1+|s|/l)$ of depth $0$; for almost constant gaps it winds with the extrapolated pitch, up to $C$ gaps and the relative error $2\beta_0+Cw$";
- row 5: "No square-free arm with monotone $\tau$ and slope controlled by the neighbouring gaps comes from distance $c\omega$ into a ring with ...".

**G8 (after Prop. 1).** `thm:jump` is normalised to area π and concerns a sequence of approximations. Replace "A square-free Jordan curve with such arcs would violate the hypothesis of \texttt{thm:jump} for every $a^*$." by

> A square-free Jordan curve of area $\pi$ with such arcs would violate the hypothesis of \texttt{thm:jump} for every $a^*$, since $\frac12\min(a^*,\pi-a^*)\le\frac\pi4<1$, at least for approximations $\gamma_n$ that contain more and more of these arcs.

**G9 (Prop. 2(a), last display).** The turns satisfy j ≤ N + (y(v₀)-y(v₃)), so j ≤ N can fail by o(1) if N is not an integer. Replace "$pj^2\le pN^2\le\lambda$" by "$pj^2\le pN^2+o(1)\le\lambda+o(1)$". The conclusion does not change.

**G10 (Remark 3).** In (2) start with "For $H=1-\eta\cos4\theta$ and $y=\theta/2\pi$, as $\eta\to0$,". Replace "a ring of size $R$ with quadratic law and eccentricity $\eta$ has at most about" by "a square-free ring of size $R$ around such an oval, with quadratic law and $q\notin[\min\kappa,\max\kappa]$, has at most about". In (3) replace the last sentence by

> The next theorem gives an upper bound for all laws, with the largest slope in place of the gap.

(Theorem 6 does not say that a faster change of the gaps does not help. With gaps that differ by a large factor its bound becomes weaker relative to the small gaps.)

**G11 (after Theorem 6 and Cor. 7).** `cor:wN` is for Γ of class C^{1,1} and N ≥ 3. Here κ is Lipschitz and Cor. 7 needs N ≥ 2+2Λ²l. Replace "This extends \texttt{cor:wN}. No condition on $g'$ is needed" by

> If $\kappa$ is Lipschitz, this contains \texttt{cor:wN} up to the values of the constants, and no condition on $g'$ is needed

and replace "So for \emph{every} law with comparable gaps a square-free ring of size $R$ has" by

> So for \emph{every} law with comparable gaps and $|\tau'|\le\Lambda p$, a square-free ring of size $R$ in the collar $|\tau|\le c\omega R$ has

**G12 (Remarks 10 and 14).**
- 10(2): replace the last sentence by "So Theorem~\ref{exit} does not exclude a return arm; it says only that it follows the turns." It is not proved that the return arm has no square with three vertices on the ring.
- 10(3): replace the first sentence by "\emph{Straight tangents} leave the ring by about $r^2/2\varrho$ while they wind by about $r/l$ turns, where $\varrho$ is the radius of curvature at the end point, if $\kappa\ne0$ there. In any case a straight line cannot make a whole turn in a thin collar."
- 14: replace "this can be repaired with connected sets of solutions" by "we expect that this can be repaired with connected sets of solutions". Begin the second paragraph with "The following is heuristic."

**G13 (script and notes).** See Section 5.

## 5. The script

All six modes were run again. They end with PASS, each in at most 4 s, and the output is the same as in `out_*.txt`.

- *Certification.* The test in `krawczyk` is a correct Krawczyk test: matrix, signs of the derivatives, strict inclusion, box inside the domain of the arm, side > 0. The derivative of the arm is right. The value of λ* is enclosed on a complete cover of [0,π]. The closed form of the area agrees with my own calculation.
- *Controls.* Ellipse (known side), box that is too large and circle are meaningful. "Three vertices on a line" is refused because the linear system is singular, so it does not test the inclusion. There is no negative control on a ring below a threshold with certified refusal; the fifth control is only "no crossing in one track", in floating point. This is a weakness, not an error: every positive claim is certified by itself.
- *`slope`.* It certifies squares at ratios 2.2 to 12.4. It does not test the range from 70 on. The header says "the theorem guarantees squares from 70 on"; add "for |tau| <= c omega". On the ellipse and the rounded rectangle there are squares of the size of Γ in any case; the new information is only the side about W/2.
- *`enter`.* **All nine certified squares have all four vertices in the outer part**, for example x = 1.01, 23.0, 78.0, 23.0 with the ring starting at x = 200. They are squares as in Theorem 6 on the outer part and say nothing about the ring or the cascade. Replace the line in the header by

> enter     CERTIFIED squares on arms that come from macroscopic distance and end in a thin ring. All vertices found are on the outer part (Theorem "slope and width"); the cascade in the proof of Theorem "entry" is not tested

- *`exit`.* The statement on the continued arm is floating point, as declared. The certified squares agree with Theorem 8. The circle is covered only by Remark 10(4), not by the theorem.
- *Notes, part B.* The sentence "is true inside the collar" needs the range |s| ≤ c(w/p)l.

## 6. Not checked

- The cited results themselves (`prop:nonroundfree` with its interval programs, `prop:nonroundgen`, `prop:secondorder`, `lem:corrgap`, `thm:jump`); I read only the statements, and the proofs of `prop:nonroundgen`, `prop:secondorder` and parts (1), (2) of `lem:corrgap` as far as they are used.
- Explicit values of c and C. My tests use fixed small parameters and cannot test them.
- Theorem 11 as a whole by numerics; only its growth step. The iteration was checked by hand.
- Non-convex Γ numerically (the proofs do not use convexity).
- An example for Cor. 12 (see Section 2), and whether the term log(1/w) is necessary.

---

# Second pass

Object: `scale_paper.tex` (version for the paper, 17:07) and `code/round9_lab/s2_scaling.py` (identical with the copy next to the text). Only the changed places were read again, line by line. **All six proof gaps G1–G6 are closed. One GAP is left, in the description of the script mode `enter` (H1).** Two optional clarifications follow.

| Item | Verdict | What was checked |
|---|---|---|
| `def:ringconv` (either orientation, ω is not an end point) | PASS | |
| `thm:slopewidth`: σ > 0, W > 0, h ≤ l/32 | PASS | abs(W)/σ ≥ 70l/(ω abs(W)) ≥ 1000l; W ≥ -σl then gives W > 0; abs(S₂) ≤ 4h ≤ l/8, so both constants 1.25l are right; 58.5 < 70 unchanged |
| "contains `cor:wN` up to the values of the constants" | PASS | for pN² ≥ K and small depth N is large, so N ≥ 2+2Λ²l is no restriction |
| `thm:ringexit`: w > 0 | PASS | gives ω > 0 |
| `cor:ringexit` and the text after it, inner end | PASS | change to the parallel curve first, then (s,t) → (-s,-t); range c·w/p stated; "abs(s) ≥ c'(w/p)l" in place of "turns" is what is proved |
| `thm:ringentry`, statement: every c ≤ c_*, C(K,Λ,c) non-increasing in c | PASS | c₂ enters the conditions on w/p only through C/(c₂ω²), in the case w ≥ u/4 and in Step 5; the other conditions need w/p larger than constants without c₂ |
| `thm:ringentry`, Steps 1–3, order of the estimates | PASS | first h ≤ Cu (all depths in [-u,w]), so abs(S_j) ≤ l/4 during the whole motion and m is constant; then g ≤ 3G, δ ≤ 12G, h ≤ C(e+G), and (growth). Not circular: C₁, c₃ and c_* are chosen in this order. The version for Step 1 is correct |
| `thm:ringentry`, Steps 4–5 | PASS | unchanged except for the last sentence, which is correct |
| `cor:ringcarry`: cut one turn earlier, Λ² | PASS | the gaps lost by the cut have the deeper end in (β'-l, β'], so g(s) and g(s-l) are both inside P_k; w' ≥ w-p ≥ w/2; w'/p ≥ (N-2)/Λ; log(1/w') ≤ 1+log(1/w); "at least a third" is right for large k |
| `cor:ringcollapse`: change of the base curve, x < M | PASS | cω/ω_x is in [c/2, 2c], and 2c ≤ c_*(2K,2Λ); C is bounded by its value at c/2; for x < M the gap g_x is defined and w_x > 0; see O1 |
| `prop:sharpgap`(a), j ≤ N+o(1) | PASS | pN → 0, so p(N+o(1))² = pN²+o(1) |
| Sentence on `thm:jump` | PASS | |
| `rem:sharpnumbers` (2), (3) | PASS | |
| `rem:ringexit` (2), (3) | PASS | e = 4Cp allows two turns, and a straight line in a thin collar makes less than one |
| Text after `thm:ringentry`, table, `rem:cascadeopen` | PASS | all hypotheses are named; the second paragraph of the remark is marked as heuristic |
| Labels | PASS | no label is already used in the manuscript, no reference is undefined |
| Mode `enter`: certification, parameter `ring`, counts of vertices | PASS | run again, same output, PASS in 2 s. `ring` only selects crossings with v₂ on the ring, the squares are still certified by Krawczyk's operator |
| Mode `enter`: factor 2 and its control | PASS | my own scan with the same functions: first gap 1.992p no crossing in the tracks 4 to 13, 2.016p, 2.053p, 2.095p crossings in all ten tracks, on all three shapes. So the control is meaningful |
| Mode `enter`: "the track of Step 2" (header and printed line) | GAP (description) | H1 |

**H1.** In Step 2 of the proof the fourth vertex starts at depth t₂ in [-5G, 0], just *outside* the ring, and v₀ has depth e₁ < 2e, where the gaps are counted down to depth e. In the squares of the second kind v₂ is well inside the ring: 10.4p, 9.1p and 12.8p below its outer end (for the oval). Moreover v₀ is at 67.7p, 51.5p and 55.4p and v₁, v₃ are at 28.7p, 21.2p and 21.3p, so with e the depth of v₁ the condition e₁ < 2e does not hold. The gap at v₀ is also less than twice the gap at v₁ (2.72p against 1.74p, and so on), so these squares do not come from the growth estimate. They are correct and involve the ring and the outer part together, but they are not the track of the proof. In the header replace "the fourth vertex only (slow entry, the track of Step 2 in the proof of Theorem "entry");" by

> the fourth vertex only (slow entry; a track of the same kind as in Step 2 of the proof of Theorem "entry", but with the fourth vertex inside the ring; in the proof it starts at most five gaps outside the ring);

and in `do_enter` replace the printed text "track of Step 2:" by

> fourth vertex on the ring:

(with the same change in `out_enter.txt` by a new run). The third kind (three vertices on the ring, first gap > 2p) does illustrate Step 1, as the header says.

**Optional.**
- O1 (`cor:ringcollapse`). That the parallel curves satisfy `def:ringconv` with 2K needs cω small. This is contained in "c_* small", but is not said. After "with $2K$" add: "(we take $c_*$ so small that this holds for all depths $\le c_*\omega$)".
- O2 (after `cor:ringexit`). A blank line is missing before "For two interlaced arms".

Not checked in this pass: unchanged parts of the text, and the other modes of the script beyond their headers.
