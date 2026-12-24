# Round 8, referee D: "Where the action of linked coils is", and check of the repairs after reports A, B, C

- **Date:** 24 December 2026. **Referee:** an AI with a clean context, not an author. **Not a human specialist, and no substitute for one.**
- **Reviewed:** `paper/manuscript.tex`, working copy with 2634 lines (Section `sec:eight` = lines 1960-2541, markers `%%...%%` still in place). Line numbers refer to it.
- **Severity.** *FATAL*: false statement or a proof that cannot be saved. *GAP*: a sentence is false or not proved as it stands; exact repair given. *MINOR*: wording.
- **Compile check:** `pdflatex` runs without errors with the pictures from `visuals/`. The only undefined reference is `tab:eight`, as expected. One new overfull line: 2458 (22 pt).

## 1. Verdicts

| item | verdict | action |
|---|---|---|
| Setup before `prop:where` (the curves Γ, Γ^K; measure 0, area π, convergence) | **PASS** | |
| `prop:where` (1) | **PASS** | D5: say it for γ too (recommended) |
| `prop:where` (2) and its proof | **PASS** | D4 (two wordings) |
| Closing paragraph, "no third possibility" | **GAP** | D1: the two parts are not complementary |
| Closing paragraph, "If the transit arcs have finite length ... only the second case" | **GAP** (false in the generality of the subsection) | D2 |
| Closing paragraph, `thm:chain`, "not a mechanism besides the others", "What is left of (O1')" | **GAP** (overclaims) | D3 |
| Novelty of `prop:where` | **GAP** (credit) | D3: (2) and the alternative were mostly known |
| `lem:prim`, new proof | **PASS** (checked by hand) | |
| S1: Steps 2, 3 of `thm:parallel` with ψ = φ + τ' | **PASS** (checked by hand and numerically) | D7: one side effect in `rem:twoarms` |
| A1, A2, A4, A5, A6 | **PASS** | |
| A3 | done, but one sentence brings back what A3 forbade | D8 |
| R1-R7, S1 of report B | done | D6: R2 was transcribed wrongly in `rem:parallelopen` |
| R1-R8, M1-M7 of report C | **PASS** | the recommended example (C, section 4) is missing |
| `prop:reg` sentence, `cor:packet` remark, `prop:blocks`, after `thm:jump`, after `prop:tight`, `rem:parallel` | **PASS** | D9 (positions of two sentences) |

Nothing is FATAL. No numbered statement is wrong. The errors are in the closing paragraph (D1-D3) and in one sentence of `rem:parallelopen` (D6).

## 2. Part 1: `prop:where`

### What I checked
- **Γ^K is a Jordan curve of measure 0 and area π.** The closed discs are disjoint and γ ∩ D_k = σ_k, so Γ^K is injective; it is continuous because diam D_k → 0. Outside all D_k the winding numbers of γ and Γ^K agree (σ_k − τ_k is a closed path in the disc D_k). On ∂D_k without the two ends they agree too. In D_k the difference is 1 on the left part of σ_k minus 1 on the left part of τ_k, with integral 0. The sum over all k is dominated by |∪D_k| < ∞. This also covers discs whose boundary has positive area. `prop:osgood` gives |γ| = 0.
- **(1)** `cor:primitive`(4) needs only |Γ| = 0. The negation of its last condition gives s_n, t_n ∈ G (for Γ) with t_n − s_n → 0 and signed area ≥ ε in modulus. `cor:ownlayers`(2), (3) then apply as stated. That γ has no square is not used. (1) is right when Γ is not LR and γ has no square.
- **(2), primitive.** f_K = U + Σ_{k<K} S_k is right. S_k = 0 at the first end by normalisation, and at the last end because ∫_{σ_k}λ − ∫_{τ_k}λ is the difference of the areas of the left parts. U(t+1) = U(t)+π, as Γ has area π.
- **(2), jump.** `thm:jump` contraposed gives t₀ with J(t₀) ≥ m. For each δ: m ≤ limsup osc f_n ≤ osc U + osc S on the window. osc S does not increase as δ → 0, so it is ≥ m for *every* δ. The comparison osc Σ_{k<n}S_k ≤ osc S is right in all cases: window with an end of some σ_k, window inside one σ_k, window that meets none.
- **t₀** cannot be inside a σ_k, and σ_k with large k occur in every window: otherwise S is a finite sum of continuous functions near t₀. For a fixed k, S_k(t₀) = 0 and S_k is continuous. This gives k_n → ∞.
- **m/2** is right: two values that differ by ≥ m − 1/n, one of them has modulus ≥ m/2 − 1/2n. It cannot be improved by this argument (one coil with values in [−m/2, m/2], or two coils of opposite sign).
- **Last claim.** With e = first point, v = σ_k(t), u = τ_k(t): S_k(v) = A_σ − A_τ + ½ e × (v − u), and |v − u| ≤ diam D_k. Right.

### D1 (GAP). "There is no third possibility"
(1) needs "Γ not Liouville regular". (2) needs "Γ and all σ_k have finite p-variation, p < 2". These are not complementary.
*Example:* let the transit arcs contain zigzags in discs of radius r_n → 0 with N_n strokes and N_n r_n^p → ∞ for all p < 2. The signed areas of the strokes cancel, so Γ is LR by `cor:primitive`(4), but it has infinite p-variation for every p < 2. Neither (1) nor (2) applies.
For curves as in `thm:filter` (everything of finite length, Σρ_k < ∞) the problem does not occur.

*Repair: (2) holds under the hypothesis that Γ and the arcs σ_k are LR.* Then the two cases are complementary, as long as each σ_k is LR (coils on coils are the remaining case). Replace the sentence "If $\sigma_k$ has finite $p$-variation ... Theorem~\ref{thm:genfilter}." before the proposition by

> If all $\Gamma^K$ are Liouville regular, let $f_K$ be the primitive of $\Gamma^K$. The function $f_{K+1}-f_K$ is constant off $\sigma_K$ (see the proof); let $S_K$ be this function minus the constant. On $\sigma_K$ it is the difference of the primitives of $\lambda$ along $\sigma_K$ and along $\tau_K$ in a common parametrisation, as in the proof of Theorem~\ref{thm:genfilter}, and it is $0$ at both ends.

the first sentence of (2) by

> Let $\Gamma$ be Liouville regular, and let every $\sigma_k$ be a Liouville regular arc. (This holds if $\Gamma$ and each $\sigma_k$ have finite $p$-variation for some $p<2$, which may depend on $k$.)

and the first two sentences of the proof of (2) by

> (2) $\Gamma^K$ is a concatenation of finitely many Liouville regular arcs, so it is Liouville regular \cite[Prop.~2.7]{AI2}. By the proof of Corollary~\ref{cor:primitive}(3) its primitive $f_K$ satisfies \eqref{eq:F} for all $s,t$ in the set $G$ of $\Gamma^K$. The curves $\Gamma^K$ and $\Gamma^{K+1}$ and their interiors differ only in $D_K$. So a point of the curve off $D_K$ is the end of a rectifiable arc in one interior if and only if it is in the other. For two such points on the arc complementary to $\sigma_K$, \eqref{eq:F} gives the same difference of $f_K$ and of $f_{K+1}$. These points are dense and the functions are continuous, so $f_{K+1}-f_K$ is constant there; it is periodic, since both functions grow by $\pi$ in a period. Hence $f_K=U+\sum_{k<K}S_k$ with $U=f_0$ the primitive of $\Gamma$ (we number the discs from $k=0$).

The rest of the proof does not change.

### D2 (GAP). "If the transit arcs have finite length, as in (O1), only the second case is possible"
False for the discs of this subsection, for which only diam D_k → 0 is assumed.
*Counterexample to the implication:* take an arm r = t^{−1/4} of infinite signed area that converges to a point of γ. Cut it into consecutive short, nearly straight pieces of length → 0 with gaps of length 2^{−k} between them. Let D_k be a very thin closed disc around the k-th piece, disjoint from the others, and τ_k = σ_k. All hypotheses hold and τ_k has length ≤ 10 diam D_k. The transit arcs have finite total length, but Γ = γ is not LR near this point, S = 0, and only case (1) is possible. In `thm:filter` this is excluded by Σρ_k < ∞. The sentence needs Σ diam D_k < ∞ (see the text in D3).

### D3 (GAP). The other claims of the closing paragraph; credit
- "It is not true that infinitely many linked coils can sustain the action only if ...": no square-free curve is known, so this cannot be refuted by an example. What is true: *the action argument does not give a packet on the transit arcs.*
- "`thm:chain` and `cor:arc` show that coils can carry any amount of area without squares *near them*": `cor:arc`, yes (these coils are not linked). `thm:chain` excludes only squares with all four vertices *on the coils*; Corollary `cor:simul` leaves squares that also use the transit arcs.
- "So (O1') is not a mechanism besides the others": too strong. It has no separate *source of area*. But infinitely many finite coils beside the bad point are not arms around the bad point, and the theorems on arms and on isolated rings do not apply to them without further hypotheses.
- "What is left of (O1') is the question of squares that link these packets with the transit arcs": Table `tab:road` also lists "round coils in no exact pattern", that is, squares *between* coils. `thm:chain` treats one exact pattern. This remains open too.
- **Already known:** the alternative is stated after `prop:few` ("... or the area is in the discs"). Part (2) is the contrapositive of the remark after `thm:jump` (partial areas in [−q,q'], q+q' < m), and `cor:closed`(a) with `thm:genfilter`(1) gives deep vertices with |S_k| ≥ ε/5, k → ∞. As a*, π−a* ≥ ε, we have m/2 ≥ ε/4. **New:** part (1) (layers on Γ), and that the deep points of (2) can be found at one place t₀ and without any reference to the squares on the approximations.

*Repair: replace the whole closing paragraph ("So for an (O1) curve ... with the transit arcs.") by*

> So if every $\sigma_k$ is a Liouville regular arc, for example of finite length, there are two cases: \emph{either the transit arcs together with the short arcs $\tau_k$ carry dense packets, or single coils carry the area}. This alternative was mentioned after Proposition~\ref{prop:few}. Part (2) sharpens Corollary~\ref{cor:closed}(a): with $\eps=\frac\pi2c(\varphi)$ we have $\frac m2\ge\frac\eps4$, in place of $\frac\eps5$. If the transit arcs have finite length, $\sum\diam D_k<\infty$ and $\tau_k$ has length $\le10\diam D_k$, as in (O1), then $\Gamma$ has finite length and only the second case is possible. (The condition on the sum is needed: a spiral arm can be cut into short pieces that are in disjoint thin discs, with gaps of finite total length.) So the action does not force a packet on the transit arcs. Nor does it force squares near the coils: those of Corollary~\ref{cor:arc} carry any amount of area without any square, and the linked coils of Theorem~\ref{thm:chain}, with numbers of turns that tend to $\infty$ as fast as one likes, have no square with all vertices on the coils. In both cases the area is in dense packets of $\gamma$ itself, by Corollary~\ref{cor:ownlayers}. In this sense (O1$'$) has no source of area besides dense packets, and what is proved for packets holds for the coils. The theorems on arms around the bad point and on isolated rings do not apply to coils without further hypotheses. Two questions of (O1$'$) are left: squares that link coils with the transit arcs, and squares between round coils in no exact pattern.

### D4 (MINOR). Proof of (2)
- "from the at most two $\sigma_k$ that have $\gamma(t_0)$ as an end": the closed discs are disjoint, so it is **at most one**. Replace by "from the at most one $\sigma_k$ that has $\gamma(t_0)$ as an end, where $S_k(t_0)=0$".
- "This gives the first claim": add "for every $\delta$, since the oscillation does not increase as $\delta\to0$".
- Last sentence: replace "and the last term is $O(\diam D_{k_n})$ for points of $D_{k_n}$, up to the same value for both curves at the first point" by "and $\gamma(s)\times\gamma(t)=\gamma(s)\times(\gamma(t)-\gamma(s))=O(\diam D_{k_n})$ for points of $D_{k_n}$".

### D5 (recommended). The layers in (1) are layers of γ too
(1) speaks about Γ, the paragraph after it about γ. For square-free γ this is covered by `cor:ownlayers`(1). The direct statement is stronger and short. Add to the proof of (1):

> The arcs can be chosen such that $\gamma$ has the same signed area over the same parameters. If an end of the arc is inside some $\tau_k$, move it to an end of $\tau_k$; this changes the signed area by $o(1)$. Then the winding functions for $\gamma$ and for $\Gamma$ differ on each $D_k$ by the difference of two indicator functions with the same integral, and agree elsewhere. So Proposition~\ref{prop:blocks} applies to these arcs of $\gamma$.

## 3. Part 2: the repairs

### D6 (GAP, transcription error). `rem:parallelopen`, line 2515, last sentence (R2 of report B)
The new sentence was put in the middle of an old one. The text now says that a growth of the gap "already removes all squares ..., *as do* arms with |τ'| ≫ p and arms that turn back". That is false and was never claimed. *Replace the end, from "So thin rings around square-swept curves", by*

> So thin rings around square-swept curves without transverse squares that are not circles, with gaps that change steadily in one direction, are not covered, and neither are arms with $|\tau'|\gg p$ and arms that turn back before they have made the required number of turns. The change of the gap can be very small: for the radius of curvature $1+\frac1{10}\cos4x$ a growth by $3p^3$ per turn already removes all squares from the first $3.2$ turns (\lean{s3\_parallel\_gap.py}, floating point, $p=\frac1{50}$ and $\frac1{200}$).

The two runs are in the program now (q = 0.015 and 0.06), result "none"; I ran it: PASS, exit code 0.

### D7 (MINOR, side effect of S1). `rem:twoarms`, line 2511
Step 3 no longer uses that τ' is regular; the term is ¼c³N² with ψ = φ + τ'. The formula c+c'+⅛cc'(c+c')κ² needs that the means of τ' over the two windows agree up to o(p). Replace "(for continuous $\kappa$)" by "(for continuous $\kappa$ and a slope that is regular on the scale of the gap, as in \eqref{eq:regspeed})".

### D8 (MINOR, against A3). Line 2034
"the boundary $\partial U_m$ consists of subarcs of $\gamma$ itself and of short gaps" is the wording that report A excluded: ∂U_m ∩ α_n is a compact set and need not be a union of subarcs. Replace by "the boundary $\partial U_m$ is contained in $\gamma$ itself except for short gaps".

### D9 (MINOR). Positions
- Line 423: the new sentence stands between `prop:reg` and its proof. Move it behind the proof.
- Line 1807: "In particular the blocks need not be homothetic" belongs to "how the layers of a block are arranged". Now two sentences about γ_n are in between. Move it directly behind "... are arranged."
- Line 2065: "an arc of length ≤ (3/2)h" is in the proof of `lem:koebe`(3), not in its statement (m7 of report A). Write "$\le3h$", which is enough.
- Line 2391: "The new case are" → "The new cases are".

### The proof of `lem:prim` (A2), by hand
x_n is the only point of γ_n on T_n (the open disc about γ(t) of radius |x_n − γ(t)| contains none). σ[m,z_n] ∪ [z_n,x_n] is simple because z_n is the first point of T_n on σ. z_n → γ(t) forces the parameter of z_n on σ to its end, as σ is injective, so the length cut off tends to 0. The first point of γ_n on this path exists (x_n is on it), is not in a fixed compact part of σ without ends, and so tends to γ(t). The two paths meet only in m for large n. The rest is unchanged. The first part does not use that γ is LR, as `cor:primitive`(3) says. **Correct.**

### S1, Steps 2 and 3 of `thm:parallel`(1), by hand
- Var(φ)+2Cov(φ,τ')−⟨τ'⟩² = Var(ψ)−⟨τ'²⟩: right. Q(W) = O(p²); ends moved by o(p²) change it by o(p³); Q(W+l) = Q(W)+o(p²), since g' = o(p).
- (eq:c1): the error of (corrgap) is O(p(o(p)p+p³)) = o(p³). c₁ is monotone, periodic up to o(p³), on an interval of bounded length: constant up to o(p³); then g = c+o(p²).
- c₂: the means of g(·+il) over [y_{k−1},y_k] are c−½cQ(W_k)+o(p³). The rest has length o(p²) and there g−c = o(p²), so it adds o(p³). The sum over i = 0, 1 is 2c−½c(Q(W₁)+Q(W₂)), and (h₂/2)Q(W) = cQ(W). The difference is c·¼(⟨ψ⟩_{W₂}−⟨ψ⟩_{W₁})² = ¼c³N², because ⟨τ'²⟩ is additive.
- N is continuous, bounded and periodic up to o(1); N² = k²+o(1) since c ≥ p/2Λ; ∫N = φ(y)−φ(x)+O(p); so k ≥ 2π/l−o(1), N has no zero, φ is affine up to o(1), and Γ is a circle. **Correct.**
- *Numerical test* (own script, `t3.py`): c₂(u)−c₁(u)−c₁(u+p) against ¼p³N², with c_j computed from the integrals of λ, random slopes that jump on the scale 0.25p and 0.7p, |τ'| ≤ 1.5p, constant κ and κ with jumps on the scale of p. The difference divided by p³ is ≤ 0.075, 0.019, 0.005, 0.0014 for p = 0.04, 0.01, 0.0025, 0.0006: proportional to p, as the error term says. Without τ' in N the difference does not tend to 0.
- Every case in the statement is covered: first condition of (eq:regarm) → Step 1 is empty; (eq:regspeed) instead → Step 1; constant gap with |τ'| ≤ Λp needs neither. M_h is removed from `lem:osc` and no longer used.

### Item by item
| report | in the manuscript and right | remark |
|---|---|---|
| A: A1, A2, A4, A5, A6 | yes | A4 also has the sentence on `thm:W` |
| A: A3 | yes | (i)-(iii) are in; D8 |
| A: m1-m6, m8-m10 | yes | m8: "their areas have a finite sum" is not said; harmless |
| A: m7 | in part | s₀<t₀<s₀+1 is in; D9 for the constant |
| B: S1, R1, R3, R4, R6, R7 | yes | R5 is not needed after S1 |
| B: R2 | yes, but | D6 |
| B: section 7 | yes | slope mean, reversal of the parameter, side √2 g, C^{1,1} runs |
| C: R1-R8, M1-M7 | yes | R8 has the correct extra condition "if the ring itself has none" |
| C, section 4: example that the hypotheses of the ring theorems can be met | **missing** | recommended, two lines; text in report C |

### Texts before Section `sec:eight`
- `prop:blocks`: the new hypotheses (α of measure 0, W integrable) are sufficient: |U_m| = |{W ≥ m}|, Σ|U_m| = ∫max(W,0) < ∞, so every N_j is finite. Smoothness is not used.
- `cor:packet` remark: right; it agrees with `short_gaps` in `formal/LayerTransfer.lean`, which does not assume a finite intersection.
- After `thm:jump`: right, by `cor:primitive`(2), (3). After `prop:tight`: right, up to the ends of the arcs. `rem:parallel`: right.

### Still inconsistent with the new section (probably planned together with `%%TABLE8%%`)
- Table `tab:seven`: "does γ itself have arcs near the layers of its approximations?" and "thin ring of parallel turns that are not round" are still **open**.
- Table `tab:road`, row (O2'): "parallel turns that are not round, in a thin ring", with the reference to `rem:parallel`.
- Section `sec:open`: the question "Does the curve itself have arcs close to these layers?" in *Dense packets*, and the first question in *Arms around the bad point*. In *Infinite linkage* add a reference to `prop:where`.

## 4. Order of importance
D6 and D2 (false sentences), D1 and D3 (overclaims), then D4, D7, D8, D9. D5 is optional.
