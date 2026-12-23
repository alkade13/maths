# Where to find what in the cached sources

For checking quotations. Line numbers refer to the pinned versions that `fetch.sh` downloads; run it first.

How to read an entry:
- **Quotation:** raw LaTeX, copied from the file with line breaks folded; `[…]` marks an omission. A script checked that every quotation occurs in the stated lines, in order.
- **Number:** as printed in the official arXiv PDF of the same version, not counted from the source.
- **Text below a quotation:** my comment, not a claim of the authors. "Not in the paper" means that a text search and a reading of the relevant sections found nothing; I did not read every paper in full.

## a. 1505.07430v2 — Leclercq, Zapolsky, "Spectral invariants for monotone Lagrangians"

**a1. Standing assumption on M and L** — §1.1 — `1505.07430/MonotoneLagrSI.tex:331`
> `Throughout this paper we fix a closed […] connected symplectic manifold $(M,\omega)$ of dimension $2n$ and a closed connected Lagrangian submanifold $L \subset M$.`

**a2. Convex at infinity** — footnote 1 — `1505.07430/MonotoneLagrSI.tex:331`
> `In this paper we limit ourselves to closed symplectic manifolds, however, […] it is straightforward to generalize to the case of manifolds which are convex at infinity`

A remark, not a theorem: no proof is given for the non-closed case.

**a3. Minimal Maslov number, and the period A** — §1.1 — `1505.07430/MonotoneLagrSI.tex:336`
> `In this paper we assume that $L$ is \emph{monotone of minimal Maslov number at least two}. […] the group of periods $\omega\big(\pi_2(M,L)\big) \subset \R$ is infinite cyclic; in this case we let $\sfA = \tau N_L\in \R_{>0}$ be its positive generator.`

**a4. QH(L) nonzero** — §1.1 — `1505.07430/MonotoneLagrSI.tex:355`
> `It follows that $QH_*(L) \neq 0$ if and only if $[L] \neq 0$. \emph{We assume that this is the case throughout the text.}`

See g3–g5: for a displaceable L this assumption fails.

**a5. Path space: both ends on the same L** — §2.2.1 — `1505.07430/MonotoneLagrSI.tex:609`
> `\Omega_L = \big\{\gamma \fc [0,1] \to M\,|\, \gamma(0),\gamma(1) \in L\,,[\gamma] = 0 \in \pi_1(M,L)\big\}`

**a6. Action functional** — §2.2.1 — `1505.07430/MonotoneLagrSI.tex:625`
> `\cA_{H:L}\big(\wt\gamma = [\gamma,\wh\gamma] \big) = \int_0^1 H_t \big(\gamma(t) \big)\, dt - \int_{\dot D^2}\wh\gamma^*\omega\,.`

**a7. Direction of the Floer equation** — Remark 16 — `1505.07430/MonotoneLagrSI.tex:655`
> `the Floer equation $\ol\partial_{H,J} u = 0$ can be considered as the negative gradient flow equation for the action functional.`

Homological convention; the differential lowers the action.

**a8. Sign of the Hamiltonian vector field** — §2.2.1 — `1505.07430/MonotoneLagrSI.tex:719`
> `defined via $\omega \big(X_K(\xi),\cdot \big) = - dK(\xi)$`

**a9. Boundary operator squares to zero, one Lagrangian** — Theorem 17, quoted from Zapolsky, no proof here — `1505.07430/MonotoneLagrSI.tex:677-680`
> `$\partial_{H,J}^2 = 0$. \qed […] This allows us to define the \tb{Lagrangian Floer homology} $HF_*(H,J:L)$`

**Boundary operator for a pair (L, L'): not in the paper.** The only Lagrangian Floer complex is CF(H:L), with both ends on one L. What the paper has for two Lagrangians is a comparison of the spectral invariants of L and of a Hamiltonian isotopic L' (next two entries), products L_1 × L_2 (§2.8, l.1067-1073; Theorem 31), and transport by a symplectomorphism ψ(L) (§2.9, l.1099-1105). No "m_0" appears.

**a10. Comparison of L and L' (1)** — Proposition 6 — `1505.07430/MonotoneLagrSI.tex:469-471`
> `Let $L$ and $L'$ be Hamiltonian isotopic Lagrangians. […] | \ell (\alpha ; H) - \ell'(\varphi_*(\alpha) ; H) | \leq \| \varphi \|`

**a11. Comparison of L and L' (2)** — Proposition 7 — `1505.07430/MonotoneLagrSI.tex:483-485`
> `| \ell (\alpha ; H) - \ell'(\alpha' ; H) | \leq \|\wt L\|`

The norm of the path of Lagrangians is defined at l.480 as an infimum of ∫ osc_M(H_t) dt.

**a12. Filtration by action** — §3.1 — `1505.07430/MonotoneLagrSI.tex:1160-1166`
> `Thus the action decreases along Floer trajectories, the boundary operator preserves the above filtration, and $CF^a_*(H:L) \subset CF_*(H:L)$ is a subcomplex.`

CF^a uses the strict inequality "action < a" (l.1161).

**a13. Definition of the spectral invariant** — §3.1 — `1505.07430/MonotoneLagrSI.tex:1168-1172`
> `\ell(\alpha;H,J) = \inf \big\{ a \in \bb R : \PSS^{H,J}(\alpha) \in \im(i_*^a) \big\} \,.`

**a14. Inequality with the maximum over all of M** — Equation (12), §3 — `1505.07430/MonotoneLagrSI.tex:1139-1142`
> `\int_0^1 \min_M(H^1 - H^0)\,dt \leq \ell(\alpha;H^1,J^1) - \ell(\alpha;H^0,J^0) \leq \int_0^1 \max_M(H^1 - H^0)\,dt\,.`

Proof in §3.2, l.1192-1231. The bound is over M, not over L. The version with min/max over L is "Lagrangian control" (l.1450-1451) and bounds ℓ(α;H) itself, not a difference.

**a15. The same at chain level** — §3.2 — `1505.07430/MonotoneLagrSI.tex:1197`
> `maps $CF_*^a(H^0:L)$ into $CF_*^{a+b}(H^1:L)$ where $b = \int_0^1 \max_M(H^1_t-H^0_t)\,dt + \epsilon$.`

**a16. Spectrum** — Lemma 22 — `1505.07430/MonotoneLagrSI.tex:1258-1261`
> `The action spectrum $\Spec (H:L) \subset \R$ is a closed nowhere dense subset. \qed`

**"Measure zero" is stated nowhere in the paper.** There is no proof either: l.1258 says it "can be proved similarly to the Hamiltonian case" and cites Oh.

**a17. Periodicity by A (1)** — proof of Theorem 27, Spectrality — `1505.07430/MonotoneLagrSI.tex:1474`
> `Recall that $\omega \big(\pi_2(M,L) \big) = \Z \sfA $ is a discrete subset of $\bb R$.`

**a18. Periodicity by A (2)** — proof of Theorem 27, Lagrangian control — `1505.07430/MonotoneLagrSI.tex:1632`
> `\Spec(H^s) = \Big\{ s\cdot\! \int_0^1 c(t) \, dt + k \sfA \,\big|\, k \in \bb Z \Big\} \,.`

Only for H with H|_L = c(t). I found no separate statement "Spec(H:L) + A = Spec(H:L)"; it has to be derived from recapping.

**a19. Main list of properties** — Theorem 2 (general form: Theorem 27, l.1425-1460; for isotopies: Theorem 33, l.1707ff) — `1505.07430/MonotoneLagrSI.tex:370-391`
> `\item[Triangle inequality] For all $\alpha$ and $\beta$: $$\ell(\alpha \star \beta; H \sharp K) \leq \ell(\beta;H) + \ell(\alpha;K)\,.$$`

Greene–Lobb cite this paper as "Theorem 3" and "Theorem 36"; in arXiv v2 the lists are Theorems 2, 27 and 33. They cite the journal version (J. Topol. Anal. 10 (2018)), whose numbering I could not check.


## b. 1507.02253v2 — Zapolsky, "The Lagrangian Floer-quantum-PSS package …"

**b1. Assumption on M** — §1.2 and its footnote — `1507.02253/Full.tex:245`
> `Let us fix a closed […] With straightforward modifications, everything said here can be formulated for open symplectic manifolds which are convex at infinity […] connected symplectic manifold $(M,\omega)$ of dimension $2n$ and a closed connected Lagrangian submanifold $L$.`

**b2. Assumption on L** — §1.2 — `1507.02253/Full.tex:252`
> `\tb{Throughout this paper we assume that $L$ is monotone and that its minimal Maslov number is at least $2$.}`

**b3. Assumption (O) and characteristic 2** — §1.2, Remark 1.1 — `1507.02253/Full.tex:260-267`
> `\tb{Assumption (O): the class $w_2(TL)$ vanishes on the image of the boundary homomorphism $\pi_3(M,L) \to \pi_2(L)$.} […] If only coefficients in a ring of characteristic $2$ are required, this assumption is not needed.`

**b4. Path space and action** — §1.3 — `1507.02253/Full.tex:294-298`
> `\cA_{H:L}([\gamma,\wh\gamma]) = \int_0^1 H_t(\gamma(t))\,dt - \int \wh\gamma^*\omega\,.`

**HF(L0, L1) for two different Lagrangians: not treated.** The path space (l.294) has both ends on one L. A search for a second Lagrangian or for "m_0" finds nothing.

**b5. PSS isomorphism** — Theorem 1.3 — `1507.02253/Full.tex:281-283`
> `\PSS \fc HF_*(L) \to QH_*(L)\,,$$ which is a unital algebra isomorphism.`

**b6. N_L = 2: when bubbling can occur** — §3.6.3.1 — `1507.02253/Full.tex:866-870`
> `Case I: $N_L \geq 3$ or $y_- \neq y_+$, and Case II: $N_L = 2$ and $y_- = y_+$.`

**b7. N_L = 2: what the extra boundary is** — §3.6.3.1 — `1507.02253/Full.tex:883`
> `another possibility for noncompactness opens up, that of bubbling off of Maslov $2$ disks attached to endpoints of the Hamiltonian orbit $y$.`

The boundary formula, l.879-882, has two extra terms: disks through y(0) for J_0 and through y(1) for J_1.

**b8. N_L = 2: section with the proof** — §6 (proof for HF in §6.1, l.3132-3164) — `1507.02253/Full.tex:3130`
> `Here we show that the boundary operators on Lagrangian Floer and quantum homologies square to zero when there is bubbling present. By index considerations this only happens when $N_L = 2$.`

**b9. N_L = 2: how the two terms cancel** — §6.1 — `1507.02253/Full.tex:3150-3152`
> `\wt\cM(a) = \{(t,u)\,|\, t\in[0,1],\, u \in \wt\cM(J_t,a(t))\}\,. […] We claim that whenever $\Delta$ is a connected component of $\cM(a)$ with boundary points $(t,[u]),(t',[u'])$, then $C(u) + C(u')$ vanishes.`

a(t) is the boundary path of a capping, so it runs inside L from y(0) to y(1) (l.3150). The argument therefore uses that both ends lie on the same connected L. For a pair (L0, L1) one would have to compare two disk counts; the paper does not do this.


## c. 2404.05179v3 — Greene, Lobb, "Floer homology and square pegs"

**c1. Ambient manifold and Lagrangians** — §1.4 — `2404.05179/gobbets/sec_intro.tex:100-103`
> `a pair of cleanly intersecting, monotone Lagrangian tori: \[ L_0 = \gamma \times \gamma \subset \bC^2 \,\,\, {\rm and} \,\,\, L_1 = R_\theta(L_0) \subset \bC^2 {\rm .} \]`

The ambient manifold is C², which is not closed; H = |z−w|²/4 is unbounded there.

**c2. Strips must avoid the diagonal** — §1.4, condition (5) — `2404.05179/gobbets/sec_intro.tex:142-146`
> `the closure of the image $u(\bR \times [0,1])$ is disjoint from $\Delta(\bC)$.`

This makes the homology different from the usual HF of the pair in C².

**c3. The homology is nonzero** — §1.4, from Theorem 2.26 — `2404.05179/gobbets/sec_intro.tex:155-158`
> `\JF_*(\gamma,\theta,\mathcal{D}) = (\bF_2)_{(2)} \oplus (\bF_2)_{(1)}.`

**c4. No disk bubbling** — Lemma 2.22 — `2404.05179/gobbets/differential.tex:218-222`
> `There is no disc bubbling.`

So there is no m_0 term in Jordan Floer homology.

**c5. Regularity of γ in the construction** — Definition 2.6 — `2404.05179/gobbets/subsec_admissible_curves.tex:61-63`
> `An \emph{admissible triple} $(\gamma, \theta, h_t)$ is a real analytic Jordan curve $\gamma$, an angle $0 < \theta < \pi$, and a time-dependent Hamiltonian perturbation`

**c6. Sign convention** — §2.1 — `2404.05179/gobbets/hamiltonians.tex:2`
> `the Hamiltonian vector field $X_t$ defined implicitly by $d \cH_t = \omega(\cdot, X_t)$`

Same as Leclercq–Zapolsky; opposite to 2604.17116, l.414, which uses ω(X_H, −) = dH.

**c7. Action** — §3 (also Definition 2.28) — `2404.05179/gobbets/actions_rectangles.tex:10-15`
> `\cA_{\cH_t}(\tau) = \int_0^1 \cH_t \circ \tau(t) dt - \int_{[0,1]^2} {\widehat{\tau}}^*\omega`

Uses the unique capping that avoids the diagonal (Lemma 2.8), so there is no indeterminacy by periods.

**c8. Definition of ℓ (1)** — §4 — `2404.05179/gobbets/spectral_invariants.tex:14-18`
> `\ell(\gamma, \theta, h_t, J_t, g) := \inf_a \{ g \in \mathrm{Im}( i_a : JF^{\cA \le a}(\gamma,\theta,h_t,J_t) \to JF(\gamma,\theta,h_t,J_t)) \} […] Taking $h_t \to 0$, we arrive at a spectral invariant`

**c9. Definition of ℓ (2)** — §4 — `2404.05179/gobbets/spectral_invariants.tex:22-29`
> `\ell(\gamma, \theta) := \ell(\gamma, \theta, \beta) \] […] Extend the domain of the spectral invariant to $[0,\pi]$ by setting $\ell(\gamma,0) = 0$ and $\ell(\gamma,\pi) = \area(\gamma)$.`

β is the class of Maslov degree 2.

**c10. Duality** — §4 — `2404.05179/gobbets/spectral_invariants.tex:23-28`
> `We note without proof that the spectral invariants […] \ell(\gamma, \theta, \alpha) + \ell(\gamma, \pi - \theta, \beta) = \area(\gamma) {\rm .} \] […] The duality property is proven in the sequel \cite{greenelobb4}.`

The two sides use different classes, α and β. The sequel is "Square pegs between two graphs", arXiv:2407.07798 (id checked, not cached).

**c11. Properties: hypothesis and spectrality** — Proposition 4.1 — `2404.05179/gobbets/spectral_invariants.tex:31-40`
> `Let $\gamma$ be a real analytic Jordan curve. […] \item \emph{Spectrality.} The value $\ell(\gamma, \theta)$ is equal to the action of an inscribed $\theta$-rectangle of $\gamma$. […] \item \emph{Monotonicity.}`

**c12. Properties: area bound and Lipschitz constant** — Proposition 4.1 — `2404.05179/gobbets/spectral_invariants.tex:41-42`
> `\item \emph{Area bound.} $0 \leq \ell(\gamma, \theta) \leq \area(\gamma)$. […] is Lipschitz continuous with Lipschitz constant $\rad(\gamma)^2$.`

**c13. How they are proved** — proof of Proposition 4.1 — `2404.05179/gobbets/spectral_invariants.tex:47`
> `These properties follow from corresponding properties of the spectral invariants collected in \cite[Theorem 3]{leczap}, which carry over directly to our setting without change:`

The cited paper assumes M closed and QH(L) ≠ 0; here M = C² and the strips avoid the diagonal. The transfer is asserted, not proved.

**c14. Proof of the Lipschitz bound** — proof of Proposition 4.1 — `2404.05179/gobbets/spectral_invariants.tex:59`
> `The Lipschitz bound follows by combining continuity and Lagrangian control in \cite[Theorem 3]{leczap}, noting that, by definition, $\max \{ \theta \cdot |z-w|^2/4 : (z,w) \in \gamma \times \gamma \} = \theta \cdot \rad(\gamma)^2$.`

The maximum is taken over γ × γ. The continuity property they cite has the maximum over all of M (entry on equation (12) above), which is infinite for this H on C².

**Subadditivity / triangle inequality: not in 2404.05179v3** (searched all .tex files). It is stated in 2604.17116, below.

**c15. Approximation, rectifiable limit** — Lemma 5.1 (No shrinkout) — `2404.05179/gobbets/inscription_results.tex:9-15`
> `Suppose that $\gamma_n$ is a sequence of parametrized real analytic Jordan curves of bounded length, which converge in $C^0$ to a Jordan curve $\gamma$, with $\area(\gamma_n) = \area(\gamma)$ for all $n$.`

Conclusion: if ε < A(Q_n) < area(γ) − ε for some ε > 0, then γ inscribes a non-degenerate θ-rectangle.

**c16. Tiny rectangles with large action** — §5, after Lemma 5.1 — `2404.05179/gobbets/inscription_results.tex:24-29`
> `\item Each $\gamma_n$ inscribes a $\theta$-rectangle $Q_n$ with all vertices inside $B_n$, \item And each $Q_n$ has associated action $\pi/2$.`

Without the length bound, l.18 says only that the Q_n shrink to a point of non-rectifiability.

**c17. Dependence on γ (1)** — §1.2 — `2404.05179/gobbets/sec_intro.tex:63`
> `The spectral invariants are robust under approximation of an arbitrary Jordan curve by real analytic ones.`

Informal. No theorem in the paper makes this precise.

**c18. Dependence on γ (2)** — §1.6 — `2404.05179/gobbets/sec_intro.tex:187`
> `The analytic difficulty is that it is tricky to define continuation maps giving chain homotopy equivalences between chain complexes $\JFC(\gamma,\theta)$ for varying $\gamma$.`

**c19. Dependence on γ (3)** — §1.6 — `2404.05179/gobbets/sec_intro.tex:196`
> `it is possible to draw a Jordan curve with an inscribed rectangle whose action changes, under a small local isotopy adding $\epsilon$ to the area bounded by the curve, by $N \epsilon$.`

**c20. Main theorem** — Theorem A — `2404.05179/gobbets/sec_intro.tex:72-75`
> `If $\gamma \subset \bR^2$ is a rectifiable Jordan curve, then there exists an interval $I \subset (0, \pi)$ of length at least $\area(\gamma)/\rad(\gamma)^2$ such that`


### c, continued. 2604.17116v1 — Greene, Lobb, "Jordan curves inscribe a positive measure of rectangles"

**c21. Setting** — §2 — `2604.17116/arxiv.tex:260-265`
> `Fix a smooth Jordan curve $\gamma \subset \bC$ and an angle $0 < \theta < \pi$. […] We abbreviate by $\ell(\gamma,\theta)$ the spectral invariant attached to the homogeneous element in grading 2.`

Regularity gap to note: 2404.05179 constructs JF only for real analytic γ; here the properties are stated for smooth γ with a citation to it.

**c22. Monotone** — §2 — `2604.17116/arxiv.tex:267-268`
> `it defines a monotone increasing bijection $\ell(\gamma,\cdot) : [0,\pi] \longrightarrow [0,A(\gamma)]$.`

**c23. Lipschitz** — §2 — `2604.17116/arxiv.tex:269-270`
> `it is Lipschitz continuous in $\theta$ with Lipschitz constant $R(\gamma)^2$.`

R(γ) is half the diameter (l.214).

**c24. Spectrality** — §2 — `2604.17116/arxiv.tex:271-272`
> `there exists an inscribed $\theta$-rectangle $P$ in $\gamma$ for which $\ell(\gamma,\theta) = \cA(P)$.`

**c25. Subadditivity** — §2, "Triangle Inequality" — `2604.17116/arxiv.tex:273-277`
> `for all angles $\theta_1, \theta_2 \ge 0$ such that $\theta_1 + \theta_2 \le \pi$, we have \[ \ell(\gamma,\theta_1+\theta_2) \le \ell(\gamma,\theta_1) + \ell(\gamma,\theta_2). \]`

Stated without proof, with a citation at l.265 to 2404.05179 and Leclercq–Zapolsky.

**c26. Lower bound derived from it** — proof of Theorem B — `2604.17116/arxiv.tex:299-301`
> `to obtain $\ell(\gamma_n,\pi/k) \ge A(\gamma) / k$ for all $k \ge 1$.`

With k = 2: ℓ(γ_n, π/2) ≥ A(γ)/2 for every smooth approximant.

**c27. Derivative formula, outline** — §2, "Derivative Property" — `2604.17116/arxiv.tex:313-314`
> `for an open dense subset of smooth Jordan curves $\gamma$, there exists a set $\Theta(\gamma) \subset (0,\pi)$ of full measure […] and there exists an inscribed $\theta$-rectangle $P$ in $\gamma$ such that $\ell'(\gamma,\theta) = R(P)^2$.`

**c28. Derivative formula, precise** — Theorem 5.1 — `2604.17116/arxiv.tex:551-555`
> `Let $f \in \Emb^\infty_\mathrm{reg}(S^1,\bC)$ and let $\gamma = f(S^1) \subset \bC$. Then there exists a subset $\Theta(\gamma) \subset (0,\pi)$ of full measure such that every $\theta \in \Theta(\gamma)$ is a point of differentiability`

It holds for almost every θ, so it says nothing about one fixed angle such as θ = π/2. Θ(γ) is the set of regular values where ℓ is differentiable (l.564).

**c29. Derivative of the action along a path of intersection points** — Proposition 4.1 — `2604.17116/arxiv.tex:491-494`
> `the derivative of $\cA(p_s)$ at $s=T$ equals $H(p_T)$.`

**c30. Genericity** — Theorem 3.1 — `2604.17116/arxiv.tex:445-448`
> `With respect to the $C^\infty$ topology on $\Emb^\infty(S^1,\bC)$, there exists an open dense subset $\Emb^\infty_\mathrm{reg}(S^1,\bC)$`

**c31. Dependence on γ** — §2 — `2604.17116/arxiv.tex:281-284`
> `Approximate $\gamma$ in $C^0$ by a sequence of smooth Jordan curves $\gamma_n$, each enclosing area $A(\gamma)$. […] By passing to a convergent subsequence, we may assume that (a) $L := \lim_{n \to \infty} \ell(\gamma_n,\theta)$ exists`

**Neither Greene–Lobb paper states that ℓ(γ, θ) is continuous in γ, in C^0, Hofer distance or area of the symmetric difference.** The limit exists only along a subsequence.

**c32. Main theorems (1)** — Theorem A — `2604.17116/arxiv.tex:217-220`
> `If $\gamma \subset \bC$ is a Jordan curve, then there exists a subset $\cS(\gamma) \subset (0, \pi)$ of measure at least $B(\gamma)$ such that for all $\theta \in \cS(\gamma)$, $\gamma$ inscribes a $\theta$-rectangle.`

B(γ) = A(γ)/R(γ)² (l.214).

**c33. Main theorems (2)** — Theorem B — `2604.17116/arxiv.tex:228-231`
> `If $\gamma \subset \bC$ is a rectifiable Jordan curve, then $\gamma$ inscribes a $\theta$-rectangle for all $0 < \theta < B(\gamma)$.`


## d. 2412.21057v5 — Asano, Ike, "The Rectifiable Rectangular Peg Problem"

Numbers are those of **v5 (10 December 2026)**. Lemma 4.7 is new in v5; v4's Lemma 4.6 is Lemma 4.8 in v5. Check the version whenever a number is cited.

**d1. Existence of the sheaf quantization** — Proposition 3.1 — `2412.21057/main.tex:517-520`
> `There exists a simple object $\Fstd \in \Tam(T^*M^2)$ such that $\DMS(\Fstd)=\Lambda$ and such an object is unique up to degree shift. Moreover, $\Hom(\Fstd,\Fstd) \simeq H^*(S^1)$.`

**d2. Uniform lower bound** — Lemma 4.7 — `2412.21057/main.tex:1050-1055`
> `For each $\theta\in(0,\pi)$, there exists $\varepsilon_\theta>0$ such that \[ a(\theta,C_n)\ge\varepsilon_\theta \quad \text{for every }n. \]`

Setting (l.1042-1048): Hamiltonian diffeomorphisms φ_n → φ in C^0, C_n = φ_n(C_0), and a(θ,C_n) in [0,π].

**d3. Value lies strictly inside** — Lemma 4.9 — `2412.21057/main.tex:1202-1204`
> `For any $\theta\in (0,\pi)$, one has $a(\theta,\cur) \in (0, \pi)$.`

Its proof shows a(θ,C) + a(π−θ,C) ≤ π (l.1208-1211). The enclosed area is normalized to π.

**d4. Sufficient condition** — Remark 4.2 — `2412.21057/main.tex:817-826`
> `if there exists a critical value $a_0 \in \bR$ such that \[ \Gamma(\rho^{-1}(\Delta_{\cur});\muhom(F_{\cur}, T_{a_0} R_\theta F_{\cur})|_{\rho^{-1}(\Delta_{\cur})}) \simeq 0, \] then $C$ inscribes a $\theta$-rectangle.`

**d5. What is known about that condition** — Remark 4.2 — `2412.21057/main.tex:825`
> `The only reasonable case the authors know for ensuring the vanishing is the assumption for the conic microsupport in \cref{thm:main_sheaves}.`

**d6. Reduction of the general problem** — Remark 5.7 — `2412.21057/main.tex:1596-1599`
> `the Rectangular Peg Problem for any Jordan curve would be solved affirmatively if the cohomology vanishing in \cref{rem:suff_cond_muhom} holds for Jordan curves with measure zero.`

**d7. Positive measure is easy** — Remark 5.5 — `2412.21057/main.tex:1565-1568`
> `If the measure of $\cur$ is non-zero, $\cur$ inscribes a $\theta$-rectangle for any $\theta \in (0,\pi)$ by Lebesgue's density theorem.`

**d8. C^0 limits** — Proposition 5.1 — `2412.21057/main.tex:1245-1251`
> `Then the sequence of sheaf quantizations $(F_{C_n})_n$ is a Cauchy sequence (after translation to the $\bR_t/\pi \bZ$-direction), whose limit object $F$ is limit constructible.`

Hypotheses: smooth c_n → c in C^0, all enclosed areas equal to π. No bound on length or primitives.

**d9. Main theorem** — Theorem 1.3 (definition of the lift: Definition 1.1, l.89-99) — `2412.21057/main.tex:110-113`
> `Let $c \colon S^1 \to \bR^2$ be a Jordan curve that admits a continuous Legendrian lift. Then $c$ inscribes a $\theta$-rectangle for any $\theta \in (0,\pi)$.`

**d10. Correction history** — closing section "Use of AI and the revision to this version" — `2412.21057/main.tex:1687-1692`
> `On December~3, 2026, Olli Paloviita reported an error that AI had identified in the proof of Lemma~4.6 in arXiv v4`


### d, continued. 2609.11598v3 — Asano, Ike, "Liouville regular Jordan curves"

**d11. Definition of Liouville regular** — Definition 1.2 — `2609.11598/main.tex:72-84`
> `if there exists a sequence of $C^1$-embeddings $c_n\colon S^1\to\bR^2$ such that […] \item $c_n\to c$ uniformly; […] there exists a continuous function $f \colon\bR\to\bR$ such that $f_n \to f$ uniformly on every compact subset of $\bR$.`

f_n(t) is the integral from 0 to t of (c_n∘e)^*λ, with λ = ξ dx. Same class as "admits a continuous Legendrian lift" (Remark 1.3, l.86-90).

**d12. Peg theorem** — Theorem 1.1 — `2609.11598/main.tex:63-66`
> `Let $R$ be a rectangle in $\bR^2$. Every Liouville regular Jordan curve inscribes a rectangle similar to $R$.`

**d13. Main theorem, variation (1)** — Theorem 1.6 — `2609.11598/main.tex:134-147`
> `$\gamma=(x_\gamma,\xi_\gamma)$ with $\xi_\gamma$ of finite $p$-variation and $x_\gamma$ of finite $q$-variation, for some $p,q\geq1$ satisfying \[ \frac1p+\frac1q>1; \]`

c must be a cyclic concatenation of finitely many arcs, each of this type (i), or type (ii) or (iii) of the next entry.

**d14. Main theorem, variation (2)** — Theorem 1.6 — `2609.11598/main.tex:143-144`
> `\item $x_\gamma$ has bounded variation and $\xi_\gamma$ is continuous; \item the image of an arc of type (i) or (ii) under an area-preserving bi-Lipschitz homeomorphism of $\bR^2$.`

**d15. Main theorem, conformal** — Theorem 1.7 — `2609.11598/main.tex:163-168`
> `If $\lim_{r\nearrow1}\tau_\varphi(r)=0$, then the boundary $\partial\Omega$ is Liouville regular. In particular, if $\Omega$ is a H\"older domain, then $\partial\Omega$ is Liouville regular.`

τ_φ(r) is the supremum over θ of the length of the image of the radial tail [r,1)e^{iθ} (l.155-161). The theorem also covers John domains and quasicircles.

**d16. Conformal estimate** — Theorem 4.1 — `2609.11598/main.tex:701-725`
> `\sup_{0\leq t\leq2\pi}|f_s(t)-f_r(t)| \leq E(r)+2M\tau_\varphi(r)`

E(r) = Area(Ω \ φ(rD)), M = sup |ξ|. Sufficient condition only; I found no claim that conformal approximation works for every Liouville regular curve.

**d17. Conformal maps are no worse than other maps** — Remark 4.5 — `2609.11598/main.tex:841-845`
> `If $\tau_{\psi}(r) \to 0$ as $r\nearrow1$, then for any biholomorphism $\varphi \colon \bD \to \Omega$, one has $\tau_{\varphi}(r) \to 0$ as $r\nearrow1$.`

Via the Gehring–Hayman inequality.

**d18. Spirals** — Theorem 6.3 — `2609.11598/main.tex:1078-1085`
> `The spiral $\gamma_{\alpha,\beta}$ is Liouville regular if and only if \[ 2\alpha>1, \quad\text{or}\quad 2\alpha=1\ \text{ and }\ 2\beta>1. \]`

ρ(θ) = θ^{-α}(log θ)^{-β} (l.938-943). So α = 1/4, α = 1/3 and critical Fermat α = 1/2, β = 0 are **not** Liouville regular.

**d19. Subarcs inherit the property** — Lemma 2.2 — `2609.11598/main.tex:263-265`
> `Every subarc of a Liouville regular Jordan arc or Jordan curve is also Liouville regular.`

So a Jordan curve that contains a non-regular spiral arc is not Liouville regular.

**d20. Failure without infinite coiling** — Proposition 6.6 — `2609.11598/main.tex:1312-1320`
> `There exists a Jordan arc $\gamma\colon[0,1]\to\bR^2$ that is $C^\infty$ on $(0,1]$ and differentiable at $0$`

… "but not Liouville regular" (l.1319).

**d21. Non-unique primitive** — Proposition 7.3 — `2609.11598/main.tex:1758-1760`
> `is a Liouville regular Jordan arc of positive planar Lebesgue measure. Moreover, it admits two distinct Liouville primitives normalized to vanish at $0$.`

For image of measure zero the primitive is unique (2412.21057, Remark 5.6, l.1589-1594).

**d22. Scope** — §1 — `2609.11598/main.tex:188`
> `We emphasize that the class of curves known to inscribe a rectangle of any similarity class is \emph{not} enlarged here`


## e. 2609.04918v1 — Li, Pan, "Rectangular Pegs on Jordan Curves of Finite p-Variation"

**e1. Main theorem** — Theorem 1.1 — `2609.04918/finite_p_variation_rectangular_pegs.tex:107-111`
> `Let \(C\subset\R^2\) be a Jordan curve admitting a parametrization of finite \(p\)-variation for some \(1\leq p<2\). Then \(C\) inscribes a rectangle of every prescribed similarity class. In particular, \(C\) inscribes a square.`

Range: 1 ≤ p < 2, endpoint 2 excluded. Continuity: only that of a Jordan parametrization; p-variation is defined for continuous paths (l.97-105).

**e2. Approximation theorem** — Theorem 1.2 — `2609.04918/finite_p_variation_rectangular_pegs.tex:122-131`
> `For every \(q>p\), there are smooth Jordan embeddings \(\gamma_n\colon\T\to\R^2\) such that \[ |\gamma_n(0)-\gamma(0)| +\lVert\gamma_n-\gamma\rVert_{q\text{-var}} \longrightarrow0. \]`

**e3. Hölder case** — Corollary 4.3 — `2609.04918/finite_p_variation_rectangular_pegs.tex:440-444`
> `Let \(\gamma\colon\T\to\R^2\) be an \(\alpha\)-H\"older Jordan parametrization with \(1/2<\alpha\leq1\).`

**e4. Input used** — Theorem 4.2 — `2609.04918/finite_p_variation_rectangular_pegs.tex:410-417`
> `\begin{theorem}[{\cite[Theorem~1.1]{AsanoIke}}]\label{thm:AI}`

It cites Asano–Ike "Theorem 1.1"; in 2412.21057v5 that statement is Theorem 1.3.


## f. 1810.09865v1 — Kislev, Shelukhin, "Bounds on spectral norms and barcodes"

**f1. Assumption on M** — §2 (Preliminaries), opening — `1810.09865/prelim3.tex:12`
> `In this paper we consider closed connected symplectic manifolds $(M,\omega).$ Certain arguments could be adapted to a setting of open symplectic manifolds tame at infinity, or compact with convex boundary.`

**f2. Lipschitz bound, relative case** — Theorem B — `1810.09865/intro-continuation.tex:17-20`
> `Let $L$ in $M$ be wide. Then the barcode of $(L,H),$ as a function of $H,$ is Lipschitz in the spectral norm up to $\R$-shifts:`

Constant 1/2. "Wide" means QH(L) ≅ H(L) ⊗ Λ.

**f3. Lipschitz bound when QH(L) ≠ 0** — Proposition 36 — `1810.09865/betagamma.tex:8-11`
> `Let $L$ in $M$ be weakly monotone with $QH(L) \neq 0.$ […] \leq \frac{1}{2}(\gamma(L,G \# \overline{F}) + \beta(L,0))`

**f4. Continuity in C^0: a conditional statement** — Corollary 6 — `1810.09865/intro-continuation.tex:75-77`
> `If the spectral norm $\gamma:\Ham(M,\omega) \to \R_{\geq 0}$ on a weakly monotone symplectic manifold is $C^0$-continuous so are the maps $(\Ham(M,\om),d_{C^0}) \to (\barc',d'_{bottle}),$ $\phi \mapsto \cB'(\phi),$ $\phi \mapsto \cB'(L,\phi),$`

**The continuity of the spectral norm is a hypothesis here.** B' denotes barcodes up to shift.

**f5. Where the hypothesis is known** — Remark 9 — `1810.09865/intro-continuation.tex:89-91`
> `in the case of closed symplectically aspherical symplectic manifolds and of $(\C P^n, \om_{FS}),$ respectively`

Surfaces: Remark 8 (l.85-87). The same remark says that without passing to barcodes up to shift the map is C^0-discontinuous on surfaces.

**f6. Open manifolds** — Remark 51 (§7) — `1810.09865/discussion.tex:24-26`
> `Finally, we expect it to be possible to extend […] to the case when $(M,\omega)$ is (monotone or symplectically aspherical) open tame at infinity, or compact with convex boundary`

An expectation, for Theorems E and F, not a result.


### f, continued. **1608.05749 is the wrong id.** The paper meant is 1808.09790v2

arXiv:1608.05749 is "Solving a Mixture of Many Random Linear Equations by Tensor Decomposition and Alternating Minimization" (Yi, Caramanis, Sanghavi). It has nothing on symplectic topology. The Buhovsky–Humilière–Seyfaddini paper on the C^0-continuity of the spectral norm is arXiv:1808.09790, "The action spectrum and C^0 symplectic topology"; the entries below are from it.

**f7. Main theorem** — Theorem 1.1 — `1808.09790/c0barcode.tex:42-45`
> `Let $(M, \omega)$ be closed, connected, and symplectically aspherical. For any $a, b \in H_*(M) \setminus \{0\}$, the difference of spectral invariants $\gamma(a,b; \cdot): \Ham(M, \omega) \rightarrow \R$ is continuous with respect to the $C^0$ topology on $\Ham(M, \omega)$ and extends continuously to $\overline{\Ham}(M, \omega)$.`

**f8. What remains open** — Remark 1.2 — `1808.09790/c0barcode.tex:47`
> `The question of whether the spectral norm on $\Ham(M,\omega)$ is $C^0$-continuous on general symplectic manifolds remains open.`

Known cases listed there: aspherical, CP^n (Shelukhin), negative monotone (Kawamoto). C², or any non-closed M, is not covered.

**f9. Barcodes** — Corollary 1.3 — `1808.09790/c0barcode.tex:70-71`
> `Let $(M, \omega)$ be closed, connected, and symplectically aspherical. The mapping $$\B : (\Ham(M, \omega), d_{C^0} ) \rightarrow (\hatbarcodes, \dB) $$ is continuous and extends continuously to $\overline{\Ham}(M, \omega)$.`

Barcodes up to shift; the shift cannot be dropped (l.80). Hamiltonian Floer homology of M only; nothing about Lagrangian tori.

**f10. Symplectically aspherical** — §1 — `1808.09790/c0barcode.tex:37`
> `symplectic manifolds satisfying the condition $\omega|_{\pi_2(M)} = 0 = c_1|_{\pi_2(M)}$.`


## g. 0708.4221v1 — Biran, Cornea, "Quantum Structures for Lagrangian Submanifolds"

**g1. Assumptions** — §2.1 — `0708.4221/qrel.tex:303-305`
> `We shall only work in this paper with, connected, closed, monotone Lagrangians $L\subset (M^{2n},\omega)$ where $(M,\omega)$ is a tame monotone symplectic manifold.`

M need only be tame, so C^n is allowed, unlike in a.

**g2. Minimal Maslov number** — §2.1 — `0708.4221/qrel.tex:321-322`
> `Throughout this paper we shall assume that $L$ is monotone with $N_L \geq 2$.`

**g3. Example in C: QH = 0** — Example 2.2.7 — `0708.4221/qrel.tex:730-731`
> `Consider $S^{1}\subset \C$ the standard circle in the complex plane. Obviously, as $S^{1}$ is displaceable we have that $QH(S^{1})=HF(S^{1})=0$.`

The positive version Q⁺H never vanishes (l.740-747).

**g4. Displaceable L, general (1)** — §2.2.4 — `0708.4221/qrel.tex:761`
> `The single exception is the comparison with Floer homology - and, in particular, to show that $QH(-)$ vanishes for a displaceable Lagrangian.`

**g5. Displaceable L, general (2)** — Remark 5.1.4 b — `0708.4221/qrel.tex:4962-4965`
> `if $HF_{\ast}(L)=0$ (for example if $L$ is displaceable by a Hamiltonian diffeomorphism), then through each point in $L$ passes a $J$-holomorphic disk.`

**g6. QH is isomorphic to HF** — Theorem 2.1.1, part v — `0708.4221/qrel.tex:419-427`
> `there is an isomorphism $$QH_{\ast}(L)\to HF_{\ast}(L)$$ which is also canonical up to a shift in grading.`

**g7. Test for vanishing** — Proposition 6.1.4 (1) — `0708.4221/qrel.tex:9096-9100`
> `\item If $D_1 \neq 0$ then $QH_*(L)=0$.`

D_1 in H_1(L;Z_2) is the boundary class of the Maslov 2 disks through a generic point; defined just before, equations (102)-(103).

**There is no numbered theorem "QH(L) = 0 for displaceable L", and no general statement about L in C^n.** The displaceable case is used as a known fact in the three passages above; the only example in C^n is the circle in C (n = 1). Every closed L in C^n is displaceable by a translation, cut off to have compact support; that step, and hence QH(γ×γ) = 0 in C², is my deduction and is not in the paper.


## h. 2203.02613v1 — Chambers, "On the square peg problem"

**h1. Main theorem, hypothesis (1)** — Theorem 1.3 — `2203.02613/Inscribed.tex:104-109`
> `Suppose that $\gamma$ is a $C^2$ Jordan curve in $\mathbb{R}^2$ with unsigned curvature bounded above by $\kappa > 0$. Suppose that $\beta$ is a Jordan curve […] so that there is a continuous function $f$ from the image of $\beta$ to the image of $\gamma$ […] $$ || f(x) - x|| < \frac{1}{10 \kappa}.$$`

**h2. Main theorem, hypothesis (2) and conclusion** — Theorem 1.3 — `2203.02613/Inscribed.tex:110-113`
> `The map $f \circ \beta$ from $S^1$ to the image of $\gamma$ has winding number $1$ (with respect to the identity function on $\gamma$). […] Then $\beta$ contains an inscribed square.`

The closeness is C^0 with the strict bound 1/(10κ), and depends on the curvature of the nearby C² curve. The abstract swaps the names: there γ is the rough curve and β the C² one. The introduction (l.116-119) also mixes them.

**h3. Annulus theorem** — Theorem 1.2 — `2203.02613/Inscribed.tex:83-89`
> `Suppose that $\gamma$ is a Jordan curve which lies inside an annulus with inner radius $r$ and outer radius $R$ with $$ r \leq R \leq (1 + \sqrt{2}) r.$$`

And γ homotopic to the outer boundary component.


## i. 2301.01340v1 — Hugelmeyer, "Inscribed Squares and Relation Avoiding Paths"

**i1. Bad Jordan curve** — §1 — `2301.01340/Squares.tex:64`
> `we define a \emph{bad Jordan curve} to be a Jordan curve with no inscribed squares.`

**i2. Theorem 1** — Theorem 1 — `2301.01340/Squares.tex:86-88`
> `Every bad Jordan curve has a square envelope.`

No regularity is assumed.

**i3. Square envelope, map** — Definition 1 — `2301.01340/Squares.tex:66-69`
> `we define $S_1(a,b) = a + T(b-a)$ and $S_2(a,b) = b + T(b-a)$. […] A \emph{square envelope} of $\gamma$ is a pair of continuous functions mapping from $\R$ to the plane, $e_1, e_2: \R\to \R^2$, such that all of the following are true.`

T is the rotation by 90 degrees counterclockwise.

**i4. Square envelope, conditions 1–2** — Definition 1 — `2301.01340/Squares.tex:72-73`
> `\item[1)] For all $x\in \R$, $e_1(x)$ and $e_2(x)$ are in the open exterior of $\gamma$. \item[2)] For all $x\in \R$, $S_1(e_1(x),e_2(x))$ and $S_2(e_1(x), e_2(x))$ are in the open interior of $\gamma$.`

**i5. Square envelope, condition 3** — Definition 1 — `2301.01340/Squares.tex:74`
> `\item[3)] $\lim_{x\to \infty} \|e_2(x) - e_1(x)\| = \lim_{x\to -\infty} \|e_2(x) - e_1(x)\| = 0$.`

**i6. Square envelope, condition 4** — Definition 1 — `2301.01340/Squares.tex:75`
> `If $p$ is any point inside $\gamma$, then there exists a real number $\lambda_0 > 0$ such for all $\lambda > \lambda_0$, we have that the winding number of $\ell_\lambda$ around $p$ is equal to one.`

ℓ_λ is e_1 from −λ to λ, a segment to e_2(λ), e_2 backwards to −λ, and a segment back.

**i7. Conditional consequence** — Theorem 3 — `2301.01340/Squares.tex:121-123`
> `Assume the spiral conjecture. Then any Jordan curve $\gamma$ which is smooth except at finitely many points has an inscribed square.`

Conditional on Conjecture 2; proved only when V is one dimensional (Theorem 2, l.115ff).


## Extra. 2005.09193v1 — Greene, Lobb, "The Rectangular Peg Problem"

**x1. Main theorem** — unnumbered Theorem — `2005.09193/sections/main_result.tex:4-7`
> `For every smooth Jordan curve $\gamma$ and rectangle $R$ in the Euclidean plane, there exists a rectangle similar to $R$ whose vertices lie on $\gamma$.`

Smooth curves only; the proof uses that C² contains no smoothly embedded Lagrangian Klein bottle (l.31).
