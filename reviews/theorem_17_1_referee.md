# Referee report: Theorem 17.1, Lemma 17.2, Corollary 17.3, Theorem 18.1

- **Date:** 23 December 2026
- **Reviewed:** `paper/manuscript.tex` at commit `61280550a944950587d1407a5bf03d448aabff9b` (working tree identical for `paper/`).
  - (17.1) lines 1145–1188: `eq:cphi`, `thm:action`, "The setting", (P1)–(P4), four remarks, Steps 1–5
  - (17.2) lines 1190–1201: `lem:approx`
  - (17.3) lines 1203–1209: `cor:LR`
  - (18.1) lines 1339–1351: `thm:canon`
  - Definitions used: lines 419–420 (LR), 606 (action), 614–632 (N1–N4)
- **Referee:** an AI (`floer-referee`), clean context, not the author. **Not a human specialist. This report does not replace one.**
- **Order of work:** I formed the opinion below first and read `paper/theorem_17_1_audit.md` afterwards.
- "Verified" means that I carried out the argument or the computation. "Standard" means that I believe it but rely on common knowledge.

## Verdicts

| statement | verdict | in one line |
|---|---|---|
| Theorem 17.1 | **PASS WITH MINOR REPAIRS** | Steps 1–5 are correct, given (P1)–(P4). These are true for this torus, but part of (P1) and the decisive clause of (P2) are not proved in the cited source. |
| Lemma 17.2 | **PASS WITH MINOR REPAIRS** | The Moser part is right, including the absolute constant. Two topological steps are asserted without argument or reference. |
| Corollary 17.3 | **PASS WITH MINOR REPAIRS** | The first sentence is fine. The claim that (N4) holds with ε *equal to* (π/2)c(φ) is not proved. |
| Theorem 18.1 | **PASS WITH MINOR REPAIRS** | The argument works. Three intermediate claims need a sentence or a short proof, supplied below. |

No finding is fatal and none is a gap in the sense "a specialist would not accept this without a further argument".
The three closest calls are **F1**, **F9** and **F14**. In each the printed text asserts something true and gives neither a proof nor a source that contains it. I supply the arguments in "Arguments supplied". If you want the text to stand on published statements only, these three must be written out.

## Findings

| # | severity | location | what is wrong | repair | what depends on it |
|---|---|---|---|---|---|
| F1 | minor, **must be repaired** | (P2), l. 1161, third sentence; reference l. 1165 | Homotopic paths induce the same map on the *filtered* groups. [LZ] state homotopy invariance only for the total homology (l. 702), which is 0 for T ⊂ ℂ², so the citation gives nothing here. [LZ, §3.2] has the filtered estimate for one continuation map, not for homotopies. None of the four remarks mentions this. | Argument A. Better: define all maps with moving boundary conditions. Then remark (3) is not needed. | Step 3 (twice), Theorem 18.1 (ρ, P′ ≃ P·ρ, φh) |
| F2 | minor | l. 1158, 1165, remark (2) | The text uses CF(T,L); the source has only CF(H:L) for one Lagrangian. No dictionary is given. Remark (2) says "Their numbers are equal, as L is an image of T", but this needs that the disc number does not depend on J or on the point (J₀ ≠ J₁ in general). | Give the change of variables of Check 2. Then Theorem 17 of [LZ] applies as it stands and remark (2) is only an illustration. | (P2), ∂² = 0 |
| F3 | minor | l. 1158, definition of brane | "the homotopy class of the isotopy; this fixes degrees and actions" is false for actions: τ_sL and L have the same isotopy. "Fixed ends" in (P2) is then ambiguous. | Brane = L with a primitive of λ on its cover and a grading; equivalently a path of *Hamiltonians*, constants included, up to homotopy. | "fixed ends" in Step 3 and Theorem 18.1. I checked them with the corrected definition. |
| F4 | minor | (P1), l. 1160 | [LZ, Lemma 22] has no proof ("can be proved similarly to the Hamiltonian case"). Both properties are used: nowhere dense for the existence of regular levels in L_{π/2}, closed for a(φ) ∈ Spec. | Argument B (Sard, three lines). It gives measure zero. | Step 4 |
| F5 | minor | l. 1158, "a choice of capping" | [LZ] distinguish cappings by π₂(M,L) = ℤ² for T. (P4) with one variable t needs cappings identified when their areas agree. | Say that CF is the quotient complex by π₂⁰ = ker ω ([LZ, l. 959–1010]). Over 𝔽₂ no orientation data are needed. | (P4), finite rank |
| F6 | minor | remark (4), l. 1165; label ii-s, l. 69 | [LZ] assume QH(L) ≠ 0 "throughout the text", not only for spectral invariants. "Published standard properties" also overstates it: closed M is assumed (convexity at infinity is a footnote), and see F1, F4. | State that §2.2.1, §3.1 (filtration) and the chain-level part of §3.2 do not use QH ≠ 0, which I verified by reading. Weaken the label text. | status of all ii-s results |
| F7 | cosmetic | Step 1, l. 1170 | "Hence R_πT = M_πT = T[j]" silently excludes an action shift. The reason (action 0 on {d=0}) is there, but "up to a sign that we absorb in the conventions" hides why j = +1. | Add: at a point of {m=0} the path M_θT, 0≤θ≤π, turns one tangent line by π, Maslov index 1, action 0. | – |
| F8 | minor | Lemma, l. 1194 | "first move one of the segments … such that the areas of the cells agree": the ν-area need not change continuously. It jumps when a moved arc has positive ν-measure, and the final arc must be ν-null. | Move the arc in the image: replace a compact middle part of ψ(segment) by piecewise smooth arcs. These are null and the area is continuous. Or cite Oxtoby–Ulam for compact manifolds with boundary. | existence of φ |
| F9 | minor, **must be repaired** | Lemma, l. 1198, first sentence | "χ_nφ can be approximated by diffeomorphisms F_n with F_n(C₀) = γ_n" has no reference or argument. The relative condition F_n(C₀) = γ_n is the point. | Argument D. | whole second half of the lemma |
| F10 | minor | Lemma, statement | Theorem 18.1 needs the second assertion for *every* compactly supported area-preserving φ with φ(C₀)=γ and any γ_n → γ. As written, φ is "a" homeomorphism. | State it for every such φ. The proof uses nothing else. | "the limit depends only on γ" |
| F11 | cosmetic | Lemma, l. 1198–1200 | "multiplicity bounded" does not bound the classes for the tree edges: a disc of high degree in the tree would be a counterexample. | Take discs of equal size from a lattice. The overlap graph then has bounded degree. | constant C |
| F12 | minor | Corollary 17.3, l. 1207 | "take smooth curves of bounded length" and "for finite p-variation the primitives converge": existence of *embedded* smooth approximants with bounded length or p-variation is not shown. The source for p < 2 ([LP], Theorem 1.2) is a preprint, which label ii-s excludes. | Argument E (level curves of the Riemann map). | Corollary 17.3, (N3) |
| F13 | minor | Corollary 17.3, l. 1204 | "(N4) hold[s] with ε = (π/2)c(φ)" is not proved. One gets \|𝒜(Q_k)\| ≥ (π/2)c(φ_k) → ε, that is ε − o(1). The loss is real: for ellipses → C₀ (φ = id, c = 1) the only square has \|𝒜\| = 2 arctan(a⁻²) < π/2 = ε. (C₀ has squares, so this is not a counterexample to (N4) itself, but it shows that the inference fails.) | Write "for every ε < (π/2)c(φ)", as the proof of (N4) does, or "≥ ε − o(1)". The conclusion c(t₀) ≥ ε/2 survives. | `cor:small` uses only the limit form; Theorem 17.4 already has o(1) |
| F14 | minor, **must be repaired** | Theorem 18.1, l. 1350, "join h to the identity by such maps" | Connectedness of the group of area-preserving diffeomorphisms preserving C₀ is asserted. There is a visible candidate obstruction: outside C₀ the mapping class group relative to C₀ is ℤ (Dehn twists). | Argument C: the twist is undone by rotating the disc. True. | a(φ) depends only on φ(C₀), hence all of Theorem 18.1 |
| F15 | minor | l. 1350, "and the ends fixed" | At x = π the brane is R_πM_π^{h_u}T. It is T as a set, but constancy of its *action* is not explained. | The points (h_u(z), h_u(−z)) are fixed by M^{h_u} with generator 0. So the action lies in πℤ and is constant in u; the degree is constant by continuity. | same as F14 |
| F16 | minor | l. 1350, "the limit depends only on γ" | Missing argument for φ ≠ φ′ with φ(C₀) = φ′(C₀) = γ. | Apply the lemma to φ and φ′ with the *same* γ_n. Then a(φ_n) = a(φ′_n) by the previous claim. For different sequences γ_n, interleave. | well-definedness of a* |
| F17 | minor | Theorem 18.1 (2) | a*(γ_n) is defined only if \|γ_n\| = 0, which is not assumed. "Uniformly" must mean: for suitable parametrisations. | Add both. See Check 5. | (2) |
| F18 | cosmetic | Theorem 18.1 (1), l. 1350 | "as in the proof of Corollary 17.3" uses (N1), which is about square-free γ. Here γ may have squares. | Argue directly: if diam Q_n → 0 along a subsequence, the parameters collapse because γ is injective, so 𝒜 → 0 mod π. | (1) |
| F19 | cosmetic | l. 1348, "small compared with c(φ)", "a large ball" | Not quantified. H^φ − H^{φ′} is *unbounded* on ℂ². | The ball must contain all branes R^φ_αR^{φ′}_βM_μT; η < c(φ)/8 is enough. | – |

## Check 1: displaceability, QH = 0

**No step needs QH ≠ 0** (verified).

- The source: `1505.07430/MonotoneLagrSI.tex:355`: "It follows that $QH_*(L) \neq 0$ if and only if $[L] \neq 0$. \emph{We assume that this is the case throughout the text.}" So its spectral invariants must not be applied to T ⊂ ℂ², and they are not.
- The total cohomology of the complex in (P4) is 0: t⁻¹(xy) ↦ xx and t⁻¹(yy) ↦ xy+yx. This agrees with displaceability.
- Only groups of a half-line [a,∞) are used. They are non-zero: rank 1 in degrees 2n, 2n+1.
- a(φ) is defined by the non-vanishing of a map HF¹_a(L_{π/2}) → HF³_δ(T) between two such groups. No class of the total homology and no PSS map occurs.
- Ranks are finite in each degree, so there is no completion issue.

## Check 2: ambient manifold and the four adjustments

**M = ℂ², no compactification.** The premises about ℂP²(λ), λ = 3A, and about S²×S² in (z,w) or (u,v) do not apply.

**Remark (1), closed M.** The source: `MonotoneLagrSI.tex:331`: "In this paper we limit ourselves to closed symplectic manifolds, however, using techniques developed by Frauenfelder--Schlenk \cite{frauenfelder-schlenk} and Lanzat \cite{Lanzat_QMs_QSs_convex_symp_mfds}, it is straightforward to generalize to the case of manifolds which are convex at infinity". That is a remark, not a theorem.
The manuscript gives its own argument, and it is sufficient (verified). R^φ preserves |(φ×φ)(p)| and M_μ preserves |p|, so all branes lie in one ball. Outside it J = i and X_H = 0, so |u|² is subharmonic and has no boundary values there. The maximum principle confines strips, discs, continuation strips and one-parameter families. π₂(ℂ²) = 0 excludes spheres. Energy is bounded by the difference of actions.

**Remark (2), pairs and ∂² = 0.** The source has one Lagrangian: `:609` "$$\Omega_L = \big\{\gamma \fc [0,1] \to M\,|\, \gamma(0),\gamma(1) \in L\,,[\gamma] = 0 \in \pi_1(M,L)\big\}\,.$$" and `:677-678` "\begin{theo}[\cite{Zapolsky_Canonical_ors_HF}] $\partial_{H,J}^2 = 0$. \qed".
**It does cover the pair (T, L), by a change of variables** (verified). For u in the Floer equation of CF(H:T) put v(s,t) = (φ_H^t)⁻¹(u(s,t)). Then ∂_s v + J′_t ∂_t v = 0 with J′_t = (φ_H^t)^*J_t, v(s,0) ∈ T, and v(s,1) ∈ L := (φ_H^1)⁻¹(T). Every Hamiltonian image L of T arises so. Generators, capping classes and actions correspond. The path condition is empty in ℂ².
So N_L = 2 is handled by Zapolsky: `1507.02253/Full.tex:883` "another possibility for noncompactness opens up, that of bubbling off of Maslov $2$ disks attached to endpoints of the Hamiltonian orbit $y$" and `:3130` "Here we show that the boundary operators on Lagrangian Floer and quantum homologies square to zero when there is bubbling present."
Characteristic 2 needs no assumption (O): `MonotoneLagrSI.tex:945` "Regardless of whether the assumption \tb{(O)} is satisfied, we can define the Lagrangian Floer and quantum homology of $L$ with coefficients in an arbitrary ring $R$ of characteristic $2$."

**Remark (3), minimum on the moving Lagrangian.** The source: `:1197` "maps $CF_*^a(H^0:L)$ into $CF_*^{a+b}(H^1:L)$ where $b = \int_0^1 \max_M(H^1_t-H^0_t)\,dt + \epsilon$."

- *Dictionary (missing).* If ψ_s is generated by h_s and L_s = ψ_s(L₀), take H¹ = (−h_t∘ψ_t) # G and H⁰ = 0 # G, where G gives L₀. Then ∫max(H¹−H⁰) = −∫min h_t. Dualising gives a map that raises action by at least ∫min h_t − ε.
- *Cut-off (verified).* L_s is compact in the open set {h_s > κ′}. So a smooth χ_s with χ_s = 1 near L_s and support in {h_s > κ′} exists, also depending smoothly on s and on a second parameter r. κ′+χ(h−κ′) ≥ κ′ everywhere, equals h near L_s, and so generates the same path of branes, actions included. κ may be negative.
- *Homotopies.* The cut-off works in families, so nothing breaks. But the statement about homotopies is not in the source: `:702` "It is then proved that $\Phi_{(H^s,J^s)_s}$ is a chain map, and, considering homotopies of homotopies, that the resulting map on homology is independent of the chosen homotopy of Floer data". That is about the total homology. See F1 and Argument A.
- *(P3).* Its proof uses only (P1), (P2) and the quotient complex of a short window. Fine, see Recomputation 4.

**Remark (4), QH = 0.** Correct in substance, understated (F6). I found no assumption QH ≠ 0 in 1507.02253 (text search).

## Check 3: minimal Maslov number, Klein bottles, cylinders

**Not used.** The only Lagrangians are Hamiltonian images of T = C₀×C₀. This is a closed orientable torus with μ(a,b) = 2(a+b), area π(a+b), N = 2, monotone with constant π/2. No quotient by (z₁,z₂) ↦ (z₂,z₁), no Möbius band, no Klein bottle and no non-compact cylinder occurs. The swap is used only as the symplectic map R_π.
On the premise: non-orientability makes N odd. I did not check N = 1, and it does not matter here.

## Check 4: bubbling, periodicity, diagonal, distance from πℤ, action formula

- **m₀ (verified).** In ∂² the only disc contributions are index-2 discs through a generator, on T for J₀ and on L for J₁. They cancel by Zapolsky's argument. Also, for the split torus the number is 2 = 0 in 𝔽₂. In continuation maps a bubble leaves a strip of index ≤ −1, in one-parameter families of index ≤ −2. Both are generically absent.
- **Periodicity.** Loops of paths from T to L have (index, area) in ℤ(2,π), as T and L are monotone with the same constant and ℂ² is 2-connected. t = (degree 2, action π) is right.
- **Diagonal (verified).** T ∩ {d=0} = {(z,z) : z ∈ C₀} is fixed by R^φ_θ with generator H^φ = 0, so its actions are in πℤ. It is a clean circle for θ ∉ πℤ: in the d-direction the return map is A⁻¹e^{iθ}A with A = Dφ_z, and it maps no real line to itself. The proof does not use cleanness here.
- **Distance from πℤ (verified).** (π/2)c ≤ a(φ) ≤ π − (π/2)c with c > 0. So q is not on the diagonal and the square is non-degenerate.
- **Action formula (verified).** With λ = ½(x dy − y dx) and f a primitive along γ, the four radial segments contribute ½(p₂+p₄)×c + ½c×(p₁+p₃) = 0. So 𝒜(Q) = (f(t₂)+f(t₄)) − (f(t₁)+f(t₃)) mod π, **without a term in |d|²**.
  In the Floer action the Hamiltonian term is (π/2)|d|². The capping area is the two sectors, total (π/2)|d|², minus the loops through the centre. The |d|² terms cancel and 𝒜(Q) remains. The relative sign is the source's convention `:625` "\int_0^1 H_t \big(\gamma(t) \big)\, dt - \int_{\dot D^2}\wh\gamma^*\omega" with X_H for H = ½r² anticlockwise.

Numerical tests (own code, 23 December 2026):

| test | result |
|---|---|
| unit circle, square of side √2 | f(t) = t/2, 𝒜 = 1.5707963 = π/2; Floer action by quadrature 1.5707963 |
| ellipse a = 1.1, 1.5, 2.5 (one square each) | \|𝒜\| = 1.381320, 0.836449, 0.317311 = 2 arctan(a⁻²) to 10 digits; bound (π/2)a⁻² = 1.298, 0.698, 0.251 |
| Floer action ∫H − ∫ω against 𝒜(Q), all squares of 36 random curves | equal mod π up to 6·10⁻⁸ |
| d𝒜/dθ along θ-rectangles of a non-symmetric curve | 0.922246, and \|d\|² = 0.922246. This would fail if a \|d\|² term were missing or had the wrong sign. |
| Theorem 17.1 on the same 36 curves (compositions of shears, 1 to 5 squares) | no violation; smallest ratio max\|𝒜\| / ((π/2)c) = 1.0149 |

## Check 5: invariance across approximations, and the notion of convergence

**What the proof controls.** Only η = max |H^φ − H^{φ′}| on a ball containing the branes, H^φ = ¼|φ(z₁)−φ(z₂)|². This is a C⁰ quantity: ‖φ−φ′‖_∞ small implies η small.
It never claims that φ and φ′, or γ_n and γ, are Hofer-close, and it never uses the area of a symmetric difference. What is Hofer-close are the *rotated* branes R^φ_αT and R^{φ′}_αT, because their generators are C⁰-close on the branes. That is exactly what (P2) needs. The objection "small symmetric difference does not give small Hofer distance" is correct but does not hit this proof. **It is enough** (verified, see Recomputation 6).

For comparison, Greene–Lobb do not have such a statement: `2404.05179/gobbets/sec_intro.tex:187` "The analytic difficulty is that it is tricky to define continuation maps giving chain homotopy equivalences between chain complexes $\JFC(\gamma,\theta)$ for varying $\gamma$. The problem is to guarantee that diagonal-avoiding strips do not degenerate in $1$-parameter families to strips meeting the diagonal." The present proof does not exclude strips that meet the diagonal, so this difficulty does not arise.

**Convergence needed.** Uniform convergence of *parametrised* curves (Fréchet distance → 0), all areas equal to π, and |γ| = 0. Radó's theorem needs this for f_n → f.

**"sup dist(γ_n,γ) → 0 and area of symmetric difference → 0" is not enough for the text as written.** Take C₀ with an S-shaped fold: run to angle 1.5, back to 0.5 at radius 1+1/n, then forward again, and correct the area. Both quantities tend to 0. The Fréchet distance stays about 0.5 (computed for folds of thickness 0.05, 0.01, 0.002: 0.52, 0.50, 0.50). If φ_n(C₀) = γ_n and φ_n → φ uniformly with φ(C₀) = C₀, then φ_n|C₀ would be parametrisations converging uniformly, a contradiction. So the conclusion of Lemma 17.2 is *false* for these γ_n. Whether 18.1(2) still holds for them I do not know; the text does not show it.

## Independent recomputations

1. **HF_a(T), (P4). Verified.**
   - *Strips in the plane.* Regions: left crescent, lens, right crescent. Classes x→y are (1,0,0)+m(1,1,0)+n(0,1,1), index 1+2(m+n); classes y→x are (0,1,0)+m(1,1,0)+n(0,1,1), same index. Non-negative multiplicities with index ≤ 1 leave exactly the two crescents x→y and the lens y→x, all of index 1.
   - *Linear algebra* of the filtered tensor square over 𝔽₂: for (n−1)π < a < nπ, rank 1 in degrees 2n, 2n+1 and 0 elsewhere (computed for n = −1,…,2).
   - τ_πT = T[2] holds with the stated conventions: a generator of degree 2k+i and action kπ in T becomes degree 2(k−1)+i, action kπ in T[2], and the same list is τ_πT.
2. **R_πT = M_πT = T[1]. Verified in three ways.** (i) R_πM_πT = τ_πT = T[2] and the symmetry (z₁,z₂)↦(z₁,−z₂), which exchanges m and d. (ii) At {m=0} the action is 0 and one tangent line turns by π, Maslov index 1. (iii) Local Morse cohomology of θ|m|² near θ = 0⁺ and of T[j] near θ = π⁻: {d=0} has degrees 1,2 and {m=0} has 0,1 from the left; from the right 2−j, 3−j and 1−j, 2−j. So j = 1.
3. **Step 2. Verified.** The generator of R^φ_x∘M_{2x−π} at R^φ_x(p) is H^φ(R^φ_x p) + 2|m(p)|² = H^φ(p) + 2|m(p)|². Since |m|²+|d|² = 1 is preserved by M, this is ≥ c(φ) by definition. For φ = id it is 1+|m|² ≥ 1.
4. **Step 3. Verified.**
   - *Homotopy φ_u:* L₀ does not depend on u, and L_π = R_πM_πT for all u, as R_π swaps z₁,z₂. The action is constant because diagonal points have generator 0 from H^{φ_u}. So the ends are fixed as branes. min_u c(φ_u) > 0 by compactness, and δ may depend on the isotopy.
   - *Concavity:* ∫min(r′,μ′) is concave in (r,μ). Both paths have the value π. So all linear interpolations raise by ≥ π > 2δ.
   - *Second half:* τ_yT, 0≤y≤π. Spec τ_πT = πℤ, so no level lies in [δ, π−δ].
   - *Levels:* −δ is regular for T[−1], for T, and for all M_θT except at θ = −δ. ±δ need to be regular at the ends only.
   - *(P3):* at the crossing the levels −δ±ε are regular for nearby θ. The map is, up to isomorphisms, HF_{a+ε} → HF_{a−ε}, and dim ker + dim coker = dim H(quotient) ≤ 2. With ranks 2 and 2 this gives rank A ≥ 1. Degrees {1,2} against {0,1} leave degree 1. Correct.
   - *Second derivation, without (P3).* For small θ<0, CF(T,M_θT) has a₀,a₁ on {d=0} (action θ, degrees 0,1) and b₁,b₂ on {m=0} (action 0, degrees 1,2), with da₁ = t a₀, db₂ = t b₁. For θ < −δ the group at level −δ is spanned by b₁, t a₀ (degrees 1,2); for θ > −δ by a₀, b₁ (degrees 0,1). A maps b₁ to b₁ and t a₀ to 0. So A(e) = b₁ ≠ 0, on the circle {m=0} with action 0.
5. **Step 4. Verified.** The set of admissible a is closed downwards among regular levels. Lower bound: the image of e in HF¹_b(L_{π/2}) for regular b slightly below (π/2)c. Upper bound: HF³_{a′}(T) = 0 for π<a′<2π, where the degrees are 4,5. δ is irrelevant because HF_δ → HF_{δ′} is an isomorphism for 0<δ′<δ<π. The supremum is in Spec, else HF¹ would be constant across it. It uses F4.
   **Step 5. Verified**, see Check 4.
6. **Theorem 18.1. Verified, with F14–F19.**
   - Generator at R^φ_αR^{φ′}_β(p): α′H^φ(R^{φ′}_βp) + β′H^{φ′}(p) + μ′|m|² ≥ (α′+β′)H^{φ′}(p) + μ′|m|² − |α′|η. The sign of η is right.
   - First segment of P′: α′+β′ = 0, |Δα| = π/2, loss ≤ (π/2)η. ρ: loss ≤ πη. Interpolations between P′ and P·ρ: α′+β′ ≥ 0, μ′ ≥ 0, total |Δα| ≤ 3π/2, so ≤ 2πη holds.
   - ρ is a loop of branes: both ends are R_πM_πT, and points (m,0) keep action 0 along ρ. ρ need not be contractible. The text uses only that it induces an isomorphism on HF³_δ(T), and ρ·ρ⁻¹ ≃ const gives that for δ > 2πη.
   - *Numerical test:* 34 random pairs (φ,φ′) with exactly one square on each curve: | |𝒜|−|𝒜′| | / ((π/2)η) ≤ 0.451, with η taken over the branes. The claim allows 1.
7. **Lemma 17.2, Moser part. Verified.**
   - After adding the summands i ∈ S the form is (1−ζ_S)ρ_n + ζ_Sω − Σ_S a_iκ_i. On supp κ_j it is ω − a_jκ_j or ρ_n, or a convex combination during the step. It is positive for n ≥ n(η). The tree terms are added to ω + o(1).
   - Each step G_k is supported in a *fixed* disc (B_i ∩ D is convex; the union of two overlapping ones is simply connected). So for any order of steps, those of one class move a point once, by ≤ 2η. K classes give 2Kη, K absolute for lattice covers (F11). **The claim "at most Cη, C absolute" is correct**, whatever the density of ρ_n.
   - a_i → 0 uses F_n → φ, |γ| = 0 and φ_*ω = ω. Σa_i = 0 uses area(int γ_n) = π.
   - The collar step is a radial map fixing C₀ pointwise. Correct.

## Arguments supplied

**A (for F1).** Let u: ℝ×[0,1] → ℂ² be J-holomorphic, u(s,0) ∈ T, u(s,1) ∈ L_{ρ(s)}, ρ non-decreasing from 0 to 1. Stokes, with the primitive of λ on L_s that defines the brane, gives
0 ≤ E(u) = A(x₊) − A(x₋) − ∫ρ′(s) h_{ρ(s)}(u(s,1)) ds.
The sign is fixed by constant h. So A(x₊) ≥ A(x₋) + ∫κ, and only values of h on L_s enter. For a homotopy L_{s,r} with fixed brane ends count pairs (r,u) with u of index −1. The identity holds for each r, so the chain homotopy maps action ≥ a to ≥ a + min_r∫κ_r. Bubbles leave index ≤ −2 and do not occur. If b = a + min_r∫κ_r, move a slightly inside its regular interval. Transversality and gluing are standard.

**B (for F4).** Near p ∈ T∩L choose Darboux coordinates with L = {p=0}. The action on T∩L is, up to constants, the restriction of a local primitive u of (p dq)|_T. Since du = 0 on T∩L, these values are critical values of a smooth function on a surface. By Sard they have measure 0. Finitely many charts and translation by πℤ suffice. Spec is closed because T∩L is compact and the action mod π is continuous on it.

**C (for F14).** Let h be area-preserving, compactly supported, h(C₀) = C₀. (1) Deform h|C₀ to the identity in Diff⁺(S¹), and extend by Hamiltonians that are constant on C₀. (2) Then Dh on C₀ is a unipotent shear; remove it, so that h = id near C₀. (3) The part inside is isotopic to id rel boundary (Smale, Moser). The part outside is isotopic to a power of the twist z ↦ z e^{2πiχ(|z|)}, χ = 1 for |z| ≤ 1, χ = 0 for |z| ≥ 2. (4) z ↦ z e^{2πiuχ(|z|)}, 0≤u≤1, joins the twist to id and preserves area and C₀.

**D (for F9).** Let G be a compactly supported diffeomorphism with G(C₀) = γ_n and k = G⁻¹χ_nφ, so k(C₀) = C₀. Precompose with a homeomorphism close to id so that k|C₀ is a diffeomorphism s. For small τ replace k on 1−τ ≤ |z| ≤ 1 by re^{iθ} ↦ r s(e^{iθ}), on |z| ≤ 1−τ by (1−τ)k(z/(1−τ)), and similarly outside. The result is uniformly close to k and is a diffeomorphism near C₀. Homeomorphisms of surfaces that are diffeomorphisms near a closed set can be approximated by diffeomorphisms without change near that set (Munkres 1960). Put F_n = G∘(this).

**E (for F12).** Let Φ be the Riemann map onto the interior, extended to the closed disc, and γ_r(θ) = Φ(re^{iθ}), analytic and embedded. γ_r is a Poisson average of rotations of the parametrisation Φ(e^{iθ}) of γ. By Minkowski's inequality its p-variation (length for p=1) is at most that of γ. With uniform convergence it converges in q-variation for p<q<2, and Young's inequality gives uniform convergence of the primitives. Rescale to area π.

## What I could not check

- The originals of Oxtoby–Ulam, Radó, Moser, Munkres, and Oh's papers of 1993 and 1995 are not in `refs/`. I used their standard statements from memory.
- Transversality, gluing and compactness for the moduli spaces were taken as standard, not re-proved. I checked only indices, energies and bubbling.
- The journal version of [LZ]; I read arXiv v2 (checksum as in `refs/README.md`).
- Whether 18.1(2) holds under weaker convergence than uniform convergence of parametrisations.
- Statements that use Theorem 17.1 (17.4, 18.2, …) were not reviewed, except for the constant ε in F13. The Lean files and the authors' script `action_bound.py` were not run.
- Numerics test necessary conditions only. They do not test (P1)–(P4).

---

# Second round

- **Date:** 23 December 2026
- **Reviewed:** `paper/manuscript.tex` at commit `4d3bdf01187a62f978ff18359c2bef85d6c3fd18`, all changes against `6128055`: Theorem 17.1 (l. 1153–1190), Lemma 17.2 (l. 1192–1203), Corollary 17.3 (l. 1205–1210), Theorem 18.1 (l. 1341–1353). Also the uses of ε in `cor:small`, `thm:verdict`, `thm:filter`, `cor:closed`, `thm:genfilter`, `cor:star`, `thm:endgame`.
- Same referee, same limits: an AI, not a human specialist. I judged what is printed, not what was intended.

## Verdicts

| statement | verdict |
|---|---|
| Theorem 17.1 | **PASS.** Only cosmetic points remain (N3, N4, F3, F6). |
| Lemma 17.2 | **PASS WITH MINOR REPAIRS.** The repair of F8 dropped a needed step (N1). |
| Corollary 17.3 | **PASS** |
| Theorem 18.1 | **PASS WITH MINOR REPAIRS.** Items (1) and (2) are fine. The concluding sentence lacks the hypothesis that (2) now has (N2). |

No gap, nothing fatal.

## F1–F19

| # | status | remark |
|---|---|---|
| F1 | **resolved** | The energy identity in remark (5) is right, sign included: I rederived it from d/ds ψ_s^*λ = ψ_s^* d(λ(X_h) − h). The count is right: the chain homotopy counts pairs (r,u) with index u = −1. Its boundary relation uses pairs with index u = 0, where a bubble leaves index ≤ −2, so dimension ≤ −1. "Fixed ends" must mean fixed as branes; this holds in every use. |
| F2 | **resolved** | v = (φ_H^t)⁻¹u maps to strips with v(s,0) ∈ T, v(s,1) ∈ L, for a t-dependent J. Every brane L arises. Sign: see N3. |
| F3 | **partly** | The parenthesis "a grading and a primitive of the Liouville form on the cover of L" is a correct definition. The main clause is not equivalent to it: the constant Hamiltonians r·s, 0 ≤ r ≤ 1, are a homotopy of paths of Hamiltonians whose isotopies have fixed ends, and they join L to τ_sL. *My own suggested wording in round 1 had this defect.* Make the parenthesis the definition. |
| F4 | **resolved** | Remark (6) is correct as worded: u with du = p dq\|_T is critical where p = 0, and F_L is constant on {p=0} up to the chart function. Compactness gives finitely many charts. Measure 0 and closed imply nowhere dense. |
| F5 | **resolved** | A pointer to the quotient complexes in [LZ, §2] would help. |
| F6 | **partly** | Remark (4) is now right. The label text (l. 69, "published standard properties … \cite{LZ}") and Table 1 (l. 109) are unchanged, although remarks (5) and (6) now prove what [LZ] does not contain. |
| F7 | **resolved** | |
| F8 | **not resolved** | See N1. |
| F9 | **resolved** | The construction of F_n is correct. The pieces match on \|z\| = 1∓τ. Outside, (1+τ)k(z/(1+τ)) = z for large \|z\|, so compact support survives. The map is radial, hence smooth, across C₀. I could not confirm that [Mun] contains the *relative* statement. A. Hatcher, "The Kirby torus trick for surfaces" (arXiv:1312.3518), does, according to the text I saw through a web tool: the isotopy to a diffeomorphism can be fixed near the boundary if the map is already smooth there, and arbitrarily small. Apply it to the closed disc and to the outside. Cite it as well. |
| F10 | **resolved** | "For every such φ" is also what `thm:filter` needs for χ_Fφ. |
| F11 | **resolved** | Cosmetic remainder: a lattice disc with centre outside the unit disc may have no private spot *inside* it for κ_i. Add its ζ_i to that of a neighbour. |
| F12 | **resolved** | Verified: Poisson average, Minkowski, interpolation between sup norm and p-variation, Young. The curves are analytic and embedded, and the scaling factor tends to 1. Use p-variation over cyclic partitions, since the average runs over rotations. |
| F13 | **resolved** | See "Uses of ε". |
| F14 | **resolved** | All steps hold. "A power of the twist" is joined to id by u ↦ e^{2πiNuχ}z. |
| F15 | **resolved** | (h_u(z), h_u(−z)) = (h_u×h_u)(z,−z) lies over {m=0}, so the generator is 0. M^{h_u}_πT is T as a set, with action in πℤ, so constant in u. R^φ_π does not depend on u. (The degree is constant by continuity; not said.) |
| F16 | **resolved** | Same curves γ_n for φ and φ′, then mixing. Correct, and covered by the new wording of the lemma. |
| F17 | **partly** | Item (2) is repaired. The consequences are not, see N2. |
| F18 | **resolved** | |
| F19 | **resolved** | η < c(φ)/8 suffices in both directions: c(φ′) ≥ c(φ) − η > 7η, so a(φ′) > 3.5πη, and levels above 3πη are enough. |

## New findings

| # | severity | location | what is wrong | repair | what depends on it |
|---|---|---|---|---|---|
| N1 | minor | Lemma 17.2, l. 1196 | The new arcs have ν-null images, but nothing says that the arcs *themselves* have area 0. An arc ψ⁻¹(smooth arc) can have positive area, as ψ is only a homeomorphism. Oxtoby–Ulam needs *both* measures to vanish on the boundary of the cell. The old text used radial segments and a homeomorphism of the annulus; the homeomorphism has disappeared. Also "move one of them such that the areas of the cells agree" is no longer an intermediate-value argument, since moving an arc now changes both measures. | "Let S₁,S₂ be radial segments. Choose disjoint arcs A₁,A₂ with the same ends, with ψ(A_j) piecewise smooth inside and null, such that the ν-measure of each cell of A₁∪A₂ is the *area* of the corresponding cell of S₁∪S₂. (Moving a middle piece of ψ(A₂) changes the ν-measure continuously through all values between 0 and the total.) Let g be a homeomorphism of the annulus, the identity on its boundary, with g(S_j)=A_j. Apply Oxtoby–Ulam to the area and g^*ν on the cells of S₁∪S₂." | existence of φ |
| N2 | minor | Theorem 18.1, last sentence (l. 1347); `thm:genfilter`(3); `cor:star`; `thm:endgame`(1) | They speak of *every* sequence of Liouville regular γ_n. (2) now needs \|γ_n\| = 0, and a*(γ_n) is defined only then. Liouville regularity does not give measure 0: `refs/2609.11598/main.tex:1759` "a Liouville regular Jordan arc of positive planar Lebesgue measure", with two different primitives. The last sentence of 18.1 also omits "area π". | Add "\|γ_n\| = 0, area π" in these places. Or argue directly: \|γ_n\| → 0 because \|γ\| = 0. Take smooth γ_{n,j} → γ_n whose primitives converge to U_n; their areas tend to U_n(1) → π. After scaling, (2) on a diagonal sequence gives the claim with the action computed from U_n. | the word "every" in `thm:endgame`(1) and `thm:genfilter`(3) |
| N3 | cosmetic | l. 1165, "Generators, cappings and actions correspond" | They correspond with the *opposite sign*: our action is −𝒜_{H:T} + const and our degree is 2 − m_{H:T}. That is why their differential lowers the action and ours raises it. With this sign "their complex for one Lagrangian is ours for the pair" is literally true. | Add "with the opposite sign of the action". | – |
| N4 | cosmetic | l. 1156 | "The present version was then read …" is not accurate: the version before these repairs was read. The findings were "minor or cosmetic". I read `theorem_17_1_audit.md` after forming my opinion, so "without access" should be "before seeing". | Reword, and mention the second round. | – |
| N5 | cosmetic | Table 1, l. 110, 117 | Munkres (Lemma 17.2) and Smale (Theorem 18.1) are now used but not listed as prerequisites. | Add. | – |

**Correction to my first report.** In Check 2, remark (3), I wrote "Dualising gives a map that raises action". No dualising is needed, and it would reverse the direction of the map. With the sign of N3 the map of [LZ] from H⁰ to H¹ itself raises our action by at least ∫min h_t − ε.

## Uses of ε

(N4) with every ε < (π/2)c(φ) is what its proof shows, for large k. The squares are the same for all these ε. Downstream:

- **`thm:filter` (17.4).** It uses ε = (π/2)c(φ) with |𝒜(Q_n)| ≥ ε − o(1), from Theorem 17.1 and Lemma 17.2, not from (N4). ¼ε − o(1) ≥ ε/5. Correct.
- **`cor:closed`(a), `cor:chain`.** Correct with the same ε.
- **`thm:genfilter` (18.2).** (1), (2): four values below ε/5 would give less than ε − o(1). Correct. (3): with D = U_n − U_m, the differences D(t₂)−D(t₁) and D(t₄)−D(t₃) cannot both be below ε/5. Correct, up to N2.
- **`cor:small`.** Correct for each ε < (π/2)c(φ), and also for ε = (π/2)c(φ), because c(t₀) ≥ ε′/2 for all ε′ < ε. "The constant of (N4)" is no longer one number; say "any constant as in (N4)".
- **`cor:star`.** |𝒜| < ε/2 against ε − o(1). Correct, up to N2.
- **`thm:verdict`(E5).** Asks only for some ε > 0. Correct.
- **`thm:endgame`(1).** "at distance ≥ ε from πℤ" is a statement about a*(Γ), which lies in [ε, π−ε] exactly. Correct with ε = (π/2)c(φ). (2) as 17.4.

## Not checked in this round

The original of Munkres (1960); the PDF; whether the discs χ_F of Theorem 17.4 and 18.2 are constructed correctly. I did not repeat the numerical tests, since no formula changed.
