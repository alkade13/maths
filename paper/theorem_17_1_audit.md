# Referee audit of Theorem 17.1 (the action bound)

**Statement.** Let φ be a compactly supported area-preserving diffeomorphism of ℝ², C₀ the unit circle, γ = φ(C₀), and
c(φ) = min over |m|²+|d|² = 1 of ¼|φ(m+d) − φ(m−d)|² + 2|m|². Then γ inscribes a square Q with dist(𝒜(Q), πℤ) ≥ (π/2)·c(φ).

**Verdict.** The theorem and its constant stand. The proof printed in Round 5 does not pass as written: it cited two theories outside their stated hypotheses (F1, F2), one estimate in a form that is not in the reference (F5), and one lemma was only sketched (F10).
All ten findings are repaired in the new Section 17 of the manuscript. No finding changes the constant or weakens a later statement. The new proof gives a stronger result, the number a\*(γ) of Theorem 18.1.

**Update (Round 7).** Two independent AI referees with a clean context compared Section 17 with the sources; the reports are in `../reviews/`. Theorem 17.1 and Corollary 17.3 passed. Lemma 17.2 and Theorem 18.1 passed after small repairs. Two hypotheses of 17.1 are now explicit (the brane structures, and limits of Liouville regular curves need measure zero). The Lean file had one serious mistake that this audit did not find: smoothness was stated with the wrong exponent, so the hypothesis `ActionBound` was about the identity only. It is corrected.

**What this audit is not.** The same author wrote the proof and the audit. No human specialist in Floer theory has read either. The label [ii-s] therefore stays on everything that uses Theorem 17.1, and in Lean the theorem remains a hypothesis (`ActionBound` in `formal/ActionFilter.lean`), not a theorem.

## 1. Findings

| | step of the Round 5 proof | problem | severity | repair |
|---|---|---|---|---|
| F1 | "Hom_a(L,L′) = Hom(F_L, F_{τ₋ₐL′})" with [GKS], [AIp] | [GKS] quantises homogeneous Hamiltonian *isotopies*; [AIp] treats *exact* Lagrangians. The torus T = C₀×C₀ is not exact. A sheaf quantisation of T is constructed only in the preprint [AI1, Prop. 3.1]. | citation does not cover the claim | all sheaf statements removed; only Floer complexes are used |
| F2 | Floer cohomology of T "by [Oh]" | Oh's 1993 paper assumes, as far as we know, minimal Maslov number ≥ 3; here it is 2, the case of an addendum (CPAM 48 (1995)). We had access to neither text. | citation does not cover the claim | replaced by Leclercq–Zapolsky [LZ], who assume minimal Maslov number ≥ 2 (quotation 2.1) |
| F3 | [LZ] applied in ℂ² | [LZ] assume a closed symplectic manifold | missing hypothesis | footnote 1 of [LZ] (quotation 2.2); in ℂ² the argument is elementary: J = i outside a ball, then \|z\|² is subharmonic on every strip, and all Lagrangians stay in the ball. No spheres, since π₂(ℂ²) = 0 |
| F4 | spectral invariants of [LZ] | they are defined under the assumption QH(L) ≠ 0 (quotation 2.3). For T ⊂ ℂ² the full quantum homology is 0, since T can be displaced. | missing hypothesis | we never use their invariants, only filtered complexes and continuation maps; our spectral number is defined by a map between two *filtered* groups |
| F5 | (P3): a generator ≥ κ *along the moving Lagrangian* raises the action by ∫κ | the estimate in [LZ, §3.2] uses the maximum over the whole manifold (quotation 2.4). H^φ is 0 on the diagonal, so the difference matters. | gap | cut-off argument, Section 3.1 below |
| F6 | Step 4: "a small ε such that there are no actions in (0,ε]" | not justified; 0 could be an accumulation point of actions | unjustified, unnecessary | the new definition of a(φ) uses only regular levels |
| F7 | (P1), (P3) used at critical levels and for degenerate intersections | the groups are not defined there without a choice | gap | levels are always regular; the spectrum is compact and has measure zero, and the groups are defined through small perturbations |
| F8 | Poźniak's theorem for the clean circle | only an upper bound for a rank is needed | heavier than needed | perturb the circle to two transverse points; the quotient complex has rank 2 |
| F9 | products (P2) | the compatibility of products, filtration and shifts was asserted, not cited | gap | no products: the first argument is always T, and all maps are continuation maps |
| F10 | Lemma 17.2 | "correct the areas, then the density" hid the uniform estimate | sketch | full proof, with an explicit partition into bounded steps |

## 2. Quotations

Checked against the arXiv text of R. Leclercq, F. Zapolsky, *Spectral invariants for monotone Lagrangians*, arXiv:1505.07430.

1. §1.1: "In this paper we assume that L is monotone of minimal Maslov number at least two."
2. Footnote 1: "In this paper we limit ourselves to closed symplectic manifolds, however, using techniques developed by Frauenfelder–Schlenk [FS07] and Lanzat [Lan13], it is straightforward to generalize to the case of manifolds which are convex at infinity".
3. §1.1: "It follows that QH∗(L) ≠ 0 if and only if [L] ≠ 0. We assume that this is the case throughout the text."
4. (12) in §3: "∫₀¹ min_M(H¹ − H⁰) dt ≤ ℓ(α; H¹, J¹) − ℓ(α; H⁰, J⁰) ≤ ∫₀¹ max_M(H¹ − H⁰) dt".
5. Theorem 17 in §2: "∂²_{H,J} = 0". (They quote it from a paper of Zapolsky.)
6. Continuation: "It is then proved that Φ_{(H^s,J^s)_s} is a chain map, and, considering homotopies of homotopies, that the resulting map on homology is independent of the chosen homotopy of Floer data".

[LZ] use homology, with a differential that lowers the action. We use the dual, cohomological convention, with a differential that raises it.

**Not checked against the source:** Oh 1993 and its addendum (no access). The new proof does not depend on them; they are cited for history.

## 3. The questions of the referee

### 3.1 Exactness, monotonicity, bubbling

- **Monotone.** A disc with boundary on T has area (π/2)·μ. Hamiltonian images inherit this. π₁(ℂ²) = π₂(ℂ²) = 0, so a loop in the space of paths from T to L′ has area (π/2)·(index). Degree and action live on the same ℤ-cover: t has degree 2 and action π.
- **Discs.** The minimal Maslov number is 2. In the boundary of a 2-dimensional moduli space, discs of index 2 can appear, on T or on L′. Their numbers m₀(T) and m₀(L′) do not depend on J, and are equal because L′ is a Hamiltonian image of T. So ∂² = m₀(T) + m₀(L′) = 0 over 𝔽₂. The value m₀(T) = 2 is not needed.
- **Spheres.** None, π₂(ℂ²) = 0.
- **Compactness at infinity.** H^φ is not compactly supported, but all Lagrangians that occur lie in one ball. The Hamiltonians are cut off outside it. This changes nothing on the Lagrangians.
- **Energy (repair of F5).** Let h_s be the generator of L_s, h_s ≥ κ(s) on L_s, and κ′ < κ. Replace h_s by κ′ + χ_s·(h_s − κ′), where χ_s = 1 near L_s and χ_s = 0 where h_s < κ′. It generates the same path L_s and is ≥ κ′ on the whole space. Now the estimate with the minimum over the whole space applies. The constant κ′ only shifts the action.

### 3.2 Maslov index and action in the limit

The Floer argument is applied to one smooth φ at a time. In the limit φ_n → φ only a *number* (the action) and a *point* (the square) are transported. No moduli space and no index is taken to a limit. So nothing can degenerate there. What must be uniform is the lower bound c(φ_n), see 3.4.

### 3.3 Signs and normalisation

- H^φ vanishes on the diagonal, which is fixed by the flow. So points on the diagonal have actions in πℤ, and the loop φ_u ↦ R^{φ_u}_π = R_π has no hidden constant.
- R_π T = M_π T = T[1] and τ_π T = T[2]. The sign of the shift is fixed by the direct computation of HF_a(T): rank 1 in the degrees 2n, 2n+1 for (n−1)π < a < nπ.
- For φ = id the bound is c = 1, action π/2, which every square in the circle has. So the factor π/2 and the sign convention agree with the one case that can be done by hand.
- The action of an intersection point is (π/2)|d|² minus the two areas between arcs of γ and circular arcs about the centre; the sectors have total area (π/2)|d|². What remains are the two loops through the centre in the definition of 𝒜(Q). This is |𝒜| = distance to πℤ, as in Section 10 of the manuscript.
- `code/endgame_lab/action_bound.py` tests the inequality on 59 curves with known φ. The smallest ratio of the two sides is 1.014. A sign error or a factor 2 would show there.

### 3.4 Hidden bounds on curvature, slope or length

None. In the proof ε enters only through generators, which are values of φ, never of a derivative. c(φ) depends on φ on the disc of radius √2 only, and |c(φ) − c(φ′)| is bounded by the sup-distance of φ and φ′. The auxiliary number δ in the proof does depend on the isotopy φ_u, but it does not enter the bound. The new proof shows more: |a(φ) − a(φ′)| ≤ (π/2)·max|H^φ − H^φ′|, again a C⁰ bound.

Where Section 17 does use length or variation: only when one concludes that a *collapsing* square has action → 0. That is a statement about γ, not about Theorem 17.1.

### 3.5 Lemma 17.2

The previous proof did not say why the density correction moves points by little, although the density of the approximating map is uncontrolled. New proof: the correction is a sum of pieces with zero integral in small discs. For each piece Moser's method moves points inside its disc only, whatever the density. The number of colours is bounded.

## 4. What the new proof uses

1. Filtered Floer complexes of the pair (T, L′), L′ a Hamiltonian image of T in ℂ², over 𝔽₂; ∂² = 0; continuation maps; homotopies of homotopies [LZ, §§2, 3.1, 3.2], with the changes in F3 and F5.
2. One computation: HF_a(T), by hand from the circle: two generators, two crescents and one lens.
3. The group of compactly supported area-preserving diffeomorphisms of the plane is connected (dimension 2; Smale and Moser).
4. For the limit: Schoenflies, Carathéodory, Radó, Oxtoby–Ulam, Moser.

## 5. Consequences for the table of statements

- Theorem 17.1, Corollary 17.3, Theorem 17.4 and what depends on them keep the label [ii-s].
- References [GKS], [AIp], [Oh], [Poź] are no longer prerequisites. [Cho] is no longer needed.
- New and stronger: Theorem 18.1 of the manuscript (the number a\*(γ)).
- Lean: `ActionBound` states exactly Theorem 17.1. `limit_square`, `action_filter`, `finite_linkage`, `small_areas`, `universal_filter`, `square_of_quiet_approximation` are proved from it, with no other hypothesis from symplectic geometry.
