# The boundary of Liouville regularity

What the existing proofs need, where they stop, and what lies beyond. Full proofs of the new statements are in
`manuscript.tex`, Sections 7–10; theorem numbers refer to the compiled PDF. Statements marked **[AI1]**, **[AI2]** are quoted from Asano–Ike, arXiv 2412.21057v5
and 2609.11598v3. I read these preprints but did not verify them independently.

## 1. The collapse mechanism found so far

1. Approximate a Jordan curve γ uniformly by smooth curves γₙ. Each γₙ has an odd number of squares (generic case).
2. If some squares keep side ≥ s > 0, their limit is a square of γ. So a square-free γ forces **every** square of γₙ to shrink (Lean: `squares_collapse`).
3. Because γ is injective, the four vertices also merge in the parameter circle (Lean: `parameters_collapse`). Three of the four arcs between them become short.
4. The symplectic proofs pick a square Qₙ whose *action*, an area modulo the enclosed area A, stays at distance ≥ ε from Aℤ.
5. The action of a collapsed square is, up to o(1), the signed area of two loops made of *short arcs* closed by chords.
6. So collapse needs short arcs, in discs of radius r → 0, that carry signed area ≥ ε/2.
7. An arc in such a disc can do this only by winding: of the order of ε/r² turns.
8. Bounded length forbids this, as does finite p-variation for p < 2. In general it is exactly what Liouville regularity forbids.
9. Part I measured the concentrated area by the defect Λ and showed that A > πR²/2 + 2Λ still forces a square.
10. Constructions meet the opposite problem. A transversal square survives perturbations of an explicit size, so squares can only shrink slowly compared with the convergence of the curves.
11. The best pinching polygons (largest square 0.184 × radius of an enclosed disc) shrink their squares by shrinking a hub. In the limit the curve touches itself, so it is not a Jordan curve.
12. Neither mechanism produced a counterexample, and neither was excluded. Both leave the curves with *concentrating winding* open. This is where the present part starts.

## 2. Definition

Let λ = ½(x dy − y dx). A Jordan curve or arc γ is **Liouville regular (LR)** if there are C¹ embeddings γₙ → γ, uniformly, whose
primitives fₙ(t) = ∫₀ᵗ γₙ\*λ converge locally uniformly to a continuous f. Equivalently, (γ, f) is a uniform limit of Legendrian curves for dz − λ that project to
embeddings: γ has a continuous Legendrian lift.

| property | source |
|---|---|
| does not depend on the parametrisation; subarcs of LR curves are LR | [AI2, 2.2, 2.3] |
| concatenation of finitely many LR arcs is LR | [AI2, 2.6, 2.7] |
| finite p-variation for some p < 2 (Young integral) ⇒ LR | [AI2, 3.5] |
| John and Hölder domains; **every quasicircle** ⇒ LR | [AI2, 1.7, 4.4] |
| the spiral r = θ^(−α) is LR if and only if α > ½ | [AI2, 6.3] |
| there are LR curves of positive measure | [AI2, 7.4] |
| for measure zero the primitive f is determined by γ | [AI1, 5.6]; elementary proof: Lemma 7.2 |
| **∫\|change of argument around p\| dA(p) → 0 over short arcs ⇒ LR** | new, Theorem 7.3 |

LR is a property of the geometric curve, since it does not depend on the parametrisation. Its complement is described by the closed set

> **Σ(γ)** = parameters without an LR neighbourhood arc.  γ is LR ⇔ Σ(γ) = ∅.

## 3. The step that fails

[AI1] attaches a sheaf F to γ and proves:

- (A) a critical value a of a certain complex comes from a square of action a, **or** from the diagonal;
- (B) *if γ is LR*, the microsupports of F and of its translate by a are disjoint for a ∉ Aℤ, so the diagonal contributes only values in Aℤ;
- (C) there is a critical value of −a with 0 < a < A. **This part does not use LR.**

Only (B) fails outside LR. Over a point of Σ(γ) the limit of the primitives is multivalued, and the difference of two of its values may equal a. The critical value from (C) can then be produced
by the diagonal, that is, by a square of side 0. Remark 4.2 of [AI1] names the cohomology class whose vanishing would repair (B) for all curves of measure zero.

**Side and action are independent.** The side is a distance and the action an area swept by arcs. If short arcs may wind N ≈ a/(πR²) times in a disc of radius R, a square of side ≈ R can have
action a for every R > 0 (Proposition 10.4). Liouville regularity is exactly what couples the two: side → 0 forces action → Aℤ.

## 4. The complement, in three tiers

### Corrections to common expectations

- No quasicircle is non-LR.
- Self-similar fractal curves of dimension < 2 are LR, since they have finite p-variation for some p < 2. High dimension alone is not an obstruction.
- Non-LR needs winding: arcs of diameter dₙ → 0 whose argument around a nearby point changes by at least c/dₙ² (Corollary 7.4). Then the p-variation is infinite for every p < 2 [AI2]. I do **not** claim that the 2-variation must be infinite.
- A curve of positive measure can be LR, and a curve with a single bad point can fail to be LR. Measure and regularity are different questions.

### Tier 1: Σ is a point, finite or countable

| type | status |
|---|---|
| monotone spiral arm of infinite length, such as r = θ^(−α), α ≤ ½, in an arbitrary Jordan curve | **has squares** (Theorem 8.2, Corollary 8.3; Lean, with Leray–Schauder as hypothesis) |
| finite monotone arms: a fast part, then a long flat part, then a further loss of radius | **has squares** (Theorem 8.2) |
| Fermat coils ±√(cu)·e^{iu} | **no squares inside the coil** (Theorem 9.1; Lean) |
| coils in a straight line that wind onto a circle very fast | **no squares inside**, any number of turns (Theorem 9.2) |
| bounded oscillation of the primitive with one-sided limits at an isolated point | removable: the arcs on both sides are LR, so the curve is LR |

### Tier 2: Σ uncountable, measure zero

Corollary 9.3 gives square-free arcs that fail LR at every point of a prescribed Cantor set. One monotone spiral arm of infinite length anywhere forces a square. I have no general theorem for coil-only curves, whether Σ is a Cantor set or everything.

### Tier 3: positive measure

Settled by Lebesgue density: squares of every orientation at arbitrarily small scale (Proposition 7.1; also [AI1, 5.5]). Regularity plays no role. So the hard class is **non-LR curves of measure zero**.

## 5. What is needed to go further

Squares near Σ(γ) need not exist (Corollaries 9.3 and 9.4), so excision and local arguments cannot suffice, even for one bad point. What would suffice:

- the vanishing in Remark 4.2 of [AI1] for coil-only curves, or
- an invariant that still sees a square when area c(x₀) ≥ ε/2 concentrates at x₀.

Below ε/2 the argument of [AI1] survives (Corollary 10.3, conditional). The constant ε there depends on the curve and is not explicit.
