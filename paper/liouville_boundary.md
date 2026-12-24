# The boundary of Liouville regularity

What the existing proofs need, where they stop, and what lies beyond. Full proofs of the new statements are in
`manuscript.tex`, Sections 7–10 and 13–15; theorem numbers refer to the compiled PDF. Statements marked **[AI1]**, **[AI2]** are quoted from Asano–Ike, arXiv 2412.21057v5
and 2609.11598v3. I read these preprints but did not verify them independently.

**Update (Round 5).** For squares, what is used from [AI1] now has a proof of its own in Section 17 of the manuscript (Theorem 17.1, Corollary 17.3; label [ii-s]: from published Floer theory, not refereed). So "conditionally on [AI1]" below can be read as "by Corollary 17.3". New for non-LR curves: coils of any shape in small disjoint discs, at any closed set of bad points, can be cut out unless infinitely many of them are linked by squares across all scales (Theorem 17.4, Corollary 17.5). 

**Update (Round 7).** Quiet approximation (⋆) is false for general curves (Corollary 19.4). Every square-free curve of measure zero has a point around which at least 4^k/k² turns occur at infinitely many scales 2^(−k) (Proposition 19.15). Constant speed through a non-round ring of homothetic C² turns is excluded (Corollary 19.11). The current list of open cases is Table 9 of the manuscript.

**Update (Round 6).** The proof of Theorem 17.1 was audited and rewritten (`theorem_17_1_audit.md`). The discs in Theorem 17.4 need not be round or have summable radii, and for an arbitrary non-regular set the filter holds in the form of Theorem 18.2(3). Every curve of measure zero has a canonical action a\*(γ) (Theorem 18.1). What is missing for the conjecture is one statement on approximations, (⋆) in Section 18.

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
| coils in a straight line that wind onto a circle very fast | **no squares inside**, any number of turns (Theorem 9.2; Lean, all corners and the tip included) |
| the same coils, separated, accumulating at a point of a C¹ curve | **the curve has squares** (Theorem 13.6) |
| arms that look like a corner at one arbitrarily small scale, in the C¹ sense | index 0; **squares** if all bad points are of this or the next kind (Theorem 13.4, Corollary 13.5) |
| germs with a central symmetry, or any similarity that exchanges the two arms or reflects each of them | even index; **squares**, as above |
| two-armed logarithmic spirals, arms not opposite | can be **square sinks**: square-free with odd index (Theorem 13.8) |
| the same spiral with coils on every edge of one arm, any number of turns | **square sink that is not LR** (Theorem 16.2; square-free in Lean); the coils can be cut out, so curves that are rectifiable elsewhere have squares, conditionally on [AI1] |
| arcs that cross a thin round ring with many turns in the middle, not monotone | **has squares** (Theorem 16.3; Lean, with Leray–Schauder as hypothesis) |
| round coils on the arms of any square-free germ, not in resonant position | reducible to finite length (Theorem 16.5); **squares** conditionally on [AI1] |
| bounded oscillation of the primitive with one-sided limits at an isolated point | removable: the arcs on both sides are LR, so the curve is LR |

### Tier 2: Σ uncountable, measure zero

Corollary 9.3 gives square-free arcs that fail LR at every point of a prescribed Cantor set. One monotone spiral arm of infinite length anywhere forces a square. If the coils are separated and sit on a C¹ curve, as in Corollary 9.3, the closed curve has squares (Theorem 13.6). For coils that are not separated, in disjoint discs with summable radii and otherwise finite length, squares exist if the coils are linked in finite groups only (Corollary 17.5 [ii-s]).

### Tier 3: positive measure

Settled by Lebesgue density: squares of every orientation at arbitrarily small scale (Proposition 7.1; also [AI1, 5.5]). Regularity plays no role. So the hard class is **non-LR curves of measure zero**.

## 5. Cutting off a bad point: the local index

*This section replaces an earlier one, which called separated square-free coils at one point the sharpest obstruction. That was wrong: such curves have squares (Theorem 13.6).*

Cut a square-free germ off at radius r and close it by any arc in the disc. Then (Theorem 13.1):

- All squares that appear lie near x₀. The parity of their number, for each of the three types, does not depend on the arc or on r.
- An integer W, computed on the germ itself, gives the parity of (type I + type III). It is the local version of Hugelmeyer's wrapping number.
- If the whole curve has no square, the W of all bad points add up to an odd number.

**Index 0 or even** for flat points, symmetric points, and all coils inserted in a line. So curves with only such bad points have squares, whatever area concentrates there.

**Odd index exists.** The polygonal logarithmic spiral with ratio μ = (15+5i)/17 and second arm at (−4+3i)/5 is square-free and has W = 1 (exact arithmetic). However it is cut off, an odd number of squares appears and collapses into the point.

- Two equal sinks cancel: the curve then has a square.
- For one sink neither parity, nor signs, nor a ℤ/4-equivariant degree can help. On a closed curve the obstruction group is ℤ/2 (Remark 13.2).
- Counting only squares of positive action does not help either. That number changes with the cap (Remark 13.3).
- This particular sink has finite length, so [AI1] gives a square. Sinks that are not LR exist too; the ones I can build still have squares, by excision and [AI1] (Proposition 13.10).

**What is left at an isolated point:** odd index, not flat, not symmetric at any small scale, and concentrated area that cannot be trimmed (Theorem 16.10). After Round 6 this leaves coils that are linked infinitely through the arcs between them or without an exact pattern, and arms that wind around the point itself with boundedly many turns of changing shape per scale, with turns that are not Lipschitz, or at constant speed through a non-round square-swept ring (Theorem 18.13, Table 7). I know neither an example nor a way to exclude one.

What would suffice to exclude it: the vanishing in Remark 4.2 of [AI1], or an invariant that still sees a square when area c(x₀) ≥ ε/2 concentrates at x₀.
Below ε/2 the argument of [AI1] survives (Corollary 10.3, conditional). The constant is ε = (π/2)c(φ) for area π (Theorem 17.1); it is explicit in the area-preserving map φ with γ = φ(circle), not in the curve.

## 6. Exact comparison with Hugelmeyer's spiral conjectures

Source: arXiv 2301.01340v1. Two pairs p = (a,b), q = (a′,b′) are *related* if a coordinate of one of them equals one of the points S₁ = a + i(b−a), S₂ = b + i(b−a) formed from p or from q.
A *relation avoiding origin path* is a path p(t) → 0, t ≥ 0, such that p(t₁), p(t₂) are not related for **any** two times.

| version | claim | touched by Theorems 9.1, 9.2? |
|---|---|---|
| SC | every such path is weakly homotopic to some Σ xⱼ e^{aⱼt} | no |
| SSC | the same, through relation avoiding paths | no |
| MSC | every path to 0 can be deformed to such a sum without creating new relations | no |

**Why not.** Square-free means: S₁ and S₂ are never *both* on the curve when a and b are. Relation avoiding means: *neither* point ever meets the traces of a and b, even at another time, along an infinite path to 0.
The coils of Theorem 9.2 have finitely many turns. The curves on which they accumulate have squares, and the square envelope of the paper is only constructed for square-free curves, so they give no such path. Fermat's spiral is smooth at its centre.
So **the distinguishing hypothesis is relation avoidance across all pairs of scales on an infinite path**.

**What I did find: a gap in the proof of Theorem 3 of that paper** (SC implies the case of finitely many singular points). The last step says that a pure logarithmic path x·e^{at} cannot avoid the relation and have odd winding around S₁(0) and S₂(0),
because one swept region would strictly contain another of the same area. Seven explicit paths contradict this, for both orientations; they are certified in interval arithmetic (Proposition 13.11, `code/theta_index_lab/hugelmeyer_paths.py`). The areas are never equal: they differ by half the area of the initial square (Lean). The full audit, with attempts to repair the argument, is in `hugelmeyer_audit.md`.

- This does **not** disprove SC: the paths already have the form that SC asks for.
- It does **not** disprove the statement of Theorem 3.
- It does mean that SC alone does not give Theorem 3 by this route. The sinks above are actual curves with this local behaviour.
- For rectifiable curves [AI1] supplies the missing step. The author may know a repair; I have not contacted them.

## 7. Rectangles near the right angle

Could a family of θ-rectangles escape into the bad point as θ → 90°?

- **Fermat's spiral** has a rectangle for every θ except 90° (Theorem 14.1). As θ → 90° the rectangles grow and leave outwards, not into the centre.
- **The coil of Theorem 9.2** has none for θ between 61.93° and 118.07°, for any number of turns (Theorem 14.2, Lean).
- **The sink above** has none for θ in (84.35°, 95.65°) and in two more windows, (43.56°, 61.28°) and its mirror image. For all other angles between 2.3° and 177.7° it has some at every small scale (Proposition 16.7). In the outer windows the index is odd and forces a θ-rectangle elsewhere on the curve (Corollary 16.8).

So at all these points an interval around 90° is free of rectangles. Then either the curve has a square, or it has **no** θ-rectangle at all for θ close to 90° (Proposition 14.3). In the second case the family
ends at some angle before 90°, and (conditionally on Greene–Lobb) the spectral invariant is constant on an interval of angles. I see no contradiction in that yet.
