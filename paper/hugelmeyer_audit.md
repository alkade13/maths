# Audit of Theorem 3 in Hugelmeyer's "Inscribed squares and relation avoiding paths"

Paper: Cole Hugelmeyer, [arXiv:2301.01340](https://arxiv.org/abs/2301.01340). Audited text: the arXiv version, Sections 1, 2 and the proof of Theorem 3.

**Result.** The gap survives. I tried to defend the argument in six ways (below); none works. In addition a second step, in the proof of Lemma 2, fails for the same kind of paths.
This does not disprove Theorem 3, the spiral conjecture, or anything else in the paper. It shows that the written proof does not derive Theorem 3 from the conjecture.

Certificate: `code/theta_index_lab/hugelmeyer_paths.py` (stand-alone, integer interval arithmetic, 10 seconds). The area identity is checked in Lean (`area_identity` in `formal/Insertions.lean`).

## 1. The statement

For a pair of points write S₁(a,b) = a + i(b−a), S₂(a,b) = b + i(b−a). So a, b, S₂, S₁ is a square, counterclockwise.

- **Relation.** (x₁,y₁) R (x₂,y₂) if {x₁, y₁, x₂, y₂} meets {S₁(x₁,y₁), S₂(x₁,y₁), S₁(x₂,y₂), S₂(x₂,y₂)}.
- **Relation avoiding origin path.** A path p: [0,∞) → ℂ² with p(t) → 0 and *no* pair of times t₁, t₂ with p(t₁) R p(t₂).
- **Weak homotopy** (Definition 2). A homotopy h(s,·) of paths tending to 0 with no (s,t) such that h(s,t) R h(s,0). Only the initial square is protected.
- **Spiral conjecture.** Every relation avoiding origin path is weakly homotopic to a relation avoiding path Σ xᵢ e^{aᵢt}.
- **Theorem 3.** "Assume the spiral conjecture. Then any Jordan curve γ which is smooth except at finitely many points has an inscribed square."

The proof takes a square envelope (e₁, e₂) of a curve without squares, restricts it to the end at the bad point, and applies the conjecture. This gives a path f = (f₁, f₂) such that the loop

> L: 0 → (along f₂) f₂(0) → (segment) f₁(0) → (along f₁) 0

"has nontrivial wrapping number parity around the points f₁(0)+i(f₂(0)−f₁(0)) and f₂(0)+i(f₂(0)−f₁(0))". A reduction (Lemma 3) leaves the case f(t) = x e^{at}.

## 2. The failing step

The proof ends as follows.

> "All that remains is to show that no pure logarithmic spiral f(t) = xe^{at} can be a relation avoiding origin path with the stated wrapping number parity condition. To prove this, note that the region swept out by a line segment between f₁ and f₂ would have the same area as the region swept out by the line segment between f₁+i(f₂−f₁) and f₂+i(f₂−f₁). However, our wrapping number condition implies that the former region would need to strictly contain the latter, which would contradict them having equal areas."

**The statement to be shown is false.** Let f(t) = (e^{−u+iu/α}, e^{iψ}) e^{(i−α)t}. Then h(v) = arg v + (ln|v|)/α is constant along all four corner paths, modulo 2π. It is 0 on f₁ and ψ on f₂. So the path avoids the relation, for all pairs of times, as soon as h(S₁) and h(S₂) are neither 0 nor ψ.

| α | ψ | u | h(S₁) | h(S₂) | winding numbers of L about S₁(0), S₂(0) |
|---|---|---|---|---|---|
| 0.2 | 2.37 | 0.2972 | 1.3072 | 1.3268 | −1, −1 |
| 0.25 | 2.37 | 0.4256 | 1.3310 | 2.0058 | −1, −1 |
| 0.2 | 2.89 | 0.4556 | 1.6153 | 2.4045 | −1, −1 |
| 0.06 | 5.21 | 0.2377 | 3.0091 | 2.5573 | −1, −1 |
| **0.06** | **3.13** | **−0.2279** | 4.4051 | 4.7928 | **1, 1** |

All values of h are enclosed in intervals of length below 10⁻⁵⁰, and the winding numbers are integers obtained by exact counting. In the fourth row h(S₁), h(S₂) keep a distance of more than 2 from h(f₁) and h(f₂). So this is not a borderline effect.

**Which sentence is wrong.** Both.

1. *Equal areas.* Let v = f₂ − f₁. For every path that tends to 0, spiral or not, the signed areas enclosed by L and by the corresponding loop L_S for (S₁, S₂) satisfy

   A(L_S) = A(L) + ½|v(0)|².

   Proof: a moving segment from p to p+v sweeps area at the rate ½ Im(conj(p′+(p+v)′)·v). Replacing p by p+iv changes this by Im(conj(iv′)·v) = −⟨v′,v⟩ = −½ d|v|²/dt. Lean: `sweep_translate`, `area_identity`. So the areas always differ, by half the area of the initial square.
2. *Strict containment.* Rows 1–4: L has negative area, and |A(L_S)| = |A(L)| − ½|v(0)|². Containment is then no contradiction. Row 5: L has winding number +1, and still A(L_S) = 2.3136 > A(L) = 2.0284. So the region of L does not contain that of L_S, although S₁(0) and S₂(0) lie inside L. The arms of S₁, S₂ may cross the *segment* from f₁(0) to f₂(0); relation avoidance does not forbid this.

## 3. A second gap: Lemma 2

Lemma 2(1) says that the two parities agree at each end of an envelope. The proof reduces this to the claim that, for paths with a limit, different parities would force the four corner paths to approach the limit in a cyclic order that alternates between {e₁, e₂} and {S₁, S₂}. This claim is false for paths:

| α | ψ | u | h(S₁) | h(S₂) | winding numbers |
|---|---|---|---|---|---|
| 0.1 | 5.49 | 0.3961 | 4.7780 | 0.7055 | −1, 0 |
| 0.08 | 2.53 | −0.3199 | 4.2679 | 4.6686 | 0, 1 |

In both rows h(S₁) and h(S₂) lie in the same sector between h(f₁) and h(f₂). So the order does not alternate, but the parities differ. Again the arms of S₁, S₂ cross the segment from f₁(0) to f₂(0) an odd number of times.
These paths are not known to extend to envelopes of Jordan curves. So Lemma 2 is not refuted, only its proof.

## 4. Attempts to defend the argument

| attempt | outcome |
|---|---|
| **Read "avoiding" more strictly:** all pairs of times, not only equal times. | The paths in the tables avoid the relation for all pairs of times. h separates the whole traces. |
| **Closure or compactness:** exclude paths whose corner paths come close to each other. | The four traces are closed spirals with common end 0 and positive distance in the scale invariant sense. They separate {f₁, f₂} from {S₁, S₂}, so a pair of logarithmic spirals is a Jordan germ with e₁, e₂ on one side and S₁, S₂ on the other. This is the local situation of an envelope. |
| **Reparametrisation:** choose another starting time, or let f₁, f₂ run at different speeds. | A new starting time scales and rotates everything; the winding numbers stay. Different speeds are not allowed, since the relation refers to squares at each time. |
| **Orientation, first version:** use the integer instead of the parity. | A weak homotopy does preserve the integers. By condition (4) of a square envelope, n₋ − n₊ = 1 for the winding numbers of the two ends, in the paper's notation P_λ. Reversing time turns the end at −∞ into an origin path but also reverses the sign. So both signs have to be excluded, and both occur: rows 1–4 and row 5. |
| **Orientation, second version:** use the corrected area identity. | It excludes winding number +1 only if the region of L contains that of L_S. Row 5 shows that this may fail. For −1 there is no contradiction even with containment. |
| **The special form after Lemma 3:** perhaps only special x, a arise. | The proof puts no condition on x and a except relation avoidance and parity. The tables satisfy both. Conjecture 2 does not provide more. |

**What a repair would need.** The conjecture speaks only about the germ of an envelope at its end, and there are admissible germs in the critical class. So a repair must use the rest of the curve, or a stronger conjecture that keeps more information than the class of the end. A natural reason is Theorem 13.8 of `manuscript.pdf`: *square sinks* exist, that is, germs at which an odd number of small squares disappears. The first three rows are small squares moving into the centre of a smooth logarithmic sink (for these, index 1 was computed in floating point only). An argument that uses only the germ would prove that such germs do not exist.

## 5. What remains valid

- Theorem 1 (bad curves have square envelopes) and Theorem 2 are not used here and I found no problem in them. I did not verify them in full.
- The manuscript uses no result of this paper. The discussion there (last part of Section 13, Proposition 13.11) is a comparison only.
- Curves that are smooth except at finitely many points: unconditional results exist if every bad point is flat or symmetric at small scales, or carries an infinite monotone arm (Corollary 13.5 of the manuscript).

## 6. Status labels

| claim | status |
|---|---|
| the seven paths avoid the relation and have the stated winding numbers | certified computation (stand-alone, integers only); three of them were also checked by the older script `code/square_sink_lab/hugelmeyer_path.py` with `mpmath` |
| area identity | Lean |
| the two quoted steps do not follow | consequence of the two rows above |
| no other pairs of winding numbers than (0,0), (±1,±1) with equal signs, (−1,0), (0,1) for this direction of rotation | floating point scan only |
| truth of Theorem 3 and of the spiral conjecture | open |
