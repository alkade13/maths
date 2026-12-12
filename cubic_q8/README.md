# Cubic maximal curves over F_64: a second genus-3 curve

Setting: q = 8, F_{q²} = F_64. A *cubic curve* here means a cyclic trigonal curve y³ = f(x), i.e. a Galois triple cover of P¹.
The *trace model* is

  **T : y³ = x⁴ + x² + x = Tr_{F₈/F₂}(x)**, genus q/2 − 1 = 3,

which is the quotient of the Abdón–Torres curve y⁹ = Tr(x) by y ↦ ζ₉³y. The other curve is

  **C : y³ = x⁴ + x**, branch set F₄ ∪ {∞} = P¹(F₄).

Every claim below is reproduced by `./run_all.sh` (gcc and python3, about 5 minutes).

## 1. C is F_64-maximal of genus 3

C has five branch points with exponents (1,1,1,1,2), so its genus is 3. Point counts over F_{2^k}, k = 1..6, are 3, 5, 9, 17, 33, 113.
The resulting L-polynomial over F₂ is L(T) = 1 + 8T⁶. Every Frobenius eigenvalue α therefore has α⁶ = −8, and
#C(F_64) = 113 = 64 + 1 + 2·3·8. **T has exactly the same counts and the same L-polynomial**, so no point count over any
F_{2^k} separates the two curves.

There is also a conceptual reason C is maximal. C has the automorphism (x, y) ↦ (ζ³x, ζy) of order 9, where ζ⁹ = 1.
The function u = y³/x = x³ + 1 is invariant, and

  C ≅ { y⁹ = u³(u + 1) },

which is the image of the Fermat curve X⁹ + Y⁹ = 1 under (u, y) = (X⁹, X³Y). That Fermat curve is F_64-isomorphic to the
Hermitian curve H₈, so C is covered by H₈ over F₂ and is therefore maximal.

## 2. C is not isomorphic to T, even over the algebraic closure of F₂

In characteristic 2 both models are smooth plane quartics. For F = y³z + x⁴ + xz³ (+ x²z²) the partial derivatives are
z³, y²z and y³ + xz², and these vanish together only at the origin. So both curves are canonically embedded, and every
isomorphism between them is projective linear. Three independent invariants separate them:

* **Flexes (a geometric invariant).** At an affine point (a, b), substitute x = a + b²t, y = b + t into the tangent line.
  This gives t²(b + t + b⁸t²) on C and t²(b + b⁴ + t + b⁸t²) on T. Since the t³ coefficient is 1, no affine point is a
  hyperflex. The point (0:1:0) is a hyperflex on both curves (z = 0 meets them in 4·(0:1:0)).
  * C has 5 flexes: (a, 0) for a ∈ F₄, plus (0:1:0).
  * T has 17 flexes: the points with y ∈ F₄, i.e. 4 + 3·4 = 16 affine points, plus (0:1:0).
* **Automorphism groups.** |Aut C| = 36 and |Aut T| = 12. A brute-force search over all of PGL₃(F_64) finds 36 maps
  C → C, 12 maps T → T and 0 maps C → T. The search is complete for the following reason. Frobenius acts as −8 on both
  Jacobians, so for any isomorphism φ we have J(φ^Frob) = J(φ), and therefore φ^Frob = φ, because g ≥ 2. So every
  automorphism and isomorphism is already defined over F_64.
  * Aut C = {(x, y) ↦ (ζ³x + β, ζy) : ζ⁹ = 1, β ∈ F₄} ≅ F₄ ⋊ C₉.
  * Aut T = {(x, y) ↦ (x + β, ωy) : β ∈ ker Tr, ω³ = 1} ≅ C₂² × C₃.
* **Points on lines.** Count the F_64-points of each curve on each of the 4161 lines of P²(F_64):

  | points on the line | 0 | 1 | 2 | 3 | 4 |
  |---|---|---|---|---|---|
  | C | 792 | 997 | 1516 | 108 | 748 |
  | T | 684 | 1273 | 1336 | 72 | 796 |

The branch sets are also inequivalent as sets. Every cross-ratio of P¹(F₄) lies in F₄, while T has the cross-ratio
(∞, 0; a, b) = a/b with a/b ∈ F₈ \ F₂.

## 3. In genus 3 these are the only two

Let X be an F_64-maximal genus-3 curve with an automorphism of order 3 whose quotient has genus 0. The branch exponents
are (1,1,1,1,2), so the branch point with the distinct exponent is fixed by Frobenius and hence rational. Moving it to ∞
gives X : y³ = c·f(x) with f a monic squarefree quartic.

Every root of f is rational. Each ramification point R satisfies 3R ∼ 3P∞. Maximality gives 8R + Fr(R) ∼ 9P∞ ∼ 9R, so
Fr(R) ∼ R, and since g > 0 this forces Fr(R) = R.

The exhaustive search covered all 16,515,072 squarefree monic quartics and the 3 cube classes of c. It found **1344 maximal
pairs (f, c)**, and every such quartic splits over F_64. Under x ↦ αx + β these form exactly 2 orbits:

| orbit size | branch set (finite part) | stabiliser in AGL₁(F_64) | curve |
|---|---|---|---|
| 1008 | α·ker Tr_{F₈/F₂} + β | 4 | T (trace model) |
| 336 | α·F₄ + β | 12 | C (new) |

So **uniqueness of the cubic maximal curve of genus q/2 − 1 fails at q = 8 by exactly one isomorphism class**.

## 4. Effect on the genus spectrum and gap

The F_64-maximal cubic curves have genus exactly **0, 1, 3 or 7**. For example:

* genus 1: y³ = x² + x;
* genus 3: C and T;
* genus 7: y³ = x⁸ + x, with 177 points.

Genera 2, 4, 5 and 6 do not occur:

* Let r be the number of rational branch points. Then #X(F_64) = r + 3N, so r ≡ g + 2 (mod 3). Hence r ≥ 1 whenever
  g ≢ 1 (mod 3), and a rational branch point can be moved to ∞.
* With that normalization, an exhaustive search over every branch pattern y³ = c·A·B² finds no maximal curve of genus 2,
  4, 5 or 6. For genus 4 the cases with ∞ unbranched, which cover r = 0, are searched too.
* Positive controls with ∞ unbranched reproduce the expected counts: 1260 for genus 3, and 129024 = C(64,3) + #{irreducible
  cubics} for genus 1. Every hit is recounted from scratch.
* Genus ≥ 8 is excluded by a semigroup argument. At a rational ramification point P we have H(P) = ⟨3, a + 2b, 2a + b⟩, and
  q = 8 is a nongap at every rational point of a maximal curve (Fuhrmann–Garcia–Torres). Hence ⟨3, 8⟩ ⊆ H(P), so g ≤ 7.
  Applying the same bound b ≤ 7 − g at every rational branch point independently rules out g = 6.

The new curve has genus 3. That genus is already attained by T and is the lower end of the interval (q/2 − 1, q − 1) = (3, 7).
So **the exception changes no statement about which genera occur**. In particular, the gap {4, 5, 6} holds at q = 8, and so
does the absence of genus 2. Only a proof that uses *uniqueness* at genus q/2 − 1 needs an exception for q = 8.

## 5. Why q = 8 and no other q

The family generalises to y³ = x^{q/2} + x, whose branch set is F_{q/2} ∪ {∞}. Write q = 2^t, with t odd so that 3 | q + 1.
Then F_{q/2} ⊂ F_{q²} iff (t − 1) | 2t iff (t − 1) | 2, i.e. iff t = 3. For larger q the branch points are not rational,
so by the argument in §3 the curve is not maximal.

At q = 32 the computation confirms this:

* y³ = c(x¹⁶ + x) has 1025 points over F_1024 for each of the three twists; maximality needs 1985.
* Among all 788,035 four-dimensional F₂-subspaces W ∋ 1 of F_1024, exactly 15 make y³ = c·L_W(x) maximal, where
  L_W(x) = ∏_{w∈W}(x − w). These 15 are precisely the hyperplanes of F₃₂, i.e. the trace model.

Not checked: non-additive f of degree q/2 for q ≥ 32, and uniqueness in genus 7 at q = 8.

## Files

| file | content |
|---|---|
| `verify.py` | point counts, L-polynomials, branch sets, flexes, line histograms, C₉/Fermat identity (pure Python) |
| `iso.c` | brute-force Aut/Isom search in PGL₃(F_64) |
| `g3.c`, `classify3.py` | genus-3 enumeration and orbit classification |
| `spec.c` | exhaustive genus-2/4/5/6 searches and positive controls (case list at the top of the file) |
| `add32.c`, `extra.py` | q = 32 additive family; y³ = x⁸ + x; degree-16 models over F_1024 |
| `gf.py`, `gf64.h`, `poly.h` | finite-field and polynomial arithmetic (F_64 modulus x⁶ + x + 1, F_1024 modulus x¹⁰ + x³ + 1) |
