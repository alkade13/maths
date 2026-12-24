# Inscribed squares: summary

**Toeplitz's conjecture is not resolved here, in either direction.** No square-free Jordan curve was found and no proof for
all Jordan curves. The full text is `manuscript.tex` (compiled: `manuscript.pdf`). `liouville_boundary.md` describes the class of curves that Parts II–IX are about, `hugelmeyer_audit.md` is the audit of arXiv 2301.01340, and `theorem_17_1_audit.md` is the audit of the action bound. The reports of independent AI referees are in `../reviews/`.

**Labels.** Every theorem in the manuscript has one of these, and Tables 1 to 4 there list all of them with their prerequisites.

| label | meaning | in the older parts below |
|---|---|---|
| [i] | verified in Lean 4: no `sorry`, standard axioms; Brouwer and Leray–Schauder appear as explicit hypotheses | (a) |
| [ii] | unconditional paper proof; uses only [i] and refereed publications | (b) |
| [ii-c] | the same, with a certified computation inside the proof | (c) |
| [ii-s] | paper proof through the action bound of Theorem 17.1, which uses the published theory of filtered Floer complexes of one torus. No preprint. The proof is new, was rewritten in Round 6 and passed an independent AI referee in Round 7. It is **not refereed by a human specialist**. Proposition 19.4 uses the same theory for planes in ℂ² and has the same label | – |
| [iii] | conditional on preprints that I did not verify (Greene–Lobb 2404.05179, 2604.17116; Asano–Ike 2412.21057, 2609.11598). Now only Theorem 6.2, half of Proposition 14.3 and Proposition 19.23 | (b′) |

# Part IX: how a packet of turns is entered, closed and left

## Verdict

**Toeplitz's conjecture stays open.** The question of Part VIII was how the arms of a thick round packet get in, join at the core, and get out. For arms that leave **in an ordered way** (nondecreasing distance from the centre) the answer is now known: on a square-free Jordan curve such arcs, if they reach a fixed distance, carry no concentrated area at small scales. What is left are arcs that lose this order at distances that tend to 0. The simplest of them is a **double strand**: two arms that run back together in a corridor narrower than half of the pitch.

## Results

1. **A Fermat packet cannot be closed near by** [i] (Theorem 21.5, `OuterExit.lean`). Two opposite Fermat arms of at least 3¾ turns, joined at the outer or at the inner end by any arc within the ratio 1+√2 of the distances, give an inscribed square. Three vertices are on the turns, one is on the arc. For exits that go further there are squares as long as |z|² has not grown by more than about T^(1/3) times the packet (T = angle of the packet) [ii] (Theorem 21.9); similar for nearly Fermat arms (Theorem 21.13).
2. **Wide corridors cannot be closed** [ii] (Corollary 21.11). In a nearly round packet of any law, an arc that closes the corridor that is wider than half of the pitch gives a square. The narrower corridor is not covered (Remark 21.14). In thin rings around any smooth curve: Theorem 21.16.
3. **Slow growth at every distance** [i] (Theorem 21.21, Corollaries 21.22, 21.36(1), `SlowGrowth.lean`). An ordered square-free arc that contains a packet of N turns of comparable pitch makes at least c·N turns between |z|² = X/2 and X, for every X that it reaches. The constant does not get worse with the distance. The packet may be thick or thin; N_k ≥ c·R_k^(−2) is not needed.
4. **No concentrated area on ordered graphs to a fixed distance** [ii] (Corollary 21.38). For a square-free Jordan curve, X > 0 and a > 0 there is r₀ > 0 such that no subarc that is a graph |z−x|² = P(θ), P nondecreasing, up to |z−x|² = X, sweeps area ≥ a in |z−x| ≤ r₀. The centre x is arbitrary.
5. **This needs infinitely many scales.** One packet with its exit can be free of squares: strands that converge doubly exponentially to a circle exist with any number of turns and leave to any distance (Theorem 21.30, from the coils Γ_T of Part II). Geometric convergence always has squares, for every rate, if there are enough turns (Theorem 21.28). For ordered graphs that leave quickly the convergence is at least doubly exponential (Theorem 21.33).
6. **The core** (Remark 21.59). Fermat's spiral joins its arms at the centre without a square, so the inner end is no obstruction. For ordered arcs that reach a fixed distance it is the outer exit that excludes packets.
7. **Thin rings that are not round** (Proposition 20.37 of Part VIII). Taken alone they are **not** safe: scaled copies carry any area in arbitrarily small discs without squares [ii-c], area and scaling in Lean (Proposition 21.43, `RingArea.lean`). For steadily changing gaps the threshold for p·N² as p → 0 is determined (Proposition 21.44). For large w·N there are squares for **every** law of comparable gaps with slope O(p) (Theorem 21.48, Corollary 21.49); this answers a question of Part VIII. An arc that leaves such a ring must at first go on winding, and an arm cannot come from a comparable distance into such a ring if it has many comparable gaps (Theorems 21.50, 21.53) [ii].
8. **Foliations** [ii] (Theorems 21.62, 21.63, 21.67, 21.70). The classification of dense layers (lines, rays, circles, logarithmic spirals) holds for larger classes than Lipschitz foliations, for example for quasiconformal images and for continuous W^{1,1} level functions that are differentiable almost everywhere with nonzero gradient. Translated layers y = f(x)+c force f to be affine if f has bounded variation on some interval; for f only continuous this is **open**. Layers that are not homothetic have a limit, but it need not be a foliation: layers can collide, and we cannot exclude that the area is lost there or that the layers collapse to one curve.
9. **Single and linked coils** [ii-s] (Corollary 21.57). If single round coils carry the area, are ordered and leave quickly, they converge at least doubly exponentially to circles. Such coils exist without squares (Remark 21.58), so (O1′) is **not** closed; one would have to trim all of them together.
10. **Theorem 20.50 in Lean** up to one lemma (`AllShapesArcs.lean`): it follows there from Brouwer's theorem and the propagation lemma 20.51, which is on paper only.

## Computations (`code/round9_lab`)

- The barrier of Fermat's spiral F_N (all fourth vertices of squares with three vertices on it) consists of many curves that wind outwards with the spiral. Each of 27 exits for N = 5, 10, 20, 50 has at least two certified squares, 852 in all. **Two ways around it:** go on with Fermat's pitch for N more turns, or run back very close beside the arm, through the core and along the other arm. So "every exit hits the barrier" is false.
- Global test: Fermat packets with N = 3, 5 closed by ellipses, spirals and optimised arcs have s_max/diam ≥ 0.36 and s_max/(radius of the enclosed disc) ≥ 2.2. For the best pinching polygon these are 0.0204 and 0.1547. (0.1547 is the second quotient, not the first.) A thin double strand makes s_max/diam small, but the enclosed area too. Nothing is near a counterexample; the search proves nothing.

## What is still open (Table 13)

| gap | state |
|---|---|
| thick round packets | **closed** for ordered graphs that reach a fixed distance; open: double strands in a narrow corridor, arcs that lose their order at distances → 0, turns that are not close to round |
| thin rings that are not round | alone: no squares, any area; open: such rings at all scales with exits that go on winding |
| layers that are not homothetic | larger classes of foliations closed; open: merely continuous ones, collisions |
| linked coils (O1′) | shape of single ordered coils known; open: trimming them together, resonant positions, other exits |

**What to check first:** Theorem 21.21 and Corollary 21.38 (the main results), Theorem 21.32 (structure), Theorem 21.53, Theorem 21.70. The referees were AI systems, not specialists.

# Part VIII: layers of the curve itself, two arms, and turns that are not homothetic

## Verdict

**Toeplitz's conjecture stays open.** Of the five gaps left by Part VII, the first (do the layers belong to the curve itself?) is closed. So is the fourth (which shapes can dense homothetic packets have? only circles). The other three are smaller than before. The sharpest open case is now that of **thick round packets**: arms that wind N_k ≥ c·R_k^(−2) times in round annuli that are not thin, at scales R_k → 0. Fermat's spiral shows that such a packet need not contain a square.

## Results

1. **Layer transfer** [ii], Corollary 20.4(1) [ii-s] (Theorems 20.2, 20.6, Corollaries 20.3, 20.4; the combinatorial core and the primitive in Lean). If the approximations are the level curves of a Riemann map, the winding function of an arc and of its approximation differ by the indicator of a disc plus a small error. So all layers but one are layers of γ itself, whatever their distance is compared with that of the approximation. For polygons with vertices on γ this is false (Example 20.7): there the layers can be spurious. No square follows from this alone.
2. **Two arms in a thin round ring.**
   - Two opposite arms of constant speed have no square of any size if wN ≤ 2R − 3w [ii] (Theorem 20.25).
   - But if the arms make at least 2¼ turns, every path that joins them at the inner end, dives inwards or leaves outwards creates a square, as long as it does not overshoot its end angles by more than 1.5 rad [i] (Theorem 20.22, Corollary 20.23, Remark 20.26, `TwoArms.lean`). For arms with many turns at another offset ψ the same is true if a joining path turns by at least a quarter turn and wN ≤ 0.3R [ii] (Proposition 20.27).
   - The coils Γ_T of Part II are not touched, because their radii converge much faster.
3. **Isolated thin rings around a point of the curve** [ii] (Theorems 20.10–20.16, 20.28, Corollary 20.29). Such a ring forces a square unless both arms enter it together and their net winding is less than 11 rad. If the arms outside the ring stay in cones of opening ≤ ½, the angle along an arm on which |z| is strictly monotone has a range of at most 8 turns (it may still run forward and back within this range). So such rings carry no concentrated area. This refutes our own earlier expectation that a segment twisted forward and back could be square-free with many turns.
4. **Annular unwinding gives necessary conditions only** [ii], [ii-s] (Proposition 20.19, Remark 20.20). On Fermat's spiral a square follows the bridges at every angle, although the spiral has none [ii-c]. So a sweep over the angle does not give a square on γ.
5. **Parallel turns around a curve that is not a circle.** Thin arms with more than three turns and slope O(p), where p is the gap, contain squares if the gap repeats from turn to turn up to ε·p³ [ii], for constant gap in Lean [i] (Theorem 20.31). But there are thin arms with **any number of turns** around a curve that is not a circle that contain **no** square [ii-c] (Proposition 20.37), if the gap changes steadily and wN is small; the same for a whole class of curves [ii] (Proposition 20.38). If wN is large and the gap changes slowly, there are squares again [ii] (Corollary 20.39). So thin packets with small wN do not force roundness.
6. **Dense homothetic packets of any continuous shape are round** [ii], main step [i] (Theorem 20.50; Steps 1 to 5 of the proof in `AllShapes.lean`), without symmetry and without any smoothness: if a square-free curve contains, at some scales, layers near r = λ·g(θ) for all λ in an interval, and g is continuous, then g is constant. The proof compares the shortest steep pieces of log g in the two directions. If log g is not of bounded variation on any arc, a square with two vertices near one steep piece and one near another moves the second piece to a place nearby and makes it shorter by a definite factor; this cannot go on. If log g has bounded variation on one arc, the shape is a piece of a line or a logarithmic spiral there (Theorem 20.43), and this spreads over the whole circle (Lemma 20.51). Earlier results of this round (20.44–20.49) are special cases, but give arbitrarily small squares. Round packets need not contain squares. Layers that are not homothetic but follow a Lipschitz foliation are lines, rays, circles or logarithmic spirals (Theorem 20.52).
7. **Linked coils** [ii], [ii-s] (Proposition 20.55). If infinitely many linked coils, each of finite length, sustain an action, then either the transit arcs carry dense packets or single coils carry the area. It does **not** force a packet on the transit arcs.
8. **Conformal pruning is not better than polygonal pruning** as far as the number of squares with sizeable action is concerned: 62/62, 181/181, 453/451, 686/682 at four depths (experiment on one body with three coils; exact enumeration for inscribed polygons, only partly certified on the level curves themselves). Its advantage is result 1.

(State after Round 8. The open items below are treated in Part IX.)

## What is still open (Table 12)

| gap of Part VII | state |
|---|---|
| 1. layers of γ itself | **closed** for conformal approximations; false for others |
| 2. round turns, thin rings below wN = 2R | isolated rings with strictly monotone radius and cones of opening ≤ ½: squares if the angle has a range of more than 8 turns, and no concentrated area in any case; open: turns that are not radially separated; larger cones; arms that also wind just outside or inside the ring; **thick round packets** |
| 3. layers that are not homothetic | closed for *dense* layers that follow a Lipschitz foliation, and for gaps that repeat; false in thin rings with small wN; open: layers that follow no foliation; the range of wN between the two bounds; gaps that change fast; slopes that are large compared with the gap; thin homothetic rings whose shape is not C² |
| 4. rough shapes | **closed** for homothetic packets: every continuous shape must be a circle (Theorem 20.50) |
| 5. infinite linkage (O1′) | the area is located; open: squares between coils and transit arcs, or between round coils in no exact pattern |

**What to check first:** Theorem 20.50 (all continuous shapes, found last), Theorem 20.28 (twisted strands), Theorem 20.22 (return arm), Proposition 20.37 (thin rings that are not round), Lemma 20.41. The referees were AI systems, not specialists.

# Part VII: dense windings

(State after Round 7. The open items below are treated in Part VIII.)

## Verdict

**Toeplitz's conjecture stays open.** The lemma (⋆) of Part VI, "quiet approximation", is **false** as a statement about all curves. It can only hold for curves without squares, and for those it is as strong as the conjecture. The main open case is a square-free curve with dense blocks of winding layers that are not homothetic.

## Results

1. **Theorem 17.1 passed an independent AI referee** (two rounds, `../reviews/theorem_17_1_referee.md`). All citations were compared with the source text. No gap; a few details were missing and are added.
2. **(⋆) is false.** Next to a spiral r = t^(−α), α < ½, there are transverse squares of size → 0 whose actions converge to any prescribed value [ii] (Theorem 19.2; the square itself in Lean, Lemma 19.1). They persist with their action on **every** approximation by Liouville regular curves [ii-s] (Proposition 19.4, Corollary 19.5). Brouwer degree and an area bound for tubes are not enough for this. An approximation can wind many times near a vertex and change the action there; a Floer argument shows that this does not matter.
3. **Round rings have a sharp threshold** (Theorem 19.6). An arm of N turns with constant speed in a thin ring of radius R and width w has squares if wN ≥ (2+ε)R [i] and none if wN ≤ (2−ε)R [ii-c].
4. **There is no exit trap.** If wN ≤ R/4, an arm can leave a thin ring without creating a square, if its speed grows in the right way [ii-c] (Theorem 19.8, Corollary 19.9). What is true: it must stay in a narrow corridor [ii] (Proposition 19.10).
5. **All other thin rings with homothetic C² turns are closed** [i] (Corollary 19.12). r = g(θ)(R − cθ) with g of class C², periodic and not constant has a square between neighbouring turns as soon as the turns are dense, below and above the threshold. This covers smooth fourfold rings. No topology is assumed in the Lean proof. Theorem 19.11 [ii] is the version for general families of turns. It does not cover turns that are parallel curves.
6. **Packets** [i] (Proposition 19.14, Corollary 19.15). Of M nested winding layers in a disc of radius r, at least M^½/19 consecutive ones are within √2·M^(−¼)·r of each other, and at most 2M^¼ have a long gap on the chord.
7. **Few turns are harmless** [ii-s] (Proposition 19.16). Every square-free curve of measure zero has a point around which at least 4^k/k² turns occur at infinitely many scales 2^(−k).
8. **Bounded jumps** [ii-s]; in Lean from the action bound (Theorem 19.18). If the primitives of the approximations jump by less than ½·min(a\*, A−a\*) near every point, the curve has a square.
9. **Shortest curves as approximations** [ii] (Proposition 19.19). The shortest closed curve in a thin annulus around γ is a valid approximation without unnecessary turns. But this gives **no** bound on the turning of its layers.
10. **Rough shapes** [ii] (Theorems 19.20, 19.21, Corollary 19.22). Take a square-free curve with dense *homothetic* packets of one shape with fourfold symmetry. If the shape is Lipschitz, it is a circle. If the shape is rougher and has a sharp peak and a sharp valley at the same place and scale, there are squares. This excludes the fractal shapes 1 + ε Σ 5^(−kβ) cos(4·5^k θ), 0 < β < 1, and 1 + ε Σ 2^(−kβ) cos(4^k θ) for β = 0.6, 0.8 [ii-c]. Shapes that are three times differentiable except at finitely many corners or cusps must also be circles [ii]. The peak and valley theorem is proved in Lean for four closed curves or complete graphs r = exp(q(θ)) near the leaves, not yet for the turns of a spiral (`RoughShapes.lean`).
    **Blocks** [ii] (Proposition 19.17): approximations of a square-free curve contain more and more nested layers of comparable area. It is not known that the curve itself has arcs near these layers, nor that they are homothetic.
11. **The slope of the spectral function** [iii] (Proposition 19.23). For a square-free curve it has slope 0 at the right angle. The known properties do not contradict this, so this route gives nothing yet.

By-products: the pinching constant improves to σ\* < 0.15038 (same polygon, better disc). For α = ½ there are also tiny squares of every tested action (32 certified; a proof of density is only sketched).

## What is still open

| | closed in Part VII | open |
|---|---|---|
| (O1) | few turns per scale; small jumps | infinite linkage through the arcs between the discs (these arcs must wind many times) |
| (O2) | bounded number of turns per scale; constant speed through a ring of homothetic C² turns that are not round; homothetic packets of Lipschitz or piecewise smooth fourfold shape that is not round, and of many fractal shapes | whether the curve itself has arcs near the layers of its approximations; blocks of layers that are not homothetic; round turns (dense packets, thin rings with wN < 2R and their exits); other rough shapes, also in thin rings; thin rings of parallel turns that are not round |
| (O3) | (⋆) refuted | (⋆) for curves without squares: equivalent to the conjecture |

**An error of mine that is now corrected.** In Rounds 5 and 6 the Lean file `ActionFilter.lean` asked for real analytic maps instead of C^∞ maps. Only the identity satisfies this, so the Lean theorems of that file said nothing. The paper proofs were not affected. The definition is corrected, all proofs still work, and `NonVacuous.lean` proves that the hypotheses now have non-trivial examples.

**What to check first:** Section 17; then Proposition 19.4 (exact planes in ℂ² that are fixed near infinity) and Theorem 19.20. The referees were AI systems, not specialists.

# Part VI: the audit, and the last three obstructions

*Written after Round 6. Part VII above corrects it: (⋆) is false for general curves, and rows (O2), (O3) have changed.*

## Verdict

**Toeplitz's conjecture stays open.** The action bound survives the audit. (O3) is not an obstruction of its own. The known exact form of (O1) is harmless. In (O2) dense turns must be round. What is missing is now one lemma:

> **(⋆) Quiet approximation.** Every Jordan curve γ of measure zero is a limit of Liouville regular curves whose *tiny* squares have actions that stay away from one fixed number a\*(γ).

(⋆) implies the conjecture. I can neither prove it nor find a curve for which it fails.

## Results

1. **Audit of Theorem 17.1.** The theorem and its constant stand. The Round 5 proof did not pass as written: ten findings, among them two citations outside their hypotheses (one needs exact Lagrangians, one minimal Maslov number ≥ 3). The proof and Lemma 17.2 are rewritten, from one reference (Leclercq–Zapolsky) with four explicit adjustments. No bound on curvature, slope or length is hidden: only values of φ enter. Details: `theorem_17_1_audit.md`.
2. **Canonical action** [ii-s] (Theorem 18.1). Every Jordan curve of measure zero and area π has a number a\*(γ), at distance ≥ (π/2)c(φ) from πℤ. On *every* approximation by Liouville regular curves there are squares whose actions converge to ±a\*(γ). It depends continuously on γ.
3. **The filter without discs** [ii-s]; from Theorem 17.1 in Lean (Theorem 18.2). Σrᵢ < ∞, round discs and finite outer length are not needed. Nested coils of finite depth are allowed. For an arbitrary bad set: the action of the dangerous squares is always carried by area that was added at late stages.
4. **Fermat coils cannot be wired through the Round 5 discs.** (Theorem 18.5 [i]; Corollary 18.6 [ii], [ii-c]). The obstruction is the end cap: whatever the phases and depths, a square passes through the cap of the least deep coil. Certified in 372 of 372 random cases.
5. **An infinite linked chain without squares between its coils exists** [ii-c] (Theorem 18.8). It uses the coils of Theorem 9.2 and a simpler set of discs. The coils may carry a definite area at every scale. Shortening one coil alone creates a square, so they are really linked.
6. **But the chain is harmless** [ii-c], [ii-s] (Corollary 18.9). All its coils can be shortened at once without a square between them. A counterexample would need squares that also use the arcs *between* the discs. This is a statement about this chain, not about all infinite linkages.
7. **Dense strands are round** [ii] (Theorem 18.10; since Round 7 without a computer). If strands of a square-free curve become dense and converge to a C² family, this family consists of parallel lines, rays, concentric circles or logarithmic spirals. So dense elliptic, fourfold or other coils always have squares, even if the limit shape is square-swept.
8. **Fourfold rings** [i] (Theorem 18.11, `fourfold_ring`). An arc that passes a thin ring around a C¹ curve with fourfold symmetry slowly, with many turns in the middle, contains a square. Passage at constant speed is not covered.
9. **Irregular turns** [ii] (Proposition 18.12). Many Lipschitz turns per scale converge to one shape, so shapes cannot alternate while the gaps shrink. Certified squares on all test arms with elliptic, fourfold, asymmetric and alternating turns.

## What is still open

| | closed in Part VI | open |
|---|---|---|
| (O1) | Fermat coils in exact resonance; dense non-round coils; the infinite chain, as far as squares between coils are concerned | infinite linkage through the arcs between the discs, or without an exact pattern |
| (O2) | slow passage of fourfold rings; dense turns that converge to a C² family that is not round | boundedly many turns per scale with changing shape; turns that are not Lipschitz; passage of a non-round square-swept ring at constant speed |
| (O3) | reduced to (O1), or to (⋆) | (⋆) |

**What to check first:** Section 17, Steps 3 and 4, and the audit file. Everything with the label [ii-s] rests on Theorem 17.1.

# Part V: endgame

*Written after Round 5. Parts VI and VII above have the present state of (O1)–(O3).*

Part IV left three ways out for a curve with one bad point: (i) coils whose every shortening creates a new square, (ii) coils that are not round, (iii) arms with oscillating radius. Part V attacks these, the dependence on preprints, and arbitrary sets of bad points.

## Verdict

**Not finished.** Cases (i) and (ii), and (iii) inside discs, are closed whenever only finitely many coils are linked with each other. Three mechanisms remain open:

- **(O1)** infinitely many coils that are linked by squares across all scales;
- **(O2)** arms that wind around the bad point itself with turns of a special non-round shape ("square-swept"), or without a regular limit shape;
- **(O3)** concentrated area that is not organised in small discs with summable radii.

I found no curve that realises one of them, and no proof that excludes one.

## Results

1. **Trimming (Theorem 16.5) is now in Lean** [i]. The audit found one hypothesis that was slightly too weak (finite length outside the discs of radius 2R, not only outside the larger ones). It is corrected. The rest of the proof was right.
2. **Action bound** [ii-s] (Theorem 17.1). If φ preserves area and γ = φ(unit circle), some inscribed square has action at least (π/2)·c(φ), where c(φ) = min of |φ(m+d) − φ(m−d)|²/4 + 2|m|² over |m|² + |d|² = 1. Sharp for the circle. This replaces the lemma of Asano–Ike. So squares in rectifiable and Liouville regular curves no longer depend on preprints (Corollary 17.3).
3. **Action filter** [ii-s] (Theorem 17.4), for **any** closed set of bad points. Coils of any shape sit in disjoint discs with summable radii, and the rest has finite length. If the curve has no square, then cutting out all but finitely many coils always creates a tiny square with one vertex deep in a kept coil and one on a cut coil. So coils linked only in finite groups cannot occur (Corollary 17.5). The same holds for coils of any shape in a double cone with opening less than 90° at lacunary positions; the geometric step is in Lean.
4. **Case (i)** [ii-c] (Proposition 17.7). On Fermat's coil a tiny square of index +1 follows every shortcut, although the coil has no square. So following squares force nothing. They are also harmless, since their action tends to 0.
5. **Case (ii)** [i], [ii] (Theorems 17.8, 17.9). A thin strip around a curve with a transverse square contains a square. More generally a square-free coil can only wind onto a curve *each* point of which is a vertex of an inscribed square. The premise "every non-circular curve has a transverse square" is **false**: curves with fourfold symmetry behave like circles to first order.
6. **Case (iii)** [i] (Theorem 17.11). Two straight strands, or a round one and another, whose gap has a local maximum contain a square. For curved strands the condition "curvature × gap small" is **not enough** (Lean counterexample); a margin is needed, and with it the lemma holds. A monotone gap does not bound the area.
7. **Resonance** [i] (Theorem 17.13). Four slowly varying coils whose radii are *nearly* resonant contain a real square if they are deeper than the mismatch. Exact resonance across all scales is possible for the discs [ii-c] (Proposition 17.14); whether it is possible for a square-free curve is (O1).
8. **Square-free area.** The proposed quantity A_sf(r) is infinite for every r, so A_sf(r) → 0 is false. The correct replacement is result 3.
9. **Falsification gate (Stage 3): not triggered.** No square-free germ whose area resists trimming came up, so nothing was grafted onto the 0.1547 polygon.

The table "Endgame roadmap" (Table 10) in the manuscript lists every case with its label.

**What to check first:** the proof of Theorem 17.1. Everything with the label [ii-s] rests on it.

# Part IV: can an odd sink carry concentrated area?

Part III left one local case: an isolated bad point of odd index, neither flat nor symmetric at small scales, whose concentrated area cannot be cut out. Part IV tries to build it and to exclude it.

## Verdict

**Neither is complete.** A non-LR square sink of odd index exists, with large coils at every scale that are not separated. But its area *can* be cut out, so it cannot give a counterexample that is rectifiable elsewhere (this last step was conditional on Asano–Ike; since Part V it is [ii-s]). A sink whose area cannot be cut out was not found and not excluded.

## Results

1. **The exact sink has no concentrated area** [i]. It is rectifiable, hence LR. Its odd index comes from the angle of 143° between the arms: no symmetry pairs the squares. Lean confirms that it is square-free and that every cut at level n ≥ 20 sets free exactly 3 squares, none of type I and three of type III (Theorem 16.1).
2. **An odd sink that is not LR** (Theorem 16.2). Arbitrary square-free arcs may be inserted in discs of radius |μ|ᵏ/50 on every edge of one arm, for example coils with any number of turns. The germ stays square-free [i] and its index stays 1 [ii-c].
3. **No coils around the bad point** [i] (Theorem 16.3). An arc that crosses a thin round ring from outside to inside with many turns in the middle contains a square, even if radius and angle are not monotone.
4. **Cutting out** [ii] (Proposition 16.4, Theorem 16.5). Changing a germ in ever smaller discs, without creating squares, does not affect whether the curve has a square, nor the index. A coil can be shortened without creating squares unless the squares through its outer circle follow it all the way around ("resonance"). So germs with coils in non-resonant position reduce to germs of finite length. For these Asano–Ike gives a square [iii].
5. **θ-rectangles** (16.6–16.9). For θ ≠ 90° the number of θ-rectangles on a smooth curve is **even**, not odd; the premise of a parity law for all θ was wrong. The index of the sink exists only in three windows of angles: (43.56°, 61.28°), (84.35°, 95.65°), (118.72°, 136.44°). It is constant inside each. At the ends it does not jump: it stops being defined, because rectangles appear at all scales. So there are no limits for θ → 0° or 180°.
   - In the outer windows the index is odd. So a curve that is C¹ (corners allowed) off one such sink has a θ-rectangle for every θ in [43.66°, 61.25°] [ii-c].
   - Around 90° parity says nothing, on either side. Continuation in θ does not reach the square.
   - For coils in a straight line the index is 0 for every θ [ii].

## What an odd bad point of a square-free curve must look like (Theorem 16.10)

- [ii] Odd index; not flat, not symmetric; not produced by separated insertions into a C¹ curve.
- [i] No infinite monotone arm, no finite arm as in Theorem 8.2, no slow passage through a round ring.
- [iii] Not LR, and not reducible to an LR germ by cutting out. The squares of positive action sit deep: a vertex is reached only after an arc that encloses area ≥ ε/4.

## Audit of Hugelmeyer's Theorem 3

**The gap survives.** Six ways to defend the argument fail. Seven certified logarithmic paths now contradict it, with winding numbers (−1,−1), (1,1), (−1,0) and (0,1). The two areas that the proof calls equal always differ by half the area of the initial square (Lean). The paths with unequal parities show a second gap, in the proof of Lemma 2. Neither the theorem nor the conjecture is refuted. No result here uses that paper.

## Which results need preprints

*Superseded by Part V: the statements marked [iii] in Parts II–IV below and in this part are now [ii-s], except Theorem 6.2 and half of Proposition 14.3.*

The parity results need only published theorems (Cantarella–Denne–McCleary, Illinois J. Math. 2022) and proofs given in the text. A curve with a *single* odd sink needs a lower bound for the action of some square. The published theorem of Greene–Lobb (Annals 2021) has no such bound, and I found no direct proof. So these statements stay [iii].

Asano–Ike 2412.21057 was corrected on 10 December 2026, in the section that is used here. The references are to the corrected version 5.

## Sharpest remaining obstruction after Part IV (see Part V for the present state)

One isolated bad point of odd index whose area cannot be trimmed. Three forms are left:

- **resonant coils**: every way of shortening a coil creates a square, at all small scales;
- **coils that are not round**;
- **arms around the point with oscillating radius** that sweep area without crossing a thin round ring slowly.

I know no square-free germ of any of these kinds. Since no such sink was found, nothing was grafted onto the best pinching polygon, and its record 0.1547 is unchanged (now 0.1504, with a better disc).

# Part III: cutting off a bad point

Part II found square-free coils near bad points and asked for a global argument. Part III asks how many squares can disappear in one isolated bad point.

**A correction first.** Part II named separated square-free coils at one point as the sharpest obstruction. That was wrong. Such curves inscribe squares, by a short argument I had missed (Theorem 13.6).

## Main results

1. **Theorem 9.2 is now verified in Lean**, with all corners and the tip, for every number of turns. No error was found. The Lean theorem is stronger: the coil has no rectangle with side ratio between 3/5 and 5/3.
2. **A local index exists** (Theorem 13.1). Cut a square-free bad point off at a small radius with any arc. The parity of the number of new squares, for each of three types, does not depend on the arc or the radius. An integer W computed on the germ gives this parity. If the curve has no square, the W of all bad points add up to an odd number.
3. **Case 1: a new positive theorem beyond LR** (Corollary 13.5, unconditional). A curve that is C¹ (corners allowed) off finitely many points has a square if each of these points looks like a corner at one arbitrarily small scale, or has a symmetry that exchanges the arms or reflects each of them, or carries an infinite monotone arm. No bound on the concentrated area is needed.
4. **Case 2: square sinks exist** (Theorem 13.8, exact arithmetic). A polygonal logarithmic spiral, with arms at 143°, is square-free and has W = 1. However it is cut off, an odd number of squares appears and collapses into the point.
   - An even number of equal sinks still forces a square.
   - For a single sink, parity, signs and ℤ/4-equivariant degree all fail: on a closed curve the obstruction group is only ℤ/2.
   - Counting squares of positive action fails too, since that number depends on the cap.
   - This sink has finite length, so Asano–Ike gives a square. Non-LR sinks exist as well; those I can build have squares, conditionally on Asano–Ike.
5. **Rectangles near 90°.** Fermat's spiral inscribes a rectangle of every shape except the square (partly computer-assisted). As the angle tends to 90° its rectangles grow and move outwards. The coil of Theorem 9.2 has none for angles between 61.93° and 118.07°. So rectangles do not slip into these points at 90°: either there is a square, or no rectangle with angle near 90° is left on the curve (Proposition 14.3).
6. **Hugelmeyer's spiral conjectures.** Theorems 9.1 and 9.2 refute none of the three versions. The hypothesis that separates them is relation avoidance between *all* pairs of scales on an infinite path. But the proof that the conjecture implies the case of finitely many singular points has a gap: explicit logarithmic paths, certified in interval arithmetic, contradict its last step (Proposition 13.11; Part IV has more). This disproves neither the conjecture nor the theorem.
7. **Pinching with sinks.** In 78 exact enumerations the largest square does not shrink as the cut-off radius goes to 0. A single sink did not help the optimiser: best value 0.160, against 0.155 without a sink. The latter is a new record (before: 0.184, as multiples of the enclosed radius).

## Evidence for Part III

| label | what |
|---|---|
| (a) Lean | the coil theorem and its rectangle version; the excision principle; the counting step for sinks; the exchange of types under symmetry |
| (b) paper proofs | the local index and its independence of the cap; results 3 and the first half of Proposition 14.3; insertion theorem |
| (b′) conditional | squares on curves with sinks (Asano–Ike); the spectral part of Proposition 14.3 (Greene–Lobb) |
| (c) exact or interval arithmetic | the sinks; the paths in 6; the rectangles in 5 for side ratios up to 0.83 and part of the rest; all counts in 7 |
| (d) floating point | the phase diagram of W for smooth spirals |

The obstruction named here originally (an odd point whose concentrated area cannot be excised) is narrowed in Part IV.

# Part II: curves that are not Liouville regular

Liouville regular (LR) curves inscribe squares by recent preprints. Outside this class short arcs may wind so often that they carry a fixed amount of area.

## Main results

1. **Spiral arms have squares (positive theorem beyond LR).** If a Jordan curve contains a monotone spiral arm of infinite length, it inscribes a square. Nothing is assumed about the rest of the curve. This includes every monotone spiral that is not LR.
   A finite version holds: an arm that first loses radius fast, then stays nearly flat for long, and later loses radius again contains a square. *Checked in Lean, with the classical Leray–Schauder theorem as an explicit hypothesis.*
2. **Winding alone does not make squares.** Fermat's spiral ±√(cu)·e^{iu} contains no square, for any number of turns. *Checked in Lean.*
3. **Square-free arcs that are not LR.** Coils with arbitrarily many turns can be inserted into a straight line without creating a square. The arc can fail to be LR at one point, or at every point of a Cantor set. *The coils: Lean. The arcs: proved on paper.*
4. **Consequence.** There are non-LR Jordan curves whose approximants have area concentrating at a point, while all their squares stay large. So looking for squares near the bad points cannot prove the conjecture. A proof must use the whole curve.
5. **Necessary conditions for collapse** (Theorem 10.2). If γ has no square, then along every approximation all squares shrink to points. γ has measure zero and no spiral arm as in 1. *Conditional on Asano–Ike:* γ is not LR, short arcs of diameter d wind at least c/d² times, and squares of action ≥ ε collapse at points where area ≥ ε/2 concentrates.
6. **Conditional positive result.** If the concentrated area stays below ε/2 for a suitable approximation, γ inscribes a square. The constant ε is not explicit.

## Verdict by tier

| tier | positive | negative | open |
|---|---|---|---|
| 1: isolated bad points | monotone spiral arms | square-free non-LR arcs exist | coils in resonant position; a single odd sink (Part IV) |
| 2: measure zero, large bad set | the same, if one such arm occurs | square-free arcs with a Cantor set of bad points | coils that are not separated; curves that are bad everywhere |
| 3: positive measure | all of them (Lebesgue density, known) | – | – |

## Evidence

- **(a) Lean** (`formal/NonLiouville.lean`, no `sorry`, standard axioms): results 1 and 2, and "all squares shrink to points" from 5.
- **(b) Paper proofs, not formalised:** the arcs in 3, result 4, the winding criterion (Theorem 7.3), the unconditional rest of 5.
- **(b′) Conditional on preprints I did not verify:** the marked parts of 5, and 6.
- **(c) Exact computation** (`code/non_liouville_lab`): all squares of every stage of seven families. The largest square never decays (0.42–0.57 × diameter in the five families with spirals or coils). For these five the *limit curves* have certified squares. Near the bad points the small squares gain action with depth.
- **(d) Diagnostics only:** the high-precision search that found no square on the coils of result 3 (its control run did find the expected ones).

A caution from the computation: polygonal models of smooth coils can have thousands of small squares that the smooth coil does not have.

The obstruction named here originally (separated square-free coils at one point) is resolved in Part III.

# Part I: one-scale criteria, certificates, pinching

## Starting point

The intermediate targets in the project brief had already been claimed when this work started, mostly in 2026 preprints
that I read but did not verify independently:

| target | claimed in |
|---|---|
| rectifiable and locally monotone curves | Asano–Ike, arXiv 2412.21057 |
| finite p-variation, p < 2 | Li–Pan 2609.04918; Asano–Ike 2609.11598 |
| all quasicircles | Asano–Ike 2609.11598 |
| two Lipschitz graphs, constant < 1+√2 | Greene–Lobb 2407.07798 |
| C⁰-tubes around smooth curves | Matschke 1001.0186; Chambers 2203.02613 |

What is left is the curves that are not "Liouville regular", so the work aims there.

## Results, by strength of evidence

**(a) Checked by Lean 4** (`formal/`, no `sorry`, standard axioms only)
- Squares that do not shrink survive uniform limits; hence Toeplitz follows if every Jordan curve has approximants with non-collapsing squares.
- The geometry behind the constants √2 and 3 of Theorem A.
- Squares around a disc of radius r have side ≥ √2·r, or ≥ 2r if the centre is on an edge.
- Theorem B, with Brouwer's theorem as an explicit hypothesis (it is not in Mathlib).

**(b) Proved on paper, not formalised**
- **Theorem A.** If at one scale ε ≤ 1/2 every arc γ[t,t+ε] has diameter ≤ √2 × its chord, γ inscribes a square of explicitly bounded size. Nothing is assumed below scale ε. This sharpens a criterion of Matschke.
- **Gap theorem.** A finite check on one polygon forces a square in every closed curve of an explicit C⁰-tube.
- **Theorem B and corollary.** A transversal square survives perturbations up to an explicit radius. So a construction whose later steps are smaller than that radius cannot produce a counterexample.
- **Theorem C, conditional on Greene–Lobb.** A curve of area A and diameter 2R inscribes a square if A > πR²/2 + 2Λ. Here Λ measures signed area concentrating at points; Λ = 0 characterises Liouville regular curves.

**(c) Certified by exact arithmetic** (`code/verify_certificate.py`, Python standard library only)
- Every Jordan curve within 0.00486·diam of a 768-edge Koch snowflake has a square of side ≥ 0.4078·diam. Three more snowflake tubes are certified.
- Two double spirals that are not Liouville regular have squares of side ≥ 0.598 and ≥ 0.916.
- A 42-vertex polygon encloses a unit disc, and its largest inscribed square has side 0.18404 (Part III: 0.1547).

**(d) Open or numerical only**
- The conjecture itself.
- Whether the largest square can be arbitrarily small relative to the inradius. The search kept improving with more vertices, but I could not prove it. In the shape found, shrinking the squares to zero also pinches the curve to a point, so its limit is not a Jordan curve.

Novelty: Theorem A refines Matschke, the certificates make standard degree arguments effective, and Theorem C builds on
Greene–Lobb. I did not do an exhaustive novelty search. None of this has been refereed.

## Reproduce

```sh
cd code/square_finder && cargo test --release && cargo build --release
cd ../curve_lab && python3 validate.py && python3 run_lab.py 4
python3 ../verify_certificate.py data/certs/*.json     # about 35 s
python3 figures.py                                     # needs matplotlib and numpy
cd ../non_liouville_lab                                # Part II; see its README
python3 run.py && python3 certify.py && python3 ../verify_certificate.py data/certs/*.json
python3 pinch_spirals.py && python3 coil_scan.py && python3 squarefree_coil.py && python3 figures.py   # needs mpmath
cd ../square_sink_lab                                  # Part III; see its README
python3 verify_coil.py && python3 local_index.py && python3 sinks.py && python3 hugelmeyer_path.py && python3 fermat_rectangles.py
python3 phase_diagram.py && python3 pinch_sink.py && python3 figures.py
cd ../theta_index_lab                                  # Part IV; see its README
python3 spectrum.py && python3 theta_index.py && python3 coil_sink.py && python3 hugelmeyer_paths.py && python3 figures.py
cd ../../formal && lake exe cache get && lake build
```

`turning.py` and `make_certs.py` regenerate the turning table and the certificates. `collect_pinch.sh` repeats the pinching search
(about 15 min; annealing stops on a time budget, so results vary between machines).
