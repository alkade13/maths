# Third referee report on Part VII: the repairs, piecewise smooth shapes, the ball certificate, two experiments, `RoughShapes.lean`

- **Date:** 24 December 2026
- **Referee:** an AI with a clean context. I wrote none of this and none of the earlier reports. **Not a human specialist, and no substitute for one.**
- **Reviewed:** commit `000496a4c8af67cc6411bea1788651bedfb8728f` (branch `claude/determined-allen-yg0zgb`). sha256: `paper/manuscript.tex` `b73b5789…fc52`, `exp3_peaks.py` `7d45bb05…f024`, `RoughShapes.lean` `ddbd8706…7d6c`. Line numbers refer to this commit.
- **Severity.** *FALSE*: the printed sentence is wrong. *GAP*: a specialist would not accept the step. *MINOR*: one sentence repairs it.

## Verdicts

| item | verdict |
|---|---|
| 1. Corollary `cor:fractal` (3), statement and proof | **PASS WITH MINOR REPAIRS** (C4) |
| 1. Theorem `thm:rigid` (1)–(3), as used there | **PASS WITH MINOR REPAIRS** (C4, C5) |
| 2. `thm:lip`, Step 0; `thm:peaks`, new sentences | **PASS** |
| 3. B1–B5, m1–m11 in `manuscript.tex` | **PASS WITH MINOR REPAIRS** (C6, C9, C10, C11) |
| 3. The same in `SUMMARY.md`, `HANDOFF.md` | **FALSE** in two places (C1, C2) |
| 3. `RESEARCH_LOG.md` 51–59 | **PASS WITH MINOR REPAIRS** (C2, C8) |
| 4. `exp3_peaks.py` as a certificate, label [ii-c] | **PASS**; the text around it needs two sentences (C7) |
| 5. Experiments: "Constant speed", "Fourfold and fractal shapes" | **PASS WITH MINOR REPAIRS** (C8) |
| 6. `RoughShapes.lean` against the text | **PASS WITH MINOR REPAIRS** (C12) |
| 6. `sec:lean`, sentence on the audit of the definitions | **FALSE** (C3) |

I found no GAP and could not break any theorem.

## Findings that need action

**C1 (FALSE). `paper/SUMMARY.md` line 44, row (O2).** Under "closed in Part VII" it says "constant speed through a ring of homothetic C² turns; homothetic packets of Lipschitz fourfold shape". Circles are homothetic, C² and Lipschitz. A round ring with wN < 2R has no squares, and dense round packets are open. So the entry contradicts Tables `tab:road` and `tab:seven`. This is B5, repaired in the paper but not here. The column "open" also omits round turns and the step from γ_n to γ (B1).
*Repair:* add "that are not round" to both entries. Under "open" add "round turns: dense packets, thin rings with wN < 2R and their exits; whether γ itself has arcs near the layers".

**C2 (FALSE, overclaims). `SUMMARY.md` line 27, `HANDOFF.md` lines 22 and 30.**
- SUMMARY, result 4: "An arm can leave **such** a thin ring without creating a square". "Such" refers to result 3, wN ≤ (2−ε)R. `cor:notrap` proves this for wN ≤ R/4. This is B4, repaired in Table `tab:seven` only. *Repair:* "if wN ≤ R/4". Say it also in HANDOFF line 30 ("The exit trap does not exist") and in Section 53 of the log.
- HANDOFF, item 3: "Constant speed is settled except for thin rings of parallel turns … and for round turns". Theorem `thm:nonround` and `cor:homothetic` need C² shapes and thin rings. For turns with corners or cusps nothing is proved at constant speed. *Repair:* "for C² shapes in thin rings, constant speed is settled except …".

**C3 (FALSE). `sec:lean`, line 1995:** "The folder `reviews` contains an audit of **all** definitions that occur in the Lean statements." The audit covers 23 modules at commit `d1d0efd`. `RoughShapes.lean` came later, and `Peak`, `Valley`, `Climbers` are not in it.
*Repair:* "of all definitions … in the files before `RoughShapes.lean`". The definitions of that file are compared with the text in item 6 below; one may cite this.

**C4 (MINOR). Proof of `cor:fractal` (3), "By `eq:packet` the assumption of Theorem `thm:rigid` (3) holds".** True, but say why: take U = {θ ∈ J, g(θ) < |z| < (1+τ)g(θ)}, which is connected. An arc that winds twice in the h-neighbourhood of r = λg(θ) contains, between its last passage of θ₁ and its next passage of θ₂, an arc along the piece over [θ₁,θ₂]. In `thm:rigid` (3) write "U a **connected** open set"; (2) is stated for connected sets only.

**C5 (MINOR). Labels around `thm:rigid`.** (3) uses (1), so by the definition of the labels (3) is [ii-c]. The new corollary says so. But Table `tab:road` (lines 1539, 1547) and Theorem `thm:endgame` (3) (line 1567) give [ii] for the same statement.
*Better repair:* no program is needed. With ψ_k the direction at the k-th vertex, the determinant is **exactly** 2|d|²[sin(ψ₀+ψ₂−ψ₁−ψ₃) + sin(ψ₀−ψ₂) sin(ψ₁−ψ₃)]. This is the identity already used in Step 0 of `thm:lip`. Taylor's formula for ψ ∈ C² gives (1) in two lines, with the error o(|d|⁴) that the polynomial identity in `dense_strands.py` does not show by itself. Then `thm:rigid` and `cor:fractal` (3) are [ii].

**C6 (MINOR). Line 1902:** "a sharp peak and a sharp valley **at the same scale** give a stable square". The theorem needs both in *one* blow-up h, that is, at the same place *and* scale. The old text said "place", the new one says "scale"; both words are needed (as in SUMMARY, result 10).

**C7 (MINOR). Proof of `cor:fractal` (2), line 1898.** The program does not compute a floor or a base. It certifies (i) h(p) < A; (ii) on each side of p a point q with h(q) > A+d, and h > A between distance f and q; (iii) h > −d for |s| ≤ w/2; and 2f < w. This is written only in the docstring. Print it, with the two facts that are used by hand: h < 0 off 0, and h(4ⁿs) = 2^{nβ}h(s) → −∞. Without the second one the end points of the peak need not exist.

**C8 (MINOR). Experiments, wording.**
- Line 1923, "for N = 8, …, 256": seven values were tested (8, 12, 16, 32, 64, 128, 256). "For fixed N some values λ > 2 give no square": certified for N = 8, 16, 32; for other N only in floating point (`map`). Say so.
- Line 1924, "all 80 tested cases": give the parameters (δ = 0.02, 0.1, 0.4; λ = 0.1 and 0.5, for δ = 0.02 only 0.5). "Small ones for K ≤ 5" is true for all ten families; for K = 6, 7, 8 they were found in 23 of 30 cases. The squares are certified; one may say so.
- m7 is repaired in this list, but "prescribed actions" is still in Remark `rem:lituus` (line 1614), the lab README and Section 56 of the log. For α = ½ the log says |action − target| < R.

**C9 (MINOR). Tables.** (a) `tab:seven` has no row for "does γ itself have arcs near the layers of γ_n?"; Section 58 of the log has one. (b) Theorems `thm:lip`, `thm:peaks` and `cor:fractal` need a packet of fixed relative thickness τ. A *thin* ring (w/R → 0) of homothetic turns whose shape is not C² is in no row of `tab:seven`; the row in `tab:road` names only the shape. Add it as open.

**C10 (MINOR). Line 1834:** "This says how many windings of γ there are". Proposition `prop:tight` (2) gives a lower bound only: γ crosses a segment at least as often as γ_n. Write "This bounds the number of windings of γ from below".

**C11 (MINOR, rest of m11).** Section 18 now defines a "C² family" by a direction field in C² (g ∈ C³). Table `tab:seven`, line 1942, uses "other C² families of turns" for Theorem `thm:nonround`, where F ∈ C² is enough. Write "families F = const with F ∈ C²".

**C12 (MINOR). "For turns that are graphs: [i]".** In Lean the turns are functions q_k on the *whole* line with |q_k − H − c_k| ≤ ε at *every* angle, and the statement does not say where the vertices are. So it covers closed curves and complete graphs. It does not by itself cover one or two turns of a spiral, even if they are graphs. Write "for four complete graphs r = e^{q(θ)}, θ ∈ ℝ, for example closed curves", or add to the Lean statement that t_k is near s_n + kπ/2 (the proof gives it). In Table `tab:statusb`, line 147, add "Brouwer in dimension 5 (hypothesis)", as in the other rows.

## What I checked, by item

**1.** *`thm:rigid`.* (1): the exact identity in C5 agrees with 5000 random determinants to rounding, and its expansion with random C² fields. (2): u = e^{2iψ}, u_zz = 2iu(ψ_zz + 2iψ_z²); the extension to two variables, the factorisation and the continuity argument are right, also if one L_i is constant. (3): fix z and d first, then a, then η; a generic d puts the vertices on different leaves. Right.
*Corollary.* For ψ = θ + π/2 − P, P = arctan H′, I get ψ_zz + 2iψ_z² = r⁻²e^{−2iθ}[P″/4 + (i/2)P′(1−P′)]. So P′ ≡ 0 or P′ ≡ 1 on each interval: H′ constant or H′ = tan(θ−θ₀). This confirms the classification without the point p. The field is C² since g ∈ C³ there. The scaling argument for p = 0 is right (real multiples). H′ is bounded on each of finitely many intervals and H is continuous, so H is Lipschitz on the circle. [ii-c] is right as long as (1) rests on the program.
*Attack:* for a corner, cusps of both signs and a smooth shape, about a third of 400 random starts gave squares that survive a change of the four levels, for level ranges 10⁻¹, 10⁻², 10⁻³. The circle gave none, the polygon r = 1/cos θ only near its corners.
**2.** The choice of w through τ and ψ₀, Fubini for x_j, L¹ convergence for all four directions, the midpoint argument and the continuous representative are right. ("All small t" should be "almost all".) ω_n → 0 follows as printed.
**3.** B1: resolved in `sec:open`, after `prop:blocks` and `prop:tight`, in SUMMARY (result 10), HANDOFF and log; see C1, C9. B2: resolved. B3: resolved, |sin 2θ|^{1/2} is treated correctly. B4: resolved in the table, not in SUMMARY (C2). B5: resolved in the tables, not in SUMMARY (C1). m1–m6, m8–m10: resolved. m7, m11: see C8, C11. The abstract is right.
**4.** The run passes in 0.6 s. (i)–(iii) imply the corollary: the first point after p at level A+d and the last point before it at level A lie within f on each side, so floor < 2f < w < base, and roof = 0. Both tails, the cells (closed, rational ends, bisected exactly) and the wide balls (sin² in [0,1]) are enclosed correctly. Floats occur in the choice of A, which is then certified, and in the order of two end points; a wrong order cannot make a false test pass. My own certificate (mpmath intervals, other truncation and subdivision) confirms both cases. Margins: f = 0.020 and w = 0.25 still pass for β = 0.6, w = 0.31 for β = 0.8. The log `r7/run/peaks.txt` is from the old program.
**5.** I reran `exp2_ring`, `exp2_phase free` (N = 8, 12, 16 on both ranges), `gaps`, `squares`, `exp2_exit free`, `exits`, `exp2_fourfold small`, `exp3_fractal fixed`, `small`. All agree with the logs. I read `exp2_free.py` and found no error: outward bounds, all integer vectors, rejection only on certified signs. "Proves" is justified.
**6.** `Climbers`, `Peak`, `Valley` (levels, floor, roof, base, top), `alt4`, `polar`, `BrouwerBox`, `IsSquare4` (non-degenerate, counterclockwise) say what the paper says. The order of quantifiers is right: the levels c_k and ε do not depend on the curves. `rough_shape` allows negative r_n, ω_n, which is more general. `rough_example` satisfies the hypotheses of `rough_shape_extrema`. `four_climbers` gives existence, not the degree; this is enough there.

## Not checked

I did not compile Lean or look at the axioms, and I read the Lean proofs only in passing. I did not rerun `exp2_phase map` and `free 32`, `exp2_exit fermat`, `corridor`, `exp2_fourfold tiny`, `centred`, `shape`, `exp3_fractal closed`, `many`, and Experiments 1, 4, 5 (logs read only). I read `exp2_lemma.py` only quickly. Steps 1–3 of `thm:lip` and the degree argument of `thm:peaks` I followed but did not test again. I did not referee the proof of `thm:strip`, Sections 1–17, or the preprints. The squares in my attack under 1 are floating point. Scratch scripts, not in the repository: `r7/referee4/det.py`, `cusp.py`, `cert2.py`, `margin.py`.

## Follow-up at cab43f6

I checked the repairs of C1–C12 at commit `cab43f6`. Line numbers refer to it.

- **C1: resolved** in the (O2) row of SUMMARY. The heading of result 5 has a related error, see R2.
- **C2: resolved** (SUMMARY result 4, HANDOFF lines 22 and 30, log 53).
- **C3: resolved.**
- **C4: resolved.** Read θ in "last passage of the ray θ = θ₁" as the *continuous* angle along the arc. For the ray itself, the last passage can come after the last θ₂.
- **C5: resolved in the paper**, SUMMARY and log; one sentence is left, see R1. `eq:detexact` is right, with factor and sign, for the unknowns (Re m, Im m, Re ζ, Im ζ) and the vertices z + m + iᵏd(1+ζ). I expanded the determinant by hand into six 2×2 products and compared by computer algebra (difference 0), and tested 5000 random cases (error 3·10⁻¹⁵). The orders are right: for ψ ∈ C² all three differences have error o(|d|²), because the even terms cancel in ψ₀−ψ₂ and ψ₁−ψ₃. Replacing the sines costs O(|d|⁴) in the bracket. The total error is o(|d|⁴). A numerical test with ψ ∈ C² but not C³ agrees. So [ii] is right for `thm:rigid`, `cor:fractal` (3), `thm:endgame` (3) and in all tables.
- **C6: resolved.**
- **C7: resolved.** (i)–(iii) agree with the program, and they give floor < 2f and base > b. The height δ is not printed: add δ = 1.8 for β = 0.6 and δ = 1.5 for β = 0.8. In (2) write "a *positive* multiple", as in (1).
- **C8: resolved.** The counts 7, 80 and 23 of 30 are right.
- **C9: resolved in the paper**, not in the log, see R4.
- **C10: resolved.**
- **C11: resolved in the paper**, not in SUMMARY, see R3.
- **C12: resolved in the paper**, SUMMARY and log. "Complete graphs", "at every angle" and "the turns of a spiral are not of this form" agree with the Lean statement. The docstrings in `RoughShapes.lean` (lines 28 and 401) still say "turns that are graphs".

**Still open or new. None of this touches a theorem or a proof.**

- **R1 (FALSE, rest of C5).** `code/round6_lab/README.md` line 30: "The first line of `dense_strands.py` is part of the proof of Theorem 18.10." It no longer is. *Repair:* "is a check of Theorem 18.10(1)".
- **R2 (FALSE, new; I missed it in the first report).** SUMMARY result 5, heading: "All other rings with homothetic turns are closed [i]". `cor:homothetic` needs a shape of class C² and a thin ring. The text below it says C², but the heading contradicts the new open case "thin rings of homothetic turns whose shape is not C²". *Repair:* "All other thin rings with homothetic C² turns are closed". In log 53, "Non-round homothetic turns" needs "C²" too.
- **R3 (MINOR, rest of C11).** SUMMARY line 80 (Part VI) lists "dense turns of any non-round C² shape" as closed. `thm:rigid` needs a direction field of class C², that is g ∈ C³. For g only C² and without fourfold symmetry I see no theorem in the paper that covers this. *Repair:* "dense turns that converge to a C² family that is not round". Log 49 has the same words.
- **R4 (MINOR, rest of C9).** Log 58, "Status of every open case", lacks two open rows of Table `tab:seven`: homothetic packets of other rough shapes, and thin rings of homothetic turns whose shape is not C².
- **R5 (MINOR, new).** HANDOFF, item 4: "Homothetic packets of Lipschitz fourfold shape are round". Add "in a square-free curve".

I ran `rigid_det.py` (all PASS, 1 s) and compiled a copy of the paper: no undefined references. The repository PDF contains the new text. I did not compile Lean; no Lean file changed. What the first report lists under "Not checked" is still not checked.
