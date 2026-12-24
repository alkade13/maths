# Round 9, referee R: statements and definitions of four Lean files

Object: `formal/OuterExit.lean`, `formal/SlowGrowth.lean` (first table), `formal/RingArea.lean`, `formal/AllShapesArcs.lean` (second table), compared with `paper/manuscript.tex`, 24 December. Independent check in a clean context; I wrote none of it. I audited statements, definitions, examples and docstrings. The proofs are the kernel's business; I read them only where a hypothesis looked superfluous.

**No FATAL item. No Lean statement is false or empty, and no definition uses a junk value in a way that matters.** One theorem has a hypothesis that the paper does not have:

- **R1.** `corridor` and `corridor_annulus` assume `hne` (not all m_k equal or not all σ_k equal). `thm:cx-corridor` does not assume this, and the header does not say so. The hypothesis is superfluous: I compiled the theorem without it.

The other gaps are wording. The four claimed improvements are correct; two of them are only cosmetic (R2, R3).

## 1. `OuterExit.lean` and `SlowGrowth.lean`

| Item | Verdict | Remark |
|---|---|---|
| `xi`, `half`, `ga`, `ba`, `beta`, `clamp` | PASS | same sign of the imaginary part, same β_κ. `clamp` is ξ·min(1, κ/\|ξ\|), also at ξ = 0. The denominator M is positive wherever `xi` is used |
| `IsLevel` | PASS | continuous argument on the set, path ≠ 0 |
| `SqC` | PASS | counter-clockwise, B ≠ A; m + i^k v is in this order (`sqC_of_center`) |
| `lem:cx-square` (1): `square_of_moduli` | PASS | needs only x₁+x₃ > 0 and \|ξ\| < 1; positivity of all four moduli is a conclusion. The square is a point iff ξ = 0 |
| `lem:cx-square` (2): `delta_sign` | PASS | both signs as "iff", so the case 0 is included; also for rξ, r > 0, which the proofs need |
| `lem:cx-square` (3), (4): `abs_ba_le`, `beta_lt_pi`, `norm_xi_le`, `ratio_bound` | PASS | |
| `ZSet`, `flag`, `four_paths` (`lem:cx-four`) | PASS | ν_k = 2π n_k; (i) strict, (ii), (iii) with both alternatives; the levels of four equal points are in the conclusion. Reversed parameter intervals are allowed |
| `first_return` (`prop:cx-return`) | PASS | weaker hypotheses than in the text: no monotonicity, no T ≥ 7π, θ ≥ ℓ in place of θ > ℓ. (V_κ) has both cases {j,k} = {1,3} |
| last statement of `prop:cx-return`: `xi_le_of_annulus` | PASS | |
| `packet_closed` | PASS | ϖ is any odd multiple of π |
| `ExitArc`, `packet`, `fermat_outer`, `fermat_inner`, `…_jordan` (`thm:cx-fermat`) | PASS | T ≥ 15π/2; ≤ and < as in the text; vertices on A₊ ∪ E ∪ A₋; no hypothesis on ϖ appears |
| `corridor`, `corridor_annulus` (`thm:cx-corridor`) | GAP | R1. Everything else agrees: (a), (b), (c), "strictly between", b_k of the clamped ξ |
| Witnesses of `OuterExit` | PASS | all hypotheses are proved for an explicit Jordan curve with five turns; the squares are not points. In the examples ϖ = +π and all σ_k = + |
| `one_sign`, `one_sign'` (`lem:tr-sign`) | PASS | only (i) and E ≠ 0. I derived the literal form of (2), for any s₀ and s in [0,1], from `one_sign'` |
| `Increasing` (`def:tr-mon`), `Fm` | PASS | ω ≥ 0 is a separate hypothesis. `sSup` is a maximum for u ≥ α (`F_attained`); it is 0 for u < α, and no theorem uses such u in an essential way |
| `growth` (`lem:tr-growth`) | PASS, wording R2 | |
| `La`, `Lb`, `Lw`, `ls`, `ll`, `Zp` (`eq:tr-L`) | PASS | W = L₁+L₂+ω and l+l' checked in Lean |
| `slow_growth` (`thm:tr-A`) | PASS, wording R2 | (a), (b), (c), (1), (2), (3) agree. "Not before the last time with level u_s" is written as "θ > u_s after z₀"; this is equivalent |
| `Packet`, `Hc`, `packet_slow` (`cor:tr-packet`) | PASS | see section 2, claim 2 |
| `few_turns` (counting in `lem:tr-few`), `jordan_packet` (`cor:tr-J1` (1)) | PASS | n depends on γ and X only, but is not identified with n(γ, √(2X)); the header says so |
| `jordan_packet_uniform` | PASS | correct, honest about possible emptiness |
| Witnesses of `SlowGrowth` | PASS, wording R4 | hypotheses are proved, Z is shown to be non-empty |
| Headers and docstrings | GAP (wording) | R1, R2, R4 |

## 2. The claimed improvements

**Claim 1, offset ϖ in `thm:cx-fermat`: correct, and a real simplification.** `fermat_outer` and `fermat_inner` have no hypothesis on ϖ. The paper can delete the paragraph "ϖ = ±π" in (1) and the inversion z ↦ 1/z in (2). Proposed text:

> On A₋ we have W = ϖ with a constant odd multiple ϖ of π. We may assume ϖ ≤ 5π: otherwise replace Λ(t) by −Λ(1−t), which runs through the same three pieces for −E, starts at the same level and has the offset −ϖ; a square on it gives one on Λ. So Λ ends with a level u_in + ϖ < ℓ = u_in + 7π, and |ϖ| ≥ π.

In "The first return" replace "|W(s₁)| = π" by "|W(s₁)| ≥ π" and "u_in ± π" by "u_in + ϖ". The fact ϖ = ±π is still true, but Lean does not prove it.

**Claim 2, no ln C in `cor:tr-packet`: correct, and the direction is right.** As C ≥ 1, H_Lean = C(1+t̄) ≤ C(1+ln C+t̄) = H_paper. The hypothesis N ≥ 2·10⁵(K+1)CH is weaker for the smaller H, and the conclusion N/(220H) is stronger. I derived the paper's corollary, with ln C, from `packet_slow` in Lean. The paper can state H = C(1+t̄) in `cor:tr-packet` and in `cor:tr-J1` (1). In the proof replace the sentence on the product of S_{j+1}/S_j by:

> The sum of the J−2 numbers S_{j+1}−S_j, 2 ≤ j ≤ J−1, is S_J − S_2 ≤ (C−1)Ap. So there is j ∈ [2, J−1] with S_{j+1}−S_j ≤ (C−1)Ap/(J−2) ≤ Ap/400, since J ≥ 400C.

The rest uses only H ≥ 1, H ≥ C and H ≥ Ct̄. The same change works on paper for `cor:tr-packetin` with H = C(1+Np/b): there J ≥ 400QC, so the difference is ≤ Ap/(400Q) ≤ Ap/(390Q). That corollary is not in Lean.

**Claim 3, l' > 0 and L₂ ≥ L₁: true, but not a gain in generality.**
- l' > 0 is *implied* by the other hypotheses. If L₁ > 0, B ≥ A and η ≤ 1/2, then 3β+2ω ≤ L₂−L₁ ≤ L₁/2, so 2πB ≥ 2πA ≥ 7β+5ω > 2β+ω. (Checked in Lean.) This covers `thm:tr-A`, `cor:tr-ring` and `thm:tr-in`. The paper can write after (eq:tr-L): "We assume L₁ > 0. If η ≤ 1/2, as in all results below, l' > 0 follows."
- L₂ ≥ L₁ in `lem:tr-growth` is replaced by L₂ ≥ 0, not dropped. The paper can write "L₁ > 0, L₂ ≥ 0". For the pattern L₂ > L₁ always holds, as B ≥ A.

**Claim 4, `lem:tr-sign` without degree: correct.** `one_sign'` and `one_sign` use `four_paths` only, on a part of Λ₀, with (ii) empty because E ≠ 0. The paper can give this proof:

> If (1) is false, there are s, s' such that E < 0 at all points of Z over s and E > 0 at all points of Z over s'. Then Lemma `lem:cx-four`, for the part of Λ₀ between s and s', gives a point of Z with E = 0. (2) follows from (1), since Z has points over every s₀.

For the last clause: the lemma gives a contradiction also if Z has no point over s₀. `four_paths` itself still needs Brouwer's theorem in dimension 4, so the claim is "no further degree theory", not "no topology".

## 3. `RingArea.lean` and `AllShapesArcs.lean`

| Item | Verdict | Remark |
|---|---|---|
| `H`, `dH`, `rho`, `tau`, `Gam`, `arm` (`eq:freearm`) | PASS | the same formulas; `hasDerivAt_Gam` proves that ρ is the radius of curvature |
| `Adm` | PASS | N ≥ 1 real, p > 0, pN ≤ 1/100, pN² ≤ 2/5 |
| `NonRoundFree` (`prop:nonroundfree`) | PASS | exactly the proposition: injective, depth in [0, 1/100] along the normals of Γ, no non-degenerate square of any size, in either orientation (`SquareFree.clockwise`). "There are such arms for every N" is proved (`adm_pitch`) |
| Docstring of `NonRoundFree`, header | PASS | they say plainly that the absence of squares is a certified computation outside Lean. `nonRoundFree_iff` shows that only this part is assumed. Only arcs of 23/100 turns are proved in Lean |
| `Adm.area`, `Adm.area_sharp`, `Adm.area_text` | PASS | 3.095 N ≤ S ≤ 3.133 N is consistent with 2.955 N ≤ S ≤ 3.133 N and stronger: 0.9852π = 3.09510, 0.997π = 3.13217 |
| `signedArea`, `closedArea`, `Adm.winding` | PASS | S = ½∫P×P'; the closing chord contributes 0; winding number N for \|z\| < 0.97. That the winding function is ≥ 0 everywhere is not proved; the header says so |
| `scaling`, `scaled_free`, `area_at_small_scales` (`prop:ringarea`) | PASS | N, p, ball, area ≥ a, both width bounds and the gap ratio as in the text |
| Header, "2.82 could be replaced by 2.95" | GAP (small) | R5: true for the area, but the bound 1.13 R³/a then fails |
| `IsSim` | PASS | all similarities, with reflections; the factor is not 0 |
| `WindsTwice` | PASS | angle change ≥ 4π, points at distance < h from r = λg(θ), radius > 0 |
| `Packet` (`eq:packet`) | PASS, wording R6 | order of quantifiers and "infinitely many n" (`∃ᶠ n in atTop`) as in the text. The path need not be injective; for Jordan curves this is equivalent, see section 4 |
| `Propagation` (`lem:propag`) | PASS, wording R6 | a true consequence of the lemma, and formally weaker |
| `arc_function`, `RobustSquare.arcs` | PASS | the paths may run back and may meet each other; levels in (0, τ) |
| `packet_square`, `packet_steep` | PASS | for arbitrary sets X. `packet_leaves` proves `Packet` for a genuine set, also for irrational λ |
| `no_fractal_packet` | PASS | from Brouwer only, without `Propagation` |
| `allcont` (`thm:allcont`) | PASS | hypotheses and conclusion as in the paper, plus `BrouwerBox 4` and `Propagation` |
| Lean entries in the paper | GAP (outdated) | R7 |

## 4. Is `Propagation` stronger than `lem:propag`?

No. There are two differences, and I checked both by hand, not in Lean.

*Conclusion side.* The hypothesis "log g is monotone plus linear on [u, v]" is a special case of bounded variation. So this part is weaker than the lemma.

*Hypothesis side.* A weaker `Packet` would make `Propagation` stronger. `Packet` asks for a path in S_n(γ), not for an arc. The danger is a path that runs twice around a curve that winds only once. This cannot happen for a Jordan curve:
1. Given Λ and h, add a second number λ' to Λ if necessary, and make h so small that the neighbourhoods of the curves r = λg, λ ∈ Λ, are disjoint and do not contain 0.
2. For infinitely many n there are paths for all λ. The path for λ omits the points of the path for another number. So its image is a proper connected compact subset of the Jordan curve, that is, an arc α.
3. On α there is a continuous argument, and it differs from φ along the path by a constant. So the subarc of α between the ends of the path is injective, lies in the same neighbourhood and turns by at least 4π.

Hence `Packet` for γ implies `eq:packet`, and `Propagation` follows from `lem:propag`.

**Can `thm:allcont` say "Lean, from Brouwer and the propagation lemma"?** Yes, in these words. The status of the theorem stays [II], because `lem:propag` and `thm:allshapes` are proved on paper only. For g = exp(Σ2⁻ⁿ|sin 3ⁿθ|^{1/2}) no paper-only input is left: `no_fractal_packet` needs only Brouwer.

## 5. Corrections

**R1 (`corridor`, `corridor_annulus`).** Delete the hypothesis `hne`, and in the docstring the words "not all `m k` equal or not all `σ k` equal". In the last case of the proof replace everything after `exfalso` by

```lean
    have h10 : t 1 = t 0 := inj (sub 1 (ht.1 1)) (sub 0 (ht.1 0)) (eq 1).1
    have l1 := (eq 1).2
    simp only [nk 1 (by decide), h10] at l1
    nlinarith [mk 1 (by decide)]
```

This is the paper's argument (compare the vertices 0 and 1). `corridor` without `hne` compiles, with the usual three axioms; the change in `corridor_annulus` was not compiled. In `corridor_annulus` delete `hne` and its use, and in the example the argument `⟨1, by decide, 2, by decide, Or.inl (by decide)⟩`. If the hypothesis is kept, the header must list it under "Differences from the text".

**R2 (`SlowGrowth.lean`, header and docstring of `slow_growth`).** Replace "The hypothesis `l' > 0` in `thm:tr-A` and `L₂ ≥ L₁` in `lem:tr-growth` are not needed" by "The hypothesis `l' > 0` of the text follows from the others (`B ≥ A`, `L₁ > 0`, `η ≤ 1/40`). In `lem:tr-growth` `L₂ ≥ 0` is enough in place of `L₂ ≥ L₁`."

**R3 (paper).** The changes of section 2 are optional. The present text is correct. In `prop:cx-return` the condition T ≥ 7π can also be deleted: ℓ ∈ (λ+6π+β_κ, λ+T] is enough.

**R4 (`SlowGrowth.lean`, header, "Witnesses").** Add: "All witnesses have `ω = 0` (`K = 0`)." A witness with K = 1 is cheap: the same arc is `2π`-increasing (checked in Lean).

**R5 (`RingArea.lean`, header).** Replace "so `2.82` could be replaced by `2.95`" by "so `2.82` could be replaced by `2.95`, if `1.13 R³/a` is replaced by `1.16 R³/a`". Reason: 3.095/1.0232² = 2.956, but 0.4·2.95/1.0232 = 1.1533 > 1.13.

**R6 (`AllShapesArcs.lean`, docstrings of `Packet` and `Propagation`).** The header says that non-injective paths make "the results stronger". For `Propagation` they make the *hypothesis* formally stronger, so the reason why it still follows from the lemma must be given. Add to the docstring of `Propagation`: "For a Jordan curve `Packet` implies `eq:packet` with injective arcs: for two different `lam` and small `h` each path omits a point of the curve, so it runs in an arc, and the part of this arc between its ends turns by at least `4π`. So this statement follows from the lemma of the manuscript."

**R7 (paper).**
- Status table, row `thm:allcont`: "Steps 1 to 5 and the passage to arcs of γ are [I] (Brouwer in dimension 4); Lemma `lem:propag` and Theorem `thm:allshapes` are [II]".
- Item `AllShapes.lean` in the list of Lean files: end the last sentence after "g is not constant", and add an item "`AllShapesArcs.lean`: the passage to arcs, and Theorem `thm:allcont` from Brouwer's theorem and Lemma `lem:propag` (`allcont`). For the shape exp(Σ2⁻ⁿ|sin 3ⁿθ|^{1/2}) the lemma is not needed (`no_fractal_packet`)."
- Add an item "`RingArea.lean`: Proposition `prop:ringarea` except the sign of the winding function outside B(0, 0.97); the absence of squares is a hypothesis (`NonRoundFree`), as Proposition `prop:nonroundfree` is a certified computation." The label [IIc] of `prop:ringarea` stays.
- Optional: 3.095 N in place of 2.955 N.

## 6. What was checked, and how

Lean, in the built clone (the four files are identical to those in the repository): R1; the paper's `cor:tr-packet` from `packet_slow`; l' > 0; the formulas for W and l+l'; the literal form of `lem:tr-sign` (2); a witness with K = 1. `#print axioms` for the main theorems gives only `propext`, `Classical.choice`, `Quot.sound`. The test files are outside the repository.

Not checked:
- the proofs in Lean beyond compilation, and the certified computation for `prop:nonroundfree`;
- the proofs of `lem:propag` and `thm:allshapes`; I used only their statements;
- the argument of section 4 in Lean, and "monotone plus linear implies bounded variation" in Lean (classical; the Mathlib module is not built in the clone);
- `BrouwerBox` beyond its statement, which is the classical theorem;
- `AllShapes.lean`; I used only its definitions `Steep` and `RobustSquare`;
- auxiliary lemmas that no main statement mentions.
