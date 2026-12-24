# Round 8, referee J: Lean statements against the paper; tables and summaries

Independent AI referee with a clean context, 24 December 2026. Not an author of anything reviewed. State of the repository: commit 5e9d67a. Theorem numbers are from the `.aux` file of a fresh compilation of `paper/manuscript.tex` (two runs, no undefined references; the text of the committed PDF is identical). The proofs in the paper were **not** audited again (referees A–I did that). Toeplitz's conjecture is open, and nothing below concerns its truth.

## Verdicts

| item | verdict |
|---|---|
| 1a. Definitions and structures of the four Lean files | **PASS**: none is empty, trivially true or protected by a junk value |
| 1b. `LayerTransfer.lean` against `sec:lean` | **PASS** |
| 1b. `Primitive.lean` against `sec:lean` | **GAP** (J1, J2) |
| 1b. `ParallelRing.lean`, `ParallelRingAux.lean` against `sec:lean`, Table 3 | **GAP** (J3) |
| 1b. `TwoArms.lean` against Theorem 20.22, Corollary 20.23(i), (ii) | **PASS**; label of the corollary: small **GAP** (J4) |
| 1c. Non-vacuity | **PASS** for `LayerTransfer`, `ParallelRing`, `TwoArms`; **GAP** for `Primitive` (circle only; disclosed) (J5) |
| 2. Abstract, Part VIII | **GAP** (J6, J7: false as written; J8, J9) |
| 2. Tables 3, 9, 10, 11 (`statusc`, `road`, `seven`, `eight`) | **GAP** (J3, J10–J13) |
| 2. Section 22 (`sec:open`) | **PASS** (one contradiction with Table 9, see J12) |
| 2. `SUMMARY.md`, `HANDOFF.md`, `RESEARCH_LOG.md`, lab README | **GAP** (J14–J20) |
| 2. Theorem numbers in all these files | **PASS**: every number checked against the `.aux` file, no wrong one |

No FATAL. No theorem of Section 20 has to be changed. All repairs are in summaries, tables and `sec:lean`.

## Task 1: Lean

Checked in the built copy: sources identical to `formal/`, `lake build --no-build` reports the four targets up to date. `#print axioms` for 19 main theorems gives `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, `axiom`, `native_decide`, `opaque`.

### 1a. Definitions

- **`IsSquare4`** has `(u, v) ≠ (0, 0)`, so degenerate squares are excluded everywhere. `TurnSquare` asks in addition for side > 1.4.
- **`Packets.layer`** is the interior of the closure of `{z ∉ T, m ≤ W z}`, the `U_m` of the text. `W` is never evaluated on the curve. The Hausdorff distance is the extended one, so an unbounded or empty set cannot give the junk value 0, except when *both* boundaries are empty. `frontier_layer_diff_nonempty` excludes that.
- **`lev`, `lev'`, `arcAct`, `rayAct`**: `lev'` is the derivative with respect to `x + iθ`, and `∂_θ = i·lev'`, so `arcAct` is `∫λ` with the right sign and factor ½. The integrands are continuous for `x < 0`, so there is no junk integral.
- **`good`** is defined by integrability, not by the value of an integral. `rayLen` could be 0 for a ray of infinite length, but every theorem that uses it also has or proves integrability (`exists_short_ray_conformal` states it).
- **`IsPrimitive`** would be empty of content if `good Φ` were empty. `volume_good` shows that the complement is a null set under the standing hypotheses. **`osc`** uses only values on `G`.
- **`HasAction`** allows any real `a`. If `a ∉ (0, π)`, the bound `ofReal (½ min(a, π-a))` is 0 and the hypothesis on `osc` cannot hold, so nothing false or trivial follows.
- **`Strand`, `Arm`** contain primitives as data. `exists_arm` produces them for every `C¹` arm, so the structure is no restriction. **`Loc`** is produced from an `Arm` by `Arm.loc`; **`Small`** has an example.
- **`Law`** (all of ℝ) is only used through `ArmLaw` (on `[0, T]`), which is the assumption of the text. **`RingPath`**: `arg` forces `q = |q| e^{iα}`; the square root is of a sum of squares. **`HH`** is `(H_{Δ,u})` with the constant 6.3.
- `TurnSquare` is not trivially true: I proved `¬ TurnSquare F 0 q` for all `F`, `q` (two points carry no three vertices).

### 1b. Theorems

**`TwoArms.lean`.** `return_arm`, `return_arm_neg`, `dive`, `exit_inner_end`, `exit_outer_end` agree with (a) for both signs, (b), (c), (d) in every hypothesis: `u = π/2 + mπ`, `u ≥ ω₊ + 0.03`, the bounds for `T`, the ranges of `α`, the ring `1-W ≤ |z|² ≤ 1+2W`, convexity and monotonicity only in (a) and (b). `ω_± ≥ 0` is not needed. The conclusion is the one of the text. `law_HH`, `law_outer`, `law_cond`, `law_half` are (i) without the number 1.9; `law_return`, `law_return_neg`, `law_dive`, `law_exit_inner_end`, `law_exit_outer_end` are (ii). The extra `1 ≤ T` in (i) follows from the bounds for `T`.

**`ParallelRing.lean`.** `parallel_ring` is the sentence "if `g` is constant, `|τ| ≤ ε` and `|τ'| ≤ Λp` are enough" of Theorem 20.31(1). `ε` is chosen before `p`, `α`, `τ`: uniform in the arm, as claimed. `p ≤ ε` is no extra restriction, since `τ` grows by `3p` inside `|τ| ≤ ε`. `τ` is defined on all of ℝ; an arm on `3+ϑ` turns with constant gap has such an extension. `Γ` need not be simple. See J3.

**`LayerTransfer.lean`.** Hypotheses that the paper does not state in the same words, all satisfied by winding functions: the complement of the curves is dense; `W`, `W'` are locally constant off the curves; near a point of the chord off the arc `W` has two consecutive values. The constant is `θ²M/31 - 1`. The fraction `C r²/(εη)` in Corollary 20.4(2) and the choice of `I_n` are on paper only, which `sec:lean` does not deny.

**`Primitive.lean`.** See J1 and J2. The period is 2π instead of 1. `exists_short_ray` is the abstract form; the statement of the paper is `exists_short_ray_conformal`.

### J1. GAP. `osc_F ≤ J` is not in Lean

Place: `sec:lean`, item `Primitive.lean`: "$\operatorname{osc}_F\le J$ with equality for conformal approximations (`IsPrimitive.jump_eq_osc`)". A reader takes the inequality for Corollary 20.3(3), which is about *arbitrary* Liouville regular approximations. Lean has only the equality for conformal ones. The header of the file says so itself ("`cor:primitive`(3), which is proved on paper only"). Replace by:

> `$J=\operatorname{osc}_F$ for conformal approximations (\lean{IsPrimitive.jump\_eq\_osc}; that $\operatorname{osc}_F\le J$ for all other approximations, Corollary~\ref{cor:primitive}(3), is on paper only)`

### J2. GAP. The approximations are a hypothesis in the theorem on squares

Place: same item, "and squares if $\operatorname{osc}_F$ is small, from the hypothesis `ActionBound`". `IsPrimitive.exists_square_of_actionBound` has more hypotheses: area-preserving diffeomorphisms `f n` with `f n (e^{iθ}) = k_n Φ(ρ_n e^{iθ})` for **every** `θ`, which converge uniformly on `|z| ≤ 2` to a map `φ` that is continuous and injective there; the bound contains `c(φ)`. The file refers to Lemma 17.2 for them, but Lemma 17.2 gives only `φ_n(C_0) = γ_n` as sets, not equality of the parametrisations. The proof of the lemma can be arranged to give it (take `φ = Φ` on `C_0`; then no change of `k` on the circle is needed, and the map that corrects the area near `C_0` can be chosen to fix `C_0`), but this is written nowhere. Replace by:

> `and squares if $\operatorname{osc}_F$ is small, from the hypothesis \lean{ActionBound} and from area-preserving diffeomorphisms as in Lemma~\ref{lem:approx} that map $e^{i\theta}$ to the scaled point $\gamma_\rho(\theta)$; they are part of the data, and their existence is on paper only`

and add at the end of the statement of Lemma 17.2, or in a sentence after its proof:

> `If $\varphi=\Phi$ on $C_0$ and $\gamma_n(\theta)=k_n\Phi(\rho_ne^{i\theta})$, one can choose $\varphi_n$ with $\varphi_n(e^{i\theta})=\gamma_n(\theta)$: then $k|_{C_0}$ is already a diffeomorphism, and the correction of $\rho_n$ near $C_0$ can be made with a map that fixes $C_0$.`

(I checked the second text only as a sketch. The authors should verify it before they insert it.)

### J3. GAP. Bounded slope is missing

Places: `sec:lean`, item `ParallelRing.lean`; Table 3 (`tab:statusc`), row Theorem 20.31; abstract (xxvi); `SUMMARY.md` item 5. The last sentence of Theorem 20.31(1) says that for constant gap `|τ'| ≤ ε` is enough if the speed is regular. This is not in Lean (the header of the file says so). Replace in `sec:lean`

> `Theorem~\ref{thm:parallel}(1) for constant gap and slope $|\tau'|\le\Lambda p$, with $\Gamma$ of class $C^2$ and arms of class $C^1$, uniformly in the arm (\lean{parallel\_ring})`

and in Table 3

> `\bI: constant gap, $|\tau'|\le\Lambda p$, $\Gamma$ and $\tau$ of class $C^2$ and $C^1$; the rest \bII`

### J4. GAP (small). Label of Corollary 20.23(i)

The heading says "(i), (ii): [i]" and Table 3 names only (iii) as [ii]. The sentence on `λ = wN/R ≤ 1.9` in (i) is on paper only, as `sec:lean` says. Replace the heading by

> `[laws; (i) without the number $1.9$, (ii): \bI, the rest: \bII]`

and in Table 3 "`\bII: Corollary \ref{cor:tblaws}(iii)`" by "`\bII: Corollary \ref{cor:tblaws}(iii) and the bound $\lambda\le1.9$ in (i)`".

### 1c, J5. Non-vacuity

| statement | example | genuine? |
|---|---|---|
| `layer_interlaced`, `common_block` | `alternating_circles`, and an application with 2000 circles, at least 16 layers | yes; `W ≤ W'+1` fails inside `N` |
| `short_gaps` | `half_disc_gap` | yes; the arc meets the chord in infinitely many points |
| `parallel_ring` | `Parallel.oval`, `parallel_ring_oval`, and `a = 1/4`, `ϑ = 1/10` | yes; convex, not a circle (`p₀` is not explicit) |
| `return_arm`, `return_arm_neg`, `dive`, `exit_*`, `law_*` | `nonvacuous_constant_speed`, `nonvacuous_fermat` | yes; explicit arms and paths, no hypotheses left. Only `u = π/2`, `Δ = ±π` |
| `jumpLt_iff_oscLt`, `jump_eq_osc`, `extends_tfae` (abstract) | `sine_jump`, jump 2 | yes, for functions; they are not primitives of curves |
| `exists_isPrimitive`, `turn`, `approx`, `jump_eq_osc`, `extends_tfae` (conformal), `exists_short_ray_conformal` | `Φ = id` | trivial: every ray is good, `osc = 0` |
| `IsPrimitive.exists_square`, `…_of_actionBound` | the unit circle, all maps the identity | trivial |

GAP: for `Primitive.lean` only the circle is checked. The paper says so, so this is no false claim. But it is the same kind of example that was not enough in Round 6 (the hypothesis `IsAreaDiffeo` was then satisfied by the identity only). I checked in Lean that `Φ(z) = z + z²/3` satisfies `DiffContOnCl`, the integrability of `|Φ'|²` and injectivity, and that it has a primitive with `F(t+2π) = F(t) + |Ω|`. So `exists_isPrimitive`, `turn` and `integral_eq_area` are not statements about the circle only. The short proof can be added to the file. Not covered by any Lean example: a conformal map with `osc_F > 0`, and `exists_square` for a curve that is not a circle. If nothing is added, replace the last sentence of the item by

> `The hypotheses are checked for the identity map (the circle) only; there is no example in Lean of a conformal map with $\operatorname{osc}_F\ne0$, and none of approximations \lean{f n} for a curve that is not a circle.`

Definitions without an example of their own: `Law`, `Loc`, `Strand`, `Along`, `Ang` (auxiliary; each is produced from an object that has an example).

### Remark on the audit sentence

`sec:lean` says which files have an audit of definitions and stops at `RoughShapes.lean`. Add: "The definitions in the files for Part VIII were compared with the text by a referee (`reviews/round8_referee_j.md`)."

## Task 2: tables and summaries

### J6. GAP, false as written. Abstract (xxv), third sentence

"A strand from a point of the curve that contains in the ring four radially separated arcs of two turns each contains a square, whatever its net winding is." One arm of Fermat's spiral, from its centre, is a counterexample: it contains such arcs in every thin ring in which it makes enough turns, and it has no square (Theorem 9.1). Theorem 20.28 assumes that the strand stays in cones of opening ≤ ½ just inside and just outside the ring. The parenthesis on cones comes only in the next sentence. Replace by:

> `A strand from a point of the curve that stays in cones of opening $\le\frac12$ just inside and just outside a thin ring, and contains in the ring four radially separated arcs of two turns each, contains a square, whatever its net winding is.`

The same in `RESEARCH_LOG.md`, Section 62: "four radially separated double turns always force a square (Theorem 20.28)" → "four radially separated double turns force a square if the strand stays in cones of opening ≤ ½ just inside and outside the ring (Theorem 20.28)".

### J7. GAP, false as written. Abstract (xxv), first sentence

"… but every path of bounded winding that joins them, or leads out of the ring, creates one." For arms with few turns this is false: two opposite arcs of a hundredth of a turn, joined by a diameter, form a flat letter Z and have no square. The theorem needs `T ≥ 3π + 0.03 + ω_-`. For the reader it also seems to contradict (xxi) ("the arm can leave the ring without a square"); the exits there make about `N/2` further turns (Proposition 19.10). The correct statement is in Remark 20.26. Replace the sentence by:

> `In a thin round ring two opposite arms of constant speed inscribe no square if $wN\le2R-3w$. But if they make at least $2\frac14$ turns, every path that joins their inner ends or leads out of the ring there creates one, if its argument stays within $1.5$ of the interval between those of the two ends until then (Lean).`

(This is Theorem 20.22(a)–(c) with `u = π/2`, for the dive also `u = 3π/2`, and `T ≥ 4π + 1.53`. No bound for `wN` is needed for this half; `law_return`, `law_return_neg`, `dive`, `law_exit_inner_end` give it.)

The row "the same arms, joined or left by a path of bounded winding" of Table 11 should read:

> `the same arms with at least $2\frac14$ turns, joined or left by a path that winds little`

For `SUMMARY.md` and `HANDOFF.md` see J14 and J18.

### J8. GAP. Abstract (xxvi), hypotheses

"Arms with parallel turns around a curve that is not a circle contain squares if the gap repeats from turn to turn (Lean for constant gap)" leaves out: thin ring, more than three turns, slope bounded by a multiple of the gap. Remark 20.40 names `|τ'| ≫ p` as not covered. Replace by:

> `In a thin ring around a curve that is not a circle, arms with parallel turns, more than three of them, and slope at most a constant times the gap contain squares if the gap repeats from turn to turn (Lean for constant gap),`

### J9. GAP (small). Abstract (xxvi), "steadily growing gaps"

In Proposition 20.37 the gaps *shrink* inwards, by `½p²` per turn; Proposition 20.38 allows both signs. Replace "steadily growing gaps" by "steadily changing gaps", and "gap grows by $qp^2$ per turn" in Table 11 by "gap changes by $qp^2$ per turn".

### J10. GAP. Table 11: open cases that are missing

- Part 2: Remark 20.18 names two cases that are left for isolated rings; the table has only the first. Replace the row by

  > `\textbf{isolated ring with many turns that are not radially separated, or with cones of larger opening} & \textbf{open} & Rem.\ \ref{rem:left}\\`

- Part 3: Table 10 lists "thin rings of homothetic turns whose shape is not $C^2$" as open, without a reference. Neither Table 11 (whose caption says "the open items of Table 10"), nor (O2′) in Table 9, nor Section 22, nor `SUMMARY.md` mentions it. Remark 20.40 also leaves the case of gaps that change fast. Replace the last row of part 3 by

  > `\textbf{layers that follow no foliation; the range of $wN$ in between; gaps that do not change slowly; slopes that are large compared with the gap; thin rings of homothetic turns whose shape is not $C^2$} & \textbf{open} & Rem.\ \ref{rem:parallelopen}, Table \ref{tab:seven}\\`

### J11. GAP. Table 11, part 3: two rows that seem to contradict each other

"strands that follow a Lipschitz foliation, for example parallel to a convex curve: round, or lines, rays, spirals" stands below "thin ring, gap grows by $qp^2$ per turn: *no squares* for some fourfold Γ". The arms of the second row also follow a foliation, the parallel curves of Γ. The difference is that Theorem 20.48 needs strands that become dense in an open set. Replace the first cell by

> `strands that become dense in an open set and follow a Lipschitz foliation, for example parallels of a convex curve`

In the row "thin ring of parallel turns, the gap repeats up to $\eps p^3$" add "more than three turns, slope $O(p)$".

### J12. GAP. Table 9, (O2′), "if $wN$ is bounded"

Section 22, item 8 asks whether all thin arms with `wN ≥ C(Γ)` contain squares without a condition on the change of the gap. So large `wN` is open too, and the table and Section 22 disagree. Replace by

> `turns around a curve that is not round in a thin ring, if $wN$ is bounded or the gap changes fast; thin rings of homothetic turns whose shape is not $C^2$`

### J13. GAP (small). Table 11, part 5

"source of the area: packets on the transit arcs, or on single coils" holds if every coil is a Liouville regular arc. Write "source of the area, if every coil has finite length". (The abstract, `SUMMARY.md` and Section 22 have the condition.)

### J14. GAP. `SUMMARY.md`, Part VIII, item 2

Second bullet: hypothesis on the number of turns, see J7. Replace by

> But if the arms make at least 2¼ turns, every path that joins them at the inner end, dives inwards or leaves outwards creates a square, as long as it does not overshoot its end angles by more than 1.5 rad [i] (Theorem 20.22, Corollary 20.23, Remark 20.26, `TwoArms.lean`). For arms with many turns at another offset ψ the same is true if a joining path turns by at least a quarter turn and wN ≤ 0.3R [ii] (Proposition 20.27).

### J15. GAP. `SUMMARY.md`, item 5

"They contain squares if the gap repeats from turn to turn up to ε·p³ [ii], for constant gap in Lean [i]": write "Thin arms with more than three turns and slope O(p) contain squares if the gap repeats …". "So thin packets with bounded wN do not force roundness": Propositions 20.37 and 20.38 need a *small* bound (`wN ≤ 2/5`, or `≤ c(Γ, q)`), and the range up to the constant of Corollary 20.39 is open. Write "with small wN"; the same in the table, row 3: "false in thin rings with small wN".

### J16. GAP, wrong label. `SUMMARY.md`, item 8

Conformal pruning has the label [ii-c], "unconditional paper proof with a certified computation". It is an experiment. The numbers 453/451 and so on count squares of inscribed *polygons* of both kinds of curves, and "for the level curves only a part of them was then certified on the curve itself" (paper, Experiments). Replace "[ii-c]" by

> (experiment on one body with three coils; exact enumeration for inscribed polygons, only partly certified on the level curves themselves)

The same in `code/round8_lab/README.md`, row `s4_spectrum.py`: replace "all squares of the truncated curves and of the level curves, with their actions" by "all squares of inscribed polygons of the truncated curves and of the level curves, with their actions", and "exact enumeration, then Krawczyk" by "exact enumeration for the polygons; Krawczyk on the smooth curves, for the level curves only for a part of the squares". Add the second half also under "What is not certified".

### J17. GAP. `SUMMARY.md`, table "What is still open", and item 1

- Row 3: add the open cases "the range of wN between the two bounds, gaps that change fast, thin homothetic rings whose shape is not C²". Write "closed for *dense* layers that follow a Lipschitz foliation".
- Item 1 has the label [ii] for Corollary 20.4; part (1) of it is [ii-s].

### J18. GAP. `HANDOFF.md`

- "What changed", item 2: "what joins them creates squares" → "if they make at least 2¼ turns, what joins them creates squares unless it winds a lot".
- Item 3: "is true only if the gap repeats, or if wN is large". These conditions are sufficient, not necessary (Proposition 20.35 gives squares in other cases), and large `wN` needs a gap that changes slowly. Write "is false in general; it is true if the gap repeats, or if wN is large and the gap changes slowly".
- Last item of "Claims …": "a segment twisted forward and back in a thin ring by more than four turns always gives a square (Theorem 20.28)". Theorem 20.28 needs radially separated arcs. Write "a radial segment that is twisted in a thin ring, with increasing radius, forward by more than four turns and back always gives a square (Corollary 20.29)". (Remark 20.18 and Section 22 list turns that are not radially separated as open, so the present sentence contradicts them.)

### J19. GAP (small). `RESEARCH_LOG.md`

- Section 62: "every return arm of bounded winding creates one" → "every return arm that winds little creates one if the arms make at least 2¼ turns".
- Section 62: "Doubling a square-free arc creates no squares (Theorem 20.30)" → "Doubling a smooth square-free arc that begins with a segment, with a small width proportional to the arc length, creates no squares".
- Section 63: "large wN gives squares back (Corollary 20.39)": add "if the gap changes slowly".

### J20. GAP (small). `code/round8_lab/README.md`, row `s3b_theorem.py`

"for 13 shapes and growth rates of the gap, each for **all** N at once": add "under a bound for pN² that depends on the case (between 3/40 and 150)", as in the paper.

### Checked and correct

- All theorem numbers in `SUMMARY.md` (Part VIII), `HANDOFF.md`, `RESEARCH_LOG.md` 61–66 and the README; table numbers 1–3, 9–11, Sections 17, 20, 22.
- Table 3 contains every labelled statement of Section 20 (51 numbers; the unlabelled ones are remarks and Example 20.7). Labels agree with the headings, except J3 and J4.
- The certified ranges of λ in the README, the log and the paper agree (0.001–1.7839, 0.05–1.849, 0.001–0.9428, 0.05–0.6686), and so do the numbers of patterns and the numbers of squares 62/62 … 686/682.
- Abstract (xxiv), (xxvii), (xxviii); parts 1 and 4 of Table 11; `SUMMARY.md` items 3, 4, 6, 7; Section 22, items 3, 4, 7, 8 agree with the theorems. No closed case is listed as open.
- No sentence claims that the conjecture is decided.

## Not checked

The proofs in Section 20 and in the Lean files beyond the statements (the kernel checks the latter); the programs (not run); the certified numbers against program output; Parts I–VII except where Part VIII refers to them; the second text of J2 beyond a sketch; `code/round8_lab/s3c_rough.py` (in progress). A clean `lake build` was not run; I relied on the built copy.
