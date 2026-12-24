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


## Second pass

Checked at commits 07d98b5 (repairs of J1–J20) and 096a5e6 (three climbs and a flat place). The new Proposition 20.48 and Corollary 20.49 were not refereed here. They shift the numbers after them: Theorem 20.48 in J11 above is now Theorem 20.50.

| item | verdict |
|---|---|
| 1. "Boundary values." after Lemma 17.2 | claim **correct**; text: small **GAPs** (K1, K2) |
| 2. Repairs of J1–J20 | **PASS**, no new contradiction; leftovers K3, K4 |
| 3. `quad_ok`, `quad_primitive` | statements **PASS**; docstring true, but it says more than the file proves (K5) |

### 1. "Boundary values.", line by line

- **ψ = Φ on C_0 with compact support: correct.** Φ is a homeomorphism of the closed discs (Carathéodory). Schoenflies extends it to the plane. Since Φ preserves the orientation, the extension can be changed far out so that it has compact support.
- **h = id on C_0, both sides: correct.** Inside, this is the boundary condition in the theorem of Oxtoby and Ulam. Outside, C_0 is the inner boundary of the annulus: `g` is the identity on it, and the maps of the two cells are the identity on the boundaries of the cells. Hence φ = ψh = Φ on C_0. The text says "one can choose φ = Φ and … on C_0". Read as φ = Φ everywhere this is false.
- **χ_nφ = f_n on C_0: correct.** f_n(z) = k_nΦ(t_n z) is conformal onto the interior of γ_n and converges uniformly to Φ, so Radó's theorem is not needed inside. On γ the outer χ_n has the same values f_n f^{-1}; that is what the radial correction in the lemma does. For radii < 1, f_n is conformal in a neighbourhood of the closed disc, so k = G^{-1}f_n is a diffeomorphism on C_0. **Radius < 1 is needed and not stated** (the text has only "→ 1"). The Lean hypothesis `Tendsto x atTop (𝓝[<] 0)` has it.
- **Later smoothing: correct.** With s = k|_{C_0} the replaced k is s on C_0, the approximation does not change it near C_0, so F_n = Gs = f_n on C_0.
- **Collar map: correct, but the formula is missing.** With F_n^*ω = δ_nω, δ_n > 0 smooth, define r' by ∫_1^{r'} δ_n(ue^{iθ}) u du = ∫_1^r u du. By the implicit function theorem r' is smooth in (r, θ) on both sides of r = 1, r'(1, θ) = 1 and ∂_r r' > 0, and the pull-back of δ_nω is ω. If the formula is used only for |r − 1| ≤ σ with σ·max(1/δ_n) small, r' can be continued to r at the edge of the collar, increasing in r. "In coordinates in which C_0 is the unit circle" is superfluous: C_0 is the unit circle.
- **Later steps are the identity near C_0: true, but the lemma does not say why.** See K2.
- The result fits Lean: `f n (circ t) = k n * lev Φ (x n) t`, `IsAreaDiffeo (f n)` (compact support included), uniform convergence, φ continuous and injective.

**K1. GAP (small).** Radius < 1 is missing; "φ = Φ" is ambiguous; and ρ_n is a radius here but the form F_n^*ω in the proof just above. Replace the paragraph by

```latex
\emph{Boundary values.} Let $\Phi$ be a Riemann map from the open unit disc to the interior of $\gamma$, extended to a homeomorphism of the closed discs, and let $\gamma_n(\theta)=k_n\Phi(t_ne^{i\theta})$ with $t_n<1$, $t_n\to1$, and $k_n\to1$ such that $\gamma_n$ encloses area $\pi$. Then one can choose $\varphi$ and $\varphi_n$ in the lemma such that $\varphi(e^{i\theta})=\Phi(e^{i\theta})$ and $\varphi_n(e^{i\theta})=\gamma_n(\theta)$ for all $\theta$. For $\varphi$ take $\psi$ with $\psi=\Phi$ on $C_0$ in the first step; the map $h$ is the identity on $C_0$. For $\varphi_n$ take $f=\Phi$ and $f_n(z)=k_n\Phi(t_nz)$ in the second step. Then $\chi_n\varphi=f_n$ on $C_0$, so $k|_{C_0}=G^{-1}f_n|_{C_0}$ is already a diffeomorphism and is not changed, and $F_n=f_n$ on $C_0$. Let $\rho_n=F_n^*\omega=\delta_n\omega$ as in the third step. Near $C_0$ the map of the collar can be chosen as $re^{i\theta}\mapsto r'e^{i\theta}$ with $\int_1^{r'}\delta_n(ue^{i\theta})\,u\,du=\int_1^ru\,du$. It is smooth, makes $\rho_n=\omega$ near $C_0$ and fixes every point of $C_0$; in the rest of the collar interpolate $r'$ to $r$, increasing in $r$. All later steps are the identity near $C_0$.
```

**K2. GAP (small), in the proof of Lemma 17.2 itself.** The discs of the cover that meet C_0 reach across it. "Support in a disc of diameter ≤ 2η" then allows a Moser step that moves C_0, and φ_n(C_0) = γ_n would be lost. The repair is easy: ω − ρ_n = 0 near C_0, and D_i ∩ {|z| < 1} is convex, so the summands have compact support in connected open sets inside C_0, and a form with integral 0 has a primitive with compact support there. Outside, D_i ∩ {|z| > 1} is connected for small discs with centres outside C_0. Replace "Each summand has integral $0$ and support in a disc of diameter $\le2\eta$." by

```latex
We choose the bumps off $C_0$, and the tree such that the discs of each pair overlap inside $C_0$. Since $\omega-\rho_n=0$ near $C_0$, each summand has integral $0$ and compact support in a connected open set of diameter $\le2\eta$ that does not meet $C_0$.
```

and "So Moser's method \cite{Mos} realises each step by a diffeomorphism supported in a disc of diameter $\le2\eta$." by

```latex
So Moser's method \cite{Mos} realises each step by a diffeomorphism with compact support in this set; it is the identity near $C_0$.
```

("Do the same outside $C_0$" then covers the outside.) I compiled the paper with these three replacements in a scratch copy: no undefined reference, no new LaTeX error.

### 2. The repairs of J1–J20

- I compared the replacement texts with the files at both commits by a script, and the rest by eye. J1, J3, J4, J6–J8, J10–J12, J14 and the SUMMARY part of J16 are word for word. J2 and J5 are merged into one passage of `sec:lean`; it is correct. J9, J13, J15, J17–J20 and the README part of J16 are correct.
- **Abstract (xxv).** The new sentence agrees with Theorem 20.22(a)–(c), Corollary 20.23(ii) and Remark 20.26, for both signs of the net angle; the largest angle needed is 4π + 1.53 < 2π·2.25. It no longer conflicts with (xxi) or with the spiral of Fermat. The sentence on strands agrees with Theorem 20.28, and "So isolated thin rings …" still follows (Corollary 20.29).
- **Abstract (xxvi).** "such arms" now refers to thin rings, more than three turns and slope O(gap); the arms of Propositions 20.37 and 20.38 are of this kind.
- **Table 11.** The changed rows agree with their references, with Tables 9 and 10 and with Section 22, item 8. The rows on dense strands and on gaps that change by qp² no longer seem to contradict each other.
- "bounded winding", "growing gaps" and "bounded wN" in the old sense do not occur any more in the paper, SUMMARY, HANDOFF, LOG or README.
- The new numbers 20.48–20.53 in SUMMARY, HANDOFF and LOG agree with the `.aux` file at 096a5e6. No undefined references.

**K3. GAP (small).** `paper/manuscript.pdf` was last committed at 5e9d67a. It still has the two false sentences of J6 and J7 in the abstract and the old theorem numbers. Compile and commit it.

**K4. GAP (small).** `HANDOFF.md`, line 12: "`round8_referee_a.md` to `_i.md`" → "to `_j.md`". `RESEARCH_LOG.md`, line 506: "nine referees (A–I)" → "ten referees (A–J)".

### 3. `quad_ok`, `quad_primitive`

Same proofs as in my test file; the built copy is identical to `formal/Primitive.lean`; axioms `propext`, `Classical.choice`, `Quot.sound` only. The sentence in `sec:lean` on them is correct.

**K5. GAP (small).** "For a curve that is not a circle" and "whose image is not a disc" are true but not proved in the file. The docstring does not say that the growth is stated for good parameters only, nor that the example has `osc_F = 0`. I proved in Lean that the curve is not a circle and that every parameter is good. (`osc_F = 0` follows from the smoothness of the curve; it is not in Lean.) Insert this between `quad_ok` and `quad_primitive`, in place of the present docstring of `quad_primitive` (a scratch copy of the whole file compiles with it):

```lean
/-- The curve `quad (e^{iθ})` is not a circle. -/
theorem quad_not_circle : ¬ ∃ (c : ℂ) (r : ℝ), ∀ z : ℂ, ‖z‖ = 1 → ‖quad z - c‖ = r := by
  rintro ⟨c, r, h⟩
  have k : ∀ z : ℂ, ‖z‖ = 1 → (quad z - c).re ^ 2 + (quad z - c).im ^ 2 = r ^ 2 := fun z hz => by
    rw [← h z hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h1 := k 1 (by simp)
  have h2 := k (-1) (by simp)
  have h3 := k Complex.I (by simp)
  have h4 := k (-Complex.I) (by simp)
  have e1 : quad 1 = ((4 / 3 : ℝ) : ℂ) := by unfold quad; push_cast; norm_num
  have e2 : quad (-1) = ((-2 / 3 : ℝ) : ℂ) := by unfold quad; push_cast; norm_num
  have e3 : quad Complex.I = ⟨-1 / 3, 1⟩ := by unfold quad; rw [Complex.I_sq]; apply Complex.ext <;> norm_num
  have e4 : quad (-Complex.I) = ⟨-1 / 3, -1⟩ := by unfold quad; rw [neg_sq, Complex.I_sq]; apply Complex.ext <;> norm_num
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] at h1 h2 h3 h4
  have a : c.re = 1 / 3 := by nlinarith
  have b : c.im = 0 := by nlinarith
  rw [a, b] at h1 h3
  norm_num at h1 h3
  linarith
/-- Every parameter is good. -/
theorem quad_good : good quad = univ := by
  refine eq_univ_of_forall fun θ => ?_
  have hc : Continuous fun x : ℝ => ‖(1 + 2 * Complex.exp (x + θ * Complex.I) / 3) * Complex.exp (x + θ * Complex.I)‖ := by fun_prop
  have e : deriv quad = fun z => 1 + 2 * z / 3 := by
    ext z
    have h : HasDerivAt quad (1 + ((2 : ℕ) : ℂ) * z ^ (2 - 1) * 1 / 3) z := by
      unfold quad; exact (hasDerivAt_id' z).add (((hasDerivAt_id' z).pow 2).div_const 3)
    rw [h.deriv]; simp
  show IntegrableOn (fun x => ‖lev' quad x θ‖) (Ioo (-1) 0)
  unfold lev'; rw [e]
  exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

/-- **Non-vacuity of `exists_isPrimitive`, `IsPrimitive.turn` and `integral_eq_area` for a curve that is not a circle.** The primitive of the
curve `quad (e^{iθ})` exists and grows by the enclosed area in one turn, for every good parameter `t`; by `quad_good` this is every `t`. The curve is
smooth and `osc_F = 0`. So this is no example with `osc_F ≠ 0`, and none for `IsPrimitive.exists_square`. -/
```

Without the two lemmas, write "(not proved here)" after "not a circle". In the header of the file, item "Examples", add: "`quad_ok`, `quad_primitive`: for `Φ(z) = z + z²/3` the primitive exists and grows by the enclosed area in one turn."

### Not checked in the second pass

The other steps of Lemma 17.2 beyond what "Boundary values." uses; Proposition 20.48, Corollary 20.49 and the texts about them (only their numbers); a clean `lake build`; the programs.


## Third pass: `formal/AllShapes.lean` against Theorem 20.50 (`thm:allcont`), Steps 1 to 5

Read: definitions, statements, docstrings, header, the examples, and how `robust_square` calls the single steps. State: working tree on top of abeb675. I ran a scratch copy of the file once in Lean, with my tests at the end. The file itself has no error, and the 22 `#print axioms` lines show only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

| item | verdict |
|---|---|
| `Sector`, `RobustSquare` | **PASS**, not vacuous, not trivially true |
| `Steep`, `Pairs`, `lam` | **PASS**; wording M2, M4 |
| `transfer` | **PASS**; one hypothesis not in the docstring (M4) |
| `square_of_angles`, `fourth_angle`, `kap_bounds` | **PASS**; ranges of the angles not in the docstring of the first (M4) |
| `robust_square`, `robust_square_all`, `RobustSquare.graphs` | **PASS**; docstring of the second M1 |
| `steep_or` | statement **PASS**; docstring **GAP** (M1, false as written) |
| `robust_square_fractal` | **PASS**, `fractal` is really covered; docstring of `fractal` M3 |
| Header: what is missing for Theorem 20.50 | list complete; **GAP** in the wording (M1, M2) |
| Non-vacuity | **PASS** for the main theorems; list below, M5 optional |
| `sec:lean`, item `AllShapes.lean` | **GAP** (small, M2) |
| `tab:statusc`, row Theorem 20.50 | **PASS** |

### Answers

- **`RobustSquare`** says what its docstring says. The levels are chosen before the four functions, the functions are arbitrary, `IsSquare4` excludes degenerate squares, and each zero is in the closed sector. An empty sector makes it false, not true. For continuous `H` the functions `log r - H - c_k` are admissible, so the quantifier is not empty. It is false for round packets: a square satisfies |v_0|² + |v_2|² = |v_1|² + |v_3|². For `H = 0` and `F_k = log r - c_k` this gives e^{2c_0} + e^{2c_2} = e^{2c_1} + e^{2c_3}; with c_0 + ε in place of c_0 it gives a contradiction. (On paper; my Lean version of this did not compile for reasons of name spaces, and I did not run it again.)
- It is what the remark on stable squares needs: levels in (0, τ) with τ = log(1+τ') for the τ' of (packet), a sector of angle ≤ 1, and one function for each vertex.
- **`Steep H u v σ`**: for every `S` a pair with `σ(b-a) > 0` and `H b - H a > S|b-a|`. This is the property in Step 2. A constant is not `Steep` (checked in Lean). It is *weaker* than "unbounded variation": √|sin 500θ| has it on the arcs of the first example. So Lean proves a little more than the text needs.
- **`lam`** is an infimum and is 0 if there is no pair. It is used only where `Pairs` is not empty (`lam_attained`, `lam_small`), so the junk value does no harm.
- **`transfer`**: hypotheses can be satisfied; the second alternative is the robust zero, the first one is `Q(s⁺) ≤ Q(s⁻)` with the estimates (lowhigh). In `robust_left` it is used with η = 40l, L = 80l; the regular height with C = 160 = 4·40 and ε = w/960 = w/(24·40). These are the constants of the text with C = 40.
- **Hidden hypotheses:** none. `BrouwerBox 4` is explicit in every theorem that uses it. `robust_left` and `robust_short` have long lists of hypotheses, but `robust_square` derives all of them for every admissible `H`, outside of any proof by contradiction. So they can be satisfied, for `fractal` too.
- **`fractal`**: continuity, period and `Steep` for every interval and both directions are proved, and `robust_square_fractal` applies `robust_square_all` for every τ > 0. The formula in `sec:lean` is the right one (sum from n = 0).
- **What is missing for Theorem 20.50** is named in the header: Lemma 20.51 with Theorem 20.43, and the step from the arcs to four functions. I found nothing else. The numbers 20.43, 20.50, 20.51 are right.

### M1. GAP, false as written: "a shape that is not a circle"

Docstring of `steep_or`: "for a shape that is not a circle, `Steep` holds for every interval and both directions". The shape of an ellipse is not a circle and is not `Steep` anywhere. Lemma 20.51 is about shapes `g` for which a *square-free* curve satisfies (packet). The same omission is in the header and in the docstring of `robust_square_all`. Also, `steep_or` proves "monotone up to a linear function"; bounded variation is a remark. Replace the docstring of `steep_or` by

```lean
/-- If one of the two hypotheses `Steep` fails, `H` is a monotone function plus a linear one on `[u, v]`; so it has bounded variation there (this last
remark is not proved here). This is the link to the propagation lemma `lem:propag`, which is not formalized: if a square-free Jordan curve satisfies
`eq:packet` for `g = e^H` and `g` is not constant, then `Steep` holds for every interval and both directions. -/
```

in the docstring of `robust_square_all` the parenthesis by

> (in the manuscript this follows from the propagation lemma `lem:propag` if a square-free Jordan curve satisfies `eq:packet` for `e^H` and `H` is not constant)

and in the header "(a shape that is not a circle has no interval of bounded variation), which gives the hypothesis `Steep`" by

> (if a square-free Jordan curve satisfies `eq:packet` for `g = e^H` and `g` is not constant, `H` has no interval of bounded variation), which gives, with `steep_or`, the hypothesis `Steep`

### M2. GAP (small): "of every slope", and the same omission in `sec:lean`

"Pairs of points of both directions of every slope" can be read as slope equal to S. Meant is: steeper than every S. In the header, item `robust_square`, replace "pairs of points of both directions of every slope (`Steep`), then `H` has a robust square with the levels `0` and `τ`" by

> pairs of points of both directions that are steeper than every given slope (`Steep`), then `H` has a robust square between the leaves with the levels `0` and `τ`

In the docstring of `robust_square` replace "pairs of both directions of every slope" by "pairs of both directions that are steeper than every given slope".

In `sec:lean` replace "with pairs of points of both directions and of every slope in every interval (\lean{Steep})" by

```latex
and suppose that every interval contains, for both directions, pairs of points that are steeper than every given slope (\lean{Steep})
```

(so the sentence begins "Let $H$ be continuous and $2\pi$-periodic, and suppose …") and the last sentence by

```latex
On paper only: Lemma~\ref{lem:propag} with Theorem~\ref{thm:allshapes}, which give the hypothesis on $H$ if $\gamma$ is square-free and $g$ is not constant, and the step from arcs of a Jordan curve to the four functions (the remark on stable squares).
```

The rest of the item, the row in `tab:statusc` ("Steps 1 to 5 are [i] (Brouwer in dimension 4)", the rest [ii]), and the sentences in `SUMMARY.md`, `HANDOFF.md` and `RESEARCH_LOG.md` are correct.

### M3. GAP (small): docstring of `fractal`

"A continuous `2π`-periodic function without an interval of bounded variation": true, but not proved in the file, and it does not follow from `Steep` (see above). Replace by

```lean
/-- The shape `∑ 2⁻ⁿ √|sin 3ⁿ θ|`. It is continuous, `2π`-periodic, and `Steep` in every interval and both directions (`steep_fractal`). It has unbounded
variation on every interval; this is not proved here. -/
```

Proof on paper: take the zeros and the maxima of the k-th term as division points. The terms with n ≥ k together change by ±2·2⁻ᵏ from point to point. For n < k the increments of the n-th term, multiplied by these alternating signs, have a sum ≥ 0 over each period π/3ⁿ, since √sin is concave and increasing up to its maximum and the number of steps up to there is odd. So the variation on an interval of length L is at least about 4(3/2)ᵏL/π, which tends to infinity.

### M4. Small additions to docstrings

- `lam`: add "(`0` if there is no such pair; it is only used if there is one)".
- `square_of_angles`: add "for `|s₁ - s₂|, |s₃ - s₂| ≤ 1/20` and `s₃ ≠ s₂`".
- `transfer`: "with `2 η < δ`" → "with `2 η < δ` and `η < L`".

### M5. Theorems without an explicit example

- With one: `regular_height`, `transfer`, `square_of_angles`, `kap_bounds`, `fourth_angle`, `new_pair_shorter`, `robust_square` (√|sin 500θ|), `robust_square_all` (`fractal`).
- `hasDerivAt_turn`: only its two hypotheses are checked, at β = 0. It and `kappa_bounds` are used nowhere in the file.
- Without one, but applied inside `robust_square`, so covered by its examples: `robust_left`, `robust_short`, `robust_reflect`, `shortest_pair`, `lam_attained`, `lam_small`, `lf_lip`, `hasDerivAt_Phi`, `pairs_neg`, `Short.neg` and the small lemmas.
- **Without any example, direct or indirect:** `displacement` (used only inside a proof by contradiction) and `RobustSquare.graphs` (used nowhere; its hypotheses hold for `q_k = H + c_k`). `steep_or` has no hypotheses.

For `displacement` this example compiles if it stands before `end AllShapes` (tested):

```lean
/-- `displacement` for `h x = x` on `[0, 1]`. -/
example : |(1:ℝ) - 0| ≤ 1 ∧ ((1:ℝ) - 0 * 1 ≤ 1 * (1 - 0) ∨ (1:ℝ) ≤ 2 * 0 * 1) :=
  displacement (h := fun x => x) (a := 0) (b := 1) (μ := 1) (l' := 1) (l := 1) (ε := 0) (m := 1) (s := 0) (t := 1) (Or.inl rfl) (by norm_num)
    (by simp) (by simp) one_pos (fun s _ t _ _ h => by have h' : (1:ℝ) ≤ t - s := h; linarith) (by norm_num) (by norm_num) (by norm_num)
```

### Not checked in the third pass

The tactic proofs (the kernel accepts them); the proof of Theorem 20.50 on paper and of Lemma 20.51; the passage to arcs, beyond the form of the statement; the build in the repository.
