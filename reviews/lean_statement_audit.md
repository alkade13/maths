# Audit of the Lean statements

- **Date:** 24 December 2026.
- **Auditor:** an AI agent, not a human specialist. It did not write the older files. It did write `Packets.lean`, `BoundedJump.lean` and `NonVacuous.lean`; the rows on these three files (marked †) are therefore *not* independent.
- **Object:** the 23 modules in `formal/` at commit `d1d0efd`, compared with `paper/manuscript.tex` at the same commit. Afterwards `NonVacuous.lean` was strengthened (see "Changes").
- **Question:** Lean checks the proofs. It does not check that a definition says what the paper says, or that hypotheses can be satisfied. This audit is about the second point only.

## What was checked, and how

| check | result |
|---|---|
| All 23 modules compiled one by one from sources identical to the repository, in a separate copy | no errors, no warnings |
| `#print axioms` for 487 theorems (all files except `NonRoundRing`) and for the six main theorems of `NonRoundRing` | only `propext`, `Classical.choice`, `Quot.sound` |
| `sorry`, `axiom`, `native_decide` in the sources | none |
| Every definition that occurs in the statement of a headline theorem, directly or through another definition. The list was computed by a Lean script from the compiled files (92 names). Each was read and compared with the text | table below |
| Hypotheses that can be satisfied: by a lemma in the repository, by a scratch lemma (compiled, not in the repository), or by hand | column "witness" |
| Mathlib conventions (`⊤` in `ContDiff`, `⊤` in `ℝ≥0∞`, subtraction in `ℕ`, `arg`/`log`/`deriv` outside their domain, `ncard` of infinite sets) | one error, M1, already repaired; one harmless remark, M8 |

Not done: `lake build` in the repository by the auditor; `#print axioms` for the auxiliary lemmas of `NonRoundRing`; one lemma with a `_root_` name (`IsSquare4.rot`) was not printed. The paper proofs were not refereed.

## Mismatches, most serious first

**M1. `ActionFilter.IsAreaDiffeo` was empty of content (repaired).** The smoothness condition was `ContDiff ℝ ⊤`. In the present Mathlib this means *real analytic*; `C^∞` is `ContDiff ℝ ∞`. An analytic map that is the identity near infinity is the identity. Scratch lemmas (compiled) prove this for the old definition: every admissible `φ` is `id`, and every `φ` with `IsLimit φ U` is the identity on the disc of radius 2.
- *Consequence.* `limit_square`, `action_filter`, `finite_linkage`, `small_areas`, `universal_filter` and `square_of_quiet_approximation` spoke only about the unit circle, and the hypothesis `ActionBound` was provable outright.
- *History.* Present since the first version of the file (`6d02ed2`, 23 December 2026), still in `fdfc4fd`, repaired in `1f20310` the same day. In between, the remark in `paper/theorem_17_1_audit.md` that `ActionBound` states exactly Theorem 17.1 was wrong in effect.
- *What was not affected.* The paper proofs. The Lean proofs did not change either; they now apply to the intended class.
- *Now.* `NonVacuous.lean` proves that the corrected class contains maps that send the unit circle to a curve that is not a circle.
- *Still open by nature.* `ActionBound` is Theorem 17.1 of the paper, taken as a hypothesis. Lean gives no evidence for it except for `φ = id`.

**M2. `cor:dich` (label [i]; also the first half of `cor:onesided` and `thm:verdict`): the length statement is not in Lean.** The text says that a monotone arm of infinite length inscribes a square. `spiral_dichotomy` and `inscribes_of_spiral` have instead a condition on `ρ(u+N) < 0.9 ρ(u)`. The step "fast decay implies finite length" is only on paper. *Patch P3 proves it.*

**M3. `thm:genfilter`(3) and `cor:star`, second sentence: the Lean statements are weaker than the text.** In the text `|𝒜|` is the distance from `πℤ`.
- `universal_filter` bounds `|alt|` only for the given lift.
- `square_of_quiet_approximation` assumes `|alt t| < ε/2` for *all* close lifts; the text assumes it for one.

*Patch P2 closes both.*

**M4. `thm:gapext`(2) and (4).**
- (2): `gap_extremum` requires the margin at all points `x₀+d`, `|d| ≤ L s₁`. This forces `2 L s₁ < s₀`. The text requires it only at `x₀`. The Lean hypotheses can be satisfied (scratch lemma, `L = 1/100`), but the theorem is weaker. *Patch P1 closes it.*
- (4): the text speaks of any strip. `cap_square` has a straight lower strand, a vertical cut, and the maximum of `g` over `[L − g(L), L]`. *The text needs "over a straight strand".*

**M5. Embeddedness.** The second sentence of `thm:F` (embedded arc, number of turns) is not in Lean, though the table says [i] for the whole theorem. "Embedded" in `thm:O` is in Lean, but in `TrimCurve.lean` (`path_injective`, `path_proper`, `range_path`), not in `Coil.lean`.

**M6. `thm:fourfold`.** The text lets the curve enter on one side and leave on the other. `fourfold_ring` has the direction from outside to inside only. The other one follows by reversing time and reflecting, on paper.

**M7. Table row of `thm:sink`, "square-free and odd: [i]".** Lean counts the squares of the cut-off sink (`sink_index_odd`). That this number has the parity of the index `W` uses `thm:index`(3), which is [ii].

**M8. Harmless differences.**
- `coil_inscribes` gives parameters in `[a,b]`; the text gives a smaller interval. Restricting the arm yields it.
- `trimming` asks for condition (NR) for all `k` and for infinitely many discs; the text asks for all large `k`. Dropping finitely many discs yields it. `sink_law` has the same difference.
- `robust_zero` has a redundant continuity hypothesis on `W` and is only the existence part of `thm:B` (the table says so).
- `symmetric_even` uses `ncard`, which is 0 for infinite sets: true there, but without content.
- `spiral_dichotomy` allows any real `N`.
- `splice_inscribes` has a gap hypothesis on all squares of `g_k`; the reduction to it is on paper ("limit step").
- `LeraySchauder*` with `d < 0` is vacuous; it is used with `d ≥ 0` only.

## Table

"Same" means: the same statement as in the paper, up to notation. "Typed" means: a theorem from the literature that enters as an explicit hypothesis.

| file | definition or hypothesis → headline theorem | paper | says what the paper says? | non-vacuous? (witness) | mismatch |
|---|---|---|---|---|---|
| ActionFilter | `IsAreaDiffeo`: `C^∞`, bijective with smooth inverse, area-preserving, compact support | `thm:action`, `thm:jump` | same, since `1f20310` | yes: `twist_isAreaDiffeo`, `exists_twist_not_circle` | **M1** |
| ActionFilter | `ActionBound` with `spread` (= c(φ)), `cost`, `sph`, `IsPrim`, `alt`, `Lift`, `Sq` (typed) | `thm:action` (Theorem 17.1), [ii-s] | same; `alt` is 𝒜 up to sign, the centre terms cancel exactly | class of maps: yes, as above. Truth of the statement: paper only | **M1** |
| ActionFilter | `IsLimit φ U` → `limit_square` | `lem:approx`, `thm:filter` | implies the property in the text; the converse is `lem:approx`, on paper | yes: `IsAreaDiffeo.isLimit` with `exists_isPrim` | **M1** |
| ActionFilter | `action_filter`, `finite_linkage`, `small_areas` | `thm:filter`, `cor:closed`(b),(a) | same | the hypothesis "the curve is square-free" can be satisfied only by a counterexample to Toeplitz' conjecture; inherent in a proof by contradiction. The other hypotheses: yes | – |
| ActionFilter | `universal_filter` | `thm:genfilter`(3) | weaker | as in the previous row | **M3** |
| ActionFilter | `square_of_quiet_approximation` | `cor:star` | weaker (stronger hypothesis) | yes without the smallness of the action | **M3** |
| NonLiouville | monotone arm `c + polar (r u) u`, `r` antitone and positive; `spiral_dichotomy`, `inscribes_of_spiral` | `cor:dich`, `cor:onesided` | condition on decay in place of length | yes (any spiral `r = 1/u`; by hand) | **M2** |
| StripGap | `gap_extremum` (with `BrouwerBox 2`) | `thm:gapext`(2) | weaker | yes (scratch lemma, `L = 1/100`) | **M4** |
| StripGap | `cap_square` | `thm:gapext`(4) | special case of the text | yes (by hand) | **M4** |
| StripGap | `rad`, `ang`, `inner` → `gap_max`, `gap_min`, `ring_gap_max`, `margin_needed` | `thm:gapext`(1),(3) and rings | same; `rad` is increasing on `(0,1]`, so every radius with values in `(1, 2.37]` has this form | yes (by hand) | – |
| NonLiouville | `fermat_spiral_no_square` | `thm:F` | first sentence only | no hypotheses | **M5** |
| Coil, TrimCurve | `d`, `pt`, `coil T` (= Γ_T), `IsSquare4` → `coil_square_free`; `ρ₀`, `path` → `path_injective`, `path_proper`, `range_path` | `thm:O` | same, both files together | only `T > 0` | **M5** |
| FourfoldRing, FourfoldCurve | `Family`, `E7`, `box`, `pt`, `rot`, `om`, `lg`; `LeraySchauderE E7` (typed, dimension 7) → `swept_ring`, `fourfold_ring` | `thm:fourfold` | one direction; the typed hypothesis is a true theorem in finite dimension | yes: `exists_family`; constants `η = 1/40`, `w = 1`, `κ = 1/4` by hand | **M6** |
| SinkCount | `vtx`, `arc n`, `squaresI`, `squaresIII` → `sink_count`, `sink_index_odd` | `thm:count`, `thm:sink` | same as `thm:count`; `ncard = 3` implies finite | only `n ≥ 20` | **M7** (table row only) |
| SinkFree, SinkCheck | `T`, `E₁`, `E₂`, `D₁`, `germ` → `plain_sink_free`, `sink_free` | `thm:sink` | same; the constants were compared by hand with `μ = (15+5i)/17`, `ω = (−4+3i)/5` | yes: `X k = E₁`; `coilEdge` | – |
| SinkFree | `place`, `coilEdge` → `coil_sink_free` | `thm:coilsink` | same (square-freeness only; index as in M7); `place` is a similarity with factor `√29/310` | no hypotheses | – |
| InscribedSquare | `Plane`, `sqd`, `T`, `JordanCurve`, `IsSquare4`, `InscribesSquare`, `Toeplitz` | the conjecture | same. `Plane` has the maximum metric, but lengths go through the Euclidean `sqd`; `IsSquare4` is counter-clockwise and non-degenerate, and every square has such a labelling | yes: `coil`, `circ` (by hand) | – |
| InscribedSquare | `toeplitz_of_noncollapsing`, `square_of_limit` | `lem:limit` and the reduction | same | the hypothesis of the reduction is open, by nature | – |
| InscribedSquare | `IsTrap` → `no_trap_of_bounded_turning`, `trap_one_isSquare`, `modulus_pos` | `lem:trap`, `thm:A` | same (geometric part of `thm:A`) | yes (by hand) | – |
| InscribedSquare | `side_of_central`, `side_through_centre` | `prop:sector` | same (the two bounds) | yes (by hand) | – |
| InscribedSquare | `BrouwerBox n` (typed; used for `n` = 2, 3, 4, 5) → `robust_zero` | `thm:B` | Brouwer's theorem for the cube; existence part of `thm:B` | yes: the zero map (by hand) | M8 |
| NonLiouville | `LeraySchauder (1/10)` (typed, dimension 3) → `coil_inscribes` | `thm:S` | same | yes (by hand) | M8 |
| NonLiouville | `squares_collapse`, `parameters_collapse` | `thm:N` (N1) | same (first part of (N1)) | yes (by hand) | – |
| Coil | `Rt`, `Rect4` → `coil_rectangle_free` | `thm:coilrect` | same: side ratio in `[3/5, 5/3]`, conclusion `A = B` | only `T > 0` | – |
| RingCoil | `LeraySchauder4` (typed) → `ring_inscribes` | `thm:ring` | same | yes (scratch lemma) | – |
| LocalIndex | `AllIn`, `SquareAt` → `excision`, `inscribes_of_escaping`, `sink_law`, `even_sinks` | `thm:index`(4), `cor:sinks` | same; the parities are hypotheses, and the paper says so | yes (by hand) | M8 |
| LocalIndex | `TypeI`, `TypeIII`, `rotScale`, `reflScale` → `typeI_equiv_typeIII`, `…_reflect`, `symmetric_even` | `thm:van` | same (exchange of types) | yes: germs with this symmetry (by hand) | M8 |
| Insertions | `LocallyFlat`, `Separated`, `stage`, `nor`, `tan'` → `separated_insertions` | `thm:insert`(2) | first sentence, same; regular `C¹` curves are locally flat | yes (by hand) | – |
| Insertions | `splice_inscribes`; `cr`, `sweep` → `area_identity` | `prop:splice`, `eq:area` | limit step; same | yes (by hand) | M8 |
| Trimming, TrimCurve, TrimmingTheorem | `sim`, `Phi`, `Coils`, `trimmed`, `glued`, `RectifiableToeplitz` (typed; `cor:LR`) → `glue`, `trimmed_curves`, `trimmed_length`, `trimming` | `thm:trim` | same | on paper only: the sink with coils closed up. **No Lean witness for `Coils`** | M8 |
| StripGap | `eqs`, `frame`, `BrouwerBox 4` → `thin_strip`; `poincare_miranda` | `thm:strip` | same | yes (scratch lemma) | – |
| StripGap | `vertex_sweep` | `thm:sweep` | limit step | yes (by hand) | – |
| Resonance | `strand`, `BrouwerBox 3` → `resonant_crossing` | `thm:rescross` | same | yes: constant radii (by hand) | – |
| Resonance | `alternating_identity`, `cone_separation` | `eq:alt4`, `cor:closed`(c) | same; `κ ≤ 1/2`, `q = 1/8` recomputed | yes | – |
| CoilCap | `resonant_path`, `resonant_cap` | `thm:cap`(1) | same | yes (by hand) | – |
| ManyTurns | `alt4`, `arm`, `turn`, `BrouwerBox 5` → `many_turn_square` | `lem:multiturn` | same, with weak inequalities (slightly stronger) | yes (by hand) | – |
| ManyTurns | `phase_square'` (with `BrouwerBox 5`) | `thm:phase`(1) | same | yes: `ε = 1`, `R = 216000`, `p = 1/72000`, `N = 216000` (scratch computation) | – |
| ManyTurns | `excess`, `Centred` → `no_centred_square`, `no_centred_square_convex` | `thm:phase`(2), `thm:free` | centred part only; the paper says so | yes (by hand) | – |
| NonRoundRing | arm `g(t)·e^{−τ(t)}` → `slow_ring_lipschitz`, `slow_ring`, `slow_ring_rho`, `homothetic_ring` | `cor:homothetic` | same; no typed hypotheses | yes: every non-constant positive periodic `C²` function (by hand) | – |
| NonRoundRing | `tangentDist` → `nonround_gap`, `nonround_gap_signs` | proof of `cor:homothetic` | same: `g²/√(g²+g'²)` is the distance of 0 from the tangent | yes, as in the previous row | – |
| Packets † | `grid_stabilisation`, `grid_stabilisation_hausdorff` | `prop:grid` | same | yes (by hand) | – |
| Packets † | `LongGap`, `layer` → `disc_packet`, `packet_short_gaps` | `cor:packet`(1),(2) | same; the property of the winding function `W` and "nowhere dense" are hypotheses, and the paper says so | yes (by hand) | – |
| BoundedJump † | `jump`, `JumpLt`, `HasAction`, `NearMod` → `bounded_jump`, `bounded_jump_canonical` | `thm:jump` | same, with `ActionBound` or `HasAction` (content of `thm:canon`) as hypothesis | yes: `bounded_jump_hypotheses`, for a curve that is not a circle; without `ActionBound` | – |
| several | `polar`, `strand`, `toC`, `pl`, `JordanCurve.toFun` | notation | polar coordinates and the identification of `ℝ×ℝ` with `ℂ`; `‖toC p − toC q‖` is the Euclidean distance | – | – |
| NonVacuous † | `flat`, `ang`, `twist` → `twist_isAreaDiffeo`, `exists_twist_not_circle`, `bounded_jump_hypotheses` | `sec:lean`, "A correction" | same, after the change below | no hypotheses | – |

Definitions that occur only inside proofs (for example the box lists in `SinkCheck`, or `qq`, `Near`, `Admissible`, `Slow`) are not in the table: an error there cannot change what a theorem says.

"By hand" is the weakest kind of witness: an example was checked on paper, not in Lean. M1 was an error of the kind that such a check can miss.

## Changes and patches

**Changed in the repository:** `NonVacuous.lean`. The earlier `exists_twist` only proved that the image is not the *unit* circle, while the manuscript says "not a circle". New: `exists_twist_not_circle` (the twist fixes `−1`, `i`, `−i` and moves another point off the unit circle, so no circle contains the image). `bounded_jump_hypotheses` now excludes every circle. Compiled without warnings, the three standard axioms only.

**Proposed, and now applied** in the repository together with the five changes of the text (each compiled in the separate copy; standard axioms only):

| patch | file | effect |
|---|---|---|
| P1 | `StripGap.lean` | `gap_extremum` with the margin at `x₀` only (M4) |
| P2 | `ActionFilter.lean` | `universal_filter` and `square_of_quiet_approximation` with the distance from `πℤ` (M3); `BoundedJump` and `NonVacuous` still compile |
| P3 | new `ArmLength.lean` | `arm_finite_length`, `inscribes_of_infinite_arm`: arms of infinite length (M2); needs an entry in `lakefile.toml` |

**Proposed changes of the text:**
1. `cor:dich`, `cor:onesided`, `thm:verdict`: cite `inscribes_of_infinite_arm` if P3 is adopted; otherwise say that the length step is on paper.
2. List the second sentence of `thm:F` under "Not formalised"; cite `TrimCurve.lean` for "embedded" in `thm:O`.
3. `thm:gapext`(2): name the interval, `(1+L²)s₀ ≤ g ≤ (1−L²)s₁` on `[x₀−s₁, x₀]`, margin for `s ∈ [s₀, s₁]`. (4): "over a straight strand".
4. Table row of `thm:sink`: "square-free, odd number of squares of the cut-off sink: [i]".
5. `thm:fourfold`: one clause on the direction.
