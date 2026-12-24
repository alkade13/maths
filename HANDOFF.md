# Handoff after Round 8

State of the branch `claude/determined-allen-yg0zgb` on 24 December 2026. Toeplitz's conjecture is **open**; nothing here decides it.

## Where to read

| file | content |
|---|---|
| `paper/SUMMARY.md` | results of all rounds, newest first, with labels |
| `paper/manuscript.pdf` / `.tex` | full text; Part VIII is Section 20; status in Tables 1, 2, 3; open cases in Tables 9, 10, 11 and Section 22 |
| `RESEARCH_LOG.md` | what was tried, also what failed; Round 8 from Section 61 |
| `reviews/` | reports of independent AI referees (Round 8: `round8_referee_a.md` to `_i.md`) and the audit of the Lean statements |
| `formal/` | Lean 4 (`lake build`); no `sorry`, only the three standard axioms |
| `code/round8_lab/README.md` | experiments of this round, with what is certified and what is not |
| `refs/` | list of sources and theorem locations; `refs/fetch.sh` downloads the texts (not in git) |

## What changed in Round 8

1. **Gap 1 is closed.** With level curves of a Riemann map the layers of the approximations are layers of γ (Theorem 20.2). With polygons they need not be.
2. **Round thin rings:** two opposite arms alone have no squares; if they make at least 2¼ turns, what joins them creates squares unless it winds a lot (Theorems 20.22, 20.25). Isolated rings with monotone radius and cones of opening ≤ ½ carry no concentrated area (Corollary 20.29).
3. **Thin rings do not force roundness** (Proposition 20.37): the hoped-for theorem on thin rings of parallel turns is false in general. It is true if the gap repeats, or if wN is large and the gap changes slowly.
4. **Shapes of homothetic packets:** no symmetry and almost no smoothness needed any more (Theorem 20.43, Corollary 20.47). For very rough shapes there is a simple criterion: three steep climbs and one flat place (Proposition 20.48).
5. **Linked coils:** the area is located (Proposition 20.53).

## Claims of the Round 8 plan that turned out wrong or different

- "The sweep over the bridge angle gives a square on γ": no. On Fermat's spiral there is a square at every angle, and none on the spiral.
- "wN > 2R together with grid stabilisation closes all thick round packets": no. Fermat's law has nearly constant speed on every thin part and has no squares (Proposition 20.21).
- "Infinitely many linked coils sustain the action only if the transit arcs make a dense packet": not a consequence of the action argument; single coils can carry the area.
- "Thin rings of parallel turns that are not round contain squares": true for gaps that repeat, false in general.
- "Inscribed polygons are good approximations for the transfer of layers": they are worse than conformal curves; they can have spurious layers.
- "Conformal pruning gives fewer squares with large action": the numbers are the same.
- An expectation of ours was also wrong: a radial segment that is twisted in a thin ring, with increasing radius, forward by more than four turns and back always gives a square (Corollary 20.29).

## Best next steps

1. **Thick round packets.** How do the arms enter and leave a thick round packet without squares? Theorem 20.22 treats a thin ring with free outer end. Try the same family of squares (three vertices on the packet, one on the passage) for Fermat's law cut at both ends: Theorem 20.22(a) with κ = 0 already applies to every return arm with bounded winding.
2. **Turns that are not radially separated** in a thin isolated ring (Remark 20.18). The proof of Theorem 20.28 uses separation only to order the levels.
3. **Very rough shapes** (Remark 20.52): functions whose first order blow-ups are all affine or logarithms and whose second order blow-ups are all polynomials, and shapes with nowhere monotone blow-ups. First thing to try: sharpen Proposition 20.48. It uses only the oscillation of H on the set {s₁ − s₂ + s₃}. What remains are shapes whose oscillation is almost the same at all places of every scale. Is there one with a proof that it has squares, or without squares?
4. **Corollary 20.39 without the condition on the gap:** do all thin arms with wN ≥ C(Γ) around a curve that is not a circle contain squares?
5. **Specialist review** of Section 17, Proposition 19.4 and Theorem 20.28.
6. **Lean:** Theorem 20.28 needs only Poincaré–Miranda in dimension 4 (as `BrouwerBox 4`) and a finite combinatorial descent.

## Practical notes

- Lean: toolchain in `formal/lean-toolchain`; Mathlib is pinned in `lake-manifest.json`. A clean build takes about four minutes after Mathlib is there.
- Paper: run `pdflatex manuscript.tex` three times in `paper/`.
- Python: `numpy`, `mpmath`, `sympy`, `matplotlib`, `python-flint`. The exact square finder is `code/square_finder` (Rust, `cargo build --release`); `s4_*` needs it.
