# Handoff after Round 7

State of the branch `claude/determined-allen-yg0zgb` on 24 December 2026. Toeplitz's conjecture is **open**; nothing here decides it.

## Where to read

| file | content |
|---|---|
| `paper/SUMMARY.md` | results of all rounds, newest first, with labels |
| `paper/manuscript.pdf` / `.tex` | full text; Part VII is Section 19; status in Tables 1, 2; open cases in Tables 8, 9 and Section 21 |
| `RESEARCH_LOG.md` | what was tried, also what failed; Round 7 from Section 51 |
| `reviews/` | reports of independent AI referees and the audit of the Lean statements |
| `paper/theorem_17_1_audit.md` | Theorem 17.1: findings, quotations, repairs |
| `formal/` | Lean 4 (`lake build`); no `sorry`, only the three standard axioms |
| `code/round7_lab/README.md` | experiments of this round |
| `refs/` | list of sources and theorem locations; `refs/fetch.sh` downloads the texts (not in git) |

## What changed in Round 7

1. **Theorem 17.1** passed an independent AI referee. It still needs a human specialist in Floer theory.
2. **Quiet approximation (⋆) is false** for general curves (Corollary 19.5). For square-free curves it is equivalent to the conjecture, so it is not a smaller step.
3. **Constant speed is settled for C² shapes in thin rings**, except for thin rings of parallel turns that are not round (Remark 19.13), and for round turns below the threshold wN = 2R, where a ring really has no squares.
4. **Homothetic packets** of Lipschitz fourfold shape in a square-free curve are round, and many fractal shapes are excluded (Theorems 19.20, 19.21).
5. **A Lean definition was empty** (`IsAreaDiffeo` asked for analytic maps). It is corrected, and `NonVacuous.lean` guards against a repetition.

## Claims of the Round 7 plan that turned out wrong

- Degree and tube area do not give persistence *with the action*; a Floer argument is needed (Proposition 19.4).
- The threshold for constant speed is wN = 2R, not 4R.
- The exit trap does not exist, at least for wN ≤ R/4; only a corridor (Theorem 19.8, Corollary 19.9, Proposition 19.10).
- Convergence of sets plus small symmetric difference is not enough for Theorem 18.1; parametrised convergence is needed.
- Shortest curves in annuli do not have bounded turning.
- The slope of the spectral function gives no contradiction: slope 0 at π/2 fits all known properties.
- 1608.05749 is not the paper of Buhovsky–Humilière–Seyfaddini (1808.09790 is).

## Best next steps

0. **From the approximations to the curve.** Proposition 19.17 finds the blocks on γ_n. Theorems 19.20 and 19.21 need arcs of γ itself; squares on γ_n may shrink to a point. For shortest curves, Proposition 19.19(2) compares the numbers of crossings with segments. Is that enough to find arcs of γ near the layers?
1. **Layers that are not homothetic.** Proposition 19.17 gives, on approximations of a square-free curve, blocks of many nested layers of comparable area. Theorems 19.20 and 19.21 need homothetic layers. The proof of 19.21 uses only four levels near one square, so try: nested layers whose *differences* are small compared with the oscillation of the shape at some scale. Then all four curves look like one shape at this scale, whatever their arrangement.
2. **Every continuous shape.** Show that a function h on ℝ for which no four climbers meet stably is affine. This would remove the condition on peaks and valleys. Cases done: h with a strict local maximum and minimum; shapes that are C³ off finitely many points (Corollary 19.22(3), by another argument); h monotone on an interval (there only affine and logarithmic pieces survive; not written up).
3. **Parallel turns** (Remark 19.13): compute the next term of the determinant. The leading term can vanish.
4. **Linkage through arcs between discs (O1′).** By Proposition 19.16 these arcs must wind at least 4^k/k² times at infinitely many scales.
5. **Specialist review** of Section 17 and Proposition 19.4.

## Practical notes

- Lean: toolchain in `formal/lean-toolchain`; Mathlib is pinned in `lake-manifest.json`. A clean build takes about two minutes after Mathlib is there.
- Paper: run `pdflatex manuscript.tex` three times in `paper/`.
- Python: `numpy`, `mpmath`, `matplotlib`, and `python-flint` for Experiments 2 and 3. The exact square finder is `code/square_finder` (Rust, `cargo build --release`).
- The agent types and MCP servers named in the Round 7 plan did not exist in this environment. General agents with a clean context did their work.
