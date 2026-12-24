# Handoff after Round 9

State of the branch `claude/determined-allen-yg0zgb` on 24 December 2026. Toeplitz's conjecture is **open**; nothing here decides it.

## Where to read

| file | content |
|---|---|
| `paper/SUMMARY.md` | results of all rounds, newest first, with labels |
| `paper/manuscript.pdf` / `.tex` | full text; Part IX is Section 21; status in Tables 1, 2, 3, 4; open cases in Tables 10, 11, 12, 13 and Section 23 |
| `RESEARCH_LOG.md` | what was tried, also what failed; Round 9 from Section 67 |
| `reviews/` | reports of independent AI referees (Round 9: `round9_referee_m.md` to `_s.md`; `_r` is the audit of the new Lean statements) |
| `formal/` | Lean 4 (`lake build`); no `sorry`, only the three standard axioms |
| `code/round9_lab/README.md` | experiments of this round, with what is certified and what is not |
| `refs/` | list of sources and theorem locations; `refs/fetch.sh` downloads the texts (not in git) |

## What changed in Round 9

1. **Exits of thick round packets.** Fermat arms of 3¾ turns cannot be joined within the ratio 1+√2 (Theorem 21.5, Lean). An ordered arc after a packet of N turns makes ≥ cN turns in every later doubling of |z|² (Theorem 21.21, Corollary 21.22, Lean). Hence no concentrated area at small scales on ordered graphs that reach a fixed distance (Corollary 21.38).
2. **One packet with its exit is never enough** for a contradiction: strands with doubly exponential convergence (Theorem 21.30).
3. **Proposition 20.37 rings are not action-safe when taken alone** (Proposition 21.43), but they force their exits to wind (Theorem 21.50).
4. **Foliations:** more classes than Lipschitz; merely continuous ones are open.
5. **Coils:** the shape of single ordered coils that carry area is known (Corollary 21.57); (O1′) is not closed.

## Claims of the Round 9 plan that turned out wrong or different

- "Every exit path hits the barrier F(F_N) or keeps winding at Fermat pitch": no. An arm can run back close beside itself through the core and along the other arm (numerical, N ≤ 10). A proof must exclude this case separately.
- "The corridor is an outward cascade that cannot end in a bounded curve": true for ordered arcs, and no cascade is needed: one fixed pattern of turns works at all distances, without accumulation of errors.
- "The core is an obstruction": not for Fermat's core at 0. The outer exit carries the argument.
- "Changing-gap rings are action-safe": no, not alone.
- "Closing Stage 1A closes the linked coils": no. The coils are in discs that shrink, and coils with doubly exponential convergence have no squares.
- "0.1547 is s_max/diam": it is s_max divided by the radius of the enclosed disc; s_max/diam of that polygon is 0.0204.
- A guess of ours was wrong too: geometric convergence to a circle always has squares if there are enough turns (Theorem 21.28).

## Best next steps

1. **Double strands.** Two arms in a corridor narrower than half of the pitch, joined by hairpins at both ends of a Fermat packet. Remark 21.14 shows why three vertices on the turns do not suffice. Look for squares with two vertices on each side of the strand, or for a construction.
2. **Back-running without order of the radius** (Remark 21.41): replace the hypothesis "ω-increasing" by a bound for the back-running alone. Lemma 21.8 loses control after T^(1/3).
3. **Trimming** of a general coil with doubly exponential convergence: does the shortened coil have squares?
4. **Continuous translated layers** y = f(x)+c with f of unbounded variation on every interval: is f affine? The gain in the proof of Theorem 20.50 disappears here.
5. **Specialist review** of Section 17 and Theorems 21.21, 21.32, 21.38, 20.28, 20.50.
6. **Lean:** Theorem 21.32 and Corollary 21.38; the propagation lemma 20.51 with Theorem 20.43.

## Practical notes

- Lean: toolchain in `formal/lean-toolchain`; Mathlib is pinned in `lake-manifest.json`. A clean build takes about four minutes after Mathlib is there.
- Paper: run `pdflatex manuscript.tex` three times in `paper/`.
- Python: `numpy`, `mpmath`, `sympy`, `matplotlib`, `python-flint`. The exact square finder is `code/square_finder` (Rust, `cargo build --release`); `s4_*` needs it.
