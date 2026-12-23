# ac_search — rank-2 Andrews–Curtis search engine

Build (Rust ≥ 1.75, crates `rayon`, `rustc-hash` from crates.io):

    cargo build --release

Modes (`target/release/ac_search MODE ...`):

* `greedy   --src r1,r2 (--trivial | --tgt q1,q2) [--aut] --cap N --budget M`
  best-first search by total length (Shehper et al.'s greedy search, with canonicalisation).
* `sublevel --src r1,r2 (--trivial | --tgt q1,q2 ...) [--uni] [--aut] --cap N --budget M`
  bottleneck (minimax) search: settles states in nondecreasing order of the maximal total
  length along the discovery path.  With `--uni` only the sources are expanded; the targets
  are membership tests — exhaustion without a hit proves that the *sublevel component*
  (all states reachable through states of total length ≤ cap) of the source contains no
  target.  `--aut` (signed generator permutations) is only allowed with `--trivial`.
* `canon --src r1,r2` print the canonical form.

Words: `x y` generators, `X Y` inverses.  States are pairs of cyclic words modulo rotation,
relator inversion and swap (all AC-realisable).  Moves are all *rotation products*
`r_i ← cycred(rot(r_i,a)·rot(r_j^{±1},b))`, a superset of the GS substitution moves.

Output is a path of canonical states; `emit_cert.py` expands it into elementary AC1/AC2/AC3
moves and `../verifier.py` checks the certificate independently:

    ./target/release/ac_search greedy --src xyxYXY,xxYYY --trivial --aut --cap 20 --out ak2.path
    python3 emit_cert.py ak2.path --initial xyxYXY,xxYYY --trivial --aut --out ak2.json
    python3 ../verifier.py ak2.json

Other scripts: `bench.sh` (benchmarks), `family_ms_ak.py` (parametric certificates for
MS(n, y⁻¹x²y⁻¹) ~ AK(n)), `ms_sweep.py` (Miller–Schupp classification sweep),
`pysearch.py` (independent pure-Python reference search), `runs/` (logs of frontier runs).
