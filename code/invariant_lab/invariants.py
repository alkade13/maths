#!/usr/bin/env python3
"""Track A invariant laboratory (stdlib only).

Candidate invariants I(r1, r2) of rank-2 relator pairs:

  I1  |det E|, E = exponent-sum matrix.          AC-invariant (proof in RESEARCH_LOG.md, Lean:
      formal/AndrewsCurtis/Invariants.lean).  COLLAPSES: = 1 for every presentation of a
      perfect group, in particular of the trivial group.
  I2  finite-quotient AC-orbit signature: for a finite group G, the function
      phi -> [orbit of (phi r1, phi r2) == orbit of (phi x, phi y)] on Hom(F2, G) = G^2,
      where orbits are AC-orbits in G^2 (conjugators from G).  AC-invariant by transport
      of moves along phi.  Reported as the number of mismatching phi.
  I3  number of phi in Hom(F2,G) for which (phi r1, phi r2) normally generates phi(F2)
      (homotopy-type invariant; included as a control).
  C1  total relator length -- NOT invariant (negative control for the stress harness).

Run `invariants.py table` for the evaluation table and `invariants.py stress` for the
randomised AC-walk drift test (10,000 walks by default).
"""
import json
import random
import sys

from benchmarks import BENCHMARKS
from finite_groups import ac_orbits, standard_groups


def inv(w):
    return w[::-1].swapcase()


def reduce(w):
    out = []
    for c in w:
        if out and out[-1] == c.swapcase():
            out.pop()
        else:
            out.append(c)
    return "".join(out)


def expsum(w):
    return (w.count("x") - w.count("X"), w.count("y") - w.count("Y"))


def I1_det(rels):
    (a, b), (c, d) = expsum(rels[0]), expsum(rels[1])
    return abs(a * d - b * c)


class FiniteSignature:
    def __init__(self, G):
        self.G = G
        self.lab = ac_orbits(G)

    def mismatches(self, rels, phis=None):
        G, lab, n = self.G, self.lab, self.G.n
        bad = 0
        phis = phis if phis is not None else [(a, b) for a in range(n) for b in range(n)]
        for (gx, gy) in phis:
            a = G.word(rels[0], gx, gy)
            b = G.word(rels[1], gx, gy)
            if lab[a * n + b] != lab[gx * n + gy]:
                bad += 1
        return bad


def random_move(rels, rng, maxconj=3):
    """One random elementary AC move (AC1, AC2 either side, AC3 with a random word)."""
    r = list(rels)
    i = rng.randrange(2)
    j = 1 - i
    t = rng.randrange(4)
    if t == 0:
        r[i] = inv(r[i])
    elif t == 1:
        r[i] = reduce(r[i] + r[j])
    elif t == 2:
        r[i] = reduce(r[j] + r[i])
    else:
        g = "".join(rng.choice("xXyY") for _ in range(rng.randint(1, maxconj)))
        r[i] = reduce(g + r[i] + inv(g))
    return r


def table(out_json=None):
    sigs = [FiniteSignature(G) for G in standard_groups()]
    rows = []
    header = ["presentation", "trivial?", "len", "I1|det|"] + ["I2:" + s.G.name for s in sigs]
    print(" | ".join(header))
    for name, rels, triv in BENCHMARKS:
        row = [name, "yes" if triv else "no", sum(map(len, rels)), I1_det(rels)]
        row += [s.mismatches(rels) for s in sigs]
        rows.append(dict(zip(header, row)))
        print(" | ".join(str(v) for v in row))
    if out_json:
        json.dump({"columns": header, "rows": rows,
                   "note": "I2 entries = number of homomorphisms phi: F2 -> G (out of |G|^2) whose "
                           "image pair lies in a different AC-orbit of G^2 than (phi x, phi y). "
                           "0 for every AC-trivial presentation."}, open(out_json, "w"), indent=1)


def stress(walks=10000, steps=25, seed=1):
    rng = random.Random(seed)
    sigs = [FiniteSignature(G) for G in standard_groups() if G.n <= 168]
    starts = [("trivial", ["x", "y"]), ("AK(2)", ["xyxYXY", "xxYYY"]), ("AK(3)", ["xyxYXY", "xxxYYYY"]),
              ("P1", ["XyyxYYY", "XXXYxxy"])]
    # a fixed random sample of homomorphisms per group, evaluated at every step
    samples = [[(rng.randrange(s.G.n), rng.randrange(s.G.n)) for _ in range(12)] for s in sigs]
    drift = {"I1": 0, "I2": 0, "C1(total length, control)": 0}
    checked = 0
    for w in range(walks):
        name, rels = starts[w % len(starts)]
        base_det = I1_det(rels)
        base_sig = [[(s.lab[s.G.word(rels[0], a, b) * s.G.n + s.G.word(rels[1], a, b)]) for (a, b) in smp]
                    for s, smp in zip(sigs, samples)]
        base_len = sum(map(len, rels))
        cur = rels
        len_changed = False
        for _ in range(steps):
            cur = random_move(cur, rng)
            if sum(map(len, cur)) > 400:
                break
            checked += 1
            if I1_det(cur) != base_det:
                drift["I1"] += 1
            sig = [[(s.lab[s.G.word(cur[0], a, b) * s.G.n + s.G.word(cur[1], a, b)]) for (a, b) in smp]
                   for s, smp in zip(sigs, samples)]
            if sig != base_sig:
                drift["I2"] += 1
            if sum(map(len, cur)) != base_len:
                len_changed = True
        if len_changed:
            drift["C1(total length, control)"] += 1
    print("walks=%d steps<=%d states checked=%d" % (walks, steps, checked))
    print("drift counts (states for I1/I2, walks for C1):", drift)
    return drift, checked


if __name__ == "__main__":
    if sys.argv[1:2] == ["table"]:
        table(sys.argv[2] if len(sys.argv) > 2 else None)
    elif sys.argv[1:2] == ["stress"]:
        stress(int(sys.argv[2]) if len(sys.argv) > 2 else 10000)
    else:
        print(__doc__)
