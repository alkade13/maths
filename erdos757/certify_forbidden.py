"""Rigorous certificates that given 3-uniform configurations cannot occur in the 3-AP hypergraph of a (4,5)-set.
For every midpoint orientation (injective midpoints) we exhibit a forbidden linear relation that lies in the
Q-row-space of the AP equations 2x_b - x_a - x_c = 0 (verified exactly with Fractions); hence it holds at EVERY
real solution, so no real (4,5)-set realizes the configuration with that orientation.
Forbidden relations: x_u - x_v (coincidence); x_a + x_b - x_c - x_d with {a,b},{c,d} disjoint (additive quadruple);
two 3-AP relations (given or implied) whose triples share two vertices (two 3-APs inside a 4-set)."""
from fractions import Fraction as F
from itertools import product, combinations
import random

def rref_basis(rows, n):
    basis = []
    for row in rows:
        r = reduce_vec(row, basis)
        piv = next((i for i, x in enumerate(r) if x != 0), None)
        if piv is not None:
            inv = 1 / r[piv]; r = [x * inv for x in r]
            basis = [(p, [a - b[p] * c for a, c in zip(b, r)] if b[piv] != 0 else b) if False else (p, b) for p, b in basis]
            basis.append((piv, r))
    return basis

def reduce_vec(v, basis):
    v = v[:]
    for piv, b in basis:
        if v[piv] != 0:
            f = v[piv] / b[piv]
            v = [x - f * y for x, y in zip(v, b)]
    return v

def in_span(v, basis):
    return all(x == 0 for x in reduce_vec(v, basis))

def certificate(n, E, mids):
    rows = []
    for e, b in zip(E, mids):
        r = [F(0)] * n; r[b] += 2
        for v in e:
            if v != b: r[v] -= 1
        rows.append(r)
    B = rref_basis(rows, n)
    vec = lambda d: [F(d.get(i, 0)) for i in range(n)]
    for u, v in combinations(range(n), 2):
        if in_span(vec({u: 1, v: -1}), B):
            return ("coincidence", (u, v))
    for a, b, c, d in combinations(range(n), 4):
        for (p, q), (r, s) in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))):
            w = {p: 1, q: 1}; w[r] = w.get(r, 0) - 1; w[s] = w.get(s, 0) - 1
            if in_span(vec(w), B):
                return ("quadruple", (p, q, r, s))
    aps = []
    for b in range(n):
        for a, c in combinations([x for x in range(n) if x != b], 2):
            if in_span(vec({b: 2, a: -1, c: -1}), B):
                aps.append(frozenset((a, b, c)))
    for t1, t2 in combinations(set(aps), 2):
        if len(t1 & t2) >= 2:
            return ("two APs in a 4-set", (tuple(sorted(t1)), tuple(sorted(t2))))
    return None

CONFIGS = {
 "AG(2,3)-2 (n=7)": (7, [(0, 1, 4), (0, 2, 5), (1, 3, 5), (0, 3, 6), (2, 4, 6)]),
 "two crossing 3-stars (n=8)": (8, [(0, 1, 6), (2, 3, 6), (4, 5, 6), (0, 2, 7), (1, 4, 7), (3, 5, 7)]),
 "n=9 m=7 (3^6 1^3)": (9, [(0, 1, 6), (2, 3, 6), (0, 2, 7), (1, 4, 7), (0, 5, 8), (1, 2, 8), (6, 7, 8)]),
 "3x3 grid (n=9)": (9, [(0, 1, 6), (2, 3, 6), (0, 4, 7), (2, 5, 7), (1, 5, 8), (3, 4, 8)]),
 "two Pasch sharing a pair (n=10)": (10, [(0, 1, 8), (2, 3, 8), (4, 5, 8), (6, 7, 8), (0, 2, 9), (1, 3, 9), (4, 6, 9), (5, 7, 9)]),
 "n=10 m=8 (4,3^5,2,1^3)": (10, [(0, 1, 7), (2, 3, 7), (0, 2, 8), (1, 3, 8), (4, 7, 8), (0, 3, 9), (1, 5, 9), (6, 7, 9)]),
 "n=10 m=8 a (3^4 2^6)": (10, [(0, 1, 6), (0, 2, 7), (1, 3, 7), (0, 3, 8), (2, 4, 8), (5, 6, 8), (2, 6, 9), (4, 5, 9)]),
 "n=10 m=8 b (3^4 2^6)": (10, [(0, 1, 6), (0, 2, 7), (1, 3, 7), (0, 4, 8), (2, 3, 8), (5, 6, 8), (2, 6, 9), (4, 5, 9)]),
 "n=10 m=7 (3 2^9)": (10, [(0, 1, 6), (0, 2, 7), (1, 3, 7), (0, 4, 8), (2, 5, 8), (3, 5, 9), (4, 6, 9)]),
}

if __name__ == "__main__":
    import sys
    for name, (n, E) in CONFIGS.items():
        kinds = {}
        n_or = 0
        for mids in product(*E):
            if len(set(mids)) < len(mids):
                kinds["shared midpoint"] = kinds.get("shared midpoint", 0) + 1
                continue
            n_or += 1
            cert = certificate(n, E, mids)
            if cert is None:
                print(f"  !! {name}: orientation {mids} has NO certificate (possibly realizable)")
                kinds["UNCERTIFIED"] = kinds.get("UNCERTIFIED", 0) + 1
            else:
                kinds[cert[0]] = kinds.get(cert[0], 0) + 1
        print(f"{name}: {n_or} orientations with distinct midpoints; certificates: {kinds}", flush=True)
