"""Find a minimal set of 3-AP equations (2x_b = x_a + x_c) implying a given coincidence x_u = x_v."""
from fractions import Fraction as F
from periodic_tools import parse, truncation, sparse_ok, linear_ok
import sys

def in_rowspace(rows, target, n):
    # Gaussian elimination: is target in span(rows)?
    basis = []  # list of (pivot, row)
    def reduce(r):
        r = r[:]
        for piv, b in basis:
            if r[piv] != 0:
                f = r[piv] / b[piv]
                r = [x - f * y for x, y in zip(r, b)]
        return r
    for row in rows:
        r = reduce(row)
        piv = next((i for i, x in enumerate(r) if x != 0), None)
        if piv is not None:
            basis.append((piv, r))
    t = reduce(target)
    return all(x == 0 for x in t)

def eqrow(e, idx, n):
    r = [F(0)] * n
    b, a, c = e
    r[idx[b]] += 2; r[idx[a]] -= 1; r[idx[c]] -= 1
    return r

s = sys.argv[1]; u = eval(sys.argv[2]); v = eval(sys.argv[3]); L = int(sys.argv[4]) if len(sys.argv) > 4 else 2
p, E = parse(s)
V, edges, R = truncation(p, E, L)
for LL in (5, 6):
    VV, ee, _ = truncation(p, E, LL)
    print(f"L={LL}: linear={linear_ok(ee)} sparse={sparse_ok(VV, ee)}")
idx = {x: i for i, x in enumerate(V)}; n = len(V)
target = [F(0)] * n; target[idx[u]] = F(1); target[idx[v]] = F(-1)
cur = list(edges)
assert in_rowspace([eqrow(e, idx, n) for e in cur], target, n), "not implied"
changed = True
while changed:
    changed = False
    for e in list(cur):
        trial = [f for f in cur if f != e]
        if in_rowspace([eqrow(f, idx, n) for f in trial], target, n):
            cur = trial; changed = True
verts = sorted({x for e in cur for x in e})
print(f"minimal forcing set: {len(cur)} equations on {len(verts)} vertices")
for e in cur:
    print("  mid", e[0], "of", e[1], e[2])
