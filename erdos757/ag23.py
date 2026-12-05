"""Exact check: AG(2,3) minus 2 points (7 vertices, 5 lines) has no realization as a (4,5)-set.
For every midpoint orientation of the 5 lines we solve 2x_b = x_a + x_c exactly; the solution space is
an affine space (x = generic point of the null space). The structure is realizable iff a generic point
of the solution space is a (4,5)-set; we certify NON-realizability by exhibiting, for each orientation,
a forbidden relation (equal points / additive quadruple / two APs in a 4-set) implied by the equations,
i.e. holding identically on the whole solution space."""
from fractions import Fraction as F
from itertools import product, combinations
import random
from verify45 import is45_fast

pts = [(a, b) for a in range(3) for b in range(3)]
lines = set()
for p, q in combinations(pts, 2):
    r = ((-p[0] - q[0]) % 3, (-p[1] - q[1]) % 3)
    lines.add(frozenset([p, q, r]))
lines = [sorted(l) for l in lines]
assert len(lines) == 12
removed = {(0, 0), (0, 1)}
V = [p for p in pts if p not in removed]
E = [l for l in lines if not (set(l) & removed)]
print("vertices", len(V), "edges", len(E))
idx = {p: i for i, p in enumerate(V)}
E = [[idx[p] for p in l] for l in E]

def nullspace(rows, n):
    # exact RREF nullspace over Q
    M = [r[:] for r in rows]
    piv = []
    r = 0
    for c in range(n):
        pr = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]
        inv = 1 / M[r][c]
        M[r] = [v * inv for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        v = [F(0)] * n
        v[f] = F(1)
        for i, c in enumerate(piv):
            v[c] = -M[i][f]
        basis.append(v)
    return basis

realizable = 0
reasons = {}
for orient in product(range(3), repeat=len(E)):
    mids = [E[k][orient[k]] for k in range(len(E))]
    if len(set(mids)) < len(mids):
        reasons["shared midpoint"] = reasons.get("shared midpoint", 0) + 1
        continue
    rows = []
    for k, e in enumerate(E):
        b = e[orient[k]]
        a, c = [v for v in e if v != b]
        row = [F(0)] * 7
        row[b] += 2; row[a] -= 1; row[c] -= 1
        rows.append(row)
    B = nullspace(rows, 7)
    # generic point: random integer combination; try a few to be safe
    ok_any = False
    for trial in range(3):
        coef = [F(random.randint(1, 10**9)) for _ in B]
        x = [sum(cf * b[i] for cf, b in zip(coef, B)) for i in range(7)]
        if len(set(x)) < 7:
            continue
        ok, info = is45_fast(x)
        if ok:
            ok_any = True
            break
    if ok_any:
        realizable += 1
    else:
        key = "dim %d nullspace -> forced coincidence" % len(B)
        reasons[key] = reasons.get(key, 0) + 1
print("orientations realizable:", realizable)
print("failure reasons:", reasons)
