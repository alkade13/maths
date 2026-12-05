"""Tools for periodic midpoint structures (Erdos #757).
A structure string like "0:^5,.9 1:.5,.4 ..." means: vertex v (each level) is the midpoint of an edge whose two
other vertices are given; '^u' = vertex u of the previous level, '.u' = vertex u of the same level."""
from fractions import Fraction as F
from itertools import combinations
import random, sys
from verify45 import is45_fast, max_indep

def parse(s):
    P = {}
    for tok in s.split():
        v, rest = tok.split(':')
        ends = []
        for e in rest.split(','):
            ends.append((1 if e[0] == '^' else 0, int(e[1:])))
        P[int(v)] = ends
    p = len(P)
    return p, [P[v] for v in range(p)]

def interface(p, E):
    return sorted({u for v in range(p) for (l, u) in E[v] if l == 1})

def truncation(p, E, L):
    """vertices: ('I',u) for level -1 interface, (j,v) for levels 0..L-1; edges as triples (mid first)."""
    R = interface(p, E)
    V = [(-1, u) for u in R] + [(j, v) for j in range(L) for v in range(p)]
    edges = []
    for j in range(L):
        for v in range(p):
            edges.append(((j, v),) + tuple((j - l, u) for (l, u) in E[v]))
    return V, edges, R

def linear_ok(edges):
    seen = {}
    for e in edges:
        for a, b in combinations(sorted(e), 2):
            if (a, b) in seen:
                return False
            seen[(a, b)] = 1
    return True

def sparse_ok(V, edges):
    """e(S) <= |S|-2 for all S, via Hall: for each edge e0, (edges with e0 tripled) has an SDR into V."""
    idx = {v: i for i, v in enumerate(V)}
    E = [[idx[x] for x in e] for e in edges]
    n = len(V)
    for e0 in range(len(E)):
        lst = []
        for k, e in enumerate(E):
            lst += [e] * (3 if k == e0 else 1)
        match = [-1] * n
        def aug(i, seen):
            for v in lst[i]:
                if v in seen:
                    continue
                seen.add(v)
                if match[v] < 0 or aug(match[v], seen):
                    match[v] = i
                    return True
            return False
        for i in range(len(lst)):
            if not aug(i, set()):
                return False
    return True

def realize(p, E, L, w0=None):
    """Exact rational realization: level -1 interface values w0 (generic ints), then solve level by level."""
    R = interface(p, E)
    if w0 is None:
        w0 = [F(random.randint(1, 10**12)) for _ in R]
    val = {(-1, u): F(w) for u, w in zip(R, w0)}
    for j in range(L):
        # solve 2 y_v - sum_{same-level ends} y_u = sum_{prev-level ends} val
        A = [[F(0)] * p for _ in range(p)]
        b = [F(0)] * p
        for v in range(p):
            A[v][v] += 2
            for (l, u) in E[v]:
                if l == 0:
                    A[v][u] -= 1
                else:
                    b[v] += val[(j - 1, u)]
        y = solve(A, b)
        for v in range(p):
            val[(j, v)] = y[v]
    return val

def solve(A, b):
    n = len(A)
    M = [row[:] + [bb] for row, bb in zip(A, b)]
    for c in range(n):
        pr = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[pr] = M[pr], M[c]
        iv = 1 / M[c][c]
        M[c] = [x * iv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[r][n] for r in range(n)]

if __name__ == "__main__":
    s = sys.argv[1]
    p, E = parse(s)
    print("p =", p, "interface =", interface(p, E))
    for L in (3, 4, 5, 6, 7):
        V, edges, R = truncation(p, E, L)
        print(f"L={L}: |V|={len(V)} |E|={len(edges)} linear={linear_ok(edges)} sparse={sparse_ok(V, edges)}", end="")
        idx = {v: i for i, v in enumerate(V)}
        a, _ = max_indep(len(V), [tuple(idx[x] for x in e) for e in edges])
        print(f" alpha={a} ratio={a/len(V):.5f}")
    for L in (2, 3, 4, 5):
        val = realize(p, E, L)
        pts = list(val.values())
        ok, info = is45_fast(pts) if len(set(pts)) == len(pts) else (False, "dup")
        print(f"realization L={L}: (4,5)={ok}", "" if ok else str(info)[:200])
