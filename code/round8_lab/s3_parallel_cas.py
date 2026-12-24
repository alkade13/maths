"""Stage 3.1, computer algebra: the defect of a square between two parallel turns (check of the expansion behind thm:parallel).

Gamma has curvature kappa, tangent T, inner normal n = iT.  Turn A: X(s) + tau(s) n(s), turn B: X(s) + (tau(s) + h) n(s),
tau' = h S.  v0 = A(u), v1 on A, v3 = v0 + i(v1 - v0) on B, v2 = v1 + i(v1 - v0) = X + (tau + h + D) n.
Checked, for kappa and S given by Taylor polynomials with symbolic coefficients (kappa = k0 + k1 s + k2 s^2/2, same for S):

    D = - h^4 d/du ( kappa^2/24 - S^2/2 ) + O(h^5),   side = h + O(h^3),

and the area functional  E = |v1-v0|^2/2 + (segment of A) - (segment of B)  equals  h^2/2 + h^4 (kappa^2/24 - S^2/2) + O(h^5).
Exact rational arithmetic, truncated power series in h.  Control: for kappa = const, S = const the h^4 term vanishes.
Exit code 0 only if everything is as stated.  The proof in the paper does not use this program."""
import sys
from sympy import QQ, ring

R, k0, k1, k2, S0, S1, S2 = ring("k0,k1,k2,S0,S1,S2", QQ)
N = 7                                                     # series modulo h^N


class P:
    """truncated power series in h with coefficients in Q[k0, ..., S2]"""
    def __init__(s, c): s.c = (list(c) + [R(0)] * N)[:N]
    def __add__(s, o): o = o if isinstance(o, P) else P([R(o)]); return P([a + b for a, b in zip(s.c, o.c)])
    __radd__ = __add__
    def __neg__(s): return P([-a for a in s.c])
    def __sub__(s, o): return s + (-o if isinstance(o, P) else -R(o))
    def __mul__(s, o):
        if not isinstance(o, P): return P([a * o for a in s.c])
        r = [R(0)] * N
        for i, a in enumerate(s.c):
            if a:
                for j in range(N - i):
                    if o.c[j]: r[i + j] += a * o.c[j]
        return P(r)
    __rmul__ = __mul__


H = P([R(0), R(1)])


def comp(poly, x):
    """polynomial (list of coefficients) of a series"""
    r = P([R(0)])
    for a in reversed(poly): r = r * x + P([a])
    return r


def mulp(a, b, n=N + 1):
    r = [R(0)] * n
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i + j < n: r[i + j] += x * y
    return r


phi = [R(0), k0, k1 / 2, k2 / 6]                          # tangent angle
cos, sin, term = [R(1)] + [R(0)] * N, [R(0)] * (N + 1), [R(1)] + [R(0)] * N
for m in range(1, N + 1):                                 # Taylor series of cos(phi), sin(phi)
    term = [c / m for c in mulp(term, phi)]
    tgt, sg = (cos, 1) if m % 2 == 0 else (sin, 1)
    sg = -1 if m % 4 in (2, 3) else 1
    for i in range(N + 1): tgt[i] += sg * term[i]
integ = lambda p: [R(0)] + [c / (i + 1) for i, c in enumerate(p)]
Xx, Xy = integ(cos), integ(sin)
tau = [R(0), S0, S1 / 2, S2 / 6]                          # times h


def point(s, extra):
    t = H * comp(tau, s) + extra
    return comp(Xx, s) - t * comp(sin, s), comp(Xy, s) + t * comp(cos, s)


def expansion():
    x1, y3 = P([R(0), R(1)]), P([R(0)])
    for _ in range(N):                                    # order by order: v3 on B
        v1 = point(x1, P([R(0)])); b = point(y3, H)
        e = (-v1[1] - b[0], v1[0] - b[1]); y3 = y3 + e[0]; x1 = x1 - e[1]
    v1 = point(x1, P([R(0)])); v2 = (v1[0] - v1[1], v1[1] + v1[0])
    s2, D = P([R(0), R(1)]), P([R(0)])
    for _ in range(N):
        b = point(s2, H + D); s2 = s2 + (v2[0] - b[0]); D = D + (v2[1] - b[1])
    return x1, y3, v1, s2, D


def area_functional(x1, y3, v1, s2, D):
    """E = (1/2) int_A - (1/2) int_B - (1/2) int over the segment from B(s2) to v2 of x dy - y dx"""
    M = 9                                                 # polynomials in s with series coefficients: s = h x, integrate termwise
    def path(extra, a, b):
        # position as polynomial in s with coefficients in R[h]: use dict power of s -> series in h
        t = [P([c]) * H for c in tau]; t[0] = t[0] + extra
        px, py = [P([c]) for c in Xx[:M]], [P([c]) for c in Xy[:M]]
        def pm(u, v):
            r = [P([R(0)]) for _ in range(M)]
            for i, p in enumerate(u):
                for j, q in enumerate(v):
                    if i + j < M: r[i + j] = r[i + j] + p * q
            return r
        s_, c_ = [P([c]) for c in sin], [P([c]) for c in cos]
        x = [p - q for p, q in zip(px, pm(t, s_))]; y = [p + q for p, q in zip(py, pm(t, c_))]
        d = lambda p: [(i + 1) * c for i, c in enumerate(p[1:])]
        f = [p - q for p, q in zip(pm(x, d(y)), pm(y, d(x)))]
        r = P([R(0)]); pa, pb = P([R(1)]), P([R(1)])
        for i, c in enumerate(f):
            pa, pb = pa * a, pb * b; r = r + c * (pb - pa) * (R(1) / (i + 1))
        return r * (R(1) / 2)
    vb = point(s2, H); v2 = (v1[0] - v1[1], v1[1] + v1[0])
    seg = (vb[0] * v2[1] - vb[1] * v2[0]) * (R(1) / 2)
    return path(P([R(0)]), P([R(0)]), x1) - path(H, y3, s2) - seg


if __name__ == "__main__":
    x1, y3, v1, s2, D = expansion(); E = area_functional(x1, y3, v1, s2, D)
    want = -(k0 * k1 / 12 - S0 * S1)
    ok = all(D.c[i] == 0 for i in range(4)) and D.c[4] == want
    print("D: coefficients of h^0..h^3 vanish:", all(D.c[i] == 0 for i in range(4)), "| h^4:", D.c[4]); print("   h^5:", D.c[5])
    side2 = v1[0] * v1[0] + v1[1] * v1[1]
    print("side^2 = h^2 + h^4 (%s) + O(h^5):" % side2.c[4], side2.c[2] == 1 and side2.c[3] == 0); ok &= side2.c[2] == 1 and side2.c[3] == 0
    e = [E.c[i] for i in range(5)]; g = e[2] == R(1) / 2 and e[0] == e[1] == e[3] == 0 and e[4] == k0 ** 2 / 24 - S0 ** 2 / 2
    print("E = h^2/2 + h^4 (%s) + O(h^5):" % e[4], g); ok &= g
    z = D.c[4].compose([(k1, R(0)), (S1, R(0))]); print("control kappa, S constant: h^4 term =", z); ok &= z == 0
    print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
