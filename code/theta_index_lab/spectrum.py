"""Exact set of side ratios of the rectangles inscribed in the square sink (Theorem 13.8), up to scaling by mu.

For four fixed edges the rectangle a, b, b + i r (b-a), a + i r (b-a) with these edges as supporting lines is a rational function
of r.  So the ratios r for which its four vertices lie on the edges form finitely many intervals whose end points are roots of rational
polynomials of degree <= 3.  All of this is done in exact arithmetic (fractions; roots are isolated by Sturm's theorem).

    python3 spectrum.py          about 1 minute; writes data/spectrum.json, prints PASS or FAIL for every check

Checks
  1. The ratios outside three windows are covered: for every r in [1/50, 50] outside the windows there is a rectangle of ratio r on
     the sink (hence one at every scale mu^k).
  2. The end points of the windows are given as exact algebraic numbers.
The absence of rectangles inside the windows is proved by theta_index.py.
"""
import json, os, sys, time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
import numpy as np
from fastgerm import Germ, SINK, rectangles

MU, OM = (F(15, 17), F(5, 17)), (F(-4, 5), F(3, 5))
mul = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def power(k):
    z = (F(1), F(0)); m = MU if k >= 0 else mul((MU[0], -MU[1]), (1 / (MU[0] ** 2 + MU[1] ** 2), F(0)))
    for _ in range(abs(k)): z = mul(z, m)
    return z


def edge(arm, k):
    """Edge k of an arm, oriented along the curve: arm 1 from mu^k to mu^(k+1), arm 2 from om mu^(k+1) to om mu^k."""
    if arm == 1: return power(k), power(k + 1)
    return mul(OM, power(k + 1)), mul(OM, power(k))


# polynomials: lists of coefficients, lowest first
def pa(p, q): n = max(len(p), len(q)); return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]
def pm(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q): r[i + j] += a * b
    return r
def ps(p, c): return [c * a for a in p]
def ev(p, x): return sum(a * x ** i for i, a in enumerate(p))
def trim(p):
    p = list(p)
    while p and p[-1] == 0: p.pop()
    return p
def sub(p, q): return pa(p, ps(q, F(-1)))


def rem(a, b):
    a = list(a)
    while len(a) >= len(b):
        c = a[-1] / b[-1]
        for i in range(len(b)): a[len(a) - len(b) + i] -= c * b[i]
        a.pop()
    return trim(a)


def sturm(p):
    p = trim(p); s = [p, trim([i * a for i, a in enumerate(p)][1:])]
    while s[-1]: s.append(ps(rem(s[-2], s[-1]), F(-1)))
    return s[:-1]


def variations(s, x):
    v = [ev(p, x) for p in s]; v = [1 if t > 0 else -1 for t in v if t != 0]
    return sum(a != b for a, b in zip(v, v[1:]))


def roots(p, lo, hi, eps=F(1, 10 ** 15)):
    """Isolating intervals (lo, hi] of the real roots."""
    p = trim(p)
    if len(p) <= 1: return []
    s = sturm(p); out = []
    def rec(a, b, n):
        if n == 0: return
        if n == 1 and b - a < eps: out.append((a, b)); return
        m = (a + b) / 2; k = variations(s, a) - variations(s, m); rec(a, m, k); rec(m, b, n - k)
    rec(lo, hi, variations(s, lo) - variations(s, hi))
    return out


def conditions(q):
    """Polynomials that must be >= 0 (after multiplication by the sign of the determinant), for edges q = (a, b, c, d)."""
    (a0, a1), (b0, b1), (c0, c1), (d0, d1) = [edge(*e) for e in q]
    da, db, dc, dd = [(v[0] - u[0], v[1] - u[1]) for u, v in ((a0, a1), (b0, b1), (c0, c1), (d0, d1))]
    # a = a0 + x da, b = b0 + y db; i(b-a) = (-(b-a)_2, (b-a)_1).  Each coordinate is (const, x, y), each a polynomial in r.
    lin = lambda c, x, y: [[F(c)], [F(x)], [F(y)]]
    add = lambda P, Q: [pa(u, v) for u, v in zip(P, Q)]
    a = [lin(a0[i], da[i], 0) for i in (0, 1)]; b = [lin(b0[i], 0, db[i]) for i in (0, 1)]
    w = [add(b[i], [ps(u, F(-1)) for u in a[i]]) for i in (0, 1)]
    J = [[pm(u, [F(0), F(-1)]) for u in w[1]], [pm(u, [F(0), F(1)]) for u in w[0]]]
    c, d = [add(b[i], J[i]) for i in (0, 1)], [add(a[i], J[i]) for i in (0, 1)]
    def line(P, u, e):      # cross(P - u, e), dot(P - u, e) / |e|^2
        n = e[0] ** 2 + e[1] ** 2
        cr = add([ps(t, e[1]) for t in P[0]], [ps(t, -e[0]) for t in P[1]]); cr[0] = pa(cr[0], [-u[0] * e[1] + u[1] * e[0]])
        dt = add([ps(t, e[0] / n) for t in P[0]], [ps(t, e[1] / n) for t in P[1]]); dt[0] = pa(dt[0], [-(u[0] * e[0] + u[1] * e[1]) / n])
        return cr, dt
    (C, CX, CY), cpar = line(c, c0, dc); (D, DX, DY), dpar = line(d, d0, dd)
    det = sub(pm(CX, DY), pm(CY, DX)); X = sub(pm(CY, D), pm(DY, C)); Y = sub(pm(DX, C), pm(CX, D))
    par = [X, Y] + [pa(pa(pm(p[0], det), pm(p[1], X)), pm(p[2], Y)) for p in (cpar, dpar)]
    return det, par


def intervals(q, lo=F(1, 60), hi=F(60)):
    """Maximal intervals of ratios for which the rectangle on the four edges exists; end points as (isolating interval, polynomial)."""
    det, par = conditions(q); det = trim(det)
    if not det: return []
    polys = [("det", det)] + [(f"{n}={v}", trim(sub(p, ps(det, F(v))))) for n, p in zip("abcd", par) for v in (0, 1)]
    marks = sorted([(r, n, p) for n, p in polys for r in roots(p, lo, hi)], key=lambda t: t[0])
    pts = [((lo, lo), "", None)] + marks + [((hi, hi), "", None)]; out = []
    for u, v in zip(pts, pts[1:]):
        x = (u[0][1] + v[0][0]) / 2
        if v[0][0] <= u[0][1]: continue
        s = ev(det, x)
        if s and all(0 <= ev(p, x) / s <= 1 for p in par): out.append([u, v])
    joined = []
    for iv in out:                  # join intervals that share an end point at which no condition is violated
        if joined and joined[-1][1][0] == iv[0][0] and iv[0][1] != "det": joined[-1][1] = iv[1]
        else: joined.append(iv)
    return joined


def scan(r):
    g = Germ(*SINK); lo = 25; N1 = 170 + lo - 1; found = set()
    for v, (ia, ib, ic, idd), rr in rectangles(g, r):
        lab = []
        for e in (ia, ib, ic, idd): lab.append((1, e - lo) if e < N1 else (2, e - N1 - lo))
        # the rectangle is a, b, b + J(b-a), a + J(b-a) with J = +- i rr: use the orientation +
        a, b, c, d = v
        if ((d - a) * np.conj(1j * (b - a))).real < 0: lab = [lab[1], lab[0], lab[3], lab[2]]
        found.add((tuple(lab), rr))
    return found


if __name__ == "__main__":
    t0 = time.time(); here = os.path.dirname(os.path.abspath(__file__)); ok = True
    grid = [float(x) for x in np.exp(np.linspace(np.log(1 / 50.5), 0, 56))]
    quads = set()
    with ProcessPoolExecutor(3) as ex:
        for s in ex.map(scan, grid, chunksize=4): quads |= {q for q, _ in s}
    print(len(quads), "edge quadruples from the search", round(time.time() - t0), "s", flush=True)
    quads |= {q[1:] + q[:1] for q in quads}                       # ratio 1/r: start at the next vertex
    base = lambda q: tuple((a, k - min(j for _, j in q)) for a, k in q)
    quads = sorted({base(q) for q in quads})
    with ProcessPoolExecutor(3) as ex: ivs = [(iv, q) for q, l in zip(quads, ex.map(intervals, quads, chunksize=8)) for iv in l]
    print(len(ivs), "intervals", round(time.time() - t0), "s", flush=True)
    ivs.sort(key=lambda t: t[0][0][0][0])
    comps = []; chain = []
    for iv, q in ivs:                                             # union of closed intervals, certified with the isolating intervals
        if comps and iv[0][0][1] < comps[-1][1][0][0]:
            if iv[1][0][0] > comps[-1][1][0][0]: comps[-1][1] = iv[1]; comps[-1][3] = q
        elif comps and comps[-1][1][2] is not None and iv[0][2] is not None and iv[0][0][0] <= comps[-1][1][0][1]: print("touching end points", float(iv[0][0][0]))
        else: comps.append([iv[0], iv[1], q, q])
    res = []
    for u, v, qu, qv in comps:
        for side, m, q in (("lower", u, qu), ("upper", v, qv)):
            if m[2] is None: print(f"  {side} end {float(m[0][0]):.6f} (end of the range)"); continue
            den = np.lcm.reduce([c.denominator for c in m[2]], dtype=object); P = [int(c * den) for c in m[2]]; gg = np.gcd.reduce(P, dtype=object); P = [int(c // gg) for c in P]
            print(f"  {side} end {float(m[0][0]):.12f}  angle {2 * np.degrees(np.arctan(float(m[0][0]))):.6f}  condition {m[1]} on edges {q}  polynomial {P}")
            res.append(dict(side=side, ratio=float(m[0][0]), angle=float(2 * np.degrees(np.arctan(float(m[0][0])))), condition=m[1], edges=q, polynomial=P))
    print("components of the set of ratios:", [(float(u[0][0]), float(v[0][1])) for u, v, *_ in comps])
    good = len(comps) == 4 and comps[0][0][0][0] <= F(1, 50) and comps[-1][1][0][1] >= 50
    print("PASS" if good else "FAIL", "coverage of [1/50, 50] outside three windows")
    os.makedirs(os.path.join(here, "data"), exist_ok=True)
    json.dump(dict(components=[(float(u[0][0]), float(v[0][1])) for u, v, *_ in comps], end_points=res, quadruples=len(quads)), open(os.path.join(here, "data", "spectrum.json"), "w"), indent=1)
    print(round(time.time() - t0), "s"); sys.exit(0 if good else 1)
