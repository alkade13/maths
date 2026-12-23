#!/usr/bin/env python3
"""Independent verifier for inscribed-square certificates.  Standard library only;
all decisions are made with exact rationals (fractions.Fraction).

    python3 verify_certificate.py CERT.json [CERT.json ...]
    python3 verify_certificate.py --polygon FILE [--expect-smax2 P/Q]

Certificate kinds
  robust_square  four segments A_j + t D_j and delta.  Proves: if f_1..f_4 : [0,1] -> R^2 are
                 continuous with |f_j(t) - (A_j + t D_j)| <= delta, then some f_1(t_1), ...,
                 f_4(t_4) are, in this order, the vertices of a square of side >= side_lower.
  spiral         four arcs u in [u0,u1] of z(u) = u^(-alpha) exp(i(u + sign*theta/2)); the
                 chord + error bound is computed here with rational interval arithmetic, then
                 checked as a robust_square.
  gap            polygon P (integer vertices), delta, s0.  Proves: no square of side exactly s0
                 has its vertices within delta of P, and P has an odd number of squares of
                 side > s0, all transversal.  Hence every closed curve uniformly delta-close to P
                 inscribes a square of side > s0.
  turning        polygon P (integer vertices, parametrised linearly by vertex index), delta, shift K.
                 Proves: for every closed curve g with |g - P| <= delta (uniformly in the parameter) all
                 arcs g[t, t+K] have diam <= sqrt2 * |g(t+K) - g(t)|.  By Theorem A every such Jordan curve
                 inscribes a square of side >= side_lower (min distance of points >= min(K, n/4)
                 parameter units apart).
--polygon        enumerates ALL squares inscribed in a small polygon by brute force through the
                 diagonal parametrisation (independent of the Rust edge parametrisation).
"""
import json, math, sys
from fractions import Fraction as F

GRID = 10 ** 24


def sqrt_up(x):
    """Rational upper bound of sqrt(x), x >= 0 rational."""
    x = F(x)
    n = -((-x.numerator * GRID * GRID) // x.denominator)
    return F(math.isqrt(n) + 1, GRID)


def sqrt_dn(x):
    x = F(x)
    return F(math.isqrt(x.numerator * GRID * GRID // x.denominator), GRID)


def solve(M, B):
    """Exact Gauss-Jordan solution of M X = B (B a matrix); None if singular."""
    n = len(M)
    A = [list(map(F, r)) + list(map(F, b)) for r, b in zip(M, B)]
    for c in range(n):
        p = next((i for i in range(c, n) if A[i][c] != 0), None)
        if p is None:
            return None
        A[c], A[p] = A[p], A[c]
        x = A[c][c]
        A[c] = [v / x for v in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                y = A[i][c]
                A[i] = [v - y * w for v, w in zip(A[i], A[c])]
    return [r[n:] for r in A]


# ---------------------------------------------------------------- robust squares
def robust_square(segs, delta):
    """segs = [(Ax,Ay,Bx,By)]*4 for ccw vertices p,q,r,s.  Returns a lower bound for the
    side of the square guaranteed in every delta-perturbation; raises if not certified."""
    segs = [tuple(map(F, s)) for s in segs]
    delta = F(delta)
    A = [(s[0], s[1]) for s in segs]
    D = [(s[2] - s[0], s[3] - s[1]) for s in segs]
    # Residuals  E1 = p + r - q - s = 0,  E2 = (p - r) + i (q - s) ... for ccw p,q,r,s:
    # q - s = i (p - r)  <=>  p - r + i(q - s) = 0.   coefficient of each vertex (complex):
    c1 = [(1, 0), (-1, 0), (1, 0), (-1, 0)]
    c2 = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    mul = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    M = [[0] * 4 for _ in range(4)]
    rhs = [[F(0)] for _ in range(4)]
    for j in range(4):
        for k, c in enumerate((c1, c2)):
            d, a = mul(c[j], D[j]), mul(c[j], A[j])
            for z in (0, 1):
                M[2 * k + z][j] = d[z]
                rhs[2 * k + z][0] -= a[z]
    I = [[F(int(i == j)) for j in range(4)] for i in range(4)]
    inv = solve(M, I)
    assert inv is not None, "singular configuration"
    t = [sum(inv[j][k] * rhs[k][0] for k in range(4)) for j in range(4)]
    assert all(0 < x < 1 for x in t), "square not interior to the segments"
    # If f_j(t) = A_j + t D_j + e_j with |e_j| <= delta, the zero moves by -inv * (sum c e).
    rho = []
    for j in range(4):
        w = inv[j]
        tot = F(0)
        for v in range(4):
            # real functional e -> w1.Re/Im(c1 e) + w2.Re/Im(c2 e): coefficients on e_x, e_y
            gx = gy = F(0)
            for k, c in enumerate((c1, c2)):
                ex, ey = mul(c[v], (1, 0)), mul(c[v], (0, 1))
                gx += w[2 * k] * ex[0] + w[2 * k + 1] * ex[1]
                gy += w[2 * k] * ey[0] + w[2 * k + 1] * ey[1]
            tot += sqrt_up(gx * gx + gy * gy)
        rho.append(tot * delta)
        # Brouwer: the box prod [t_j - rho_j, t_j + rho_j] is mapped into itself.
        assert rho[j] <= min(t[j], 1 - t[j]), f"perturbation too large on segment {j}"
    P = [(A[j][0] + t[j] * D[j][0], A[j][1] + t[j] * D[j][1]) for j in range(4)]
    dist2 = lambda a, b: (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2
    s2 = dist2(P[0], P[1])
    assert all(dist2(P[j], P[(j + 1) % 4]) == s2 for j in range(4)) and dist2(P[0], P[2]) == 2 * s2
    h = [delta + rho[j] * sqrt_up(D[j][0] ** 2 + D[j][1] ** 2) for j in range(4)]
    low = sqrt_dn(s2) - min(h[j] + h[(j + 1) % 4] for j in range(4))
    assert low > 0, "square might degenerate"
    return low


# ---------------------------------------------------------------- rational cos/sin, spirals
def cos_sin(x):
    """Rational c, s and error e with |c - cos x|, |s - sin x| <= e (Taylor + exact remainder)."""
    x = F(x)
    out, terms = [], 0
    for start in (0, 1):
        term, tot, k = (F(1) if start == 0 else x), F(0), start
        err = F(0)
        while True:
            tot += term
            k += 2
            term = -term * x * x / (k * (k - 1))
            term_r = F(round(term * GRID), GRID)      # rounding propagates; bounded below
            err += F(1, GRID)
            term = term_r
            if k > abs(x) + 2 and abs(term) < F(4, GRID):
                break
        out.append(tot)
        terms = max(terms, k)
    # Each rounded term perturbs all later terms by factors x^2/(k(k-1)); their total
    # amplification is at most exp(|x|) <= 3^ceil|x|.  Alternating tail <= first omitted term.
    amp = 3 ** (math.floor(abs(x)) + 1)
    return out[0], out[1], F(terms * amp + 8, GRID)


def power_bounds(u, num, k):
    """Bounds for u^(-num/2^k)."""
    lo = hi = F(1) / F(u) ** num
    for _ in range(k):
        lo, hi = sqrt_dn(lo), sqrt_up(hi)
    return lo, hi


def spiral_segment(alpha, theta, sign, u0, u1):
    """Chord segment and rigorous uniform error for the arc of the spiral."""
    a = F(alpha)
    k = a.denominator.bit_length() - 1
    assert a.denominator == 2 ** k and a > 0
    pts, eps = [], F(0)
    for u in (F(u0), F(u1)):
        lo, hi = power_bounds(u, a.numerator, k)
        c, s, e = cos_sin(u + sign * F(theta) / 2)
        r = F(round(lo * GRID), GRID)
        pts += [r * c, r * s]
        eps = max(eps, 2 * ((hi - lo) + F(1, GRID) + (hi + 1) * e))
    u0, u1 = F(u0), F(u1)
    assert 0 < u0 < u1
    m = power_bounds(u0, a.numerator, k)[1] * (1 + 2 * a / u0 + a * (a + 1) / u0 ** 2)  # >= |z''|
    return pts, (u1 - u0) ** 2 * m / 8 + eps


# ---------------------------------------------------------------- brute-force enumeration
def clip(poly, e, f, k):
    out = []
    val = lambda p: e * p[0] + f * p[1] + k
    for p, r in zip(poly, poly[1:] + poly[:1]):
        a, b = val(p), val(r)
        if a >= 0:
            out.append(p)
        if a * b < 0:
            l = a / (a - b)
            out.append((p[0] + (r[0] - p[0]) * l, p[1] + (r[1] - p[1]) * l))
    res = []
    for p in out:
        if p not in res:
            res.append(p)
    return res


UNIT = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(0), F(1))]


def diag_forms(Ap, Dp, Ar, Dr):
    """2q and 2s as affine functions of (x,y), p = Ap + x Dp, r = Ar + y Dr:
    q = (p+r)/2 + i(p-r)/2,  s = (p+r)/2 - i(p-r)/2  (p,q,r,s counter-clockwise)."""
    def f(sg, P, R):
        return (P[0] + R[0] - sg * (P[1] - R[1]), P[1] + R[1] + sg * (P[0] - R[0]))
    z = (0, 0)
    return [(f(sg, Ap, Ar), f(sg, Dp, z), f(sg, z, Dr)) for sg in (1, -1)]


def all_squares(poly, slack=0):
    """slack = 0: exact list of (side2, vertices, transversal) of isolated squares, plus the
    max side2 of degenerate families.
    slack = delta > 0: list of (lo2, hi2) enclosing side^2 of every square whose vertices are
    within delta of the polygon."""
    n = len(poly)
    E = [(poly[i], (poly[(i + 1) % n][0] - poly[i][0], poly[(i + 1) % n][1] - poly[i][1])) for i in range(n)]
    box = [(min(a[0], a[0] + d[0]), max(a[0], a[0] + d[0]), min(a[1], a[1] + d[1]), max(a[1], a[1] + d[1])) for a, d in E]
    cr = lambda a, b: a[0] * b[1] - a[1] * b[0]
    dt = lambda a, b: a[0] * b[0] + a[1] * b[1]
    found, fam, ranges = {}, [], []
    # moving p, r by <= slack moves q, s by <= sqrt2*slack; plus slack for q, s themselves
    w = sqrt_up(2) * slack + slack if slack else 0
    L = [sqrt_up(dt(d, d)) for _, d in E] if slack else None
    for a in range(n):
        for c in range(a, n):           # {p,r} is unordered: swapping the diagonal swaps q,s
            (Ap, Dp), (Ar, Dr) = E[a], E[c]
            forms = diag_forms(Ap, Dp, Ar, Dr)
            cand = []
            for K, X, Y in forms:
                lo = [K[z] + min(0, X[z]) + min(0, Y[z]) for z in (0, 1)]
                hi = [K[z] + max(0, X[z]) + max(0, Y[z]) for z in (0, 1)]
                cand.append([j for j in range(n) if box[j][0] * 2 <= hi[0] + 2 * w and box[j][1] * 2 >= lo[0] - 2 * w
                             and box[j][2] * 2 <= hi[1] + 2 * w and box[j][3] * 2 >= lo[1] - 2 * w])
            for b in cand[0]:
                for d in cand[1]:
                    rows, cons = [], []
                    for (K, X, Y), j in zip(forms, (b, d)):
                        Aj, Dj = E[j]
                        K2 = (K[0] - 2 * Aj[0], K[1] - 2 * Aj[1])
                        rows.append((cr(X, Dj), cr(Y, Dj), cr(K2, Dj)))
                        cons.append((dt(X, Dj), dt(Y, Dj), dt(K2, Dj), 2 * dt(Dj, Dj), j))
                    (e1, f1, k1), (e2, f2, k2) = rows
                    det = e1 * f2 - e2 * f1
                    side2 = lambda x, y: ((Ap[0] + x * Dp[0] - Ar[0] - y * Dr[0]) ** 2 + (Ap[1] + x * Dp[1] - Ar[1] - y * Dr[1]) ** 2) / F(2)
                    if not slack and det != 0:
                        nx, ny = f1 * k2 - f2 * k1, e2 * k1 - e1 * k2
                        if det < 0:
                            nx, ny, det = -nx, -ny, -det
                        if not (0 <= nx <= det and 0 <= ny <= det):
                            continue
                        if any(not 0 <= g * nx + h * ny + k * det <= m * det for g, h, k, m, _ in cons):
                            continue
                        x, y = F(nx, det), F(ny, det)
                        s2 = side2(x, y)
                        if s2 == 0:
                            continue
                        V = [(Ap[0] + x * Dp[0], Ap[1] + x * Dp[1]), (Ar[0] + y * Dr[0], Ar[1] + y * Dr[1])]
                        for K, X, Y in forms:
                            V.append(tuple((K[z] + x * X[z] + y * Y[z]) / 2 for z in (0, 1)))
                        inner = 0 < x < 1 and 0 < y < 1 and all(0 < g * nx + h * ny + k * det < m * det for g, h, k, m, _ in cons)
                        key = tuple(sorted(V))
                        found[key] = (s2, found.get(key, (0, True))[1] and inner)
                        continue
                    P = UNIT
                    for (e, f, k), (g, h, kk, m, j) in zip(rows, cons):
                        tol = 2 * w * L[j] if slack else 0
                        for q in ((e, f, k + tol), (-e, -f, tol - k), (g, h, kk + tol), (-g, -h, m - kk + tol)):
                            P = clip(P, *q)
                            if not P:
                                break
                        if not P:
                            break
                    if not P:
                        continue
                    hi = max(side2(*v) for v in P)
                    if not slack:
                        if hi > 0:
                            fam.append(hi)
                        continue
                    # min of |p - r| over the convex image polygon = distance from 0
                    img = [(Ap[0] + x * Dp[0] - Ar[0] - y * Dr[0], Ap[1] + x * Dp[1] - Ar[1] - y * Dr[1]) for x, y in P]
                    ranges.append((min_norm2(img) / 2, hi))
    return ranges if slack else (sorted(found.values(), reverse=True), fam)


def min_norm2(img):
    if len(img) >= 3:
        s = [a[0] * b[1] - a[1] * b[0] for a, b in zip(img, img[1:] + img[:1])]
        if any(s) and (all(x >= 0 for x in s) or all(x <= 0 for x in s)):
            return F(0)
    best = min(F(a[0]) ** 2 + F(a[1]) ** 2 for a in img)
    for a, b in zip(img, img[1:] + img[:1]):
        d = (b[0] - a[0], b[1] - a[1])
        l = d[0] ** 2 + d[1] ** 2
        if l:
            t = -(a[0] * d[0] + a[1] * d[1]) / F(l)
            if 0 < t < 1:
                best = min(best, F(a[0] * b[1] - a[1] * b[0]) ** 2 / l)
    return best


def check_gap(poly, delta, s0):
    delta, s0 = F(delta), F(s0)
    # vertices p, r each move by <= delta, so the diagonal changes by <= 2 delta,
    # the side by <= sqrt2 * delta.
    m = sqrt_up(2) * delta
    for lo2, hi2 in all_squares(poly, delta):
        assert sqrt_up(hi2) + m < s0 or sqrt_dn(lo2) - m > s0, "a delta-approximate square of side s0 is not excluded"
    iso, fam = all_squares(poly)
    big = [x for x in iso if x[0] > s0 * s0]
    assert all(x < s0 * s0 for x in fam), "degenerate family above the gap"
    assert all(inner for _, inner in big), "square through a polygon vertex"
    assert len(big) % 2 == 1, "even number of squares above the gap"
    return len(big)


def seg_dist2(a, b, c, d):
    """Exact squared distance between segments ab and cd (integer points)."""
    cr = lambda o, p, q: (p[0] - o[0]) * (q[1] - o[1]) - (p[1] - o[1]) * (q[0] - o[0])
    if cr(a, b, c) * cr(a, b, d) < 0 and cr(c, d, a) * cr(c, d, b) < 0:
        return F(0)
    def pt(p, a, b):
        d = (b[0] - a[0], b[1] - a[1])
        l, t = d[0] ** 2 + d[1] ** 2, (p[0] - a[0]) * d[0] + (p[1] - a[1]) * d[1]
        if t <= 0 or l == 0:
            return F((p[0] - a[0]) ** 2 + (p[1] - a[1]) ** 2)
        if t >= l:
            return F((p[0] - b[0]) ** 2 + (p[1] - b[1]) ** 2)
        return F(((p[0] - a[0]) * d[1] - (p[1] - a[1]) * d[0]) ** 2, l)
    return min(pt(a, c, d), pt(b, c, d), pt(c, a, b), pt(d, a, b))


def check_turning(P, delta, K):
    n, delta = len(P), F(delta)
    assert 0 < 2 * K <= n
    d2 = lambda a, b: (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2
    # M[i] = squared diameter of vertices i .. i+w, built up for w = 0 .. K+1
    M, prev = [0] * n, None
    for w in range(1, K + 2):
        prev, M = M, [max(M[i], M[(i + 1) % n], d2(P[i], P[(i + w) % n])) for i in range(n)]
    for i in range(n):
        # arcs starting on edge i are contained in the hull of vertices i .. i+K+1;
        # their chord is c0 + x (c1 - c0), 0 <= x <= 1.
        j, i1, j1 = (i + K) % n, (i + 1) % n, (i + K + 1) % n
        c0 = (P[j][0] - P[i][0], P[j][1] - P[i][1])
        c1 = (P[j1][0] - P[i1][0], P[j1][1] - P[i1][1])
        chord = sqrt_dn(min_norm2([c0, c1])) - 2 * delta
        assert chord > 0 and (sqrt_up(M[i]) + 2 * delta) ** 2 <= 2 * chord ** 2, f"turning too large on edge {i}"
    # parameter distance >= m on the circle of length n:  edges i, j can realise it iff |j-i|+1 >= m
    m = min(F(K), F(n, 4))
    low = min(seg_dist2(P[i], P[(i + 1) % n], P[j], P[(j + 1) % n])
              for i in range(n) for j in range(i + 1, n) if min(j - i, n - j + i) + 1 >= m)
    return sqrt_dn(low) - 2 * delta


def verify(c):
    k = c["kind"]
    if k == "robust_square":
        low = robust_square(c["segments"], F(c["delta"]))
    elif k == "spiral":
        segs, errs = zip(*(spiral_segment(c["alpha"], c["theta"], a["sign"], a["u0"], a["u1"]) for a in c["arcs"]))
        low = robust_square(segs, max(errs))
    elif k == "gap":
        cnt = check_gap([tuple(v) for v in c["polygon"]], c["delta"], c["s0"])
        return f"every closed curve within {c['delta']} of the {len(c['polygon'])}-gon inscribes a square of side > {c['s0']} ({cnt} squares above the gap)"
    elif k == "turning":
        low = check_turning([tuple(v) for v in c["polygon"]], c["delta"], c["shift"])
        assert low > 0 and low >= F(c["side_lower"]), f"only {float(low)}"
        return f"every Jordan curve within {c['delta']} of the {len(c['polygon'])}-gon inscribes a square of side >= {float(low):.0f} (Theorem A)"
    else:
        raise ValueError(k)
    if "side_lower" in c:
        assert low >= F(c["side_lower"]), f"only side >= {float(low)} is certified"
    return f"square of side >= {float(low):.9f} certified for all admissible perturbations"


def main(argv):
    if not __debug__:               # every check below is an assert statement
        print("refusing to run with python -O: assertions are disabled")
        return 2
    if not argv:
        print(__doc__)
        return 2
    if argv[0] == "--polygon":
        poly = [tuple(map(int, l.split()[:2])) for l in open(argv[1]) if l.strip() and l[0] != "#"]
        iso, fam = all_squares(poly)
        m = max([x[0] for x in iso] + fam)
        print(f"{len(poly)} vertices: {len(iso)} isolated squares, {len(fam)} degenerate tuples, s_max^2 = {m} (s_max ~ {float(m) ** .5:.6f})")
        if len(argv) > 3 and argv[2] == "--expect-smax2":
            assert F(argv[3]) == m, "s_max mismatch"
            print("matches expected value")
        return 0
    bad = 0
    for path in argv:
        try:
            print("OK  ", path, "-", verify(json.load(open(path))))
        except AssertionError as e:
            bad += 1
            print("FAIL", path, "-", e)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
