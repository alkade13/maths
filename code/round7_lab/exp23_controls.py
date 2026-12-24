"""Interval engine (Arb, 128 bits) for exp2_*.py and exp3_*.py, and its positive controls.

A piece is a function t -> (x, y, x', y') on Arb balls.  A square has its vertices v0, v1, v2, v3 (counterclockwise) on four
pieces.  `certify` runs Newton's method and then Krawczyk's test, so a returned box contains exactly one square.
Run as a script: unit circle, ellipse, the 42-gon with largest square 0.1547, and negative controls.  Needs python-flint."""
import math, os, sys
import numpy as np
from flint import arb, arb_mat, fmpq, ctx

ctx.prec = 128
PI = arb.pi


def Q(s):
    """exact rational from a decimal string, an integer or a fraction string"""
    if isinstance(s, fmpq): return s
    s = str(s)
    if "/" in s:
        a, b = s.split("/")
        return fmpq(int(a), int(b))
    sg = -1 if s.startswith("-") else 1
    s = s.lstrip("-")
    a, _, b = s.partition(".")
    return sg * fmpq(int((a or "0") + b), 10 ** len(b))


def A(x):
    return x if isinstance(x, arb) else arb(x)


def box(lo, hi):
    """ball that contains [lo, hi]"""
    lo, hi = A(lo), A(hi)
    return lo.union(hi)


def mid(x):
    return x.mid()


def system(pieces, u):
    p = [f(t) for f, t in zip(pieces, u)]
    x, y, dx, dy = zip(*p)
    F = [x[3] - x[0] + y[1] - y[0], x[2] - x[1] - x[3] + x[0], y[3] - y[0] - x[1] + x[0], y[2] - y[1] - y[3] + y[0]]
    z = arb(0)
    J = [[-dx[0] - dy[0], dy[1], z, dx[3]], [dx[0], -dx[1], dx[2], -dx[3]],
         [-dy[0] + dx[0], -dx[1], z, dy[3]], [dy[0], -dy[1], dy[2], -dy[3]]]
    return F, J, p


def newton(pieces, u, steps=60, cap=None, tol=1e-30):
    u = [mid(A(t)) for t in u]
    for _ in range(steps):
        F, J, _p = system(pieces, u)
        try: s = arb_mat([[mid(a) for a in r] for r in J]).solve(arb_mat([[mid(a)] for a in F]))
        except ZeroDivisionError: return None
        s = [mid(s[i, 0]) for i in range(4)]
        m = max(abs(float(a)) for a in s)
        if not m < 1e6: return None
        f = min(1.0, cap / m) if cap and m > 0 else 1.0
        u = [mid(a - b * f) for a, b in zip(u, s)]
        if m < tol: return u
    return None


def krawczyk(pieces, u, rad):
    """True if there is exactly one root in the box u +- rad, and the side of the square is positive."""
    rad = [A(r) for r in rad] if isinstance(rad, (list, tuple)) else [A(rad)] * 4
    u = [mid(A(t)) for t in u]
    X = [box(t - r, t + r) for t, r in zip(u, rad)]
    J0 = arb_mat([[mid(a) for a in r] for r in system(pieces, u)[1]])
    try: Y = J0.inv()
    except ZeroDivisionError: return False
    Y = arb_mat([[mid(Y[i, j]) for j in range(4)] for i in range(4)])
    F, _, _ = system(pieces, u)
    _, J, p = system(pieces, X)
    if not all(a.is_finite() for r in J for a in r): return False
    E = arb_mat([[arb(int(i == j)) for j in range(4)] for i in range(4)]) - Y * arb_mat(J)
    K = arb_mat([[t] for t in u]) - Y * arb_mat([[f] for f in F]) + E * arb_mat([[x - t] for x, t in zip(X, u)])
    if not all(X[i].contains_interior(K[i, 0]) for i in range(4)): return False
    a, b = p[1][0] - p[0][0], p[1][1] - p[0][1]
    return bool(a * a + b * b > 0)


def certify(pieces, u, rads=(1e-6, 1e-8, 1e-10, 1e-13, 1e-16, 1e-20), cap=None):
    """(root, radius) or None.  Tries the large boxes first."""
    q = newton(pieces, u, cap=cap)
    if q is None: return None
    for r in rads:
        if krawczyk(pieces, q, r): return q, r
    return None


def segment(a, b):
    """t in [0,1]"""
    a, b = [A(c) for c in a], [A(c) for c in b]
    return lambda t: (a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1]), b[0] - a[0], b[1] - a[1])


def polygon_squares(V):
    """all counterclockwise squares with vertices on four edges of a polygon with integer vertices; Arb certified, float search"""
    V = [tuple(v) for v in V]; n = len(V); W = V[1:] + V[:1]
    P = np.array(V, float); D = np.array(W, float) - P; S = np.abs(P).max(); P /= S; D /= S
    out, bad = [], 0
    for i in range(n):
        for j in range(n):
            if i == j: continue
            k, l = (a.ravel() for a in np.meshgrid(range(n), range(n), indexing="ij"))
            m = len(k); o = np.ones(m); z = np.zeros(m)
            p = [P[i] * o[:, None], P[j] * o[:, None], P[k], P[l]]; d = [D[i] * o[:, None], D[j] * o[:, None], D[k], D[l]]
            F = np.stack([p[3][:, 0] - p[0][:, 0] + p[1][:, 1] - p[0][:, 1], p[2][:, 0] - p[1][:, 0] - p[3][:, 0] + p[0][:, 0],
                          p[3][:, 1] - p[0][:, 1] - p[1][:, 0] + p[0][:, 0], p[2][:, 1] - p[1][:, 1] - p[3][:, 1] + p[0][:, 1]], 1)
            J = np.stack([np.stack([-d[0][:, 0] - d[0][:, 1], d[1][:, 1], z, d[3][:, 0]], 1),
                          np.stack([d[0][:, 0], -d[1][:, 0], d[2][:, 0], -d[3][:, 0]], 1),
                          np.stack([-d[0][:, 1] + d[0][:, 0], -d[1][:, 0], z, d[3][:, 1]], 1),
                          np.stack([d[0][:, 1], -d[1][:, 1], d[2][:, 1], -d[3][:, 1]], 1)], 1)
            ok = np.abs(np.linalg.det(J)) > 1e-14
            t = np.linalg.solve(J[ok], -F[ok][:, :, None])[:, :, 0]
            for r in np.nonzero(((t > -1e-9) & (t < 1 + 1e-9)).all(1))[0]:
                e = (i, j, int(k[ok][r]), int(l[ok][r])); pc = [segment(V[a], W[a]) for a in e]
                c = certify(pc, list(map(float, t[r])))
                if c is None:
                    x = system(pc, [arb(float(a)) for a in t[r]])[2]
                    if abs(float(x[0][0] - x[1][0])) + abs(float(x[0][1] - x[1][1])) > 1e-6 * S: bad += 1
                    continue
                q, h = c
                if not all(a - A(h) > 0 and a + A(h) < 1 for a in q): bad += 1; continue
                x = [f(a) for f, a in zip(pc, q)]
                out.append((float(((x[0][0] - x[1][0]) ** 2 + (x[0][1] - x[1][1]) ** 2).sqrt()), e))
    seen = {}
    for s, e in sorted(out): seen.setdefault((round(s, 3), tuple(sorted(e))), s)
    return sorted(seen.values()), bad


def ellipse(a, b):
    a, b = A(a), A(b)
    def f(t):
        s, c = (2 * PI() * t).sin_cos()
        return a * c, b * s, -2 * PI() * a * s, 2 * PI() * b * c
    return f


def action(pieces, prim, u):
    """alternating sum of a primitive of (x dy - y dx)/2 at the four parameters"""
    return prim(u[1]) - prim(u[0]) + prim(u[3]) - prim(u[2])


def controls():
    """positive and negative controls; every exp2_*.py and exp3_*.py runs them first"""
    ok = True
    # unit circle: side sqrt 2, action A/2; the squares form a family, so Krawczyk's test must refuse
    c = ellipse(1, 1); u = [arb(k) / 4 for k in range(4)]
    F, _, p = system([c] * 4, u)
    side2 = (p[0][0] - p[1][0]) ** 2 + (p[0][1] - p[1][1]) ** 2
    act = action([c] * 4, lambda t: PI() * t, u)
    a = all(f.contains(0) for f in F) and side2.contains(2) and act.contains(PI() / 2) and not krawczyk([c] * 4, u, 1e-6)
    print("circle: side^2", side2.str(10), "action/area", (act / PI()).str(10), "isolated test refuses:", a); ok &= a
    # ellipse: exactly one square, found from many starts
    e = ellipse(2, 1); rng = np.random.default_rng(1); found = set()
    for _ in range(150):
        q = certify([e] * 4, list(rng.random(4)), cap=.05)
        if q: found.add(tuple(sorted(round(float(t) % 1, 8) for t in q[0])))
    t0 = float(arb.atan2(arb(2), arb(1)) / (2 * PI()))
    a = len(found) == 1 and abs(min(next(iter(found))) - t0) < 1e-7
    print("ellipse 2:1: distinct certified squares", len(found), a); ok &= a
    # wrong square is refused
    a = not krawczyk([e] * 4, [.1, .35, .6, .85], 1e-8)
    print("ellipse, wrong place refused:", a); ok &= a
    f = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "square_sink_lab", "data", "pinch_best_42.txt")
    V = [tuple(map(int, l.split())) for l in open(f) if l[0] != "#"]
    s, bad = polygon_squares(V)
    r = min(abs(complex(*p) + min(max(-(complex(*p) * (complex(*q) - complex(*p)).conjugate()).real / abs(complex(*q) - complex(*p)) ** 2, 0), 1)
                * (complex(*q) - complex(*p))) for p, q in zip(V, V[1:] + V[:1]))         # radius of the enclosed disc about 0
    a = len(s) == 9 and abs(s[-1] / r - .1547) < 1e-4 and bad == 0
    print("pinching 42-gon: certified squares", len(s), "largest side", round(s[-1] / r, 5) if s else None, "unresolved", bad, a); ok &= a
    print("controls:", "ok" if ok else "FAILED", flush=True); return ok


def finish(ok):
    print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)


if __name__ == "__main__":
    finish(controls())
