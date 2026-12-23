"""Case (i): what a shortcut through a coil does (Proposition 17.7).

Fermat coil: arms +-sqrt(u) e^{iu}, u <= U.  It has no squares (Theorem 9.1, Lean).  Cut the inner part off and join the ends
of two adjacent strands A(t), B(t+pi+delta) by a segment of length l.  In units of the coil l -> 0 as t grows.
 1. continuation: a tiny square follows the shortcut for every t; each one is CERTIFIED (Krawczyk test, interval arithmetic);
    its action (areas of the two short loops) is O(l^2);
 2. all squares of one trimmed coil, proposed by the exact polygon finder and refined by Newton's method (diagnostic);
 3. 1. for the coil of Theorem 9.2, where the strip narrows towards the tip: nothing appears (this is proved in Lean).
Control: the interval test must reject a box without a root."""
import cmath, csv, math, os, sys
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from mpmath import iv, mpf
from common import *

iv.dps = 40


class Arm:
    """u -> s sqrt(u) e^{iu} (Fermat) or s sqrt(1+k^(2^u)) e^{iu} (Theorem 9.2)."""
    def __init__(self, sign, kind): self.s, self.kind = sign, kind

    def z(self, u):
        return self.s * self.r(u) * cmath.exp(1j * u)

    def r(self, u): return math.sqrt(u) if self.kind == "fermat" else math.sqrt(1 + .01 ** (2 ** u))

    def dz(self, u):
        r = self.r(u)
        rr = .5 / r if self.kind == "fermat" else .01 ** (2 ** u) * math.log(.01) * math.log(2) * 2 ** u / (2 * r)
        return self.s * (rr + 1j * r) * cmath.exp(1j * u)

    def box(self, u):
        c, s = iv.cos(u), iv.sin(u)
        if self.kind == "fermat":
            r = iv.sqrt(u); rr = 1 / (2 * r)
        else:
            p = iv.exp(u * iv.log(2)); d = iv.exp(iv.log(iv.mpf(1) / 100) * p)
            r = iv.sqrt(1 + d); rr = d * iv.log(iv.mpf(1) / 100) * iv.log(2) * p / (2 * r)
        return (self.s * r * c, self.s * r * s), (self.s * (rr * c - r * s), self.s * (rr * s + r * c))


class Seg:
    def __init__(self, a, b, ends): self.a, self.b, self.ends = a, b, ends
    def z(self, u): return self.a + u * (self.b - self.a)
    def dz(self, u): return self.b - self.a

    def box(self, u):
        (P, p), (Q, q) = self.ends                     # exact end points: arm, parameter
        a, b = P.box(iv.mpf(p))[0], Q.box(iv.mpf(q))[0]
        d = (b[0] - a[0], b[1] - a[1])
        return (a[0] + u * d[0], a[1] + u * d[1]), d


def newton(pc, u, steps=60, cap=.2):
    u = np.array(u, float)
    for _ in range(steps):
        try:
            v = [p.z(x) for p, x in zip(pc, u)]; d = [p.dz(x) for p, x in zip(pc, u)]
        except (ValueError, OverflowError):
            return None
        F = [v[3] - v[0] - 1j * (v[1] - v[0]), v[2] - v[1] - v[3] + v[0]]
        J = np.array([[(-1 + 1j) * d[0], -1j * d[1], 0, d[3]], [d[0], -d[1], d[2], -d[3]]])
        M, b = np.vstack([J.real, J.imag]), np.array([z.real for z in F] + [z.imag for z in F])
        try: s = np.linalg.solve(M, b)
        except np.linalg.LinAlgError: return None
        u = u - s * min(1, cap / abs(s).max()) if abs(s).max() > 0 else u
        if abs(s).max() < 1e-13: break
    if abs(s).max() > 1e-10: return None
    return u, v, M


def krawczyk(pc, u, M, rad=1e-9):
    """Interval proof of a zero in the box u +- rad; returns the enclosure of the squared side, or None."""
    Y = np.linalg.inv(M)
    m = [iv.mpf(mpf(float(t))) for t in u]
    X = [iv.mpf([mpf(float(t)) - mpf(rad), mpf(float(t)) + mpf(rad)]) for t in u]

    def FJ(x):
        v, d = zip(*(p.box(t) for p, t in zip(pc, x)))
        z = iv.mpf(0)
        F = [v[3][0] - v[0][0] + v[1][1] - v[0][1], v[2][0] - v[1][0] - v[3][0] + v[0][0],
             v[3][1] - v[0][1] - v[1][0] + v[0][0], v[2][1] - v[1][1] - v[3][1] + v[0][1]]
        J = [[-d[0][0] - d[0][1], d[1][1], z, d[3][0]], [d[0][0], -d[1][0], d[2][0], -d[3][0]],
             [-d[0][1] + d[0][0], -d[1][0], z, d[3][1]], [d[0][1], -d[1][1], d[2][1], -d[3][1]]]
        return F, J, v
    F, (_, J, v) = FJ(m)[0], FJ(X)
    Y = [[iv.mpf(mpf(float(y))) for y in row] for row in Y]
    for i in range(4):
        k = m[i] - sum(Y[i][j] * F[j] for j in range(4))
        for l in range(4):
            e = (1 if i == l else 0) - sum(Y[i][j] * J[j][l] for j in range(4))
            k += e * (X[l] - m[l])
        if not (k.a > X[i].a and k.b < X[i].b): return None
    s2 = (v[1][0] - v[0][0]) ** 2 + (v[1][1] - v[0][1]) ** 2
    return s2 if s2.a > 0 else None


def tip_squares(kind, t, delta):
    """Squares with all vertices near the shortcut A(t) -- B(t+pi+delta), from a grid of starting points."""
    A, B = Arm(1, kind), Arm(-1, kind)
    a, b = A.z(t), B.z(t + math.pi + delta)
    if kind != "fermat": b = B.z(t + math.pi + delta)
    l = abs(b - a)
    S = Seg(a, b, ((A, t), (B, t + math.pi + delta)))
    e = l / A.r(t)                                       # parameter step along the arms that corresponds to l
    sgn = 1 if kind == "fermat" else -1                  # direction away from the tip
    pcs, found = {"A": A, "B": B, "S": S}, {}
    seeds = {"A": [t + sgn * e * k for k in (.1, .6, 1.1, 1.7)], "B": [t + math.pi + delta + sgn * e * k for k in (.1, .6, 1.1, 1.7)], "S": [.2, .5, .8, .97]}
    import itertools
    ok = lambda n, x: (0 < x < 1) if n == "S" else ((x - t) * sgn > 0 if n == "A" else (x - t - math.pi - delta) * sgn > 0)
    for names in itertools.product("ABS", repeat=4):
        if "S" not in names or len(set(names)) == 1: continue
        if names[0] != "S": continue                      # rotate: first vertex on the shortcut
        for idx in itertools.product(range(4), repeat=4):
            u0 = [seeds[n][i] for n, i in zip(names, idx)]
            v = [pcs[n].z(x) for n, x in zip(names, u0)]
            if abs(v[3] - v[0] - 1j * (v[1] - v[0])) + abs(v[2] - v[1] - v[3] + v[0]) > 1.2 * l: continue
            q = newton([pcs[n] for n in names], u0, cap=10)
            if q is None or not all(ok(n, x) for n, x in zip(names, q[0])): continue
            if abs(q[1][1] - q[1][0]) < 1e-6 * l or max(abs(w - a) for w in q[1]) > 5 * l: continue
            key = tuple(sorted((round((w - a).real / l, 5), round((w - a).imag / l, 5)) for w in q[1]))
            if key in found: continue
            s2 = krawczyk([pcs[n] for n in names], q[0], q[2], rad=min(1e-9, 1e-4 * e))
            found[key] = (names, q[0], q[1], np.sign(np.linalg.det(q[2])), s2, q[2])
    return l, pcs, list(found.values())


def loop_area(pts, c):
    q = [p - c for p in pts]
    return sum((q[i].conjugate() * q[(i + 1) % len(q)]).imag for i in range(len(q))) / 2


def action(pcs, sq, t, delta, sgn):
    """Area of the loops v->v'->c for the two pairs of consecutive vertices along the curve A -> S -> B not containing
    the long arc: all four vertices are within O(l) along the curve, so both loops are short."""
    pos = lambda n, x: -sgn * (x - t) if n == "A" else (x if n == "S" else 1 + sgn * (x - t - math.pi - delta))
    w = sorted(zip((pos(n, x) for n, x in zip(sq[0], sq[1])), sq[2]), key=lambda p: p[0])
    c = sum(sq[2]) / 4

    def at(p):
        if p < 0: return pcs["A"].z(t - sgn * p)
        return pcs["S"].z(p) if p <= 1 else pcs["B"].z(t + math.pi + delta + sgn * (p - 1))
    tot = 0
    for i, j in ((0, 1), (2, 3)):
        p, q = w[i][0], w[j][0]
        br = sorted({p, q, *(x for x in (0, 1) if p < x < q)})
        path = [at(a + (b - a) * k / 200) for a, b in zip(br, br[1:]) for k in range(201)]
        tot += loop_area(path + [c], c)
    return tot


def job(x):
    kind, t, f = x
    A, B = Arm(1, kind), Arm(-1, kind)
    g = abs(A.z(t) - B.z(t + math.pi))
    delta = f * g / A.r(t)
    l, pcs, sq = tip_squares(kind, t, delta)
    sgn = 1 if kind == "fermat" else -1
    out = []
    for s in sq:
        side = float(iv.sqrt(s[4]).a) if s[4] is not None else 0
        out.append((side / l, int(s[3]), action(pcs, s, t, delta, sgn) / l ** 2, "".join(s[0])))
    return kind, t, f, l / A.r(t), out


def all_squares(kind, t, f, turns=2.5, per=90):
    """Exact finder on a polygon, then Newton on the smooth pieces."""
    A, B = Arm(1, kind), Arm(-1, kind)
    g = abs(A.z(t) - B.z(t + math.pi)); delta = f * g / A.r(t)
    if kind == "fermat":
        ua = np.linspace(t + 2 * math.pi * turns, t, int(turns * per) + 1); ub = np.linspace(t + math.pi + delta, t + 2 * math.pi * turns, int((turns - .5) * per) + 1)
    else:
        ua = np.linspace(0, t, int(t * 40) + 1); ub = np.linspace(t + math.pi + delta, 0, int((t + math.pi) * 40) + 1)
    za, zb = [A.z(u) for u in ua], [B.z(u) for u in ub]
    S = Seg(za[-1], zb[0], ((A, t), (B, t + math.pi + delta)))
    zs = [S.z(k / 12) for k in range(1, 12)]
    R = 1.25 * abs(za[0]); e0, e1 = za[0] / abs(za[0]), zb[-1] / abs(zb[-1])
    th = cmath.phase(e0 / e1) % (2 * math.pi)
    out = [R * e1 * cmath.exp(1j * th * k / 24) for k in range(25)]
    n = [len(za), len(zs), len(zb)]
    P, r = squares([(z.real, z.imag) for z in za + zs + zb + out], scale=10 ** 6)
    assert r["simple"]
    found = {}
    for s in r["squares"]:
        pc, u = [], []
        for e, x in zip(s["edges"], s["t"]):
            p = e + float(F(x))
            if p <= n[0] - 1: pc.append(A); u.append(float(np.interp(p, range(n[0]), ua)))
            elif p <= n[0] + n[1]: pc.append(S); u.append((p - n[0] + 1) / 12)
            elif p <= sum(n) - 1: pc.append(B); u.append(float(np.interp(p - n[0] - n[1], range(n[2]), ub)))
            else: break
        if len(pc) < 4 or pc.count(S) == 0: continue
        q = newton(pc, u, cap=.05)
        if q is None: continue
        inside = all((0 <= x <= 1) if p is S else ((t <= x <= ua[0] if p is A else ub[0] <= x <= ub[-1]) if kind == "fermat" else (0 <= x <= (t if p is A else ub[0]))) for p, x in zip(pc, q[0]))
        side = abs(q[1][1] - q[1][0])
        if inside and side > 1e-6:
            found[tuple(sorted((round(w.real, 5), round(w.imag, 5)) for w in q[1]))] = side / abs(za[-1] - zb[0])
    return sorted(found.values())


if __name__ == "__main__":
    J = [("fermat", 2 * math.pi * n + .3, f) for n in (2, 5, 20, 100, 500) for f in (-.4, .4)]
    J += [("thm9.2", t, f) for t in (1., 1.5, 2.) for f in (-.4, .4)]
    with ProcessPoolExecutor(4) as ex: R = list(ex.map(job, J))
    ok = True
    with open(os.path.join(HERE, "data", "shortcut.csv"), "w", newline="") as fh:
        w = csv.writer(fh); w.writerow(["coil", "t", "slant", "l_over_radius", "tiny_squares", "certified_side_over_l", "index", "action_over_l2", "vertices"])
        for k, t, f, l, out in R:
            print(f"{k:7s} t={t:8.2f} slant {f:+.1f}  l/r={l:.2e}  tiny squares {len(out)}", " ".join(f"[side {s:.4f} l, index {i:+d}, action {a:+.3f} l^2, {v}]" for s, i, a, v in out))
            for s, i, a, v in out or [("", "", "", "")]: w.writerow([k, f"{t:.4f}", f, f"{l:.6e}", len(out), s and f"{s:.6f}", i, a and f"{a:.5f}", v])
            ok &= (len(out) % 2 == 1 and all(s > 0 for s, *_ in out)) if k == "fermat" else not out
    print("PASS" if ok else "FAIL", " Fermat: an odd number of certified tiny squares at every shortcut; Theorem 9.2: none")
    # control: the Krawczyk test must reject a box that contains no root
    l, pcs, sq = tip_squares("fermat", 31.7, .02)
    pc = [pcs[n] for n in sq[0][0]]
    bad = krawczyk(pc, sq[0][1] + np.array([0, 1e-4, 0, 0]), sq[0][5])
    print("PASS" if sq[0][4] is not None and bad is None else "FAIL", " control: a shifted box is rejected")
    q = all_squares("fermat", 2 * math.pi * 2 + .3, .4)
    print("diagnostic, Fermat coil cut after 2 turns: all squares with a vertex on the shortcut, side / l:", *(f"{x:.2f}" for x in q))
