"""Fast floating-point companion of ../square_sink_lab/germ.py for self-similar polygonal germs with several vertices per period.

Vertices of one period:  arm 1 (incoming)  p_0, p_1, ..., p_{m-1}, then mu p_0, ...;  arm 2 (outgoing), listed from the outside
inwards, q_0, ..., q_{n-1}, mu q_0, ...   The sink of Theorem 13.8 has p = [1], q = [omega].
Rectangle of ratio r on the ordered pair (a, b):  a, b, S2 = b + r i(b-a), S1 = a + r i(b-a).

index(r)       winding number of g_r = (f(S1), f(S2)) along the path of pairs (s0,s0+) -> (s0,t0) -> (t0-,t0), and the smallest
               margin (distance of a sign change from being ambiguous) that was met
rectangles(r)  all rectangles of ratio r on the germ modulo mu
"""
import numpy as np

ORDER = {(-1, -1): 0, (1, -1): 1, (1, 1): 2, (-1, 1): 3}
SINK = ((15 + 5j) / 17, [1 + 0j], [(-4 + 3j) / 5])


def cr(a, b): return a.real * b.imag - a.imag * b.real


class Germ:
    def __init__(self, mu, p, q):
        self.mu, self.p, self.q = complex(mu), [complex(z) for z in p], [complex(z) for z in q]

    def arm(self, which, k0, k1):
        """Vertices of periods k0 .. k1-1, from the outside inwards."""
        c = np.array(self.p if which == 1 else self.q)
        return np.concatenate([c * self.mu ** k for k in range(k0, k1)])

    def edges(self, k0, k1):
        """(start, end) of all edges, oriented along the curve."""
        u, v = self.arm(1, k0, k1), self.arm(2, k0, k1)
        return np.concatenate([u[:-1], v[1:]]), np.concatenate([u[1:], v[:-1]])


def crossings(p, d, U, V):
    """Signed crossings of p + x d, 0 < x < 1, with the edges: x values and the smallest margin."""
    e = V - U; det = cr(d, e); w = U - p
    with np.errstate(divide="ignore", invalid="ignore"):
        x, y = cr(w, e) / det, cr(w, d) / det
    ok = (x > 0) & (x < 1) & (y > 0) & (y < 1)
    near = (x > -1e-9) & (x < 1 + 1e-9) & (y > -1e-9) & (y < 1 + 1e-9)
    m = np.min(np.minimum(np.minimum(abs(x), abs(1 - x)), np.minimum(abs(y), abs(1 - y)))[near]) if near.any() else 1.0
    return x[ok], m


def index(g, r, s0=(0, 1 / 3), t0=(0, 1 / 3), depth=150, up=60, trace=False):
    """s0 = (edge number, fraction) on arm 1, t0 the same on arm 2 (edges counted from the outside inwards)."""
    U, V = g.edges(-up, depth + 60)
    P, Q = g.arm(1, 0, depth), g.arm(2, 0, depth)
    a0 = P[s0[0]] + s0[1] * (P[s0[0] + 1] - P[s0[0]]); b0 = Q[t0[0]] + t0[1] * (Q[t0[0] + 1] - Q[t0[0]])
    z = np.concatenate([[a0], P[s0[0] + 1:], [0j], Q[t0[0] + 1:][::-1], [b0]])
    sign, total, margin, log = [-1, -1], 0, 1.0, []
    for fixed, first in ((a0, True), (b0, False)):
        for z0, z1 in zip(z[:-1], z[1:]):
            if first: A, B = (fixed + r * 1j * (z0 - fixed), z0 + r * 1j * (z0 - fixed)), (fixed + r * 1j * (z1 - fixed), z1 + r * 1j * (z1 - fixed))
            else: A, B = (z0 + r * 1j * (fixed - z0), fixed + r * 1j * (fixed - z0)), (z1 + r * 1j * (fixed - z1), fixed + r * 1j * (fixed - z1))
            ev = []
            for j in (0, 1):
                if A[j] == B[j]: continue
                UU, VV = U, V
                if z0 == fixed or z1 == fixed:
                    t = np.clip(((fixed - U) * np.conj(V - U)).real / abs(V - U) ** 2, 0, 1)
                    keep = abs(U + t * (V - U) - fixed) > 1e-12 * abs(fixed); UU, VV = U[keep], V[keep]
                x, m = crossings(A[j], B[j] - A[j], UU, VV); margin = min(margin, m)
                ev += [(t, j) for t in x]
            ev.sort()
            for i, (x, j) in enumerate(ev):
                if i: margin = min(margin, x - ev[i - 1][0]) if ev[i - 1][1] != j else margin
                old = ORDER[tuple(sign)]; sign[j] = -sign[j]; new = ORDER[tuple(sign)]
                total += {1: 1, 3: -1}[(new - old) % 4]
                if trace: log.append((first, j, tuple(sign)))
    if sign != [-1, -1] or total % 4: return None, margin
    return (total // 4, margin, log) if trace else (total // 4, margin)


def rectangles(g, r, depth=170, tol=1e-9):
    """Rectangles of ratio r modulo mu: list of (vertices a, b, c, d normalised, on which edges)."""
    m, n = len(g.p), len(g.q)
    lo = 25
    U, V = g.edges(-lo, depth); E = V - U
    x0, x1 = np.minimum(U.real, V.real), np.maximum(U.real, V.real); y0, y1 = np.minimum(U.imag, V.imag), np.maximum(U.imag, V.imag)
    N1 = len(g.p) * (depth + lo) - 1
    A = [lo * m + j for j in range(m)] + [N1 + lo * n + j for j in range(n)]          # edges of period 0
    out = {}
    for ia in A:
        rmax = max(abs(U[ia]), abs(V[ia]))
        for rr in {r, 1 / r}:
            for J in (1j * rr, -1j * rr):
                for ib in range(len(U)):
                    a0, da, b0, db = U[ia], E[ia], U[ib], E[ib]
                    D0, Dx, Dy = a0 + J * (b0 - a0), da - J * da, J * db
                    C0, Cx, Cy = b0 + J * (b0 - a0), -J * da, db + J * db
                    cand = []
                    for Z0, Zx, Zy in ((D0, Dx, Dy), (C0, Cx, Cy)):
                        w = np.array([Z0, Z0 + Zx, Z0 + Zy, Z0 + Zx + Zy])
                        cand.append(np.nonzero((x0 <= w.real.max() + tol) & (x1 >= w.real.min() - tol) & (y0 <= w.imag.max() + tol) & (y1 >= w.imag.min() - tol))[0])
                    if not len(cand[0]) or not len(cand[1]): continue
                    d, c = cand
                    l1 = [cr(Dx, E[d])[:, None], cr(Dy, E[d])[:, None], cr(D0 - U[d], E[d])[:, None]]
                    l2 = [cr(Cx, E[c])[None], cr(Cy, E[c])[None], cr(C0 - U[c], E[c])[None]]
                    det = l1[0] * l2[1] - l1[1] * l2[0]
                    with np.errstate(divide="ignore", invalid="ignore"):
                        x, y = (l1[1] * l2[2] - l2[1] * l1[2]) / det, (l2[0] * l1[2] - l1[0] * l2[2]) / det
                    ok = (abs(det) > 1e-14 * abs(E[ia]) * abs(E[ib])) & (x > -tol) & (x < 1 + tol) & (y > -tol) & (y < 1 + tol)
                    for i, k in zip(*np.nonzero(ok)):
                        a, b = a0 + x[i, k] * da, b0 + y[i, k] * db
                        if abs(b - a) < 1e-7 * abs(a): continue
                        dd, cc = a + J * (b - a), b + J * (b - a)
                        if ((dd - U[d[i]]) * np.conj(dd - V[d[i]])).real <= tol and ((cc - U[c[k]]) * np.conj(cc - V[c[k]])).real <= tol:
                            q = [a, b, cc, dd]
                            if max(map(abs, q)) > abs(a) * (1 + 1e-9): continue
                            s = min(range(4), key=lambda t: (-round(abs(q[t]), 8), round(q[t].real, 8)))
                            key = tuple(sorted((round(z.real, 6) + 0., round(z.imag, 6) + 0.) for z in q))
                            out.setdefault(key, (q, (ia, ib, int(c[k]), int(d[i])), rr))
    return list(out.values())

