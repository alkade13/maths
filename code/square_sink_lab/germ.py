"""Exact arithmetic for self-similar polygonal germs.

The germ (mu, om) is the bi-infinite polygonal curve through 0 with vertices
    arm 1 (incoming):  mu^k,     k = -oo .. oo   (k increasing = towards 0)
    arm 2 (outgoing):  om mu^k,  k = oo .. -oo
with mu, om Gaussian rationals, 0 < |mu| < 1.  Multiplication by mu maps the germ to itself, so one edge per arm is a
fundamental domain and every question about squares is a finite computation with rational numbers.

index W:  for s < t put a = c(s), b = c(t), S1 = a + i(b-a), S2 = b + i(b-a), g = (f(S1), f(S2)) with f < 0 on the left and
f > 0 on the right of the curve.  g = 0 exactly if a, b, S2, S1 is a square on the curve.  W is the winding number of g along
a path of pairs from (c(s), c(s)) on arm 1 to (c(t), c(t)) on arm 2.
Points are pairs of Fractions.
"""
from fractions import Fraction as F
from math import atan2, log, pi

def cm(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def add(a, b): return (a[0] + b[0], a[1] + b[1])
def sub(a, b): return (a[0] - b[0], a[1] - b[1])
def rot(a): return (-a[1], a[0])                    # multiplication by i
def cr(a, b): return a[0] * b[1] - a[1] * b[0]
def dt(a, b): return a[0] * b[0] + a[1] * b[1]
def n2(a): return a[0] * a[0] + a[1] * a[1]
def cinv(a): return (a[0] / n2(a), -a[1] / n2(a))


class Germ:
    def __init__(self, mu, om, ratio=1, outer=None):
        """ratio = side ratio of the rectangle a, b, b + ratio*i(b-a), a + ratio*i(b-a); 1 = square."""
        self.mu, self.om, self.ratio = tuple(map(F, mu)), tuple(map(F, om)), F(ratio)
        self.cache = {0: (F(1), F(0))}
        self.a = -log(float(n2(self.mu))) / 2 / atan2(float(self.mu[1]), float(self.mu[0]))
        self.psi = (atan2(float(self.om[1]), float(self.om[0])) + log(float(n2(self.om))) / 2 / self.a) % (2 * pi)

    def pw(self, k):
        if k not in self.cache:
            self.cache[k] = cm(self.pw(k - 1), self.mu) if k > 0 else cm(self.pw(k + 1), cinv(self.mu))
        return self.cache[k]

    def v(self, arm, k): return self.pw(k) if arm == 1 else cm(self.om, self.pw(k))

    def edge(self, arm, k):                          # oriented along the curve
        return (self.v(1, k), self.v(1, k + 1)) if arm == 1 else (self.v(2, k + 1), self.v(2, k))

    def edges(self, k0, k1): return [(arm, k) + self.edge(arm, k) for arm in (1, 2) for k in range(k0, k1)]

    def rmax2(self, k): return max(n2(self.v(1, k)), n2(self.v(2, k)))
    def rmin2(self, k):                              # squared distance of 0 to the curve up to vertex k  (lower bound)
        best = None
        for arm in (1, 2):
            p, q = self.edge(arm, k)
            d = sub(q, p); t = max(F(0), min(F(1), -dt(p, d) / n2(d))); z = (p[0] + t * d[0], p[1] + t * d[1])
            best = n2(z) if best is None else min(best, n2(z))
        return best

    def simple(self):
        """No two edges meet except consecutive ones in their common vertex."""
        kmax = 1
        while self.rmax2(kmax) >= self.rmin2(0): kmax += 1
        for arm in (1, 2):
            p, q = self.edge(arm, 0)
            for arm2, k, r, s in self.edges(-kmax - 1, kmax + 2):
                if arm2 == arm and abs(k) <= 1:
                    if k != 0 and cr(sub(q, p), sub(s, r)) == 0: return False
                    continue
                if meet(p, q, r, s): return False
        return True


def meet(p, q, r, s):
    d, e = sub(q, p), sub(s, r)
    o1, o2, o3, o4 = cr(d, sub(r, p)), cr(d, sub(s, p)), cr(e, sub(p, r)), cr(e, sub(q, r))
    if (o1 > 0) == (o2 > 0) and o1 * o2 != 0 or (o3 > 0) == (o4 > 0) and o3 * o4 != 0: return False
    if o1 * o2 < 0 and o3 * o4 < 0: return True
    for (u, v), z, o in (((p, q), r, o1), ((p, q), s, o2), ((r, s), p, o3), ((r, s), q, o4)):
        if o == 0 and dt(sub(z, u), sub(z, v)) <= 0: return True
    return False


class NotCertified(Exception): pass


def crossings(p, dp, curve):
    """Transversal crossings of the moving point p + x dp, 0 < x < 1, with the edges: list of (x, (arm, k))."""
    out = []
    if dp == (0, 0): return out
    q = add(p, dp)
    for arm, k, r, s in near_boxes(curve, min(p[0], q[0]), max(p[0], q[0]), min(p[1], q[1]), max(p[1], q[1])):
        e = sub(s, r); det = cr(dp, e)
        if det == 0:
            if cr(sub(r, p), e) == 0: raise NotCertified("moving point runs along an edge")
            continue
        x, y = cr(sub(r, p), e) / det, cr(sub(r, p), dp) / det
        if 0 <= x <= 1 and 0 <= y <= 1:
            if x in (0, 1) or y in (0, 1): raise NotCertified("non-generic crossing")
            out.append((x, (arm, k)))
    return out


ORDER = {(-1, -1): 0, (1, -1): 1, (1, 1): 2, (-1, 1): 3}


def index_W(g, s0=F(1, 3), t0=F(1, 3), depth=None):
    """Exact W.  Path: s = point at fraction s0 of edge 0 of arm 1, t runs from s through 0 to the point q at fraction t0 of
    edge 0 of arm 2; then s runs to q.  Deep parts of the arms are handled by one interval step."""
    p, e1 = g.edge(1, 0); a0 = add(p, tuple(s0 * z for z in sub(e1, p)))
    q0, e2 = g.edge(2, 0); b0 = add(q0, tuple(t0 * z for z in sub(e2, q0)))
    if depth is None: depth = 1
    while g.rmax2(depth) * 10 ** 4 > min(n2(a0), n2(b0)): depth += 1
    lo = 0
    while g.rmin2(lo) <= 8 * (1 + g.ratio) ** 2 * max(n2(a0), n2(b0)): lo -= 1
    curve = g.edges(lo, depth + 60)
    r = g.ratio
    S = lambda a, b: (add(a, tuple(r * z for z in rot(sub(b, a)))), add(b, tuple(r * z for z in rot(sub(b, a)))))
    # moving point along the curve, from arm-1 point to arm-2 point, as a list of straight pieces
    pieces = [(a0, e1)] + [g.edge(1, k) for k in range(1, depth)] + ["core"] + [g.edge(2, k) for k in range(depth - 1, 0, -1)] + [(q0, b0)]
    sign, total, log_ = [-1, -1], 0, []
    for fixed, first in ((a0, True), (b0, False)):
        for pc in pieces:
            if pc == "core":
                # moving point in the disc |z| <= R: S1, S2 stay within (1+r) R of their positions for z = 0
                pair = S(fixed, (F(0), F(0))) if first else S((F(0), F(0)), fixed)
                R2 = max(g.rmax2(depth), g.rmax2(depth + 1)) * (1 + r) ** 2
                ok = [all(dist2(z, u, v) > R2 for _, _, u, v in curve) and n2(z) > 4 * R2 for z in pair]
                if not all(ok): raise NotCertified("core")
                continue
            z0, z1 = pc
            A, B = (S(fixed, z0), S(fixed, z1)) if first else (S(z0, fixed), S(z1, fixed))
            ev = []
            for j in (0, 1):
                skip = curve
                if A[j] == B[j]: continue
                # at the start / end of the path the square shrinks to a point of the curve: drop that end
                C = curve
                if z0 == fixed or z1 == fixed:
                    C = [c for c in curve if not on_edge(fixed, c)]
                ev += [(x, j) for x, _ in crossings(A[j], sub(B[j], A[j]), C)]
            ev.sort()
            for i, (x, j) in enumerate(ev):
                if i and ev[i - 1][0] == x: raise NotCertified("square on the path")
                old = ORDER[tuple(sign)]; sign[j] = -sign[j]; new = ORDER[tuple(sign)]
                total += {1: 1, 3: -1}[(new - old) % 4]
                log_.append((first, j, sign[:]))
    if sign != [-1, -1] or total % 4: raise NotCertified("path does not close: %s %s" % (sign, total))
    return total // 4


def on_edge(z, c):
    _, _, u, v = c
    return cr(sub(v, u), sub(z, u)) == 0 and dt(sub(z, u), sub(z, v)) <= 0


def dist2(z, u, v):
    d = sub(v, u); t = max(F(0), min(F(1), dt(sub(z, u), d) / n2(d)))
    return n2(sub(z, (u[0] + t * d[0], u[1] + t * d[1])))


def rectangles(g):
    """All rectangles a, b, b + r i(b-a), a + r i(b-a) (a != b) on the germ (0 included), up to multiplication by powers of mu,
    exactly.  Returns a list of 4-tuples of ((arm, k), point), or raises NotCertified for degenerate systems."""
    r = g.ratio; out = []
    # normalisation: the vertex of largest modulus lies on edge 0 of an arm (closed edges)
    top = max(g.rmax2(0), g.rmax2(1))
    lo = 0
    while g.rmin2(lo) <= top: lo -= 1
    deep = 1
    bound = min(g.rmin2(0), g.rmin2(0)) * r * r / (1 + r) ** 2 / 10 ** 4
    while g.rmax2(deep) > bound: deep += 1
    shallow, curve = g.edges(lo, deep), g.edges(lo, deep + 80)
    box = lambda u, v: (min(u[0], v[0]), max(u[0], v[0]), min(u[1], v[1]), max(u[1], v[1]))
    # the largest vertex is a (call the rectangle a, b, c, d and allow both ratios r, 1/r and both orientations)
    for arm in (1, 2):
        A0, A1 = g.edge(arm, 0); dA = sub(A1, A0)
        for rr in {r, 1 / r}:
            for sg in (1, -1):
                J = lambda z: tuple(sg * rr * w for w in rot(z))
                # neighbours b near 0 (|b| <= R): d = a + J(b - a), within (1+rr) R of a - J(a); must be off the curve
                R2 = max(g.rmax2(deep), g.rmax2(deep + 1)) * (1 + rr) ** 2
                P0, P1 = sub(A0, J(A0)), sub(A1, J(A1)); Q0, Q1 = sub((F(0), F(0)), J(A0)), sub((F(0), F(0)), J(A1))
                bad_d = [c for c in curve if seg_dist2_le(P0, P1, c[2], c[3], R2)]
                bad_c = [c for c in curve if seg_dist2_le(Q0, Q1, c[2], c[3], R2)]
                if bad_d and bad_c:
                    for _, _, u, v in bad_d:
                        for _, _, u2, v2 in bad_c:
                            I1, I2 = near_range(P0, P1, u, v, R2), near_range(Q0, Q1, u2, v2, R2)
                            if I1 and I2 and max(I1[0], I2[0]) <= min(I1[1], I2[1]): raise NotCertified("vertex near 0")
                # opposite vertex c near 0: c - b = J(b - a) gives b = (c + J a)/(1 + J), again within R of its value for c = 0
                inv = cinv((F(1), sg * rr)); Bz = lambda a: cm(J(a), inv); Dz = lambda a: sub(a, Bz(a))
                for near in ([c for c in curve if seg_dist2_le(Bz(A0), Bz(A1), c[2], c[3], R2)],):
                    other = [c for c in curve if seg_dist2_le(Dz(A0), Dz(A1), c[2], c[3], R2)]
                    for _, _, u, v in near:
                        for _, _, u2, v2 in other:
                            I1, I2 = near_range(Bz(A0), Bz(A1), u, v, R2), near_range(Dz(A0), Dz(A1), u2, v2, R2)
                            if I1 and I2 and max(I1[0], I2[0]) <= min(I1[1], I2[1]): raise NotCertified("opposite vertex near 0")
                for armb, kb, B0, B1 in shallow:
                    dB = sub(B1, B0)
                    # d = a + J(b-a), c = b + J(b-a), affine in (x, y)
                    D = lambda x, y: (lambda a, b: add(a, J(sub(b, a))))(add(A0, (x * dA[0], x * dA[1])), add(B0, (y * dB[0], y * dB[1])))
                    C = lambda x, y: (lambda a, b: add(b, J(sub(b, a))))(add(A0, (x * dA[0], x * dA[1])), add(B0, (y * dB[0], y * dB[1])))
                    cor = [(0, 0), (0, 1), (1, 0), (1, 1)]
                    Dc, Cc = [D(*z) for z in cor], [C(*z) for z in cor]
                    cand = []
                    for pts in (Dc, Cc):
                        x0, x1 = min(z[0] for z in pts), max(z[0] for z in pts); y0, y1 = min(z[1] for z in pts), max(z[1] for z in pts)
                        cand.append(list(near_boxes(curve, x0, x1, y0, y1)))
                    if not cand[0] or not cand[1]: continue
                    D0, Dx, Dy = Dc[0], sub(Dc[2], Dc[0]), sub(Dc[1], Dc[0]); C0, Cx, Cy = Cc[0], sub(Cc[2], Cc[0]), sub(Cc[1], Cc[0])
                    for ed in cand[0]:
                        eD = sub(ed[3], ed[2])
                        l1 = (cr(Dx, eD), cr(Dy, eD), cr(sub(D0, ed[2]), eD))
                        for ec in cand[1]:
                            eC = sub(ec[3], ec[2])
                            l2 = (cr(Cx, eC), cr(Cy, eC), cr(sub(C0, ec[2]), eC))
                            det = l1[0] * l2[1] - l1[1] * l2[0]
                            if det == 0:
                                if l1[0] * l2[2] == l2[0] * l1[2] and l1[1] * l2[2] == l2[1] * l1[2]:
                                    if not trivially_empty(arm, armb, kb, ed, ec): raise NotCertified("degenerate system")
                                continue
                            x, y = (l1[1] * l2[2] - l2[1] * l1[2]) / det, (l2[0] * l1[2] - l1[0] * l2[2]) / det
                            if not (0 <= x <= 1 and 0 <= y <= 1): continue
                            a, b = add(A0, (x * dA[0], x * dA[1])), add(B0, (y * dB[0], y * dB[1]))
                            if a == b: continue
                            d, c = D(x, y), C(x, y)
                            if dt(sub(d, ed[2]), sub(d, ed[3])) <= 0 and dt(sub(c, ec[2]), sub(c, ec[3])) <= 0:
                                out.append((((arm, 0), a), ((armb, kb), b), (ec[:2], c), (ed[:2], d)))
    return out


FLOAT = {}


def near_boxes(curve, x0, x1, y0, y1):
    """Edges whose bounding box may meet the box (floating point with a safety margin; never drops a true hit)."""
    x0, x1, y0, y1 = map(float, (x0, x1, y0, y1)); m = 1e-9 * (1 + abs(x0) + abs(x1) + abs(y0) + abs(y1))
    for e in curve:
        b = FLOAT.get(id(e))
        if b is None or b[0] is not e:
            u, v = tuple(map(float, e[2])), tuple(map(float, e[3]))
            b = FLOAT[id(e)] = (e, min(u[0], v[0]), max(u[0], v[0]), min(u[1], v[1]), max(u[1], v[1]))
        if b[1] <= x1 + m and b[2] >= x0 - m and b[3] <= y1 + m and b[4] >= y0 - m: yield e


def trivially_empty(arm, armb, kb, ed, ec):
    """a, b on one straight edge or on two edges with a common vertex and c, d on the same edges: no rectangle there
    (a line or an angle contains no rectangle)."""
    E = {(arm, 0), (armb, kb), ed[:2], ec[:2]}
    ks = sorted(k for _, k in E)
    return len({a for a, _ in E}) == 1 and ks[-1] - ks[0] <= 1


def seg_dist2_le(p, q, r, s, R2):
    if p != q and meet(p, q, r, s): return True
    return min(dist2(p, r, s), dist2(q, r, s), dist2(r, p, q) if p != q else n2(sub(p, r)), dist2(s, p, q) if p != q else n2(sub(p, s))) <= R2


def near_range(p, q, r, s, R2, n=64):
    """Rational interval of x in [0,1] outside which p + x(q-p) has distance > R from the segment rs (convexity)."""
    L2 = n2(sub(q, p)); hit = []
    for j in range(n):
        x0, x1 = F(j, n), F(j + 1, n)
        z = (p[0] + x0 * (q[0] - p[0]), p[1] + x0 * (q[1] - p[1])); w = (p[0] + x1 * (q[0] - p[0]), p[1] + x1 * (q[1] - p[1]))
        if seg_dist2_le(z, w, r, s, R2): hit.append(j)
    return (F(min(hit), n), F(max(hit) + 1, n)) if hit else None


if __name__ == "__main__":
    import sys, time
    from math import gcd
    out = []
    for n in range(5, 31):
        for q in range(1, n):
            for p in range(1, n):
                if gcd(gcd(p, q), n) == 1 and p * p + q * q < n * n:
                    ar = atan2(q, p); a = -log((p * p + q * q) / n / n) / 2 / ar
                    if .19 < ar < .5 and .215 < a < .232: out.append((n, p, q, round(a, 4), round(ar, 3)))
    print(out[:20])
