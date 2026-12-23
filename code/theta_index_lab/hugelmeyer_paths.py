"""Stand-alone certificate for the audit of C. Hugelmeyer, arXiv:2301.01340 (see ../../paper/hugelmeyer_audit.md).

The last step of the proof of Theorem 3 there claims: no pure logarithmic spiral f(t) = x e^{a t} in C^2 is a relation avoiding origin
path for which the loop  L: 0 -> (along f2) f2(0) -> (segment) f1(0) -> (along f1) 0  has odd winding numbers n1, n2 about S1(0), S2(0),
S_j = f_j + i(f2 - f1).  The proof of Lemma 2 (1) claims that n1 and n2 have the same parity for all paths with a limit.
This script certifies counterexamples  f(t) = (e^{-u + iu/al}, e^{i psi}) e^{(i - al) t}  with (n1, n2) = (-1, -1), (1, 1) to the
first and with (-1, 0), (0, 1) to the second claim.

Everything is done with integers: numbers are intervals [m, M] / 2^440 with outward rounding, the elementary functions are power
series with explicit remainders.  No external package is used (except numpy for the scan at the end, which proves nothing).

 (1) relation avoidance.  h(v) = arg v + ln|v|/al is constant modulo 2 pi along t -> v e^{(i-al)t}.  h(f1) = 0, h(f2) = psi.  If h(S1)
     and h(S2) differ from 0 and psi modulo 2 pi, then no f_j(t) equals any S_k(t'), for all t, t' >= 0.  The script also requires that
     both lie in the same one of the two sectors, so that a pair of spirals (the germ of a Jordan curve) separates {f1, f2} from {S1, S2}.
 (2) winding numbers of L about S1(0), S2(0): L is replaced by a polygon; the distance of S_k(0) to each chord is larger than the
     distance between the chord and its arc.  The winding number of the polygon is counted by exact crossings.
 (3) area identity: (signed area of L) + |f2(0) - f1(0)|^2 / 2 = signed area of the same loop for (S1, S2).

    python3 hugelmeyer_paths.py       about 30 seconds; writes data/hugelmeyer_paths.json; PASS or FAIL
"""
import json, os, sys

B = 440; ONE = 1 << B; TOL = 1 << (B - 60)


class I:                                                              # interval [a, b] / 2^440
    __slots__ = ("a", "b")
    def __init__(s, a, b=None): s.a, s.b = a, a if b is None else b; assert s.a <= s.b
    def __add__(s, o): o = I.of(o); return I(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return I(-s.b, -s.a)
    def __sub__(s, o): return s + (-I.of(o))
    def __rsub__(s, o): return I.of(o) - s
    def __mul__(s, o):
        o = I.of(o); p = [x * y for x in (s.a, s.b) for y in (o.a, o.b)]; return I(min(p) >> B, -((-max(p)) >> B))
    __rmul__ = __mul__
    def inv(s): assert s.a > 0 or s.b < 0; return I((ONE * ONE) // s.b, -((-ONE * ONE) // s.a))
    def __truediv__(s, o): return s * I.of(o).inv()
    def __rtruediv__(s, o): return I.of(o) * s.inv()
    @staticmethod
    def of(x): return x if isinstance(x, I) else I.q(x, 1)
    @staticmethod
    def q(n, d): return I((n << B) // d, -((-n << B) // d))
    def sqrt(s): return I(isqrt(s.a << B), isqrt(s.b << B) + 1)
    def lo(s): return s.a / ONE
    def hi(s): return s.b / ONE
    def mag(s): return max(abs(s.a), abs(s.b))
    def __repr__(s): return f"[{s.lo():.12f}, {s.hi():.12f}]"


from math import isqrt                                                # noqa: E402


def widen(x, e): return I(x.a - e, x.b + e)


def exp(x):
    k = max(0, x.mag().bit_length() - B + 3); y = I(x.a >> k, -((-x.b) >> k)); s, t = I(ONE), I(ONE)      # |y| <= 1/4
    for j in range(1, 90): t = t * y / j; s = s + t
    s = widen(s, 2 * t.mag() + 2)                                    # remainder < 2 |last term|
    for _ in range(k): s = s * s
    return s


def cossin(x):
    k = max(0, x.mag().bit_length() - B + 3); y = I(x.a >> k, -((-x.b) >> k)); c, s, t = I(ONE), I(0), I(ONE)
    for j in range(1, 90):
        t = t * y / j
        if j % 2: s = s + t if j % 4 == 1 else s - t
        else: c = c + t if j % 4 == 0 else c - t
    e = 2 * t.mag() + 2; c, s = widen(c, e), widen(s, e)
    for _ in range(k): c, s = c * c - s * s, 2 * s * c
    return c, s


def atan_small(x):                                                    # |x| <= 1/2, alternating series
    s, t, y = x, x, x * x
    for j in range(1, 230): t = -t * y; s = s + t / (2 * j + 1)
    return widen(s, t.mag() + 2)


def atan(x):
    for _ in range(2): x = x / (1 + (1 + x * x).sqrt())              # tan of a quarter of the angle
    return 4 * atan_small(x)


PI = 4 * (4 * atan_small(I.q(1, 5)) - atan_small(I.q(1, 239)))       # Machin


def arg(x, y):
    if min(abs(x.a), abs(x.b)) >= min(abs(y.a), abs(y.b)): return atan(y / x) + (0 if x.a > 0 else PI)
    return (PI / 2 if y.a > 0 else -PI / 2) - atan(x / y)


def ln(x):                                                            # x > 0
    k = 0
    while x.b > 3 * ONE // 2: x = x / 2; k += 1
    while x.a < 3 * ONE // 4: x = x * 2; k -= 1
    at = lambda z: atanh(z)
    return 2 * at((x - 1) / (x + 1)) + k * 2 * at(I.q(1, 3))


def atanh(z):
    s, t, y = z, z, z * z
    for j in range(1, 170): t = t * y; s = s + t / (2 * j + 1)
    return widen(s, 2 * t.mag() + 2)


cm = lambda p, q: (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])
ad = lambda p, q: (p[0] + q[0], p[1] + q[1])
sb = lambda p, q: (p[0] - q[0], p[1] - q[1])
cr = lambda p, q: p[0] * q[1] - p[1] * q[0]
ro = lambda p: (-p[1], p[0])
def cexp(x, y): r = exp(x); c, s = cossin(y); return r * c, r * s
def dec(t): n, _, f = t.partition("."); return I.q(int(n + f), 10 ** len(f))
def mid(p): return ((p[0].a + p[0].b) // 2, (p[1].a + p[1].b) // 2)


def winding(P, S, dev):
    """Winding number of the closed polygon P (integer points) about S; checks dist(S, chord j) > dev[j]."""
    n = 0
    for (x0, y0), (x1, y1), e in zip(P, P[1:] + P[:1], dev):
        ax, ay, bx, by = x0 - S[0], y0 - S[1], x1 - S[0], y1 - S[1]; dx, dy = bx - ax, by - ay; L = dx * dx + dy * dy
        t = min(max(-(ax * dx + ay * dy), 0), L); d2 = ((ax * L + t * dx) ** 2 + (ay * L + t * dy) ** 2) // (L * L) if L else ax * ax + ay * ay
        assert d2 > e * e, "chord too close"
        if (ay < 0) != (by < 0):
            c = ax * by - ay * bx
            if by > ay and c > 0: n += 1
            if by < ay and c < 0: n -= 1
    return n


def example(al, psi, u, steps=1500):
    """steps: number of chords per arm; the parameter t runs over [0, 6/al]."""
    name = (al, psi, u); al, psi, u = dec(al), dec(psi), dec(u); TP = 2 * PI
    f1, f2 = cexp(-u, u / al), cexp(I(0), psi); v = sb(f2, f1); S1, S2 = ad(f1, ro(v)), ad(f2, ro(v))
    H = []
    for p in (f1, f2, S1, S2):
        h = arg(*p) + ln(p[0] * p[0] + p[1] * p[1]) / (2 * al); k = round((h.lo() + h.hi()) / 2 / 6.283185307179586 - .5); h = h - k * TP
        if h.lo() > 6.2831853: h = h - TP
        H.append(h)
    assert abs(H[0].lo()) < 1e-50 and abs(H[1].lo() - psi.lo()) < 1e-50
    between = all(h.a > 0 and h.b < psi.a for h in H[2:]); outside = all(h.a > psi.b and h.b < TP.a for h in H[2:])
    # the loop 0 -> f2(0) -> f1(0) -> 0; |f_j''| = (1 + al^2) |f_j|, so an arc over a step dt deviates from its chord by <= dt^2/8 |f''|
    dt = 6 / al / steps; q = cexp(-al * dt, dt); arms = []
    for p in (f1, f2):
        pts, dev = [mid(p)], []
        for _ in range(steps):
            r = (p[0] * p[0] + p[1] * p[1]).sqrt(); dev.append((dt * dt / 8 * (1 + al * al) * r).b + TOL); p = cm(p, q); assert p[0].b - p[0].a < TOL // 2
            pts.append(mid(p))
        tail = (p[0] * p[0] + p[1] * p[1]).sqrt().b + TOL          # the rest of the arm stays in this disc about 0
        arms.append((pts, dev, tail))
    (p1, d1, e1), (p2, d2, e2) = arms
    loop = [(0, 0)] + p2[::-1] + p1; dev = [2 * e2] + d2[::-1] + [2 * TOL] + d1 + [2 * e1]
    W = [winding(loop, mid(S), dev) for S in (S1, S2)]
    # areas: for z(t) = z e^{(i-al)t} the loop 0 -> z2 -> z1 -> 0 has signed area  int cross(z1' + z2', z2 - z1)/2 dt = cross((i-al)(z1+z2), z2-z1)/(4 al)
    area = lambda z1, z2: cr(cm((-al, I(ONE)), ad(z1, z2)), sb(z2, z1)) / (4 * al)
    A, AS = area(f1, f2), area(S1, S2); D = AS - A - (v[0] * v[0] + v[1] * v[1]) / 2
    assert D.a <= 0 <= D.b and D.b - D.a < TOL
    return dict(alpha=name[0], psi=name[1], u=name[2], h=[[h.lo(), h.hi()] for h in H], relation_avoiding=between or outside, winding=W,
                area_f=A.lo(), area_S=AS.lo(), half_square=((v[0] * v[0] + v[1] * v[1]) / 2).lo())


def scan(n=(20, 50, 71), m=500):
    """Floating point: winding numbers of L about S1(0), S2(0) for all relation avoiding pure logarithmic paths on a grid."""
    import numpy as np
    from collections import Counter
    out = Counter()
    for al in np.geomspace(.06, 4, n[0]):
        ps, u = [w.ravel() for w in np.meshgrid((np.arange(n[1]) + .37) * 2 * np.pi / n[1], np.linspace(-4 * al, 4 * al, n[2]) + 1e-4, indexing="ij")]
        f1, f2 = np.exp(-u + 0j), np.exp(1j * ps); v = f2 - f1; S = np.stack([f1 + 1j * v, f2 + 1j * v])
        h = lambda z: (np.angle(z) + np.log(abs(z)) / al) % (2 * np.pi)
        h1, h2, hs = h(f1), h(f2), h(S); lo, hi = np.minimum(h1, h2), np.maximum(h1, h2); b = (hs > lo) & (hs < hi); ok = b[0] == b[1]
        gap = np.min([abs(hs - h1), abs(hs - h2), 2 * np.pi - abs(hs - h1), 2 * np.pi - abs(hs - h2)], axis=(0, 1)); ok &= gap > .1
        i = np.nonzero(ok)[0]; e = np.exp((1j - al) * np.linspace(0, 7 / al, max(m, int(400 / al))))
        for j in np.array_split(i, max(1, len(i) // 200)):
            if not len(j): continue
            Z = np.concatenate([0 * f1[j][:, None], f2[j][:, None] * e[::-1], f1[j][:, None] * e, 0 * f1[j][:, None]], axis=1)
            w = []
            for s in S[:, j]: q = Z - s[:, None]; w.append(np.round(np.angle(q[:, 1:] / q[:, :-1]).sum(1) / (2 * np.pi)).astype(int))
            out.update((int(x), int(y)) for x, y in zip(*w))
    return out


EX = [("0.2", "2.37", "0.2972"), ("0.25", "2.37", "0.4256"), ("0.2", "2.89", "0.4556"), ("0.06", "5.21", "0.2377"),
      ("0.06", "3.13", "-0.2279"), ("0.1", "5.49", "0.3961"), ("0.08", "2.53", "-0.3199")]
WANT = [[-1, -1]] * 4 + [[1, 1], [-1, 0], [0, 1]]

if __name__ == "__main__":
    R = [example(*x) for x in EX]
    C = example("0.5", "2.37", "0.3")                                 # control: winding numbers 0
    for r in R + [C]: print({k: ([round(x[0], 6) for x in v] if k == "h" else round(v, 9) if isinstance(v, float) else v) for k, v in r.items()})
    ok = all(r["relation_avoiding"] and r["winding"] == w for r, w in zip(R, WANT)) and C["winding"] == [0, 0]
    s = scan(); print("scan of relation avoiding logarithmic paths, (n1, n2):", dict(s))
    print("PASS" if ok else "FAIL", "relation avoiding logarithmic spirals with (n1, n2) = (-1,-1) four times, (1,1), (-1,0), (0,1); control (0,0)")
    print("PASS" if set(s) == {(0, 0), (-1, -1), (1, 1), (-1, 0), (0, 1)} else "FAIL", "scan: no other values (floating point)")
    json.dump(dict(certified=R, control=C, scan={str(k): v for k, v in s.items()}), open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "hugelmeyer_paths.json"), "w"), indent=1)
    sys.exit(not ok)
