"""Shared tools and mandatory positive controls of the exp*.py scripts.

run_controls() checks, before any new claim is tested, that the tools find what is known:
  circle    a square of side sqrt2 through every point, action = half the area (interval arithmetic); it is not isolated,
            so Krawczyk's test must refuse it (negative control);
  ellipse   exactly one square.  Proof of uniqueness: for the quadratic form q, q(m+d) = q(m-d) and q(m+id) = q(m-id) give m = 0,
            and q(d) = q(id) gives |d_x| = |d_y|.  Newton from 200 random starts must find this one and no other, and it is certified;
  pinching  ../square_sink_lab/data/pinch_best_42.txt: largest square / radius of the enclosed disc about 0 = 0.15468.
            (This is the number 0.1547 of the manuscript.  It is NOT s_max/diam: that is 0.02041.  Both are checked.)
Interval arithmetic: mpmath.iv with PREC bits; the exact square finder works with integers and rationals."""
import json, math, os, random, subprocess, sys, tempfile
from fractions import Fraction as Fr
from mpmath import mp, iv, mpf

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "round6_lab"))
import cert

BIN = os.path.join(HERE, "..", "square_finder", "target", "release", "square_finder")
PINCH = os.path.join(HERE, "..", "square_sink_lab", "data", "pinch_best_42.txt")
PREC = 240
mp.prec = iv.prec = PREC
LOG = []


def precision(bits):
    mp.prec = iv.prec = max(PREC, int(bits))


def check(ok, text):
    LOG.append(bool(ok))
    print("PASS" if ok else "FAIL", " " + text, flush=True)
    return bool(ok)


def finish():
    print(("PASS" if all(LOG) else "FAIL") + f"  ({sum(LOG)} of {len(LOG)} checks)")
    raise SystemExit(0 if all(LOG) else 1)


# ------------------------------------------------------------------ intervals
def lo(x): return mpf(x.a)
def hi(x): return mpf(x.b)
def mid(x): return (mpf(x.a) + mpf(x.b)) / 2
def width(x): return mpf(x.b) - mpf(x.a)
def show(x, d=12): return "[%s, %s]" % (mp.nstr(lo(x), d), mp.nstr(hi(x), d))


def det(M):
    """Laplace expansion, for numbers or intervals."""
    if len(M) == 1: return M[0][0]
    s = 0
    for j in range(len(M)):
        t = M[0][j] * det([r[:j] + r[j + 1:] for r in M[1:]])
        s = s + t if j % 2 == 0 else s - t
    return s


def power_arm(alpha, sign=1):
    """t -> sign * t^(-alpha) e^(2 pi i t), t in turns, alpha a Fraction.  Integer turns are removed before cos and sin."""
    def box(c, t):
        a = c.mpf(alpha.numerator) / alpha.denominator
        m = t if c is mp else mid(t)
        f = t - mp.floor(m)
        r = sign * c.exp(-a * c.log(t))
        w = 2 * c.pi * f
        co, si = c.cos(w), c.sin(w)
        x, y = r * co, r * si
        g = -a / t
        return (x, y), (g * x - 2 * c.pi * y, g * y + 2 * c.pi * x)
    return box


def certified_square(pieces, u, rad, scale=1):
    """Newton, then Krawczyk (cert.py).  Returns None or a dict: the parameter boxes, side, det of the 4x4 Jacobian (divided by
    scale^4), both as certified enclosures."""
    q = cert.newton(pieces, u)
    if q is None or not cert.krawczyk(pieces, q[0], q[1], rad): return None
    X = [iv.mpf([t - mpf(rad), t + mpf(rad)]) for t in q[0]]
    _, J, v = cert.system(iv, pieces, X)
    s2 = (v[1][0] - v[0][0]) ** 2 + (v[1][1] - v[0][1]) ** 2
    return dict(t=X, side=iv.sqrt(s2), det=det([[x / iv.mpf(scale) for x in r] for r in J]), v=v, mid=q[0])


# ------------------------------------------------------------------ polygons
def finder(P, min_side=0, threads=2):
    """All squares of a closed integer polygon, exactly."""
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as f:
        f.write("\n".join("%d %d" % p for p in P))
    try:
        r = subprocess.run([BIN, f.name, "--json", "--top", "100000000", "--threads", str(threads), "--min-side", str(min_side)],
                           capture_output=True, text=True)
    finally:
        os.unlink(f.name)
    if r.returncode: raise RuntimeError(r.stderr[-300:])
    return json.loads(r.stdout)


def cross(a, b): return a[0] * b[1] - a[1] * b[0]


class Poly:
    """Closed integer polygon with the exact primitive f of (x dy - y dx)/2 (stored doubled)."""
    def __init__(self, P):
        self.P, self.n, self.pre = P, len(P), [0]
        for i in range(self.n): self.pre.append(self.pre[-1] + cross(P[i], P[(i + 1) % self.n]))
        self.area2 = self.pre[-1]

    def f2(self, e, t): return self.pre[e] + t * cross(self.P[e], self.P[(e + 1) % self.n])

    def pt(self, e, t):
        p, q = self.P[e], self.P[(e + 1) % self.n]
        return p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])

    def action(self, sq):
        """f(v1)-f(v0)+f(v3)-f(v2) modulo the area, as a fraction of the area in [0,1) (exact).  The square's cyclic
        renumbering changes the sign."""
        f = [self.f2(e, Fr(t)) for e, t in zip(sq["edges"], sq["t"])]
        a = Fr(f[1] - f[0] + f[3] - f[2]) / self.area2
        return a - math.floor(a)

    def vertices(self, sq): return [self.pt(e, Fr(t)) for e, t in zip(sq["edges"], sq["t"])]

    def is_square(self, sq):
        v = self.vertices(sq)
        d = [(v[(i + 1) % 4][0] - v[i][0], v[(i + 1) % 4][1] - v[i][1]) for i in range(4)]
        return all(d[(i + 1) % 4] == (-d[i][1], d[i][0]) for i in range(4)) and d[0] != (0, 0)


def dist2_to(P, c):
    """Exact squared distance from the integer point c to the closed polygon."""
    best = None
    for i in range(len(P)):
        a = (P[i][0] - c[0], P[i][1] - c[1]); b = (P[(i + 1) % len(P)][0] - c[0], P[(i + 1) % len(P)][1] - c[1])
        d = (b[0] - a[0], b[1] - a[1]); l = d[0] ** 2 + d[1] ** 2; t = -(a[0] * d[0] + a[1] * d[1])
        x = Fr(a[0] ** 2 + a[1] ** 2) if t <= 0 else Fr(b[0] ** 2 + b[1] ** 2) if t >= l else Fr(cross(a, b) ** 2, l)
        best = x if best is None else min(best, x)
    return best


def winding(P, c):
    w = 0
    for i in range(len(P)):
        a = (P[i][0] - c[0], P[i][1] - c[1]); b = (P[(i + 1) % len(P)][0] - c[0], P[(i + 1) % len(P)][1] - c[1])
        if a[1] <= 0 < b[1] and cross(a, b) > 0: w += 1
        if b[1] <= 0 < a[1] and cross(a, b) < 0: w -= 1
    return w


def pinching(): return [tuple(map(int, l.split())) for l in open(PINCH) if l.strip() and l[0] != "#"]


# ------------------------------------------------------------------ controls
def ellipse_arm(a, b):
    def box(c, t):
        co, si = c.cos(t), c.sin(t)
        A, B = c.mpf(a.numerator) / a.denominator, c.mpf(b.numerator) / b.denominator
        return (A * co, B * si), (-A * si, B * co)
    return box


def run_controls():
    one = Fr(1)
    circ = ellipse_arm(one, one)
    phi = iv.mpf(3) / 7
    v = [circ(iv, phi + k * iv.pi / 2)[0] for k in range(4)]
    F, _, _ = cert.system(iv, [circ] * 4, [phi + k * iv.pi / 2 for k in range(4)])
    side2 = (v[1][0] - v[0][0]) ** 2 + (v[1][1] - v[0][1]) ** 2
    par = [phi + k * iv.pi / 2 for k in range(4)]                 # primitive f(t) = t/2 of (x dy - y dx)/2
    act = (par[1] - par[0] + par[3] - par[2]) / 2
    ok = all(lo(x) <= 0 <= hi(x) and width(x) < mpf(10) ** -50 for x in F) and lo(side2) <= 2 <= hi(side2) and width(side2) < mpf(10) ** -50
    ok &= abs(mid(act / iv.pi) - mpf(1) / 2) < mpf(10) ** -50
    J = cert.system(mp, [circ] * 4, [mpf(3) / 7 + k * mp.pi / 2 for k in range(4)])[1]
    ok &= abs(det(J)) < mpf(10) ** -50
    try: ref = cert.krawczyk([circ] * 4, [mpf(3) / 7 + k * mp.pi / 2 for k in range(4)], mp.matrix(4), mpf(10) ** -20)
    except ZeroDivisionError: ref = False
    check(ok and not ref, "control circle: side^2 = 2, action = area/2; the family is singular and Krawczyk refuses it")
    P = [(round(10 ** 7 * math.cos(2 * math.pi * k / 101)), round(10 ** 7 * math.sin(2 * math.pi * k / 101))) for k in range(101)]
    r = finder(P); q = [float(Poly(P).action(x)) for x in r["squares"]]
    check(q and all(abs(x - .5) < 1e-3 for x in q) and all(abs(x["side"] / 10 ** 7 - math.sqrt(2)) < 1e-3 for x in r["squares"]),
          "control circle, 101-gon: %d squares, all with side sqrt2 and action area/2 up to 1e-3 (exact finder)" % len(q))

    a, b = Fr(1), Fr(3, 5)
    el = ellipse_arm(a, b)
    rng, found = random.Random(1), {}
    keep = mp.prec; precision(PREC)
    for _ in range(200):
        s = rng.uniform(0, 6.283); u = [s + k * math.pi / 2 + rng.uniform(-.7, .7) for k in range(4)]
        q = cert.newton([el] * 4, u, steps=30, cap=mpf(1) / 2)
        if q is None: continue
        w = [el(mp, x)[0] for x in q[0]]
        if math.dist([float(x) for x in w[0]], [float(x) for x in w[1]]) < 1e-9: continue
        found[tuple(sorted((round(float(x), 9), round(float(y), 9)) for x, y in w))] = q[0]
    c = certified_square([el] * 4, next(iter(found.values())), mpf(10) ** -20) if found else None
    want = 2 * iv.mpf(3) / 5 / iv.sqrt(1 + iv.mpf(9) / 25)
    check(len(found) == 1 and c and lo(c["side"]) <= hi(want) and hi(c["side"]) >= lo(want) and not lo(c["det"]) <= 0 <= hi(c["det"]),
          "control ellipse 1:0.6: one square, certified, side %s (formula %s)" % (show(c["side"], 10), mp.nstr(mid(want), 10)))
    bad = cert.krawczyk([el] * 4, [c["mid"][0] + mpf(10) ** -10] + c["mid"][1:], cert.newton([el] * 4, c["mid"])[1], mpf(10) ** -20)
    check(not bad, "control ellipse: a shifted box is rejected")
    precision(keep)

    P = pinching(); pol = Poly(P); r = finder(P)
    s = math.sqrt(max(Fr(q["side2"]) for q in r["squares"])); rad = math.sqrt(dist2_to(P, (0, 0)))
    ok = r["simple"] and len(r["squares"]) == 9 and r["num_families"] == 0 and all(pol.is_square(q) for q in r["squares"]) and abs(winding(P, (0, 0))) == 1
    check(ok and abs(s / rad - .15468) < 1e-5 and abs(s / r["diam"] - .0204123) < 1e-6,
          "control pinching polygon: 9 squares (exact), s_max/(radius of the enclosed disc) = %.5f, s_max/diam = %.5f" % (s / rad, s / r["diam"]))


if __name__ == "__main__":
    run_controls()
    finish()
