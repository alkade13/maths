"""s2_scaling: thin rings that are not round - area, sharp law, slopes, exits, entries.  (Checks for scale.tex; no proof there uses this script.)

SHAPES  support function H(th), radius of curvature rho = H + H'' :
   oval4    H = 1 - cos(4 th)/50                 (fourfold oval of prop:nonroundfree)
   rect     H = 1 - .06 cos 2 th - .025 cos 4 th (rounded rectangle, sides not equal)
   ellipse  half axes 1.1 and 1
   circle   H = 1
ARM   P(x) = (H(th) - tau(x) + i H'(th)) e^{i th},  th = 2 pi x,  tau = depth, x = number of turns.
LAWS  quad(p,q): tau = p x + q p^2 x^2/2.     entry(p, nu, x1): quad with q = -1/2 for x >= x1, and tau = tau(x1) - (p/nu)(e^{nu(x1-x)} - 1) before
      (gaps grow outwards by the factor e^nu per turn).

modes (each below one minute on one core)
 area      CERTIFIED  signed area of the scaled fourfold arm (closed form of the integral, checked by rigorous integration), and that the arm is in B(0,R)
 law       CERTIFIED  value of lambda* (Proposition "sharp law"), squares just above it; the shape is free of squares for pN^2 <= 2/5 by prop:nonroundfree
 slope     CERTIFIED squares on arms with changing gaps with W^2 omega/(l sigma) between 2 and 13; the theorem guarantees squares from 70 on, for |tau| <= c omega (Theorem "slope and width" of scale.tex); this range is not tested;
           four gap laws, three shapes
 exit      CERTIFIED squares with exactly one vertex on an exit path (radial, slanted, straight tangent, return through the ring) (Theorem "a path that leaves the ring");
           a path that continues the winding has no crossing (floating point)
 enter     CERTIFIED squares on arms that come from macroscopic distance and end in a thin ring, sorted by the number of vertices on the ring:
           none (slow entry, squares as in Theorem "slope and width" on the outer part);  the fourth vertex only (slow entry, a track of the same kind as in Step 2 of the proof of Theorem "entry", but with the
           fourth vertex inside the ring; in the proof it starts at most five gaps outside the ring);
           three (fast entry, first gap outside the ring > 2p; Step 1 of the proof), with a control at 1.99p that has no crossing (floating point).  The iteration in that proof as a whole, and its constants, are NOT tested
 other     CERTIFIED squares on elliptic and rounded-rectangle rings with changing gaps: size of Gamma, and small ones on neighbouring turns
Existence of a square: Krawczyk's operator in the four parameters, Arb, 192 bits.  Start values: floating point, no claim."""
import sys, time, math
import numpy as np
from flint import arb, acb, ctx, fmpq

ctx.prec = 192
I = acb(0, 1)
TWO = 2 * arb.pi()


def Q(s): return arb(fmpq(*map(int, s.split("/")))) if isinstance(s, str) else arb(s)


# ---------------------------------------------------------------- shapes: H, H', rho, rho' ; same formulas for arb and for numpy
class Fourier:
    def __init__(s, c): s.c = c                                  # {k: "coefficient"}
    def __call__(s, th):
        if isinstance(th, arb):
            H = arb(1); H1 = arb(0); r = arb(1)
            for k, a in s.c.items():
                a = Q(a); H += a * (k * th).cos(); H1 -= a * k * (k * th).sin(); r += a * (1 - k * k) * (k * th).cos()
            return H, H1, r
        H = 1 + 0 * th; H1 = 0 * th; r = 1 + 0 * th
        for k, a in s.c.items():
            a = float(fmpq(*map(int, a.split("/"))).p) / float(fmpq(*map(int, a.split("/"))).q)
            H = H + a * np.cos(k * th); H1 = H1 - a * k * np.sin(k * th); r = r + a * (1 - k * k) * np.cos(k * th)
        return H, H1, r


class Ellipse:
    def __init__(s, a, b): s.a, s.b = a, b
    def __call__(s, th):
        if isinstance(th, arb): a, b, co, si, rt = Q(s.a), Q(s.b), th.cos(), th.sin(), lambda z: z.sqrt()
        else: a, b, co, si, rt = eval(s.a), eval(s.b), np.cos(th), np.sin(th), np.sqrt
        H = rt(a * a * co * co + b * b * si * si); return H, (b * b - a * a) * si * co / H, a * a * b * b / (H * H * H)


SHAPE = dict(oval4=Fourier({4: "-1/50"}), rect=Fourier({2: "-3/50", 4: "-1/40"}), ellipse=Ellipse("11/10", "1/1"), circle=Fourier({}))


# ---------------------------------------------------------------- laws: tau(x), tau'(x)
class Quad:
    def __init__(s, p, q): s.p, s.q = p, q
    def __call__(s, x):
        p, q = (Q(s.p), Q(s.q)) if isinstance(x, arb) else (fl(s.p), fl(s.q))
        return p * x + q * p * p * x * x / 2, p + q * p * p * x


class Entry:
    """x >= x1: Quad(p, -1/2); x < x1: exponential, same value and same slope at x1 (C^1)"""
    def __init__(s, p, nu, x1): s.p, s.nu, s.x1, s.r = p, nu, x1, Quad(p, "-1/2")
    def __call__(s, x):
        if isinstance(x, arb):
            if x > s.x1: return s.r(x)
            if not x < s.x1: raise ArithmeticError("junction inside the box")
            a, b = s.r(arb(s.x1)); nu = Q(s.nu); e = (nu * (s.x1 - x)).exp(); return a - b / nu * (e - 1), b * e
        a, b = s.r(float(s.x1)); nu = fl(s.nu); y = np.maximum(s.x1 - x, 0); e = np.exp(nu * y); t, d = s.r(x)
        return np.where(x >= s.x1, t, a - b / nu * (e - 1)), np.where(x >= s.x1, d, b * e)


class Wavy:
    """gaps that oscillate: tau = p (x + A sin(2 pi x / M))"""
    def __init__(s, p, A, M): s.p, s.A, s.M = p, A, M
    def __call__(s, x):
        if isinstance(x, arb): p, A, k = Q(s.p), Q(s.A), TWO / s.M; return p * (x + A * (k * x).sin()), p * (1 + A * k * (k * x).cos())
        p, A, k = fl(s.p), fl(s.A), 2 * math.pi / s.M; return p * (x + A * np.sin(k * x)), p * (1 + A * k * np.cos(k * x))


def fl(s): a, b = map(int, s.split("/")); return a / b


class Arm:
    def __init__(s, shape, law, lo, hi): s.S, s.law, s.lo, s.hi = SHAPE[shape], law, lo, hi
    def __call__(s, x):
        """point and derivative"""
        if isinstance(x, arb):
            th = TWO * x; H, H1, r = s.S(th); t, d = s.law(x); E = acb(th.cos(), th.sin())
            return acb(H - t, H1) * E, acb(-d, (r - t) * TWO) * E
        th = 2 * np.pi * x; H, H1, r = s.S(th); t, d = s.law(x); E = np.exp(1j * th)
        return (H - t + 1j * H1) * E, (-d + 1j * (r - t) * 2 * np.pi) * E
    def foot(s, z, y):
        """depth and angle/2pi of the point z, start value y"""
        for _ in range(12):
            H, H1, r = s.S(2 * np.pi * y); E = np.exp(2j * np.pi * y); u = z / E - (H + 1j * H1); y = y + u.imag / (2 * np.pi * (r + u.real))
        H, H1, r = s.S(2 * np.pi * y); return -(z / np.exp(2j * np.pi * y) - H).real, y
    def level(s, t, y):
        """real number n with tau(y + n) = t"""
        lo, hi = np.full(np.shape(t), float(s.lo)), np.full(np.shape(t), float(s.hi))
        for _ in range(60): m = (lo + hi) / 2; up = s.law(m)[0] < t; lo = np.where(up, m, lo); hi = np.where(up, hi, m)
        return (lo + hi) / 2 - y


class Path:
    """exit path: z0 + (r) * dir   (straight)"""
    def __init__(s, z0, w): s.z0, s.w = z0, w                      # exact doubles
    def __call__(s, r):
        if isinstance(r, arb): z, w = acb(s.z0.real, s.z0.imag), acb(s.w.real, s.w.imag); return z + w * r, w
        return s.z0 + s.w * r, s.w + 0 * r


# ---------------------------------------------------------------- squares
def solve2(A, B, r):
    d = A.real * B.imag - A.imag * B.real; return (r.real * B.imag - r.imag * B.real) / d, (A.real * r.imag - A.imag * r.real) / d


def track(arm, c, xs, y0, n1, n3, off=0):
    """corner v0 = c(xs) (a point near the angle 2 pi y0); v1 on turn +n1, v3 on turn +n3; returns x1, x3 and the level of v2 (and its foot)"""
    v0 = c(xs)[0]; a = y0 + n1; b = y0 + n3
    for _ in range(12):
        (v1, d1), (v3, d3) = arm(a), arm(b); r = v0 + 1j * (v1 - v0) - v3; da, db = solve2(1j * d1, -d3, r); a = a - da; b = b - db
    v2 = arm(a)[0] + arm(b)[0] - v0; t, y = arm.foot(v2, y0 + off); return a, b, arm.level(t, y), y


def krawczyk(cs, x, rad=None):
    """certified square v0 v1 v2 v3 (counterclockwise), v_k on the curve cs[k] near the parameter x[k]; None or (parameters, side)"""
    x = [t.mid() if isinstance(t, arb) else arb(float(t)) for t in x]
    def F(X):
        V = [c(t) for c, t in zip(cs, X)]; v = [q[0] for q in V]; d = [q[1] for q in V]
        e = v[0] + v[2] - v[1] - v[3]; f = v[1] - v[3] - I * (v[0] - v[2])
        J = [[d[0], -d[1], d[2], -d[3]], [-I * d[0], d[1], I * d[2], -d[3]]]
        return [e.real, e.imag, f.real, f.imag], [[z.real for z in J[0]], [z.imag for z in J[0]], [z.real for z in J[1]], [z.imag for z in J[1]]], v
    from flint import arb_mat
    try:
        for _ in range(9):
            f, J, v = F(x); Y = arb_mat(4, 4, [t.mid() for r in J for t in r]).inv(); s = Y * arb_mat(4, 1, f); x = [(x[k] - s[k, 0]).mid() for k in range(4)]
        for e in ((1e-30, 1e-25, 1e-20, 1e-16) if rad is None else (rad,)):
            B = arb(0, e); X = [t + B for t in x]; f = F(x)[0]; J, v = F(X)[1:]; Y = arb_mat(4, 4, [t.mid() for r in F(x)[1] for t in r]).inv()
            s = Y * arb_mat(4, 1, f); M = Y * arb_mat(4, 4, [t for r in J for t in r]); ok = True
            for k in range(4):
                u = -s[k, 0]
                for j in range(4): u += ((1 if j == k else 0) - M[k, j]) * B
                ok &= bool(abs(u) < e)
            if ok and all(bool(c.lo < t) and bool(t < c.hi) for c, t in zip(cs, X) if isinstance(c, Arm)):
                sd = abs(v[1] - v[0])
                if sd > 0: return [float(t) for t in x], float(sd)
    except (ArithmeticError, ZeroDivisionError): pass
    return None


def crossing(arm, c, xs, y0, n1, n3, want=1, off=0, ring=None):
    """certified squares from integer crossings of the level of v2 along the family; ring = r: only crossings with v2 at a parameter > r"""
    a, b, L, y = track(arm, c, xs, y0, n1, n3, off); out = []; ok = np.isfinite(L) & (a > arm.lo) & (b > arm.lo) & (a < arm.hi) & (b < arm.hi) & (L + y > arm.lo + 1e-6) & (L + y < arm.hi - 1e-6)
    if ring is not None: ok &= L + y > ring
    k = np.nonzero(ok[1:] & ok[:-1] & (np.floor(L[1:]) != np.floor(L[:-1])) & (abs(L[1:] - L[:-1]) < .5))[0]
    for i in k:
        n = max(math.floor(L[i]), math.floor(L[i + 1])); s = (n - L[i]) / (L[i + 1] - L[i]); mix = lambda u: float(u[i] + s * (u[i + 1] - u[i]))
        z = krawczyk([c, arm, arm, arm], [mix(xs), mix(a), mix(y) + n, mix(b)])
        if z: out.append(z)
        if len(out) >= want: break
    return out, L


def report(ok, *a): print(("  ok   " if ok else "  FAIL ") + " ".join(map(str, a)), flush=True); return bool(ok)


def controls():
    print("controls"); c = Arm("circle", Quad("0/1", "0/1"), -1, 2); z = krawczyk([c] * 4, [.1, .35, .6, .85]); ok = report(z is None, "circle itself: refused (squares are not isolated)")
    e = Arm("ellipse", Quad("0/1", "0/1"), -1, 2); z = krawczyk([e] * 4, [.115, .385, .615, .885]); a, b = 1.1, 1.0; ok &= report(z and abs(z[1] - 2 * a * b / math.hypot(a, b)) < 1e-12, "ellipse: the square with side 2ab/sqrt(a^2+b^2)", z and z[1])
    z = krawczyk([e] * 4, [.115, .385, .615, .885], rad=1.0); ok &= report(z is None, "box that is too large: refused")
    c = Path(0j, 1 + 0j); d = Path(1j, 1 + 0j); z = krawczyk([c, c, c, d], [.1, .3, .7, .2]); ok &= report(z is None, "three vertices on a line: refused")
    f = Arm("circle", Quad("1/1000", "0/1"), 0, 30); x = np.linspace(.5, 1.5, 200); r, L = crossing(f, f, x, x, 12, 12); ok &= report(not r, "circle, constant speed, pN^2 = 0.9 < 2: no crossing in the track (12, 12)")
    return ok


# ---------------------------------------------------------------- modes
def do_area():
    """signed area of P|[0,N] with its radial chord, N integer = 1/2 int [(H - tau)(rho - tau) + H' tau_th] dth"""
    ok = True; e = Q("1/50"); pi = arb.pi()
    def closed(N, p):
        b = p / TWO; c = -p * p / (4 * TWO * TWO); T = TWO * N                      # tau = b th + c th^2
        i1 = b * T ** 2 / 2 + c * T ** 3 / 3; i2 = b * b * T ** 3 / 3 + b * c * T ** 4 / 2 + c * c * T ** 5 / 5    # int tau, int tau^2
        j2 = T / 8                                                                    # int th^2 cos 4th ; int th cos 4th = 0
        k1 = -T / 4                                                                   # int th sin 4th
        return ((1 - 15 * e * e / 2) * T - 2 * i1 - 14 * e * c * j2 + i2 + 4 * e * 2 * c * k1) / 2
    arm = Arm("oval4", Quad("1/300", "-1/2"), 0, 3)
    def f(z, _):
        th = z; H = 1 - acb(e) * (4 * th).cos(); H1 = 4 * acb(e) * (4 * th).sin(); r = 1 + 15 * acb(e) * (4 * th).cos(); x = th / acb(TWO); p = acb(Q("1/300"))
        t = p * x - p * p * x * x / 4; d = (p - p * p * x / 2) / acb(TWO); return ((H - t) * (r - t) + H1 * d) / 2
    v = acb.integral(f, acb(0), acb(TWO * 3)).real; w = closed(3, Q("1/300")); ok &= report(v.overlaps(w) and (v - w).rad() < 1e-20, "closed form = rigorous integral for N = 3:", w.str(12))
    print("  signed area >= a in B(0,R), width w <= (2/5) R/N:")
    ext = (Q("51/50") ** 2 + Q("4/50") ** 2).sqrt()                                   # |P| <= ext
    for a in (1, 100):
        for m in range(1, 9, 1 if a == 1 else 3):
            R = Q("1/%d" % 10 ** m); N = math.ceil(a * 10 ** (2 * m) / 2.82); p = (1 - arb(2) ** -100) * (Q("2/5") / N ** 2 if N >= 40 else Q("1/100") / N); s = R / ext; A = s * s * closed(N, p); W = s * (p * N - p * p * N * N / 4)
            ok &= report(bool(A >= a) and bool(p * N <= Q("1/100")) and bool(p * N * N <= Q("2/5")) and bool(A <= Q("3133/1000") * N * R * R), "a = %d R = 1e-%d N = %d area = %s width/R^3 = %s, last gap/first gap >= %s" % (a, m, N, A.str(8, radius=False), (W / R ** 3).str(4, radius=False), (1 - p * N / 2).str(6, radius=False)))
    return ok


def lam(eta, q, l=None, M=4000):
    """certified enclosure of (two-level bound, centred bound) for H = 1 - eta cos 4 th, turns counted by the angle (y = th/2pi):
    12|q|/(2 pi max|kappa_s|),  2/max|kappa - q|"""
    eta = Q(eta); q = Q(q); k1, k2 = 1 / (1 + 15 * eta), 1 / (1 - 15 * eta); hi = arb(0); low = arb(0)
    for i in range(M):                                              # kappa_s = 60 eta sin(ph)/(1+15 eta cos ph)^3, ph = 4 th in [0, pi]; the other sign by symmetry
        ph = arb.pi() * (arb(2 * i + 1) / (2 * M) + arb(0, 1 / (2 * M))); f = lambda z: 60 * eta * z.sin() / (1 + 15 * eta * z.cos()) ** 3
        v = f(ph); hi = hi.max(v.upper()); low = low.max(f(ph.mid()).lower())
    m = low.union(hi); return 12 * abs(q) / (TWO * m), 2 / (abs(k1 - q).max(abs(k2 - q)))


def do_law():
    ok = True; print("  lambda* = min(two-level bound, centred bound)")
    for eta, q in (("1/50", "-1/2"), ("1/50", "1/2"), ("1/50", "-1/1"), ("1/50", "3/2"), ("1/50", "195/100"), ("1/50", "3/1"), ("1/500", "1/1"), ("1/500", "11/10"), ("1/5000", "101/100")):
        a, b = lam(eta, q); s = min(float(a), float(b)); inside = 1 / (1 + 15 * fl(eta)) <= fl(q) <= 1 / (1 - 15 * fl(eta))
        print("    eta = %s q = %s: %s, %s  -> %.4f   eta*lambda* = %.4f%s" % (eta, q, a.str(4), b.str(4), s, s * fl(eta), "   (q inside [min kappa, max kappa]: squares for every lambda)" if inside else ""))
    a, b = lam("1/50", "-1/2"); ok &= report(bool(a > Q("2/5")) and bool(b > Q("2/5")) and bool(a < Q("56/100")), "the constant 2/5 of prop:nonroundfree is below lambda* =", a.str(5), "< 0.56")
    print("  squares (0,0,j,j) just above the law, eta = 1/50, q = -1/2, p = 1/10^k:")
    for k in (3, 4, 5, 6):
        p = "1/%d" % 10 ** k; j = math.ceil(math.sqrt({3: .68, 4: .59, 5: .57, 6: .56}[k] * 10 ** k)); N = j + 2; arm = Arm("oval4", Quad(p, "-1/2"), 0, N)
        z = two_level_law(arm, j); ok &= report(z, "p = %s j = %d: p j^2 = %.4f, square x = %s side/(jp) = %.6f" % (p, j, j * j / 10 ** k, z and ["%.6f" % t for t in z[0]], z[1] / (j * fl(p)) if z else 0))
    print("  centred squares just above 2/max|kappa - q|, eta = 1/50, q = 3 (law %.4f):" % float(lam("1/50", "3/1")[1]))
    for k in (4, 5, 6):
        p = fl("1/%d" % 10 ** k); arm = Arm("oval4", Quad("1/%d" % 10 ** k, "3/1"), 0, 10 ** 6); best = None; m0 = math.ceil(math.sqrt(2 / 2.2308 / p) / 2)
        for m in range(m0 - 2, m0 + 6):
            z = centred(arm, m)
            if z: N = max(z[0]) - min(z[0]); best = (N, p * max(z[0]) ** 2, z); break
        ok &= report(best and best[1] < 1.15 * 2 / 2.2308 + 40 * math.sqrt(p), "p = 1e-%d: square on the first N = %s turns, pN^2 = %s, side %s" % (k, best and "%.2f" % max(best[2][0]), best and "%.4f" % best[1], best and "%.5f" % best[2][1]))
    return ok


def defect(arm, x0, j):
    """v0 = P(x0), v1 on the same turn, v3 on turn + j (Newton, 192 bits): x1, x3, foot of v2 and depth defect of v2 below turn + j; no claim"""
    x0 = arb(x0).mid(); v0 = arm(x0)[0]; h = j * Q(arm.law.p); r = arm.S(TWO * x0)[2] * TWO; a = (x0 + h / r).mid(); b = x0 + j
    for _ in range(9):
        (v1, d1), (v3, d3) = arm(a), arm(b); e = v0 + I * (v1 - v0) - v3; da, db = solve2(I * d1, -d3, e); a = (a - da).mid(); b = (b - db).mid()
    v2 = arm(a)[0] + arm(b)[0] - v0; y = a
    for _ in range(9): H, H1, r = arm.S(TWO * y); u = v2 / acb((TWO * y).cos(), (TWO * y).sin()) - acb(H, H1); y = (y + u.imag / (TWO * (r + u.real))).mid()
    return a, b, y + j, (-u.real - arm.law(y + j)[0]).mid()


def two_level_law(arm, j):
    """start: middle of the side at the maximum of (sign of -q) kappa_s; then bisection for the sign change of the defect; then Krawczyk"""
    th = np.linspace(0, 2 * np.pi, 400001); r = arm.S(th)[2]; kk = np.gradient(1 / r, th) / r; p, q = fl(arm.law.p), fl(arm.law.q)
    i = int(np.argmax(-kk * q)); x = 1 + th[i] / (2 * np.pi) - j * p / (r[i] * 4 * np.pi); s = defect(arm, x, j)[3] > 0
    for d in np.linspace(.01, .12, 12):
        if (defect(arm, x + d, j)[3] > 0) != s:
            lo, hi = arb(x), arb(x + d)
            for _ in range(70): m = ((lo + hi) / 2).mid(); lo, hi = (m, hi) if (defect(arm, m, j)[3] > 0) == s else (lo, m)
            a, b, c, _ = defect(arm, lo, j); return krawczyk([arm] * 4, [lo, a, c, b])
    return None


def centred(arm, m):
    """v0 at level 0, v1, v3 a quarter turn before and after at half depth, v2 opposite: levels 0, m + 1/4, about 2m, m + 3/4"""
    xs = np.linspace(0.02, 1.02, 1200)
    for n3 in (m + .75, m - .25):
        z, _ = crossing(arm, arm, xs, xs, m + .25, n3, off=.5)
        if z and z[0][1] > 1.2: return z[0]
    return None


def do_slope():
    """W^2 <= 70 l sigma/omega on square-free arms, whatever the gaps do"""
    ok = True
    for sh in ("oval4", "ellipse", "rect"):
        th = np.linspace(0, 2 * np.pi, 40001); rho = SHAPE[sh](th)[2]; om = 1 / rho.min() - 1 / rho.max(); l = float(np.trapezoid(rho, th))      # floating point, for the printed ratio only
        for name, law, N in (("q = -1/2", Quad("1/20000", "-1/2"), 640), ("q = 2", Quad("1/20000", "2/1"), 640), ("q = -20", Quad("1/20000", "-20/1"), 640), ("oscillating gaps", Wavy("1/20000", "2/1", 60), 640)):
            arm = Arm(sh, law, 0, N); W = float(law(np.float64(N))[0]); sg = float(np.max(law(np.linspace(0, N, 9999))[1])) / (2 * math.pi * rho.min()); xs = np.linspace(1, 2, 1500); z = None
            for a in range(N // 3, N // 2 - 4):
                z, _ = crossing(arm, arm, xs, xs, a, a)
                if z: break
            ok &= report(z, "%s, %s: N = %d W = %.4f, W^2 omega/(l sigma) = %.1f; track (%d, %d): square, x = %s side %.4f" % (sh, name, N, W, W * W * om / l / sg, a, a, z and ["%.3f" % t for t in z[0][0]], z and z[0][1]))
    return ok


def do_exit():
    ok = True
    for sh in ("oval4", "rect", "ellipse", "circle"):
        for k in (3, 5):
            p = 10. ** -k; N = 24; arm = Arm(sh, Quad("1/%d" % 10 ** k, "-1/2"), 0, N); w = N * p
            for name, x0, dr in (("radial, outer end", .0, 1), ("30 degrees to the ring", .0, .5 + .5j * 3 ** .5), ("straight tangent", .0, None), ("outer end, straight inwards", .0, -1), ("inner end, inwards", 1., -1)):
                xe = 0.0 if x0 == 0 else float(N); z0, d0 = arm(np.float64(xe)); T = d0 / abs(d0); nout = -1j * T
                if dr is None: w0 = -T; rs = np.linspace(0, math.sqrt(12 * p), 6000)            # leaves by r^2/2 rho
                else: w0 = nout * dr if dr in (1, -1) else -T * dr.imag + nout * dr.real; rs = np.linspace(0, 6 * p, 3000)
                E = Path(complex(z0), complex(w0)); y0 = arm.foot(E(rs)[0], np.full(rs.shape, xe))[1]; n = 8 if xe == 0 else -8; z = None
                for a in (n, n + 1, n - 1):
                    z, L = crossing(arm, E, rs, y0, a, a)
                    if z: break
                ok &= report(z and z[0][0][0] > 0, "%s p = 1e-%d %s: one vertex on the path at distance %.3f p, others at x = %s, side/w = %.3f" % (sh, k, name, z[0][0][0] / p if z else -1, z and ["%.2f" % t for t in z[0][0][1:]], z[0][1] / w if z else -1))
    big = Arm("oval4", Quad("1/10000", "-1/2"), -16, 24); arm = Arm("oval4", Quad("1/10000", "-1/2"), 0, 24); xs = np.linspace(-7.5, 0, 9000); _, _, L, y = track(arm, big, xs, xs, 8, 8)
    print("  continuation of the arm by 7.5 turns: level of v2 in [%.4f, %.4f], no integer inside (floating point)" % (L.min(), L.max())); ok &= report(math.floor(L.min()) == math.floor(L.max()), "no crossing if the path continues the winding")
    return ok


def do_enter():
    ok = True
    def show(z): return "square x = %s, side %.6f" % (["%.3f" % t for t in z[0]], z[1]) if z else "none found"
    def on_ring(z, x1): return sum(t > x1 for t in z[0]) if z else -1
    for sh in ("oval4", "ellipse", "rect"):
        for p, nu, x1 in (("1/100000", "1/40", 200), ("1/100000", "1/80", 420), ("1/1000000", "1/60", 480)):
            law = Entry(p, nu, x1); arm = Arm(sh, law, 0, x1 + 30); t0 = float(law(np.float64(0.))[0]); P = float(law(np.float64(x1 + 30.))[0] - law(np.float64(float(x1)))[0]); z = None
            for x0 in range(1, x1 // 2, 5):
                xs = np.linspace(x0, x0 + 1, 700); m = (x1 + 30 - x0) // 2
                for a in range(6, m, max(1, m // 14)):
                    z, _ = crossing(arm, arm, xs, xs, a, a)
                    if z: break
                if z: break
            print("  %s: ring of 30 turns, x >= %d, width %.1e, entered from depth %.3f with gaps growing by e^(%s) per turn" % (sh, x1, P, t0, nu)); z = z and z[0]
            ok &= report(z, "outer part:", show(z), "vertices on the ring: %d" % on_ring(z, x1)); z = None
            for x0 in range(x1 - 40, 0, -4):                        # v0 at depth -e, v1 and v3 near -e/2, v2 on the ring
                xs = np.linspace(x0, x0 + 1, 3000); e = float(law(np.float64(x1))[0] - law(np.float64(x0 + .5))[0]); a0 = int(arm.level(law(np.float64(x1))[0] - e / 2, 0) - x0)
                for a in range(max(1, a0 - 4), a0 + 5):
                    z, _ = crossing(arm, arm, xs, xs, a, a, ring=x1)
                    if z: break
                if z: break
            z = z and z[0]; ok &= report(z and on_ring(z, x1) == 1 and z[0][2] > x1, "fourth vertex on the ring:", show(z), "vertices on the ring: %d" % on_ring(z, x1))
        for p, nu, x1 in (("1/100000", "3/2", 6), ("1/1000000", "4/3", 9), ("1/1000000", "5/4", 9)):
            law = Entry(p, nu, x1); arm = Arm(sh, law, 0, x1 + 30); xs = np.linspace(x1 - .999, x1 - .001, 3000); z = None
            for a in range(4, 14):
                z, _ = crossing(arm, arm, xs, xs, a, a, ring=x1)
                if z: break
            z = z and z[0]; g = float(law(np.float64(x1))[0] - law(np.float64(x1 - 1.))[0]) / fl(p); D = float(law(np.float64(x1))[0] - law(np.float64(0.))[0])
            print("  %s: ring of 30 turns, x >= %d, entered from depth %.3f below it, first gap outside = %.2f p" % (sh, x1, D, g))
            if g < 2: ok &= report(not z, "control below the factor 2: no crossing in the tracks a = 4..13 (floating point)"); continue
            ok &= report(z and on_ring(z, x1) == 3 and z[0][0] < x1, "last turn before the ring:", show(z), "vertices on the ring: %d" % on_ring(z, x1))
    return ok


def do_other():
    ok = True
    for sh, st in (("ellipse", [.115, .385, .615, .885]), ("rect", None)):
        for N, p, q in ((3, "1/1000", "-1/2"), (3, "1/1000", "2/1"), (40, "1/8000", "-1/2"), (40, "1/8000", "2/1")):
            arm = Arm(sh, Quad(p, q), 0, N); z = None
            for c in ([st] if st else [[a, .5 - a, .5 + a, 1 - a] for a in np.linspace(.09, .16, 15)]):
                z = krawczyk([arm] * 4, [t + 1 for t in c])
                if z and z[1] > 1: break
            ok &= report(z and z[1] > 1, "%s N = %d pN^2 = %.2f q = %s: square of the size of Gamma, x = %s side %.6f" % (sh, N, N * N * fl(p), q, z and ["%.4f" % t for t in z[0]], z and z[1]))
    print("  small squares only (the shape is not fourfold): two-level squares (0,0,j,j), q = -1/2, smallest p j^2 found (floating point start, certified square)")
    for sh in ("ellipse", "rect"):
        p = "1/100000"; arm = Arm(sh, Quad(p, "-1/2"), 0, 800); best = None
        for j in range(120, 700, 2 if sh == "rect" else 5):
            z = two_level_law(arm, j)
            if z: best = (j, z); break
        th = np.linspace(0, 2 * np.pi, 200001); r = arm.S(th)[2]; kk = np.gradient(1 / r, th) / r; lw = 12 * .5 / (2 * math.pi * kk.max())
        ok &= report(best, "%s: j = %d, p j^2 = %.4f (leading order law %.4f), side/(jp) = %.4f" % (sh, best[0], best[0] ** 2 * fl(p), lw, best[1][1] / best[0] / fl(p)) if best else sh)
    return ok


if __name__ == "__main__":
    m = sys.argv[1] if len(sys.argv) > 1 else "area"; t0 = time.time(); ok = controls(); print(m); ok = dict(area=do_area, law=do_law, slope=do_slope, exit=do_exit, enter=do_enter, other=do_other)[m]() and ok
    print("PASS" if ok else "FAIL", "%s (%.0f s)" % (m, time.time() - t0)); sys.exit(0 if ok else 1)
