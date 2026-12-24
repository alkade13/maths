"""Stage 3.1 (thm:parallel): squares on arms whose turns are parallel curves of a curve Gamma that is not a circle.

Arm:  z(x) = X(x) + p Theta(x) n(x),  x counts turns, X runs through Gamma counterclockwise, n = inner unit normal,
Theta(x+1) = Theta(x) + 1.  So the gap between neighbouring turns is exactly p, whatever Theta is ("speed profile").
Prediction: with S = dTheta/ds (s = arc length of Gamma), squares v0, v1 on one turn and v3, v2 on the j-th next one sit, for
p -> 0, at the critical points of   Q_j = kappa^2/24 - S^2/(2 j^2).

modes (default: all)
  law      D_j / (jp)^4 against -dQ_j/ds, four shapes, p = 1/50 ... 1/12800
  squares  certified squares (Krawczyk test, Arb, 384 bits) for each shape, j = 1, 2, p = 1/50, 1/1000, 1/10^5
  kill     a speed profile for which Q_1 is constant: D_1 is O(p^5), and the squares between turns 0 and 2 are still there
           and, not certified: for p = 1/50 a profile with D_1 < 0 on the whole first turn, so that two turns do not suffice
  second   gaps that grow by q p^2 per turn: certified squares on the turns 0, 1, 2, 1 where kappa = q (prop:secondorder);
           q = 0 for a shape with inflection points, q = 1 for the ellipse
  rounded  a rounded rectangle (C^{1,1}, curvature 0 or 1/r), constant speed: certified isolated squares near the corners
controls: exp23_controls.controls() of round 7 (circle, ellipse, 42-gon); circle with constant speed: D_j never changes its sign,
as Theorem thm:phase(2) says; wrong start values are refused.
Only what the Krawczyk test accepts is called certified; "no sign change" is a floating-point statement on a grid.
Exit code 0 only if everything passed."""
import math, os, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "round7_lab"))
from flint import arb, arb_mat, ctx, fmpq
from exp23_controls import PI, controls, finish, krawczyk

ctx.prec = 384


def fourier(f, m, K, digits=25):
    """rational coefficients of a cosine polynomial close to the even 2 pi/m-periodic function f (floating point; the arm is DEFINED by them)"""
    n = 256; x = np.arange(n) * 2 * np.pi / (m * n); y = f(x)
    c = [np.mean(y)] + [2 * np.mean(y * np.cos(m * k * x)) for k in range(1, K + 1)]
    return [(m * k, fmpq(int(round(a * 10 ** 15)), 10 ** 15)) for k, a in enumerate(c) if k]


class Arm:
    """polar: X = r(th) e^{i th}, r = 1 + sum a cos(m th);  support: X = (H + i H') e^{i th}, H = 1 + sum a cos(m th);
    ellipse: X = (a cos th, b sin th).  Theta(th) = th/2pi + sum b sin(m th)/m."""
    def __init__(s, name, kind, co, prof=(), sprof=(), q=0):
        """sprof: coefficients of sin(m th) in Theta';  q: tau = p (Theta + q p Theta^2/2) instead of p Theta"""
        s.name, s.kind, s.co, s.prof, s.sprof, s.q = name, kind, co, list(prof), list(sprof), q

    def trig(s, co, th, lib):
        f = [co[0] if co and not isinstance(co[0], tuple) else 1, 0, 0, 0]
        for m, a in co:
            c, d = lib.cos(m * th), lib.sin(m * th); a = lib.num(a)
            f[0] = f[0] + a * c; f[1] = f[1] - a * m * d; f[2] = f[2] - a * m * m * c; f[3] = f[3] + a * m ** 3 * d
        return f

    def frame(s, th, lib):
        """X, speed w = ds/dth, tangent T, turning rate om = kappa w"""
        c, d = lib.cos(th), lib.sin(th)
        if s.kind == "ellipse":
            a, b = (lib.num(q) for q in s.co); w = lib.sqrt((a * d) ** 2 + (b * c) ** 2)
            return (a * c, b * d), w, (-a * d / w, b * c / w), a * b / (w * w)
        f = s.trig(s.co, th, lib)
        if s.kind == "support":
            return (f[0] * c - f[1] * d, f[0] * d + f[1] * c), f[0] + f[2], (-d, c), 1
        w = lib.sqrt(f[0] ** 2 + f[1] ** 2)
        return (f[0] * c, f[0] * d), w, ((f[1] * c - f[0] * d) / w, (f[1] * d + f[0] * c) / w), (f[0] ** 2 + 2 * f[1] ** 2 - f[0] * f[2]) / (w * w)

    def theta(s, th, lib):
        t, d = th / (2 * lib.pi()), 1 / (2 * lib.pi())
        for m, b in s.prof:
            b = lib.num(b); t = t + b * lib.sin(m * th) / m; d = d + b * lib.cos(m * th)
        for m, b in s.sprof:
            b = lib.num(b); t = t + b * (1 - lib.cos(m * th)) / m; d = d + b * lib.sin(m * th)
        return t, d

    def point(s, th, p, lib):
        """z, dz/dth, n"""
        X, w, T, om = s.frame(th, lib); t, dt = s.theta(th, lib); n = (-T[1], T[0])
        if s.q: q = lib.num(s.q) * p; t, dt = t + q * t * t / 2, (1 + q * t) * dt
        a, b = w - p * t * om, p * dt
        return (X[0] + p * t * n[0], X[1] + p * t * n[1]), (a * T[0] + b * n[0], a * T[1] + b * n[1]), n

    def kS(s, th):
        """curvature and S = dTheta/ds (float)"""
        _, w, _, om = s.frame(th, FL); return om / w, s.theta(th, FL)[1] / w

    def dQ(s, th, j, e=1e-5):
        q = lambda x: (lambda k, S: k * k / 24 - S * S / (2 * j * j))(*s.kS(x))
        return (q(th + e) - q(th - e)) / (2 * e) / s.frame(th, FL)[1]


class FL:
    cos, sin, sqrt = np.cos, np.sin, np.sqrt
    pi = staticmethod(lambda: np.pi)
    num = staticmethod(lambda a: float(a))


class AR:
    cos = staticmethod(lambda x: x.cos()); sin = staticmethod(lambda x: x.sin()); sqrt = staticmethod(lambda x: x.sqrt())
    pi = staticmethod(lambda: PI())
    num = staticmethod(lambda a: arb(a))


def defect(arm, u, p, j, lib=AR, steps=None):
    """angles (th0, th1, th2, th3) of a would-be square with v0 at u and v0, v1, v3 on the arm, and the defect D of v2 (midpoints only).
    v1, v2, v3 are m1, m2, m3 turns after v0; j stands for (m1, m2, m3) = (0, j, j)"""
    mid = (lambda x: x.mid()) if lib is AR else (lambda x: x); m1, m2, m3 = (0, j, j) if isinstance(j, int) else j
    P = lambda th: arm.point(th, p, lib); s1, sh, s3 = (2 * lib.pi() * k for k in (m1, m2, m3)); w = arm.frame(u, lib)[1]
    v0 = P(u)[0]; a, b = mid(u + p * m3 / w), mid(u - p * m1 / w); steps = steps or 40
    for _ in range(steps):                                # v3 = v0 + i(v1 - v0) = z(b + s3), v1 = z(a + s1)
        z1, d1, _n = P(a + s1); z3, d3, _n = P(b + s3)
        e = (v0[0] - (z1[1] - v0[1]) - z3[0], v0[1] + (z1[0] - v0[0]) - z3[1])
        A, B, C, D = -d1[1], -d3[0], d1[0], -d3[1]; q = A * D - B * C
        da, db = (-e[0] * D + B * e[1]) / q, (-A * e[1] + C * e[0]) / q; a, b = mid(a + da), mid(b + db)
        if lib is AR and abs(float(da)) + abs(float(db)) < 1e-90: break
    z1 = P(a + s1)[0]; v2 = (z1[0] - (z1[1] - v0[1]), z1[1] + (z1[0] - v0[0])); c, D = mid(a - p * m1 / w), 0 * p
    for _ in range(steps):                                # v2 = z(c + sh) + D n
        z, d, n = P(c + sh); e = (v2[0] - z[0], v2[1] - z[1]); T = (n[1], -n[0]); sp = d[0] * T[0] + d[1] * T[1]
        dc = (e[0] * T[0] + e[1] * T[1]) / sp; D = mid(e[0] * n[0] + e[1] * n[1]); c = mid(c + dc)
        if lib is AR and abs(float(dc)) < 1e-90: break
    return (u, mid(a + s1), mid(c + sh), mid(b + s3)), D


def sign_changes(arm, p, j, n=720, m=1):
    """float scan of D_j over one turn (m-fold symmetric arms: one period)"""
    u = np.linspace(0, 2 * np.pi / m, n + 1) + .0123; _, D = defect(arm, u, p, j, FL, 12)
    return u, D, [i for i in range(n) if D[i] * D[i + 1] < 0]


def arb_root(arm, lo, hi, p, j):
    """bisection and secant for D_j(u) = 0 between two angles"""
    lo, hi = arb(lo), arb(hi); flo, fhi = defect(arm, lo, p, j)[1], defect(arm, hi, p, j)[1]
    if not float(flo) * float(fhi) < 0: return None
    for it in range(80):
        if it % 3 == 2: x = ((lo + hi) / 2).mid()
        else: x = (lo - flo * (hi - lo) / (fhi - flo)).mid()
        t, f = defect(arm, x, p, j); g = float(f)
        if g == 0 or abs(g) < 1e-75 * float(p): return t
        if g * float(flo) < 0: hi, fhi = x, f
        else: lo, flo = x, f
        if abs(float(hi - lo)) < 1e-60: return t
    return t


def pieces(arm, p):
    def f(th):
        z, d, _ = arm.point(th, p, AR); return z[0], z[1], d[0], d[1]
    return [f] * 4


def certify_at(pc, t):
    for r in (1e-10, 1e-14, 1e-18, 1e-24, 1e-30, 1e-38, 1e-46):
        if krawczyk(pc, t, r): return r
    return None


def show(t): return "(" + ", ".join("%.5f" % (float(a) / (2 * math.pi)) for a in t) + ")"


def profile_constant(kind, co, m, K=14):
    """Theta with dTheta/dth proportional to the arc length element, up to the rounding of the Fourier coefficients"""
    a = Arm("", kind, co); x = np.arange(4096) * 2 * np.pi / 4096; L = np.mean(a.frame(x, FL)[1]) * 2 * np.pi
    return fourier(lambda t: a.frame(t, FL)[1] / L, m, K)


ELL = (fmpq(3, 2), fmpq(1)); OVAL = [(4, fmpq(1, 10))]; RRECT = [(2, fmpq(-1, 12)), (4, fmpq(-2, 75))]


def shapes():
    return [(Arm("ellipse 3:2, constant speed", "ellipse", ELL, profile_constant("ellipse", ELL, 2)), 2),
            (Arm("ellipse 3:2, Theta = angle/2pi", "ellipse", ELL), 2),
            (Arm("smooth rounded rectangle, constant speed", "support", RRECT, profile_constant("support", RRECT, 2, 2)), 2),
            (Arm("r = 1 + cos(4x)/10, constant speed", "polar", OVAL, profile_constant("polar", OVAL, 4)), 4),
            (Arm("r = 1 + cos(4x)/10, Theta' = 1/2pi + cos(4x)/12", "polar", OVAL, [(4, fmpq(1, 12))]), 4)]


CIRCLE = Arm("circle, constant speed", "support", [])


def mode_circle():
    ok = True
    for j in (1, 2, 3):
        for p in (.02, .005):
            u, D, s = sign_changes(CIRCLE, p, j); h = j * p; pred = -(1 / 12 - 1 / (2 * math.pi * j) ** 2) / (2 * math.pi * j) * h ** 5
            ok &= len(s) == 0 and D.max() < 0 and abs(np.mean(D) / pred - 1) < .3
            print("control circle: j = %d p = %.3f: sign changes %d, D_j/(jp)^5 in [%.4f, %.4f], predicted %.4f" % (j, p, len(s), D.min() / h ** 5, D.max() / h ** 5, pred / h ** 5))
    t = [arb(x) for x in (.3, .32, 2 * math.pi + .32, 2 * math.pi + .3)]
    a = certify_at(pieces(CIRCLE, arb(fmpq(1, 50))), t) is None; print("control circle: near-square refused by the Krawczyk test:", a); return ok and a


def mode_law():
    ok = True
    for arm, m in shapes():
        for j in (1, 2):
            row = []
            for q in (50, 200, 800, 3200, 12800):
                p = arb(fmpq(1, q)); u = (np.arange(12) + .37) * 2 * np.pi / (12 * m)
                r = [float(defect(arm, arb(float(x)), p, j)[1] / (j * p) ** 4) for x in u]; pr = [-arm.dQ(x, j) for x in u]
                row.append(max(abs(a - b) for a, b in zip(r, pr)) / max(map(abs, pr)))
            good = all(b < a / 2.5 for a, b in zip(row, row[1:])); ok &= good
            print("%-50s j = %d: max |D/(jp)^4 + Q_j'| / max |Q_j'| for p = 1/50 ... 1/12800: %s %s" % (arm.name, j, " ".join("%.1e" % x for x in row), good), flush=True)
    return ok


def mode_squares():
    ok = True
    for arm, m in shapes():
        for j in (1, 2):
            u = np.linspace(0, 2 * np.pi / m, 2001) + .0123; q = arm.dQ(u, j); cr = [i for i in range(2000) if q[i] * q[i + 1] < 0]
            for P in (fmpq(1, 50), fmpq(1, 1000), fmpq(1, 100000)):
                p = arb(P); got = []; far = []
                for i in cr:
                    x, y = u[i], u[i + 1]
                    for _ in range(40): z = (x + y) / 2; x, y = (z, y) if arm.dQ(z, j) * arm.dQ(x, j) > 0 else (x, z)
                    w = 3 * float(p) * j + 2e-3; t = arb_root(arm, x - w, x + w, p, j)
                    if t is None: continue
                    r = certify_at(pieces(arm, p), t)
                    if r: got.append((t, r)); far.append(abs(float(t[0]) - x) / float(p))
                n = len(got); good = n >= 1; ok &= good
                if n:
                    a, b = arm.point(got[0][0][0], p, AR)[0], arm.point(got[0][0][1], p, AR)[0]; side = float(((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2).sqrt())
                print("%-50s j = %d p = %-9s critical points of Q_j per period %d, certified squares %d%s" % (arm.name, j, P, len(cr), n,
                      ", e.g. %s side/(jp) %.6f, box %.0e, |u - u*|/p <= %.1f" % (show(got[0][0]), side / float(j * p), got[0][1], max(far)) if n else ""), flush=True)
    return ok


def kill_arm():
    """support function with radius of curvature rho = 1 + cos(4x)/10 and Theta' = sqrt(1/12 + C rho^2), so that kappa^2/12 - S^2 = -C"""
    co = [(4, fmpq(-1, 150))]; x = np.arange(4096) * 2 * np.pi / 4096; rho = 1 + .1 * np.cos(4 * x); f = lambda C: np.mean(np.sqrt(1 / 12 + C * rho ** 2)) * 2 * np.pi - 1
    lo, hi = -1 / 12 / 1.21, 0.
    for _ in range(200):
        c = (lo + hi) / 2
        if f(c) < 0: lo = c
        else: hi = c
    return Arm("rho = 1 + cos(4x)/10, Q_1 = const", "support", co, fourier(lambda t: np.sqrt(1 / 12 + c * (1 + .1 * np.cos(4 * t)) ** 2), 4, 24)), c


def mode_kill():
    arm, C = kill_arm(); ok = True; print("kill profile: C = %.10f, speed Theta' between %.4f and %.4f (> 0)" % (C, *(lambda y: (y.min(), y.max()))(arm.theta(np.linspace(0, 7, 5000), FL)[1])))
    u = (np.arange(16) + .37) * 2 * np.pi / 64
    for j in (1, 2):
        row = [max(abs(float(defect(arm, arb(float(x)), arb(fmpq(1, q)), j)[1] * (fmpq(q, j) ** 4))) for x in u) for q in (50, 200, 800, 3200)]
        good = all(b < a / 3 for a, b in zip(row, row[1:])) if j == 1 else min(row) > .5 * max(row); ok &= good
        print("max |D_%d|/(jp)^4 for p = 1/50, 1/200, 1/800, 1/3200: %s   %s" % (j, " ".join("%.2e" % x for x in row), "-> 0" if j == 1 else "bounded below"), good)
    for P in (fmpq(1, 50), fmpq(1, 1000), fmpq(1, 100000)):
        p = arb(P); got = []
        for c in (0, math.pi / 4):
            w = .1; t = arb_root(arm, c - w, c + w, p, 2) if P != fmpq(1, 50) else arb_root(arm, c - .3, c + .3, p, 2)
            if t is not None:
                r = certify_at(pieces(arm, p), t)
                if r: got.append(t)
        ok &= len(got) == 2; print("p = %-9s certified squares on the turns 0, 0, 2, 2 near the two critical points of kappa:" % P, len(got), [show(t) for t in got])
    return ok & two_turns()


def two_turns(p=fmpq(1, 50), K=24, n=64):
    """change the kill profile until D_1 is almost constant on turn 0: then D_1 < 0 there"""
    arm, _ = kill_arm(); u = np.arange(n) * 2 * np.pi / (4 * n); P = arb(p); k = np.fft.rfftfreq(n, 1 / n) * 4; q = lambda a: fmpq(int(round(a * 10 ** 18)), 10 ** 18)
    for _ in range(5):
        r = np.array([float(defect(arm, arb(float(x)), P, 1)[1] / P ** 4) for x in u]); w = arm.frame(u, FL)[1]; S = arm.theta(u, FL)[1] / w
        g = r * w; G = np.fft.rfft(g - g.mean() / w.mean() * w); G[1:] /= 1j * k[1:]; G[0] = 0; S2 = S * S - 2 * np.fft.irfft(G, n); lo, hi = -.02, .02
        for _ in range(100):
            c = (lo + hi) / 2
            if np.mean(np.sqrt(S2 + c) * w) * 2 * np.pi < 1: lo = c
            else: hi = c
        c = np.fft.rfft(np.sqrt(S2 + c) * w) / n
        arm = Arm("two turns", "support", arm.co, [(4 * i, q(2 * c[i].real)) for i in range(1, K + 1)], [(4 * i, q(-2 * c[i].imag)) for i in range(1, K + 1)])
    r = [[float(defect(arm, arb(float(x) + 2 * math.pi * t), P, j)[1] / (j * P) ** 4) for x in np.linspace(0, math.pi / 2, 201)] for j, t in ((1, 0), (1, 1), (2, 0))]
    g = max(r[0]) < 0 and min(r[1]) < 0 < max(r[1]) and min(r[2]) < 0 < max(r[2])
    print("p = 1/50, second profile (201 points per period, not certified): D_1/p^4 on turn 0 in [%.2e, %.2e], on turn 1 in [%.1e, %.1e], D_2/(2p)^4 on turn 0 in [%.1e, %.1e]" % tuple(f(x) for x in r for f in (min, max)), g)
    return g


def mode_second():
    ok = True
    for arm, m, cr in ((Arm("r = 1 + cos(4x)/10, q = 0", "polar", OVAL, profile_constant("polar", OVAL, 4)), 4, 0), (Arm("ellipse 3:2, q = 1", "ellipse", ELL, profile_constant("ellipse", ELL, 2), q=1), 2, 1)):
        u = np.linspace(0, 2 * np.pi / m, 2001) + .0123; f = lambda x: arm.kS(x)[0] - cr; k = f(u); r = [i for i in range(2000) if k[i] * k[i + 1] < 0]
        for P in (fmpq(1, 50), fmpq(1, 1000), fmpq(1, 100000)):
            p = arb(P); got = []
            for i in r:
                t = arb_root(arm, u[i] - 5 * float(p) - 2e-3, u[i] + 5 * float(p) + 2e-3, p, (1, 2, 1)); b = t and certify_at(pieces(arm, p), t)
                if b: got.append((t, b))
            ok &= len(got) == len(r) > 0; print("%-28s p = %-9s points with kappa = q per period %d, certified squares on the turns 0, 1, 2, 1: %d, e.g. %s" % (arm.name, P, len(r), len(got), got and show(got[0][0])), flush=True)
    return ok


class Rounded:
    """rounded rectangle: straight sides a, b, corners of radius r (rationals); arc length parameter; Theta = s/l.  C^{1,1} only."""
    def __init__(s, a, b, r):
        s.a, s.b, s.r = a, b, r; q = r * fmpq(1); h = lambda L: [L, None]
        s.len = [arb(a), PI() * arb(r) / 2, arb(b), PI() * arb(r) / 2] * 2; s.l = sum(s.len, arb(0)); s.cum = [arb(0)]
        for L in s.len: s.cum.append(s.cum[-1] + L)
        a2, b2, r_ = arb(a) / 2, arb(b) / 2, arb(r)
        # start of the bottom side; pieces: segment (start, direction) or corner (centre, first angle)
        s.pc = [("s", (-a2, -b2 - r_), 0), ("c", (a2, -b2), -1), ("s", (a2 + r_, -b2), 1), ("c", (a2, b2), 0),
                ("s", (a2, b2 + r_), 2), ("c", (-a2, b2), 1), ("s", (-a2 - r_, b2), 3), ("c", (-a2, -b2), 2)]

    def piece(s, k, turn, p):
        """arm over piece k of the given turn; parameter = arc length s in [cum_k, cum_{k+1}] of that turn"""
        kind, c, q = s.pc[k]; e = [(1, 0), (0, 1), (-1, 0), (0, -1)]
        def f(x):
            t = p * (x / s.l + turn); dt = p / s.l; y = x - s.cum[k]
            if kind == "s":
                T = e[q]; return c[0] + y * T[0] - t * T[1], c[1] + y * T[1] + t * T[0], T[0] - dt * T[1], T[1] + dt * T[0]
            sn, cs = (y / arb(s.r) + PI() * q / 2).sin_cos(); R = arb(s.r) - t; w = R / arb(s.r)
            return c[0] + R * cs, c[1] + R * sn, -w * sn - dt * cs, w * cs - dt * sn
        return f

    def locate(s, x):
        x = float(x); n = math.floor(x / float(s.l)); y = x - n * float(s.l)
        for k in range(8):
            if float(s.cum[k]) <= y <= float(s.cum[k + 1]): return n, k
        return n, 7

    def z(s, x, p):
        n, k = s.locate(x); v = s.piece(k, n, p)(arb(x) - n * s.l); return v, (n, k)


def rounded_defect(R, u, p, j):
    P = lambda x: R.z(x, p)[0]; h = float(p) * j; sh = j * R.l; v0 = P(u); a, b = (u + h).mid(), u
    for _ in range(60):
        z1, z3 = P(a), P(b + sh); e = (v0[0] - (z1[1] - v0[1]) - z3[0], v0[1] + (z1[0] - v0[0]) - z3[1])
        A, B, C, D = -z1[3], -z3[2], z1[2], -z3[3]; q = A * D - B * C; da, db = (-e[0] * D + B * e[1]) / q, (-A * e[1] + C * e[0]) / q
        a, b = (a + da).mid(), (b + db).mid()
        if abs(float(da)) + abs(float(db)) < 1e-90: break
    z1 = P(a); v2 = (z1[0] - (z1[1] - v0[1]), z1[1] + (z1[0] - v0[0])); c = a
    for _ in range(60):
        z = P(c + sh); n, k = R.locate(c + sh); d = (z[2], z[3]); t0 = p / R.l
        # d = w T + t0 n, so recover T
        w = (d[0] ** 2 + d[1] ** 2 - t0 ** 2).sqrt(); T = ((w * d[0] + t0 * d[1]) / (w * w + t0 * t0), (w * d[1] - t0 * d[0]) / (w * w + t0 * t0))
        e = (v2[0] - z[0], v2[1] - z[1]); D = (-e[0] * T[1] + e[1] * T[0]).mid(); dc = (e[0] * T[0] + e[1] * T[1]) / w; c = (c + dc).mid()
        if abs(float(dc)) < 1e-90: break
    return (u, a, (c + sh).mid(), (b + sh).mid()), D


def mode_rounded():
    R = Rounded(fmpq(2), fmpq(1), fmpq(1, 2)); ok = True
    for j in (1, 2):
        for P in (fmpq(1, 50), fmpq(1, 500)):
            p = arb(P); h = float(p) * j; found = []; ext = []
            for k in (1, 3):                              # corners after the bottom side and after the right side
                a, b = float(R.cum[k]), float(R.cum[k + 1]); lo, hi = a - .5 * h, b - .5 * h
                Da, Db = rounded_defect(R, arb(lo), p, j)[1], rounded_defect(R, arb(hi), p, j)[1]; ext.append((float(Da) / h ** 3, float(Db) / h ** 3))
                if not float(Da) * float(Db) < 0: continue
                L, H = arb(lo), arb(hi)
                for _ in range(260):
                    x = ((L + H) / 2).mid(); t, D = rounded_defect(R, x, p, j)
                    if float(D) * float(Da) > 0: L = x
                    else: H = x
                loc = [R.locate(x) for x in t]; pcs = [R.piece(kk, n, p) for n, kk in loc]; tt = [(x - n * R.l).mid() for x, (n, _) in zip(t, loc)]
                r = next((r for r in (1e-10, 1e-14, 1e-18, 1e-24, 1e-30, 1e-38) if krawczyk(pcs, tt, r)), None)
                inside = r and all(bool(x - r > R.cum[kk]) and bool(x + r < R.cum[kk + 1]) for x, (_, kk) in zip(tt, loc))
                if inside: found.append((loc, [float("%.6g" % float(x - R.cum[kk])) for x, (_, kk) in zip(tt, loc)], r))
            ok &= len(found) >= 1
            print("rounded rectangle 3 x 2, r = 1/2, j = %d p = %-6s D/(jp)^3 before and after the corners: %s; certified %d, e.g. (turn, piece), place, box %s" % (
                j, P, " ".join("(%.4f, %.4f)" % e for e in ext), len(found), found[:1]), flush=True)
    return ok


if __name__ == "__main__":
    m = sys.argv[1] if len(sys.argv) > 1 else "all"
    modes = dict(circle=mode_circle, law=mode_law, squares=mode_squares, kill=mode_kill, second=mode_second, rounded=mode_rounded)
    ok = controls(); ok &= mode_circle()
    for k, f in modes.items():
        if k != "circle" and m in (k, "all"): r = f(); print("mode %s:" % k, "ok" if r else "FAILED", flush=True); ok &= r
    finish(ok)
