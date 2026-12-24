"""s2_law: can the speed of two interleaved arms change?  Law of both arms: F = rho^2, F(0) = 1, F'(0) = -2p, F'' = kappa p^2 (piecewise).
kappa = 2: constant speed; kappa = 0: Fermat.

python3 s2_law.py junction   constant speed (kappa = 2) on [0, N], then kappa on [N, T], BOTH arms, offset s0: certified small squares near
                             the junction with two adjacent vertices at tau ~ x on one arm and two at tau ~ x + A on the other arm,
                             A = s0 <= 1/2 (for kappa < 2), and with A = 1 on ONE arm (for kappa > 2)                        ~10 s
     REASON.  Lemma of s2_diag: opposite sides of such a square have slopes sigma0 - sigma2 = s sin(zeta) h, h ~ s^2/12 - zeta^2, which is
     < 0 for A < sqrt3/pi and > 0 for A > sqrt3/pi and of order p^4, while a change of the speed changes sigma0 - sigma2 by order p^2.
     Constant speed is the only law (up to O(p^4) per turn) for which A = s0 and A = 1 have these signs on both arms.
python3 s2_law.py free       certified: NO square of any size on two arms (s0 = 1/2) with the SAME kappa in (0,2) on [0, T]          ~60 s
     METHOD: all level vectors by branch and bound (exp2_free.test); two-level classes: rho'' <= -m < 0 gives
     sigma2 - sigma0 >= m (A - 2 th)/2pi, and the lemma gives |sigma0 - sigma2| <= H s^3 sin(zeta) if h < 0 (H = 5/4 >= sup |h/s^2|).
CONTROLS: circle, ellipse, 42-gon; `free` must refuse kappa = 2 with a junction, and p T^2 above the threshold."""
import sys, time
from mpmath import mp, mpf, mpc, sqrt, pi, arg
from s2_lib import *
from exp2_free import Arm
import exp23_controls as X


def arm_law(arm, i, sigma, s0):
    """law number i of the arm, rotated by -sigma s0 turns; parameter tau"""
    b, f, g, q = [arb(x) for x in (arm.b[i], arm.f[i], arm.g[i], arm.c[i] * arm.p ** 2)]; h0 = arb(fq(Fr(s0) * sigma))
    def P(t):
        h = t - b; F = f + h * (g + q * h / 2); r = F.sqrt(); dr = (g + q * h) / (2 * r); s, c = (2 * PI() * (t - h0)).sin_cos()
        return r * c, r * s, dr * c - 2 * PI() * r * s, dr * s + 2 * PI() * r * c
    return P


def two_level_root(arm, A, lo, hi):
    """mp: J in [lo, hi] with E = 0 for the levels (0, 0, A, A), small squares; returns tau or None"""
    mp.dps = 60; conv = lambda q: mpf(int(q.p)) / int(q.q); L = [(conv(b), conv(f), conv(g), conv(c * arm.p ** 2)) for b, f, g, c in zip(arm.b, arm.f, arm.g, arm.c)]; A = mpf(A.numerator) / A.denominator
    def F(t):
        i = max([k for k in range(len(L)) if L[k][0] <= t] or [0]); b, f, g, q = L[i]; h = t - b; return f + h * (g + q * h / 2)
    def E(J):
        e = [0, 0, A, A]; b = [mpf(0)] * 4
        for _ in range(200):
            t = [J + e[k] + b[k] for k in range(4)]; x = [F(y) for y in t]; W = mpc(x[0] - x[2], x[3] - x[1]) / 4; S = sum(x) / 4
            w = W / ((S + sqrt(S * S - 4 * abs(W) ** 2)) / 2); nb = [arg(1 + w * mpc(0, 1) ** k) / (2 * pi) for k in range(4)]
            if max(abs(u - v) for u, v in zip(b, nb)) < mpf(10) ** -55: b = nb; break
            b = nb
        return x[0] - x[1] + x[2] - x[3], [J + e[k] + b[k] for k in range(4)]
    a, b = mpf(lo), mpf(hi); fa, fb = E(a)[0], E(b)[0]
    if fa * fb > 0: return None, fa, fb
    for _ in range(190):
        m = (a + b) / 2; fm = E(m)[0]
        if fa * fm > 0: a = m
        else: b = m
    return E((a + b) / 2)[1], fa, fb


def junction_square(N, lam, kappa, s0, A, sig):
    arm = Arm(Q(lam) / N ** 2, [0, N], [2, kappa], N + 2); A = Fr(A)
    t, fa, fb = two_level_root(arm, A, N - A.numerator / A.denominator - .3, N - A.numerator / A.denominator + .3)
    if t is None: return None, float(fa), float(fb)
    ctx.prec = 700; z = None; q = None
    P = [arm_law(arm, int(x > N), s, s0) for x, s in zip(t, sig)]
    q = X.newton(P, [arb(mp.nstr(x, 58)) for x in t], tol=1e-100)
    if q is not None:
        for k in range(8, 110, 3):
            r = arb("1e-%d" % k)
            if all((x - r > N) if y > N else bool(x + r < N) for x, y in zip(q, t)) and X.krawczyk(P, q, r): z = [round(float(x), 7) for x in q], "1e-%d" % k; break
    ctx.prec = 128; return z, float(fa), float(fb)


def mode_junction():
    ok = True
    for N, l in ((4, "0.5"), (8, "0.5"), (8, "0.05")):
        for kappa in ("1/5", "1", "19/10"):
            for s0 in ("1/2", "1/3"):
                z, fa, fb = junction_square(N, l, kappa, s0, s0, (0, 0, 1, 1))
                ok &= z is not None
                print("two arms, s0 = %s, N = %d, lam = %s, kappa = 2 -> %s: certified square with levels x, x (arm 0), x + s0, x + s0 (arm 1): %s" % (s0, N, l, kappa, z), flush=True)
        for kappa in ("21/10", "3"):
            z, fa, fb = junction_square(N, l, kappa, "1/2", 1, (0, 0, 0, 0)); ok &= z is not None
            print("ONE arm, N = %d, lam = %s, kappa = 2 -> %s: certified square with levels x, x, x + 1, x + 1: %s" % (N, l, kappa, z), flush=True)
        z, fa, fb = junction_square(N, l, "1/5", "1/2", 1, (0, 0, 0, 0)); c1 = z is None
        z, fa, fb = junction_square(N, l, "3", "1/2", "1/2", (0, 0, 1, 1)); c2 = z is None
        z, fa, fb = junction_square(N, l, "2", "1/2", "1/2", (0, 0, 1, 1)); c3 = z is None
        print("control: no sign change for A = 1, kappa < 2 (round 7: the single arm can leave):", c1, "; A = 1/2, kappa > 2:", c2, "; kappa = 2 throughout:", c3, flush=True); ok &= c1 and c2 and c3
    return ok


class LawRings(Rings):
    """two arms with the law F'' = kappa p^2 on [0, T] (one interval only for the two-level classes)"""
    def __init__(self, arm, s0, minwidth=1e-4):
        Free.__init__(self, arm, minwidth); self.s0 = Fr(s0); self.N = fr(arm.T); self.thq = up(self.th); assert 2 * self.thq <= Fr(1, 5)
        self.P = arb(arm.p); self.vec = level_vectors(self.N, s0); self.diag = []; self.equal = self.quick = 0
        self.dF0 = max(abs(float(arm.exact(0)[1])), 0)

    def excluded_quick(self, e):
        """sum (-1)^k F(tau_k) = 0 with F = 1 - 2 p tau + h, 0 <= h <= h(T), h convex: |S_e| <= delta + 2 h(T)/2p; exact bounds"""
        S = abs(e[0] + e[2] - e[1] - e[3]); return S > 0 and bool(arb(fq(S)) - arb(4) * self.wmax * self.wmax > self.h / self.P)

    def zbox(self, e, J, small):
        W = (arb(0, self.B), arb(0, self.B)); lim = box(0, self.TT)
        for _ in range(12):
            g = [arg1(z) for z in powers(W, small)]; t = [J + e[k] + g[k] for k in range(4)]
            if not all(x.overlaps(lim) for x in t): return None
            t = [x.intersection(lim) for x in t]; f = [self.arm.F(x) for x in t]; D = sum(f) / 4 / (1 + W[0] * W[0] + W[1] * W[1])
            def d(i, j):                                           # F(t_i) - F(t_j) = (t_j - t_i)(2p - F''(t_i + t_j)/2), one interval
                return (e[j] - e[i] + g[j] - g[i]) * (2 * self.P - self.arm.pc[0][3] * (t[i] + t[j]) / 2)
            A, Y = d(0, 2) / (4 * D), d(1, 3) / (4 * D)
            if small: Y = -Y
            if not (A.overlaps(W[0]) and Y.overlaps(W[1])): return None
            W = (A.intersection(W[0]), Y.intersection(W[1]))
        return W

    def diagonal_level(self, kind, e):
        if kind != "small" or len(self.arm.c) != 1: return False
        while not (e[0] == e[1] and e[2] == e[3] > e[0]): e = e[1:] + e[:1]
        A = arb(fq(e[2] - e[0])); E = [arb(fq(x)) for x in e]
        if not bool(A > 4 * self.th): return False
        # m = min -rho'' = min (2 rho'^2 - F'')/(2 rho) on [0, T]; rho' = F'/(2 rho)
        m = None
        for i in range(64):
            t = box(self.TT * i / 64, self.TT * (i + 1) / 64); F, G = self.arm.F(t), self.arm.dF(t); v = ((G * G / (2 * F) - arb(self.arm.c[0] * self.arm.p ** 2)) / (2 * F.sqrt())).lower(); m = v if m is None else m.min(v)
        if not bool(m > 0): return False
        for lo, hi in self.pieces(e, Fr(1, 20)):
            W = self.zbox(E, box(fq(lo), fq(hi)), True)
            if W is None: continue
            x, y = W; ux, uy = x - y, x + y; den = (1 + ux / 2) * (1 + ux / 2) + uy * uy / 4; s = ((ux * ux + uy * uy) / den).sqrt(); re, im = ux * (1 + ux / 2) + uy * uy / 2, uy
            if not (bool(re > 0) and bool(s > 0)): return False
            zeta = abs((im / re).atan()).upper(); z = (zeta / s).upper()
            if bool(z <= arb("0.25")) and bool(s <= arb("0.35")): continue          # h > 0 (exp2_lemma.py), so sigma0 > sigma2: impossible
            # |h/s^2| <= H: 0 <= z <= 1, s <= 1/10 or z <= 1/2, s <= 0.35 (Hbound); D <= 1
            if not ((bool(z <= 1) and bool(s <= arb("0.1"))) or (bool(z <= arb("0.5")) and bool(s <= arb("0.35")))): return False
            if not bool(m * (A - 2 * self.th) / (2 * PI()) > Hbound() * s * s * s * zeta): return False
        return True

    def run(self, verbose=False):
        r = Rings.run(self, stop=True)
        if verbose: print("   level vectors %d, by the first test %d, branch and bound %d (%d boxes), two-level classes %d, unresolved %s %s" % (len(self.vec), self.quick, self.tuples, self.boxes, len(self.diag), self.left[:2], self.baddiag), flush=True)
        return r


_H = []
def Hbound():
    """certified: |h(s,z)/s^2| <= 5/4 on [0, 0.1] x [0, 1] and on [0, 0.35] x [0, 1/2]"""
    if not _H:
        D = s2_diag; S2 = D.Small(arb(1), arb("0.25"), 10); S1 = D.tables()["S"]
        import exp2_lemma; assert exp2_lemma.main()               # 0 < zeta <= s/4, s <= 0.35 ==> sigma0 > sigma2
        a = D.bnb2(lambda a, b, c, d: bool(abs(S2.h(a, b, c, d)) < arb(5) / 4), [(arb(0), arb("0.1"), arb(0), arb(1))])[0]
        b = D.bnb2(lambda a, b, c, d: bool(abs(S1.h(a, b, c, d)) < arb(5) / 4), [(arb(0), arb("0.35"), arb(0), arb("0.5"))])[0]
        assert a and b; _H.append(arb(5) / 4)
    return _H[0]


def mode_free():
    ok = True; print("bound |h/s^2| <= %s certified" % Hbound())
    for T, x, kappa in ((8, "0.5", "1"), (8, "0.5", "1/5"), (8, "1.5", "1"), (8, "2", "1/2"), (12, "1", "1"), (12, "1", "1/5")):
        t0 = time.time(); arm = Arm(Q(x) / T ** 2, [0], [kappa], T); f = LawRings(arm, "1/2"); r = f.run(True); ok &= r; w = 1 - float(arm.exact(T)[0]) ** .5
        print("two arms, s0 = 1/2, F'' = %s p^2 on [0,%d], p T^2 = %s, width w = %.4f: NO square of any size: %s   (%.0f s)" % (kappa, T, x, w, r, time.time() - t0), flush=True)
    f = LawRings(Arm(Q("4.6") / 256, [0], ["1"], 16), "1/2"); r = f.run(True); print("control: kappa = 1, T = 16, p T^2 = 4.6 (above 4/kappa): refused:", not r); ok &= not r
    f = LawRings(Arm(Q("0.5") / 16, [0, 4], [2, "1/5"], 6), "1/2"); r = f.run(True); print("control: junction 2 -> 1/5: refused:", not r); ok &= not r
    return ok


if __name__ == "__main__":
    m = sys.argv[1] if len(sys.argv) > 1 else "junction"
    finish(controls() and dict(junction=mode_junction, free=mode_free)[m]())
