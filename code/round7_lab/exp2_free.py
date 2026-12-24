"""Certified absence of inscribed squares of EVERY size on an arm P(t) = rho(t) e^{2 pi i t}, 0 <= t <= T turns.

rho is C^{1,1} and F = rho^2 is piecewise quadratic: F(0) = R^2, F'(0) = -2pR, F'' = c_i p^2 on the i-th interval, c_0 = 2.
(F'' = 2p^2 from the start means rho = R - pt.)  All data are rational.  Method, with Arb balls of 128 bits:
 0. |v_k|^2 in [F(T), F(0)] and the identity |v_0|^2 + |v_2|^2 = |v_1|^2 + |v_3|^2 bound w = min(|m|,|d|)/max(|m|,|d|).
 1. centred squares (|m| < |d|): t_k = j + k/4 + n_k + arg(1 + i^{-k} w)/2pi.  For every integer vector n and j in [0,1/2]
    branch and bound in j.  w is contracted by 4|d|^2 w = (F0 - F2) + i (F1 - F3); a box is thrown away if E = F0 - F1 + F2 - F3
    does not contain 0 (E = 0 for every square) or if some t_k is outside [0,T].
 2. small squares (|d| < |m|): the same with t_k = tau + n_k + arg(1 + i^k u)/2pi, for all n with
    (n1 + n3 != n0 + n2) or |a| != |b|, a = n2 - n0, b = n3 - n1.
 3. a = b = 0: contraction constant < 1, so u = 0.
 4. |a| = |b| = k: excluded by exp2_lemma.py (explicit chord lemma, run it separately) and concavity of rho; the hypotheses
    0 < zeta <= s/4, s <= 0.35 are checked here for the given arm.
Vectors n with large |n1+n3-n0-n2| are excluded together by |F'(0)| |s| > 2 max h, h = F - F(0) - F'(0) t.
Used from exp2_ring.py, exp2_phase.py, exp2_exit.py."""
from flint import arb, fmpq
from exp23_controls import Q, box, PI

ZERO = arb(0)
SMAX = arb(7) / 20                    # range of s in exp2_lemma.py


class Arm:
    def __init__(self, p, breaks, coef, T, R=1):
        """breaks = [0 = b_0 < b_1 < ...], coef = F''/p^2 on [b_i, b_{i+1}]; the last interval extends to T and beyond"""
        self.p, self.R, self.T, self.b, self.c = Q(p) if not isinstance(p, fmpq) else p, fmpq(R), Q(T), [Q(b) for b in breaks], [Q(c) for c in coef]
        f, g = self.R ** 2, -2 * self.p * self.R; self.f, self.g = [f], [g]
        for i in range(1, len(self.b)):
            h = self.b[i] - self.b[i - 1]; q = self.c[i - 1] * self.p ** 2
            f, g = f + g * h + q * h * h / 2, g + q * h; self.f.append(f); self.g.append(g)
        self.dp = None; self.pa = arb(self.p); self.fT = arb(self.exact(self.T)[0])
        self.hT = arb(self.exact(self.T)[0] - self.R ** 2 + 2 * self.p * self.R * self.T)         # max of h = F - F(0) - F'(0) t
        self.pc = [(arb(b), arb(f), arb(g), arb(c * self.p ** 2)) for b, f, g, c in zip(self.b, self.f, self.g, self.c)]

    def exact(self, t):
        t = Q(t) if not isinstance(t, fmpq) else t; i = max([k for k, b in enumerate(self.b) if b <= t] or [0])
        h = t - self.b[i]; q = self.c[i] * self.p ** 2
        return self.f[i] + self.g[i] * h + q * h * h / 2, self.g[i] + q * h, q

    def _at(self, t):
        """pieces that the ball t may meet"""
        n = len(self.pc); lo, hi = 0, n - 1
        while lo + 1 < n and bool(t >= self.pc[lo + 1][0]): lo += 1
        while hi > lo and bool(t < self.pc[hi][0]): hi -= 1
        return self.pc[lo:hi + 1]

    def F(self, t):
        """for small balls"""
        r = None
        for i, (b, f, g, q) in enumerate(self._at(t)):
            h = t - b; v = f + h * (g + q * h / 2); r = v if r is None else r.union(v)
        return r

    def dF(self, t):
        r = None
        for b, f, g, q in self._at(t):
            v = g + q * (t - b); r = v if r is None else r.union(v)
        return r

    def slope_ratio(self):
        """|rho'(T)/rho'(0)|"""
        f, g, _ = self.exact(self.T); return arb(-g / (2 * self.p)) / arb(f).sqrt()

    def shape(self):
        """exact: F > 0 decreasing, F convex, rho concave on [0,T]  (F'^2 - 2 F F'' is constant on every piece)"""
        f, g, _ = self.exact(self.T)
        conv = all(c >= 0 for c in self.c)
        conc = all(gi * gi - 2 * fi * c * self.p ** 2 >= 0 for fi, gi, c in zip(self.f, self.g, self.c))
        return f > 0 and g < 0, conv, conc


class RingCell(Arm):
    """all rings rho = 1 - pt, 0 <= t <= N, with p in [p1, p2] at once"""
    def __init__(self, p1, p2, N):
        super().__init__((p1 + p2) / 2, [0], [2], N); P = box(p1, p2); self.pa = P
        self.dp = P - arb(self.p); self.fT = (1 - P * N) * (1 - P * N); self.hT = P * P * N * N; self.p2 = p2

    def dF(self, t): return -2 * self.pa * (1 - self.pa * t)
    def dFp(self, t): return -2 * t * (1 - self.pa * t)
    def slope_ratio(self): return arb(1)
    def shape(self): return self.p2 * self.T < 1, True, True


def arg1(z):
    """arg(1+z)/2pi for a pair of balls with |z| < 1"""
    return (z[1] / (1 + z[0])).atan() / (2 * PI())


def darg(z, z0):
    """(arg(1+z) - arg(1+z0))/2pi, tight if z is close to z0"""
    a, b = 1 + z0[0], z0[1]; n = a * a + b * b; x, y = z[0] - z0[0], z[1] - z0[1]
    return arg1(((x * a + y * b) / n, (y * a - x * b) / n))


def powers(w, small):
    """i^{-k} w (centred) or i^k w (small), k = 0..3"""
    x, y = w
    return [(x, y), (-y, x), (-x, -y), (y, -x)] if small else [(x, y), (y, -x), (-x, -y), (-y, x)]


class Free:
    def __init__(self, arm, minwidth=2e-7, dmin=1):
        self.arm, self.minw, self.dmin = arm, minwidth, dmin; self.boxes = 0; self.left = []; self.tuples = 0
        f1, f0 = arm.fT, arb(arm.R ** 2); self.f0, self.f1 = f0, f1
        q = arb(2).sqrt() * (f0 - f1) / (4 * f1)              # |m||d| / (|m|^2+|d|^2) <= q
        assert bool(q < arb("0.5")), "annulus too thick"
        self.wmax = (2 * q / (1 + (1 - 4 * q * q).sqrt())).upper()
        self.B = ((f0 - f1) * (1 + self.wmax ** 2) / (4 * f1)).upper()      # |Re w|, |Im w| <= B
        assert bool(self.B < arb("0.5"))
        self.th = (arg1((-self.B, self.B))).upper()            # |arg(1 + i^k w)|/2pi <= th
        self.TT = arb(arm.T)
        self.h = arm.hT

    def test(self, e, J, small):
        """True if the box is excluded"""
        self.boxes += 1; arm = self.arm
        j0 = J.mid(); dj = J - j0; W = (arb(0, self.B), arb(0, self.B))
        for it in range(6):
            w0 = (W[0].mid(), W[1].mid()); z0, z = powers(w0, small), powers(W, small)
            b0 = [arg1(a) for a in z0]; db = [darg(a, b) for a, b in zip(z, z0)]
            c = [j0 + e[k] + b0[k] for k in range(4)]; t = [c[k] + dj + db[k] for k in range(4)]
            if any(bool(x < 0) or bool(x > self.TT) for x in t): return True
            f = [arm.F(x) for x in c]; g = [arm.dF(x) for x in t]
            if arm.dp is not None: G = [arm.dFp(x) for x in t]
            pt = lambda *sg: sum(a * b for a, b in zip(sg, G)) * arm.dp if arm.dp is not None else ZERO
            E = pt(1, -1, 1, -1) + f[0] - f[1] + f[2] - f[3] + (g[0] - g[1] + g[2] - g[3]) * dj + g[0] * db[0] - g[1] * db[1] + g[2] * db[2] - g[3] * db[3]
            if not E.contains(0): return True
            if it == 5: return False
            S = (pt(1, 1, 1, 1) + f[0] + f[1] + f[2] + f[3] + (g[0] + g[1] + g[2] + g[3]) * dj + sum(g[k] * db[k] for k in range(4))) / 4
            D = S / (1 + W[0] * W[0] + W[1] * W[1])
            X = (pt(1, 0, -1, 0) + f[0] - f[2] + (g[0] - g[2]) * dj + g[0] * db[0] - g[2] * db[2]) / (4 * D)
            Y = (pt(0, 1, 0, -1) + f[1] - f[3] + (g[1] - g[3]) * dj + g[1] * db[1] - g[3] * db[3]) / (4 * D)
            if small: Y = -Y
            if not (X.overlaps(W[0]) and Y.overlaps(W[1])): return True
            N = (X.intersection(W[0]), Y.intersection(W[1]))
            if it and float(N[0].rad()) > .8 * float(W[0].rad()) and float(N[1].rad()) > .8 * float(W[1].rad()): return False
            W = N

    def bnb(self, e, lo, hi, small, tag):
        self.tuples += 1; st = [(arb(lo), arb(hi))]; bad = []
        while st:
            a, b = st.pop()
            if self.test(e, box(a, b), small): continue
            if float(b - a) < self.minw: bad.append((float(a), float(b))); continue
            m = ((a + b) / 2).mid(); st += [(a, m), (m, b)]
        if bad: self.left.append((tag, min(x[0] for x in bad), max(x[1] for x in bad)))

    def guess(self, item):
        """turn numbers (Arb midpoints) of the candidate square in an unresolved item of self.left; not rigorous"""
        (kind, *n), a, b = item; small = kind == "small"; j = arb((a + b) / 2); w = (ZERO, ZERO)
        for _ in range(60):
            t = [(j + n[k] + (ZERO if small else arb(k) / 4) + arg1(z)).mid() for k, z in enumerate(powers(w, small))]
            f = [self.arm.F(x) for x in t]; D = sum(f, ZERO) / 4 / (1 + w[0] * w[0] + w[1] * w[1])
            w = (((f[0] - f[2]) / (4 * D)).mid(), ((f[3] - f[1] if small else f[1] - f[3]) / (4 * D)).mid())
        return t

    def rng(self, off, lo, hi):
        """integers n such that lo + off + n - th <= T and hi + off + n + th >= 0"""
        th = float(self.th) + 1e-9; T = float(self.TT)
        import math
        return range(math.ceil(-hi - off - th - 1e-9), math.floor(T - lo - off + th + 1e-9) + 1)

    def excluded(self, s0):
        """every |s| >= s0 - (defect) is impossible, because |F'(0)| |s| <= 2 h(T).
        The defect |sum (-1)^k arg(1 + i^k w)|/2pi = |arg((1-w^2)/(1+w^2))|/2pi is <= 4|w|^2 for |w| <= 1/2."""
        assert bool(self.wmax <= arb("0.5"))
        return bool((arb(s0) - 4 * self.wmax * self.wmax) * 2 * self.arm.pa * self.arm.R > 2 * self.h)

    def centred(self):
        """renumbering v_k -> v_{k+1} changes the sign of s, so s ~ n1+n3-n0-n2+1/2 > 0; v_k -> v_{k+2} gives j in [0,1/2]"""
        r = [self.rng(k / 4, 0, .5) for k in range(4)]; d = 0
        while d < self.dmin or not self.excluded(d + .5):
            for n0 in r[0]:
                for n2 in r[2]:
                    for n1 in r[1]:
                        n3 = d + n0 + n2 - n1
                        if n3 in r[3]:
                            self.bnb([arb(n0), n1 + arb(1) / 4, n2 + arb(1) / 2, n3 + arb(3) / 4], 0, fmpq(1, 2), False, ("centred", n0, n1, n2, n3))
            d += 1

    def small(self):
        r = self.rng(0, 0, 1); d = 0
        while d < self.dmin or not self.excluded(d):
            for n0 in r:
                for n2 in r:
                    if d and n2 < n0: continue                 # v_k -> v_{k+2}
                    for n1 in r:
                        n3 = d + n0 + n2 - n1
                        if n3 not in r: continue
                        a, b = n2 - n0, n3 - n1
                        if d == 0 and not a > abs(b): continue  # by renumbering a > |b|; |a| = |b| see diagonal()
                        self.bnb([arb(n0), arb(n1), arb(n2), arb(n3)], 0, 1, True, ("small", n0, n1, n2, n3))
            d += 1

    def diagonal(self):
        """a = b = 0, and |a| = |b| = k >= 1.  In the second case, after renumbering, n0 = n1, n2 = n3 = n0 + k and Re u > 0 > Im u.
        So all points of the side v0 v1 are at distance >= |m| from 0.  S = side, D >= |m| the distance of its midpoint, k' = 1 - 2 th:
        S >= rho(t0) - rho(t3) >= p k' (rho concave), sin(zeta) = (F(t0) - F(t1))/(2DS) <= p R/(2 pi D |m|), so
        sin(zeta) <= (S/D) R/(2 pi |m| k').  Also S/D <= sqrt2 |u| = sqrt2 |(F0-F2) + i(F1-F3)|/(4|m|^2)."""
        arm, w = self.arm, self.wmax; p, R = arm.pa, arb(arm.R); ww = 1 + w * w
        M = self.f1 / ww; m = M.sqrt()                         # |m|^2 >= M
        ok0 = bool(p * R * arb(2).sqrt() / (2 * PI() * M * (1 - w * w).sqrt()) < 1)     # |u| <= const |u|
        dec, conv, conc = arm.shape()
        rat = R / (2 * PI() * m)                              # or, with |F'(t0)| = 2 rho(t0)|rho'(t0)|, rho(t0) <= |m|(1+w):
        g = (arm.slope_ratio() * (1 + w) / (2 * PI())); rat = (g if bool(g < rat) else rat) / (1 - 2 * self.th)
        De = self.f0 - self.f1; eps = 8 * p * R * self.th; assert bool(4 * self.f1 > eps)
        s = 2 * ww * De / (4 * self.f1 + 2 * De - eps)         # Re u, |Im u| <= s/2 (|m|^2 >= mean/ww, mean >= f1 + (x+y)/4)
        x = rat * s; ok1 = bool(rat * (1 + x * x / 4) < arb(1) / 4) and bool(x < arb("0.5"))   # asin x <= x(1 + x^2/4), 0<=x<=1/2
        return dict(zero=ok0, decreasing=dec, F_convex=conv, rho_concave=conc, zeta_le_s_over_4=ok1, s_le_SMAX=bool(s <= SMAX),
                    s=round(float(s), 4), ratio=round(float(rat), 4))

    def run(self, verbose=True):
        self.centred(); nc = (self.tuples, self.boxes); self.small(); d = self.diagonal()
        ok = not self.left and all(v for v in d.values() if isinstance(v, bool))
        if verbose: print("  centred: %d integer vectors, %d boxes; small: %d vectors, %d boxes; unresolved %d; diagonal %s"
                          % (nc[0], nc[1], self.tuples - nc[0], self.boxes - nc[1], len(self.left), d), flush=True)
        return ok
