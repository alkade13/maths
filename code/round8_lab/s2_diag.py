"""s2_diag: which squares have two adjacent vertices on one level and the other two on another level of a constant-speed spiral?

SETTING (constant speed rho = R - p tau, c = p/2pi; several arms are allowed, they differ only in the level).  A square whose level
vector e = (e0,e1,e2,e3) satisfies e0 + e2 = e1 + e3 and |e2 - e0| = |e3 - e1| = A > 0 has, after a cyclic renumbering, e0 = e1 and
e2 = e3 = e0 + A.  Its outer side v0v1 and its inner side v3v2 are then chords of spirals rho = C - c theta with the SAME slope c.
 small squares (|d| < |m|): D = distance of the midpoint of the outer side, s = side/D, zeta = angle of the side to the circle,
    slopes sigma0, sigma2 of the two chords.  A square needs h(s,z) := (sigma0 - sigma2)/(s sin zeta) = 0, z = zeta/s, and
    then A = [(rho0-rho3)/c + theta0 - theta3]/2pi =: A(s,z) with c = sigma0.
 centred squares (|m| < |d|, levels e_k in k/4 + ...): half side 1, m = (x,y), v0 = m+(1,-1), v1 = m+(1,1); y = q x^2,
    K(x,y) = 4y/c.  A square needs H(x,q) := (K(x,y) + K(-x,y))/x^4 = 0, and then A = A(x,q).
CLAIM (certified here).  h = 0 forces A in a short window around A* = sqrt(3)/pi = 0.55133, for small and for centred squares:
    small:   0 < s <= s1, 0 < zeta <= s/2   ==>  A in [alpha-, alpha+](s1)
             s/2 <= zeta <= s: no solution for s <= 1/10, and A < 0.36 for s <= 0.35
    centred: 0 < x <= x1, 0 < q <= 2/5       ==>  A in [beta-, beta+](x1)
 and zeta >= s, 0 < zeta <= 0.35 forces A < 0.19;  q >= 2/5, 0 < x <= 0.35, y <= x/4 forces A < 0.45.
So arms with offset s0 have no such square unless some |n + s0|, |n - s0|, n (small) or n + 1/2 (centred, only s0 = 1/4) is in the window.
METHOD: exact Taylor coefficients in s (x) with polynomial coefficients in z (q) over Q, Cauchy bound for the tail with a ball
cover of the circle |s| = R0, branch and bound.  Arb, 160 bits.  Time about 40 s.   Usage: python3 s2_diag.py
CONTROLS: circle, ellipse, 42-gon (round 7); direct evaluation at one point; the critical value is not excluded (a sign change is
certified on both sides of z = 1/sqrt 12); a certified pair of chords with equal slopes near A*."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "round7_lab"))
from flint import acb, arb, arb_poly, fmpq, fmpq_poly, ctx
from exp23_controls import box, controls, finish, PI
import exp2_lemma as L

ctx.prec = 160
NT = L.NT
SMALL_S = ["0.35", "0.3", "0.25", "0.2", "0.15", "0.1", "0.05", "0.02", "0.01", "0.005", "0.002"]


def mid2(a, b): return ((a + b) / 2).mid()


def bnb2(f, st, dep=60):
    """f(box) -> True (done) / False (split); st: list of (a,b,c,d) ; returns (ok, count)"""
    st = [(*x, 0) for x in st]; n = 0
    while st:
        a, b, c, d, k = st.pop(); n += 1
        if f(a, b, c, d): continue
        if k > dep: return False, n
        m, l = mid2(a, b), mid2(c, d)
        st += [(a, m, c, d, k + 1), (m, b, c, d, k + 1)] if k % 2 else [(a, b, c, l, k + 1), (a, b, l, d, k + 1)]
    return True, n


# ------------------------------------------------------------------ small squares
def analytic_small(zmax, nz, R0):
    """g_ball is defined (no branch cut met) for |s| <= R0, 0 <= z <= zmax"""
    cnt = 0
    for i in range(nz):
        z = box(arb(i) * zmax / nz, arb(i + 1) * zmax / nz)
        def f(a, b, c, d):
            s = acb(box(a, b), box(c, d))
            if bool(abs(s) > R0): return True
            try: L.g_ball(s, z); return True
            except AssertionError: return False
        ok, n = bnb2(f, [(-R0, R0, -R0, R0)], 26); cnt += n
        if not ok: return None
    return cnt


def sup_small(zmax, R0, target):
    """rigorous bound for |h| on |s| = R0, 0 <= z <= zmax (upper half circle, by symmetry)"""
    best = [arb(0)]
    def f(a, b, c, d):
        t = box(c, d); s = acb(R0 * (2 * PI() * t).cos(), R0 * (2 * PI() * t).sin())
        try: v = abs(L.g_ball(s, box(a, b))).upper()
        except AssertionError: return False
        if bool(v <= target): best[0] = best[0].max(v); return True
        return False
    ok, n = bnb2(f, [(arb(i) * zmax / 4, arb(i + 1) * zmax / 4, arb(k) / 32, arb(k + 1) / 32) for k in range(16) for i in range(4)], 40)
    assert ok
    return (best[0] / R0).upper(), n


def A_small(s, z):
    """A(s,z) on real balls, z > 0"""
    zt = s * z; c, d = zt.cos(), zt.sin()
    # sin(zeta)/zeta by its series, zeta <= 0.4
    y = zt * zt; r = arb(0)
    for k in range(12, 0, -1): r = (r + 1) * (-y) / ((2 * k) * (2 * k + 1))
    si = r + 1 + arb(0, 1e-20)
    lam = L.lam_ball(acb(s), acb(c), acb(d), acb(1), acb(c)).real
    q = d + s / 2; r0 = (c * c + q * q).sqrt(); r3 = ((c - s) ** 2 + q * q).sqrt()
    return ((2 * c - s) / (r0 + r3) / (z * si * lam) + (q / (c - s)).atan() - (q / c).atan()) / (2 * PI())


def A_small_big_z(zt, y):
    """the same with s = y zeta, 0 <= y <= 1 (z >= 1)"""
    s = y * zt; c, d = zt.cos(), zt.sin(); r = arb(0); t = zt * zt
    for k in range(12, 0, -1): r = (r + 1) * (-t) / ((2 * k) * (2 * k + 1))
    si = r + 1 + arb(0, 1e-20)
    lam = L.lam_ball(acb(s), acb(c), acb(d), acb(1), acb(c)).real
    q = d + s / 2; r0 = (c * c + q * q).sqrt(); r3 = ((c - s) ** 2 + q * q).sqrt()
    return (y * (2 * c - s) / (r0 + r3) / (si * lam) + (q / (c - s)).atan() - (q / c).atan()) / (2 * PI())


class Small:
    def __init__(self, zmax, R0, nz, target=4):
        self.R0, self.ZMAX = R0, zmax; co = L.taylor(); assert co[0] == 0 and co[1] == 0 and co[2] == fmpq_poly([fmpq(1, 12), 0, -1])
        self.co = [arb_poly(c) for c in co]
        self.cnt = analytic_small(self.ZMAX, nz, R0); assert self.cnt is not None
        self.B, self.n = sup_small(self.ZMAX, R0, arb(target))

    def h(self, a, b, c, d):
        """h/s^2 on s in [a,b], z in [c,d]"""
        s, z = box(a, b), box(c, d); v = arb(0)
        for k in range(NT, 1, -1): v = v * s + self.co[k](z)
        q = (b / self.R0).upper(); tail = self.B * q ** (NT + 1) / (1 - q) / b ** 2
        return v + arb(0, tail.upper())

    def window(self, s1, ns=24):
        """[alpha-, alpha+]: values of A on the zeros of h with 0 < s <= s1, 0 <= z <= ZMAX = 1/2"""
        s1 = arb(s1); tol = s1 * s1 / 400; lo = hi = None; n = 0
        st = [(s1 * i / ns, s1 * (i + 1) / ns, self.ZMAX * j / 32, self.ZMAX * (j + 1) / 32) for i in range(ns) for j in range(32)]
        while st:
            a, b, c, d = st.pop(); n += 1
            if not self.h(a, b, c, d).contains(0): continue
            if bool(d - c > tol) or bool(c <= 0): m = mid2(c, d); st += [(a, b, c, m), (a, b, m, d)]; continue
            A = A_small(box(a, b), box(c, d)); l, u = A.lower(), A.upper()
            lo = l if lo is None else lo.min(l); hi = u if hi is None else hi.max(u)
        return lo, hi, n


def mid_z(S2):
    """1/2 <= z <= 1:  h < 0 for 0 < s <= 1/10, and A < 0.36 for 0 < s <= 0.35"""
    a = bnb2(lambda a, b, c, d: bool(S2.h(a, b, c, d) < 0), [(arb(0), arb("0.1"), arb("0.5"), arb(1))])
    b = bnb2(lambda a, b, c, d: _try(lambda: bool(A_small(box(a, b), box(c, d)) < arb("0.36"))), [(arb(0), arb("0.35"), arb("0.5"), arb(1))])
    return a[0] and b[0], a[1] + b[1]


def big_z():
    """zeta >= s, 0 < zeta <= 0.35  ==>  A < 0.19"""
    f = lambda a, b, c, d: _try(lambda: bool(A_small_big_z(box(a, b), box(c, d)) < arb("0.19")))
    return bnb2(f, [(arb(0), arb("0.35"), arb(0), arb(1))])


def _try(g):
    try: return g()
    except AssertionError: return False


# ------------------------------------------------------------------ centred squares
def series_centred():
    """Taylor coefficients of (K(x, q x^2) + K(-x, q x^2))/(2 sqrt2 x^4) in x, polynomials in q"""
    ps, add, scal, mul, inv, sqrt1 = L.ps, L.add, L.scal, L.mul, L.inv, L.sqrt1
    q = fmpq_poly([0, 1]); x = ps(0, 1); y = ps(0, 0, q); x2 = mul(x, x); y2 = mul(y, y); one = ps(1)
    base = add(add(add(one, x), scal(x2, fmpq(1, 2))), scal(y2, fmpq(1, 2)))        # ((1+x)^2 + 1 + y^2)/2
    Sg = scal(add(sqrt1(add(base, y)), sqrt1(add(base, y, -1))), fmpq(1, 2))         # Sigma/(2 sqrt 2)
    t = mul(add(add(scal(x, 2), x2), y2), inv(scal(add(one, x), 2)))                # tan of G
    G = mul(t, L.atq(t)); K = mul(Sg, G)
    even = [2 * K[k] if k % 2 == 0 else fmpq_poly(0) for k in range(NT + 2)]
    assert even[0] == 0 and even[2] == 0
    return even[4:], K


def K_ball(x, y):
    X = 1 + x; a, b = X * X + (1 + y) * (1 + y), X * X + (1 - y) * (1 - y)
    assert L.right(a) and L.right(b)
    d = 2 * X; assert not d.contains(0)
    t = (2 * x + x * x + y * y) / d
    m = abs(t).upper()
    if bool(m < arb("0.5")): at = t * L.at_ball(t)
    else:
        assert L.right(1 + t * t); at = t.atan()
    return (a.sqrt() + b.sqrt()) * at


def A_centred(x, q):
    """A(x,q) on real balls, q > 0.  K/x is evaluated without division by x"""
    y = q * x * x; X = 1 + x; Sg = (X * X + (1 + y) ** 2).sqrt() + (X * X + (1 - y) ** 2).sqrt()
    tx = (2 + x + q * y * x) / (2 * X); t = tx * x
    Kx = Sg * tx * L.at_ball(acb(t)).real
    r0, r2 = ((1 + x) ** 2 + (1 - y) ** 2).sqrt(), ((1 - x) ** 2 + (1 + y) ** 2).sqrt()
    return ((1 - q * x) * Kx / (q * (r0 + r2)) + (2 * (x + y) / (2 - x * x - y * y)).atan()) / (2 * PI())


class Centred:
    QMAX = arb("0.4")

    def __init__(self, R0=arb("0.8")):
        self.R0 = R0; even, self.K = series_centred(); self.co = [arb_poly(c) for c in even]      # order k of H = coefficient x^(k+4)
        assert even[0] == fmpq_poly([fmpq(-1, 24), 0, fmpq(1, 2)]) * 2 or even[0] == fmpq_poly([fmpq(-1, 24), 0, fmpq(1, 2)]), even[0]
        # analytic in |x| <= R0 for 0 <= q <= QMAX
        self.cnt = 0
        for i in range(8):
            q = box(self.QMAX * i / 8, self.QMAX * (i + 1) / 8)
            def f(a, b, c, d):
                x = acb(box(a, b), box(c, d))
                if bool(abs(x) > R0): return True
                return _try(lambda: (K_ball(x, x * x * q), True)[1])
            ok, n = bnb2(f, [(-R0, R0, -R0, R0)], 26); assert ok; self.cnt += n
        best = [arb(0)]
        def g(a, b, c, d):
            t = box(c, d); x = acb(R0 * (2 * PI() * t).cos(), R0 * (2 * PI() * t).sin()); q = box(a, b)
            try: v = abs(K_ball(x, x * x * q)).upper()
            except AssertionError: return False
            if bool(v < arb(12)): best[0] = best[0].max(v); return True
            return False
        ok, self.n = bnb2(g, [(self.QMAX * i / 4, self.QMAX * (i + 1) / 4, arb(k) / 32, arb(k + 1) / 32) for i in range(4) for k in range(16)], 40); assert ok
        self.B = (2 * best[0] / (2 * arb(2).sqrt())).upper()                    # sup |K(x)+K(-x)|/(2 sqrt2)

    def h(self, a, b, c, d):
        """H/(2 sqrt 2) on x in [a,b], q in [c,d]"""
        x, q = box(a, b), box(c, d); v = arb(0); M = len(self.co) - 1
        for k in range(M, -1, -1): v = v * x + self.co[k](q)
        r = (b / self.R0).upper(); tail = self.B / self.R0 ** 4 * r ** (M + 1) / (1 - r)
        return v + arb(0, tail.upper())

    def window(self, x1, ns=24):
        x1 = arb(x1); tol = x1 * x1 / 400; lo = hi = None; n = 0
        st = [(x1 * i / ns, x1 * (i + 1) / ns, self.QMAX * j / 64, self.QMAX * (j + 1) / 64) for i in range(ns) for j in range(64)]
        while st:
            a, b, c, d = st.pop(); n += 1
            if not self.h(a, b, c, d).contains(0): continue
            if bool(d - c > tol) or bool(c <= 0): m = mid2(c, d); st += [(a, b, c, m), (a, b, m, d)]; continue
            A = A_centred(box(a, b), box(c, d)); l, u = A.lower(), A.upper()
            lo = l if lo is None else lo.min(l); hi = u if hi is None else hi.max(u)
        return lo, hi, n


def big_q():
    """q >= 2/5, 0 < x <= 0.35, y = q x^2 <= x/4  ==>  A < 0.45.  With y = v x, 0 <= v <= 1/4, 1/q = x/v:
    A = [(1-v)(K/x)(x/v)/(r0+r2) + ...]/2pi and x/v = 1/q <= 5/2; the bracket is increasing in 1/q, so put 1/q = 5/2."""
    def f(a, b, c, d):
        x, v = box(a, b), box(c, d); y = v * x; X = 1 + x; Sg = (X * X + (1 + y) ** 2).sqrt() + (X * X + (1 - y) ** 2).sqrt()
        tx = (2 + x + v * y) / (2 * X); Kx = Sg * tx * L.at_ball(acb(tx * x)).real
        r0, r2 = ((1 + x) ** 2 + (1 - y) ** 2).sqrt(), ((1 - x) ** 2 + (1 + y) ** 2).sqrt()
        A = ((1 - v) * Kx * arb("2.5") / (r0 + r2) + (2 * (x + y) / (2 - x * x - y * y)).atan()) / (2 * PI())
        return bool(A < arb("0.45")) or bool(v < x * 2 / 5)
    return bnb2(f, [(arb(0), arb("0.35"), arb(0), arb("0.25"))])


_cache = {}
def tables():
    """certified windows; used by s2_lib"""
    if not _cache:
        S, C = Small(arb("0.5"), arb("0.5"), 10), Centred(); _cache["S"], _cache["C"] = S, C
        S2 = Small(arb(1), arb("0.25"), 10); assert mid_z(S2)[0]
        _cache["small"] = [(arb(s), *S.window(s)[:2]) for s in SMALL_S]
        _cache["centred"] = [(arb(s), *C.window(s)[:2]) for s in SMALL_S]
        ok1, ok2 = big_z()[0], big_q()[0]; assert ok1 and ok2
    return _cache


def main():
    T = tables(); S, C = T["S"], T["C"]; ok = True; star = arb(3).sqrt() / PI()
    print("small:   analytic cover %d balls, sup|h| <= %s (%d balls); centred: %d balls, sup <= %s (%d balls)" % (S.cnt, S.B.str(5), S.n, C.cnt, C.B.str(5), C.n))
    print("A* = sqrt3/pi =", star.str(12))
    print("   s1 = x1     window of A, small squares          window of A, centred squares")
    for (s, l, u), (_, l2, u2) in zip(T["small"], T["centred"]):
        print("   %-8s  [%.7f, %.7f]          [%.7f, %.7f]" % (s.str(4, radius=False), float(l), float(u), float(l2), float(u2)))
        ok &= bool(l < star) and bool(u > star) and bool(l2 < star) and bool(u2 > star)
    ok &= bool(T["small"][-1][2] - T["small"][-1][1] < arb("1e-4"))
    print("zeta >= s, zeta <= 0.35 ==> A < 0.19 and q >= 2/5 ==> A < 0.45: certified")
    # controls
    s, z = arb("0.2"), arb("0.4"); w = (L.g_ball(acb(s), z) / s).real / s ** 2; v = S.h(s, s, z, z)
    c1 = bool(abs(v - w).lower() < arb("1e-6")) and v.overlaps(w); print("control, direct value small  :", w.str(10), v.str(10), c1); ok &= c1
    x, q = arb("0.3"), arb("0.35"); w = ((K_ball(acb(x), acb(q * x * x)) + K_ball(acb(-x), acb(q * x * x))).real / x ** 4 / (2 * arb(2).sqrt())); v = C.h(x, x, q, q)
    c2 = v.overlaps(w) and float(v.rad()) < 1e-2; print("control, direct value centred:", w.str(10), v.str(10), c2); ok &= c2
    a, b = arb("0.1"), arb("0.1"); sg = lambda z: S.h(a, b, arb(z), arb(z))
    c3 = bool(sg("0.28") > 0) and bool(sg("0.30") < 0) and bool(C.h(a, b, arb("0.28"), arb("0.28")) < 0) and bool(C.h(a, b, arb("0.30"), arb("0.30")) > 0)
    print("control, the obstruction changes sign between z = 0.28 and 0.30 (small and centred): the exclusion must not claim A*:", c3); ok &= c3
    c4 = bool(A_small(arb("1e-6"), arb(1) / (2 * PI())).overlaps(arb(1))) or abs(float(A_small(arb("1e-6"), arb(1) / (2 * PI()))) - 1) < 1e-5
    print("control, A(s,z) -> 1/(2 pi z):", c4); ok &= c4
    return ok


if __name__ == "__main__":
    finish(controls() and main())
